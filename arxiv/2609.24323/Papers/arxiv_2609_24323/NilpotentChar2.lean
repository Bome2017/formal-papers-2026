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

public import Papers.arxiv_2609_24323.NilpotentBasic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Characteristic-Two Split Nilpotent 3D Leibniz Algebras (`L₄` and `L₅(β)`)

This module determines the derivation Lie algebras `derivationLieAlgebra F L`, their dimensions,
canonical parameter bases, Lie brackets, and internal semidirect/direct decompositions for the two
nilpotent three-dimensional left Leibniz types `L₄` and `L₅(β)` (`X^2 + β` root-free) whose
derivation algebra dimension increases from `4` to `5` in characteristic two (`\label{thm:L4}` and
`\label{thm:L5}`).

## Main declarations

- `Leibniz3D.derivation_L4_char_ne_two`, `Leibniz3D.derivation_L4_char_two`,
  `Leibniz3D.derivation_L4`: derivation Lie algebra dichotomy for `L₄` (`dim = 4` when
  `ringChar F ≠ 2`, `dim = 5` with `H = (F (u + w) ⋊ F v) ⊕ F u` when `ringChar F = 2`).
- `Leibniz3D.derivation_L5_char_ne_two`, `Leibniz3D.derivation_L5_char_two`,
  `Leibniz3D.derivation_L5`: derivation Lie algebra dichotomy for `L₅(β)` (`X^2 + β` root-free,
  `dim = 4` when `ringChar F ≠ 2`, `dim = 5` with `H = (F v ⋊ F u) ⊕ F (u + t)` when
  `ringChar F = 2`).

## Source correspondence

- `derivation_algebras_3d_leibniz.tex`, `\label{thm:L4}`:
  `Leibniz3D.derivation_L4_char_ne_two`, `Leibniz3D.derivation_L4_char_two`,
  `Leibniz3D.derivation_L4`.
- `derivation_algebras_3d_leibniz.tex`, `\label{thm:L5}`:
  `Leibniz3D.derivation_L5_char_ne_two`, `Leibniz3D.derivation_L5_char_two`,
  `Leibniz3D.derivation_L5`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_24323.Leibniz3D

open LeftLeibnizAlgebra

section PrivateHelpers

private theorem isCompl_fin5_34_012 :
    IsCompl ({(3 : Fin 5), 4} : Set (Fin 5)) ({(0 : Fin 5), 1, 2} : Set (Fin 5)) := by
  rw [isCompl_iff]
  refine ⟨?_, ?_⟩
  · rw [Set.disjoint_left]; intro x hx hy; fin_cases x <;> simp at hx hy
  · rw [codisjoint_iff]; ext x; fin_cases x <;> simp

private theorem isCompl_fin5_23_014 :
    IsCompl ({(2 : Fin 5), 3} : Set (Fin 5)) ({(0 : Fin 5), 1, 4} : Set (Fin 5)) := by
  rw [isCompl_iff]
  refine ⟨?_, ?_⟩
  · rw [Set.disjoint_left]; intro x hx hy; fin_cases x <;> simp at hx hy
  · rw [codisjoint_iff]; ext x; fin_cases x <;> simp

private theorem inj_012 : Function.Injective (![0, 1, 2] : Fin 3 → Fin 5) := by
  intro i j h; fin_cases i <;> fin_cases j <;> simp at h ⊢

private theorem inj_014 : Function.Injective (![0, 1, 4] : Fin 3 → Fin 5) := by
  intro i j h; fin_cases i <;> fin_cases j <;> simp at h ⊢

end PrivateHelpers

/-- Statement that a 3D Lie algebra `D` with basis `(x, y, c)` splits as `(F x ⋊ F y) ⊕ F c`
with `⁅y, x⁆ = x` and `c ∈ center(D)`. -/
def IsNilpAff2PlusCenterSplit {F D : Type*} [CommRing F] [LieRing D] [LieAlgebra F D]
    (x y c : D) : Prop :=
  c ∈ LieAlgebra.center F D ∧
    ∃ (I₁ J : LieIdeal F D),
      I₁.toSubmodule = Submodule.span F {x, y} ∧
      J.toSubmodule = Submodule.span F {c} ∧
      J ≤ LieAlgebra.center F D ∧
      IsCompl I₁.toSubmodule J.toSubmodule ∧
      Nonempty (D ≃ₗ⁅F⁆ ↥I₁ × ↥J) ∧
      ∃ (hx : x ∈ I₁) (hy : y ∈ I₁)
        (K₁ : LieIdeal F ↥I₁) (K₂ : LieSubalgebra F ↥I₁),
        K₁.toSubmodule = Submodule.span F {(⟨x, hx⟩ : ↥I₁)} ∧
        K₂.toSubmodule = Submodule.span F {(⟨y, hy⟩ : ↥I₁)} ∧
        IsLieAbelian K₁ ∧ IsLieAbelian K₂ ∧
        IsCompl K₁.toSubmodule K₂.toSubmodule ∧
        Nonempty ((↥K₁ ⋊⁅(LieIdeal.ad K₁).comp K₂.incl⁆ ↥K₂) ≃ₗ⁅F⁆ ↥I₁)

/-- Definitional unfolding of `IsNilpAff2PlusCenterSplit`. -/
theorem isNilpAff2PlusCenterSplit_def {F D : Type*} [CommRing F] [LieRing D] [LieAlgebra F D]
    (x y c : D) :
    IsNilpAff2PlusCenterSplit (F := F) x y c ↔
      c ∈ LieAlgebra.center F D ∧
        ∃ (I₁ J : LieIdeal F D),
          I₁.toSubmodule = Submodule.span F {x, y} ∧
          J.toSubmodule = Submodule.span F {c} ∧
          J ≤ LieAlgebra.center F D ∧
          IsCompl I₁.toSubmodule J.toSubmodule ∧
          Nonempty (D ≃ₗ⁅F⁆ ↥I₁ × ↥J) ∧
          ∃ (hx : x ∈ I₁) (hy : y ∈ I₁)
            (K₁ : LieIdeal F ↥I₁) (K₂ : LieSubalgebra F ↥I₁),
            K₁.toSubmodule = Submodule.span F {(⟨x, hx⟩ : ↥I₁)} ∧
            K₂.toSubmodule = Submodule.span F {(⟨y, hy⟩ : ↥I₁)} ∧
            IsLieAbelian K₁ ∧ IsLieAbelian K₂ ∧
            IsCompl K₁.toSubmodule K₂.toSubmodule ∧
            Nonempty ((↥K₁ ⋊⁅(LieIdeal.ad K₁).comp K₂.incl⁆ ↥K₂) ≃ₗ⁅F⁆ ↥I₁) :=
  Iff.rfl

/-! ### Derivation Lie algebra of `L₄` -/

section TypeL4

attribute [local instance 100] LieRing.ofAssociativeRing

private def paramL4Reg (F : Type*) [CommRing F] :
    (Fin 4 → F) →ₗ[F] Matrix (Fin 3) (Fin 3) F where
  toFun c := mat3 (c 0) 0 0 (c 1) (c 0) 0 (c 2) (c 3) (2 * c 0)
  map_add' c d := by
    rw [mat3_add, mat3_eq_iff]; simp only [Pi.add_apply]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | trivial | ring1
  map_smul' r c := by
    rw [mat3_smul, mat3_eq_iff]; simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | trivial | ring1

@[simp] private theorem paramL4Reg_apply {F : Type*} [CommRing F] (c : Fin 4 → F) :
    paramL4Reg F c = mat3 (c 0) 0 0 (c 1) (c 0) 0 (c 2) (c 3) (2 * c 0) := rfl

private theorem hmem_L4_reg {F : Type*} [CommRing F] (c : Fin 4 → F) :
    paramL4Reg F c ∈
      (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL4 F))).range := by
  rw [tableL4_def, mem_range_toMatrixHom_nilpTable_iff]
  simp only [paramL4Reg_apply, mat3_00, mat3_01, mat3_02, mat3_10, mat3_11, mat3_12,
    mat3_22]
  refine ⟨trivial, trivial, ?_, ?_, ?_, ?_⟩ <;> ring

private theorem hright_L4_reg {F : Type*} [Field F] (h2 : ringChar F ≠ 2)
    (M : Matrix (Fin 3) (Fin 3) F)
    (hM : M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL4 F))).range) :
    paramL4Reg F (nilpCoord4 0 0 1 0 2 0 2 1 M) = M := by
  rw [tableL4_def, mem_range_toMatrixHom_nilpTable_iff] at hM
  rcases hM with ⟨h02, h12, h22, h01, h10, _⟩
  have ht : (2 : F) ≠ 0 := ringChar_ne_two_iff.mp h2
  have h01_0 : M 0 1 = 0 :=
    (mul_eq_zero.mp (by linear_combination -h01 - h10 : 2 * M 0 1 = 0)).resolve_left ht
  rw [paramL4Reg_apply, nilpMat3_eq_iff_entries]
  simp only [nilpCoord4_apply, Matrix.cons_val]
  refine ⟨trivial, h01_0.symm, h02.symm, trivial, ?_, h12.symm, trivial, trivial, ?_⟩
  · linear_combination -h22 + h10 + h01_0
  · linear_combination -h22

private theorem hleft_L4_reg {F : Type*} [CommRing F] (c : Fin 4 → F) :
    nilpCoord4 0 0 1 0 2 0 2 1 (paramL4Reg F c) = c := by
  ext i; fin_cases i <;> rfl

/-- Derivation Lie algebra of `L₄` when `ringChar F ≠ 2`: matrix realization,
dimension `4`, canonical basis `u, v, w, z`, and `(F w ⊕ F z) ⋊ (F u ⊕ F v)` decomposition. -/
theorem derivation_L4_char_ne_two {F : Type*} [Field F] (h2 : ringChar F ≠ 2) :
    (∀ M : Matrix (Fin 3) (Fin 3) F,
      M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL4 F))).range ↔
        ∃ a b c d : F, M = mat3 a 0 0 b a 0 c d (2 * a)) ∧
    Module.finrank F (derivationLieAlgebra F (StdLeibniz3 (tableL4 F))) = 4 ∧
    ∃ b : Module.Basis (Fin 4) F (derivationLieAlgebra F (StdLeibniz3 (tableL4 F))),
      derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL4 F)) (b 0) =
        mat3 1 0 0 0 1 0 0 0 2 ∧
      derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL4 F)) (b 1) =
        mat3 0 0 0 1 0 0 0 0 0 ∧
      derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL4 F)) (b 2) =
        mat3 0 0 0 0 0 0 1 0 0 ∧
      derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL4 F)) (b 3) =
        mat3 0 0 0 0 0 0 0 1 0 ∧
      ⁅b 0, b 2⁆ = b 2 ∧
      ⁅b 0, b 3⁆ = b 3 ∧
      ⁅b 1, b 2⁆ = 0 ∧
      ⁅b 1, b 3⁆ = -b 2 ∧
      IsNilp4SemiDirectSplit b := by
  let b := derivationBasisOfParam (paramL4Reg F) (nilpCoord4 0 0 1 0 2 0 2 1)
    hmem_L4_reg hleft_L4_reg (hright_L4_reg h2)
  have hb0 : derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL4 F)) (b 0) =
      mat3 1 0 0 0 1 0 0 0 2 := by
    rw [nilp_toMatrixHom_basis4_0]; simp
  have hb1 : derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL4 F)) (b 1) =
      mat3 0 0 0 1 0 0 0 0 0 := by
    rw [nilp_toMatrixHom_basis4_1]; simp
  have hb2 : derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL4 F)) (b 2) =
      mat3 0 0 0 0 0 0 1 0 0 := by
    rw [nilp_toMatrixHom_basis4_2]; simp
  have hb3 : derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL4 F)) (b 3) =
      mat3 0 0 0 0 0 0 0 1 0 := by
    rw [nilp_toMatrixHom_basis4_3]; simp
  have h01 : ⁅b 0, b 1⁆ = 0 := by
    apply bracket_eq_of_toMatrixHom; rw [hb0, hb1, map_zero, mat3_lie, mat3_zero, mat3_eq_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  have h23 : ⁅b 2, b 3⁆ = 0 := by
    apply bracket_eq_of_toMatrixHom; rw [hb2, hb3, map_zero, mat3_lie, mat3_zero, mat3_eq_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  have h02 : ⁅b 0, b 2⁆ = b 2 := by
    apply bracket_eq_of_toMatrixHom; rw [hb0, hb2, mat3_lie, mat3_eq_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  have h03 : ⁅b 0, b 3⁆ = b 3 := by
    apply bracket_eq_of_toMatrixHom; rw [hb0, hb3, mat3_lie, mat3_eq_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  have h12 : ⁅b 1, b 2⁆ = 0 := by
    apply bracket_eq_of_toMatrixHom; rw [hb1, hb2, map_zero, mat3_lie, mat3_zero, mat3_eq_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  have h13 : ⁅b 1, b 3⁆ = -b 2 := by
    apply bracket_eq_of_toMatrixHom
    rw [hb1, hb3, ← neg_one_smul F (b 2), map_smul, hb2, mat3_lie, mat3_smul, mat3_eq_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  have hb2m : b 2 ∈ Submodule.span F ({b 2, b 3} : Set _) := Submodule.subset_span (by simp)
  have hb3m : b 3 ∈ Submodule.span F ({b 2, b 3} : Set _) := Submodule.subset_span (by simp)
  refine ⟨nilpParam4_range_iff (paramL4Reg F) (nilpCoord4 0 0 1 0 2 0 2 1)
      (fun a b c d ↦ mat3 a 0 0 b a 0 c d (2 * a))
      (fun a b c d ↦ by simp) hmem_L4_reg (hright_L4_reg h2),
    finrank_derivation_eq_of_param (paramL4Reg F) (nilpCoord4 0 0 1 0 2 0 2 1)
      hmem_L4_reg hleft_L4_reg (hright_L4_reg h2),
    b, hb0, hb1, hb2, hb3, h02, h03, h12, h13,
    isNilp4SemiDirectSplit_of_basis4 b h01 h23
      (by rw [h02]; exact hb2m) (by rw [h03]; exact hb3m)
      (by rw [h12]; exact Submodule.zero_mem _) (by rw [h13]; exact Submodule.neg_mem _ hb2m)⟩

private def paramL4Char2 (F : Type*) [CommRing F] :
    (Fin 5 → F) →ₗ[F] Matrix (Fin 3) (Fin 3) F where
  toFun c := mat3 (c 0) (c 1) 0 (c 2) (c 0 + c 1) 0 (c 3) (c 4) 0
  map_add' c d := by
    rw [mat3_add, mat3_eq_iff]; simp only [Pi.add_apply]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | trivial | ring1
  map_smul' r c := by
    rw [mat3_smul, mat3_eq_iff]; simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | trivial | ring1

@[simp] private theorem paramL4Char2_apply {F : Type*} [CommRing F] (c : Fin 5 → F) :
    paramL4Char2 F c = mat3 (c 0) (c 1) 0 (c 2) (c 0 + c 1) 0 (c 3) (c 4) 0 := rfl

private theorem hmem_L4_char_two {F : Type*} [Field F] (h2 : ringChar F = 2) (c : Fin 5 → F) :
    paramL4Char2 F c ∈
      (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL4 F))).range := by
  have ht : (2 : F) = 0 := two_eq_zero_iff_ringChar_eq_two.mpr h2
  rw [tableL4_def, mem_range_toMatrixHom_nilpTable_iff]
  simp only [paramL4Char2_apply, mat3_00, mat3_01, mat3_02, mat3_10, mat3_11, mat3_12,
    mat3_22]
  refine ⟨trivial, trivial, ?_, ?_, ?_, by ring⟩
  · linear_combination -(c 0) * ht
  · linear_combination c 0 * ht
  · linear_combination -(c 0 + c 1) * ht

private theorem hright_L4_char_two {F : Type*} [Field F] (h2 : ringChar F = 2)
    (M : Matrix (Fin 3) (Fin 3) F)
    (hM : M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL4 F))).range) :
    paramL4Char2 F (nilpCoord5 0 0 0 1 1 0 2 0 2 1 M) = M := by
  have ht : (2 : F) = 0 := two_eq_zero_iff_ringChar_eq_two.mpr h2
  rw [tableL4_def, mem_range_toMatrixHom_nilpTable_iff] at hM
  rcases hM with ⟨h02, h12, h22, _, h10, _⟩
  rw [paramL4Char2_apply, nilpMat3_eq_iff_entries]
  simp only [nilpCoord5_apply, Matrix.cons_val]
  refine ⟨trivial, trivial, h02.symm, trivial, ?_, h12.symm, trivial, trivial, ?_⟩
  · linear_combination -h10 + h22 + (M 0 0 - M 1 1) * ht
  · linear_combination -h22 - M 0 0 * ht

private theorem hleft_L4_char_two {F : Type*} [CommRing F] (c : Fin 5 → F) :
    nilpCoord5 0 0 0 1 1 0 2 0 2 1 (paramL4Char2 F c) = c := by
  ext i; fin_cases i <;> rfl

private theorem semiDirect_L4_char_two {F : Type*} [Field F]
    (b : Module.Basis (Fin 5) F (derivationLieAlgebra F (StdLeibniz3 (tableL4 F))))
    (h34 : ⁅b 3, b 4⁆ = 0) (h12 : ⁅b 1, b 2⁆ = b 0 + b 2)
    (h01 : ⁅b 0, b 1⁆ = 0) (h02 : ⁅b 0, b 2⁆ = 0)
    (h03 : ⁅b 0, b 3⁆ = b 3) (h04 : ⁅b 0, b 4⁆ = b 4)
    (h13 : ⁅b 1, b 3⁆ = b 4) (h14 : ⁅b 1, b 4⁆ = b 4)
    (h24 : ⁅b 2, b 4⁆ = b 3) (h23 : ⁅b 2, b 3⁆ = 0) :
    ∃ (I : LieIdeal F (derivationLieAlgebra F (StdLeibniz3 (tableL4 F))))
      (H : LieSubalgebra F (derivationLieAlgebra F (StdLeibniz3 (tableL4 F)))),
      I.toSubmodule = Submodule.span F {b 3, b 4} ∧
      H.toSubmodule = Submodule.span F {b 0, b 1, b 2} ∧
      IsLieAbelian I ∧
      IsCompl I.toSubmodule H.toSubmodule ∧
      Nonempty ((↥I ⋊⁅(LieIdeal.ad I).comp H.incl⁆ ↥H) ≃ₗ⁅F⁆
        derivationLieAlgebra F (StdLeibniz3 (tableL4 F))) := by
  have hs : b '' ({(3 : Fin 5), 4} : Set (Fin 5)) = {b 3, b 4} := by ext x; simp
  have ht_set : b '' ({(0 : Fin 5), 1, 2} : Set (Fin 5)) = {b 0, b 1, b 2} := by ext x; simp
  have hI_mem : ∀ (i : Fin 5), ∀ y ∈ b '' ({(3 : Fin 5), 4} : Set (Fin 5)),
      ⁅b i, y⁆ ∈ Submodule.span F (b '' ({(3 : Fin 5), 4} : Set (Fin 5))) := by
    rw [hs]
    have hb3m : b 3 ∈ Submodule.span F ({b 3, b 4} : Set _) := Submodule.subset_span (by simp)
    have hb4m : b 4 ∈ Submodule.span F ({b 3, b 4} : Set _) := Submodule.subset_span (by simp)
    intro i y hy
    rcases hy with rfl | rfl
    · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
      · rw [h03]; exact hb3m
      · rw [h13]; exact hb4m
      · rw [h23]; exact Submodule.zero_mem _
      · simp
      · rw [← lie_skew, h34, neg_zero]; exact Submodule.zero_mem _
    · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
      · rw [h04]; exact hb4m
      · rw [h14]; exact hb4m
      · rw [h24]; exact hb3m
      · rw [h34]; exact Submodule.zero_mem _
      · simp
  have hH_mem : ∀ x ∈ b '' ({(0 : Fin 5), 1, 2} : Set (Fin 5)),
      ∀ y ∈ b '' ({(0 : Fin 5), 1, 2} : Set (Fin 5)),
      ⁅x, y⁆ ∈ Submodule.span F (b '' ({(0 : Fin 5), 1, 2} : Set (Fin 5))) := by
    rw [ht_set]
    have hb02m : b 0 + b 2 ∈ Submodule.span F ({b 0, b 1, b 2} : Set _) :=
      Submodule.add_mem _ (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
    intro x hx y hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · simp
    · rw [h01]; exact Submodule.zero_mem _
    · rw [h02]; exact Submodule.zero_mem _
    · rw [← lie_skew, h01, neg_zero]; exact Submodule.zero_mem _
    · simp
    · rw [h12]; exact hb02m
    · rw [← lie_skew, h02, neg_zero]; exact Submodule.zero_mem _
    · rw [← lie_skew, h12]; exact Submodule.neg_mem _ hb02m
    · simp
  rcases semiDirect_of_basis_compl b isCompl_fin5_34_012 hI_mem hH_mem with
    ⟨hI_span, hH_span, hcompl, hsemi⟩
  let I := lieIdealOfSpan b (b '' ({(3 : Fin 5), 4} : Set (Fin 5))) hI_mem
  let H := lieSubalgebraOfSpan (b '' ({(0 : Fin 5), 1, 2} : Set (Fin 5))) hH_mem
  have hIab : IsLieAbelian I :=
    isLieAbelian_of_span I.toLieSubalgebra {b 3, b 4} (congrArg (Submodule.span F) hs)
      fun x hx y hy ↦ by
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact lie_self _
        · exact h34
        · rw [← lie_skew, h34, neg_zero]
        · exact lie_self _
  exact ⟨I, H, by rw [hI_span, hs], by rw [hH_span, ht_set], hIab, hcompl, hsemi⟩

private theorem subalg_L4_char_two {F : Type*} [Field F]
    (b : Module.Basis (Fin 5) F (derivationLieAlgebra F (StdLeibniz3 (tableL4 F))))
    (h01 : ⁅b 0, b 1⁆ = 0) (h02 : ⁅b 0, b 2⁆ = 0)
    (h1_02 : ⁅b 1, b 0 + b 2⁆ = b 0 + b 2)
    (H : LieSubalgebra F (derivationLieAlgebra F (StdLeibniz3 (tableL4 F))))
    (hH_span : H.toSubmodule = Submodule.span F {b 0, b 1, b 2}) :
    ∃ (hu : b 0 ∈ H) (hv : b 1 ∈ H) (hw : b 2 ∈ H),
      (⟨b 0, hu⟩ : ↥H) ∈ LieAlgebra.center F ↥H ∧
      IsNilpAff2PlusCenterSplit (F := F) (D := ↥H)
        (⟨b 0, hu⟩ + ⟨b 2, hw⟩) ⟨b 1, hv⟩ ⟨b 0, hu⟩ := by
  have hH_range :
      H.toSubmodule = Submodule.span F (Set.range (b ∘ (![0, 1, 2] : Fin 3 → Fin 5))) := by
    rw [hH_span]
    congr 1; ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Function.comp_apply]
    constructor
    · rintro (rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
    · rintro ⟨j, rfl⟩; fin_cases j <;> simp
  obtain ⟨bH, hbH0, hbH1, hbH2⟩ :
      ∃ bH : Module.Basis (Fin 3) F ↥H,
        (bH 0 : _) = b 0 ∧ (bH 1 : _) = b 1 ∧ (bH 2 : _) = b 2 :=
    ⟨nilpSubalgebraBasis3OfSpan b ![0, 1, 2] inj_012 H hH_range,
      coe_nilpSubalgebraBasis3OfSpan b ![0, 1, 2] inj_012 H hH_range 0,
      coe_nilpSubalgebraBasis3OfSpan b ![0, 1, 2] inj_012 H hH_range 1,
      coe_nilpSubalgebraBasis3OfSpan b ![0, 1, 2] inj_012 H hH_range 2⟩
  have hu : b 0 ∈ H := hbH0 ▸ (bH 0).2
  have hv : b 1 ∈ H := hbH1 ▸ (bH 1).2
  have hw : b 2 ∈ H := hbH2 ▸ (bH 2).2
  have hu_eq : (⟨b 0, hu⟩ : ↥H) = bH 0 := Subtype.ext hbH0.symm
  have hv_eq : (⟨b 1, hv⟩ : ↥H) = bH 1 := Subtype.ext hbH1.symm
  have hw_eq : (⟨b 2, hw⟩ : ↥H) = bH 2 := Subtype.ext hbH2.symm
  have hu_cent : (⟨b 0, hu⟩ : ↥H) ∈ LieAlgebra.center F ↥H := by
    refine mem_lieCenter_of_basis bH fun i ↦ Subtype.ext ?_
    rw [ZeroMemClass.coe_zero]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    · rw [LieSubalgebra.coe_bracket, hbH0, lie_self]
    · rw [LieSubalgebra.coe_bracket, hbH1, ← lie_skew, h01, neg_zero]
    · rw [LieSubalgebra.coe_bracket, hbH2, ← lie_skew, h02, neg_zero]
  have hunit : IsUnit (mat3 (1 : F) 0 1 0 1 0 1 0 0).det := by
    rw [mat3_det]
    have hd : (1 : F) * 1 * 0 - 1 * 0 * 0 - 0 * 0 * 0 + 0 * 0 * 1 + 1 * 0 * 0 - 1 * 1 * 1 = -1 := by
      ring
    rw [hd]; exact isUnit_one.neg
  obtain ⟨bH', hbH'0, hbH'1, hbH'2⟩ :
      ∃ bH' : Module.Basis (Fin 3) F ↥H,
        bH' 0 = bH 0 + bH 2 ∧ bH' 1 = bH 1 ∧ bH' 2 = bH 0 :=
    ⟨basisOfTriple bH (bH 0 + bH 2) (bH 1) (bH 0) (mat3 1 0 1 0 1 0 1 0 0) hunit
      (by simp only [mat3_00, mat3_10, mat3_20, one_smul, zero_smul, add_zero])
      (by simp only [mat3_01, mat3_11, mat3_21, one_smul, zero_smul, add_zero, zero_add])
      (by simp only [mat3_02, mat3_12, mat3_22, one_smul, zero_smul, add_zero]),
      basisOfTriple_zero _ _ _ _ _ _ _ _ _,
      basisOfTriple_one _ _ _ _ _ _ _ _ _,
      basisOfTriple_two _ _ _ _ _ _ _ _ _⟩
  have h10' : ⁅bH' 1, bH' 0⁆ = bH' 0 := Subtype.ext <| by
    rw [hbH'0, hbH'1, LieSubalgebra.coe_bracket, Submodule.coe_add, hbH0, hbH1, hbH2, h1_02]
  have h02' : ⁅bH' 0, bH' 2⁆ = 0 := Subtype.ext <| by
    rw [hbH'0, hbH'2, LieSubalgebra.coe_bracket, Submodule.coe_add, hbH0, hbH2, add_lie,
      lie_self, ← lie_skew, h02, neg_zero, add_zero, ZeroMemClass.coe_zero]
  have h12' : ⁅bH' 1, bH' 2⁆ = 0 := Subtype.ext <| by
    rw [hbH'1, hbH'2, LieSubalgebra.coe_bracket, hbH0, hbH1, ← lie_skew, h01, neg_zero,
      ZeroMemClass.coe_zero]
  have hsplit : IsNilpAff2PlusCenterSplit (F := F) (bH' 0) (bH' 1) (bH' 2) :=
    aff2PlusCenter_of_basis3 bH' h10' h02' h12'
  rw [hbH'0, hbH'1, hbH'2, ← hu_eq, ← hv_eq, ← hw_eq] at hsplit
  exact ⟨hu, hv, hw, hu_cent, hsplit⟩

private theorem split_L4_char_two {F : Type*} [Field F]
    (b : Module.Basis (Fin 5) F (derivationLieAlgebra F (StdLeibniz3 (tableL4 F))))
    (h34 : ⁅b 3, b 4⁆ = 0) (h12 : ⁅b 1, b 2⁆ = b 0 + b 2)
    (h01 : ⁅b 0, b 1⁆ = 0) (h02 : ⁅b 0, b 2⁆ = 0)
    (h1_02 : ⁅b 1, b 0 + b 2⁆ = b 0 + b 2) (h03 : ⁅b 0, b 3⁆ = b 3)
    (h04 : ⁅b 0, b 4⁆ = b 4) (h13 : ⁅b 1, b 3⁆ = b 4)
    (h14 : ⁅b 1, b 4⁆ = b 4) (h24 : ⁅b 2, b 4⁆ = b 3)
    (h23 : ⁅b 2, b 3⁆ = 0) :
    ∃ (I : LieIdeal F (derivationLieAlgebra F (StdLeibniz3 (tableL4 F))))
      (H : LieSubalgebra F (derivationLieAlgebra F (StdLeibniz3 (tableL4 F)))),
      I.toSubmodule = Submodule.span F {b 3, b 4} ∧
      H.toSubmodule = Submodule.span F {b 0, b 1, b 2} ∧
      IsLieAbelian I ∧
      IsCompl I.toSubmodule H.toSubmodule ∧
      Nonempty ((↥I ⋊⁅(LieIdeal.ad I).comp H.incl⁆ ↥H) ≃ₗ⁅F⁆
        derivationLieAlgebra F (StdLeibniz3 (tableL4 F))) ∧
      ∃ (hu : b 0 ∈ H) (hv : b 1 ∈ H) (hw : b 2 ∈ H),
        (⟨b 0, hu⟩ : ↥H) ∈ LieAlgebra.center F ↥H ∧
        IsNilpAff2PlusCenterSplit (F := F) (D := ↥H)
          (⟨b 0, hu⟩ + ⟨b 2, hw⟩) ⟨b 1, hv⟩ ⟨b 0, hu⟩ := by
  rcases semiDirect_L4_char_two b h34 h12 h01 h02 h03 h04 h13 h14 h24 h23 with
    ⟨I, H, hI_span, hH_span, hIab, hcompl, hsemi⟩
  exact ⟨I, H, hI_span, hH_span, hIab, hcompl, hsemi,
    subalg_L4_char_two b h01 h02 h1_02 H hH_span⟩

/-- Derivation Lie algebra of `L₄` when `ringChar F = 2`: matrix realization,
dimension `5`, canonical basis `u, v, w, z, t` (`a, p, b, c, d`), abelian ideal `F z ⊕ F t`,
subalgebra `H = F u ⊕ F v ⊕ F w` with `[v, w] = u + w`, `u ∈ center(H)`, and
`H = (F (u + w) ⋊ F v) ⊕ F u`. -/
theorem derivation_L4_char_two {F : Type*} [Field F] (h2 : ringChar F = 2) :
    (∀ M : Matrix (Fin 3) (Fin 3) F,
      M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL4 F))).range ↔
        ∃ a p b c d : F, M = mat3 a p 0 b (a + p) 0 c d 0) ∧
    Module.finrank F (derivationLieAlgebra F (StdLeibniz3 (tableL4 F))) = 5 ∧
    ∃ b : Module.Basis (Fin 5) F (derivationLieAlgebra F (StdLeibniz3 (tableL4 F))),
      derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL4 F)) (b 0) =
        mat3 1 0 0 0 1 0 0 0 0 ∧
      derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL4 F)) (b 1) =
        mat3 0 1 0 0 1 0 0 0 0 ∧
      derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL4 F)) (b 2) =
        mat3 0 0 0 1 0 0 0 0 0 ∧
      derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL4 F)) (b 3) =
        mat3 0 0 0 0 0 0 1 0 0 ∧
      derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL4 F)) (b 4) =
        mat3 0 0 0 0 0 0 0 1 0 ∧
      ⁅b 3, b 4⁆ = 0 ∧
      ⁅b 1, b 2⁆ = b 0 + b 2 ∧
      ⁅b 0, b 1⁆ = 0 ∧
      ⁅b 0, b 2⁆ = 0 ∧
      ⁅b 1, b 0 + b 2⁆ = b 0 + b 2 ∧
      ⁅b 0, b 3⁆ = b 3 ∧
      ⁅b 0, b 4⁆ = b 4 ∧
      ⁅b 1, b 3⁆ = b 4 ∧
      ⁅b 1, b 4⁆ = b 4 ∧
      ⁅b 2, b 4⁆ = b 3 ∧
      ⁅b 2, b 3⁆ = 0 ∧
      ∃ (I : LieIdeal F (derivationLieAlgebra F (StdLeibniz3 (tableL4 F))))
        (H : LieSubalgebra F (derivationLieAlgebra F (StdLeibniz3 (tableL4 F)))),
        I.toSubmodule = Submodule.span F {b 3, b 4} ∧
        H.toSubmodule = Submodule.span F {b 0, b 1, b 2} ∧
        IsLieAbelian I ∧
        IsCompl I.toSubmodule H.toSubmodule ∧
        Nonempty ((↥I ⋊⁅(LieIdeal.ad I).comp H.incl⁆ ↥H) ≃ₗ⁅F⁆
          derivationLieAlgebra F (StdLeibniz3 (tableL4 F))) ∧
        ∃ (hu : b 0 ∈ H) (hv : b 1 ∈ H) (hw : b 2 ∈ H),
          (⟨b 0, hu⟩ : ↥H) ∈ LieAlgebra.center F ↥H ∧
          IsNilpAff2PlusCenterSplit (F := F) (D := ↥H)
            (⟨b 0, hu⟩ + ⟨b 2, hw⟩) ⟨b 1, hv⟩ ⟨b 0, hu⟩ := by
  have ht : (2 : F) = 0 := two_eq_zero_iff_ringChar_eq_two.mpr h2
  have hneg1 : (-1 : F) = 1 := by
    rw [eq_comm, ← sub_eq_zero, sub_neg_eq_add, one_add_one_eq_two]
    exact ht
  obtain ⟨b, hb0, hb1, hb2, hb3, hb4⟩ :
      ∃ b : Module.Basis (Fin 5) F (derivationLieAlgebra F (StdLeibniz3 (tableL4 F))),
        derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL4 F)) (b 0) =
          mat3 1 0 0 0 1 0 0 0 0 ∧
        derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL4 F)) (b 1) =
          mat3 0 1 0 0 1 0 0 0 0 ∧
        derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL4 F)) (b 2) =
          mat3 0 0 0 1 0 0 0 0 0 ∧
        derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL4 F)) (b 3) =
          mat3 0 0 0 0 0 0 1 0 0 ∧
        derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL4 F)) (b 4) =
          mat3 0 0 0 0 0 0 0 1 0 :=
    ⟨derivationBasisOfParam (paramL4Char2 F) (nilpCoord5 0 0 0 1 1 0 2 0 2 1)
      (hmem_L4_char_two h2) hleft_L4_char_two (hright_L4_char_two h2),
      by rw [nilp_toMatrixHom_basis5]; simp,
      by rw [nilp_toMatrixHom_basis5]; simp,
      by rw [nilp_toMatrixHom_basis5]; simp,
      by rw [nilp_toMatrixHom_basis5]; simp,
      by rw [nilp_toMatrixHom_basis5]; simp⟩
  have h34 : ⁅b 3, b 4⁆ = 0 := by
    apply bracket_eq_of_toMatrixHom; rw [hb3, hb4, map_zero, mat3_lie, mat3_zero, mat3_eq_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  have h12 : ⁅b 1, b 2⁆ = b 0 + b 2 := by
    apply bracket_eq_of_toMatrixHom
    rw [hb1, hb2, map_add, hb0, hb2, mat3_lie, mat3_add, mat3_eq_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> · ring_nf; first | done | rw [hneg1]
  have h01 : ⁅b 0, b 1⁆ = 0 := by
    apply bracket_eq_of_toMatrixHom; rw [hb0, hb1, map_zero, mat3_lie, mat3_zero, mat3_eq_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  have h02 : ⁅b 0, b 2⁆ = 0 := by
    apply bracket_eq_of_toMatrixHom; rw [hb0, hb2, map_zero, mat3_lie, mat3_zero, mat3_eq_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  have h1_02 : ⁅b 1, b 0 + b 2⁆ = b 0 + b 2 := by
    rw [lie_add, ← lie_skew, h01, neg_zero, zero_add, h12]
  have h03 : ⁅b 0, b 3⁆ = b 3 := by
    apply bracket_eq_of_toMatrixHom; rw [hb0, hb3, mat3_lie, mat3_eq_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> · ring_nf; first | done | rw [hneg1]
  have h04 : ⁅b 0, b 4⁆ = b 4 := by
    apply bracket_eq_of_toMatrixHom; rw [hb0, hb4, mat3_lie, mat3_eq_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> · ring_nf; first | done | rw [hneg1]
  have h13 : ⁅b 1, b 3⁆ = b 4 := by
    apply bracket_eq_of_toMatrixHom; rw [hb1, hb3, hb4, mat3_lie, mat3_eq_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> · ring_nf; first | done | rw [hneg1]
  have h14 : ⁅b 1, b 4⁆ = b 4 := by
    apply bracket_eq_of_toMatrixHom; rw [hb1, hb4, mat3_lie, mat3_eq_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> · ring_nf; first | done | rw [hneg1]
  have h24 : ⁅b 2, b 4⁆ = b 3 := by
    apply bracket_eq_of_toMatrixHom; rw [hb2, hb4, hb3, mat3_lie, mat3_eq_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> · ring_nf; first | done | rw [hneg1]
  have h23 : ⁅b 2, b 3⁆ = 0 := by
    apply bracket_eq_of_toMatrixHom; rw [hb2, hb3, map_zero, mat3_lie, mat3_zero, mat3_eq_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  exact ⟨nilpParam5_range_iff (paramL4Char2 F) (nilpCoord5 0 0 0 1 1 0 2 0 2 1)
      (fun a p b c d ↦ mat3 a p 0 b (a + p) 0 c d 0)
      (fun _ _ _ _ _ ↦ rfl) (hmem_L4_char_two h2) (hright_L4_char_two h2),
    finrank_derivation_eq_of_param (paramL4Char2 F) (nilpCoord5 0 0 0 1 1 0 2 0 2 1)
      (hmem_L4_char_two h2) hleft_L4_char_two (hright_L4_char_two h2),
    b, hb0, hb1, hb2, hb3, hb4, h34, h12, h01, h02, h1_02, h03, h04, h13, h14, h24, h23,
    split_L4_char_two b h34 h12 h01 h02 h1_02 h03 h04 h13 h14 h24 h23⟩

/-- Combined theorem for `L₄`: 4-dimensional `(F w ⊕ F z) ⋊ (F u ⊕ F v)` when
`ringChar F ≠ 2` and 5-dimensional `(F z ⊕ F t) ⋊ ((F (u + w) ⋊ F v) ⊕ F u)` when
`ringChar F = 2`. -/
theorem derivation_L4 {F : Type*} [Field F] :
    (ringChar F ≠ 2 →
      (∀ M : Matrix (Fin 3) (Fin 3) F,
        M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL4 F))).range ↔
          ∃ a b c d : F, M = mat3 a 0 0 b a 0 c d (2 * a)) ∧
      Module.finrank F (derivationLieAlgebra F (StdLeibniz3 (tableL4 F))) = 4 ∧
      ∃ b : Module.Basis (Fin 4) F (derivationLieAlgebra F (StdLeibniz3 (tableL4 F))),
        derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL4 F)) (b 0) =
          mat3 1 0 0 0 1 0 0 0 2 ∧
        derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL4 F)) (b 1) =
          mat3 0 0 0 1 0 0 0 0 0 ∧
        derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL4 F)) (b 2) =
          mat3 0 0 0 0 0 0 1 0 0 ∧
        derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL4 F)) (b 3) =
          mat3 0 0 0 0 0 0 0 1 0 ∧
        ⁅b 0, b 2⁆ = b 2 ∧
        ⁅b 0, b 3⁆ = b 3 ∧
        ⁅b 1, b 2⁆ = 0 ∧
        ⁅b 1, b 3⁆ = -b 2 ∧
        IsNilp4SemiDirectSplit b) ∧
    (ringChar F = 2 →
      (∀ M : Matrix (Fin 3) (Fin 3) F,
        M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL4 F))).range ↔
          ∃ a p b c d : F, M = mat3 a p 0 b (a + p) 0 c d 0) ∧
      Module.finrank F (derivationLieAlgebra F (StdLeibniz3 (tableL4 F))) = 5 ∧
      ∃ b : Module.Basis (Fin 5) F (derivationLieAlgebra F (StdLeibniz3 (tableL4 F))),
        derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL4 F)) (b 0) =
          mat3 1 0 0 0 1 0 0 0 0 ∧
        derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL4 F)) (b 1) =
          mat3 0 1 0 0 1 0 0 0 0 ∧
        derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL4 F)) (b 2) =
          mat3 0 0 0 1 0 0 0 0 0 ∧
        derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL4 F)) (b 3) =
          mat3 0 0 0 0 0 0 1 0 0 ∧
        derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL4 F)) (b 4) =
          mat3 0 0 0 0 0 0 0 1 0 ∧
        ⁅b 3, b 4⁆ = 0 ∧
        ⁅b 1, b 2⁆ = b 0 + b 2 ∧
        ⁅b 0, b 1⁆ = 0 ∧
        ⁅b 0, b 2⁆ = 0 ∧
        ⁅b 1, b 0 + b 2⁆ = b 0 + b 2 ∧
        ⁅b 0, b 3⁆ = b 3 ∧
        ⁅b 0, b 4⁆ = b 4 ∧
        ⁅b 1, b 3⁆ = b 4 ∧
        ⁅b 1, b 4⁆ = b 4 ∧
        ⁅b 2, b 4⁆ = b 3 ∧
        ⁅b 2, b 3⁆ = 0 ∧
        ∃ (I : LieIdeal F (derivationLieAlgebra F (StdLeibniz3 (tableL4 F))))
          (H : LieSubalgebra F (derivationLieAlgebra F (StdLeibniz3 (tableL4 F)))),
          I.toSubmodule = Submodule.span F {b 3, b 4} ∧
          H.toSubmodule = Submodule.span F {b 0, b 1, b 2} ∧
          IsLieAbelian I ∧
          IsCompl I.toSubmodule H.toSubmodule ∧
          Nonempty ((↥I ⋊⁅(LieIdeal.ad I).comp H.incl⁆ ↥H) ≃ₗ⁅F⁆
            derivationLieAlgebra F (StdLeibniz3 (tableL4 F))) ∧
          ∃ (hu : b 0 ∈ H) (hv : b 1 ∈ H) (hw : b 2 ∈ H),
            (⟨b 0, hu⟩ : ↥H) ∈ LieAlgebra.center F ↥H ∧
            IsNilpAff2PlusCenterSplit (F := F) (D := ↥H)
              (⟨b 0, hu⟩ + ⟨b 2, hw⟩) ⟨b 1, hv⟩ ⟨b 0, hu⟩) :=
  ⟨derivation_L4_char_ne_two, derivation_L4_char_two⟩

end TypeL4

/-! ### Derivation Lie algebra of `L₅(β)` -/

section TypeL5

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem beta_ne_zero_of_no_root {F : Type*} [Ring F] {β : F}
    (hβ : ¬ ∃ x : F, x ^ 2 + β = 0) : β ≠ 0 := by
  intro h0
  exact hβ ⟨0, by simp [h0]⟩

private def paramL5Reg (F : Type*) [CommRing F] (β : F) :
    (Fin 4 → F) →ₗ[F] Matrix (Fin 3) (Fin 3) F where
  toFun c := mat3 (c 0) (-β * c 1) 0 (c 1) (c 0) 0 (c 2) (c 3) (2 * c 0)
  map_add' c d := by
    rw [mat3_add, mat3_eq_iff]; simp only [Pi.add_apply]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | trivial | ring1
  map_smul' r c := by
    rw [mat3_smul, mat3_eq_iff]; simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | trivial | ring1

@[simp] private theorem paramL5Reg_apply {F : Type*} [CommRing F] (β : F) (c : Fin 4 → F) :
    paramL5Reg F β c = mat3 (c 0) (-β * c 1) 0 (c 1) (c 0) 0 (c 2) (c 3) (2 * c 0) := rfl

private theorem hmem_L5_reg {F : Type*} [CommRing F] (β : F) (c : Fin 4 → F) :
    paramL5Reg F β c ∈
      (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL5 β))).range := by
  rw [tableL5_def, mem_range_toMatrixHom_nilpTable_iff]
  simp only [paramL5Reg_apply, mat3_00, mat3_01, mat3_02, mat3_10, mat3_11, mat3_12,
    mat3_22]
  refine ⟨trivial, trivial, ?_, ?_, ?_, ?_⟩ <;> ring

private theorem hright_L5_reg {F : Type*} [Field F] {β : F}
    (hβ : ¬ ∃ x : F, x ^ 2 + β = 0) (h2 : ringChar F ≠ 2)
    (M : Matrix (Fin 3) (Fin 3) F)
    (hM : M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL5 β))).range) :
    paramL5Reg F β (nilpCoord4 0 0 1 0 2 0 2 1 M) = M := by
  rw [tableL5_def, mem_range_toMatrixHom_nilpTable_iff] at hM
  rcases hM with ⟨h02, h12, h22, h01, _, h11⟩
  have hβ0 : β ≠ 0 := beta_ne_zero_of_no_root hβ
  have ht : (2 : F) ≠ 0 := ringChar_ne_two_iff.mp h2
  have h11_eq : M 1 1 = M 0 0 := by
    have hdiff : (2 * β) * (M 0 0 - M 1 1) = 0 := by linear_combination -β * h22 + h11
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (mul_ne_zero ht hβ0))).symm
  rw [paramL5Reg_apply, nilpMat3_eq_iff_entries]
  simp only [nilpCoord4_apply, Matrix.cons_val]
  refine ⟨trivial, ?_, h02.symm, trivial, h11_eq.symm, h12.symm, trivial, trivial, ?_⟩
  · linear_combination h01
  · linear_combination -h22

private theorem hleft_L5_reg {F : Type*} [CommRing F] (β : F) (c : Fin 4 → F) :
    nilpCoord4 0 0 1 0 2 0 2 1 (paramL5Reg F β c) = c := by
  ext i; fin_cases i <;> rfl

/-- Derivation Lie algebra of `L₅(β)` (`X^2 + β` root-free) when `ringChar F ≠ 2`: matrix
realization, dimension `4`, canonical basis `u, v, w, z`, and
`(F w ⊕ F z) ⋊ (F u ⊕ F v)` decomposition. -/
theorem derivation_L5_char_ne_two {F : Type*} [Field F] (β : F)
    (hβ : ¬ ∃ x : F, x ^ 2 + β = 0) (h2 : ringChar F ≠ 2) :
    β ≠ 0 ∧
    (∀ M : Matrix (Fin 3) (Fin 3) F,
      M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL5 β))).range ↔
        ∃ a b c d : F, M = mat3 a (-β * b) 0 b a 0 c d (2 * a)) ∧
    Module.finrank F (derivationLieAlgebra F (StdLeibniz3 (tableL5 β))) = 4 ∧
    ∃ b : Module.Basis (Fin 4) F (derivationLieAlgebra F (StdLeibniz3 (tableL5 β))),
      derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL5 β)) (b 0) =
        mat3 1 0 0 0 1 0 0 0 2 ∧
      derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL5 β)) (b 1) =
        mat3 0 (-β) 0 1 0 0 0 0 0 ∧
      derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL5 β)) (b 2) =
        mat3 0 0 0 0 0 0 1 0 0 ∧
      derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL5 β)) (b 3) =
        mat3 0 0 0 0 0 0 0 1 0 ∧
      ⁅b 0, b 2⁆ = b 2 ∧
      ⁅b 0, b 3⁆ = b 3 ∧
      ⁅b 1, b 2⁆ = β • b 3 ∧
      ⁅b 1, b 3⁆ = -b 2 ∧
      IsNilp4SemiDirectSplit b := by
  let b := derivationBasisOfParam (paramL5Reg F β) (nilpCoord4 0 0 1 0 2 0 2 1)
    (hmem_L5_reg β) (hleft_L5_reg β) (hright_L5_reg hβ h2)
  have hb0 : derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL5 β)) (b 0) =
      mat3 1 0 0 0 1 0 0 0 2 := by
    rw [nilp_toMatrixHom_basis4_0]; simp
  have hb1 : derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL5 β)) (b 1) =
      mat3 0 (-β) 0 1 0 0 0 0 0 := by
    rw [nilp_toMatrixHom_basis4_1]; simp
  have hb2 : derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL5 β)) (b 2) =
      mat3 0 0 0 0 0 0 1 0 0 := by
    rw [nilp_toMatrixHom_basis4_2]; simp
  have hb3 : derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL5 β)) (b 3) =
      mat3 0 0 0 0 0 0 0 1 0 := by
    rw [nilp_toMatrixHom_basis4_3]; simp
  have h01 : ⁅b 0, b 1⁆ = 0 := by
    apply bracket_eq_of_toMatrixHom; rw [hb0, hb1, map_zero, mat3_lie, mat3_zero, mat3_eq_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  have h23 : ⁅b 2, b 3⁆ = 0 := by
    apply bracket_eq_of_toMatrixHom; rw [hb2, hb3, map_zero, mat3_lie, mat3_zero, mat3_eq_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  have h02 : ⁅b 0, b 2⁆ = b 2 := by
    apply bracket_eq_of_toMatrixHom; rw [hb0, hb2, mat3_lie, mat3_eq_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  have h03 : ⁅b 0, b 3⁆ = b 3 := by
    apply bracket_eq_of_toMatrixHom; rw [hb0, hb3, mat3_lie, mat3_eq_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  have h12 : ⁅b 1, b 2⁆ = β • b 3 := by
    apply bracket_eq_of_toMatrixHom; rw [hb1, hb2, map_smul, hb3, mat3_lie, mat3_smul, mat3_eq_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  have h13 : ⁅b 1, b 3⁆ = -b 2 := by
    apply bracket_eq_of_toMatrixHom
    rw [hb1, hb3, ← neg_one_smul F (b 2), map_smul, hb2, mat3_lie, mat3_smul, mat3_eq_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  have hb2m : b 2 ∈ Submodule.span F ({b 2, b 3} : Set _) := Submodule.subset_span (by simp)
  have hb3m : b 3 ∈ Submodule.span F ({b 2, b 3} : Set _) := Submodule.subset_span (by simp)
  refine ⟨beta_ne_zero_of_no_root hβ,
    nilpParam4_range_iff (paramL5Reg F β) (nilpCoord4 0 0 1 0 2 0 2 1)
      (fun a b c d ↦ mat3 a (-β * b) 0 b a 0 c d (2 * a))
      (fun a b c d ↦ by simp) (hmem_L5_reg β) (hright_L5_reg hβ h2),
    finrank_derivation_eq_of_param (paramL5Reg F β) (nilpCoord4 0 0 1 0 2 0 2 1)
      (hmem_L5_reg β) (hleft_L5_reg β) (hright_L5_reg hβ h2),
    b, hb0, hb1, hb2, hb3, h02, h03, h12, h13,
    isNilp4SemiDirectSplit_of_basis4 b h01 h23
      (by rw [h02]; exact hb2m) (by rw [h03]; exact hb3m)
      (by rw [h12]; exact Submodule.smul_mem _ _ hb3m)
      (by rw [h13]; exact Submodule.neg_mem _ hb2m)⟩

private def paramL5Char2 (F : Type*) [CommRing F] (β : F) :
    (Fin 5 → F) →ₗ[F] Matrix (Fin 3) (Fin 3) F where
  toFun c := mat3 (c 0) (β * c 1) 0 (c 1) (c 4) 0 (c 2) (c 3) 0
  map_add' c d := by
    rw [mat3_add, mat3_eq_iff]; simp only [Pi.add_apply]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | trivial | ring1
  map_smul' r c := by
    rw [mat3_smul, mat3_eq_iff]; simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | trivial | ring1

@[simp] private theorem paramL5Char2_apply {F : Type*} [CommRing F] (β : F) (c : Fin 5 → F) :
    paramL5Char2 F β c = mat3 (c 0) (β * c 1) 0 (c 1) (c 4) 0 (c 2) (c 3) 0 := rfl

private theorem hmem_L5_char_two {F : Type*} [Field F] (β : F) (h2 : ringChar F = 2)
    (c : Fin 5 → F) :
    paramL5Char2 F β c ∈
      (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL5 β))).range := by
  have ht : (2 : F) = 0 := two_eq_zero_iff_ringChar_eq_two.mpr h2
  rw [tableL5_def, mem_range_toMatrixHom_nilpTable_iff]
  simp only [paramL5Char2_apply, mat3_00, mat3_01, mat3_02, mat3_10, mat3_11, mat3_12,
    mat3_22]
  refine ⟨trivial, trivial, ?_, ?_, ?_, ?_⟩
  · linear_combination -(c 0) * ht
  · linear_combination -(β * c 1) * ht
  · linear_combination -(β * c 1) * ht
  · linear_combination -(β * c 4) * ht

private theorem hright_L5_char_two {F : Type*} [Field F] (β : F) (h2 : ringChar F = 2)
    (M : Matrix (Fin 3) (Fin 3) F)
    (hM : M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL5 β))).range) :
    paramL5Char2 F β (nilpCoord5 0 0 1 0 2 0 2 1 1 1 M) = M := by
  have ht : (2 : F) = 0 := two_eq_zero_iff_ringChar_eq_two.mpr h2
  rw [tableL5_def, mem_range_toMatrixHom_nilpTable_iff] at hM
  rcases hM with ⟨h02, h12, h22, h01, _, _⟩
  rw [paramL5Char2_apply, nilpMat3_eq_iff_entries]
  simp only [nilpCoord5_apply, Matrix.cons_val]
  refine ⟨trivial, ?_, h02.symm, trivial, trivial, h12.symm, trivial, trivial, ?_⟩
  · linear_combination h01 + (β * M 1 0) * ht
  · linear_combination -h22 - M 0 0 * ht

private theorem hleft_L5_char_two {F : Type*} [CommRing F] (β : F) (c : Fin 5 → F) :
    nilpCoord5 0 0 1 0 2 0 2 1 1 1 (paramL5Char2 F β c) = c := by
  ext i; fin_cases i <;> rfl

private theorem semiDirect_L5_char_two {F : Type*} [Field F] (β : F)
    (b : Module.Basis (Fin 5) F (derivationLieAlgebra F (StdLeibniz3 (tableL5 β))))
    (h23 : ⁅b 2, b 3⁆ = 0) (h01 : ⁅b 0, b 1⁆ = b 1)
    (h41 : ⁅b 4, b 1⁆ = b 1) (h04 : ⁅b 0, b 4⁆ = 0)
    (h02 : ⁅b 0, b 2⁆ = b 2) (h43 : ⁅b 4, b 3⁆ = b 3)
    (h12 : ⁅b 1, b 2⁆ = β • b 3) (h13 : ⁅b 1, b 3⁆ = b 2)
    (h03 : ⁅b 0, b 3⁆ = 0) (h42 : ⁅b 4, b 2⁆ = 0) :
    ∃ (I : LieIdeal F (derivationLieAlgebra F (StdLeibniz3 (tableL5 β))))
      (H : LieSubalgebra F (derivationLieAlgebra F (StdLeibniz3 (tableL5 β)))),
      I.toSubmodule = Submodule.span F {b 2, b 3} ∧
      H.toSubmodule = Submodule.span F {b 0, b 1, b 4} ∧
      IsLieAbelian I ∧
      IsCompl I.toSubmodule H.toSubmodule ∧
      Nonempty ((↥I ⋊⁅(LieIdeal.ad I).comp H.incl⁆ ↥H) ≃ₗ⁅F⁆
        derivationLieAlgebra F (StdLeibniz3 (tableL5 β))) := by
  have hs : b '' ({(2 : Fin 5), 3} : Set (Fin 5)) = {b 2, b 3} := by ext x; simp
  have ht_set : b '' ({(0 : Fin 5), 1, 4} : Set (Fin 5)) = {b 0, b 1, b 4} := by ext x; simp
  have hI_mem : ∀ (i : Fin 5), ∀ y ∈ b '' ({(2 : Fin 5), 3} : Set (Fin 5)),
      ⁅b i, y⁆ ∈ Submodule.span F (b '' ({(2 : Fin 5), 3} : Set (Fin 5))) := by
    rw [hs]
    have hb2m : b 2 ∈ Submodule.span F ({b 2, b 3} : Set _) := Submodule.subset_span (by simp)
    have hb3m : b 3 ∈ Submodule.span F ({b 2, b 3} : Set _) := Submodule.subset_span (by simp)
    intro i y hy
    rcases hy with rfl | rfl
    · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
      · rw [h02]; exact hb2m
      · rw [h12]; exact Submodule.smul_mem _ _ hb3m
      · simp
      · rw [← lie_skew, h23, neg_zero]; exact Submodule.zero_mem _
      · rw [h42]; exact Submodule.zero_mem _
    · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
      · rw [h03]; exact Submodule.zero_mem _
      · rw [h13]; exact hb2m
      · rw [h23]; exact Submodule.zero_mem _
      · simp
      · rw [h43]; exact hb3m
  have hH_mem : ∀ x ∈ b '' ({(0 : Fin 5), 1, 4} : Set (Fin 5)),
      ∀ y ∈ b '' ({(0 : Fin 5), 1, 4} : Set (Fin 5)),
      ⁅x, y⁆ ∈ Submodule.span F (b '' ({(0 : Fin 5), 1, 4} : Set (Fin 5))) := by
    rw [ht_set]
    have hb1m : b 1 ∈ Submodule.span F ({b 0, b 1, b 4} : Set _) := Submodule.subset_span (by simp)
    intro x hx y hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · simp
    · rw [h01]; exact hb1m
    · rw [h04]; exact Submodule.zero_mem _
    · rw [← lie_skew, h01]; exact Submodule.neg_mem _ hb1m
    · simp
    · rw [← lie_skew, h41]; exact Submodule.neg_mem _ hb1m
    · rw [← lie_skew, h04, neg_zero]; exact Submodule.zero_mem _
    · rw [h41]; exact hb1m
    · simp
  rcases semiDirect_of_basis_compl b isCompl_fin5_23_014 hI_mem hH_mem with
    ⟨hI_span, hH_span, hcompl, hsemi⟩
  let I := lieIdealOfSpan b (b '' ({(2 : Fin 5), 3} : Set (Fin 5))) hI_mem
  let H := lieSubalgebraOfSpan (b '' ({(0 : Fin 5), 1, 4} : Set (Fin 5))) hH_mem
  have hIab : IsLieAbelian I :=
    isLieAbelian_of_span I.toLieSubalgebra {b 2, b 3} (congrArg (Submodule.span F) hs)
      fun x hx y hy ↦ by
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact lie_self _
        · exact h23
        · rw [← lie_skew, h23, neg_zero]
        · exact lie_self _
  exact ⟨I, H, by rw [hI_span, hs], by rw [hH_span, ht_set], hIab, hcompl, hsemi⟩

private theorem subalg_L5_char_two {F : Type*} [Field F] (β : F)
    (b : Module.Basis (Fin 5) F (derivationLieAlgebra F (StdLeibniz3 (tableL5 β))))
    (h01 : ⁅b 0, b 1⁆ = b 1) (h04 : ⁅b 0, b 4⁆ = 0)
    (h1_04 : ⁅b 1, b 0 + b 4⁆ = 0)
    (H : LieSubalgebra F (derivationLieAlgebra F (StdLeibniz3 (tableL5 β))))
    (hH_span : H.toSubmodule = Submodule.span F {b 0, b 1, b 4}) :
    ∃ (hu : b 0 ∈ H) (hv : b 1 ∈ H) (ht_mem : b 4 ∈ H),
      (⟨b 0, hu⟩ + ⟨b 4, ht_mem⟩ : ↥H) ∈ LieAlgebra.center F ↥H ∧
      IsNilpAff2PlusCenterSplit (F := F) (D := ↥H)
        ⟨b 1, hv⟩ ⟨b 0, hu⟩ (⟨b 0, hu⟩ + ⟨b 4, ht_mem⟩) := by
  have hH_range :
      H.toSubmodule = Submodule.span F (Set.range (b ∘ (![0, 1, 4] : Fin 3 → Fin 5))) := by
    rw [hH_span]
    congr 1; ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Function.comp_apply]
    constructor
    · rintro (rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
    · rintro ⟨j, rfl⟩; fin_cases j <;> simp
  obtain ⟨bH, hbH0, hbH1, hbH2⟩ :
      ∃ bH : Module.Basis (Fin 3) F ↥H,
        (bH 0 : _) = b 0 ∧ (bH 1 : _) = b 1 ∧ (bH 2 : _) = b 4 :=
    ⟨nilpSubalgebraBasis3OfSpan b ![0, 1, 4] inj_014 H hH_range,
      coe_nilpSubalgebraBasis3OfSpan b ![0, 1, 4] inj_014 H hH_range 0,
      coe_nilpSubalgebraBasis3OfSpan b ![0, 1, 4] inj_014 H hH_range 1,
      coe_nilpSubalgebraBasis3OfSpan b ![0, 1, 4] inj_014 H hH_range 2⟩
  have hu : b 0 ∈ H := hbH0 ▸ (bH 0).2
  have hv : b 1 ∈ H := hbH1 ▸ (bH 1).2
  have ht_mem : b 4 ∈ H := hbH2 ▸ (bH 2).2
  have hu_eq : (⟨b 0, hu⟩ : ↥H) = bH 0 := Subtype.ext hbH0.symm
  have hv_eq : (⟨b 1, hv⟩ : ↥H) = bH 1 := Subtype.ext hbH1.symm
  have ht_eq : (⟨b 4, ht_mem⟩ : ↥H) = bH 2 := Subtype.ext hbH2.symm
  have hut_cent : (⟨b 0, hu⟩ + ⟨b 4, ht_mem⟩ : ↥H) ∈ LieAlgebra.center F ↥H := by
    refine mem_lieCenter_of_basis bH fun i ↦ Subtype.ext ?_
    rw [ZeroMemClass.coe_zero]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    · rw [LieSubalgebra.coe_bracket, hbH0]; exact lie_add (b 0) (b 0) (b 4) ▸
        (by rw [lie_self, h04, add_zero])
    · rw [LieSubalgebra.coe_bracket, hbH1]; exact h1_04
    · rw [LieSubalgebra.coe_bracket, hbH2]; exact lie_add (b 4) (b 0) (b 4) ▸
        (by rw [← lie_skew, h04, neg_zero, lie_self, add_zero])
  have hunit : IsUnit (mat3 (0 : F) 1 1 1 0 0 0 0 1).det := by
    rw [mat3_det]
    have hd : (0 : F) * 0 * 1 - 0 * 0 * 0 - 1 * 1 * 1 + 1 * 0 * 0 + 1 * 1 * 0 - 1 * 0 * 0 = -1 := by
      ring
    rw [hd]; exact isUnit_one.neg
  obtain ⟨bH', hbH'0, hbH'1, hbH'2⟩ :
      ∃ bH' : Module.Basis (Fin 3) F ↥H,
        bH' 0 = bH 1 ∧ bH' 1 = bH 0 ∧ bH' 2 = bH 0 + bH 2 :=
    ⟨basisOfTriple bH (bH 1) (bH 0) (bH 0 + bH 2) (mat3 0 1 1 1 0 0 0 0 1) hunit
      (by simp only [mat3_00, mat3_10, mat3_20, one_smul, zero_smul, add_zero, zero_add])
      (by simp only [mat3_01, mat3_11, mat3_21, one_smul, zero_smul, add_zero])
      (by simp only [mat3_02, mat3_12, mat3_22, one_smul, zero_smul, add_zero]),
      basisOfTriple_zero _ _ _ _ _ _ _ _ _,
      basisOfTriple_one _ _ _ _ _ _ _ _ _,
      basisOfTriple_two _ _ _ _ _ _ _ _ _⟩
  have h10' : ⁅bH' 1, bH' 0⁆ = bH' 0 := Subtype.ext <| by
    rw [hbH'0, hbH'1, LieSubalgebra.coe_bracket, hbH0, hbH1, h01]
  have h02' : ⁅bH' 0, bH' 2⁆ = 0 := Subtype.ext <| by
    rw [hbH'0, hbH'2, LieSubalgebra.coe_bracket, Submodule.coe_add, hbH0, hbH1, hbH2, h1_04,
      ZeroMemClass.coe_zero]
  have h12' : ⁅bH' 1, bH' 2⁆ = 0 := Subtype.ext <| by
    rw [hbH'1, hbH'2, LieSubalgebra.coe_bracket, Submodule.coe_add, hbH0, hbH2, lie_add,
      lie_self, h04, add_zero, ZeroMemClass.coe_zero]
  have hsplit : IsNilpAff2PlusCenterSplit (F := F) (bH' 0) (bH' 1) (bH' 2) :=
    aff2PlusCenter_of_basis3 bH' h10' h02' h12'
  rw [hbH'0, hbH'1, hbH'2, ← hu_eq, ← hv_eq, ← ht_eq] at hsplit
  exact ⟨hu, hv, ht_mem, hut_cent, hsplit⟩

private theorem split_L5_char_two {F : Type*} [Field F] (β : F)
    (b : Module.Basis (Fin 5) F (derivationLieAlgebra F (StdLeibniz3 (tableL5 β))))
    (h23 : ⁅b 2, b 3⁆ = 0) (h01 : ⁅b 0, b 1⁆ = b 1)
    (h41 : ⁅b 4, b 1⁆ = b 1) (h04 : ⁅b 0, b 4⁆ = 0)
    (h1_04 : ⁅b 1, b 0 + b 4⁆ = 0) (h02 : ⁅b 0, b 2⁆ = b 2)
    (h43 : ⁅b 4, b 3⁆ = b 3) (h12 : ⁅b 1, b 2⁆ = β • b 3)
    (h13 : ⁅b 1, b 3⁆ = b 2) (h03 : ⁅b 0, b 3⁆ = 0)
    (h42 : ⁅b 4, b 2⁆ = 0) :
    ∃ (I : LieIdeal F (derivationLieAlgebra F (StdLeibniz3 (tableL5 β))))
      (H : LieSubalgebra F (derivationLieAlgebra F (StdLeibniz3 (tableL5 β)))),
      I.toSubmodule = Submodule.span F {b 2, b 3} ∧
      H.toSubmodule = Submodule.span F {b 0, b 1, b 4} ∧
      IsLieAbelian I ∧
      IsCompl I.toSubmodule H.toSubmodule ∧
      Nonempty ((↥I ⋊⁅(LieIdeal.ad I).comp H.incl⁆ ↥H) ≃ₗ⁅F⁆
        derivationLieAlgebra F (StdLeibniz3 (tableL5 β))) ∧
      ∃ (hu : b 0 ∈ H) (hv : b 1 ∈ H) (ht_mem : b 4 ∈ H),
        (⟨b 0, hu⟩ + ⟨b 4, ht_mem⟩ : ↥H) ∈ LieAlgebra.center F ↥H ∧
        IsNilpAff2PlusCenterSplit (F := F) (D := ↥H)
          ⟨b 1, hv⟩ ⟨b 0, hu⟩ (⟨b 0, hu⟩ + ⟨b 4, ht_mem⟩) := by
  rcases semiDirect_L5_char_two β b h23 h01 h41 h04 h02 h43 h12 h13 h03 h42 with
    ⟨I, H, hI_span, hH_span, hIab, hcompl, hsemi⟩
  exact ⟨I, H, hI_span, hH_span, hIab, hcompl, hsemi,
    subalg_L5_char_two β b h01 h04 h1_04 H hH_span⟩

/-- Derivation Lie algebra of `L₅(β)` (`X^2 + β` root-free) when `ringChar F = 2`: matrix
realization, dimension `5`, canonical basis `u, v, w, z, t`
(`a, b, c, d, e`), abelian ideal `F w ⊕ F z`, subalgebra `H = F u ⊕ F v ⊕ F t` with
`[u, v] = v`, `[t, v] = v`, `u + t ∈ center(H)`, and `H = (F v ⋊ F u) ⊕ F (u + t)`. -/
theorem derivation_L5_char_two {F : Type*} [Field F] (β : F)
    (hβ : ¬ ∃ x : F, x ^ 2 + β = 0) (h2 : ringChar F = 2) :
    β ≠ 0 ∧
    (∀ M : Matrix (Fin 3) (Fin 3) F,
      M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL5 β))).range ↔
        ∃ a b c d e : F, M = mat3 a (β * b) 0 b e 0 c d 0) ∧
    Module.finrank F (derivationLieAlgebra F (StdLeibniz3 (tableL5 β))) = 5 ∧
    ∃ b : Module.Basis (Fin 5) F (derivationLieAlgebra F (StdLeibniz3 (tableL5 β))),
      derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL5 β)) (b 0) =
        mat3 1 0 0 0 0 0 0 0 0 ∧
      derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL5 β)) (b 1) =
        mat3 0 β 0 1 0 0 0 0 0 ∧
      derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL5 β)) (b 2) =
        mat3 0 0 0 0 0 0 1 0 0 ∧
      derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL5 β)) (b 3) =
        mat3 0 0 0 0 0 0 0 1 0 ∧
      derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL5 β)) (b 4) =
        mat3 0 0 0 0 1 0 0 0 0 ∧
      ⁅b 2, b 3⁆ = 0 ∧
      ⁅b 0, b 1⁆ = b 1 ∧
      ⁅b 4, b 1⁆ = b 1 ∧
      ⁅b 0, b 4⁆ = 0 ∧
      ⁅b 1, b 0 + b 4⁆ = 0 ∧
      ⁅b 0, b 2⁆ = b 2 ∧
      ⁅b 4, b 3⁆ = b 3 ∧
      ⁅b 1, b 2⁆ = β • b 3 ∧
      ⁅b 1, b 3⁆ = b 2 ∧
      ⁅b 0, b 3⁆ = 0 ∧
      ⁅b 4, b 2⁆ = 0 ∧
      ∃ (I : LieIdeal F (derivationLieAlgebra F (StdLeibniz3 (tableL5 β))))
        (H : LieSubalgebra F (derivationLieAlgebra F (StdLeibniz3 (tableL5 β)))),
        I.toSubmodule = Submodule.span F {b 2, b 3} ∧
        H.toSubmodule = Submodule.span F {b 0, b 1, b 4} ∧
        IsLieAbelian I ∧
        IsCompl I.toSubmodule H.toSubmodule ∧
        Nonempty ((↥I ⋊⁅(LieIdeal.ad I).comp H.incl⁆ ↥H) ≃ₗ⁅F⁆
          derivationLieAlgebra F (StdLeibniz3 (tableL5 β))) ∧
        ∃ (hu : b 0 ∈ H) (hv : b 1 ∈ H) (ht_mem : b 4 ∈ H),
          (⟨b 0, hu⟩ + ⟨b 4, ht_mem⟩ : ↥H) ∈ LieAlgebra.center F ↥H ∧
          IsNilpAff2PlusCenterSplit (F := F) (D := ↥H)
            ⟨b 1, hv⟩ ⟨b 0, hu⟩ (⟨b 0, hu⟩ + ⟨b 4, ht_mem⟩) := by
  have ht : (2 : F) = 0 := two_eq_zero_iff_ringChar_eq_two.mpr h2
  have hneg1 : (-1 : F) = 1 := by
    rw [eq_comm, ← sub_eq_zero, sub_neg_eq_add, one_add_one_eq_two]
    exact ht
  have hnegβ : -β = β := by
    rw [← neg_one_mul, hneg1, one_mul]
  obtain ⟨b, hb0, hb1, hb2, hb3, hb4⟩ :
      ∃ b : Module.Basis (Fin 5) F (derivationLieAlgebra F (StdLeibniz3 (tableL5 β))),
        derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL5 β)) (b 0) =
          mat3 1 0 0 0 0 0 0 0 0 ∧
        derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL5 β)) (b 1) =
          mat3 0 β 0 1 0 0 0 0 0 ∧
        derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL5 β)) (b 2) =
          mat3 0 0 0 0 0 0 1 0 0 ∧
        derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL5 β)) (b 3) =
          mat3 0 0 0 0 0 0 0 1 0 ∧
        derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL5 β)) (b 4) =
          mat3 0 0 0 0 1 0 0 0 0 :=
    ⟨derivationBasisOfParam (paramL5Char2 F β) (nilpCoord5 0 0 1 0 2 0 2 1 1 1)
      (hmem_L5_char_two β h2) (hleft_L5_char_two β) (hright_L5_char_two β h2),
      by rw [nilp_toMatrixHom_basis5]; simp,
      by rw [nilp_toMatrixHom_basis5]; simp,
      by rw [nilp_toMatrixHom_basis5]; simp,
      by rw [nilp_toMatrixHom_basis5]; simp,
      by rw [nilp_toMatrixHom_basis5]; simp⟩
  have h23 : ⁅b 2, b 3⁆ = 0 := by
    apply bracket_eq_of_toMatrixHom; rw [hb2, hb3, map_zero, mat3_lie, mat3_zero, mat3_eq_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  have h01 : ⁅b 0, b 1⁆ = b 1 := by
    apply bracket_eq_of_toMatrixHom; rw [hb0, hb1, mat3_lie, mat3_eq_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> · ring_nf; first | done | rw [hneg1]
  have h41 : ⁅b 4, b 1⁆ = b 1 := by
    apply bracket_eq_of_toMatrixHom; rw [hb4, hb1, mat3_lie, mat3_eq_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> · ring_nf; first | done | rw [hnegβ]
  have h04 : ⁅b 0, b 4⁆ = 0 := by
    apply bracket_eq_of_toMatrixHom; rw [hb0, hb4, map_zero, mat3_lie, mat3_zero, mat3_eq_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  have h1_04 : ⁅b 1, b 0 + b 4⁆ = 0 := by
    rw [lie_add, ← lie_skew, h01, ← lie_skew, h41, ← neg_add, ← two_smul F (b 1), ht, zero_smul,
      neg_zero]
  have h02 : ⁅b 0, b 2⁆ = b 2 := by
    apply bracket_eq_of_toMatrixHom; rw [hb0, hb2, mat3_lie, mat3_eq_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> · ring_nf; first | done | rw [hneg1]
  have h43 : ⁅b 4, b 3⁆ = b 3 := by
    apply bracket_eq_of_toMatrixHom; rw [hb4, hb3, mat3_lie, mat3_eq_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> · ring_nf; first | done | rw [hneg1]
  have h12 : ⁅b 1, b 2⁆ = β • b 3 := by
    apply bracket_eq_of_toMatrixHom
    rw [hb1, hb2, map_smul, hb3, mat3_lie, mat3_smul, mat3_eq_iff]
    simp only [smul_eq_mul]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> · ring_nf; first | done | rw [hnegβ]
  have h13 : ⁅b 1, b 3⁆ = b 2 := by
    apply bracket_eq_of_toMatrixHom; rw [hb1, hb3, hb2, mat3_lie, mat3_eq_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> · ring_nf; first | done | rw [hneg1]
  have h03 : ⁅b 0, b 3⁆ = 0 := by
    apply bracket_eq_of_toMatrixHom; rw [hb0, hb3, map_zero, mat3_lie, mat3_zero, mat3_eq_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  have h42 : ⁅b 4, b 2⁆ = 0 := by
    apply bracket_eq_of_toMatrixHom; rw [hb4, hb2, map_zero, mat3_lie, mat3_zero, mat3_eq_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  exact ⟨beta_ne_zero_of_no_root hβ,
    nilpParam5_range_iff (paramL5Char2 F β) (nilpCoord5 0 0 1 0 2 0 2 1 1 1)
      (fun a b c d e ↦ mat3 a (β * b) 0 b e 0 c d 0)
      (fun _ _ _ _ _ ↦ rfl) (hmem_L5_char_two β h2) (hright_L5_char_two β h2),
    finrank_derivation_eq_of_param (paramL5Char2 F β) (nilpCoord5 0 0 1 0 2 0 2 1 1 1)
      (hmem_L5_char_two β h2) (hleft_L5_char_two β) (hright_L5_char_two β h2),
    b, hb0, hb1, hb2, hb3, hb4, h23, h01, h41, h04, h1_04, h02, h43, h12, h13, h03, h42,
    split_L5_char_two β b h23 h01 h41 h04 h1_04 h02 h43 h12 h13 h03 h42⟩

/-- Combined theorem for `L₅(β)` (`X^2 + β` root-free): `β ≠ 0`,
4-dimensional `(F w ⊕ F z) ⋊ (F u ⊕ F v)` when `ringChar F ≠ 2`, and 5-dimensional
`(F w ⊕ F z) ⋊ ((F v ⋊ F u) ⊕ F (u + t))` when `ringChar F = 2`. -/
theorem derivation_L5 {F : Type*} [Field F] (β : F) (hβ : ¬ ∃ x : F, x ^ 2 + β = 0) :
    β ≠ 0 ∧
    (ringChar F ≠ 2 →
      (∀ M : Matrix (Fin 3) (Fin 3) F,
        M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL5 β))).range ↔
          ∃ a b c d : F, M = mat3 a (-β * b) 0 b a 0 c d (2 * a)) ∧
      Module.finrank F (derivationLieAlgebra F (StdLeibniz3 (tableL5 β))) = 4 ∧
      ∃ b : Module.Basis (Fin 4) F (derivationLieAlgebra F (StdLeibniz3 (tableL5 β))),
        derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL5 β)) (b 0) =
          mat3 1 0 0 0 1 0 0 0 2 ∧
        derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL5 β)) (b 1) =
          mat3 0 (-β) 0 1 0 0 0 0 0 ∧
        derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL5 β)) (b 2) =
          mat3 0 0 0 0 0 0 1 0 0 ∧
        derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL5 β)) (b 3) =
          mat3 0 0 0 0 0 0 0 1 0 ∧
        ⁅b 0, b 2⁆ = b 2 ∧
        ⁅b 0, b 3⁆ = b 3 ∧
        ⁅b 1, b 2⁆ = β • b 3 ∧
        ⁅b 1, b 3⁆ = -b 2 ∧
        IsNilp4SemiDirectSplit b) ∧
    (ringChar F = 2 →
      (∀ M : Matrix (Fin 3) (Fin 3) F,
        M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL5 β))).range ↔
          ∃ a b c d e : F, M = mat3 a (β * b) 0 b e 0 c d 0) ∧
      Module.finrank F (derivationLieAlgebra F (StdLeibniz3 (tableL5 β))) = 5 ∧
      ∃ b : Module.Basis (Fin 5) F (derivationLieAlgebra F (StdLeibniz3 (tableL5 β))),
        derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL5 β)) (b 0) =
          mat3 1 0 0 0 0 0 0 0 0 ∧
        derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL5 β)) (b 1) =
          mat3 0 β 0 1 0 0 0 0 0 ∧
        derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL5 β)) (b 2) =
          mat3 0 0 0 0 0 0 1 0 0 ∧
        derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL5 β)) (b 3) =
          mat3 0 0 0 0 0 0 0 1 0 ∧
        derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL5 β)) (b 4) =
          mat3 0 0 0 0 1 0 0 0 0 ∧
        ⁅b 2, b 3⁆ = 0 ∧
        ⁅b 0, b 1⁆ = b 1 ∧
        ⁅b 4, b 1⁆ = b 1 ∧
        ⁅b 0, b 4⁆ = 0 ∧
        ⁅b 1, b 0 + b 4⁆ = 0 ∧
        ⁅b 0, b 2⁆ = b 2 ∧
        ⁅b 4, b 3⁆ = b 3 ∧
        ⁅b 1, b 2⁆ = β • b 3 ∧
        ⁅b 1, b 3⁆ = b 2 ∧
        ⁅b 0, b 3⁆ = 0 ∧
        ⁅b 4, b 2⁆ = 0 ∧
        ∃ (I : LieIdeal F (derivationLieAlgebra F (StdLeibniz3 (tableL5 β))))
          (H : LieSubalgebra F (derivationLieAlgebra F (StdLeibniz3 (tableL5 β)))),
          I.toSubmodule = Submodule.span F {b 2, b 3} ∧
          H.toSubmodule = Submodule.span F {b 0, b 1, b 4} ∧
          IsLieAbelian I ∧
          IsCompl I.toSubmodule H.toSubmodule ∧
          Nonempty ((↥I ⋊⁅(LieIdeal.ad I).comp H.incl⁆ ↥H) ≃ₗ⁅F⁆
            derivationLieAlgebra F (StdLeibniz3 (tableL5 β))) ∧
          ∃ (hu : b 0 ∈ H) (hv : b 1 ∈ H) (ht_mem : b 4 ∈ H),
            (⟨b 0, hu⟩ + ⟨b 4, ht_mem⟩ : ↥H) ∈ LieAlgebra.center F ↥H ∧
            IsNilpAff2PlusCenterSplit (F := F) (D := ↥H)
              ⟨b 1, hv⟩ ⟨b 0, hu⟩ (⟨b 0, hu⟩ + ⟨b 4, ht_mem⟩)) :=
  ⟨beta_ne_zero_of_no_root hβ,
    fun h2 ↦ (derivation_L5_char_ne_two β hβ h2).2,
    fun h2 ↦ (derivation_L5_char_two β hβ h2).2⟩

end TypeL5

end Papers.arxiv_2609_24323.Leibniz3D
