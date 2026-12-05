module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiy Koshkin, Jaeho Lee, "Panmagic
   permutations and N-ary groups", arXiv:2606.22221, https://arxiv.org/abs/2606.22221, DOI:
   https://doi.org/10.46787/pump.v8i.4862. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Subgroup.NarySubgroup
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Papers.arxiv_2606_22221.Permutations

import Mathlib.Algebra.Group.Pointwise.Set.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Panmagic Products in Dimensions 5 and 7

Formalization of Section 4 ("Panmagic products in dimensions 5 and 7") of Sergiy Koshkin and
Jaeho Lee, "Panmagic permutations and N-ary groups", arXiv:2606.22221, in Lean with standard
axioms.

## Main declarations

* `Papers.arxiv_2606_22221.psiFive`, `Papers.arxiv_2606_22221.psiSeven`:
  the affine panmagic permutations `i ↦ 3 - 2 * i` on `ZMod 5` and `ZMod 7`, their cycle values,
  and panmagic proofs `isPanmagicPerm_psiFive` and `isPanmagicPerm_psiSeven`.
* `Papers.arxiv_2606_22221.psiFiveCoset`, `Papers.arxiv_2606_22221.psiSevenCoset`,
  `Papers.arxiv_2606_22221.psiSevenSqCoset`:
  the left cosets of `dihedralPermSubgroup` by `psiFive`, `psiSeven`, and `psiSeven ^ 2`, with
  commutation relations and set-product inclusions.
* `Papers.arxiv_2606_22221.panmagicSquareSubmodule`,
  `Papers.arxiv_2606_22221.span_permMatrix_psiFiveCoset_eq`,
  `Papers.arxiv_2606_22221.linear_relation_psiFiveCoset_unique`,
  `Papers.arxiv_2606_22221.linearIndependent_permMatrix_psiFiveCoset_erase`,
  `Papers.arxiv_2606_22221.basis_panmagicSquareSubmodule_five`,
  `Papers.arxiv_2606_22221.finrank_panmagicSquareSubmodule_five`:
  Thompson's spanning set of `5 × 5` panmagic permutation matrices, the unique linear relation
  between shift and flip-shift sums, linear independence upon deleting any element, and dimension
  `9` over any field of characteristic zero.
* `Papers.arxiv_2606_22221.isNarySubgroup_psiFiveCoset`,
  `Papers.arxiv_2606_22221.isStrictlyNary_psiFiveCoset`,
  `Papers.arxiv_2606_22221.mem_psiFiveCoset_iff_isPanmagicPerm`:
  `psiFiveCoset` is a strictly `3`-ary subgroup and exhausts all panmagic permutations in `S₅`.
* `Papers.arxiv_2606_22221.isNarySubgroup_psiSevenCoset`,
  `Papers.arxiv_2606_22221.isStrictlyNary_psiSevenCoset`,
  `Papers.arxiv_2606_22221.isNarySubgroup_psiSevenSqCoset`,
  `Papers.arxiv_2606_22221.isStrictlyNary_psiSevenSqCoset`,
  `Papers.arxiv_2606_22221.mem_psiSevenCoset_union_psiSevenSqCoset_iff_isPanmagicPerm`,
  `Papers.arxiv_2606_22221.not_isClosedUnderNaryMul_psiSeven_union`:
  `psiSevenCoset` and `psiSevenSqCoset` are strictly `4`-ary subgroups whose union exhausts all
  panmagic permutations in `S₇` yet fails to be closed under `N`-ary multiplication for all
  `N ≥ 2`.
* `Papers.arxiv_2606_22221.normal_dihedral_subgroupOf_postCover_five`,
  `Papers.arxiv_2606_22221.normal_dihedral_subgroupOf_postCover_seven`:
  normality of `dihedralPermSubgroup n` in the Post cover `Set.postCover` for `n = 5` and `n = 7`.

## Source correspondence

* Section 4 (`n = 5` permutation and coset): `psiFive`, `psiFive_cycle_vals`,
  `isPanmagicPerm_psiFive`, `psiFiveCoset`, `mem_psiFiveCoset_iff_exists_shift_or_flip`.
* Section 4 (Thompson's `5 × 5` span, relation, and dimension): `panmagicSquareSubmodule`,
  `sum_permMatrix_psiFive_shift_eq_ones`, `sum_permMatrix_psiFive_flip_shift_eq_ones`,
  `permMatrix_mem_panmagicSquareSubmodule_five`, `span_permMatrix_psiFiveCoset_eq`,
  `linear_relation_psiFiveCoset_unique`, `linearIndependent_permMatrix_psiFiveCoset_erase`,
  `basis_panmagicSquareSubmodule_five`, `finrank_panmagicSquareSubmodule_five`.
* Section 4 (`n = 5` relations and ternary closure): `flipPerm_mul_psiFive`,
  `shiftPerm_mul_psiFive`, `psiFive_sq`, `dihedral_mul_psiFiveCoset`, `psiFiveCoset_mul_dihedral`,
  `psiFiveCoset_mul_psiFiveCoset_subset`, `isNarySubgroup_psiFiveCoset`,
  `isStrictlyNary_psiFiveCoset`, `mem_psiFiveCoset_iff_isPanmagicPerm`.
* Section 4 (`n = 7` relations, quaternary closure, and union): `psiSeven`,
  `psiSeven_cycle_vals`, `isPanmagicPerm_psiSeven`, `psiSevenCoset`, `psiSevenSqCoset`,
  `flipPerm_mul_psiSeven`, `shiftPerm_mul_psiSeven`, `psiSeven_sq_notMem_dihedral`, `psiSeven_cube`,
  `isNarySubgroup_psiSevenCoset`, `isStrictlyNary_psiSevenCoset`,
  `isNarySubgroup_psiSevenSqCoset`, `isStrictlyNary_psiSevenSqCoset`,
  `mem_psiSevenCoset_union_psiSevenSqCoset_iff_isPanmagicPerm`,
  `not_isClosedUnderNaryMul_psiSeven_union`, `not_isNarySubgroup_psiSeven_union`.
* Section 4 (Post cover and normality of `D_n`): `postCover_psiFiveCoset_eq_closure`,
  `normal_dihedral_subgroupOf_postCover_five`, `postCover_psiSevenCoset_eq_closure`,
  `normal_dihedral_subgroupOf_postCover_seven`.

## Formalization Notes

* In Section 4 of `arXiv:2606.22221`, for `n = 7` with `ψ(i) = 3 - 2i`, the source writes that
  "the commutation relations for `φ, ψ` and `κ, ψ` remain the same" as for `n = 5` (namely
  `φ ψ = ψ φ κ` and `κ ψ = ψ κ^2`). In `ZMod 7`, however, `(φ ψ)(0) = 5` whereas
  `(ψ φ κ)(0) = 3`, and `(κ ψ)(0) = 4` whereas `(ψ κ^2)(0) = 6`. The exact relations in `ZMod 7`
  are `φ ψ = ψ φ κ^2` and `κ ψ = ψ κ^3` (formalized in `flipPerm_mul_psiSeven` and
  `shiftPerm_mul_psiSeven`, with inequalities `flipPerm_mul_psiSeven_ne` and
  `shiftPerm_mul_psiSeven_ne`). All qualitative coset, `4`-ary subgroup, and Post cover normality
  conclusions in Section 4 remain valid because both relations still push `ψ` to the left of
  `D_7`.
-/

public section

namespace Papers.arxiv_2606_22221

open Equiv Matrix
open scoped Pointwise

/-! ### 1. Special panmagic permutations in dimensions 5 and 7 and their cosets -/

private lemma isPanmagicPerm_affine {n : ℕ} [NeZero n] (σ : Equiv.Perm (ZMod n))
    (a b : ZMod n) (hσ : ∀ i, σ i = a + b * i)
    (u₁ u₂ : ZMod n) (hu₁ : u₁ * (b - 1) = 1) (hu₂ : u₂ * (b + 1) = 1) :
    IsPanmagicPerm σ := by
  rw [isPanmagicPerm_iff_injective_sub_add]
  refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · dsimp only at hij
    have h : (b - 1) * i = (b - 1) * j := by
      calc (b - 1) * i = (σ i - i) - a := by rw [hσ i]; ring
        _ = (b - 1) * j := by rw [hij, hσ j]; ring
    calc i = u₁ * ((b - 1) * i) := by rw [← mul_assoc, hu₁, one_mul]
      _ = j := by rw [h, ← mul_assoc, hu₁, one_mul]
  · dsimp only at hij
    have h : (b + 1) * i = (b + 1) * j := by
      calc (b + 1) * i = (σ i + i) - a := by rw [hσ i]; ring
        _ = (b + 1) * j := by rw [hij, hσ j]; ring
    calc i = u₂ * ((b + 1) * i) := by rw [← mul_assoc, hu₂, one_mul]
      _ = j := by rw [h, ← mul_assoc, hu₂, one_mul]

/-- The special panmagic permutation on `ZMod 5` sending `i` to `3 - 2 * i`. -/
@[expose] def psiFive : Equiv.Perm (ZMod 5) where
  toFun i := 3 - 2 * i
  invFun i := 4 - 3 * i
  left_inv := by decide
  right_inv := by decide

theorem psiFive_def (i : ZMod 5) : psiFive i = 3 - 2 * i := rfl
@[simp, grind =] theorem psiFive_apply (i : ZMod 5) : psiFive i = 3 - 2 * i := rfl
@[simp, grind =] theorem psiFive_symm_apply (i : ZMod 5) : psiFive.symm i = 4 - 3 * i := rfl

/-- Cycle values of `psiFive`, corresponding to `(1)(2 4 5 3)` with `0` representing `5`. -/
theorem psiFive_cycle_vals :
    psiFive 1 = 1 ∧ psiFive 2 = 4 ∧ psiFive 4 = 0 ∧ psiFive 0 = 3 ∧ psiFive 3 = 2 := by
  decide

/-- `psiFive` is a panmagic permutation of `ZMod 5`. -/
theorem isPanmagicPerm_psiFive : IsPanmagicPerm psiFive :=
  isPanmagicPerm_affine psiFive 3 (-2) (fun _ ↦ by simp; ring) 3 4 (by decide) (by decide)

/-- The special panmagic permutation on `ZMod 7` sending `i` to `3 - 2 * i`. -/
@[expose] def psiSeven : Equiv.Perm (ZMod 7) where
  toFun i := 3 - 2 * i
  invFun i := 5 - 4 * i
  left_inv := by decide
  right_inv := by decide

theorem psiSeven_def (i : ZMod 7) : psiSeven i = 3 - 2 * i := rfl
@[simp, grind =] theorem psiSeven_apply (i : ZMod 7) : psiSeven i = 3 - 2 * i := rfl
@[simp, grind =] theorem psiSeven_symm_apply (i : ZMod 7) : psiSeven.symm i = 5 - 4 * i := rfl

/-- Cycle values of `psiSeven`, corresponding to `(1)(2 6 5 7 3 4)` with `0` representing `7`. -/
theorem psiSeven_cycle_vals :
    psiSeven 1 = 1 ∧ psiSeven 2 = 6 ∧ psiSeven 6 = 5 ∧ psiSeven 5 = 0 ∧
      psiSeven 0 = 3 ∧ psiSeven 3 = 4 ∧ psiSeven 4 = 2 := by
  decide

/-- `psiSeven` is a panmagic permutation of `ZMod 7`. -/
theorem isPanmagicPerm_psiSeven : IsPanmagicPerm psiSeven :=
  isPanmagicPerm_affine psiSeven 3 (-2) (fun _ ↦ by simp; ring) 2 6 (by decide) (by decide)

private lemma mem_leftCoset_iff_exists_shift_or_flip {n : ℕ} [NeZero n]
    (g σ : Equiv.Perm (ZMod n)) :
    σ ∈ (fun δ ↦ g * δ) '' (dihedralPermSubgroup n : Set (Equiv.Perm (ZMod n))) ↔
      (∃ i : Fin n, σ = g * shiftPerm n ^ i.val) ∨
        (∃ i : Fin n, σ = g * flipPerm n * shiftPerm n ^ i.val) := by
  constructor
  · rintro ⟨δ, hδ, rfl⟩
    rw [SetLike.mem_coe, mem_dihedralPermSubgroup_iff] at hδ
    rcases hδ with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact Or.inl ⟨⟨k.val, k.val_lt⟩, rfl⟩
    · exact Or.inr ⟨⟨k.val, k.val_lt⟩, by rw [mul_assoc]⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨shiftPerm n ^ i.val, pow_mem (shiftPerm_mem_dihedralPermSubgroup n) i.val, rfl⟩
    · exact ⟨flipPerm n * shiftPerm n ^ i.val, mul_mem (flipPerm_mem_dihedralPermSubgroup n)
        (pow_mem (shiftPerm_mem_dihedralPermSubgroup n) i.val), (mul_assoc _ _ _).symm⟩

/-- The left coset `ψ D₅` of the dihedral subgroup in `Equiv.Perm (ZMod 5)`. -/
@[expose] def psiFiveCoset : Set (Equiv.Perm (ZMod 5)) :=
  (fun δ ↦ psiFive * δ) '' (dihedralPermSubgroup 5 : Set (Equiv.Perm (ZMod 5)))

theorem psiFiveCoset_def :
    psiFiveCoset =
      (fun δ ↦ psiFive * δ) '' (dihedralPermSubgroup 5 : Set (Equiv.Perm (ZMod 5))) := rfl

@[simp, grind =] theorem mem_psiFiveCoset_iff {σ : Equiv.Perm (ZMod 5)} :
    σ ∈ psiFiveCoset ↔ ∃ δ ∈ dihedralPermSubgroup 5, psiFive * δ = σ := Iff.rfl

theorem psiFive_mem_psiFiveCoset : psiFive ∈ psiFiveCoset := ⟨1, one_mem _, mul_one _⟩

theorem mem_psiFiveCoset_iff_exists_shift_or_flip {σ : Equiv.Perm (ZMod 5)} :
    σ ∈ psiFiveCoset ↔
      (∃ i : Fin 5, σ = psiFive * shiftPerm 5 ^ i.val) ∨
        (∃ i : Fin 5, σ = psiFive * flipPerm 5 * shiftPerm 5 ^ i.val) :=
  mem_leftCoset_iff_exists_shift_or_flip psiFive σ

/-- The left coset `ψ D₇` of the dihedral subgroup in `Equiv.Perm (ZMod 7)`. -/
@[expose] def psiSevenCoset : Set (Equiv.Perm (ZMod 7)) :=
  (fun δ ↦ psiSeven * δ) '' (dihedralPermSubgroup 7 : Set (Equiv.Perm (ZMod 7)))

theorem psiSevenCoset_def :
    psiSevenCoset =
      (fun δ ↦ psiSeven * δ) '' (dihedralPermSubgroup 7 : Set (Equiv.Perm (ZMod 7))) := rfl

@[simp, grind =] theorem mem_psiSevenCoset_iff {σ : Equiv.Perm (ZMod 7)} :
    σ ∈ psiSevenCoset ↔ ∃ δ ∈ dihedralPermSubgroup 7, psiSeven * δ = σ := Iff.rfl

theorem psiSeven_mem_psiSevenCoset : psiSeven ∈ psiSevenCoset := ⟨1, one_mem _, mul_one _⟩

theorem mem_psiSevenCoset_iff_exists_shift_or_flip {σ : Equiv.Perm (ZMod 7)} :
    σ ∈ psiSevenCoset ↔
      (∃ i : Fin 7, σ = psiSeven * shiftPerm 7 ^ i.val) ∨
        (∃ i : Fin 7, σ = psiSeven * flipPerm 7 * shiftPerm 7 ^ i.val) :=
  mem_leftCoset_iff_exists_shift_or_flip psiSeven σ

/-- The left coset `ψ² D₇` of the dihedral subgroup in `Equiv.Perm (ZMod 7)`. -/
@[expose] def psiSevenSqCoset : Set (Equiv.Perm (ZMod 7)) :=
  (fun δ ↦ psiSeven ^ 2 * δ) '' (dihedralPermSubgroup 7 : Set (Equiv.Perm (ZMod 7)))

theorem psiSevenSqCoset_def :
    psiSevenSqCoset =
      (fun δ ↦ psiSeven ^ 2 * δ) '' (dihedralPermSubgroup 7 : Set (Equiv.Perm (ZMod 7))) := rfl

@[simp, grind =] theorem mem_psiSevenSqCoset_iff {σ : Equiv.Perm (ZMod 7)} :
    σ ∈ psiSevenSqCoset ↔ ∃ δ ∈ dihedralPermSubgroup 7, psiSeven ^ 2 * δ = σ := Iff.rfl

theorem psiSeven_sq_mem_psiSevenSqCoset : psiSeven ^ 2 ∈ psiSevenSqCoset :=
  ⟨1, one_mem _, mul_one _⟩

/-! ### 2. Commutation relations for `n = 5` and `n = 7` -/

private lemma notMem_dihedral_of_val_ne {n : ℕ} {σ : Equiv.Perm (ZMod n)}
    (hsub : σ 1 - 1 ≠ σ 0 - 0) (hadd : σ 1 + 1 ≠ σ 0 + 0) :
    σ ∉ dihedralPermSubgroup n := by
  rw [isDihedralPerm_iff_sub_or_add_const]
  rintro (⟨c, hc⟩ | ⟨c, hc⟩)
  · exact hsub ((hc 1).trans (hc 0).symm)
  · exact hadd ((hc 1).trans (hc 0).symm)

private lemma inv_conj_mem_dihedral_of {n : ℕ} {ψ : Equiv.Perm (ZMod n)}
    (hflip : ψ⁻¹ * flipPerm n * ψ ∈ dihedralPermSubgroup n)
    (hshift : ψ⁻¹ * shiftPerm n * ψ ∈ dihedralPermSubgroup n)
    {δ : Equiv.Perm (ZMod n)} (hδ : δ ∈ dihedralPermSubgroup n) :
    ψ⁻¹ * δ * ψ ∈ dihedralPermSubgroup n := by
  induction hδ using Subgroup.closure_induction with
  | mem τ hτ => rcases hτ with rfl | rfl <;> assumption
  | one => simp
  | mul a b _ _ iha ihb =>
    rw [show ψ⁻¹ * (a * b) * ψ = (ψ⁻¹ * a * ψ) * (ψ⁻¹ * b * ψ) by group]
    exact mul_mem iha ihb
  | inv a _ iha =>
    rw [show ψ⁻¹ * a⁻¹ * ψ = (ψ⁻¹ * a * ψ)⁻¹ by group]; exact inv_mem iha

/-- Commutation relation between `flipPerm 5` and `psiFive`. -/
theorem flipPerm_mul_psiFive : flipPerm 5 * psiFive = psiFive * flipPerm 5 * shiftPerm 5 := by
  ext i; fin_cases i <;> decide

/-- Commutation relation between `shiftPerm 5` and `psiFive`. -/
theorem shiftPerm_mul_psiFive : shiftPerm 5 * psiFive = psiFive * shiftPerm 5 ^ 2 := by
  ext i; fin_cases i <;> decide

/-- Square of `psiFive` expressed in `dihedralPermSubgroup 5`. -/
theorem psiFive_sq : psiFive ^ 2 = flipPerm 5 * shiftPerm 5 ^ 4 := by ext i; fin_cases i <;> decide

theorem psiFive_sq_mem_dihedral : psiFive ^ 2 ∈ dihedralPermSubgroup 5 := by
  rw [psiFive_sq]
  exact mul_mem (flipPerm_mem_dihedralPermSubgroup 5)
    (pow_mem (shiftPerm_mem_dihedralPermSubgroup 5) 4)

theorem psiFive_notMem_dihedral : psiFive ∉ dihedralPermSubgroup 5 :=
  notMem_dihedral_of_val_ne (by decide) (by decide)

theorem psiFive_inv_conj_mem_dihedral {δ : Equiv.Perm (ZMod 5)}
    (hδ : δ ∈ dihedralPermSubgroup 5) :
    psiFive⁻¹ * δ * psiFive ∈ dihedralPermSubgroup 5 :=
  inv_conj_mem_dihedral_of
    (by rw [show psiFive⁻¹ * flipPerm 5 * psiFive = flipPerm 5 * shiftPerm 5 by
          rw [mul_assoc, flipPerm_mul_psiFive, ← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul]]
        exact mul_mem (flipPerm_mem_dihedralPermSubgroup 5) (shiftPerm_mem_dihedralPermSubgroup 5))
    (by rw [show psiFive⁻¹ * shiftPerm 5 * psiFive = shiftPerm 5 ^ 2 by
          rw [mul_assoc, shiftPerm_mul_psiFive, ← mul_assoc, inv_mul_cancel, one_mul]]
        exact pow_mem (shiftPerm_mem_dihedralPermSubgroup 5) 2)
    hδ

theorem psiFive_conj_mem_dihedral {δ : Equiv.Perm (ZMod 5)}
    (hδ : δ ∈ dihedralPermSubgroup 5) :
    psiFive * δ * psiFive⁻¹ ∈ dihedralPermSubgroup 5 := by
  rw [show psiFive * δ * psiFive⁻¹ =
    psiFive⁻¹ * (psiFive ^ 2 * δ * (psiFive ^ 2)⁻¹) * psiFive by rw [pow_two]; group]
  exact psiFive_inv_conj_mem_dihedral
    (mul_mem (mul_mem psiFive_sq_mem_dihedral hδ) (inv_mem psiFive_sq_mem_dihedral))

/-- Exact commutation relation between `flipPerm 7` and `psiSeven` in `ZMod 7`. -/
theorem flipPerm_mul_psiSeven :
    flipPerm 7 * psiSeven = psiSeven * flipPerm 7 * shiftPerm 7 ^ 2 := by
  ext i; fin_cases i <;> decide

/-- Counterexample showing `flipPerm 7 * psiSeven ≠ psiSeven * flipPerm 7 * shiftPerm 7`
(the exponent `1` stated in Section 4 of `arXiv:2606.22221` evaluates to `3 ≠ 5` at `0`). -/
theorem flipPerm_mul_psiSeven_ne : flipPerm 7 * psiSeven ≠ psiSeven * flipPerm 7 * shiftPerm 7 :=
  fun h ↦ absurd (DFunLike.congr_fun h 0) (by decide)

/-- Exact commutation relation between `shiftPerm 7` and `psiSeven` in `ZMod 7`. -/
theorem shiftPerm_mul_psiSeven : shiftPerm 7 * psiSeven = psiSeven * shiftPerm 7 ^ 3 := by
  ext i; fin_cases i <;> decide

/-- Counterexample showing `shiftPerm 7 * psiSeven ≠ psiSeven * shiftPerm 7 ^ 2`
(the exponent `2` stated in Section 4 of `arXiv:2606.22221` evaluates to `6 ≠ 4` at `0`). -/
theorem shiftPerm_mul_psiSeven_ne : shiftPerm 7 * psiSeven ≠ psiSeven * shiftPerm 7 ^ 2 :=
  fun h ↦ absurd (DFunLike.congr_fun h 0) (by decide)

theorem psiSeven_notMem_dihedral : psiSeven ∉ dihedralPermSubgroup 7 :=
  notMem_dihedral_of_val_ne (by decide) (by decide)

/-- `psiSeven ^ 2` does not belong to `dihedralPermSubgroup 7`. -/
theorem psiSeven_sq_notMem_dihedral : psiSeven ^ 2 ∉ dihedralPermSubgroup 7 :=
  notMem_dihedral_of_val_ne (by decide) (by decide)

/-- Cube of `psiSeven` expressed in `dihedralPermSubgroup 7`. -/
theorem psiSeven_cube : psiSeven ^ 3 = flipPerm 7 * shiftPerm 7 ^ 6 := by
  ext i; fin_cases i <;> decide

theorem psiSeven_cube_mem_dihedral : psiSeven ^ 3 ∈ dihedralPermSubgroup 7 := by
  rw [psiSeven_cube]
  exact mul_mem (flipPerm_mem_dihedralPermSubgroup 7)
    (pow_mem (shiftPerm_mem_dihedralPermSubgroup 7) 6)

theorem psiSeven_inv_conj_mem_dihedral {δ : Equiv.Perm (ZMod 7)}
    (hδ : δ ∈ dihedralPermSubgroup 7) :
    psiSeven⁻¹ * δ * psiSeven ∈ dihedralPermSubgroup 7 :=
  inv_conj_mem_dihedral_of
    (by rw [show psiSeven⁻¹ * flipPerm 7 * psiSeven = flipPerm 7 * shiftPerm 7 ^ 2 by
          rw [mul_assoc, flipPerm_mul_psiSeven, ← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul]]
        exact mul_mem (flipPerm_mem_dihedralPermSubgroup 7)
          (pow_mem (shiftPerm_mem_dihedralPermSubgroup 7) 2))
    (by rw [show psiSeven⁻¹ * shiftPerm 7 * psiSeven = shiftPerm 7 ^ 3 by
          rw [mul_assoc, shiftPerm_mul_psiSeven, ← mul_assoc, inv_mul_cancel, one_mul]]
        exact pow_mem (shiftPerm_mem_dihedralPermSubgroup 7) 3)
    hδ

theorem psiSeven_conj_mem_dihedral {δ : Equiv.Perm (ZMod 7)}
    (hδ : δ ∈ dihedralPermSubgroup 7) :
    psiSeven * δ * psiSeven⁻¹ ∈ dihedralPermSubgroup 7 := by
  have h1 := psiSeven_inv_conj_mem_dihedral (psiSeven_inv_conj_mem_dihedral hδ)
  rw [show psiSeven * δ * psiSeven⁻¹ =
    psiSeven ^ 3 * (psiSeven⁻¹ * (psiSeven⁻¹ * δ * psiSeven) * psiSeven) *
      (psiSeven ^ 3)⁻¹ by rw [pow_three]; group]
  exact mul_mem (mul_mem psiSeven_cube_mem_dihedral h1) (inv_mem psiSeven_cube_mem_dihedral)

/-! ### 3. Thompson's 5×5 panmagic square space, linear relation, and 9-dimensional basis -/

/-- The `K`-submodule of `n × n` panmagic squares over a field `K`. -/
@[expose] def panmagicSquareSubmodule (n : ℕ) (K : Type*) [NeZero n] [Field K] :
    Submodule K (Matrix (ZMod n) (ZMod n) K) where
  carrier := {A | ∃ s : K, IsPanmagic A s}
  zero_mem' := ⟨0, ⟨fun _ ↦ by simp, fun _ ↦ by simp⟩, fun _ ↦ by simp, fun _ ↦ by simp⟩
  add_mem' := by
    rintro A B ⟨s, hs⟩ ⟨t, ht⟩
    exact ⟨s + t, ⟨fun i ↦ by simp [Finset.sum_add_distrib, hs.1.1 i, ht.1.1 i],
        fun j ↦ by simp [Finset.sum_add_distrib, hs.1.2 j, ht.1.2 j]⟩,
      fun k ↦ by simp [Finset.sum_add_distrib, hs.2.1 k, ht.2.1 k],
      fun k ↦ by simp [Finset.sum_add_distrib, hs.2.2 k, ht.2.2 k]⟩
  smul_mem' := by
    rintro c A ⟨s, hs⟩
    exact ⟨c * s, ⟨fun i ↦ by simp [← Finset.mul_sum, hs.1.1 i],
        fun j ↦ by simp [← Finset.mul_sum, hs.1.2 j]⟩,
      fun k ↦ by simp [← Finset.mul_sum, hs.2.1 k], fun k ↦ by simp [← Finset.mul_sum, hs.2.2 k]⟩

theorem panmagicSquareSubmodule_def (n : ℕ) (K : Type*) [NeZero n] [Field K] :
    (panmagicSquareSubmodule n K : Set (Matrix (ZMod n) (ZMod n) K)) =
      {A | ∃ s : K, IsPanmagic A s} := rfl

@[simp, grind =] theorem mem_panmagicSquareSubmodule_iff {n : ℕ} {K : Type*} [NeZero n] [Field K]
    {A : Matrix (ZMod n) (ZMod n) K} :
    A ∈ panmagicSquareSubmodule n K ↔ ∃ s : K, IsPanmagic A s := Iff.rfl

private theorem isPanmagic_permMatrix_of_isPanmagicPerm {n : ℕ} {R : Type*} [NeZero n]
    [Semiring R] {σ : Equiv.Perm (ZMod n)} (hσ : IsPanmagicPerm σ) :
    IsPanmagic (permMatrix (R := R) σ) 1 := by
  have hcast : ∀ p : Prop, [Decidable p] →
      (if p then (1 : R) else 0) = ((if p then (1 : ℕ) else 0 : ℕ) : R) := by
    intro p _; split_ifs <;> simp
  refine ⟨isSemimagic_permMatrix σ, fun k ↦ ?_, fun k ↦ ?_⟩
  · rw [show (∑ i : ZMod n, permMatrix (R := R) σ (i + k) i) =
        ((∑ i : ZMod n, permMatrix (R := ℕ) σ (i + k) i : ℕ) : R) by
      simp only [permMatrix_apply, Nat.cast_sum]
      exact Finset.sum_congr rfl fun i _ ↦ hcast _, hσ.2.1 k, Nat.cast_one]
  · rw [show (∑ i : ZMod n, permMatrix (R := R) σ (k - i) i) =
        ((∑ i : ZMod n, permMatrix (R := ℕ) σ (k - i) i : ℕ) : R) by
      simp only [permMatrix_apply, Nat.cast_sum]
      exact Finset.sum_congr rfl fun i _ ↦ hcast _, hσ.2.2 k, Nat.cast_one]

/-- Every permutation in `psiFiveCoset` has a panmagic permutation matrix over `K`. -/
theorem permMatrix_mem_panmagicSquareSubmodule_five {K : Type*} [Field K]
    {σ : Equiv.Perm (ZMod 5)} (hσ : σ ∈ psiFiveCoset) :
    permMatrix (R := K) σ ∈ panmagicSquareSubmodule 5 K := by
  rw [mem_psiFiveCoset_iff] at hσ
  rcases hσ with ⟨δ, hδ, rfl⟩
  have hpan : IsPanmagicPerm (psiFive * δ) := by
    rw [isPanmagicPerm_def, permMatrix_mul, isPanmagic_mul_permMatrix_iff hδ]
    exact isPanmagicPerm_psiFive
  exact ⟨1, isPanmagic_permMatrix_of_isPanmagicPerm hpan⟩

private lemma psiFive_shift_unique_hit (r c : ZMod 5) :
    ∃! i : Fin 5, (psiFive * shiftPerm 5 ^ i.val) c = r := by
  have h6 : (6 : ZMod 5) = 1 := by decide
  refine ⟨⟨(3 * (3 - 2 * c - r)).val, ZMod.val_lt _⟩, ?_, fun j hj ↦ ?_⟩
  · simp only [Equiv.Perm.mul_apply, shiftPerm_pow_apply, psiFive_apply, ZMod.natCast_zmod_val]
    calc 3 - 2 * (c + 3 * (3 - 2 * c - r)) = 3 - 2 * c - 6 * (3 - 2 * c - r) := by ring
      _ = r := by rw [h6]; ring
  · simp only [Equiv.Perm.mul_apply, shiftPerm_pow_apply, psiFive_apply] at hj
    ext; rw [← ZMod.val_natCast_of_lt j.isLt, show (j.val : ZMod 5) = 3 * (3 - 2 * c - r) from
      calc (j.val : ZMod 5) = 6 * (j.val : ZMod 5) := by rw [h6, one_mul]
        _ = 3 * (3 - 2 * c - (3 - 2 * (c + (j.val : ZMod 5)))) := by ring
        _ = 3 * (3 - 2 * c - r) := by rw [hj]]

private lemma psiFive_flip_shift_unique_hit (r c : ZMod 5) :
    ∃! i : Fin 5, (psiFive * flipPerm 5 * shiftPerm 5 ^ i.val) c = r := by
  have h6 : (6 : ZMod 5) = 1 := by decide
  refine ⟨⟨(3 * (r - 1 - 2 * c)).val, ZMod.val_lt _⟩, ?_, fun j hj ↦ ?_⟩
  · simp only [Equiv.Perm.mul_apply, shiftPerm_pow_apply, flipPerm_apply, psiFive_apply,
      ZMod.natCast_zmod_val]
    calc 3 - 2 * (1 - (c + 3 * (r - 1 - 2 * c))) = 1 + 2 * c + 6 * (r - 1 - 2 * c) := by ring
      _ = r := by rw [h6]; ring
  · simp only [Equiv.Perm.mul_apply, shiftPerm_pow_apply, flipPerm_apply, psiFive_apply] at hj
    ext; rw [← ZMod.val_natCast_of_lt j.isLt, show (j.val : ZMod 5) = 3 * (r - 1 - 2 * c) from
      calc (j.val : ZMod 5) = 6 * (j.val : ZMod 5) := by rw [h6, one_mul]
        _ = 3 * ((3 - 2 * (1 - (c + (j.val : ZMod 5)))) - 1 - 2 * c) := by ring
        _ = 3 * (r - 1 - 2 * c) := by rw [hj]]

private lemma sum_permMatrix_eq_ones {K : Type*} [Field K] {n : ℕ}
    (f : Fin n → Equiv.Perm (ZMod n)) (huniq : ∀ r c : ZMod n, ∃! i : Fin n, f i c = r) :
    (∑ i : Fin n, permMatrix (R := K) (f i)) = Matrix.of (fun _ _ ↦ (1 : K)) := by
  ext r c; rw [Matrix.sum_apply, Matrix.of_apply]
  obtain ⟨i₀, hi₀, hu⟩ := huniq r c
  rw [Finset.sum_eq_single i₀]
  · rw [permMatrix_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hi₀ h)]
  · intro i _ hne; rw [permMatrix_apply, ite_eq_right_iff.mpr (fun h ↦ absurd (hu i h) hne)]
  · simp

private lemma sum_smul_permMatrix_apply_eq {K : Type*} [Field K] {n : ℕ}
    (a : Fin n → K) (f : Fin n → Equiv.Perm (ZMod n)) {r c : ZMod n} {i₀ : Fin n}
    (hi₀ : f i₀ c = r) (hu : ∀ i : Fin n, f i c = r → i = i₀) :
    (∑ i : Fin n, (a i • permMatrix (R := K) (f i)) r c) = a i₀ := by
  rw [Finset.sum_eq_single i₀]
  · rw [Matrix.smul_apply, smul_eq_mul, permMatrix_apply,
      ite_eq_left_iff.mpr (fun h ↦ absurd hi₀ h), mul_one]
  · intro i _ hne; rw [Matrix.smul_apply, smul_eq_mul, permMatrix_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd (hu i h) hne), mul_zero]
  · simp

/-- The five shift-coset permutation matrices `P_{ψ κ^i}` sum to the all-ones matrix. -/
theorem sum_permMatrix_psiFive_shift_eq_ones {K : Type*} [Field K] :
    (∑ i : Fin 5, permMatrix (R := K) (psiFive * shiftPerm 5 ^ i.val)) =
      Matrix.of (fun _ _ ↦ (1 : K)) :=
  sum_permMatrix_eq_ones _ psiFive_shift_unique_hit

/-- The five flip-shift-coset permutation matrices `P_{ψ φ κ^i}` sum to the all-ones matrix. -/
theorem sum_permMatrix_psiFive_flip_shift_eq_ones {K : Type*} [Field K] :
    (∑ i : Fin 5, permMatrix (R := K) (psiFive * flipPerm 5 * shiftPerm 5 ^ i.val)) =
      Matrix.of (fun _ _ ↦ (1 : K)) :=
  sum_permMatrix_eq_ones _ psiFive_flip_shift_unique_hit

/-- The unique linear relation between the shift and flip-shift halves of `psiFiveCoset`. -/
theorem sum_permMatrix_psiFive_shift_eq_flip_shift {K : Type*} [Field K] :
    (∑ i : Fin 5, permMatrix (R := K) (psiFive * shiftPerm 5 ^ i.val)) =
      ∑ i : Fin 5, permMatrix (R := K) (psiFive * flipPerm 5 * shiftPerm 5 ^ i.val) :=
  sum_permMatrix_psiFive_shift_eq_ones.trans sum_permMatrix_psiFive_flip_shift_eq_ones.symm

private lemma zmod5_six_lines_indicator (dr dc : ZMod 5) :
    (if dr = 0 then (1 : ℕ) else 0) + (if dc = 0 then 1 else 0) +
        (if dr - dc = 0 then 1 else 0) + (if dr + dc = 0 then 1 else 0) +
        (if dr + 2 * dc = 0 then 1 else 0) + (if dr - 2 * dc = 0 then 1 else 0) =
      1 + if dr = 0 ∧ dc = 0 then 5 else 0 := by
  fin_cases dr <;> fin_cases dc <;> decide

private lemma sum_eval_eq_double_sum {K : Type*} [Semiring K]
    (A : Matrix (ZMod 5) (ZMod 5) K) (f : ZMod 5 → ZMod 5) :
    (∑ c : ZMod 5, A (f c) c) =
      ∑ r : ZMod 5, ∑ c : ZMod 5, (if r - f c = 0 then (1 : K) else 0) * A r c := by
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.sum_eq_single (f c) (fun r _ hr ↦ by simp [sub_ne_zero.mpr hr]) (by simp)]; simp

private lemma sum_six_lines_zmod5 {K : Type*} [Field K]
    (A : Matrix (ZMod 5) (ZMod 5) K) (i j : ZMod 5) :
    (∑ r : ZMod 5, ∑ c : ZMod 5, (if r - i = 0 then (1 : K) else 0) * A r c) +
      (∑ r : ZMod 5, ∑ c : ZMod 5, (if c - j = 0 then (1 : K) else 0) * A r c) +
      (∑ r : ZMod 5, ∑ c : ZMod 5, (if (r - i) - (c - j) = 0 then (1 : K) else 0) * A r c) +
      (∑ r : ZMod 5, ∑ c : ZMod 5, (if (r - i) + (c - j) = 0 then (1 : K) else 0) * A r c) +
      (∑ r : ZMod 5, ∑ c : ZMod 5, (if r - i + 2 * (c - j) = 0 then (1 : K) else 0) * A r c) +
      (∑ r : ZMod 5, ∑ c : ZMod 5, (if r - i - 2 * (c - j) = 0 then (1 : K) else 0) * A r c) =
      (∑ r : ZMod 5, ∑ c : ZMod 5, A r c) + 5 * A i j := by
  simp_rw [← Finset.sum_add_distrib, ← add_mul]
  have h5A : (∑ r : ZMod 5, ∑ c : ZMod 5, if r = i ∧ c = j then 5 * A r c else 0) =
      5 * A i j := by
    rw [Finset.sum_eq_single i (fun r _ hr ↦ by simp [hr]) (by simp),
      Finset.sum_eq_single j (fun c _ hc ↦ by simp [hc]) (by simp)]; simp
  rw [← h5A, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hnat := congrArg (Nat.cast (R := K)) (zmod5_six_lines_indicator (r - i) (c - j))
  push_cast at hnat
  have hsum : ((if r - i = 0 then (1 : K) else 0) + (if c - j = 0 then 1 else 0) +
      (if (r - i) - (c - j) = 0 then 1 else 0) + (if (r - i) + (c - j) = 0 then 1 else 0) +
      (if r - i + 2 * (c - j) = 0 then 1 else 0) + (if r - i - 2 * (c - j) = 0 then 1 else 0)) =
      1 + if r = i ∧ c = j then (5 : K) else 0 := by
    convert hnat using 2; simp [sub_eq_zero]
  rw [hsum]; split_ifs <;> ring

private lemma five_smul_panmagic_eq_line_comb {K : Type*} [Field K]
    {A : Matrix (ZMod 5) (ZMod 5) K} {s : K} (hA : IsPanmagic A s) :
    let Lplus : Fin 5 → K := fun k ↦ ∑ c : ZMod 5, A (3 - 2 * (k.val : ZMod 5) - 2 * c) c
    let Lminus : Fin 5 → K := fun k ↦ ∑ c : ZMod 5, A (1 + 2 * (k.val : ZMod 5) + 2 * c) c
    (5 : K) • A =
      (∑ k : Fin 5, (Lplus k - s) • permMatrix (R := K) (psiFive * shiftPerm 5 ^ k.val)) +
        ∑ k : Fin 5,
          Lminus k • permMatrix (R := K) (psiFive * flipPerm 5 * shiftPerm 5 ^ k.val) := by
  intro Lplus Lminus; ext i j
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.sum_apply, Matrix.sum_apply]
  obtain ⟨k₀, hk₀, huniq₀⟩ := psiFive_shift_unique_hit i j
  obtain ⟨k₁, hk₁, huniq₁⟩ := psiFive_flip_shift_unique_hit i j
  rw [sum_smul_permMatrix_apply_eq (fun k ↦ Lplus k - s) _ hk₀ huniq₀,
    sum_smul_permMatrix_apply_eq Lminus _ hk₁ huniq₁]
  have hk₀_eq : 3 - 2 * (k₀.val : ZMod 5) = i + 2 * j := by
    simp only [Equiv.Perm.mul_apply, shiftPerm_pow_apply, psiFive_apply] at hk₀
    calc 3 - 2 * (k₀.val : ZMod 5) = (3 - 2 * (j + (k₀.val : ZMod 5))) + 2 * j := by ring
      _ = i + 2 * j := by rw [hk₀]
  have hk₁_eq : 1 + 2 * (k₁.val : ZMod 5) = i - 2 * j := by
    simp only [Equiv.Perm.mul_apply, shiftPerm_pow_apply, flipPerm_apply, psiFive_apply] at hk₁
    calc 1 + 2 * (k₁.val : ZMod 5) = (3 - 2 * (1 - (j + (k₁.val : ZMod 5)))) - 2 * j := by ring
      _ = i - 2 * j := by rw [hk₁]
  have hrow : s = ∑ r : ZMod 5, ∑ c : ZMod 5, (if r - i = 0 then (1 : K) else 0) * A r c := by
    simpa [hA.1.1 i] using sum_eval_eq_double_sum A (fun _ ↦ i)
  have hcol : s = ∑ r : ZMod 5, ∑ c : ZMod 5, (if c - j = 0 then (1 : K) else 0) * A r c := by
    rw [Finset.sum_comm, Finset.sum_eq_single j (fun c _ hc ↦ by simp [sub_ne_zero.mpr hc])
      (by simp)]; simp [hA.1.2 j]
  have hdiag : s = ∑ r : ZMod 5, ∑ c : ZMod 5,
      (if (r - i) - (c - j) = 0 then (1 : K) else 0) * A r c := by
    simpa [hA.2.1 (i - j), show ∀ r c : ZMod 5, r - (c + (i - j)) = (r - i) - (c - j) from
      fun r c ↦ by ring] using sum_eval_eq_double_sum A (fun c ↦ c + (i - j))
  have hanti : s = ∑ r : ZMod 5, ∑ c : ZMod 5,
      (if (r - i) + (c - j) = 0 then (1 : K) else 0) * A r c := by
    simpa [hA.2.2 (i + j), show ∀ r c : ZMod 5, r - (i + j - c) = (r - i) + (c - j) from
      fun r c ↦ by ring] using sum_eval_eq_double_sum A (fun c ↦ (i + j) - c)
  have hLp : Lplus k₀ = ∑ r : ZMod 5, ∑ c : ZMod 5,
      (if r - i + 2 * (c - j) = 0 then (1 : K) else 0) * A r c := by
    dsimp only [Lplus]; simpa [hk₀_eq, show ∀ r c : ZMod 5, r - (i + 2 * j - 2 * c) =
      r - i + 2 * (c - j) from fun r c ↦ by ring] using
      sum_eval_eq_double_sum A (fun c ↦ 3 - 2 * (k₀.val : ZMod 5) - 2 * c)
  have hLm : Lminus k₁ = ∑ r : ZMod 5, ∑ c : ZMod 5,
      (if r - i - 2 * (c - j) = 0 then (1 : K) else 0) * A r c := by
    dsimp only [Lminus]; simpa [hk₁_eq, show ∀ r c : ZMod 5, r - (i - 2 * j + 2 * c) =
      r - i - 2 * (c - j) from fun r c ↦ by ring] using
      sum_eval_eq_double_sum A (fun c ↦ 1 + 2 * (k₁.val : ZMod 5) + 2 * c)
  have hcomb : 4 * s + Lplus k₀ + Lminus k₁ =
      (∑ r : ZMod 5, ∑ c : ZMod 5, A r c) + 5 * A i j := by
    calc 4 * s + Lplus k₀ + Lminus k₁ = s + s + s + s + Lplus k₀ + Lminus k₁ := by ring
      _ = _ := by
        nth_rw 1 [hrow]; nth_rw 1 [hcol]; nth_rw 1 [hdiag]; nth_rw 1 [hanti]
        rw [hLp, hLm, sum_six_lines_zmod5]
  have htot : (∑ r : ZMod 5, ∑ c : ZMod 5, A r c) = 5 * s := by
    rw [show (∑ r : ZMod 5, ∑ c : ZMod 5, A r c) = ∑ _r : ZMod 5, s from
      Finset.sum_congr rfl fun r _ ↦ hA.1.1 r, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul]; norm_num
  rw [htot] at hcomb
  calc 5 * A i j = (5 * s + 5 * A i j) - 5 * s := by ring
    _ = Lplus k₀ - s + Lminus k₁ := by rw [← hcomb]; ring

/-- Thompson's theorem: over any field of characteristic zero, the permutation matrices from
`psiFiveCoset` span `panmagicSquareSubmodule 5 K`. -/
theorem span_permMatrix_psiFiveCoset_eq {K : Type*} [Field K] [CharZero K] :
    Submodule.span K (permMatrix (R := K) '' psiFiveCoset) = panmagicSquareSubmodule 5 K := by
  apply le_antisymm
  · rw [Submodule.span_le]; rintro _ ⟨σ, hσ, rfl⟩
    exact permMatrix_mem_panmagicSquareSubmodule_five hσ
  · rintro A ⟨s, hA⟩
    have hmem_span : (5 : K) • A ∈ Submodule.span K (permMatrix (R := K) '' psiFiveCoset) := by
      rw [five_smul_panmagic_eq_line_comb hA]
      refine Submodule.add_mem _ (Submodule.sum_mem _ fun k _ ↦ ?_)
        (Submodule.sum_mem _ fun k _ ↦ ?_)
      · exact Submodule.smul_mem _ _ (Submodule.subset_span
          ⟨_, mem_psiFiveCoset_iff_exists_shift_or_flip.mpr (Or.inl ⟨k, rfl⟩), rfl⟩)
      · exact Submodule.smul_mem _ _ (Submodule.subset_span
          ⟨_, mem_psiFiveCoset_iff_exists_shift_or_flip.mpr (Or.inr ⟨k, rfl⟩), rfl⟩)
    have h5 : (5 : K) ≠ 0 := by norm_num
    simpa [smul_smul, inv_mul_cancel₀ h5] using Submodule.smul_mem _ (5 : K)⁻¹ hmem_span

private lemma psiFive_shift_injective :
    Function.Injective (fun k : Fin 5 ↦ psiFive * shiftPerm 5 ^ k.val) := by
  intro k₁ k₂ h
  obtain ⟨_, _, hu⟩ := psiFive_shift_unique_hit ((psiFive * shiftPerm 5 ^ k₂.val) 0) 0
  exact (hu k₁ (congrArg (fun σ ↦ σ 0) h)).trans (hu k₂ rfl).symm

private lemma psiFive_flip_shift_injective :
    Function.Injective (fun k : Fin 5 ↦ psiFive * flipPerm 5 * shiftPerm 5 ^ k.val) := by
  intro k₁ k₂ h
  obtain ⟨_, _, hu⟩ :=
    psiFive_flip_shift_unique_hit ((psiFive * flipPerm 5 * shiftPerm 5 ^ k₂.val) 0) 0
  exact (hu k₁ (congrArg (fun σ ↦ σ 0) h)).trans (hu k₂ rfl).symm

private lemma psiFive_shift_ne_flip_shift (k l : Fin 5) :
    psiFive * shiftPerm 5 ^ k.val ≠ psiFive * flipPerm 5 * shiftPerm 5 ^ l.val := by
  intro h
  have h0 := DFunLike.congr_fun h 0; have h1 := DFunLike.congr_fun h 1
  simp only [Equiv.Perm.mul_apply, shiftPerm_pow_apply, zero_add, flipPerm_apply,
    psiFive_apply] at h0 h1
  have hbad : (-2 : ZMod 5) = 2 := by
    calc (-2 : ZMod 5) = (3 - 2 * (1 + (k.val : ZMod 5))) - (3 - 2 * (k.val : ZMod 5)) := by ring
      _ = 2 := by rw [h0, h1]; ring
  revert hbad; decide

/-- Equivalence between `Fin 5 ⊕ Fin 5` and the 10-element coset `psiFiveCoset`. -/
noncomputable def psiFiveCosetEquiv : Fin 5 ⊕ Fin 5 ≃ psiFiveCoset :=
  Equiv.ofBijective
    (Sum.elim
      (fun k ↦ ⟨psiFive * shiftPerm 5 ^ k.val,
        mem_psiFiveCoset_iff_exists_shift_or_flip.mpr (Or.inl ⟨k, rfl⟩)⟩)
      (fun k ↦ ⟨psiFive * flipPerm 5 * shiftPerm 5 ^ k.val,
        mem_psiFiveCoset_iff_exists_shift_or_flip.mpr (Or.inr ⟨k, rfl⟩)⟩))
    (by
      constructor
      · rintro (k₁ | k₁) (k₂ | k₂) h
        · exact congrArg Sum.inl (psiFive_shift_injective (congrArg Subtype.val h))
        · exact absurd (congrArg Subtype.val h) (psiFive_shift_ne_flip_shift k₁ k₂)
        · exact absurd (congrArg Subtype.val h).symm (psiFive_shift_ne_flip_shift k₂ k₁)
        · exact congrArg Sum.inr (psiFive_flip_shift_injective (congrArg Subtype.val h))
      · rintro ⟨σ, hσ⟩
        rcases mem_psiFiveCoset_iff_exists_shift_or_flip.mp hσ with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨Sum.inl k, rfl⟩
        · exact ⟨Sum.inr k, rfl⟩)

noncomputable instance instFintypePsiFiveCoset : Fintype psiFiveCoset :=
  Fintype.ofEquiv (Fin 5 ⊕ Fin 5) psiFiveCosetEquiv

private lemma psiFiveCosetEquiv_inl_val (k : Fin 5) :
    (psiFiveCosetEquiv (Sum.inl k)).1 = psiFive * shiftPerm 5 ^ k.val := rfl

private lemma psiFiveCosetEquiv_inr_val (k : Fin 5) :
    (psiFiveCosetEquiv (Sum.inr k)).1 = psiFive * flipPerm 5 * shiftPerm 5 ^ k.val := rfl

private lemma card_psiFiveCoset : Fintype.card psiFiveCoset = 10 := by
  rw [← Fintype.card_congr psiFiveCosetEquiv, Fintype.card_sum, Fintype.card_fin]

/-- Any linear relation among the ten permutation matrices of `psiFiveCoset` is a scalar multiple
of the relation `∑ P_{ψ κ^i} - ∑ P_{ψ φ κ^i} = 0`. -/
theorem linear_relation_psiFiveCoset_unique {K : Type*} [Field K]
    (c : psiFiveCoset → K)
    (hc : ∑ σ : psiFiveCoset, c σ • permMatrix (R := K) σ.1 = 0) :
    ∃ c₁ : K,
      (∀ i : Fin 5, ∀ h : psiFive * shiftPerm 5 ^ i.val ∈ psiFiveCoset,
        c ⟨psiFive * shiftPerm 5 ^ i.val, h⟩ = c₁) ∧
      (∀ i : Fin 5, ∀ h : psiFive * flipPerm 5 * shiftPerm 5 ^ i.val ∈ psiFiveCoset,
        c ⟨psiFive * flipPerm 5 * shiftPerm 5 ^ i.val, h⟩ = -c₁) := by
  have hsum_split :
      (∑ σ : psiFiveCoset, c σ • permMatrix (R := K) σ.1) =
        (∑ k : Fin 5, c (psiFiveCosetEquiv (Sum.inl k)) •
            permMatrix (R := K) (psiFive * shiftPerm 5 ^ k.val)) +
          (∑ l : Fin 5, c (psiFiveCosetEquiv (Sum.inr l)) •
            permMatrix (R := K) (psiFive * flipPerm 5 * shiftPerm 5 ^ l.val)) := by
    rw [← Equiv.sum_comp psiFiveCosetEquiv, Fintype.sum_sum_type]
    simp only [psiFiveCosetEquiv_inl_val, psiFiveCosetEquiv_inr_val]
  rw [hsum_split] at hc
  have hpair : ∀ k l : Fin 5,
      c (psiFiveCosetEquiv (Sum.inl k)) + c (psiFiveCosetEquiv (Sum.inr l)) = 0 := by
    intro k l
    let r : ZMod 5 := 2 - (k.val : ZMod 5) + (l.val : ZMod 5)
    let j : ZMod 5 := 3 * (1 - (k.val : ZMod 5) - (l.val : ZMod 5))
    have heval := congrFun (congrFun hc r) j
    rw [Matrix.add_apply, Matrix.sum_apply, Matrix.sum_apply, Matrix.zero_apply] at heval
    have h5 : (5 : ZMod 5) = 0 := by decide
    have hk_hit : (psiFive * shiftPerm 5 ^ k.val) j = r := by
      simp only [Equiv.Perm.mul_apply, shiftPerm_pow_apply, psiFive_apply, j, r]
      calc 3 - 2 * (3 * (1 - (k.val : ZMod 5) - (l.val : ZMod 5)) + (k.val : ZMod 5)) =
            2 - (k.val : ZMod 5) + (l.val : ZMod 5) +
              5 * (-1 + (k.val : ZMod 5) + (l.val : ZMod 5)) := by ring
        _ = 2 - (k.val : ZMod 5) + (l.val : ZMod 5) := by rw [h5, zero_mul, add_zero]
    have hl_hit : (psiFive * flipPerm 5 * shiftPerm 5 ^ l.val) j = r := by
      simp only [Equiv.Perm.mul_apply, shiftPerm_pow_apply, flipPerm_apply, psiFive_apply, j, r]
      calc 3 - 2 * (1 - (3 * (1 - (k.val : ZMod 5) - (l.val : ZMod 5)) + (l.val : ZMod 5))) =
            2 - (k.val : ZMod 5) + (l.val : ZMod 5) +
              5 * (1 - (k.val : ZMod 5) - (l.val : ZMod 5)) := by ring
        _ = 2 - (k.val : ZMod 5) + (l.val : ZMod 5) := by rw [h5, zero_mul, add_zero]
    obtain ⟨k', _, huniq_k⟩ := psiFive_shift_unique_hit r j
    obtain ⟨l', _, huniq_l⟩ := psiFive_flip_shift_unique_hit r j
    rw [sum_smul_permMatrix_apply_eq (fun x ↦ c (psiFiveCosetEquiv (Sum.inl x))) _ hk_hit
        (fun x hx ↦ (huniq_k x hx).trans (huniq_k k hk_hit).symm),
      sum_smul_permMatrix_apply_eq (fun y ↦ c (psiFiveCosetEquiv (Sum.inr y))) _ hl_hit
        (fun y hy ↦ (huniq_l y hy).trans (huniq_l l hl_hit).symm)] at heval
    exact heval
  refine ⟨c (psiFiveCosetEquiv (Sum.inl 0)), fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · rw [← show psiFiveCosetEquiv (Sum.inl i) = ⟨psiFive * shiftPerm 5 ^ i.val, hi⟩ from
      Subtype.ext (psiFiveCosetEquiv_inl_val i)]
    exact (eq_neg_of_add_eq_zero_left (hpair i 0)).trans
      (eq_neg_of_add_eq_zero_left (hpair 0 0)).symm
  · rw [← show psiFiveCosetEquiv (Sum.inr i) =
        ⟨psiFive * flipPerm 5 * shiftPerm 5 ^ i.val, hi⟩ from
      Subtype.ext (psiFiveCosetEquiv_inr_val i)]
    exact eq_neg_of_add_eq_zero_right (hpair 0 i)

/-- Removing any one of the ten permutation matrices of `psiFiveCoset` leaves a linearly
independent family over `K`. -/
theorem linearIndependent_permMatrix_psiFiveCoset_erase {K : Type*} [Field K]
    (τ : psiFiveCoset) :
    LinearIndependent K (fun σ : {x : psiFiveCoset // x ≠ τ} ↦ permMatrix (R := K) σ.1.1) := by
  classical
  rw [Fintype.linearIndependent_iff]; intro g hg σ
  let c : psiFiveCoset → K := fun x ↦ if hx : x = τ then 0 else g ⟨x, hx⟩
  have hsum : ∑ x : psiFiveCoset, c x • permMatrix (R := K) x.1 = 0 := by
    have hsub : (∑ x ∈ Finset.univ.erase τ, c x • permMatrix (R := K) x.1) =
        ∑ x : {x : psiFiveCoset // x ≠ τ}, g x • permMatrix (R := K) x.1.1 := by
      rw [Finset.sum_subtype (Finset.univ.erase τ) (p := fun x ↦ x ≠ τ) (fun x ↦ by simp)]
      exact Finset.sum_congr rfl fun x _ ↦ by simp [c, x.2]
    rw [← Finset.add_sum_erase Finset.univ (fun x ↦ c x • permMatrix (R := K) x.1)
      (Finset.mem_univ τ), hsub, show c τ = 0 by simp [c], zero_smul, zero_add, hg]
  obtain ⟨c₁, hc1, hc2⟩ := linear_relation_psiFiveCoset_unique c hsum
  have hc1_zero : c₁ = 0 := by
    rcases mem_psiFiveCoset_iff_exists_shift_or_flip.mp τ.2 with ⟨i, hi⟩ | ⟨i, hi⟩
    · have hval := hc1 i (hi ▸ τ.2)
      rw [show (⟨psiFive * shiftPerm 5 ^ i.val, hi ▸ τ.2⟩ : psiFiveCoset) = τ from
        Subtype.ext hi.symm] at hval; simpa [c] using hval.symm
    · have hval := hc2 i (hi ▸ τ.2)
      rw [show (⟨psiFive * flipPerm 5 * shiftPerm 5 ^ i.val, hi ▸ τ.2⟩ : psiFiveCoset) = τ from
        Subtype.ext hi.symm, show c τ = 0 by simp [c]] at hval
      exact neg_eq_zero.mp hval.symm
  rcases mem_psiFiveCoset_iff_exists_shift_or_flip.mp σ.1.2 with ⟨i, hi⟩ | ⟨i, hi⟩
  · have hval := hc1 i (hi ▸ σ.1.2)
    rw [show (⟨psiFive * shiftPerm 5 ^ i.val, hi ▸ σ.1.2⟩ : psiFiveCoset) = σ.1 from
      Subtype.ext hi.symm, hc1_zero] at hval; simpa [c, σ.2] using hval
  · have hval := hc2 i (hi ▸ σ.1.2)
    rw [show (⟨psiFive * flipPerm 5 * shiftPerm 5 ^ i.val, hi ▸ σ.1.2⟩ : psiFiveCoset) = σ.1 from
      Subtype.ext hi.symm, hc1_zero, neg_zero] at hval; simpa [c, σ.2] using hval

theorem span_permMatrix_psiFiveCoset_erase_eq {K : Type*} [Field K] [CharZero K]
    (τ : psiFiveCoset) :
    Submodule.span K
        (Set.range fun σ : {x : psiFiveCoset // x ≠ τ} ↦ permMatrix (R := K) σ.1.1) =
      panmagicSquareSubmodule 5 K := by
  classical
  rw [← span_permMatrix_psiFiveCoset_eq]; apply le_antisymm
  · rw [Submodule.span_le]; rintro _ ⟨σ, rfl⟩; exact Submodule.subset_span ⟨σ.1.1, σ.1.2, rfl⟩
  · rw [Submodule.span_le]; rintro _ ⟨σ, hσ, rfl⟩
    by_cases hτ : (⟨σ, hσ⟩ : psiFiveCoset) = τ
    · rw [show permMatrix (R := K) σ = permMatrix (R := K) τ.1 by rw [← hτ]]
      let f : psiFiveCoset → K := fun x ↦
        if ∃ i : Fin 5, x.1 = psiFive * shiftPerm 5 ^ i.val then 1 else -1
      have hsum_zero : ∑ x : psiFiveCoset, f x • permMatrix (R := K) x.1 = 0 := by
        rw [← Equiv.sum_comp psiFiveCosetEquiv, Fintype.sum_sum_type]
        simp only [psiFiveCosetEquiv_inl_val, psiFiveCosetEquiv_inr_val]
        have hs1 : (∑ k : Fin 5, f (psiFiveCosetEquiv (Sum.inl k)) •
            permMatrix (R := K) (psiFive * shiftPerm 5 ^ k.val)) =
            ∑ k : Fin 5, permMatrix (R := K) (psiFive * shiftPerm 5 ^ k.val) :=
          Finset.sum_congr rfl fun k _ ↦ by
            simp only [f]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨k, rfl⟩ h, one_smul]
        have hs2 : (∑ l : Fin 5, f (psiFiveCosetEquiv (Sum.inr l)) •
            permMatrix (R := K) (psiFive * flipPerm 5 * shiftPerm 5 ^ l.val)) =
            -∑ l : Fin 5, permMatrix (R := K) (psiFive * flipPerm 5 * shiftPerm 5 ^ l.val) := by
          rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun l _ ↦ ?_
          simp only [f]
          rw [ite_eq_right_iff.mpr (fun ⟨k, hk⟩ ↦ absurd hk.symm (psiFive_shift_ne_flip_shift k l)),
            neg_one_smul]
        rw [hs1, hs2, sum_permMatrix_psiFive_shift_eq_flip_shift, add_neg_cancel]
      have hftau_ne : f τ ≠ 0 := by dsimp [f]; split_ifs <;> norm_num
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun x : psiFiveCoset ↦ f x • permMatrix (R := K) x.1) (Finset.mem_univ τ)
      rw [hsum_zero] at hsplit
      rw [show permMatrix (R := K) τ.1 =
          -(f τ)⁻¹ • ∑ x ∈ Finset.univ.erase τ, f x • permMatrix (R := K) x.1 from
        calc permMatrix (R := K) τ.1 = (f τ)⁻¹ • (f τ • permMatrix (R := K) τ.1) := by
              rw [smul_smul, inv_mul_cancel₀ hftau_ne, one_smul]
          _ = -(f τ)⁻¹ • ∑ x ∈ Finset.univ.erase τ, f x • permMatrix (R := K) x.1 := by
              rw [eq_neg_of_add_eq_zero_left hsplit, smul_neg, neg_smul]]
      exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun x hx ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨x, (Finset.mem_erase.mp hx).1⟩, rfl⟩))
    · exact Submodule.subset_span ⟨⟨⟨σ, hσ⟩, hτ⟩, rfl⟩

/-- Any nine of the ten permutation matrices in `psiFiveCoset` form a basis of the `5 × 5`
panmagic square space over a field of characteristic zero. -/
noncomputable def basis_panmagicSquareSubmodule_five {K : Type*} [Field K] [CharZero K]
    (τ : psiFiveCoset) :
    Module.Basis {x : psiFiveCoset // x ≠ τ} K (panmagicSquareSubmodule 5 K) :=
  let v : {x : psiFiveCoset // x ≠ τ} → panmagicSquareSubmodule 5 K := fun σ ↦
    ⟨permMatrix (R := K) σ.1.1, permMatrix_mem_panmagicSquareSubmodule_five σ.1.2⟩
  have hli : LinearIndependent K v :=
    LinearIndependent.of_comp (panmagicSquareSubmodule 5 K).subtype
      (linearIndependent_permMatrix_psiFiveCoset_erase (K := K) τ)
  have hsp : ⊤ ≤ Submodule.span K (Set.range v) := by
    classical
    rintro ⟨A, hA⟩ _
    have hA_span : A ∈ Submodule.span K
        (Set.range fun σ : {x : psiFiveCoset // x ≠ τ} ↦ permMatrix (R := K) σ.1.1) := by
      rw [span_permMatrix_psiFiveCoset_erase_eq]; exact hA
    rw [Submodule.mem_span_range_iff_exists_fun] at hA_span ⊢
    obtain ⟨c, hc⟩ := hA_span; exact ⟨c, Subtype.ext (by simpa [v] using hc)⟩
  Module.Basis.mk hli hsp

/-- The space of `5 × 5` panmagic squares over a field of characteristic zero has dimension `9`. -/
theorem finrank_panmagicSquareSubmodule_five {K : Type*} [Field K] [CharZero K] :
    Module.finrank K (panmagicSquareSubmodule 5 K) = 9 := by
  classical
  let τ : psiFiveCoset := ⟨psiFive, psiFive_mem_psiFiveCoset⟩
  have hcard : Fintype.card {x : psiFiveCoset // x ≠ τ} = 9 := by
    have h1 := Fintype.card_subtype_compl (fun x : psiFiveCoset ↦ x = τ)
    simp only [Fintype.card_unique] at h1
    change Fintype.card {x : psiFiveCoset // x ≠ τ} = Fintype.card psiFiveCoset - 1
    rw [h1, card_psiFiveCoset]
  rw [Module.finrank_eq_card_basis (basis_panmagicSquareSubmodule_five (K := K) τ), hcard]

/-! ### 4. Set products, ternary subgroup structure, and panmagic characterization for `n = 5` -/

private lemma dihedral_mul_leftCoset {n : ℕ} (g : Equiv.Perm (ZMod n))
    (hconj : ∀ δ ∈ dihedralPermSubgroup n, g⁻¹ * δ * g ∈ dihedralPermSubgroup n) :
    (dihedralPermSubgroup n : Set (Equiv.Perm (ZMod n))) *
        ((fun δ ↦ g * δ) '' (dihedralPermSubgroup n : Set (Equiv.Perm (ZMod n)))) =
      (fun δ ↦ g * δ) '' (dihedralPermSubgroup n : Set (Equiv.Perm (ZMod n))) := by
  ext σ; simp only [Set.mem_mul, Set.mem_image, SetLike.mem_coe]; constructor
  · rintro ⟨δ₁, hδ₁, _, ⟨δ₂, hδ₂, rfl⟩, rfl⟩
    exact ⟨(g⁻¹ * δ₁ * g) * δ₂, mul_mem (hconj _ hδ₁) hδ₂, by group⟩
  · rintro ⟨δ, hδ, rfl⟩; exact ⟨1, one_mem _, g * δ, ⟨δ, hδ, rfl⟩, one_mul _⟩

private lemma leftCoset_mul_dihedral {n : ℕ} (g : Equiv.Perm (ZMod n)) :
    ((fun δ ↦ g * δ) '' (dihedralPermSubgroup n : Set (Equiv.Perm (ZMod n)))) *
        (dihedralPermSubgroup n : Set (Equiv.Perm (ZMod n))) =
      (fun δ ↦ g * δ) '' (dihedralPermSubgroup n : Set (Equiv.Perm (ZMod n))) := by
  ext σ; simp only [Set.mem_mul, Set.mem_image, SetLike.mem_coe]; constructor
  · rintro ⟨_, ⟨δ₁, hδ₁, rfl⟩, δ₂, hδ₂, rfl⟩; exact ⟨δ₁ * δ₂, mul_mem hδ₁ hδ₂, by rw [mul_assoc]⟩
  · rintro ⟨δ, hδ, rfl⟩; exact ⟨g * δ, ⟨δ, hδ, rfl⟩, 1, one_mem _, mul_one _⟩

private lemma leftCoset_mul_leftCoset_subset {n : ℕ} (g₁ g₂ : Equiv.Perm (ZMod n))
    (hconj : ∀ δ ∈ dihedralPermSubgroup n, g₂⁻¹ * δ * g₂ ∈ dihedralPermSubgroup n) :
    ((fun δ ↦ g₁ * δ) '' (dihedralPermSubgroup n : Set (Equiv.Perm (ZMod n)))) *
        ((fun δ ↦ g₂ * δ) '' (dihedralPermSubgroup n : Set (Equiv.Perm (ZMod n)))) ⊆
      (fun δ ↦ g₁ * g₂ * δ) '' (dihedralPermSubgroup n : Set (Equiv.Perm (ZMod n))) := by
  rintro _ ⟨_, ⟨δ₁, hδ₁, rfl⟩, _, ⟨δ₂, hδ₂, rfl⟩, rfl⟩
  exact ⟨(g₂⁻¹ * δ₁ * g₂) * δ₂, mul_mem (hconj _ hδ₁) hδ₂, by dsimp only; group⟩

theorem dihedral_mul_psiFiveCoset :
    (dihedralPermSubgroup 5 : Set (Equiv.Perm (ZMod 5))) * psiFiveCoset = psiFiveCoset :=
  dihedral_mul_leftCoset psiFive (fun _ ↦ psiFive_inv_conj_mem_dihedral)

theorem psiFiveCoset_mul_dihedral :
    psiFiveCoset * (dihedralPermSubgroup 5 : Set (Equiv.Perm (ZMod 5))) = psiFiveCoset :=
  leftCoset_mul_dihedral psiFive

theorem psiFiveCoset_mul_psiFiveCoset_subset :
    psiFiveCoset * psiFiveCoset ⊆ (dihedralPermSubgroup 5 : Set (Equiv.Perm (ZMod 5))) := by
  refine Set.Subset.trans (leftCoset_mul_leftCoset_subset psiFive psiFive
    (fun _ ↦ psiFive_inv_conj_mem_dihedral)) ?_
  rintro _ ⟨δ, hδ, rfl⟩; rw [← pow_two]; exact mul_mem psiFive_sq_mem_dihedral hδ

theorem psiFiveCoset_mul_psiFiveCoset_eq :
    psiFiveCoset * psiFiveCoset = (dihedralPermSubgroup 5 : Set (Equiv.Perm (ZMod 5))) := by
  apply Set.Subset.antisymm psiFiveCoset_mul_psiFiveCoset_subset
  intro δ hδ
  refine ⟨psiFive, psiFive_mem_psiFiveCoset, psiFive * ((psiFive ^ 2)⁻¹ * δ),
    ⟨(psiFive ^ 2)⁻¹ * δ, mul_mem (inv_mem psiFive_sq_mem_dihedral) hδ, rfl⟩, ?_⟩
  dsimp only; rw [pow_two]; group

theorem isClosedUnderNaryMul_three_psiFiveCoset : psiFiveCoset.IsClosedUnderNaryMul 3 := by
  intro l hl hmem; rw [List.length_eq_three] at hl; obtain ⟨a, b, c, rfl⟩ := hl
  have hbc :=
    psiFiveCoset_mul_psiFiveCoset_subset (Set.mul_mem_mul (hmem b (by simp)) (hmem c (by simp)))
  have habc := Set.mul_mem_mul (hmem a (by simp)) hbc
  rw [psiFiveCoset_mul_dihedral] at habc; simpa [List.prod_cons, mul_assoc] using habc

/-- `psiFiveCoset` is a `3`-ary subgroup of `Equiv.Perm (ZMod 5)`. -/
theorem isNarySubgroup_psiFiveCoset : psiFiveCoset.IsNarySubgroup 3 :=
  Set.IsNarySubgroup.of_finite (by omega) (Set.toFinite _) isClosedUnderNaryMul_three_psiFiveCoset

/-- `psiFiveCoset` is strictly `3`-ary (ternary, not binary). -/
theorem isStrictlyNary_psiFiveCoset : psiFiveCoset.IsStrictlyNary 3 := by
  refine ⟨by omega, isClosedUnderNaryMul_three_psiFiveCoset, fun N' hN' hlt hmul ↦ ?_⟩
  have hN2 : N' = 2 := by omega
  subst hN2
  obtain ⟨δ, hδ, heq⟩ := mem_psiFiveCoset_iff.mp
    ((Set.isClosedUnderNaryMul_two_iff _).mp hmul psiFive psiFive_mem_psiFiveCoset
      psiFive psiFive_mem_psiFiveCoset)
  exact psiFive_notMem_dihedral (mul_left_cancel heq.symm ▸ hδ)

private lemma zmod5_cases (x : ZMod 5) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by
  fin_cases x <;> (first | left; rfl | right; left; rfl | right; right; left; rfl |
    right; right; right; left; rfl | right; right; right; right; rfl)

private lemma zmod7_cases (x : ZMod 7) :
    x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 := by
  fin_cases x <;> (first | left; rfl | right; left; rfl | right; right; left; rfl |
    right; right; right; left; rfl | right; right; right; right; left; rfl |
    right; right; right; right; right; left; rfl |
    right; right; right; right; right; right; rfl)

private lemma zelim {n : ℕ} [NeZero n] {τ : Equiv.Perm (ZMod n)} (hτ : IsPanmagicPerm τ)
    {i j : ZMod n} (hij : i ≠ j) {v w : ZMod n} (hvi : τ i = v) (hwj : τ j = w)
    (hbad : w = v ∨ w - j = v - i ∨ w + j = v + i) : False := by
  have ⟨hs, ha⟩ := (isPanmagicPerm_iff_injective_sub_add τ).mp hτ
  rcases hbad with h | h | h
  · exact hij (τ.injective (hvi.trans (hwj.trans h).symm))
  · exact hij (hs ((congrArg (· - i) hvi).trans ((congrArg (· - j) hwj).trans h).symm))
  · exact hij (ha ((congrArg (· + i) hvi).trans ((congrArg (· + j) hwj).trans h).symm))

private lemma zmod_elim_mem {n : ℕ} [NeZero n] {τ : Equiv.Perm (ZMod n)} (hτ : IsPanmagicPerm τ)
    {j w : ZMod n} (hw : τ j = w) (known : List (ZMod n × ZMod n))
    (hk : ∀ p ∈ known, τ p.1 = p.2)
    (hbad : ∃ p ∈ known, p.1 ≠ j ∧ (w = p.2 ∨ w - j = p.2 - p.1 ∨ w + j = p.2 + p.1)) :
    False := by
  obtain ⟨p, hp, hne, hb⟩ := hbad; exact zelim hτ hne (hk p hp) hw hb

private lemma exists_shift_mul_zero_fixed {n : ℕ} [NeZero n] {σ : Equiv.Perm (ZMod n)}
    (hσ : IsPanmagicPerm σ) :
    ∃ s ∈ dihedralPermSubgroup n,
      ∃ τ : Equiv.Perm (ZMod n), IsPanmagicPerm τ ∧ τ 0 = 0 ∧ σ = s * τ := by
  let s : Equiv.Perm (ZMod n) := shiftPerm n ^ (σ 0).val
  have hs : s ∈ dihedralPermSubgroup n := pow_mem (shiftPerm_mem_dihedralPermSubgroup n) (σ 0).val
  refine ⟨s, hs, s⁻¹ * σ, ?_, ?_, (mul_inv_cancel_left s σ).symm⟩
  · rw [isPanmagicPerm_def, permMatrix_mul, isPanmagic_permMatrix_mul_iff (inv_mem hs)]; exact hσ
  · simp only [s, Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_neg, shiftPerm_zpow_apply,
      Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val, add_neg_cancel]

private lemma panmagic_zero_fixed_five {τ : Equiv.Perm (ZMod 5)}
    (hτ : IsPanmagicPerm τ) (h0 : τ 0 = 0) :
    (∀ i : ZMod 5, τ i = 2 * i) ∨ (∀ i : ZMod 5, τ i = 3 * i) := by
  have h1_cases : τ 1 = 2 ∨ τ 1 = 3 := by
    rcases zmod5_cases (τ 1) with h | h | h | h | h
    all_goals first | exact Or.inl h | exact Or.inr h |
      exact (zelim hτ (by decide) h0 h (by decide)).elim
  rcases h1_cases with h1 | h1
  · refine Or.inl fun i ↦ ?_
    have h2 : τ 2 = 4 := by
      rcases zmod5_cases (τ 2) with h | h | h | h | h <;> (first | exact h |
        exact (zmod_elim_mem hτ h [(0, 0), (1, 2)] (by simp [h0, h1]) (by decide)).elim)
    have h3 : τ 3 = 1 := by
      rcases zmod5_cases (τ 3) with h | h | h | h | h <;> (first | exact h |
        exact (zmod_elim_mem hτ h [(0, 0), (1, 2), (2, 4)] (by simp [h0, h1, h2]) (by decide)).elim)
    have h4 : τ 4 = 3 := by
      rcases zmod5_cases (τ 4) with h | h | h | h | h <;> (first | exact h |
        exact (zmod_elim_mem hτ h [(0, 0), (1, 2), (2, 4), (3, 1)]
          (by simp [h0, h1, h2, h3]) (by decide)).elim)
    rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl <;>
      simp only [h0, h1, h2, h3, h4] <;> decide
  · refine Or.inr fun i ↦ ?_
    have h2 : τ 2 = 1 := by
      rcases zmod5_cases (τ 2) with h | h | h | h | h <;> (first | exact h |
        exact (zmod_elim_mem hτ h [(0, 0), (1, 3)] (by simp [h0, h1]) (by decide)).elim)
    have h3 : τ 3 = 4 := by
      rcases zmod5_cases (τ 3) with h | h | h | h | h <;> (first | exact h |
        exact (zmod_elim_mem hτ h [(0, 0), (1, 3), (2, 1)] (by simp [h0, h1, h2]) (by decide)).elim)
    have h4 : τ 4 = 2 := by
      rcases zmod5_cases (τ 4) with h | h | h | h | h <;> (first | exact h |
        exact (zmod_elim_mem hτ h [(0, 0), (1, 3), (2, 1), (3, 4)]
          (by simp [h0, h1, h2, h3]) (by decide)).elim)
    rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl <;>
      simp only [h0, h1, h2, h3, h4] <;> decide

/-- A permutation of `ZMod 5` belongs to `psiFiveCoset` if and only if it is panmagic. -/
theorem mem_psiFiveCoset_iff_isPanmagicPerm (σ : Equiv.Perm (ZMod 5)) :
    σ ∈ psiFiveCoset ↔ IsPanmagicPerm σ := by
  constructor
  · intro hσ; obtain ⟨δ, hδ, rfl⟩ := mem_psiFiveCoset_iff.mp hσ
    rw [isPanmagicPerm_def, permMatrix_mul, isPanmagic_mul_permMatrix_iff hδ]
    exact isPanmagicPerm_psiFive
  · intro hσ; obtain ⟨s, hs, τ, hτ, hτ0, rfl⟩ := exists_shift_mul_zero_fixed hσ
    have hτ_mem : τ ∈ psiFiveCoset := by
      rcases panmagic_zero_fixed_five hτ hτ0 with h2 | h3
      · rw [show τ = shiftPerm 5 ^ 4 * (psiFive * flipPerm 5) by
          ext i; rw [h2 i]; fin_cases i <;> decide, ← dihedral_mul_psiFiveCoset]
        exact Set.mul_mem_mul (pow_mem (shiftPerm_mem_dihedralPermSubgroup 5) 4)
          ⟨flipPerm 5, flipPerm_mem_dihedralPermSubgroup 5, rfl⟩
      · rw [show τ = shiftPerm 5 ^ 2 * psiFive by
          ext i; rw [h3 i]; fin_cases i <;> decide, ← dihedral_mul_psiFiveCoset]
        exact Set.mul_mem_mul (pow_mem (shiftPerm_mem_dihedralPermSubgroup 5) 2)
          psiFive_mem_psiFiveCoset
    rw [← dihedral_mul_psiFiveCoset]; exact Set.mul_mem_mul hs hτ_mem

/-! ### 5. Set products, quaternary subgroup structure, and panmagic characterization for `n = 7` -/

private lemma psiSeven_sq_inv_conj {δ : Equiv.Perm (ZMod 7)}
    (hδ : δ ∈ dihedralPermSubgroup 7) :
    (psiSeven ^ 2)⁻¹ * δ * psiSeven ^ 2 ∈ dihedralPermSubgroup 7 := by
  rw [show (psiSeven ^ 2)⁻¹ * δ * psiSeven ^ 2 =
    psiSeven⁻¹ * (psiSeven⁻¹ * δ * psiSeven) * psiSeven by rw [pow_two]; group]
  exact psiSeven_inv_conj_mem_dihedral (psiSeven_inv_conj_mem_dihedral hδ)

theorem dihedral_mul_psiSevenCoset :
    (dihedralPermSubgroup 7 : Set (Equiv.Perm (ZMod 7))) * psiSevenCoset = psiSevenCoset :=
  dihedral_mul_leftCoset psiSeven (fun _ ↦ psiSeven_inv_conj_mem_dihedral)

theorem psiSevenCoset_mul_dihedral :
    psiSevenCoset * (dihedralPermSubgroup 7 : Set (Equiv.Perm (ZMod 7))) = psiSevenCoset :=
  leftCoset_mul_dihedral psiSeven

theorem dihedral_mul_psiSevenSqCoset :
    (dihedralPermSubgroup 7 : Set (Equiv.Perm (ZMod 7))) * psiSevenSqCoset = psiSevenSqCoset :=
  dihedral_mul_leftCoset (psiSeven ^ 2) (fun _ ↦ psiSeven_sq_inv_conj)

theorem psiSevenSqCoset_mul_dihedral :
    psiSevenSqCoset * (dihedralPermSubgroup 7 : Set (Equiv.Perm (ZMod 7))) = psiSevenSqCoset :=
  leftCoset_mul_dihedral (psiSeven ^ 2)

theorem psiSevenCoset_mul_psiSevenCoset_subset :
    psiSevenCoset * psiSevenCoset ⊆ psiSevenSqCoset := by
  refine Set.Subset.trans (leftCoset_mul_leftCoset_subset psiSeven psiSeven
    (fun _ ↦ psiSeven_inv_conj_mem_dihedral)) ?_
  rintro _ ⟨δ, hδ, rfl⟩; exact ⟨δ, hδ, by rw [pow_two]⟩

theorem psiSevenCoset_mul_psiSevenSqCoset_subset :
    psiSevenCoset * psiSevenSqCoset ⊆ (dihedralPermSubgroup 7 : Set (Equiv.Perm (ZMod 7))) := by
  refine Set.Subset.trans (leftCoset_mul_leftCoset_subset psiSeven (psiSeven ^ 2)
    (fun _ ↦ psiSeven_sq_inv_conj)) ?_
  rintro _ ⟨δ, hδ, rfl⟩; dsimp only
  rw [show psiSeven * psiSeven ^ 2 * δ = psiSeven ^ 3 * δ by group]
  exact mul_mem psiSeven_cube_mem_dihedral hδ

theorem psiSevenSqCoset_mul_psiSevenCoset_subset :
    psiSevenSqCoset * psiSevenCoset ⊆ (dihedralPermSubgroup 7 : Set (Equiv.Perm (ZMod 7))) := by
  refine Set.Subset.trans (leftCoset_mul_leftCoset_subset (psiSeven ^ 2) psiSeven
    (fun _ ↦ psiSeven_inv_conj_mem_dihedral)) ?_
  rintro _ ⟨δ, hδ, rfl⟩; dsimp only
  rw [show psiSeven ^ 2 * psiSeven * δ = psiSeven ^ 3 * δ by group]
  exact mul_mem psiSeven_cube_mem_dihedral hδ

theorem psiSevenSqCoset_mul_psiSevenSqCoset_subset :
    psiSevenSqCoset * psiSevenSqCoset ⊆ psiSevenCoset := by
  refine Set.Subset.trans (leftCoset_mul_leftCoset_subset (psiSeven ^ 2) (psiSeven ^ 2)
    (fun _ ↦ psiSeven_sq_inv_conj)) ?_
  rintro _ ⟨δ, hδ, rfl⟩
  exact ⟨psiSeven ^ 3 * δ, mul_mem psiSeven_cube_mem_dihedral hδ, by rw [pow_three, pow_two]; group⟩

theorem disjoint_psiSevenCoset_psiSevenSqCoset :
    Disjoint psiSevenCoset psiSevenSqCoset := by
  rw [Set.disjoint_left]; intro σ h1 h2
  obtain ⟨δ₁, hδ₁, rfl⟩ := mem_psiSevenCoset_iff.mp h1
  obtain ⟨δ₂, hδ₂, heq⟩ := mem_psiSevenSqCoset_iff.mp h2
  rw [pow_two, mul_assoc] at heq
  exact psiSeven_notMem_dihedral (eq_mul_inv_of_mul_eq (mul_left_cancel heq.symm).symm ▸
    mul_mem hδ₁ (inv_mem hδ₂))

theorem isClosedUnderNaryMul_four_psiSevenCoset : psiSevenCoset.IsClosedUnderNaryMul 4 := by
  intro l hl hmem; rw [List.length_eq_four] at hl; obtain ⟨a, b, c, d, rfl⟩ := hl
  have hab :=
    psiSevenCoset_mul_psiSevenCoset_subset (Set.mul_mem_mul (hmem a (by simp)) (hmem b (by simp)))
  have hcd :=
    psiSevenCoset_mul_psiSevenCoset_subset (Set.mul_mem_mul (hmem c (by simp)) (hmem d (by simp)))
  simpa [List.prod_cons, mul_assoc] using
    psiSevenSqCoset_mul_psiSevenSqCoset_subset (Set.mul_mem_mul hab hcd)

/-- `psiSevenCoset` is a `4`-ary subgroup of `Equiv.Perm (ZMod 7)`. -/
theorem isNarySubgroup_psiSevenCoset : psiSevenCoset.IsNarySubgroup 4 :=
  Set.IsNarySubgroup.of_finite (by omega) (Set.toFinite _) isClosedUnderNaryMul_four_psiSevenCoset

/-- `psiSevenCoset` is strictly `4`-ary. -/
theorem isStrictlyNary_psiSevenCoset : psiSevenCoset.IsStrictlyNary 4 := by
  refine ⟨by omega, isClosedUnderNaryMul_four_psiSevenCoset, fun N' hN' hlt hmul ↦ ?_⟩
  rcases (by omega : N' = 2 ∨ N' = 3) with rfl | rfl
  · obtain ⟨δ, hδ, heq⟩ := mem_psiSevenCoset_iff.mp
      ((Set.isClosedUnderNaryMul_two_iff _).mp hmul psiSeven psiSeven_mem_psiSevenCoset
        psiSeven psiSeven_mem_psiSevenCoset)
    exact psiSeven_notMem_dihedral (mul_left_cancel heq.symm ▸ hδ)
  · have hcube : psiSeven ^ 3 ∈ psiSevenCoset := by
      simpa [pow_three, mul_assoc] using hmul [psiSeven, psiSeven, psiSeven] rfl (by simp)
    obtain ⟨δ, hδ, heq⟩ := mem_psiSevenCoset_iff.mp hcube
    exact psiSeven_notMem_dihedral
      (eq_mul_inv_of_mul_eq heq ▸ mul_mem psiSeven_cube_mem_dihedral (inv_mem hδ))

theorem isClosedUnderNaryMul_four_psiSevenSqCoset : psiSevenSqCoset.IsClosedUnderNaryMul 4 := by
  intro l hl hmem; rw [List.length_eq_four] at hl; obtain ⟨a, b, c, d, rfl⟩ := hl
  have hab := psiSevenSqCoset_mul_psiSevenSqCoset_subset
    (Set.mul_mem_mul (hmem a (by simp)) (hmem b (by simp)))
  have hcd := psiSevenSqCoset_mul_psiSevenSqCoset_subset
    (Set.mul_mem_mul (hmem c (by simp)) (hmem d (by simp)))
  simpa [List.prod_cons, mul_assoc] using
    psiSevenCoset_mul_psiSevenCoset_subset (Set.mul_mem_mul hab hcd)

/-- `psiSevenSqCoset` is a `4`-ary subgroup of `Equiv.Perm (ZMod 7)`. -/
theorem isNarySubgroup_psiSevenSqCoset : psiSevenSqCoset.IsNarySubgroup 4 :=
  Set.IsNarySubgroup.of_finite (by omega) (Set.toFinite _)
    isClosedUnderNaryMul_four_psiSevenSqCoset

/-- `psiSevenSqCoset` is strictly `4`-ary. -/
theorem isStrictlyNary_psiSevenSqCoset : psiSevenSqCoset.IsStrictlyNary 4 := by
  refine ⟨by omega, isClosedUnderNaryMul_four_psiSevenSqCoset, fun N' hN' hlt hmul ↦ ?_⟩
  rcases (by omega : N' = 2 ∨ N' = 3) with rfl | rfl
  · obtain ⟨δ, hδ, heq⟩ := mem_psiSevenSqCoset_iff.mp
      ((Set.isClosedUnderNaryMul_two_iff _).mp hmul (psiSeven ^ 2) psiSeven_sq_mem_psiSevenSqCoset
        (psiSeven ^ 2) psiSeven_sq_mem_psiSevenSqCoset)
    exact psiSeven_sq_notMem_dihedral (mul_left_cancel heq.symm ▸ hδ)
  · have h6 := hmul [psiSeven ^ 2, psiSeven ^ 2, psiSeven ^ 2] rfl (by simp)
    simp only [List.prod_cons, List.prod_nil, mul_one] at h6
    obtain ⟨δ, hδ, heq⟩ := mem_psiSevenSqCoset_iff.mp h6
    have h4 : psiSeven ^ 4 = δ :=
      (show psiSeven ^ 4 = psiSeven ^ 2 * psiSeven ^ 2 by group).trans (mul_left_cancel heq.symm)
    have hmem : psiSeven ∈ dihedralPermSubgroup 7 := by
      rw [show psiSeven = δ * (psiSeven ^ 3)⁻¹ by
        rw [← h4, show psiSeven ^ 4 = psiSeven * psiSeven ^ 3 by group, mul_inv_cancel_right]]
      exact mul_mem hδ (inv_mem psiSeven_cube_mem_dihedral)
    exact psiSeven_notMem_dihedral hmem

private lemma isPanmagicPerm_psiSeven_sq : IsPanmagicPerm (psiSeven ^ 2) :=
  isPanmagicPerm_affine (psiSeven ^ 2) 4 4
    (fun i ↦ by
      have hm3 : (-3 : ZMod 7) = 4 := by decide
      simp only [pow_two, Equiv.Perm.mul_apply, psiSeven_apply]
      calc 3 - 2 * (3 - 2 * i) = -3 + 4 * i := by ring
        _ = 4 + 4 * i := by rw [hm3])
    5 3 (by decide) (by decide)

private lemma panmagic_zero_fixed_seven_two_or_three {τ : Equiv.Perm (ZMod 7)}
    (hτ : IsPanmagicPerm τ) (h0 : τ 0 = 0) (h1_cases : τ 1 = 2 ∨ τ 1 = 3) :
    (∀ i : ZMod 7, τ i = 2 * i) ∨ (∀ i : ZMod 7, τ i = 3 * i) := by
  rcases h1_cases with h1 | h1
  · refine Or.inl fun i ↦ ?_
    have h2 : τ 2 = 4 := by
      rcases zmod7_cases (τ 2) with h | h | h | h | h | h | h
      all_goals (first | exact h |
        exact (zmod_elim_mem hτ h [(0, 0), (1, 2)] (by simp [h0, h1]) (by decide)).elim |
        (exfalso
         have h3 : τ 3 = 1 := by
           rcases zmod7_cases (τ 3) with h' | h' | h' | h' | h' | h' | h' <;> (first | exact h' |
             exact (zmod_elim_mem hτ h' [(0, 0), (1, 2), (2, 6)]
               (by simp [h0, h1, h]) (by decide)).elim)
         have h4 : τ 4 = 3 := by
           rcases zmod7_cases (τ 4) with h' | h' | h' | h' | h' | h' | h' <;> (first | exact h' |
             exact (zmod_elim_mem hτ h' [(0, 0), (1, 2), (2, 6), (3, 1)]
               (by simp [h0, h1, h, h3]) (by decide)).elim)
         exact zelim hτ (by decide) h0 h4 (by decide)))
    have h3 : τ 3 = 6 := by
      rcases zmod7_cases (τ 3) with h | h | h | h | h | h | h
      all_goals (first | exact h |
        exact (zmod_elim_mem hτ h [(0, 0), (1, 2), (2, 4)]
          (by simp [h0, h1, h2]) (by decide)).elim |
        (exfalso
         have h4 : τ 4 = 3 := by
           rcases zmod7_cases (τ 4) with h' | h' | h' | h' | h' | h' | h' <;> (first | exact h' |
             exact (zmod_elim_mem hτ h' [(0, 0), (1, 2), (2, 4), (3, 1)]
               (by simp [h0, h1, h2, h]) (by decide)).elim)
         exact zelim hτ (by decide) h0 h4 (by decide)))
    have h4 : τ 4 = 1 := by
      rcases zmod7_cases (τ 4) with h | h | h | h | h | h | h <;> (first | exact h |
        exact (zmod_elim_mem hτ h [(0, 0), (1, 2), (2, 4), (3, 6)]
          (by simp [h0, h1, h2, h3]) (by decide)).elim)
    have h5 : τ 5 = 3 := by
      rcases zmod7_cases (τ 5) with h | h | h | h | h | h | h <;> (first | exact h |
        exact (zmod_elim_mem hτ h [(0, 0), (1, 2), (2, 4), (3, 6), (4, 1)]
          (by simp [h0, h1, h2, h3, h4]) (by decide)).elim)
    have h6 : τ 6 = 5 := by
      rcases zmod7_cases (τ 6) with h | h | h | h | h | h | h <;> (first | exact h |
        exact (zmod_elim_mem hτ h [(0, 0), (1, 2), (2, 4), (3, 6), (4, 1), (5, 3)]
          (by simp [h0, h1, h2, h3, h4, h5]) (by decide)).elim)
    rcases zmod7_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [h0, h1, h2, h3, h4, h5, h6] <;> decide
  · refine Or.inr fun i ↦ ?_
    have h2 : τ 2 = 6 := by
      rcases zmod7_cases (τ 2) with h | h | h | h | h | h | h
      all_goals (first | exact h |
        exact (zmod_elim_mem hτ h [(0, 0), (1, 3)] (by simp [h0, h1]) (by decide)).elim |
        (exfalso
         have h3 : τ 3 = 6 := by
           rcases zmod7_cases (τ 3) with h' | h' | h' | h' | h' | h' | h' <;> (first | exact h' |
             exact (zmod_elim_mem hτ h' [(0, 0), (1, 3), (2, 1)]
               (by simp [h0, h1, h]) (by decide)).elim)
         have h4 : τ 4 = 2 := by
           rcases zmod7_cases (τ 4) with h' | h' | h' | h' | h' | h' | h' <;> (first | exact h' |
             exact (zmod_elim_mem hτ h' [(0, 0), (1, 3), (2, 1), (3, 6)]
               (by simp [h0, h1, h, h3]) (by decide)).elim)
         rcases zmod7_cases (τ 5) with h' | h' | h' | h' | h' | h' | h' <;>
           exact (zmod_elim_mem hτ h' [(0, 0), (1, 3), (2, 1), (3, 6), (4, 2)]
             (by simp [h0, h1, h, h3, h4]) (by decide)).elim))
    have h3 : τ 3 = 2 := by
      rcases zmod7_cases (τ 3) with h | h | h | h | h | h | h <;> (first | exact h |
        exact (zmod_elim_mem hτ h [(0, 0), (1, 3), (2, 6)] (by simp [h0, h1, h2]) (by decide)).elim)
    have h4 : τ 4 = 5 := by
      rcases zmod7_cases (τ 4) with h | h | h | h | h | h | h <;> (first | exact h |
        exact (zmod_elim_mem hτ h [(0, 0), (1, 3), (2, 6), (3, 2)]
          (by simp [h0, h1, h2, h3]) (by decide)).elim)
    have h5 : τ 5 = 1 := by
      rcases zmod7_cases (τ 5) with h | h | h | h | h | h | h <;> (first | exact h |
        exact (zmod_elim_mem hτ h [(0, 0), (1, 3), (2, 6), (3, 2), (4, 5)]
          (by simp [h0, h1, h2, h3, h4]) (by decide)).elim)
    have h6 : τ 6 = 4 := by
      rcases zmod7_cases (τ 6) with h | h | h | h | h | h | h <;> (first | exact h |
        exact (zmod_elim_mem hτ h [(0, 0), (1, 3), (2, 6), (3, 2), (4, 5), (5, 1)]
          (by simp [h0, h1, h2, h3, h4, h5]) (by decide)).elim)
    rcases zmod7_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [h0, h1, h2, h3, h4, h5, h6] <;> decide

private lemma panmagic_zero_fixed_seven {τ : Equiv.Perm (ZMod 7)}
    (hτ : IsPanmagicPerm τ) (h0 : τ 0 = 0) :
    (∀ i : ZMod 7, τ i = 2 * i) ∨ (∀ i : ZMod 7, τ i = 3 * i) ∨
      (∀ i : ZMod 7, τ i = 4 * i) ∨ (∀ i : ZMod 7, τ i = 5 * i) := by
  have h1_cases : (τ 1 = 2 ∨ τ 1 = 3) ∨ (τ 1 = 4 ∨ τ 1 = 5) := by
    rcases zmod7_cases (τ 1) with h | h | h | h | h | h | h
    all_goals first | exact Or.inl (Or.inl h) | exact Or.inl (Or.inr h) |
      exact Or.inr (Or.inl h) | exact Or.inr (Or.inr h) |
      exact (zelim hτ (by decide) h0 h (by decide)).elim
  rcases h1_cases with h23 | h45
  · rcases panmagic_zero_fixed_seven_two_or_three hτ h0 h23 with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · let δneg : Equiv.Perm (ZMod 7) := shiftPerm 7 ^ 6 * flipPerm 7
    have hδneg : δneg ∈ dihedralPermSubgroup 7 := mul_mem
      (pow_mem (shiftPerm_mem_dihedralPermSubgroup 7) 6) (flipPerm_mem_dihedralPermSubgroup 7)
    let τ' : Equiv.Perm (ZMod 7) := δneg * τ
    have hτ' : IsPanmagicPerm τ' := by
      rw [isPanmagicPerm_def, permMatrix_mul, isPanmagic_permMatrix_mul_iff hδneg]; exact hτ
    have hδneg_apply : ∀ x : ZMod 7, δneg x = -x := fun x ↦ by fin_cases x <;> decide
    have hτ'0 : τ' 0 = 0 := by simp [τ', hδneg_apply, h0]
    have hτ'1 : τ' 1 = 2 ∨ τ' 1 = 3 := by
      rcases h45 with h | h
      · right; simp only [τ', Equiv.Perm.mul_apply, hδneg_apply, h]; decide
      · left; simp only [τ', Equiv.Perm.mul_apply, hδneg_apply, h]; decide
    rcases panmagic_zero_fixed_seven_two_or_three hτ' hτ'0 hτ'1 with h2 | h3
    · refine Or.inr (Or.inr (Or.inr fun i ↦ ?_))
      have hi := h2 i; simp only [τ', Equiv.Perm.mul_apply, hδneg_apply] at hi
      have hm2 : (-2 : ZMod 7) = 5 := by decide
      calc τ i = -(-τ i) := (neg_neg _).symm
        _ = 5 * i := by rw [hi, ← neg_mul, hm2]
    · refine Or.inr (Or.inr (Or.inl fun i ↦ ?_))
      have hi := h3 i; simp only [τ', Equiv.Perm.mul_apply, hδneg_apply] at hi
      have hm3 : (-3 : ZMod 7) = 4 := by decide
      calc τ i = -(-τ i) := (neg_neg _).symm
        _ = 4 * i := by rw [hi, ← neg_mul, hm3]

/-- The union `psiSevenCoset ∪ psiSevenSqCoset` is precisely the set of all panmagic
permutations in `Equiv.Perm (ZMod 7)`. -/
theorem mem_psiSevenCoset_union_psiSevenSqCoset_iff_isPanmagicPerm
    (σ : Equiv.Perm (ZMod 7)) :
    σ ∈ psiSevenCoset ∪ psiSevenSqCoset ↔ IsPanmagicPerm σ := by
  constructor
  · rintro (hσ | hσ)
    · obtain ⟨δ, hδ, rfl⟩ := mem_psiSevenCoset_iff.mp hσ
      rw [isPanmagicPerm_def, permMatrix_mul, isPanmagic_mul_permMatrix_iff hδ]
      exact isPanmagicPerm_psiSeven
    · obtain ⟨δ, hδ, rfl⟩ := mem_psiSevenSqCoset_iff.mp hσ
      rw [isPanmagicPerm_def, permMatrix_mul, isPanmagic_mul_permMatrix_iff hδ]
      exact isPanmagicPerm_psiSeven_sq
  · intro hσ; obtain ⟨s, hs, τ, hτ, hτ0, rfl⟩ := exists_shift_mul_zero_fixed hσ
    have hτ_mem : τ ∈ psiSevenCoset ∪ psiSevenSqCoset := by
      rcases panmagic_zero_fixed_seven hτ hτ0 with h2 | h3 | h4 | h5
      · left; rw [show τ = shiftPerm 7 ^ 6 * (psiSeven * flipPerm 7) by
          ext i; rw [h2 i]; fin_cases i <;> decide, ← dihedral_mul_psiSevenCoset]
        exact Set.mul_mem_mul (pow_mem (shiftPerm_mem_dihedralPermSubgroup 7) 6)
          ⟨flipPerm 7, flipPerm_mem_dihedralPermSubgroup 7, rfl⟩
      · right; rw [show τ = shiftPerm 7 ^ 6 * (psiSeven ^ 2 * flipPerm 7) by
          ext i; rw [h3 i]; fin_cases i <;> decide, ← dihedral_mul_psiSevenSqCoset]
        exact Set.mul_mem_mul (pow_mem (shiftPerm_mem_dihedralPermSubgroup 7) 6)
          ⟨flipPerm 7, flipPerm_mem_dihedralPermSubgroup 7, rfl⟩
      · right; rw [show τ = shiftPerm 7 ^ 3 * psiSeven ^ 2 by
          ext i; rw [h4 i]; fin_cases i <;> decide, ← dihedral_mul_psiSevenSqCoset]
        exact Set.mul_mem_mul (pow_mem (shiftPerm_mem_dihedralPermSubgroup 7) 3)
          psiSeven_sq_mem_psiSevenSqCoset
      · left; rw [show τ = shiftPerm 7 ^ 4 * psiSeven by
          ext i; rw [h5 i]; fin_cases i <;> decide, ← dihedral_mul_psiSevenCoset]
        exact Set.mul_mem_mul (pow_mem (shiftPerm_mem_dihedralPermSubgroup 7) 4)
          psiSeven_mem_psiSevenCoset
    rcases hτ_mem with hτ1 | hτ2
    · left; rw [← dihedral_mul_psiSevenCoset]; exact Set.mul_mem_mul hs hτ1
    · right; rw [← dihedral_mul_psiSevenSqCoset]; exact Set.mul_mem_mul hs hτ2

/-- The union `psiSevenCoset ∪ psiSevenSqCoset` of all panmagic permutations in `S₇` is not
closed under `N`-ary multiplication for any `N ≥ 2`. -/
theorem not_isClosedUnderNaryMul_psiSeven_union (N : ℕ) (hN : 2 ≤ N) :
    ¬ (psiSevenCoset ∪ psiSevenSqCoset).IsClosedUnderNaryMul N := by
  intro hclosed; let b : ℕ := (3 - N % 3) % 3
  have hb_le : b ≤ N := by dsimp [b]; omega
  obtain ⟨k, hk⟩ : 3 ∣ N + b := by dsimp [b]; omega
  let l : List (Equiv.Perm (ZMod 7)) :=
    List.replicate (N - b) psiSeven ++ List.replicate b (psiSeven ^ 2)
  have hprod_mem := hclosed l (by simp only [l, List.length_append, List.length_replicate]; omega)
    (fun a ha ↦ by
      simp only [l, List.mem_append, List.mem_replicate, ne_eq] at ha
      rcases ha with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact Or.inl psiSeven_mem_psiSevenCoset
      · exact Or.inr psiSeven_sq_mem_psiSevenSqCoset)
  rw [show l.prod = (psiSeven ^ 3) ^ k by
    simp only [l, List.prod_append, List.prod_replicate, ← pow_mul, ← pow_add]; congr 1; omega]
    at hprod_mem
  have hpow : (psiSeven ^ 3) ^ k ∈ dihedralPermSubgroup 7 := pow_mem psiSeven_cube_mem_dihedral k
  rcases hprod_mem with h1 | h2
  · obtain ⟨δ, hδ, heq⟩ := mem_psiSevenCoset_iff.mp h1
    exact psiSeven_notMem_dihedral (eq_mul_inv_of_mul_eq heq ▸ mul_mem hpow (inv_mem hδ))
  · obtain ⟨δ, hδ, heq⟩ := mem_psiSevenSqCoset_iff.mp h2
    exact psiSeven_sq_notMem_dihedral (eq_mul_inv_of_mul_eq heq ▸ mul_mem hpow (inv_mem hδ))

/-- Consequently, `psiSevenCoset ∪ psiSevenSqCoset` is not an `N`-ary subgroup for any `N ≥ 2`. -/
theorem not_isNarySubgroup_psiSeven_union (N : ℕ) (hN : 2 ≤ N) :
    ¬ (psiSevenCoset ∪ psiSevenSqCoset).IsNarySubgroup N :=
  fun h ↦ not_isClosedUnderNaryMul_psiSeven_union N hN h.isClosedUnderNaryMul

/-! ### 6. Post covers and normality of `D_n` for `n = 5` and `n = 7` -/

private lemma postCover_leftCoset_eq_closure {n : ℕ} (ψ : Equiv.Perm (ZMod n)) :
    Set.postCover ((fun δ ↦ ψ * δ) '' (dihedralPermSubgroup n : Set (Equiv.Perm (ZMod n)))) =
      Subgroup.closure (insert ψ (dihedralPermSubgroup n : Set (Equiv.Perm (ZMod n)))) := by
  let C := (fun δ ↦ ψ * δ) '' (dihedralPermSubgroup n : Set (Equiv.Perm (ZMod n)))
  have hψ : ψ ∈ C := ⟨1, one_mem _, mul_one _⟩
  apply le_antisymm
  · rw [Set.postCover_le_iff]; rintro _ ⟨δ, hδ, rfl⟩
    exact (Subgroup.closure _).mul_mem (Subgroup.subset_closure (Set.mem_insert _ _))
      (Subgroup.subset_closure (Set.mem_insert_of_mem _ hδ))
  · rw [Subgroup.closure_le]; rintro x (rfl | hx)
    · exact Set.subset_postCover _ hψ
    · have hprod := (Set.postCover C).mul_mem
        ((Set.postCover C).inv_mem (Set.subset_postCover _ hψ))
        (Set.subset_postCover _ ⟨x, hx, rfl⟩)
      rwa [inv_mul_cancel_left] at hprod

theorem postAssociate_psiFiveCoset :
    psiFiveCoset.postAssociate 3 = (dihedralPermSubgroup 5 : Set (Equiv.Perm (ZMod 5))) := by
  rw [Set.postAssociate_def, show (3 - 1 : ℕ) = 1 + 1 by rfl, Set.naryPow_add, Set.naryPow_one]
  exact psiFiveCoset_mul_psiFiveCoset_eq

/-- The Post cover of `psiFiveCoset` equals the subgroup `⟨ψ, D₅⟩`. -/
theorem postCover_psiFiveCoset_eq_closure :
    Set.postCover psiFiveCoset =
      Subgroup.closure (insert psiFive (dihedralPermSubgroup 5 : Set (Equiv.Perm (ZMod 5)))) :=
  postCover_leftCoset_eq_closure psiFive

private lemma mem_postCover_of_mem_postAssociate {G : Type*} [Group G] {C : Set G} {N : ℕ}
    {x : G} (hx : x ∈ C.postAssociate N) : x ∈ Set.postCover C := by
  rw [Set.mem_postAssociate_iff, Set.mem_naryPow_iff] at hx
  obtain ⟨l, _, hm, rfl⟩ := hx
  exact (Set.postCover C).list_prod_mem fun a ha ↦ Set.subset_postCover _ (hm a ha)

theorem coe_postCover_psiFiveCoset :
    (Set.postCover psiFiveCoset : Set (Equiv.Perm (ZMod 5))) =
      psiFiveCoset ∪ (dihedralPermSubgroup 5 : Set (Equiv.Perm (ZMod 5))) := by
  let U : Set (Equiv.Perm (ZMod 5)) :=
    psiFiveCoset ∪ (dihedralPermSubgroup 5 : Set (Equiv.Perm (ZMod 5)))
  have hmul : ∀ a ∈ U, ∀ b ∈ U, a * b ∈ U := by
    rintro a (ha | ha) b (hb | hb)
    · exact Or.inr (psiFiveCoset_mul_psiFiveCoset_subset (Set.mul_mem_mul ha hb))
    · exact Or.inl (psiFiveCoset_mul_dihedral ▸ Set.mul_mem_mul ha hb)
    · exact Or.inl (dihedral_mul_psiFiveCoset ▸ Set.mul_mem_mul ha hb)
    · exact Or.inr (mul_mem ha hb)
  have hinv : ∀ a ∈ U, a⁻¹ ∈ U := by
    rintro a (ha | ha)
    · obtain ⟨δ, hδ, rfl⟩ := mem_psiFiveCoset_iff.mp ha
      refine Or.inl ⟨(psiFive ^ 2)⁻¹ * (psiFive * δ⁻¹ * psiFive⁻¹),
        mul_mem (inv_mem psiFive_sq_mem_dihedral) (psiFive_conj_mem_dihedral (inv_mem hδ)), ?_⟩
      rw [← mul_assoc, pow_two]; group
    · exact Or.inr (inv_mem ha)
  let H : Subgroup (Equiv.Perm (ZMod 5)) :=
    { carrier := U, one_mem' := Or.inr (one_mem _), mul_mem' := fun ha hb ↦ hmul _ ha _ hb,
      inv_mem' := fun ha ↦ hinv _ ha }
  exact congrArg SetLike.coe (show Set.postCover psiFiveCoset = H from le_antisymm
    ((Set.postCover_le_iff).mpr Set.subset_union_left) fun x hx ↦ match hx with
      | Or.inl h => Set.subset_postCover _ h
      | Or.inr h => mem_postCover_of_mem_postAssociate (postAssociate_psiFiveCoset ▸ h))

/-- `dihedralPermSubgroup 5` is a normal subgroup of `Set.postCover psiFiveCoset`. -/
theorem normal_dihedral_subgroupOf_postCover_five :
    ((dihedralPermSubgroup 5).subgroupOf (Set.postCover psiFiveCoset)).Normal :=
  isNarySubgroup_psiFiveCoset.normal_postAssociate_subgroupOf_postCover (by omega)
    postAssociate_psiFiveCoset.symm

private lemma dihedral_mul_eq_mul_dihedral_of_normal {n : ℕ} {C : Set (Equiv.Perm (ZMod n))}
    (hle : dihedralPermSubgroup n ≤ Set.postCover C)
    (hnorm : ((dihedralPermSubgroup n).subgroupOf (Set.postCover C)).Normal)
    {σ : Equiv.Perm (ZMod n)} (hσ : σ ∈ Set.postCover C) :
    (fun δ ↦ σ * δ) '' (dihedralPermSubgroup n : Set (Equiv.Perm (ZMod n))) =
      (fun δ ↦ δ * σ) '' (dihedralPermSubgroup n : Set (Equiv.Perm (ZMod n))) := by
  ext τ; simp only [Set.mem_image, SetLike.mem_coe]; constructor
  · rintro ⟨δ, hδ, rfl⟩
    have hconj : (⟨σ, hσ⟩ : Set.postCover C) * ⟨δ, hle hδ⟩ * (⟨σ, hσ⟩ : Set.postCover C)⁻¹ ∈
        (dihedralPermSubgroup n).subgroupOf (Set.postCover C) := hnorm.conj_mem _ hδ ⟨σ, hσ⟩
    exact ⟨σ * δ * σ⁻¹, Subgroup.mem_subgroupOf.mp hconj, by simp [mul_assoc]⟩
  · rintro ⟨δ, hδ, rfl⟩
    have hconj : (⟨σ, hσ⟩ : Set.postCover C)⁻¹ * ⟨δ, hle hδ⟩ *
        ((⟨σ, hσ⟩ : Set.postCover C)⁻¹)⁻¹ ∈
        (dihedralPermSubgroup n).subgroupOf (Set.postCover C) := hnorm.conj_mem _ hδ ⟨σ, hσ⟩⁻¹
    exact ⟨σ⁻¹ * δ * σ, by simpa [inv_inv] using Subgroup.mem_subgroupOf.mp hconj,
      by simp [mul_assoc]⟩

/-- Left and right cosets of `D₅` agree for every element of `Set.postCover psiFiveCoset`. -/
theorem dihedral_mul_eq_mul_dihedral_five {σ : Equiv.Perm (ZMod 5)}
    (hσ : σ ∈ Set.postCover psiFiveCoset) :
    (fun δ ↦ σ * δ) '' (dihedralPermSubgroup 5 : Set (Equiv.Perm (ZMod 5))) =
      (fun δ ↦ δ * σ) '' (dihedralPermSubgroup 5 : Set (Equiv.Perm (ZMod 5))) :=
  dihedral_mul_eq_mul_dihedral_of_normal
    (fun _ hδ ↦ SetLike.mem_coe.mp (coe_postCover_psiFiveCoset ▸ Or.inr hδ))
    normal_dihedral_subgroupOf_postCover_five hσ

theorem postAssociate_psiSevenCoset :
    psiSevenCoset.postAssociate 4 = (dihedralPermSubgroup 7 : Set (Equiv.Perm (ZMod 7))) := by
  rw [Set.postAssociate_def, show 4 - 1 = 3 by rfl]
  ext δ; rw [Set.mem_naryPow_iff, SetLike.mem_coe]; constructor
  · rintro ⟨l, hl, hmem, rfl⟩; rw [List.length_eq_three] at hl; obtain ⟨a, b, c, rfl⟩ := hl
    have hbc :=
      psiSevenCoset_mul_psiSevenCoset_subset (Set.mul_mem_mul (hmem b (by simp)) (hmem c (by simp)))
    simpa [List.prod_cons, mul_assoc] using
      psiSevenCoset_mul_psiSevenSqCoset_subset (Set.mul_mem_mul (hmem a (by simp)) hbc)
  · intro hδ
    refine ⟨[psiSeven, psiSeven, psiSeven * ((psiSeven ^ 3)⁻¹ * δ)], rfl, ?_,
      by simp only [List.prod_cons, List.prod_nil, mul_one, pow_three]; group⟩
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact psiSeven_mem_psiSevenCoset
    · exact psiSeven_mem_psiSevenCoset
    · exact ⟨_, mul_mem (inv_mem psiSeven_cube_mem_dihedral) hδ, rfl⟩

/-- The Post cover of `psiSevenCoset` equals the subgroup `⟨ψ, D₇⟩`. -/
theorem postCover_psiSevenCoset_eq_closure :
    Set.postCover psiSevenCoset =
      Subgroup.closure (insert psiSeven (dihedralPermSubgroup 7 : Set (Equiv.Perm (ZMod 7)))) :=
  postCover_leftCoset_eq_closure psiSeven

/-- The Post cover of the union `psiSevenCoset ∪ psiSevenSqCoset` of all panmagic permutations in
`S₇` equals `Set.postCover psiSevenCoset`. -/
theorem postCover_psiSeven_union_eq :
    Set.postCover (psiSevenCoset ∪ psiSevenSqCoset) = Set.postCover psiSevenCoset := by
  apply le_antisymm
  · rw [Set.postCover_le_iff]; rintro x (hx | hx)
    · exact Set.subset_postCover _ hx
    · obtain ⟨δ, hδ, rfl⟩ := mem_psiSevenSqCoset_iff.mp hx; rw [pow_two, mul_assoc]
      exact (Set.postCover psiSevenCoset).mul_mem
        (Set.subset_postCover _ psiSeven_mem_psiSevenCoset)
        (Set.subset_postCover _ ⟨δ, hδ, rfl⟩)
  · rw [Set.postCover_le_iff]; exact Set.Subset.trans Set.subset_union_left (Set.subset_postCover _)

theorem coe_postCover_psiSevenCoset :
    (Set.postCover psiSevenCoset : Set (Equiv.Perm (ZMod 7))) =
      psiSevenCoset ∪ psiSevenSqCoset ∪ (dihedralPermSubgroup 7 : Set (Equiv.Perm (ZMod 7))) := by
  let U : Set (Equiv.Perm (ZMod 7)) :=
    psiSevenCoset ∪ psiSevenSqCoset ∪ (dihedralPermSubgroup 7 : Set (Equiv.Perm (ZMod 7)))
  have hmul : ∀ a ∈ U, ∀ b ∈ U, a * b ∈ U := by
    rintro a ((ha | ha) | ha) b ((hb | hb) | hb)
    · exact Or.inl (Or.inr (psiSevenCoset_mul_psiSevenCoset_subset (Set.mul_mem_mul ha hb)))
    · exact Or.inr (psiSevenCoset_mul_psiSevenSqCoset_subset (Set.mul_mem_mul ha hb))
    · exact Or.inl (Or.inl (psiSevenCoset_mul_dihedral ▸ Set.mul_mem_mul ha hb))
    · exact Or.inr (psiSevenSqCoset_mul_psiSevenCoset_subset (Set.mul_mem_mul ha hb))
    · exact Or.inl (Or.inl (psiSevenSqCoset_mul_psiSevenSqCoset_subset (Set.mul_mem_mul ha hb)))
    · exact Or.inl (Or.inr (psiSevenSqCoset_mul_dihedral ▸ Set.mul_mem_mul ha hb))
    · exact Or.inl (Or.inl (dihedral_mul_psiSevenCoset ▸ Set.mul_mem_mul ha hb))
    · exact Or.inl (Or.inr (dihedral_mul_psiSevenSqCoset ▸ Set.mul_mem_mul ha hb))
    · exact Or.inr (mul_mem ha hb)
  have hinv : ∀ a ∈ U, a⁻¹ ∈ U := by
    rintro a ((ha | ha) | ha)
    · obtain ⟨δ, hδ, rfl⟩ := mem_psiSevenCoset_iff.mp ha
      refine Or.inl (Or.inr ⟨(psiSeven ^ 3)⁻¹ * (psiSeven * δ⁻¹ * psiSeven⁻¹),
        mul_mem (inv_mem psiSeven_cube_mem_dihedral) (psiSeven_conj_mem_dihedral (inv_mem hδ)), ?_⟩)
      rw [← mul_assoc, pow_three, pow_two]; group
    · obtain ⟨δ, hδ, rfl⟩ := mem_psiSevenSqCoset_iff.mp ha
      refine Or.inl (Or.inl ⟨(psiSeven ^ 3)⁻¹ * (psiSeven * (psiSeven * δ⁻¹ * psiSeven⁻¹) *
          psiSeven⁻¹),
        mul_mem (inv_mem psiSeven_cube_mem_dihedral)
          (psiSeven_conj_mem_dihedral (psiSeven_conj_mem_dihedral (inv_mem hδ))), ?_⟩)
      rw [← mul_assoc, pow_three, pow_two]; group
    · exact Or.inr (inv_mem ha)
  let H : Subgroup (Equiv.Perm (ZMod 7)) :=
    { carrier := U, one_mem' := Or.inr (one_mem _), mul_mem' := fun ha hb ↦ hmul _ ha _ hb,
      inv_mem' := fun ha ↦ hinv _ ha }
  exact congrArg SetLike.coe (show Set.postCover psiSevenCoset = H from le_antisymm
    ((Set.postCover_le_iff).mpr (Set.Subset.trans Set.subset_union_left Set.subset_union_left))
    fun x hx ↦ match hx with
      | Or.inl (Or.inl h) => Set.subset_postCover _ h
      | Or.inl (Or.inr h) =>
          postCover_psiSeven_union_eq ▸ Set.subset_postCover _ (Or.inr h)
      | Or.inr h => mem_postCover_of_mem_postAssociate (postAssociate_psiSevenCoset ▸ h))

/-- `dihedralPermSubgroup 7` is a normal subgroup of `Set.postCover psiSevenCoset`. -/
theorem normal_dihedral_subgroupOf_postCover_seven :
    ((dihedralPermSubgroup 7).subgroupOf (Set.postCover psiSevenCoset)).Normal :=
  isNarySubgroup_psiSevenCoset.normal_postAssociate_subgroupOf_postCover (by omega)
    postAssociate_psiSevenCoset.symm

/-- Left and right cosets of `D₇` agree for every element of `Set.postCover psiSevenCoset`. -/
theorem dihedral_mul_eq_mul_dihedral_seven {σ : Equiv.Perm (ZMod 7)}
    (hσ : σ ∈ Set.postCover psiSevenCoset) :
    (fun δ ↦ σ * δ) '' (dihedralPermSubgroup 7 : Set (Equiv.Perm (ZMod 7))) =
      (fun δ ↦ δ * σ) '' (dihedralPermSubgroup 7 : Set (Equiv.Perm (ZMod 7))) :=
  dihedral_mul_eq_mul_dihedral_of_normal
    (fun _ hδ ↦ SetLike.mem_coe.mp (coe_postCover_psiSevenCoset ▸ Or.inr hδ))
    normal_dihedral_subgroupOf_postCover_seven hσ

end Papers.arxiv_2606_22221
