module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Math Dicker, "The Significance of
   Proposition II in Galois' Mémoire, The Origin of Galois Automorphisms", arXiv:2607.20147
   (v1), https://arxiv.org/abs/2607.20147v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.FieldTheory.Minpoly.Field
public import Papers.arxiv_2607_20147.CubicExample
public import Papers.arxiv_2607_20147.PermutationsAndSubstitutions
public import Papers.arxiv_2607_20147.PrimitiveElementAndTheta
public import Papers.arxiv_2607_20147.PropositionII

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Concrete Cubic Example: Coset Factorizations and Minimal Polynomials

Formalizes Section 8 (`\label{sec:voorbeeld}`, L872–1067) of `arXiv:2607.20147v1` under standard
Lean axioms for `X ^ 3 - 2 : ℚ[X]` and `V₁ = x₁ + 3 x₂ + 5 x₃`, `minpoly ℚ V₁ = X ^ 6 + 6912`, and
`exists_cubic_splittingField_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_20147

open Polynomial
open Equiv (Perm swap)
open IntermediateField.AdjoinSimple (gen coe_gen)
open scoped IntermediateField Pointwise

private lemma map_x6_plus_6912 {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) :
    (X ^ 6 + 6912 : R[X]).map f = X ^ 6 + 6912 := by
  simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat]

private lemma prod_partition_eq {M : Type*} [CommMonoid M] {A B C : Finset (Perm (Fin 3))}
    (h : Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧ A ∪ B ∪ C = Finset.univ)
    (f : Perm (Fin 3) → M) :
    (∏ s ∈ A, f s) * (∏ s ∈ B, f s) * (∏ s ∈ C, f s) = ∏ s : Perm (Fin 3), f s := by
  rw [← Finset.prod_union h.1,
    ← Finset.prod_union (Finset.disjoint_union_left.mpr ⟨h.2.1, h.2.2.1⟩), h.2.2.2]

/-- The left coset `{123, 132}` of `subgroup23` in `Equiv.Perm (Fin 3)`. -/
def leftCoset123 : Finset (Perm (Fin 3)) := {1, swap 1 2}
/-- The left coset `{231, 213}` of `subgroup23` in `Equiv.Perm (Fin 3)`. -/
def leftCoset231 : Finset (Perm (Fin 3)) := {perm231, swap 0 1}
/-- The left coset `{312, 321}` of `subgroup23` in `Equiv.Perm (Fin 3)`. -/
def leftCoset312 : Finset (Perm (Fin 3)) := {perm312, swap 0 2}
/-- Definitional characterization of `leftCoset123`. -/
theorem leftCoset123_def : leftCoset123 = {1, swap 1 2} := by rfl
/-- Definitional characterization of `leftCoset231`. -/
theorem leftCoset231_def : leftCoset231 = {perm231, swap 0 1} := by rfl
/-- Definitional characterization of `leftCoset312`. -/
theorem leftCoset312_def : leftCoset312 = {perm312, swap 0 2} := by rfl
/-- Membership characterization for `leftCoset123`. -/
@[simp] theorem mem_leftCoset123_iff {σ : Perm (Fin 3)} :
    σ ∈ leftCoset123 ↔ σ = 1 ∨ σ = swap 1 2 := by simp [leftCoset123_def]
/-- Membership characterization for `leftCoset231`. -/
@[simp] theorem mem_leftCoset231_iff {σ : Perm (Fin 3)} :
    σ ∈ leftCoset231 ↔ σ = perm231 ∨ σ = swap 0 1 := by simp [leftCoset231_def]
/-- Membership characterization for `leftCoset312`. -/
@[simp] theorem mem_leftCoset312_iff {σ : Perm (Fin 3)} :
    σ ∈ leftCoset312 ↔ σ = perm312 ∨ σ = swap 0 2 := by simp [leftCoset312_def]
/-- Left cosets of `subgroup23` equal `permLeftCosetFinset` and partition `S₃`. -/
theorem leftCosets_eq_and_partition :
    (leftCoset123 = permLeftCosetFinset subgroup23 1 ∧
      leftCoset231 = permLeftCosetFinset subgroup23 perm231 ∧
      leftCoset312 = permLeftCosetFinset subgroup23 perm312) ∧
    Disjoint leftCoset123 leftCoset231 ∧ Disjoint leftCoset123 leftCoset312 ∧
    Disjoint leftCoset231 leftCoset312 ∧
    leftCoset123 ∪ leftCoset231 ∪ leftCoset312 = Finset.univ := by
  refine ⟨⟨?_, ?_, ?_⟩,
    by rw [leftCoset123_def, leftCoset231_def, perm231_def]; decide,
    by rw [leftCoset123_def, leftCoset312_def, perm312_def]; decide,
    by rw [leftCoset231_def, leftCoset312_def, perm231_def, perm312_def]; decide,
    Finset.ext fun σ ↦ by rcases perm_fin3_cases σ with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [mem_leftCoset123_iff, mem_leftCoset231_iff, mem_leftCoset312_iff]⟩ <;>
    ext σ <;> simp only [mem_leftCoset123_iff, mem_leftCoset231_iff, mem_leftCoset312_iff,
      mem_permLeftCosetFinset_iff, mem_leftCoset_iff, SetLike.mem_coe, mem_subgroup23_iff] <;>
    rcases perm_fin3_cases σ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (try rw [perm231_def]) <;> (try rw [perm312_def]) <;> decide
/-- Left cosets are *groupes de permutations* with *groupes de substitutions* `⟨23⟩, ⟨13⟩, ⟨12⟩`. -/
theorem leftCosets_isGroupeDePermutations_and_subst :
    IsGroupeDePermutations (leftCoset123 : Set (Perm (Fin 3))) ∧
      IsGroupeDePermutations (leftCoset231 : Set (Perm (Fin 3))) ∧
      IsGroupeDePermutations (leftCoset312 : Set (Perm (Fin 3))) ∧
      ∀ h1 h2 h3, substitutionSubgroup (leftCoset123 : Set (Perm (Fin 3))) h1 = subgroup23 ∧
        substitutionSubgroup (leftCoset231 : Set (Perm (Fin 3))) h2 = subgroup13 ∧
        substitutionSubgroup (leftCoset312 : Set (Perm (Fin 3))) h3 = subgroup12 := by
  have ⟨h1, h2, h3⟩ := leftCosets_eq_and_partition.1
  refine ⟨h1 ▸ coe_permLeftCosetFinset _ _ ▸ isGroupeDePermutations_leftCoset _ _,
    h2 ▸ coe_permLeftCosetFinset _ _ ▸ isGroupeDePermutations_leftCoset _ _,
    h3 ▸ coe_permLeftCosetFinset _ _ ▸ isGroupeDePermutations_leftCoset _ _,
    fun _ _ _ ↦ ⟨?_, ?_, ?_⟩⟩ <;> ext s <;>
    (simp only [mem_substitutionSubgroup_iff, h1, h2, h3, coe_permLeftCosetFinset,
       groupeDeSubstitutions_leftCoset]; simp only [map_one, one_smul,
       conj_perm231_subgroup23, conj_perm312_subgroup23, SetLike.mem_coe])

/-- The right coset `{123, 132}` of `subgroup23` in `Equiv.Perm (Fin 3)`. -/
def rightCoset123 : Finset (Perm (Fin 3)) := {1, swap 1 2}
/-- The right coset `{231, 321}` of `subgroup23` in `Equiv.Perm (Fin 3)`. -/
def rightCoset231 : Finset (Perm (Fin 3)) := {perm231, swap 0 2}
/-- The right coset `{312, 213}` of `subgroup23` in `Equiv.Perm (Fin 3)`. -/
def rightCoset312 : Finset (Perm (Fin 3)) := {perm312, swap 0 1}
/-- Definitional characterization of `rightCoset123`. -/
theorem rightCoset123_def : rightCoset123 = {1, swap 1 2} := by rfl
/-- Definitional characterization of `rightCoset231`. -/
theorem rightCoset231_def : rightCoset231 = {perm231, swap 0 2} := by rfl
/-- Definitional characterization of `rightCoset312`. -/
theorem rightCoset312_def : rightCoset312 = {perm312, swap 0 1} := by rfl
/-- Membership characterization for `rightCoset123`. -/
@[simp] theorem mem_rightCoset123_iff {σ : Perm (Fin 3)} :
    σ ∈ rightCoset123 ↔ σ = 1 ∨ σ = swap 1 2 := by simp [rightCoset123_def]
/-- Membership characterization for `rightCoset231`. -/
@[simp] theorem mem_rightCoset231_iff {σ : Perm (Fin 3)} :
    σ ∈ rightCoset231 ↔ σ = perm231 ∨ σ = swap 0 2 := by simp [rightCoset231_def]
/-- Membership characterization for `rightCoset312`. -/
@[simp] theorem mem_rightCoset312_iff {σ : Perm (Fin 3)} :
    σ ∈ rightCoset312 ↔ σ = perm312 ∨ σ = swap 0 1 := by simp [rightCoset312_def]
/-- Right cosets of `subgroup23` equal `permRightCosetFinset` and partition `S₃`. -/
theorem rightCosets_eq_and_partition :
    (rightCoset123 = permRightCosetFinset subgroup23 1 ∧
      rightCoset231 = permRightCosetFinset subgroup23 perm231 ∧
      rightCoset312 = permRightCosetFinset subgroup23 perm312) ∧
    Disjoint rightCoset123 rightCoset231 ∧ Disjoint rightCoset123 rightCoset312 ∧
    Disjoint rightCoset231 rightCoset312 ∧
    rightCoset123 ∪ rightCoset231 ∪ rightCoset312 = Finset.univ := by
  refine ⟨⟨?_, ?_, ?_⟩,
    by rw [rightCoset123_def, rightCoset231_def, perm231_def]; decide,
    by rw [rightCoset123_def, rightCoset312_def, perm312_def]; decide,
    by rw [rightCoset231_def, rightCoset312_def, perm231_def, perm312_def]; decide,
    Finset.ext fun σ ↦ by rcases perm_fin3_cases σ with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [mem_rightCoset123_iff, mem_rightCoset231_iff, mem_rightCoset312_iff]⟩ <;>
    ext σ <;> simp only [mem_rightCoset123_iff, mem_rightCoset231_iff, mem_rightCoset312_iff,
      mem_permRightCosetFinset_iff, mem_rightCoset_iff, SetLike.mem_coe, mem_subgroup23_iff] <;>
    rcases perm_fin3_cases σ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (try rw [perm231_def]) <;> (try rw [perm312_def]) <;> decide
/-- Right cosets are *groupes de permutations* sharing the *groupe de substitutions* `⟨(23)⟩`. -/
theorem rightCosets_isGroupeDePermutations_and_subst :
    IsGroupeDePermutations (rightCoset123 : Set (Perm (Fin 3))) ∧
      IsGroupeDePermutations (rightCoset231 : Set (Perm (Fin 3))) ∧
      IsGroupeDePermutations (rightCoset312 : Set (Perm (Fin 3))) ∧
      ∀ h1 h2 h3, substitutionSubgroup (rightCoset123 : Set (Perm (Fin 3))) h1 = subgroup23 ∧
        substitutionSubgroup (rightCoset231 : Set (Perm (Fin 3))) h2 = subgroup23 ∧
        substitutionSubgroup (rightCoset312 : Set (Perm (Fin 3))) h3 = subgroup23 := by
  have ⟨h1, h2, h3⟩ := rightCosets_eq_and_partition.1
  refine ⟨h1 ▸ coe_permRightCosetFinset _ _ ▸ isGroupeDePermutations_rightCoset _ _,
    h2 ▸ coe_permRightCosetFinset _ _ ▸ isGroupeDePermutations_rightCoset _ _,
    h3 ▸ coe_permRightCosetFinset _ _ ▸ isGroupeDePermutations_rightCoset _ _,
    fun _ _ _ ↦ ⟨?_, ?_, ?_⟩⟩ <;> ext s <;>
    simp only [mem_substitutionSubgroup_iff, h1, h2, h3, coe_permRightCosetFinset,
      groupeDeSubstitutions_rightCoset, SetLike.mem_coe]

/-- The even coset `A₃ = {123, 231, 312}` in `Equiv.Perm (Fin 3)`. -/
def altCosetEven : Finset (Perm (Fin 3)) := {1, perm231, perm312}
/-- The odd coset `{132, 321, 213}` of `A₃` in `Equiv.Perm (Fin 3)`. -/
def altCosetOdd : Finset (Perm (Fin 3)) := {swap 1 2, swap 0 2, swap 0 1}
/-- Definitional characterization of `altCosetEven`. -/
theorem altCosetEven_def : altCosetEven = {1, perm231, perm312} := by rfl
/-- Definitional characterization of `altCosetOdd`. -/
theorem altCosetOdd_def : altCosetOdd = {swap 1 2, swap 0 2, swap 0 1} := by rfl
/-- Membership characterization for `altCosetEven`. -/
@[simp] theorem mem_altCosetEven_iff {σ : Perm (Fin 3)} :
    σ ∈ altCosetEven ↔ σ = 1 ∨ σ = perm231 ∨ σ = perm312 := by simp [altCosetEven_def]
/-- Membership characterization for `altCosetOdd`. -/
@[simp] theorem mem_altCosetOdd_iff {σ : Perm (Fin 3)} :
    σ ∈ altCosetOdd ↔ σ = swap 1 2 ∨ σ = swap 0 2 ∨ σ = swap 0 1 := by simp [altCosetOdd_def]
/-- `altCosetEven` and `altCosetOdd` match left/right cosets of `A₃` and partition `S₃`. -/
theorem altCosets_eq_and_partition :
    ((altCosetEven = permLeftCosetFinset (alternatingGroup (Fin 3)) 1 ∧
        altCosetEven = permRightCosetFinset (alternatingGroup (Fin 3)) 1) ∧
      (altCosetOdd = permLeftCosetFinset (alternatingGroup (Fin 3)) (swap 1 2) ∧
        altCosetOdd = permRightCosetFinset (alternatingGroup (Fin 3)) (swap 1 2))) ∧
    Disjoint altCosetEven altCosetOdd ∧ altCosetEven ∪ altCosetOdd = Finset.univ := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩,
    by rw [altCosetEven_def, altCosetOdd_def, perm231_def, perm312_def]; decide,
    Finset.ext fun σ ↦ by rcases perm_fin3_cases σ with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [mem_altCosetEven_iff, mem_altCosetOdd_iff]⟩ <;>
    ext σ <;> simp only [mem_altCosetEven_iff, mem_altCosetOdd_iff, mem_permLeftCosetFinset_iff,
      mem_permRightCosetFinset_iff, mem_leftCoset_iff, mem_rightCoset_iff, SetLike.mem_coe,
      mem_alternatingGroup_fin3_iff] <;>
    rcases perm_fin3_cases σ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rw [perm231_def, perm312_def] <;> decide
/-- `altCosetEven` and `altCosetOdd` are *groupes de permutations* with substitution group `A₃`. -/
theorem altCosets_isGroupeDePermutations_and_subst :
    IsGroupeDePermutations (altCosetEven : Set (Perm (Fin 3))) ∧
      IsGroupeDePermutations (altCosetOdd : Set (Perm (Fin 3))) ∧
      ∀ h1 h2,
        substitutionSubgroup (altCosetEven : Set (Perm (Fin 3))) h1 = alternatingGroup (Fin 3) ∧
        substitutionSubgroup (altCosetOdd : Set (Perm (Fin 3))) h2 = alternatingGroup (Fin 3) := by
  have hc := altCosets_eq_and_partition.1
  refine ⟨hc.1.2 ▸ coe_permRightCosetFinset _ _ ▸ isGroupeDePermutations_rightCoset _ _,
    hc.2.2 ▸ coe_permRightCosetFinset _ _ ▸ isGroupeDePermutations_rightCoset _ _,
    fun _ _ ↦ ⟨?_, ?_⟩⟩ <;> ext s <;>
    simp only [mem_substitutionSubgroup_iff, hc.1.2, hc.2.2, coe_permRightCosetFinset,
      groupeDeSubstitutions_rightCoset, SetLike.mem_coe]

section FieldL
variable {L : Type*} [Field L] [Algebra ℚ L]

private lemma algebraMap_gen (x : L) :
    algebraMap ℚ⟮x⟯ L (gen ℚ x) = x := by rw [IntermediateField.algebraMap_apply, coe_gen]

private lemma prod_pair_val (α ω : L)
    {W : Finset (Perm (Fin 3))} {a b : Perm (Fin 3)} (hW : W = {a, b}) (hne : a ≠ b) {u v p q : L}
    (ha : linearFormVal cubicCoeffs (cubicRoots α ω) a = u)
    (hb : linearFormVal cubicCoeffs (cubicRoots α ω) b = v)
    (hp : -(u + v) = p) (hq : u * v = q) :
    ∏ s ∈ W, (X - C (linearFormVal cubicCoeffs (cubicRoots α ω) s)) = X ^ 2 + C p * X + C q := by
  rw [hW, Finset.prod_pair hne, ha, hb, ← hp, ← hq]; simp only [C_neg, C_add, C_mul]; ring

private lemma prod_triple_val (α ω : L)
    {W : Finset (Perm (Fin 3))} {a b c : Perm (Fin 3)} (hW : W = {a, b, c})
    (hab : a ∉ ({b, c} : Finset (Perm (Fin 3)))) (hbc : b ≠ c) {u v w d : L}
    (ha : linearFormVal cubicCoeffs (cubicRoots α ω) a = u)
    (hb : linearFormVal cubicCoeffs (cubicRoots α ω) b = v)
    (hc : linearFormVal cubicCoeffs (cubicRoots α ω) c = w)
    (hs : u + v + w = 0) (hp : u * v + u * w + v * w = 0) (ht : -(u * v * w) = d) :
    ∏ s ∈ W, (X - C (linearFormVal cubicCoeffs (cubicRoots α ω) s)) = X ^ 3 + C d := by
  rw [hW, Finset.prod_insert hab, Finset.prod_pair hbc, ha, hb, hc,
    show (X - C u) * ((X - C v) * (X - C w)) = X ^ 3 - C (u + v + w) * X ^ 2 +
      C (u * v + u * w + v * w) * X + C (-(u * v * w)) by simp only [C_neg, C_add, C_mul]; ring,
    hs, hp, ht]; simp only [map_zero, zero_mul, sub_zero, add_zero]

/-- Explicit quadratic polynomials over `L` for `leftCoset123`, `leftCoset231`, `leftCoset312`. -/
theorem prod_leftCosets_eq {α ω : L} (hω : ω ^ 2 + ω + 1 = 0) :
    (∏ s ∈ leftCoset123, (X - C (linearFormVal cubicCoeffs (cubicRoots α ω) s)) =
        X ^ 2 + C (6 * α) * X + C (12 * α ^ 2)) ∧
      (∏ s ∈ leftCoset231, (X - C (linearFormVal cubicCoeffs (cubicRoots α ω) s)) =
        X ^ 2 + C (6 * ω * α) * X + C (12 * ω ^ 2 * α ^ 2)) ∧
      (∏ s ∈ leftCoset312, (X - C (linearFormVal cubicCoeffs (cubicRoots α ω) s)) =
        X ^ 2 + C (6 * ω ^ 2 * α) * X + C (12 * ω * α ^ 2)) :=
  ⟨prod_pair_val α ω leftCoset123_def (by decide) (linearFormVal_cubic_123 hω)
      (linearFormVal_cubic_132 hω) (by ring) (by linear_combination -4 * α ^ 2 * hω),
    prod_pair_val α ω leftCoset231_def (by rw [perm231_def]; decide) (linearFormVal_cubic_231 hω)
      (linearFormVal_cubic_213 hω) (by ring) (by linear_combination -4 * α ^ 2 * hω),
    prod_pair_val α ω leftCoset312_def (by rw [perm312_def]; decide) (linearFormVal_cubic_312 hω)
      (linearFormVal_cubic_321 hω) (by linear_combination -6 * α * hω)
      (by linear_combination 8 * α ^ 2 * hω)⟩

/-- The quadratic factor `X ^ 2 + 6 α X + 12 α ^ 2` over `ℚ⟮α⟯` from `rightCoset123`. -/
noncomputable def rightCosetPoly123 (α : L) : ℚ⟮α⟯[X] :=
  X ^ 2 + C (6 * gen ℚ α) * X + C (12 * gen ℚ α ^ 2)
/-- The quadratic factor `X ^ 2 - 6 α X + 12 α ^ 2` over `ℚ⟮α⟯` from `rightCoset231`. -/
noncomputable def rightCosetPoly231 (α : L) : ℚ⟮α⟯[X] :=
  X ^ 2 - C (6 * gen ℚ α) * X + C (12 * gen ℚ α ^ 2)
/-- The quadratic factor `X ^ 2 + 12 α ^ 2` over `ℚ⟮α⟯` from `rightCoset312`. -/
noncomputable def rightCosetPoly312 (α : L) : ℚ⟮α⟯[X] := X ^ 2 + C (12 * gen ℚ α ^ 2)
/-- Definitional characterization of `rightCosetPoly123`. -/
theorem rightCosetPoly123_def (α : L) :
    rightCosetPoly123 α = X ^ 2 + C (6 * gen ℚ α) * X + C (12 * gen ℚ α ^ 2) := by rfl
/-- Definitional characterization of `rightCosetPoly231`. -/
theorem rightCosetPoly231_def (α : L) :
    rightCosetPoly231 α = X ^ 2 - C (6 * gen ℚ α) * X + C (12 * gen ℚ α ^ 2) := by rfl
/-- Definitional characterization of `rightCosetPoly312`. -/
theorem rightCosetPoly312_def (α : L) :
    rightCosetPoly312 α = X ^ 2 + C (12 * gen ℚ α ^ 2) := by rfl
/-- Base change of `rightCosetPoly123`, `rightCosetPoly231`, `rightCosetPoly312` to `L[X]`. -/
theorem rightCosetPoly_maps (α : L) :
    (rightCosetPoly123 α).map (algebraMap ℚ⟮α⟯ L) =
        X ^ 2 + C (6 * α) * X + C (12 * α ^ 2) ∧
      (rightCosetPoly231 α).map (algebraMap ℚ⟮α⟯ L) =
        X ^ 2 - C (6 * α) * X + C (12 * α ^ 2) ∧
      (rightCosetPoly312 α).map (algebraMap ℚ⟮α⟯ L) = X ^ 2 + C (12 * α ^ 2) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [rightCosetPoly123_def, rightCosetPoly231_def, rightCosetPoly312_def,
      Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul,
      Polynomial.map_X, Polynomial.map_C] <;>
    simp only [map_mul, map_pow, map_ofNat, algebraMap_gen]
/-- Explicit quadratic polynomials over `L` associated with the three right cosets. -/
theorem prod_rightCosets_eq {α ω : L} (hω : ω ^ 2 + ω + 1 = 0) :
    (∏ s ∈ rightCoset123, (X - C (linearFormVal cubicCoeffs (cubicRoots α ω) s)) =
        X ^ 2 + C (6 * α) * X + C (12 * α ^ 2)) ∧
      (∏ s ∈ rightCoset231, (X - C (linearFormVal cubicCoeffs (cubicRoots α ω) s)) =
        X ^ 2 - C (6 * α) * X + C (12 * α ^ 2)) ∧
      (∏ s ∈ rightCoset312, (X - C (linearFormVal cubicCoeffs (cubicRoots α ω) s)) =
        X ^ 2 + C (12 * α ^ 2)) :=
  ⟨(show rightCoset123 = leftCoset123 by rfl) ▸ (prod_leftCosets_eq hω).1,
    by
      simpa only [map_neg, neg_mul, sub_eq_add_neg] using prod_pair_val α ω rightCoset231_def
        (by rw [perm231_def]; decide) (linearFormVal_cubic_231 hω) (linearFormVal_cubic_321 hω)
        (p := -(6 * α)) (q := 12 * α ^ 2) (by ring) (by linear_combination -4 * α ^ 2 * hω),
    by
      simpa only [map_zero, zero_mul, add_zero] using prod_pair_val α ω rightCoset312_def
        (by rw [perm312_def]; decide) (linearFormVal_cubic_312 hω) (linearFormVal_cubic_213 hω)
        (p := 0) (q := 12 * α ^ 2) (by ring) (by linear_combination -16 * α ^ 2 * hω)⟩
/-- Product of the three right-coset quadratic factors in `ℚ⟮α⟯[X]` and `L[X]` is `X ^ 6 + 6912`. -/
theorem rightCosetPoly_prod_eq {α : L} (hα : α ^ 3 = 2) :
    rightCosetPoly123 α * rightCosetPoly231 α * rightCosetPoly312 α = X ^ 6 + 6912 ∧
      (X ^ 2 + C (6 * α) * X + C (12 * α ^ 2)) * (X ^ 2 - C (6 * α) * X + C (12 * α ^ 2)) *
        (X ^ 2 + C (12 * α ^ 2)) = X ^ 6 + 6912 := by
  have hg3 : (gen ℚ α) ^ 3 = 2 :=
    (algebraMap ℚ⟮α⟯ L).injective (by rw [map_pow, algebraMap_gen, hα, map_ofNat])
  have hq : rightCosetPoly123 α * rightCosetPoly231 α * rightCosetPoly312 α = X ^ 6 + 6912 := by
    rw [rightCosetPoly123_def, rightCosetPoly231_def, rightCosetPoly312_def,
      show (X ^ 2 + C (6 * gen ℚ α) * X + C (12 * gen ℚ α ^ 2)) *
          (X ^ 2 - C (6 * gen ℚ α) * X + C (12 * gen ℚ α ^ 2)) * (X ^ 2 + C (12 * gen ℚ α ^ 2)) =
        X ^ 6 + C (1728 * ((gen ℚ α) ^ 3) ^ 2) by simp only [C_mul, C_pow, C_ofNat]; ring,
      hg3, show (1728 : ℚ⟮α⟯) * 2 ^ 2 = 6912 by ring, map_ofNat]
  exact ⟨hq, by rw [← (rightCosetPoly_maps α).1, ← (rightCosetPoly_maps α).2.1,
    ← (rightCosetPoly_maps α).2.2, ← Polynomial.map_mul, ← Polynomial.map_mul, hq,
    map_x6_plus_6912]⟩

/-- The cubic factor `X ^ 3 + 48 * (1 + 2 * ω)` over `ℚ⟮ω⟯` from `altCosetEven`. -/
noncomputable def altCosetPolyEven (ω : L) : ℚ⟮ω⟯[X] := X ^ 3 + C (48 * (1 + 2 * gen ℚ ω))
/-- The cubic factor `X ^ 3 - 48 * (1 + 2 * ω)` over `ℚ⟮ω⟯` from `altCosetOdd`. -/
noncomputable def altCosetPolyOdd (ω : L) : ℚ⟮ω⟯[X] := X ^ 3 - C (48 * (1 + 2 * gen ℚ ω))
/-- Definitional characterization of `altCosetPolyEven`. -/
theorem altCosetPolyEven_def (ω : L) :
    altCosetPolyEven ω = X ^ 3 + C (48 * (1 + 2 * gen ℚ ω)) := by rfl
/-- Definitional characterization of `altCosetPolyOdd`. -/
theorem altCosetPolyOdd_def (ω : L) :
    altCosetPolyOdd ω = X ^ 3 - C (48 * (1 + 2 * gen ℚ ω)) := by rfl
/-- Base change of `altCosetPolyEven ω` and `altCosetPolyOdd ω` to `L[X]`. -/
theorem altCosetPoly_maps (ω : L) :
    (altCosetPolyEven ω).map (algebraMap ℚ⟮ω⟯ L) = X ^ 3 + C (48 * (1 + 2 * ω)) ∧
      (altCosetPolyOdd ω).map (algebraMap ℚ⟮ω⟯ L) = X ^ 3 - C (48 * (1 + 2 * ω)) := by
  refine ⟨?_, ?_⟩ <;>
    simp only [altCosetPolyEven_def, altCosetPolyOdd_def, Polynomial.map_add, Polynomial.map_sub,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C] <;>
    simp only [map_mul, map_add, map_one, map_ofNat, algebraMap_gen]
/-- Explicit cubic polynomials over `L` associated with `altCosetEven` and `altCosetOdd`. -/
theorem prod_altCosets_eq {α ω : L} (hα : α ^ 3 = 2) (hω : ω ^ 2 + ω + 1 = 0) :
    (∏ s ∈ altCosetEven, (X - C (linearFormVal cubicCoeffs (cubicRoots α ω) s)) =
        X ^ 3 + C (48 * (1 + 2 * ω))) ∧
      (∏ s ∈ altCosetOdd, (X - C (linearFormVal cubicCoeffs (cubicRoots α ω) s)) =
        X ^ 3 - C (48 * (1 + 2 * ω))) :=
  ⟨prod_triple_val α ω altCosetEven_def
      (by rw [Finset.mem_insert, Finset.mem_singleton, perm231_def, perm312_def]; decide)
      (by rw [perm231_def, perm312_def]; decide) (linearFormVal_cubic_123 hω)
      (linearFormVal_cubic_231 hω) (linearFormVal_cubic_312 hω) (by ring)
      (by linear_combination -12 * α ^ 2 * hω)
      (by linear_combination (24 * (1 + 2 * ω)) * hα - 8 * α ^ 3 * (1 + 2 * ω) * hω),
    by
      simpa only [map_neg, sub_eq_add_neg] using prod_triple_val α ω altCosetOdd_def
        (by decide) (by decide) (linearFormVal_cubic_132 hω) (linearFormVal_cubic_321 hω)
        (linearFormVal_cubic_213 hω) (d := -(48 * (1 + 2 * ω))) (by ring)
        (by linear_combination -12 * α ^ 2 * hω)
        (by linear_combination -(24 * (1 + 2 * ω)) * hα + 8 * α ^ 3 * (1 + 2 * ω) * hω)⟩
/-- Product of `altCosetPolyEven ω` and `altCosetPolyOdd ω` over `ℚ⟮ω⟯` and `L`. -/
theorem altCosetPoly_prod_eq {ω : L} (hω : ω ^ 2 + ω + 1 = 0) :
    altCosetPolyEven ω * altCosetPolyOdd ω = X ^ 6 + 6912 ∧
      (X ^ 3 + C (48 * (1 + 2 * ω))) * (X ^ 3 - C (48 * (1 + 2 * ω))) = X ^ 6 + 6912 := by
  set s := 1 + 2 * gen ℚ ω
  have hs2 : s ^ 2 = -3 := (algebraMap ℚ⟮ω⟯ L).injective (by
    simp only [s, map_pow, map_add, map_one, map_mul, map_ofNat, map_neg, algebraMap_gen]
    exact one_add_two_mul_omega_sq hω)
  have hq : altCosetPolyEven ω * altCosetPolyOdd ω = X ^ 6 + 6912 := by
    rw [altCosetPolyEven_def, altCosetPolyOdd_def,
      show (X ^ 3 + C (48 * s)) * (X ^ 3 - C (48 * s)) = X ^ 6 - C (2304 * s ^ 2) by
        simp only [C_mul, C_pow, C_ofNat]; ring,
      hs2, show (2304 : ℚ⟮ω⟯) * -3 = -6912 by ring, map_neg, map_ofNat, sub_neg_eq_add]
  exact ⟨hq, by rw [← (altCosetPoly_maps ω).1, ← (altCosetPoly_maps ω).2, ← Polynomial.map_mul,
    hq, map_x6_plus_6912]⟩

section SplittingL
variable [IsSplittingField ℚ L cubicPoly] {α ω : L} (hα : α ^ 3 = 2) (hω : ω ^ 2 + ω + 1 = 0)
include hα hω

private lemma minpoly_fixedField_eq_prod_of_sub
    (W : Finset (Perm (Fin 3))) (hW : IsGroupeDePermutations (W : Set (Perm (Fin 3))))
    {H : Subgroup (Perm (Fin 3))} (hsub : substitutionSubgroup (W : Set (Perm (Fin 3))) hW = H)
    {M : IntermediateField ℚ L}
    (hM : IntermediateField.fixedField (H.comap (galPermHom cubicPoly cubicPoly_ne_zero
      (cubicRoots α ω) (cubicRoots_injective hα hω) (cubicPoly_map_eq_prod hα hω))) = M)
    (τ : Perm (Fin 3)) (hτ : τ ∈ W) :
    (minpoly M (linearFormVal cubicCoeffs (cubicRoots α ω) τ)).map (algebraMap M L) =
      ∏ σ ∈ W, (X - C (linearFormVal cubicCoeffs (cubicRoots α ω) σ)) := by
  have h := minpoly_fixedField_map_eq_prod_of_isGroupeDePermutations cubicCoeffs cubicPoly
    cubicPoly_ne_zero (cubicRoots α ω) (cubicRoots_injective hα hω) (cubicPoly_map_eq_prod hα hω)
    (adjoin_cubicRoots_eq_top hα hω) (linearFormVal_cubicCoeffs_injective hα hω) W hW
    (by rw [cubicGalPermGroup_eq_top hα hω]; exact le_top) hτ
  rwa [hsub, hM] at h

private lemma minpoly_rat_map_eq_prod_univ :
    (minpoly ℚ (baseLinearForm cubicCoeffs (cubicRoots α ω))).map (algebraMap ℚ L) =
      ∏ σ : Perm (Fin 3), (X - C (linearFormVal cubicCoeffs (cubicRoots α ω) σ)) := by
  have h := minpoly_map_eq_prod_galPermGroup cubicCoeffs cubicPoly cubicPoly_ne_zero
    (cubicRoots α ω) (cubicRoots_injective hα hω) (cubicPoly_map_eq_prod hα hω)
    (adjoin_cubicRoots_eq_top hα hω) (linearFormVal_cubicCoeffs_injective hα hω)
  rwa [cubicGalPermGroup_eq_top hα hω, show permSubgroupFinset (⊤ : Subgroup (Perm (Fin 3))) =
    Finset.univ from Finset.ext fun _ ↦ by simp] at h

/-- Proposition II minimal polynomials and coefficient memberships for left cosets over
`ℚ⟮α⟯`, `ℚ⟮ω * α⟯`, and `ℚ⟮ω ^ 2 * α⟯`. -/
theorem minpoly_leftCosets_and_coeff_mem :
    (minpoly ℚ⟮α⟯ (baseLinearForm cubicCoeffs (cubicRoots α ω))).map (algebraMap ℚ⟮α⟯ L) =
        X ^ 2 + C (6 * α) * X + C (12 * α ^ 2) ∧
      (minpoly ℚ⟮ω * α⟯ (linearFormVal cubicCoeffs (cubicRoots α ω) perm231)).map
          (algebraMap ℚ⟮ω * α⟯ L) = X ^ 2 + C (6 * ω * α) * X + C (12 * ω ^ 2 * α ^ 2) ∧
      (minpoly ℚ⟮ω ^ 2 * α⟯ (linearFormVal cubicCoeffs (cubicRoots α ω) perm312)).map
          (algebraMap ℚ⟮ω ^ 2 * α⟯ L) = X ^ 2 + C (6 * ω ^ 2 * α) * X + C (12 * ω * α ^ 2) ∧
      ∀ k : ℕ,
        (∏ s ∈ leftCoset123, (X - C (linearFormVal cubicCoeffs (cubicRoots α ω) s))).coeff k ∈
            ℚ⟮α⟯ ∧
          (∏ s ∈ leftCoset231, (X - C (linearFormVal cubicCoeffs (cubicRoots α ω) s))).coeff k ∈
            ℚ⟮ω * α⟯ ∧
          (∏ s ∈ leftCoset312, (X - C (linearFormVal cubicCoeffs (cubicRoots α ω) s))).coeff k ∈
            ℚ⟮ω ^ 2 * α⟯ := by
  have ⟨h1, h2, h3, hs⟩ := leftCosets_isGroupeDePermutations_and_subst
  have ⟨s1, s2, s3⟩ := hs h1 h2 h3
  have hp := prod_leftCosets_eq (α := α) hω
  have hm1 := (minpoly_fixedField_eq_prod_of_sub hα hω _ h1 s1
    (fixedField_subgroup23 hα hω) 1 (by simp)).trans hp.1
  have hm2 := (minpoly_fixedField_eq_prod_of_sub hα hω _ h2 s2
    (fixedField_subgroup13 hα hω) perm231 (by simp)).trans hp.2.1
  have hm3 := (minpoly_fixedField_eq_prod_of_sub hα hω _ h3 s3
    (fixedField_subgroup12 hα hω) perm312 (by simp)).trans hp.2.2
  rw [← baseLinearForm_eq] at hm1
  exact ⟨hm1, hm2, hm3, fun k ↦ ⟨by rw [hp.1, ← hm1, coeff_map]; exact SetLike.coe_mem _,
    by rw [hp.2.1, ← hm2, coeff_map]; exact SetLike.coe_mem _,
    by rw [hp.2.2, ← hm3, coeff_map]; exact SetLike.coe_mem _⟩⟩
/-- Explicit minimal polynomials of `V₂₃₁` over `ℚ⟮ω * α⟯` and `V₃₁₂` over `ℚ⟮ω ^ 2 * α⟯`. -/
theorem minpoly_adjoin_conj_eq :
    minpoly ℚ⟮ω * α⟯ (linearFormVal cubicCoeffs (cubicRoots α ω) perm231) =
        X ^ 2 + C (6 * gen ℚ (ω * α)) * X + C (12 * gen ℚ (ω * α) ^ 2) ∧
      minpoly ℚ⟮ω ^ 2 * α⟯ (linearFormVal cubicCoeffs (cubicRoots α ω) perm312) =
        X ^ 2 + C (6 * gen ℚ (ω ^ 2 * α)) * X + C (12 * gen ℚ (ω ^ 2 * α) ^ 2) := by
  refine ⟨Polynomial.map_injective _ (algebraMap ℚ⟮ω * α⟯ L).injective ?_,
      Polynomial.map_injective _ (algebraMap ℚ⟮ω ^ 2 * α⟯ L).injective ?_⟩ <;>
    [rw [(minpoly_leftCosets_and_coeff_mem hα hω).2.1];
      rw [(minpoly_leftCosets_and_coeff_mem hα hω).2.2.1, show 12 * ω * α ^ 2 =
        12 * (ω ^ 2 * α) ^ 2 by linear_combination -12 * (ω ^ 2 - ω) * α ^ 2 * hω]] <;>
    (simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_X,
       Polynomial.map_C]; simp only [map_mul, map_pow, map_ofNat, algebraMap_gen]; ring)
/-- Conjugate fields `ℚ⟮ω * α⟯` and `ℚ⟮ω ^ 2 * α⟯` are images of `ℚ⟮α⟯` under `Gal(L/ℚ)`. -/
theorem adjoin_alpha_conjugate_fields :
    let htop := adjoin_cubicRoots_eq_top hα hω
    let hgp := cubicGalPermGroup_eq_top hα hω
    ℚ⟮α⟯.map (galAutOfPerm htop (hgp.symm ▸ Subgroup.mem_top perm231)).toAlgHom = ℚ⟮ω * α⟯ ∧
    ℚ⟮α⟯.map (galAutOfPerm htop (hgp.symm ▸ Subgroup.mem_top perm312)).toAlgHom = ℚ⟮ω ^ 2 * α⟯ := by
  have himg : ∀ σ : Perm (Fin 3), ℚ⟮α⟯.map (galAutOfPerm (adjoin_cubicRoots_eq_top hα hω)
      ((cubicGalPermGroup_eq_top hα hω).symm ▸ Subgroup.mem_top σ)).toAlgHom =
        ℚ⟮cubicRoots α ω (σ 0)⟯ := fun σ ↦ by
    rw [IntermediateField.adjoin_map, Set.image_singleton, AlgEquiv.coe_toAlgHom,
      (congrArg _ (cubicRoots_zero α ω).symm).trans ((x_galPermHom_apply
        (hf := cubicPoly_ne_zero) (hx := cubicRoots_injective hα hω)
        (hsplit := cubicPoly_map_eq_prod hα hω) _ 0).symm.trans (by rw [galPermHom_galAutOfPerm]))]
  exact ⟨(himg perm231).trans (by rw [perm231_zero, cubicRoots_one]),
    (himg perm312).trans (by rw [perm312_zero, cubicRoots_two])⟩
/-- Identification of `minpoly ℚ⟮α⟯` at `V₁`, `V₂₃₁`, `V₃₁₂` with the right-coset quadratics. -/
theorem minpoly_rightCosets_eq :
    minpoly ℚ⟮α⟯ (baseLinearForm cubicCoeffs (cubicRoots α ω)) = rightCosetPoly123 α ∧
      minpoly ℚ⟮α⟯ (linearFormVal cubicCoeffs (cubicRoots α ω) perm231) = rightCosetPoly231 α ∧
      minpoly ℚ⟮α⟯ (linearFormVal cubicCoeffs (cubicRoots α ω) perm312) = rightCosetPoly312 α := by
  have ⟨h1, h2, h3, hs⟩ := rightCosets_isGroupeDePermutations_and_subst
  have ⟨s1, s2, s3⟩ := hs h1 h2 h3
  refine ⟨?_, ?_, ?_⟩ <;>
    apply Polynomial.map_injective (algebraMap ℚ⟮α⟯ L) (algebraMap ℚ⟮α⟯ L).injective
  · rw [(minpoly_leftCosets_and_coeff_mem hα hω).1, (rightCosetPoly_maps α).1]
  · rw [minpoly_fixedField_eq_prod_of_sub hα hω _ h2 s2 (fixedField_subgroup23 hα hω)
      perm231 (by simp), (prod_rightCosets_eq hω).2.1, (rightCosetPoly_maps α).2.1]
  · rw [minpoly_fixedField_eq_prod_of_sub hα hω _ h3 s3 (fixedField_subgroup23 hα hω)
      perm312 (by simp), (prod_rightCosets_eq hω).2.2, (rightCosetPoly_maps α).2.2]
/-- The minimal polynomial of `V₁ = x₁ + 3 x₂ + 5 x₃` over `ℚ` is `X ^ 6 + 6912`. -/
theorem minpoly_cubicBaseLinearForm :
    minpoly ℚ (baseLinearForm cubicCoeffs (cubicRoots α ω)) = X ^ 6 + 6912 := by
  apply Polynomial.map_injective (algebraMap ℚ L) (algebraMap ℚ L).injective
  rw [minpoly_rat_map_eq_prod_univ hα hω, ← prod_partition_eq rightCosets_eq_and_partition.2,
    (prod_rightCosets_eq hω).1, (prod_rightCosets_eq hω).2.1, (prod_rightCosets_eq hω).2.2,
    (rightCosetPoly_prod_eq hα).2, map_x6_plus_6912]
/-- Right- and left-coset factorizations of `minpoly ℚ V₁` over `ℚ⟮α⟯` and conjugate fields. -/
theorem minpoly_coset_factorizations :
    minpoly ℚ⟮α⟯ (baseLinearForm cubicCoeffs (cubicRoots α ω)) *
        minpoly ℚ⟮α⟯ (linearFormVal cubicCoeffs (cubicRoots α ω) perm231) *
        minpoly ℚ⟮α⟯ (linearFormVal cubicCoeffs (cubicRoots α ω) perm312) =
      (minpoly ℚ (baseLinearForm cubicCoeffs (cubicRoots α ω))).map (algebraMap ℚ ℚ⟮α⟯) ∧
    (minpoly ℚ⟮α⟯ (baseLinearForm cubicCoeffs (cubicRoots α ω))).map (algebraMap ℚ⟮α⟯ L) *
        (minpoly ℚ⟮ω * α⟯ (linearFormVal cubicCoeffs (cubicRoots α ω) perm231)).map
          (algebraMap ℚ⟮ω * α⟯ L) *
        (minpoly ℚ⟮ω ^ 2 * α⟯ (linearFormVal cubicCoeffs (cubicRoots α ω) perm312)).map
          (algebraMap ℚ⟮ω ^ 2 * α⟯ L) =
      (minpoly ℚ (baseLinearForm cubicCoeffs (cubicRoots α ω))).map (algebraMap ℚ L) := by
  have hr := minpoly_rightCosets_eq hα hω; have hl := minpoly_leftCosets_and_coeff_mem hα hω
  exact ⟨by rw [hr.1, hr.2.1, hr.2.2, (rightCosetPoly_prod_eq hα).1,
      minpoly_cubicBaseLinearForm hα hω, map_x6_plus_6912],
    by rw [hl.1, hl.2.1, hl.2.2.1, ← (prod_leftCosets_eq hω).1, ← (prod_leftCosets_eq hω).2.1,
      ← (prod_leftCosets_eq hω).2.2, prod_partition_eq leftCosets_eq_and_partition.2,
      minpoly_rat_map_eq_prod_univ hα hω]⟩
/-- Identification of `minpoly ℚ⟮ω⟯ V₁`, `V₁₃₂` and factorization over `ℚ⟮ω⟯`. -/
theorem minpoly_altCosets_and_factorization :
    minpoly ℚ⟮ω⟯ (baseLinearForm cubicCoeffs (cubicRoots α ω)) = altCosetPolyEven ω ∧
      minpoly ℚ⟮ω⟯ (linearFormVal cubicCoeffs (cubicRoots α ω) (swap 1 2)) =
        altCosetPolyOdd ω ∧
      minpoly ℚ⟮ω⟯ (baseLinearForm cubicCoeffs (cubicRoots α ω)) *
          minpoly ℚ⟮ω⟯ (linearFormVal cubicCoeffs (cubicRoots α ω) (swap 1 2)) =
        (minpoly ℚ (baseLinearForm cubicCoeffs (cubicRoots α ω))).map (algebraMap ℚ ℚ⟮ω⟯) := by
  have ⟨h1, h2, hs⟩ := altCosets_isGroupeDePermutations_and_subst
  have ⟨s1, s2⟩ := hs h1 h2
  have hp := prod_altCosets_eq hα hω
  have hm1 : minpoly ℚ⟮ω⟯ (baseLinearForm cubicCoeffs (cubicRoots α ω)) = altCosetPolyEven ω :=
    Polynomial.map_injective _ (algebraMap ℚ⟮ω⟯ L).injective <| by
      rw [baseLinearForm_eq, minpoly_fixedField_eq_prod_of_sub hα hω _ h1 s1
        (fixedField_alternatingGroup hα hω) 1 (by simp), hp.1, (altCosetPoly_maps ω).1]
  have hm2 : minpoly ℚ⟮ω⟯ (linearFormVal cubicCoeffs (cubicRoots α ω) (swap 1 2)) =
      altCosetPolyOdd ω := Polynomial.map_injective _ (algebraMap ℚ⟮ω⟯ L).injective <| by
    rw [minpoly_fixedField_eq_prod_of_sub hα hω _ h2 s2 (fixedField_alternatingGroup hα hω)
      (swap 1 2) (by simp), hp.2, (altCosetPoly_maps ω).2]
  exact ⟨hm1, hm2, by rw [hm1, hm2, (altCosetPoly_prod_eq hω).1,
    minpoly_cubicBaseLinearForm hα hω, map_x6_plus_6912]⟩
/-- Normal-subgroup coincidence for `A₃`: left/right cosets match and `ℚ⟮ω⟯` is `Gal`-stable. -/
theorem altCoset_normal_coincidence {a : Perm (Fin 3)} :
    a • (alternatingGroup (Fin 3) : Set (Perm (Fin 3))) =
        MulOpposite.op a • (alternatingGroup (Fin 3) : Set (Perm (Fin 3))) ∧
      ℚ⟮ω⟯.map (galAutOfPerm (f := cubicPoly) (hf := cubicPoly_ne_zero) (x := cubicRoots α ω)
        (hx := cubicRoots_injective hα hω) (hsplit := cubicPoly_map_eq_prod hα hω)
        (adjoin_cubicRoots_eq_top hα hω) (σ := a)
        (by rw [cubicGalPermGroup_eq_top hα hω]; exact Subgroup.mem_top a)).toAlgHom = ℚ⟮ω⟯ := by
  have hcoinc := leftCoset_eq_rightCoset_of_normal cubicPoly cubicPoly_ne_zero (cubicRoots α ω)
    (cubicRoots_injective hα hω) (cubicPoly_map_eq_prod hα hω) (adjoin_cubicRoots_eq_top hα hω)
    (alternatingGroup (Fin 3)) (by rw [cubicGalPermGroup_eq_top hα hω]; exact le_top)
    inferInstance (by rw [cubicGalPermGroup_eq_top hα hω]; exact Subgroup.mem_top a)
  rwa [fixedField_alternatingGroup hα hω] at hcoinc
end SplittingL
end FieldL

/-- Non-vacuous splitting-field witness on `cubicPoly.SplittingField` for `X ^ 3 - 2` and `V₁`. -/
theorem exists_cubic_splittingField_witness :
    let L := cubicPoly.SplittingField
    ∃ α ω : L, α ^ 3 = 2 ∧ ω ^ 2 + ω + 1 = 0 ∧
      Function.Injective (linearFormVal cubicCoeffs (cubicRoots α ω)) ∧
      IntermediateField.adjoin ℚ {baseLinearForm cubicCoeffs (cubicRoots α ω)} = ⊤ ∧
      minpoly ℚ (baseLinearForm cubicCoeffs (cubicRoots α ω)) = X ^ 6 + 6912 ∧
      minpoly ℚ⟮α⟯ (baseLinearForm cubicCoeffs (cubicRoots α ω)) *
          minpoly ℚ⟮α⟯ (linearFormVal cubicCoeffs (cubicRoots α ω) perm231) *
          minpoly ℚ⟮α⟯ (linearFormVal cubicCoeffs (cubicRoots α ω) perm312) =
        (minpoly ℚ (baseLinearForm cubicCoeffs (cubicRoots α ω))).map (algebraMap ℚ ℚ⟮α⟯) ∧
      minpoly ℚ⟮ω⟯ (baseLinearForm cubicCoeffs (cubicRoots α ω)) *
          minpoly ℚ⟮ω⟯ (linearFormVal cubicCoeffs (cubicRoots α ω) (swap 1 2)) =
        (minpoly ℚ (baseLinearForm cubicCoeffs (cubicRoots α ω))).map (algebraMap ℚ ℚ⟮ω⟯) := by
  obtain ⟨α, ω, hα, hω⟩ := exists_cubic_root_and_omega (L := cubicPoly.SplittingField)
  exact ⟨α, ω, hα, hω, linearFormVal_cubicCoeffs_injective hα hω,
    adjoin_cubicBaseLinearForm_eq_top hα hω, minpoly_cubicBaseLinearForm hα hω,
    (minpoly_coset_factorizations hα hω).1,
    (minpoly_altCosets_and_factorization hα hω).2.2⟩

end Papers.arxiv_2607_20147
