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

public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Data.Finset.Card
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Data.Set.Card

/-!
# Permutations and Substitutions

This file formalizes Galois' distinction between a *groupe de permutations* and a
*groupe de substitutions* in an arbitrary group `G` (including `Equiv.Perm (Fin n)`), under
standard Lean axioms. For `p, q : G`, `subst p q := q * p⁻¹` satisfies right-invariance
`subst (p * x) (q * x) = subst p q`. A nonempty subset `P : Set G` is a *groupe de permutations*
(`IsGroupeDePermutations P`) if `(fun r ↦ subst p r) '' P` is independent of `p ∈ P`; its
*groupe de substitutions* (`groupeDeSubstitutions P`) is `{subst p q | p ∈ P, q ∈ P}`.

## Main declarations

* `subst`, `subst_mul_right`, `subst_mul_subst`, `subst_inv`: group substitutions and laws.
* `IsGroupeDePermutations`, `isGroupeDePermutations_iff_exists_fixed`, `groupeDeSubstitutions`.
* `isGroupeDePermutations_iff_exists_rightCoset`, `isGroupeDePermutations_iff_exists_leftCoset`,
  `groupeDeSubstitutions_rightCoset`, `groupeDeSubstitutions_leftCoset`: coset characterization.
* `isGroupeDePermutations_iff_subgroup_of_one_mem`: subgroup characterization when `1 ∈ P`.
* `substitutionSubgroup`: `Subgroup G` with carrier `groupeDeSubstitutions P`.
* `isGroupeDePermutations_of_finset_mul_closed`, `finset_perm_card_eq_natCard_substitutionSubgroup`:
  finite and `Equiv.Perm (Fin n)` helpers.

## Source correspondence

Formalizes Sections 2 and 3 of `arXiv:2607.20147v1`:
* Section 2 & Section 3.1: `subst`, `subst_mul_right` (boxed right-invariance identity),
  `IsGroupeDePermutations`, `isGroupeDePermutations_iff_exists_fixed`, `groupeDeSubstitutions`.
* `\label{lem:een}`: `leftCoset_eq_rightCoset_conj`, `rightCoset_eq_leftCoset_conj`,
  `isGroupeDePermutations_iff_exists_rightCoset`, `isGroupeDePermutations_iff_exists_leftCoset`,
  `groupeDeSubstitutions_rightCoset`, `groupeDeSubstitutions_leftCoset`.
* `\label{lem:twee}`: `isGroupeDePermutations_iff_subgroup_of_one_mem`.
* `\label{lem:drie}`: `substitutionSubgroup`, `coe_substitutionSubgroup`,
  `substitutionSubgroup_rightCoset`, `substitutionSubgroup_leftCoset`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_20147

open Function MulOpposite Set
open scoped Pointwise

section Subst

variable {G : Type*} [Group G]

/-- The substitution from `p` to `q` in a group `G`, defined as `q * p⁻¹` so that
`subst p q * p = q`. -/
def subst (p q : G) : G := q * p⁻¹

theorem subst_def (p q : G) : subst p q = q * p⁻¹ := by rfl

theorem subst_eq_fun : (subst : G → G → G) = fun p q ↦ q * p⁻¹ := by rfl

@[simp]
theorem subst_self (p : G) : subst p p = 1 := by simp [subst_def]

@[simp]
theorem subst_one_left (q : G) : subst 1 q = q := by simp [subst_def]

@[simp]
theorem subst_one_right (p : G) : subst p 1 = p⁻¹ := by simp [subst_def]

/-- Right-invariance of substitutions: multiplying both arguments on the right by `x` preserves
`subst p q`. -/
@[simp]
theorem subst_mul_right (p q x : G) : subst (p * x) (q * x) = subst p q := by
  simp [subst_def, mul_assoc]

/-- Left multiplication of both arguments conjugates the resulting substitution by `a`. -/
@[simp]
theorem subst_mul_left (a p q : G) : subst (a * p) (a * q) = MulAut.conj a (subst p q) := by
  simp [subst_def, MulAut.conj_apply, mul_assoc]

/-- Composition law for substitutions: `(subst q r) * (subst p q) = subst p r`. -/
@[simp]
theorem subst_mul_subst (p q r : G) : subst q r * subst p q = subst p r := by
  simp [subst_def, mul_assoc]

/-- Inversion swaps the source and target of a substitution. -/
@[simp]
theorem subst_inv (p q : G) : (subst p q)⁻¹ = subst q p := by simp [subst_def]

theorem subst_mul_inv_subst (p₁ pt ps : G) : subst p₁ ps * (subst p₁ pt)⁻¹ = subst pt ps := by
  rw [subst_inv, subst_mul_subst]

@[simp]
theorem subst_mul_apply (p q : G) : subst p q * p = q := by simp [subst_def]

theorem subst_eq_iff_eq_mul {p q s : G} : subst p q = s ↔ q = s * p := by
  simp [subst_def, mul_inv_eq_iff_eq_mul]

@[simp]
theorem subst_eq_one_iff {p q : G} : subst p q = 1 ↔ q = p := by
  simp [subst_def, mul_inv_eq_one]

theorem subst_left_injective (p : G) : Function.Injective (subst p) := by
  intro q₁ q₂ h; simpa [subst_def] using h

theorem subst_right_injective (q : G) : Function.Injective (fun p ↦ subst p q) := by
  intro p₁ p₂ h; simpa [subst_def] using h

end Subst

section PermutationsAndSubstitutions

variable {G : Type*} [Group G]

/-- A nonempty set `P : Set G` is a *groupe de permutations* if the set of substitutions
`{subst p r | r ∈ P}` is independent of `p ∈ P`. -/
def IsGroupeDePermutations (P : Set G) : Prop :=
  P.Nonempty ∧ ∀ p ∈ P, ∀ q ∈ P, (fun r ↦ subst p r) '' P = (fun r ↦ subst q r) '' P

theorem isGroupeDePermutations_def (P : Set G) :
    IsGroupeDePermutations P ↔
      P.Nonempty ∧ ∀ p ∈ P, ∀ q ∈ P, (fun r ↦ subst p r) '' P = (fun r ↦ subst q r) '' P := by rfl

theorem IsGroupeDePermutations.nonempty {P : Set G} (hP : IsGroupeDePermutations P) :
    P.Nonempty := hP.1

theorem IsGroupeDePermutations.image_subst_eq {P : Set G} (hP : IsGroupeDePermutations P)
    {p q : G} (hp : p ∈ P) (hq : q ∈ P) :
    (fun r ↦ subst p r) '' P = (fun r ↦ subst q r) '' P := hP.2 p hp q hq

/-- Equivalence between `IsGroupeDePermutations P` and the fixed-basepoint condition that all
row-wise substitution sets equal that of a single element `p₀ ∈ P`. -/
theorem isGroupeDePermutations_iff_exists_fixed {P : Set G} :
    IsGroupeDePermutations P ↔
      ∃ p₀ ∈ P, ∀ p ∈ P, (fun r ↦ subst p₀ r) '' P = (fun r ↦ subst p r) '' P := by
  refine ⟨fun ⟨⟨p₀, hp₀⟩, h⟩ ↦ ⟨p₀, hp₀, fun p hp ↦ h p₀ hp₀ p hp⟩, ?_⟩
  rintro ⟨p₀, hp₀, h⟩
  exact ⟨⟨p₀, hp₀⟩, fun p hp q hq ↦ (h p hp).symm.trans (h q hq)⟩

/-- The *groupe de substitutions* associated with `P : Set G`, consisting of all substitutions
`subst p q` with `p, q ∈ P`. -/
def groupeDeSubstitutions (P : Set G) : Set G := {s | ∃ p ∈ P, ∃ q ∈ P, subst p q = s}

theorem groupeDeSubstitutions_def (P : Set G) :
    groupeDeSubstitutions P = {s | ∃ p ∈ P, ∃ q ∈ P, subst p q = s} := by rfl

@[simp]
theorem mem_groupeDeSubstitutions_iff {P : Set G} {s : G} :
    s ∈ groupeDeSubstitutions P ↔ ∃ p ∈ P, ∃ q ∈ P, subst p q = s := by rfl

theorem one_mem_groupeDeSubstitutions_iff {P : Set G} :
    (1 : G) ∈ groupeDeSubstitutions P ↔ P.Nonempty :=
  ⟨fun ⟨p, hp, _, _, _⟩ ↦ ⟨p, hp⟩, fun ⟨p, hp⟩ ↦ ⟨p, hp, p, hp, subst_self p⟩⟩

/-- When `P` is a *groupe de permutations* and `p₀ ∈ P`, `groupeDeSubstitutions P` equals the
single image `(fun r ↦ subst p₀ r) '' P`. -/
theorem groupeDeSubstitutions_eq_image_subst {P : Set G} (hP : IsGroupeDePermutations P)
    {p₀ : G} (hp₀ : p₀ ∈ P) :
    groupeDeSubstitutions P = (fun r ↦ subst p₀ r) '' P := by
  ext s
  refine ⟨fun ⟨p, hp, q, hq, hs⟩ ↦ ?_, fun ⟨r, hr, hr₀⟩ ↦ ⟨p₀, hp₀, r, hr, hr₀⟩⟩
  have hmem : subst p q ∈ (fun r ↦ subst p r) '' P := ⟨q, hq, rfl⟩
  rw [← hP.image_subst_eq hp₀ hp] at hmem
  exact hs ▸ hmem

end PermutationsAndSubstitutions

section CosetDualityAndInvariance

variable {G : Type*} [Group G]

/-- Every left coset `a • H` is the right coset `(MulAut.conj a • H) * a`. -/
theorem leftCoset_eq_rightCoset_conj (H : Subgroup G) (a : G) :
    a • (H : Set G) = MulOpposite.op a • ((MulAut.conj a • H : Subgroup G) : Set G) := by
  ext x
  simp only [mem_leftCoset_iff, mem_rightCoset_iff, SetLike.mem_coe,
    Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def,
    MulAut.conj_apply, inv_inv, mul_assoc, inv_mul_cancel, mul_one]

/-- Every right coset `H * a` is the left coset `a • (MulAut.conj a⁻¹ • H)`. -/
theorem rightCoset_eq_leftCoset_conj (H : Subgroup G) (a : G) :
    MulOpposite.op a • (H : Set G) = a • ((MulAut.conj a⁻¹ • H : Subgroup G) : Set G) := by
  ext x
  simp only [mem_rightCoset_iff, mem_leftCoset_iff, SetLike.mem_coe,
    Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, inv_inv, MulAut.smul_def,
    MulAut.conj_apply, mul_inv_cancel_left]

private theorem op_smul_eq_image_mul_right (P : Set G) (a : G) :
    MulOpposite.op a • P = (fun p ↦ p * a) '' P := by
  ext x; simp only [mem_rightCoset_iff, mem_image]
  exact ⟨fun hx ↦ ⟨x * a⁻¹, hx, by simp⟩, fun ⟨p, hp, h⟩ ↦ by simpa [← h] using hp⟩

private theorem smul_eq_image_mul_left (P : Set G) (a : G) :
    a • P = (fun p ↦ a * p) '' P := by
  ext x; simp only [mem_leftCoset_iff, mem_image]
  exact ⟨fun hx ↦ ⟨a⁻¹ * x, hx, by simp⟩, fun ⟨p, hp, h⟩ ↦ by simpa [← h] using hp⟩

/-- Right translation preserves the property of being a *groupe de permutations*. -/
theorem isGroupeDePermutations_rightCoset_iff (P : Set G) (a : G) :
    IsGroupeDePermutations (MulOpposite.op a • P) ↔ IsGroupeDePermutations P := by
  have himg (p : G) :
      (fun r ↦ subst (p * a) r) '' (MulOpposite.op a • P) = (fun r ↦ subst p r) '' P := by
    rw [op_smul_eq_image_mul_right, image_image]; simp [subst_mul_right]
  constructor
  · rintro ⟨⟨x, hx⟩, h⟩; rw [mem_rightCoset_iff] at hx
    refine ⟨⟨x * a⁻¹, hx⟩, fun p hp q hq ↦ ?_⟩
    simpa [himg] using h (p * a) (mem_rightCoset a hp) (q * a) (mem_rightCoset a hq)
  · rintro ⟨⟨x, hx⟩, h⟩; refine ⟨⟨x * a, mem_rightCoset a hx⟩, fun p hp q hq ↦ ?_⟩
    rw [mem_rightCoset_iff] at hp hq
    rw [show p = (p * a⁻¹) * a by simp, show q = (q * a⁻¹) * a by simp, himg, himg]
    exact h (p * a⁻¹) hp (q * a⁻¹) hq

/-- Left translation preserves the property of being a *groupe de permutations*. -/
theorem isGroupeDePermutations_leftCoset_iff (P : Set G) (a : G) :
    IsGroupeDePermutations (a • P) ↔ IsGroupeDePermutations P := by
  have himg (p : G) :
      (fun r ↦ subst (a * p) r) '' (a • P) = (MulAut.conj a) '' ((fun r ↦ subst p r) '' P) := by
    rw [smul_eq_image_mul_left, image_image, image_image]; simp [subst_mul_left]
  constructor
  · rintro ⟨⟨x, hx⟩, h⟩; rw [mem_leftCoset_iff] at hx
    refine ⟨⟨a⁻¹ * x, hx⟩, fun p hp q hq ↦ ?_⟩
    have heq := h (a * p) (mem_leftCoset a hp) (a * q) (mem_leftCoset a hq)
    rw [himg, himg] at heq
    exact (MulAut.conj a).injective.image_injective heq
  · rintro ⟨⟨x, hx⟩, h⟩; refine ⟨⟨a * x, mem_leftCoset a hx⟩, fun p hp q hq ↦ ?_⟩
    rw [mem_leftCoset_iff] at hp hq
    rw [show p = a * (a⁻¹ * p) by simp, show q = a * (a⁻¹ * q) by simp, himg, himg,
      h (a⁻¹ * p) hp (a⁻¹ * q) hq]

/-- Right translation of `P` leaves `groupeDeSubstitutions P` invariant. -/
theorem groupeDeSubstitutions_rightCoset_eq (P : Set G) (a : G) :
    groupeDeSubstitutions (MulOpposite.op a • P) = groupeDeSubstitutions P := by
  ext s; simp only [mem_groupeDeSubstitutions_iff, mem_rightCoset_iff]
  exact ⟨fun ⟨p, hp, q, hq, h⟩ ↦ ⟨p * a⁻¹, hp, q * a⁻¹, hq, by simpa using h⟩,
    fun ⟨p, hp, q, hq, h⟩ ↦ ⟨p * a, by simpa using hp, q * a, by simpa using hq, by simpa using h⟩⟩

/-- Left translation of `P` conjugates `groupeDeSubstitutions P` by `MulAut.conj a`. -/
theorem groupeDeSubstitutions_leftCoset_eq (P : Set G) (a : G) :
    groupeDeSubstitutions (a • P) = (MulAut.conj a) '' groupeDeSubstitutions P := by
  ext s; simp only [mem_groupeDeSubstitutions_iff, mem_leftCoset_iff, mem_image]
  refine ⟨fun ⟨p, hp, q, hq, h⟩ ↦ ⟨subst (a⁻¹ * p) (a⁻¹ * q), ⟨a⁻¹ * p, hp, a⁻¹ * q, hq, rfl⟩,
    by simpa [← h] using (subst_mul_left a (a⁻¹ * p) (a⁻¹ * q)).symm⟩, ?_⟩
  rintro ⟨t, ⟨p, hp, q, hq, rfl⟩, rfl⟩
  exact ⟨a * p, by simpa using hp, a * q, by simpa using hq, subst_mul_left a p q⟩

/-- Shifting a *groupe de permutations* `P` on the right by `p₁⁻¹` for `p₁ ∈ P` yields a
*groupe de permutations* containing `1`. -/
theorem isGroupeDePermutations_rightCoset_mul_inv {P : Set G} (hP : IsGroupeDePermutations P)
    {p₁ : G} (hp₁ : p₁ ∈ P) :
    (1 : G) ∈ MulOpposite.op p₁⁻¹ • P ∧ IsGroupeDePermutations (MulOpposite.op p₁⁻¹ • P) :=
  ⟨by rw [mem_rightCoset_iff]; simpa using hp₁,
    (isGroupeDePermutations_rightCoset_iff P p₁⁻¹).2 hP⟩

end CosetDualityAndInvariance

section LemmasOneAndTwo

variable {G : Type*} [Group G]

/-- Every subgroup carrier is a *groupe de permutations*. -/
theorem isGroupeDePermutations_subgroup (H : Subgroup G) :
    IsGroupeDePermutations (H : Set G) := by
  refine ⟨⟨1, H.one_mem⟩, fun p hp q hq ↦ ?_⟩
  ext s
  simp only [mem_image, SetLike.mem_coe]
  refine ⟨fun ⟨r, hr, h⟩ ↦ ⟨r * p⁻¹ * q, H.mul_mem (H.mul_mem hr (H.inv_mem hp)) hq, ?_⟩,
    fun ⟨r, hr, h⟩ ↦ ⟨r * q⁻¹ * p, H.mul_mem (H.mul_mem hr (H.inv_mem hq)) hp, ?_⟩⟩ <;>
    simpa [subst_def, mul_assoc] using h

/-- The *groupe de substitutions* of a subgroup `H` is `H` itself. -/
@[simp]
theorem groupeDeSubstitutions_subgroup (H : Subgroup G) :
    groupeDeSubstitutions (H : Set G) = (H : Set G) := by
  ext s
  simp only [mem_groupeDeSubstitutions_iff, SetLike.mem_coe]
  exact ⟨fun ⟨p, hp, q, hq, h⟩ ↦ h ▸ H.mul_mem hq (H.inv_mem hp),
    fun hs ↦ ⟨1, H.one_mem, s, hs, subst_one_left s⟩⟩

/-- A set containing `1` is a *groupe de permutations* if and only if it is the underlying set
of a subgroup of `G`. -/
theorem isGroupeDePermutations_iff_subgroup_of_one_mem {P : Set G} (h1 : (1 : G) ∈ P) :
    IsGroupeDePermutations P ↔ ∃ H : Subgroup G, P = (H : Set G) := by
  constructor
  · intro hP
    have hmul : ∀ x ∈ P, ∀ y ∈ P, x * y ∈ P := by
      intro x hx y hy
      have hmem : subst 1 x ∈ (fun r ↦ subst y r) '' P :=
        hP.image_subst_eq h1 hy ▸ ⟨x, hx, rfl⟩
      rcases hmem with ⟨z, hz, hzx⟩
      rw [subst_one_left] at hzx
      exact (show x * y = z by rw [← hzx, subst_mul_apply]) ▸ hz
    have hinv : ∀ y ∈ P, y⁻¹ ∈ P := by
      intro y hy
      have hmem : subst y 1 ∈ (fun r ↦ subst 1 r) '' P :=
        hP.image_subst_eq hy h1 ▸ ⟨1, h1, rfl⟩
      rcases hmem with ⟨z, hz, hzy⟩
      dsimp only at hzy; rw [subst_one_left, subst_one_right] at hzy
      exact hzy ▸ hz
    refine ⟨{ carrier := P, mul_mem' := fun {a b} ha hb ↦ hmul a ha b hb,
              one_mem' := h1, inv_mem' := fun {a} ha ↦ hinv a ha }, by rfl⟩
  · rintro ⟨H, rfl⟩; exact isGroupeDePermutations_subgroup H

/-- Every right coset of a subgroup is a *groupe de permutations*. -/
theorem isGroupeDePermutations_rightCoset (H : Subgroup G) (a : G) :
    IsGroupeDePermutations (MulOpposite.op a • (H : Set G)) :=
  (isGroupeDePermutations_rightCoset_iff (H : Set G) a).2 (isGroupeDePermutations_subgroup H)

/-- Every left coset of a subgroup is a *groupe de permutations*. -/
theorem isGroupeDePermutations_leftCoset (H : Subgroup G) (a : G) :
    IsGroupeDePermutations (a • (H : Set G)) :=
  (isGroupeDePermutations_leftCoset_iff (H : Set G) a).2 (isGroupeDePermutations_subgroup H)

/-- A subset `P : Set G` is a *groupe de permutations* if and only if it is a right coset of a
subgroup of `G`. -/
theorem isGroupeDePermutations_iff_exists_rightCoset {P : Set G} :
    IsGroupeDePermutations P ↔ ∃ (H : Subgroup G) (a : G), P = MulOpposite.op a • (H : Set G) := by
  constructor
  · intro hP
    rcases hP.nonempty with ⟨p₁, hp₁⟩
    obtain ⟨h1, hQ⟩ := isGroupeDePermutations_rightCoset_mul_inv hP hp₁
    obtain ⟨H, hQH⟩ := (isGroupeDePermutations_iff_subgroup_of_one_mem h1).1 hQ
    exact ⟨H, p₁, by rw [← hQH]; ext x; simp⟩
  · rintro ⟨H, a, rfl⟩; exact isGroupeDePermutations_rightCoset H a

/-- A subset `P : Set G` is a *groupe de permutations* if and only if it is a left coset of a
subgroup of `G`. -/
theorem isGroupeDePermutations_iff_exists_leftCoset {P : Set G} :
    IsGroupeDePermutations P ↔ ∃ (H : Subgroup G) (a : G), P = a • (H : Set G) := by
  constructor
  · intro hP
    rcases isGroupeDePermutations_iff_exists_rightCoset.1 hP with ⟨H, a, rfl⟩
    exact ⟨MulAut.conj a⁻¹ • H, a, rightCoset_eq_leftCoset_conj H a⟩
  · rintro ⟨H, a, rfl⟩
    exact isGroupeDePermutations_leftCoset H a

/-- The *groupe de substitutions* of a right coset `H * a` is `H`. -/
@[simp]
theorem groupeDeSubstitutions_rightCoset (H : Subgroup G) (a : G) :
    groupeDeSubstitutions (MulOpposite.op a • (H : Set G)) = (H : Set G) := by
  rw [groupeDeSubstitutions_rightCoset_eq, groupeDeSubstitutions_subgroup]

/-- The *groupe de substitutions* of a left coset `a • H` is the conjugate subgroup
`MulAut.conj a • H`. -/
@[simp]
theorem groupeDeSubstitutions_leftCoset (H : Subgroup G) (a : G) :
    groupeDeSubstitutions (a • (H : Set G)) = ((MulAut.conj a • H : Subgroup G) : Set G) := by
  rw [leftCoset_eq_rightCoset_conj, groupeDeSubstitutions_rightCoset]

end LemmasOneAndTwo

section LemmaThree

variable {G : Type*} [Group G]

/-- The *groupe de substitutions* associated with a *groupe de permutations* `P` as a
`Subgroup G`. -/
def substitutionSubgroup (P : Set G) (hP : IsGroupeDePermutations P) : Subgroup G where
  carrier := groupeDeSubstitutions P
  one_mem' := one_mem_groupeDeSubstitutions_iff.2 hP.nonempty
  inv_mem' := by rintro s ⟨p, hp, q, hq, rfl⟩; exact ⟨q, hq, p, hp, (subst_inv p q).symm⟩
  mul_mem' := by
    intro T S hT hS
    rcases hP.nonempty with ⟨p₁, hp₁⟩
    have himg := groupeDeSubstitutions_eq_image_subst hP hp₁
    have hT' : T ∈ (fun r ↦ subst p₁ r) '' P := himg ▸ hT
    have hSinv : S⁻¹ ∈ (fun r ↦ subst p₁ r) '' P := by
      rcases hS with ⟨p, hp, q, hq, rfl⟩
      exact himg ▸ ⟨q, hq, p, hp, (subst_inv p q).symm⟩
    rcases hT' with ⟨ps, hps, rfl⟩
    rcases hSinv with ⟨pt, hpt, hS_eq⟩
    have hS_subst : S = subst pt p₁ := by simpa [subst_inv] using (congrArg Inv.inv hS_eq).symm
    rw [hS_subst, subst_mul_subst]
    exact ⟨pt, hpt, ps, hps, rfl⟩

@[simp]
theorem coe_substitutionSubgroup (P : Set G) (hP : IsGroupeDePermutations P) :
    (substitutionSubgroup P hP : Set G) = groupeDeSubstitutions P := by rfl

@[simp]
theorem mem_substitutionSubgroup_iff (P : Set G) (hP : IsGroupeDePermutations P) {s : G} :
    s ∈ substitutionSubgroup P hP ↔ s ∈ groupeDeSubstitutions P := by rfl

/-- The substitution subgroup of a right coset `H * a` is `H`. -/
@[simp]
theorem substitutionSubgroup_rightCoset (H : Subgroup G) (a : G) :
    substitutionSubgroup (MulOpposite.op a • (H : Set G))
      (isGroupeDePermutations_rightCoset H a) = H := by
  ext s; rw [mem_substitutionSubgroup_iff, groupeDeSubstitutions_rightCoset, SetLike.mem_coe]

/-- The substitution subgroup of a left coset `a • H` is `MulAut.conj a • H`. -/
@[simp]
theorem substitutionSubgroup_leftCoset (H : Subgroup G) (a : G) :
    substitutionSubgroup (a • (H : Set G)) (isGroupeDePermutations_leftCoset H a) =
      MulAut.conj a • H := by
  ext s; rw [mem_substitutionSubgroup_iff, groupeDeSubstitutions_leftCoset, SetLike.mem_coe]

/-- The substitution subgroup of a subgroup `H` is `H` itself. -/
@[simp]
theorem substitutionSubgroup_subgroup (H : Subgroup G) :
    substitutionSubgroup (H : Set G) (isGroupeDePermutations_subgroup H) = H := by
  ext s; rw [mem_substitutionSubgroup_iff, groupeDeSubstitutions_subgroup, SetLike.mem_coe]

/-- Every *groupe de permutations* `P` is the right coset of `substitutionSubgroup P hP` by any
element `p₀ ∈ P`. -/
theorem eq_rightCoset_substitutionSubgroup {P : Set G} (hP : IsGroupeDePermutations P)
    {p₀ : G} (hp₀ : p₀ ∈ P) : P = MulOpposite.op p₀ • (substitutionSubgroup P hP : Set G) := by
  ext x
  rw [mem_rightCoset_iff, SetLike.mem_coe, mem_substitutionSubgroup_iff,
    groupeDeSubstitutions_eq_image_subst hP hp₀]
  refine ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨r, hr, hrx⟩ ↦ ?_⟩
  exact (by simpa [subst_def, mul_assoc] using congrArg (· * p₀) hrx : r = x) ▸ hr

/-- Every *groupe de permutations* `P` is the left coset of a conjugate of
`substitutionSubgroup P hP` by any element `p₀ ∈ P`. -/
theorem eq_leftCoset_conj_substitutionSubgroup {P : Set G} (hP : IsGroupeDePermutations P)
    {p₀ : G} (hp₀ : p₀ ∈ P) :
    P = p₀ • ((MulAut.conj p₀⁻¹ • substitutionSubgroup P hP : Subgroup G) : Set G) := by
  have hcos := eq_rightCoset_substitutionSubgroup hP hp₀
  rwa [rightCoset_eq_leftCoset_conj] at hcos

end LemmaThree

section FiniteAndPerm

variable {G : Type*} [Group G]

private lemma surj_mul_left_of_finite {S : Set G} (hfin : S.Finite)
    (hmul : ∀ p ∈ S, ∀ q ∈ S, p * q ∈ S) {a : G} (ha : a ∈ S) :
    Function.Surjective (fun x : S ↦ (⟨a * x.1, hmul a ha x.1 x.2⟩ : S)) := by
  have : Finite S := hfin.to_subtype
  exact Finite.surjective_of_injective fun _ _ hxy ↦
    Subtype.ext (mul_left_cancel (congrArg Subtype.val hxy))

/-- A finite nonempty multiplicatively closed subset of a group contains `1`. -/
theorem one_mem_of_finite_nonempty_mul_closed {S : Set G} (hfin : S.Finite) (hne : S.Nonempty)
    (hmul : ∀ p ∈ S, ∀ q ∈ S, p * q ∈ S) : (1 : G) ∈ S := by
  rcases hne with ⟨a, ha⟩
  rcases surj_mul_left_of_finite hfin hmul ha ⟨a, ha⟩ with ⟨e, he⟩
  exact (by simpa using mul_left_cancel ((congrArg Subtype.val he).trans (mul_one a).symm) :
    e.1 = 1) ▸ e.2

/-- A finite nonempty multiplicatively closed subset of a group is closed under inverses. -/
theorem inv_mem_of_finite_nonempty_mul_closed {S : Set G} (hfin : S.Finite) (hne : S.Nonempty)
    (hmul : ∀ p ∈ S, ∀ q ∈ S, p * q ∈ S) {p : G} (hp : p ∈ S) : p⁻¹ ∈ S := by
  rcases surj_mul_left_of_finite hfin hmul hp
    ⟨1, one_mem_of_finite_nonempty_mul_closed hfin hne hmul⟩ with ⟨b, hb⟩
  exact (eq_inv_of_mul_eq_one_right (congrArg Subtype.val hb)) ▸ b.2

/-- A finite nonempty multiplicatively closed subset of a group as a `Subgroup G`. -/
def subgroupOfFiniteMulClosed (S : Set G) (hfin : S.Finite) (hne : S.Nonempty)
    (hmul : ∀ p ∈ S, ∀ q ∈ S, p * q ∈ S) : Subgroup G where
  carrier := S
  mul_mem' := fun {a b} ha hb ↦ hmul a ha b hb
  one_mem' := one_mem_of_finite_nonempty_mul_closed hfin hne hmul
  inv_mem' := inv_mem_of_finite_nonempty_mul_closed hfin hne hmul

@[simp]
theorem coe_subgroupOfFiniteMulClosed (S : Set G) (hfin : S.Finite) (hne : S.Nonempty)
    (hmul : ∀ p ∈ S, ∀ q ∈ S, p * q ∈ S) :
    (subgroupOfFiniteMulClosed S hfin hne hmul : Set G) = S := by rfl

/-- Every finite nonempty multiplicatively closed subset of a group is a
*groupe de permutations*. -/
theorem isGroupeDePermutations_of_finite_nonempty_mul_closed {S : Set G} (hfin : S.Finite)
    (hne : S.Nonempty) (hmul : ∀ p ∈ S, ∀ q ∈ S, p * q ∈ S) : IsGroupeDePermutations S := by
  rw [← coe_subgroupOfFiniteMulClosed S hfin hne hmul]
  exact isGroupeDePermutations_subgroup (subgroupOfFiniteMulClosed S hfin hne hmul)

/-- A nonempty multiplicatively closed `Finset G` contains `1`. -/
theorem one_mem_of_finset_nonempty_mul_closed {P : Finset G} (hne : P.Nonempty)
    (hmul : ∀ p ∈ P, ∀ q ∈ P, p * q ∈ P) : (1 : G) ∈ P :=
  one_mem_of_finite_nonempty_mul_closed P.finite_toSet hne hmul

/-- A nonempty multiplicatively closed `Finset G` is closed under inverses. -/
theorem inv_mem_of_finset_nonempty_mul_closed {P : Finset G} (hne : P.Nonempty)
    (hmul : ∀ p ∈ P, ∀ q ∈ P, p * q ∈ P) {p : G} (hp : p ∈ P) : p⁻¹ ∈ P :=
  inv_mem_of_finite_nonempty_mul_closed P.finite_toSet hne hmul hp

/-- A nonempty multiplicatively closed `Finset G` as a `Subgroup G`. -/
def subgroupOfFinsetMulClosed (P : Finset G) (hne : P.Nonempty)
    (hmul : ∀ p ∈ P, ∀ q ∈ P, p * q ∈ P) : Subgroup G :=
  subgroupOfFiniteMulClosed (P : Set G) P.finite_toSet hne hmul

@[simp]
theorem coe_subgroupOfFinsetMulClosed (P : Finset G) (hne : P.Nonempty)
    (hmul : ∀ p ∈ P, ∀ q ∈ P, p * q ∈ P) :
    (subgroupOfFinsetMulClosed P hne hmul : Set G) = (P : Set G) := by rfl

@[simp]
theorem mem_subgroupOfFinsetMulClosed_iff (P : Finset G) (hne : P.Nonempty)
    (hmul : ∀ p ∈ P, ∀ q ∈ P, p * q ∈ P) {x : G} :
    x ∈ subgroupOfFinsetMulClosed P hne hmul ↔ x ∈ P := by rfl

/-- A nonempty multiplicatively closed `Finset G` has underlying set equal to a subgroup. -/
theorem exists_subgroup_eq_coe_of_finset_mul_closed {P : Finset G} (hne : P.Nonempty)
    (hmul : ∀ p ∈ P, ∀ q ∈ P, p * q ∈ P) : ∃ H : Subgroup G, (P : Set G) = (H : Set G) :=
  ⟨subgroupOfFinsetMulClosed P hne hmul, (coe_subgroupOfFinsetMulClosed P hne hmul).symm⟩

/-- A nonempty multiplicatively closed `Finset G` is a *groupe de permutations*. -/
theorem isGroupeDePermutations_of_finset_mul_closed {P : Finset G} (hne : P.Nonempty)
    (hmul : ∀ p ∈ P, ∀ q ∈ P, p * q ∈ P) : IsGroupeDePermutations (P : Set G) :=
  isGroupeDePermutations_of_finite_nonempty_mul_closed P.finite_toSet hne hmul

/-- Finite-set characterization of `IsGroupeDePermutations` via `Finset.image`. -/
theorem isGroupeDePermutations_finset_iff [DecidableEq G] {P : Finset G} :
    IsGroupeDePermutations (P : Set G) ↔
      P.Nonempty ∧ ∀ p ∈ P, ∀ q ∈ P, P.image (subst p) = P.image (subst q) := by
  simp only [isGroupeDePermutations_def, Finset.coe_nonempty, Finset.mem_coe, ← Finset.coe_inj,
    Finset.coe_image]

/-- A *groupe de permutations* `P` has the same cardinality as `substitutionSubgroup P hP`. -/
theorem natCard_eq_natCard_substitutionSubgroup {P : Set G} (hP : IsGroupeDePermutations P) :
    Nat.card P = Nat.card (substitutionSubgroup P hP) := by
  rcases hP.nonempty with ⟨p₀, hp₀⟩
  conv_lhs => rw [eq_rightCoset_substitutionSubgroup hP hp₀]
  exact Nat.card_congr (Subgroup.rightCosetEquivSubgroup p₀)

/-- A finite *groupe de permutations* `P : Finset G` has the same cardinality as
`substitutionSubgroup (P : Set G) hP`. -/
theorem finset_card_eq_natCard_substitutionSubgroup {P : Finset G}
    (hP : IsGroupeDePermutations (P : Set G)) :
    P.card = Nat.card (substitutionSubgroup (P : Set G) hP) := by
  rw [← Set.ncard_coe_finset P, ← Nat.card_coe_set_eq]
  exact natCard_eq_natCard_substitutionSubgroup hP

/-- Concrete cardinality equality for finite *groupes de permutations* in `Equiv.Perm (Fin n)`. -/
theorem finset_perm_card_eq_natCard_substitutionSubgroup {n : ℕ}
    {P : Finset (Equiv.Perm (Fin n))} (hP : IsGroupeDePermutations (P : Set (Equiv.Perm (Fin n)))) :
    P.card = Nat.card (substitutionSubgroup (P : Set (Equiv.Perm (Fin n))) hP) :=
  finset_card_eq_natCard_substitutionSubgroup hP

end FiniteAndPerm

end Papers.arxiv_2607_20147
