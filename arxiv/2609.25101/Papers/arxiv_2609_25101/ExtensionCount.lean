module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yimeng Wang, "The weighted union-set
   conjecture is false", arXiv:2609.25101, https://arxiv.org/abs/2609.25101. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_25101.PrincipalBlocks

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Normal-Form Counting and Rare-Coordinate Extension

This module formalizes Section 5 of Yimeng Wang, *The weighted union-set conjecture is false*
(`arXiv:2609.25101v1`), under standard Lean axioms. Given a nonempty, empty-free, union-closed set
family `ℱ` on a finite ground type `V` and block parameter `r ≥ 2`, it constructs the completed
union-closed extension on `ExtGround V r t`, establishes a normal form for every generated set,
bounds the principal denominator and non-principal remainder families, and proves at multiplicity
`t = |V| + r + 3` that every inherited coordinate has normalized frequency at most `1 / r`.

## Main declarations

* **Generators, completed extension, and non-principal remainder**:
  `extGenerators`, `extGenerators_def`, `mem_extGenerators`,
  `completedExtension`, `completedExtension_def`, `extensionRemainder`,
  `extensionRemainder_def`, `extCloneFamily_subset_completedExtension`,
  `principalUnion_subset_completedExtension`,
  `principalClass_subset_completedExtension`, `supClosed_completedExtension`,
  `completedExtension_nonempty_of_nonempty`, `empty_notMem_completedExtension`.
* **Normal form and principal denominator bound**:
  `mem_completedExtension_iff_normalForm`, `card_completedExtension_ge_nat`,
  `le_card_completedExtension_real`.
* **Single-class and multi-class mixed families**:
  `oneClassOldFamily`, `oneClassOldFamily_def`, `mem_oneClassOldFamily_iff`,
  `card_oneClassOldFamily_mul_two_pow_le`, `card_oneClassOldFamily_real_le`,
  `multiClassOldFamily`, `multiClassOldFamily_def`,
  `mem_multiClassOldFamily_iff`, `card_multiClassOldFamily_mul_two_pow_le`,
  `card_multiClassOldFamily_real_le`.
* **Negligibility of additional sets at `t = |V| + r + 3`**:
  `completedExtension_sdiff_principalUnion_subset`,
  `extensionRemainder_mul_two_pow_le_raw`, `extensionRemainder_real_le_raw`,
  `rareParamT`, `rareParamT_def`, `four_mul_extensionRemainder_le`,
  `extensionRemainder_le_div_four`, `extensionRemainder_real_le`.
* **Rare-coordinate extension and ground-set size**:
  `RareExtGround`, `rareInheritedSet`, `rareInheritedSet_def`,
  `rareAuxSet`, `rareAuxSet_def`, `rareCloneBlock`,
  `rareCloneBlock_def`, `rareCloneSet`, `rareCloneSet_def`,
  `rareCloneFamily`, `rareCloneFamily_def`, `rareExtension`,
  `rareExtension_def`, `mem_rareInheritedSet`, `mem_rareAuxSet`,
  `mem_rareCloneBlock`, `mem_rareCloneSet`, `rareCloneSet_eq_blowupSet`,
  `rareCloneFamily_eq_blowupFamily`, `disjoint_rareInheritedSet_rareAuxSet`,
  `rareInheritedSet_union_rareAuxSet`, `isCoordBlowup_rareCloneBlock`,
  `card_rareExtGround`, `rareExtension_nonempty`,
  `empty_notMem_rareExtension`, `supClosed_rareExtension`,
  `rareCloneFamily_subset_rareExtension`, `coordFreq_rareExtension_le`,
  `exists_rareCoord_extension`.

## Source correspondence

`main.tex`:

* , : `extGenerators`,
  `completedExtension`, `extensionRemainder`,
  `extCloneFamily_subset_completedExtension`,
  `principalUnion_subset_completedExtension`,
  `principalClass_subset_completedExtension`, `supClosed_completedExtension`,
  `completedExtension_nonempty_of_nonempty`, `empty_notMem_completedExtension`.
* , :
  `mem_completedExtension_iff_normalForm`.
* , : `card_completedExtension_ge_nat`,
  `le_card_completedExtension_real`.
* : `oneClassOldFamily`,
  `card_oneClassOldFamily_mul_two_pow_le`, `card_oneClassOldFamily_real_le`.
* , : `multiClassOldFamily`,
  `mem_multiClassOldFamily_iff`, `card_multiClassOldFamily_mul_two_pow_le`,
  `card_multiClassOldFamily_real_le`.
* , , :
  `completedExtension_sdiff_principalUnion_subset`,
  `extensionRemainder_mul_two_pow_le_raw`, `extensionRemainder_real_le_raw`,
  `rareParamT`, `four_mul_extensionRemainder_le`,
  `extensionRemainder_le_div_four`, `extensionRemainder_real_le`.
* , , :
  `RareExtGround`, `rareInheritedSet`, `rareAuxSet`, `rareCloneBlock`,
  `rareCloneSet`, `rareCloneFamily`, `rareExtension`,
  `card_rareExtGround`, `rareExtension_nonempty`,
  `empty_notMem_rareExtension`, `supClosed_rareExtension`,
  `rareCloneFamily_subset_rareExtension`, `coordFreq_rareExtension_le`,
  `exists_rareCoord_extension`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function

namespace Papers.arxiv_2609_25101

/-! ### 1. Generators, completed extension, and non-principal remainder -/

section ExtensionDefs

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma extCloneSet_empty (r t : ℕ) : extCloneSet (V := V) r t ∅ = ∅ := by
  rw [extCloneSet_def, blowupSet_empty]

private lemma extCloneSet_union (r t : ℕ) (A₁ A₂ : Finset V) :
    extCloneSet r t (A₁ ∪ A₂) = extCloneSet r t A₁ ∪ extCloneSet r t A₂ := by
  rw [extCloneSet_def, blowupSet_union, ← extCloneSet_def, ← extCloneSet_def]

private lemma extCloneSet_mem_extCloneFamily {r t : ℕ} {ℱ : Finset (Finset V)} {A : Finset V}
    (hA : A ∈ ℱ) : extCloneSet r t A ∈ extCloneFamily r t ℱ := by
  rw [extCloneSet_def, extCloneFamily_def, blowupFamily_def]; exact mem_image_of_mem _ hA

/-- The generating family `E(ℱ) ∪ 𝒫_1 ∪ ⋯ ∪ 𝒫_r` on `ExtGround V r t`, combining the cloned old
family `extCloneFamily r t ℱ` with the union `principalUnion V r t` of all `r` principal classes. -/
def extGenerators (r t : ℕ) (ℱ : Finset (Finset V)) : Finset (Finset (ExtGround V r t)) :=
  extCloneFamily r t ℱ ∪ principalUnion V r t

/-- Definitional unfolding of `extGenerators`. -/
theorem extGenerators_def (r t : ℕ) (ℱ : Finset (Finset V)) :
    extGenerators r t ℱ = extCloneFamily r t ℱ ∪ principalUnion V r t := rfl

@[simp, grind =]
theorem mem_extGenerators {r t : ℕ} {ℱ : Finset (Finset V)} {S : Finset (ExtGround V r t)} :
    S ∈ extGenerators r t ℱ ↔ S ∈ extCloneFamily r t ℱ ∨ S ∈ principalUnion V r t := by
  rw [extGenerators_def, mem_union]

/-- The completed extension `𝒢 = ⟨E(ℱ) ∪ 𝒫⟩_∪` on `ExtGround V r t`, consisting of all nonempty
finite unions of members of `extGenerators r t ℱ`. -/
def completedExtension (r t : ℕ) (ℱ : Finset (Finset V)) : Finset (Finset (ExtGround V r t)) :=
  nonemptyUnionClosure (extGenerators r t ℱ)

/-- Definitional unfolding of `completedExtension`. -/
theorem completedExtension_def (r t : ℕ) (ℱ : Finset (Finset V)) :
    completedExtension r t ℱ = nonemptyUnionClosure (extGenerators r t ℱ) := rfl

/-- The non-principal remainder count `R = #(𝒢 \ 𝒫)` of sets in `completedExtension r t ℱ` outside
`principalUnion V r t`. -/
def extensionRemainder (r t : ℕ) (ℱ : Finset (Finset V)) : ℕ :=
  #(completedExtension r t ℱ \ principalUnion V r t)

/-- Definitional unfolding of `extensionRemainder`. -/
theorem extensionRemainder_def (r t : ℕ) (ℱ : Finset (Finset V)) :
    extensionRemainder r t ℱ = #(completedExtension r t ℱ \ principalUnion V r t) := rfl

/-- The cloned old family `extCloneFamily r t ℱ` is contained in `completedExtension r t ℱ`. -/
theorem extCloneFamily_subset_completedExtension (r t : ℕ) (ℱ : Finset (Finset V)) :
    extCloneFamily r t ℱ ⊆ completedExtension r t ℱ := by
  rw [completedExtension_def, extGenerators_def]
  exact subset_union_left.trans (subset_nonemptyUnionClosure _)

/-- The union `principalUnion V r t` of all principal classes is contained in
`completedExtension r t ℱ`. -/
theorem principalUnion_subset_completedExtension (r t : ℕ) (ℱ : Finset (Finset V)) :
    principalUnion V r t ⊆ completedExtension r t ℱ := by
  rw [completedExtension_def, extGenerators_def]
  exact subset_union_right.trans (subset_nonemptyUnionClosure _)

/-- Every individual principal class `principalClass V r t j` is contained in
`completedExtension r t ℱ`. -/
theorem principalClass_subset_completedExtension (r t : ℕ) (ℱ : Finset (Finset V)) (j : Fin r) :
    principalClass V r t j ⊆ completedExtension r t ℱ :=
  Subset.trans (fun _ hP ↦ mem_principalUnion.mpr ⟨j, hP⟩)
    (principalUnion_subset_completedExtension r t ℱ)

/-- The completed extension `completedExtension r t ℱ` is closed under binary set unions. -/
theorem supClosed_completedExtension (r t : ℕ) (ℱ : Finset (Finset V)) :
    SupClosed (completedExtension r t ℱ : Set (Finset (ExtGround V r t))) := by
  rw [completedExtension_def]; exact supClosed_nonemptyUnionClosure _

/-- Whenever `ℱ` is nonempty, `completedExtension r t ℱ` is nonempty. -/
theorem completedExtension_nonempty_of_nonempty {r t : ℕ} {ℱ : Finset (Finset V)}
    (hℱ : ℱ.Nonempty) : (completedExtension r t ℱ).Nonempty := by
  have hclone : (extCloneFamily r t ℱ).Nonempty := by
    rw [extCloneFamily_def]; exact blowupFamily_nonempty.mpr hℱ
  exact hclone.mono (extCloneFamily_subset_completedExtension r t ℱ)

/-- For `2 ≤ r`, `1 ≤ t`, and an empty-free family `ℱ`, the completed extension
`completedExtension r t ℱ` is empty-free. -/
theorem empty_notMem_completedExtension {r t : ℕ} {ℱ : Finset (Finset V)} (hr : 2 ≤ r)
    (ht : 1 ≤ t) (hempty : ∅ ∉ ℱ) : ∅ ∉ completedExtension r t ℱ := by
  rw [completedExtension_def, empty_mem_nonemptyUnionClosure_iff, mem_extGenerators, not_or]
  refine ⟨?_, by rw [mem_principalUnion]; rintro ⟨j, hj⟩; exact empty_notMem_principalClass ht j hj⟩
  rw [extCloneFamily_def, (isCoordBlowup_extCloneBlock hr ht).empty_mem_blowupFamily_iff]
  exact hempty

end ExtensionDefs

/-! ### 2. Normal form for every generated set -/

section NormalForm

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma biUnion_mem_of_supClosed {α ι : Type*} [DecidableEq α]
    {ℋ : Finset (Finset α)} (hℋ : SupClosed (ℋ : Set (Finset α))) {I : Finset ι}
    (hI : I.Nonempty) {f : ι → Finset α} (hf : ∀ i ∈ I, f i ∈ ℋ) :
    I.biUnion f ∈ ℋ := by
  rw [← sup_eq_biUnion, ← sup'_eq_sup hI]
  exact hℋ.finsetSup'_mem hI hf

private def IsNormalForm (r t : ℕ) (ℱ : Finset (Finset V))
    (S : Finset (ExtGround V r t)) : Prop :=
  ∃ A ∈ insert ∅ ℱ, ∃ I : Finset (Fin r), ¬(A = ∅ ∧ I = ∅) ∧
    ∃ P : Fin r → Finset (ExtGround V r t),
      (∀ j ∈ I, P j ∈ principalClass V r t j) ∧ S = extCloneSet r t A ∪ I.biUnion P

private lemma supClosed_setOf_isNormalForm {r t : ℕ} {ℱ : Finset (Finset V)}
    (huc : SupClosed (ℱ : Set (Finset V))) :
    SupClosed {S : Finset (ExtGround V r t) | IsNormalForm r t ℱ S} := by
  rintro S₁ ⟨A₁, hA₁, I₁, hne₁, P₁, hP₁, rfl⟩ S₂ ⟨A₂, hA₂, I₂, hne₂, P₂, hP₂, rfl⟩
  change IsNormalForm r t ℱ ((extCloneSet r t A₁ ∪ I₁.biUnion P₁) ∪
    (extCloneSet r t A₂ ∪ I₂.biUnion P₂))
  have hA_mem : A₁ ∪ A₂ ∈ insert ∅ ℱ := by
    rcases mem_insert.mp hA₁ with rfl | hA₁'
    · rwa [empty_union]
    · rcases mem_insert.mp hA₂ with rfl | hA₂'
      · rw [union_empty]; exact mem_insert_of_mem hA₁'
      · exact mem_insert_of_mem (supClosed_coe_iff.mp huc hA₁' hA₂')
  have hne : ¬(A₁ ∪ A₂ = ∅ ∧ I₁ ∪ I₂ = ∅) := fun ⟨hA0, hI0⟩ ↦
    hne₁ ⟨(union_eq_empty.mp hA0).1, (union_eq_empty.mp hI0).1⟩
  let P : Fin r → Finset (ExtGround V r t) :=
    fun j ↦ if j ∈ I₁ then (if j ∈ I₂ then P₁ j ∪ P₂ j else P₁ j) else P₂ j
  have hP_mem : ∀ j ∈ I₁ ∪ I₂, P j ∈ principalClass V r t j := by
    intro j hj
    by_cases hj₁ : j ∈ I₁ <;> by_cases hj₂ : j ∈ I₂
    · simp only [P, hj₁, hj₂, ↓reduceIte]
      exact supClosed_coe_iff.mp (supClosed_principalClass V r t j) (hP₁ j hj₁) (hP₂ j hj₂)
    · simp only [P, hj₁, hj₂, ↓reduceIte]; exact hP₁ j hj₁
    · simp only [P, hj₁, ↓reduceIte]; exact hP₂ j hj₂
    · exact False.elim ((mem_union.mp hj).elim hj₁ hj₂)
  have hbiUnion : (I₁ ∪ I₂).biUnion P = I₁.biUnion P₁ ∪ I₂.biUnion P₂ := by
    ext z
    simp only [mem_biUnion, mem_union]
    refine ⟨?_, ?_⟩
    · rintro ⟨j, hj, hzj⟩
      by_cases hj₁ : j ∈ I₁ <;> by_cases hj₂ : j ∈ I₂
      · simp only [P, hj₁, hj₂, ↓reduceIte, mem_union] at hzj
        exact hzj.imp (fun h ↦ ⟨j, hj₁, h⟩) (fun h ↦ ⟨j, hj₂, h⟩)
      · simp only [P, hj₁, hj₂, ↓reduceIte] at hzj; exact Or.inl ⟨j, hj₁, hzj⟩
      · simp only [P, hj₁, ↓reduceIte] at hzj; exact Or.inr ⟨j, hj₂, hzj⟩
      · exact False.elim (hj.elim hj₁ hj₂)
    · rintro (⟨j, hj₁, hzj⟩ | ⟨j, hj₂, hzj⟩)
      · refine ⟨j, Or.inl hj₁, ?_⟩
        by_cases hj₂ : j ∈ I₂ <;> simp [P, hj₁, hj₂, hzj]
      · refine ⟨j, Or.inr hj₂, ?_⟩
        by_cases hj₁ : j ∈ I₁ <;> simp [P, hj₁, hj₂, hzj]
  refine ⟨A₁ ∪ A₂, hA_mem, I₁ ∪ I₂, hne, P, hP_mem, ?_⟩
  rw [extCloneSet_union, hbiUnion, union_assoc, union_assoc, union_left_comm (I₁.biUnion P₁)]

/-- Normal-form characterization of `completedExtension r t ℱ` for an empty-free union-closed family
`ℱ`: a set `S` belongs to `completedExtension r t ℱ` if and only if
`S = extCloneSet r t A ∪ ⋃_{j ∈ I} P j` for some `A ∈ insert ∅ ℱ`, `I ⊆ Fin r` with
`(A, I) ≠ (∅, ∅)`, and choices `P j ∈ principalClass V r t j` for all `j ∈ I`. -/
theorem mem_completedExtension_iff_normalForm {r t : ℕ} {ℱ : Finset (Finset V)}
    (hempty : ∅ ∉ ℱ) (huc : SupClosed (ℱ : Set (Finset V)))
    {S : Finset (ExtGround V r t)} :
    S ∈ completedExtension r t ℱ ↔
      ∃ A ∈ insert ∅ ℱ, ∃ I : Finset (Fin r), ¬(A = ∅ ∧ I = ∅) ∧
        ∃ P : Fin r → Finset (ExtGround V r t),
          (∀ j ∈ I, P j ∈ principalClass V r t j) ∧
          S = extCloneSet r t A ∪ I.biUnion P := by
  change S ∈ completedExtension r t ℱ ↔ IsNormalForm r t ℱ S
  refine ⟨fun hS ↦ ?_, ?_⟩
  · have hgen : (extGenerators r t ℱ : Set (Finset (ExtGround V r t))) ⊆
        {X | IsNormalForm r t ℱ X} := by
      intro X hX
      rw [mem_coe, mem_extGenerators] at hX
      rcases hX with hXclone | hXprin
      · rw [extCloneFamily_def, blowupFamily_def, ← funext (extCloneSet_def r t), mem_image]
          at hXclone
        obtain ⟨A, hA, rfl⟩ := hXclone
        have hAne : A ≠ ∅ := fun h0 ↦ hempty (h0 ▸ hA)
        exact ⟨A, mem_insert_of_mem hA, ∅, fun h ↦ hAne h.1, fun _ ↦ ∅, by simp,
          by rw [biUnion_empty, union_empty]⟩
      · obtain ⟨j, hj⟩ := mem_principalUnion.mp hXprin
        exact ⟨∅, mem_insert_self ∅ ℱ, {j}, fun h ↦ singleton_ne_empty j h.2, fun _ ↦ X,
          fun i hi ↦ (mem_singleton.mp hi).symm ▸ hj,
          by rw [extCloneSet_empty, empty_union, singleton_biUnion]⟩
    rw [completedExtension_def, ← mem_coe, coe_nonemptyUnionClosure] at hS
    exact supClosure_min hgen (supClosed_setOf_isNormalForm huc) hS
  · rintro ⟨A, hA, I, hne, P, hP, rfl⟩
    have hP_sub : ∀ j ∈ I, P j ∈ completedExtension r t ℱ :=
      fun j hj ↦ principalClass_subset_completedExtension r t ℱ j (hP j hj)
    by_cases hA0 : A = ∅
    · subst hA0
      have hIne : I.Nonempty := nonempty_iff_ne_empty.mpr fun hI0 ↦ hne ⟨rfl, hI0⟩
      rw [extCloneSet_empty, empty_union]
      exact biUnion_mem_of_supClosed (supClosed_completedExtension r t ℱ) hIne hP_sub
    · have hAℱ : A ∈ ℱ := (mem_insert.mp hA).resolve_left hA0
      have hEA : extCloneSet r t A ∈ completedExtension r t ℱ :=
        extCloneFamily_subset_completedExtension r t ℱ (extCloneSet_mem_extCloneFamily hAℱ)
      by_cases hI0 : I = ∅
      · subst hI0
        rwa [biUnion_empty, union_empty]
      · have hIne : I.Nonempty := nonempty_iff_ne_empty.mpr hI0
        exact supClosed_coe_iff.mp (supClosed_completedExtension r t ℱ) hEA
          (biUnion_mem_of_supClosed (supClosed_completedExtension r t ℱ) hIne hP_sub)

end NormalForm

/-! ### 3. Principal-part lower bound on the completed extension -/

section DenominatorBound

variable {V : Type*} [Fintype V] [DecidableEq V]

private def retainedPrincipal (r t : ℕ) (j : Fin r) : Finset (Finset (ExtGround V r t)) :=
  (principalClass V r t j).filter (fun P ↦ (P ∩ inheritedBlock V r t j).Nonempty)

private lemma card_filter_not_nonempty_inter_inheritedBlock (r t : ℕ) (j : Fin r) :
    #((principalClass V r t j).filter (fun P ↦ ¬(P ∩ inheritedBlock V r t j).Nonempty)) =
      2 ^ ((r - 1) * principalAuxSize (Fintype.card V) t) := by
  have haux_sub : auxBlock V r t j ⊆ auxSet V r t := fun z hz ↦ by
    obtain ⟨x, -, rfl⟩ := mem_auxBlock.mp hz; exact mem_auxSet.mpr ⟨x, rfl⟩
  have hdisj_XYj : Disjoint (auxSet V r t) (inheritedBlock V r t j) := by
    rw [disjoint_left]; intro z hzX hzY
    obtain ⟨x, rfl⟩ := mem_auxSet.mp hzX
    obtain ⟨y, -, hEq⟩ := mem_inheritedBlock.mp hzY; cases hEq
  have hEq : (principalClass V r t j).filter (fun P ↦ ¬(P ∩ inheritedBlock V r t j).Nonempty) =
      (auxSet V r t \ auxBlock V r t j).powerset.image (fun B ↦ auxBlock V r t j ∪ B) := by
    ext P
    rw [mem_filter, mem_principalClass_iff, not_nonempty_iff_eq_empty, mem_image]
    refine ⟨fun ⟨⟨hlow, hhigh⟩, hemp⟩ ↦ ?_, ?_⟩
    · have hP_aux : P ⊆ auxSet V r t := fun z hzP ↦
        (mem_union.mp (hhigh hzP)).elim id fun hzYj ↦
          False.elim (notMem_empty z (hemp ▸ mem_inter.mpr ⟨hzP, hzYj⟩))
      exact ⟨P \ auxBlock V r t j, mem_powerset.mpr (sdiff_subset_sdiff hP_aux Subset.rfl),
        union_sdiff_of_subset hlow⟩
    · rintro ⟨B, hB, rfl⟩
      have hP_aux : auxBlock V r t j ∪ B ⊆ auxSet V r t :=
        union_subset haux_sub ((mem_powerset.mp hB).trans sdiff_subset)
      exact ⟨⟨subset_union_left, hP_aux.trans subset_union_left⟩,
        disjoint_iff_inter_eq_empty.mp (hdisj_XYj.mono_left hP_aux)⟩
  have hinj : Set.InjOn (fun B ↦ auxBlock V r t j ∪ B)
      ((auxSet V r t \ auxBlock V r t j).powerset : Set (Finset (ExtGround V r t))) := by
    intro B₁ hB₁ B₂ hB₂ hU
    have hd₁ := disjoint_sdiff_self_right.mono_right (mem_powerset.mp hB₁)
    have hd₂ := disjoint_sdiff_self_right.mono_right (mem_powerset.mp hB₂)
    have hs := congrArg (· \ auxBlock V r t j) hU
    rwa [union_sdiff_cancel_left hd₁, union_sdiff_cancel_left hd₂] at hs
  rw [hEq, card_image_of_injOn hinj, card_powerset, card_sdiff_auxBlock]

private lemma card_retainedPrincipal (r t : ℕ) (j : Fin r) :
    #(retainedPrincipal (V := V) r t j) =
      principalClassSize (Fintype.card V) r t -
        2 ^ ((r - 1) * principalAuxSize (Fintype.card V) t) := by
  have hsdiff : principalClass V r t j \ retainedPrincipal r t j =
      (principalClass V r t j).filter (fun P ↦ ¬(P ∩ inheritedBlock V r t j).Nonempty) := by
    ext P; simp only [retainedPrincipal, mem_sdiff, mem_filter, not_and]; tauto
  have hsum := card_sdiff_add_card_eq_card (filter_subset
    (fun P ↦ (P ∩ inheritedBlock V r t j).Nonempty) (principalClass V r t j))
  change #(principalClass V r t j \ retainedPrincipal r t j) +
    #(retainedPrincipal r t j) = #(principalClass V r t j) at hsum
  rw [hsdiff, card_filter_not_nonempty_inter_inheritedBlock, card_principalClass] at hsum
  omega

private lemma pairwise_disjoint_retainedPrincipal (r t : ℕ) :
    Pairwise (Disjoint on retainedPrincipal (V := V) r t) := by
  intro j₁ j₂ hne
  rw [Function.onFun, disjoint_left]
  intro P hP₁ hP₂
  rw [retainedPrincipal, mem_filter] at hP₁ hP₂
  obtain ⟨z, hz⟩ := hP₂.2
  obtain ⟨hzP, hzYj₂⟩ := mem_inter.mp hz
  rcases mem_union.mp ((mem_principalClass_iff.mp hP₁.1).2 hzP) with hzX | hzYj₁
  · obtain ⟨x, rfl⟩ := mem_auxSet.mp hzX
    obtain ⟨y, -, hEq⟩ := mem_inheritedBlock.mp hzYj₂; cases hEq
  · exact disjoint_left.mp (pairwise_disjoint_inheritedBlock V r t hne) hzYj₁ hzYj₂

/-- Natural-number lower bound on `#(completedExtension r t ℱ)` obtained by retaining in each
principal class `𝒫_j` the sets meeting `inheritedBlock V r t j`. -/
theorem card_completedExtension_ge_nat (r t : ℕ) (ℱ : Finset (Finset V)) :
    r * (principalClassSize (Fintype.card V) r t -
      2 ^ ((r - 1) * principalAuxSize (Fintype.card V) t)) ≤
      #(completedExtension r t ℱ) := by
  have hsub : univ.biUnion (retainedPrincipal r t) ⊆ completedExtension r t ℱ := fun P hP ↦ by
    obtain ⟨j, -, hjP⟩ := mem_biUnion.mp hP
    exact principalClass_subset_completedExtension r t ℱ j (mem_filter.mp hjP).1
  have hcard : #(univ.biUnion (retainedPrincipal (V := V) r t)) =
      r * (principalClassSize (Fintype.card V) r t -
        2 ^ ((r - 1) * principalAuxSize (Fintype.card V) t)) := by
    rw [card_biUnion (fun i _ j _ hne ↦ pairwise_disjoint_retainedPrincipal r t hne),
      sum_const_nat (fun j _ ↦ card_retainedPrincipal r t j), card_univ, Fintype.card_fin]
  exact hcard ▸ card_le_card hsub

/-- Real-valued lower bound `#(completedExtension r t ℱ) ≥ r * L * (1 - 2 ^ (-n * t))` on the
cardinality of the completed extension. -/
theorem le_card_completedExtension_real (r t : ℕ) (ℱ : Finset (Finset V)) :
    (r : ℝ) * (principalClassSize (Fintype.card V) r t : ℝ) *
      (1 - (2 : ℝ) ^ (-((Fintype.card V * t : ℕ) : ℤ))) ≤
      (#(completedExtension r t ℱ) : ℝ) := by
  let n := Fintype.card V; let s := principalAuxSize n t; let L := principalClassSize n r t
  have hle_L : 2 ^ ((r - 1) * s) ≤ L := by
    dsimp only [L]; rw [principalClassSize_def]
    exact Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _)
  have hnat : ((r * (L - 2 ^ ((r - 1) * s)) : ℕ) : ℝ) ≤ (#(completedExtension r t ℱ) : ℝ) := by
    exact_mod_cast card_completedExtension_ge_nat r t ℱ
  have hL_split : (L : ℝ) = (2 : ℝ) ^ ((r - 1) * s) * (2 : ℝ) ^ (n * t) := by
    dsimp only [L]; rw [principalClassSize_def, pow_add]; push_cast; rfl
  have hpow_ne : ((2 : ℝ) ^ (n * t)) ≠ 0 := by positivity
  have hlhs : (r : ℝ) * (L : ℝ) * (1 - (2 : ℝ) ^ (-((n * t : ℕ) : ℤ))) =
      ((r * (L - 2 ^ ((r - 1) * s)) : ℕ) : ℝ) := by
    rw [Nat.cast_mul (m := r), Nat.cast_sub hle_L, Nat.cast_pow, Nat.cast_ofNat, mul_assoc,
      mul_sub, mul_one, hL_split, zpow_neg, zpow_natCast, mul_assoc ((2 : ℝ) ^ ((r - 1) * s)),
      mul_inv_cancel₀ hpow_ne, mul_one]
  exact hlhs ▸ hnat

end DenominatorBound

/-! ### 4. Joining one principal class to cloned old sets -/

section OneClassOld

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The family `ℋ_1 = {E(A) ∪ P | A ∈ ℱ, j ∈ Fin r, P ∈ 𝒫_j}` of unions joining one cloned set
from `ℱ` with one member of a single principal class. -/
def oneClassOldFamily (r t : ℕ) (ℱ : Finset (Finset V)) : Finset (Finset (ExtGround V r t)) :=
  (ℱ ×ˢ (Finset.univ : Finset (Fin r))).biUnion
    (fun Aj ↦ (principalClass V r t Aj.2).image (fun P ↦ extCloneSet r t Aj.1 ∪ P))

/-- Definitional unfolding of `oneClassOldFamily`. -/
theorem oneClassOldFamily_def (r t : ℕ) (ℱ : Finset (Finset V)) :
    oneClassOldFamily r t ℱ =
      (ℱ ×ˢ (Finset.univ : Finset (Fin r))).biUnion
        (fun Aj ↦ (principalClass V r t Aj.2).image (fun P ↦ extCloneSet r t Aj.1 ∪ P)) := rfl

@[grind =]
theorem mem_oneClassOldFamily_iff {r t : ℕ} {ℱ : Finset (Finset V)}
    {S : Finset (ExtGround V r t)} :
    S ∈ oneClassOldFamily r t ℱ ↔
      ∃ A ∈ ℱ, ∃ j : Fin r, ∃ P ∈ principalClass V r t j, S = extCloneSet r t A ∪ P := by
  rw [oneClassOldFamily_def, mem_biUnion]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨A, j⟩, hAj, hS⟩
    rw [mem_product] at hAj
    obtain ⟨P, hP, rfl⟩ := mem_image.mp hS
    exact ⟨A, hAj.1, j, P, hP, rfl⟩
  · rintro ⟨A, hA, j, P, hP, rfl⟩
    exact ⟨(A, j), mem_product.mpr ⟨hA, mem_univ j⟩, mem_image_of_mem _ hP⟩

private lemma card_image_extCloneSet_union_principalClass_mul_two_pow_le {r t : ℕ} {A : Finset V}
    (hA : A.Nonempty) (j : Fin r) :
    #((principalClass V r t j).image (fun P ↦ extCloneSet r t A ∪ P)) * 2 ^ t ≤
      principalClassSize (Fintype.card V) r t := by
  let 𝒜 := (auxSet V r t \ auxBlock V r t j).powerset
  let 𝒟 := (inheritedBlock V r t j).powerset.image (fun C ↦ extCloneSet r t A ∪ C)
  have hsub : (principalClass V r t j).image (fun P ↦ extCloneSet r t A ∪ P) ⊆
      (𝒜 ×ˢ 𝒟).image (fun BD ↦ auxBlock V r t j ∪ BD.1 ∪ BD.2) := by
    intro S hS
    obtain ⟨P, hP, rfl⟩ := mem_image.mp hS
    rw [principalClass_def, mem_image] at hP
    obtain ⟨⟨B, C⟩, hBC, rfl⟩ := hP
    rw [mem_product] at hBC
    refine mem_image.mpr ⟨(B, extCloneSet r t A ∪ C),
      mem_product.mpr ⟨hBC.1, mem_image_of_mem _ hBC.2⟩, ?_⟩
    ext z; simp only [mem_union]; tauto
  have hcard_le : #((principalClass V r t j).image (fun P ↦ extCloneSet r t A ∪ P)) ≤ #𝒜 * #𝒟 :=
    (card_le_card hsub).trans (card_image_le.trans (card_product 𝒜 𝒟).le)
  have h𝒜 : #𝒜 = 2 ^ ((r - 1) * principalAuxSize (Fintype.card V) t) := by
    rw [card_powerset, card_sdiff_auxBlock]
  have hV_pos : 1 ≤ Fintype.card V := (hA.card_pos).trans_le (card_le_univ A)
  have ht_le : t ≤ Fintype.card V * t := by simpa using Nat.mul_le_mul_right t hV_pos
  have h𝒟 : #𝒟 * 2 ^ t ≤ 2 ^ (Fintype.card V * t) := by
    calc
      #𝒟 * 2 ^ t ≤ 2 ^ (Fintype.card V * t - t) * 2 ^ t :=
        Nat.mul_le_mul_right _ (card_image_extCloneSet_union_powerset_le hA j)
      _ = 2 ^ (Fintype.card V * t - t + t) := (pow_add 2 _ t).symm
      _ = 2 ^ (Fintype.card V * t) := by rw [Nat.sub_add_cancel ht_le]
  calc
    #((principalClass V r t j).image (fun P ↦ extCloneSet r t A ∪ P)) * 2 ^ t
        ≤ (#𝒜 * #𝒟) * 2 ^ t := Nat.mul_le_mul_right _ hcard_le
    _ = #𝒜 * (#𝒟 * 2 ^ t) := mul_assoc _ _ _
    _ ≤ 2 ^ ((r - 1) * principalAuxSize (Fintype.card V) t) * 2 ^ (Fintype.card V * t) := by
        rw [h𝒜]; exact Nat.mul_le_mul_left _ h𝒟
    _ = principalClassSize (Fintype.card V) r t := by rw [← pow_add, principalClassSize_def]

/-- Natural-number upper bound `#ℋ_1 * 2 ^ t ≤ r * #ℱ * L` for an empty-free family `ℱ`. -/
theorem card_oneClassOldFamily_mul_two_pow_le {r t : ℕ} {ℱ : Finset (Finset V)}
    (hempty : ∅ ∉ ℱ) :
    #(oneClassOldFamily r t ℱ) * 2 ^ t ≤
      r * #ℱ * principalClassSize (Fintype.card V) r t := by
  rw [oneClassOldFamily_def]
  calc
    #((ℱ ×ˢ (univ : Finset (Fin r))).biUnion
        (fun Aj ↦ (principalClass V r t Aj.2).image (fun P ↦ extCloneSet r t Aj.1 ∪ P))) * 2 ^ t
        ≤ (∑ Aj ∈ ℱ ×ˢ (univ : Finset (Fin r)),
            #((principalClass V r t Aj.2).image (fun P ↦ extCloneSet r t Aj.1 ∪ P))) * 2 ^ t :=
          Nat.mul_le_mul_right _ card_biUnion_le
    _ = ∑ Aj ∈ ℱ ×ˢ (univ : Finset (Fin r)),
          #((principalClass V r t Aj.2).image (fun P ↦ extCloneSet r t Aj.1 ∪ P)) * 2 ^ t :=
          sum_mul _ _ _
    _ ≤ ∑ _Aj ∈ ℱ ×ˢ (univ : Finset (Fin r)), principalClassSize (Fintype.card V) r t := by
          refine sum_le_sum fun Aj hAj ↦ ?_
          have hAne : Aj.1.Nonempty :=
            nonempty_iff_ne_empty.mpr fun h0 ↦ hempty (h0 ▸ (mem_product.mp hAj).1)
          exact card_image_extCloneSet_union_principalClass_mul_two_pow_le hAne Aj.2
    _ = r * #ℱ * principalClassSize (Fintype.card V) r t := by
          rw [sum_const, smul_eq_mul, card_product, card_univ, Fintype.card_fin]
          ring

/-- Real-valued upper bound `#ℋ_1 ≤ r * #ℱ * L * 2 ^ (-t)` for an empty-free family `ℱ`. -/
theorem card_oneClassOldFamily_real_le {r t : ℕ} {ℱ : Finset (Finset V)} (hempty : ∅ ∉ ℱ) :
    (#(oneClassOldFamily r t ℱ) : ℝ) ≤
      (r : ℝ) * (#ℱ : ℝ) * (principalClassSize (Fintype.card V) r t : ℝ) *
        (2 : ℝ) ^ (-(t : ℤ)) := by
  rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ t)]
  exact_mod_cast card_oneClassOldFamily_mul_two_pow_le hempty

end OneClassOld

/-! ### 5. Outputs using at least two principal classes -/

section MultiClassOld

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The family `ℋ_{≥ 2}` of all normal-form unions `E(A) ∪ ⋃_{j ∈ I} P_j` with `A ∈ insert ∅ ℱ`,
`I ⊆ Fin r`, `2 ≤ #I`, and `P_j ∈ 𝒫_j`. -/
def multiClassOldFamily (r t : ℕ) (ℱ : Finset (Finset V)) : Finset (Finset (ExtGround V r t)) :=
  ((insert ∅ ℱ) ×ˢ ((Finset.univ : Finset (Fin r)).powerset.filter (fun I ↦ 2 ≤ #I))).biUnion
    (fun AI ↦ (classMultiUnion V r t AI.2).image (fun U ↦ extCloneSet r t AI.1 ∪ U))

/-- Definitional unfolding of `multiClassOldFamily`. -/
theorem multiClassOldFamily_def (r t : ℕ) (ℱ : Finset (Finset V)) :
    multiClassOldFamily r t ℱ =
      ((insert ∅ ℱ) ×ˢ ((Finset.univ : Finset (Fin r)).powerset.filter (fun I ↦ 2 ≤ #I))).biUnion
        (fun AI ↦ (classMultiUnion V r t AI.2).image (fun U ↦ extCloneSet r t AI.1 ∪ U)) := rfl

/-- Characterization of `multiClassOldFamily r t ℱ` as all normal-form unions whose index set `I`
has cardinality at least `2`. -/
@[grind =]
theorem mem_multiClassOldFamily_iff {r t : ℕ} {ℱ : Finset (Finset V)}
    {S : Finset (ExtGround V r t)} :
    S ∈ multiClassOldFamily r t ℱ ↔
      ∃ A ∈ insert ∅ ℱ, ∃ I : Finset (Fin r), 2 ≤ #I ∧
        ∃ P : Fin r → Finset (ExtGround V r t),
          (∀ j ∈ I, P j ∈ principalClass V r t j) ∧
          S = extCloneSet r t A ∪ I.biUnion P := by
  rw [multiClassOldFamily_def, mem_biUnion]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨A, I⟩, hAI, hS⟩
    rw [mem_product, mem_filter, mem_powerset] at hAI
    obtain ⟨U, hU, rfl⟩ := mem_image.mp hS
    rw [classMultiUnion_def, mem_image] at hU
    obtain ⟨P₀, hP₀, rfl⟩ := hU
    rw [mem_pi] at hP₀
    let P : Fin r → Finset (ExtGround V r t) := fun j ↦ if hj : j ∈ I then P₀ j hj else ∅
    have hP_mem : ∀ j ∈ I, P j ∈ principalClass V r t j := fun j hj ↦ by
      simp only [P, hj, ↓reduceDIte]; exact hP₀ j hj
    have hbiUnion : I.attach.biUnion (fun j ↦ P₀ j.1 j.2) = I.biUnion P := by
      ext z; simp only [mem_biUnion, mem_attach, true_and, Subtype.exists, P]
      exact ⟨fun ⟨j, hj, hzj⟩ ↦ ⟨j, hj, by simp [hj, hzj]⟩,
        fun ⟨j, hj, hzj⟩ ↦ ⟨j, hj, by simpa [hj] using hzj⟩⟩
    exact ⟨A, hAI.1, I, hAI.2.2, P, hP_mem, by rw [hbiUnion]⟩
  · rintro ⟨A, hA, I, hI₂, P, hP, rfl⟩
    refine ⟨(A, I), mem_product.mpr ⟨hA, mem_filter.mpr ⟨mem_powerset.mpr (subset_univ I), hI₂⟩⟩,
      mem_image.mpr ⟨I.biUnion P, ?_, rfl⟩⟩
    rw [classMultiUnion_def, mem_image]
    exact ⟨fun j _ ↦ P j, mem_pi.mpr hP, by ext z; simp⟩

/-- Natural-number upper bound `#ℋ_{≥ 2} * 2 ^ t ≤ (#ℱ + 1) * 2 ^ r * L`. -/
theorem card_multiClassOldFamily_mul_two_pow_le (r t : ℕ) (ℱ : Finset (Finset V)) :
    #(multiClassOldFamily r t ℱ) * 2 ^ t ≤
      (#ℱ + 1) * 2 ^ r * principalClassSize (Fintype.card V) r t := by
  let ℐ := (univ : Finset (Fin r)).powerset.filter (fun I ↦ 2 ≤ #I)
  have hℐ_le : #ℐ ≤ 2 ^ r :=
    (card_filter_le _ _).trans (by rw [card_powerset, card_univ, Fintype.card_fin])
  have hins_le : #(insert ∅ ℱ) ≤ #ℱ + 1 := card_insert_le ∅ ℱ
  rw [multiClassOldFamily_def]
  calc
    #(((insert ∅ ℱ) ×ˢ ℐ).biUnion
        (fun AI ↦ (classMultiUnion V r t AI.2).image (fun U ↦ extCloneSet r t AI.1 ∪ U))) * 2 ^ t
        ≤ (∑ AI ∈ (insert ∅ ℱ) ×ˢ ℐ,
            #((classMultiUnion V r t AI.2).image (fun U ↦ extCloneSet r t AI.1 ∪ U))) * 2 ^ t :=
          Nat.mul_le_mul_right _ card_biUnion_le
    _ = ∑ AI ∈ (insert ∅ ℱ) ×ˢ ℐ,
          #((classMultiUnion V r t AI.2).image (fun U ↦ extCloneSet r t AI.1 ∪ U)) * 2 ^ t :=
          sum_mul _ _ _
    _ ≤ ∑ _AI ∈ (insert ∅ ℱ) ×ˢ ℐ, principalClassSize (Fintype.card V) r t := by
          refine sum_le_sum fun AI hAI ↦ ?_
          have hI₂ : 2 ≤ #AI.2 := (mem_filter.mp (mem_product.mp hAI).2).2
          have ht_le : t ≤ (#AI.2 - 1) * t := by
            simpa using Nat.mul_le_mul_right t (by omega : 1 ≤ #AI.2 - 1)
          calc
            #((classMultiUnion V r t AI.2).image (fun U ↦ extCloneSet r t AI.1 ∪ U)) * 2 ^ t
                ≤ #(classMultiUnion V r t AI.2) * 2 ^ t := Nat.mul_le_mul_right _ card_image_le
            _ ≤ #(classMultiUnion V r t AI.2) * 2 ^ ((#AI.2 - 1) * t) :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) ht_le)
            _ = principalClassSize (Fintype.card V) r t :=
                card_classMultiUnion_mul_two_pow (card_pos.mp (by omega))
    _ = (#(insert ∅ ℱ) * #ℐ) * principalClassSize (Fintype.card V) r t := by
          rw [sum_const, smul_eq_mul, card_product]
    _ ≤ ((#ℱ + 1) * 2 ^ r) * principalClassSize (Fintype.card V) r t :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul hins_le hℐ_le)

/-- Real-valued upper bound `#ℋ_{≥ 2} ≤ (#ℱ + 1) * 2 ^ r * L * 2 ^ (-t)`. -/
theorem card_multiClassOldFamily_real_le (r t : ℕ) (ℱ : Finset (Finset V)) :
    (#(multiClassOldFamily r t ℱ) : ℝ) ≤
      ((#ℱ : ℝ) + 1) * (2 : ℝ) ^ r * (principalClassSize (Fintype.card V) r t : ℝ) *
        (2 : ℝ) ^ (-(t : ℤ)) := by
  rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ t)]
  exact_mod_cast card_multiClassOldFamily_mul_two_pow_le r t ℱ

end MultiClassOld

/-! ### 6. Negligibility of the non-principal remainder -/

section RemainderSmall

/-- The multiplicity parameter `t = n + r + 3` making all non-principal outputs negligible relative
to one principal class of size `L`. -/
def rareParamT (n r : ℕ) : ℕ := n + r + 3

/-- Definitional unfolding of `rareParamT`. -/
theorem rareParamT_def (n r : ℕ) : rareParamT n r = n + r + 3 := rfl

section CoverAndRawBound

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Exhaustive cover of the non-principal sets: for an empty-free union-closed family `ℱ`, every
member of `completedExtension r t ℱ \ principalUnion V r t` belongs to `extCloneFamily r t ℱ`,
`oneClassOldFamily r t ℱ`, or `multiClassOldFamily r t ℱ`. -/
theorem completedExtension_sdiff_principalUnion_subset {r t : ℕ} {ℱ : Finset (Finset V)}
    (hempty : ∅ ∉ ℱ) (huc : SupClosed (ℱ : Set (Finset V))) :
    completedExtension r t ℱ \ principalUnion V r t ⊆
      extCloneFamily r t ℱ ∪ oneClassOldFamily r t ℱ ∪ multiClassOldFamily r t ℱ := by
  intro S hS
  obtain ⟨hS_mem, hS_notP⟩ := mem_sdiff.mp hS
  obtain ⟨A, hA, I, hne, P, hP, rfl⟩ :=
    (mem_completedExtension_iff_normalForm hempty huc).mp hS_mem
  by_cases hI0 : #I = 0
  · rw [card_eq_zero] at hI0; subst hI0
    have hAℱ : A ∈ ℱ := (mem_insert.mp hA).resolve_left fun h0 ↦ hne ⟨h0, rfl⟩
    rw [biUnion_empty, union_empty]
    exact mem_union_left _ (mem_union_left _ (extCloneSet_mem_extCloneFamily hAℱ))
  · by_cases hI1 : #I = 1
    · obtain ⟨j, rfl⟩ := card_eq_one.mp hI1
      have hPj : P j ∈ principalClass V r t j := hP j (mem_singleton_self j)
      rw [singleton_biUnion] at hS_notP ⊢
      by_cases hA0 : A = ∅
      · subst hA0; rw [extCloneSet_empty, empty_union] at hS_notP
        exact False.elim (hS_notP (mem_principalUnion.mpr ⟨j, hPj⟩))
      · have hAℱ : A ∈ ℱ := (mem_insert.mp hA).resolve_left hA0
        exact mem_union_left _ (mem_union_right _
          (mem_oneClassOldFamily_iff.mpr ⟨A, hAℱ, j, P j, hPj, rfl⟩))
    · exact mem_union_right _ (mem_multiClassOldFamily_iff.mpr ⟨A, hA, I, by omega, P, hP, rfl⟩)

/-- Natural-number raw remainder bound
`R * 2 ^ t ≤ #ℱ * 2 ^ t + (r * #ℱ + (#ℱ + 1) * 2 ^ r) * L` for an empty-free union-closed family
`ℱ`. -/
theorem extensionRemainder_mul_two_pow_le_raw {r t : ℕ} {ℱ : Finset (Finset V)}
    (hempty : ∅ ∉ ℱ) (huc : SupClosed (ℱ : Set (Finset V))) :
    extensionRemainder r t ℱ * 2 ^ t ≤
      #ℱ * 2 ^ t + (r * #ℱ + (#ℱ + 1) * 2 ^ r) * principalClassSize (Fintype.card V) r t := by
  have hclone_le : #(extCloneFamily r t ℱ) ≤ #ℱ := by
    rw [extCloneFamily_def, blowupFamily_def]; exact card_image_le
  have hcov : extensionRemainder r t ℱ ≤
      #(extCloneFamily r t ℱ) + #(oneClassOldFamily r t ℱ) + #(multiClassOldFamily r t ℱ) := by
    rw [extensionRemainder_def]
    exact (card_le_card (completedExtension_sdiff_principalUnion_subset hempty huc)).trans
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have h1 := card_oneClassOldFamily_mul_two_pow_le hempty (r := r) (t := t)
  have h2 := card_multiClassOldFamily_mul_two_pow_le r t ℱ
  calc
    extensionRemainder r t ℱ * 2 ^ t
        ≤ (#(extCloneFamily r t ℱ) + #(oneClassOldFamily r t ℱ) +
            #(multiClassOldFamily r t ℱ)) * 2 ^ t := Nat.mul_le_mul_right _ hcov
    _ = #(extCloneFamily r t ℱ) * 2 ^ t + #(oneClassOldFamily r t ℱ) * 2 ^ t +
          #(multiClassOldFamily r t ℱ) * 2 ^ t := by ring
    _ ≤ #ℱ * 2 ^ t + r * #ℱ * principalClassSize (Fintype.card V) r t +
          (#ℱ + 1) * 2 ^ r * principalClassSize (Fintype.card V) r t :=
        Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ hclone_le) h1) h2
    _ = #ℱ * 2 ^ t +
          (r * #ℱ + (#ℱ + 1) * 2 ^ r) * principalClassSize (Fintype.card V) r t := by ring

/-- Real-valued raw remainder bound `R ≤ #ℱ + (r * #ℱ + (#ℱ + 1) * 2 ^ r) * L * 2 ^ (-t)` for an
empty-free union-closed family `ℱ`. -/
theorem extensionRemainder_real_le_raw {r t : ℕ} {ℱ : Finset (Finset V)} (hempty : ∅ ∉ ℱ)
    (huc : SupClosed (ℱ : Set (Finset V))) :
    (extensionRemainder r t ℱ : ℝ) ≤
      (#ℱ : ℝ) + ((r : ℝ) * (#ℱ : ℝ) + ((#ℱ : ℝ) + 1) * (2 : ℝ) ^ r) *
        (principalClassSize (Fintype.card V) r t : ℝ) * (2 : ℝ) ^ (-(t : ℤ)) := by
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
  rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, ← mul_le_mul_iff_left₀ hpow_pos, add_mul,
    div_mul_cancel₀ _ hpow_pos.ne']
  exact_mod_cast extensionRemainder_mul_two_pow_le_raw hempty huc

/-- At `t = rareParamT (Fintype.card V) r = |V| + r + 3` and `2 ≤ r`, four times the non-principal
remainder count is at most `principalClassSize (Fintype.card V) r t`. -/
theorem four_mul_extensionRemainder_le {r : ℕ} {ℱ : Finset (Finset V)} (hr : 2 ≤ r)
    (hempty : ∅ ∉ ℱ) (huc : SupClosed (ℱ : Set (Finset V))) :
    4 * extensionRemainder r (rareParamT (Fintype.card V) r) ℱ ≤
      principalClassSize (Fintype.card V) r (rareParamT (Fintype.card V) r) := by
  let n := Fintype.card V; let t := rareParamT n r; let M := #ℱ; let L := principalClassSize n r t
  have hℱ_sub : ℱ ⊆ (univ : Finset V).powerset.erase ∅ := fun A hA ↦
    mem_erase.mpr ⟨fun h0 ↦ hempty (h0 ▸ hA), mem_powerset.mpr (subset_univ A)⟩
  have hM_le : M + 1 ≤ 2 ^ n := by
    have hle := card_le_card hℱ_sub
    rw [card_erase_of_mem (empty_mem_powerset univ), card_powerset, card_univ] at hle
    have h1 : 1 ≤ 2 ^ Fintype.card V := Nat.one_le_two_pow
    dsimp only [M, n]; omega
  have h2t_le_L : 2 ^ t ≤ L := by
    dsimp only [L]; rw [principalClassSize_def, principalAuxSize_def]
    have h1 : 1 * (1 * t) ≤ (r - 1) * ((n + 1) * t) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right t (by omega))
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hr1 : r + 1 ≤ 2 ^ r := Nat.succ_le_of_lt r.lt_two_pow_self
  have hRL : extensionRemainder r t ℱ * 2 ^ t ≤ ((r + 1) * M + (M + 1) * 2 ^ r) * L :=
    calc
      extensionRemainder r t ℱ * 2 ^ t
          ≤ M * 2 ^ t + (r * M + (M + 1) * 2 ^ r) * L :=
            extensionRemainder_mul_two_pow_le_raw hempty huc
      _ ≤ M * L + (r * M + (M + 1) * 2 ^ r) * L :=
            Nat.add_le_add_right (Nat.mul_le_mul_left M h2t_le_L) _
      _ = ((r + 1) * M + (M + 1) * 2 ^ r) * L := by ring
  have hcoeff : 4 * ((r + 1) * M + (M + 1) * 2 ^ r) ≤ 2 ^ t :=
    calc
      4 * ((r + 1) * M + (M + 1) * 2 ^ r)
          ≤ 4 * (2 ^ r * M + (M + 1) * 2 ^ r) :=
            Nat.mul_le_mul_left 4 (Nat.add_le_add_right (Nat.mul_le_mul_right M hr1) _)
      _ = 4 * ((2 * M + 1) * 2 ^ r) := by ring
      _ ≤ 4 * ((2 * M + 2) * 2 ^ r) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ (by omega))
      _ = 4 * (2 * (M + 1) * 2 ^ r) := by ring
      _ ≤ 4 * (2 * 2 ^ n * 2 ^ r) :=
            Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hM_le))
      _ = 2 ^ 2 * (2 ^ 1 * 2 ^ n * 2 ^ r) := by norm_num
      _ = 2 ^ (n + r + 3) := by rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
      _ = 2 ^ t := by dsimp only [t]; rw [rareParamT_def]
  have hmul : (4 * extensionRemainder r t ℱ) * 2 ^ t ≤ L * 2 ^ t :=
    calc
      (4 * extensionRemainder r t ℱ) * 2 ^ t = 4 * (extensionRemainder r t ℱ * 2 ^ t) := by ring
      _ ≤ 4 * (((r + 1) * M + (M + 1) * 2 ^ r) * L) := Nat.mul_le_mul_left 4 hRL
      _ = (4 * ((r + 1) * M + (M + 1) * 2 ^ r)) * L := by ring
      _ ≤ 2 ^ t * L := Nat.mul_le_mul_right L hcoeff
      _ = L * 2 ^ t := mul_comm _ _
  exact Nat.le_of_mul_le_mul_right hmul (by positivity)

/-- Natural-number division form of `four_mul_extensionRemainder_le`: at `t = |V| + r + 3` and
`2 ≤ r`, `extensionRemainder r t ℱ ≤ L / 4`. -/
theorem extensionRemainder_le_div_four {r : ℕ} {ℱ : Finset (Finset V)} (hr : 2 ≤ r)
    (hempty : ∅ ∉ ℱ) (huc : SupClosed (ℱ : Set (Finset V))) :
    extensionRemainder r (rareParamT (Fintype.card V) r) ℱ ≤
      principalClassSize (Fintype.card V) r (rareParamT (Fintype.card V) r) / 4 := by
  have h4 := four_mul_extensionRemainder_le hr hempty huc; omega

/-- Real-valued form of `four_mul_extensionRemainder_le`: at `t = |V| + r + 3` and `2 ≤ r`,
`(extensionRemainder r t ℱ : ℝ) ≤ L / 4`. -/
theorem extensionRemainder_real_le {r : ℕ} {ℱ : Finset (Finset V)} (hr : 2 ≤ r)
    (hempty : ∅ ∉ ℱ) (huc : SupClosed (ℱ : Set (Finset V))) :
    (extensionRemainder r (rareParamT (Fintype.card V) r) ℱ : ℝ) ≤
      (principalClassSize (Fintype.card V) r (rareParamT (Fintype.card V) r) : ℝ) / 4 := by
  have h4 : (4 : ℝ) * (extensionRemainder r (rareParamT (Fintype.card V) r) ℱ : ℝ) ≤
      (principalClassSize (Fintype.card V) r (rareParamT (Fintype.card V) r) : ℝ) := by
    exact_mod_cast four_mul_extensionRemainder_le hr hempty huc
  linarith

end CoverAndRawBound

end RemainderSmall

/-! ### 7. Rare-coordinate extension and ground-set size formula -/

section RareExtension

/-- The ambient ground type `ExtGround V r (rareParamT (Fintype.card V) r)` for one rare-coordinate
extension step at multiplicity `t = |V| + r + 3`. -/
abbrev RareExtGround (V : Type*) [Fintype V] (r : ℕ) : Type _ :=
  ExtGround V r (rareParamT (Fintype.card V) r)

/-- The inherited coordinate set `Y` inside `RareExtGround V r`. -/
def rareInheritedSet (V : Type*) [Fintype V] (r : ℕ) : Finset (RareExtGround V r) :=
  inheritedSet V r (rareParamT (Fintype.card V) r)

/-- Definitional unfolding of `rareInheritedSet`. -/
theorem rareInheritedSet_def (V : Type*) [Fintype V] (r : ℕ) :
    rareInheritedSet V r = inheritedSet V r (rareParamT (Fintype.card V) r) := rfl

/-- The newly introduced auxiliary coordinate set `X` inside `RareExtGround V r`. -/
def rareAuxSet (V : Type*) [Fintype V] (r : ℕ) : Finset (RareExtGround V r) :=
  auxSet V r (rareParamT (Fintype.card V) r)

/-- Definitional unfolding of `rareAuxSet`. -/
theorem rareAuxSet_def (V : Type*) [Fintype V] (r : ℕ) :
    rareAuxSet V r = auxSet V r (rareParamT (Fintype.card V) r) := rfl

/-- The clone block `E_v` of all `r * (|V| + r + 3)` copies of `v : V` inside
`RareExtGround V r`. -/
def rareCloneBlock (V : Type*) [Fintype V] (r : ℕ) (v : V) : Finset (RareExtGround V r) :=
  extCloneBlock V r (rareParamT (Fintype.card V) r) v

/-- Definitional unfolding of `rareCloneBlock`. -/
theorem rareCloneBlock_def (V : Type*) [Fintype V] (r : ℕ) (v : V) :
    rareCloneBlock V r v = extCloneBlock V r (rareParamT (Fintype.card V) r) v := rfl

/-- The set cloning map `E(A)` into `RareExtGround V r`. -/
def rareCloneSet {V : Type*} [Fintype V] [DecidableEq V] (r : ℕ) (A : Finset V) :
    Finset (RareExtGround V r) :=
  extCloneSet r (rareParamT (Fintype.card V) r) A

/-- Definitional unfolding of `rareCloneSet`. -/
theorem rareCloneSet_def {V : Type*} [Fintype V] [DecidableEq V] (r : ℕ) (A : Finset V) :
    rareCloneSet r A = extCloneSet r (rareParamT (Fintype.card V) r) A := rfl

/-- The family cloning map `E(ℋ)` into `RareExtGround V r`. -/
def rareCloneFamily {V : Type*} [Fintype V] [DecidableEq V] (r : ℕ) (ℋ : Finset (Finset V)) :
    Finset (Finset (RareExtGround V r)) :=
  extCloneFamily r (rareParamT (Fintype.card V) r) ℋ

/-- Definitional unfolding of `rareCloneFamily`. -/
theorem rareCloneFamily_def {V : Type*} [Fintype V] [DecidableEq V] (r : ℕ)
    (ℋ : Finset (Finset V)) :
    rareCloneFamily r ℋ = extCloneFamily r (rareParamT (Fintype.card V) r) ℋ := rfl

/-- The completed rare-coordinate extension family `𝒢` on `RareExtGround V r` at multiplicity
`t = |V| + r + 3`. -/
def rareExtension {V : Type*} [Fintype V] [DecidableEq V] (r : ℕ) (ℱ : Finset (Finset V)) :
    Finset (Finset (RareExtGround V r)) :=
  completedExtension r (rareParamT (Fintype.card V) r) ℱ

/-- Definitional unfolding of `rareExtension`. -/
theorem rareExtension_def {V : Type*} [Fintype V] [DecidableEq V] (r : ℕ)
    (ℱ : Finset (Finset V)) :
    rareExtension r ℱ = completedExtension r (rareParamT (Fintype.card V) r) ℱ := rfl

@[simp, grind =]
theorem mem_rareInheritedSet {V : Type*} [Fintype V] {r : ℕ} {z : RareExtGround V r} :
    z ∈ rareInheritedSet V r ↔ ∃ y, Sum.inl y = z := by rw [rareInheritedSet_def, mem_inheritedSet]

@[simp, grind =]
theorem mem_rareAuxSet {V : Type*} [Fintype V] {r : ℕ} {z : RareExtGround V r} :
    z ∈ rareAuxSet V r ↔ ∃ x, Sum.inr x = z := by rw [rareAuxSet_def, mem_auxSet]

@[simp, grind =]
theorem mem_rareCloneBlock {V : Type*} [Fintype V] {r : ℕ} {v : V} {z : RareExtGround V r} :
    z ∈ rareCloneBlock V r v ↔ ∃ y, y.1 = v ∧ Sum.inl y = z := by
  rw [rareCloneBlock_def, mem_extCloneBlock]

@[simp, grind =]
theorem mem_rareCloneSet {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} {A : Finset V}
    {z : RareExtGround V r} :
    z ∈ rareCloneSet r A ↔ ∃ y, y.1 ∈ A ∧ Sum.inl y = z := by rw [rareCloneSet_def, mem_extCloneSet]

/-- `rareCloneSet r` agrees with `blowupSet (rareCloneBlock V r)`. -/
theorem rareCloneSet_eq_blowupSet {V : Type*} [Fintype V] [DecidableEq V] (r : ℕ) (A : Finset V) :
    rareCloneSet r A = blowupSet (rareCloneBlock V r) A := by
  rw [rareCloneSet_def, extCloneSet_def, funext (rareCloneBlock_def V r)]

/-- `rareCloneFamily r` agrees with `blowupFamily (rareCloneBlock V r)`. -/
theorem rareCloneFamily_eq_blowupFamily {V : Type*} [Fintype V] [DecidableEq V] (r : ℕ)
    (ℋ : Finset (Finset V)) :
    rareCloneFamily r ℋ = blowupFamily (rareCloneBlock V r) ℋ := by
  rw [rareCloneFamily_def, extCloneFamily_def, funext (rareCloneBlock_def V r)]

/-- The inherited set `rareInheritedSet V r` and auxiliary set `rareAuxSet V r` are disjoint. -/
theorem disjoint_rareInheritedSet_rareAuxSet (V : Type*) [Fintype V] (r : ℕ) :
    Disjoint (rareInheritedSet V r) (rareAuxSet V r) := by
  rw [rareInheritedSet_def, rareAuxSet_def]; exact disjoint_inheritedSet_auxSet V r _

/-- The inherited set `rareInheritedSet V r` and auxiliary set `rareAuxSet V r` cover all of
`RareExtGround V r`. -/
theorem rareInheritedSet_union_rareAuxSet (V : Type*) [Fintype V] [DecidableEq V] (r : ℕ) :
    rareInheritedSet V r ∪ rareAuxSet V r = univ := by
  rw [rareInheritedSet_def, rareAuxSet_def]; exact inheritedSet_union_auxSet V r _

/-- For `2 ≤ r`, the single-coordinate clone blocks `rareCloneBlock V r` form a coordinate blow-up
onto `rareInheritedSet V r`. -/
theorem isCoordBlowup_rareCloneBlock {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (hr : 2 ≤ r) :
    IsCoordBlowup (rareCloneBlock V r) (rareInheritedSet V r) := by
  rw [funext (rareCloneBlock_def V r), rareInheritedSet_def]
  exact isCoordBlowup_extCloneBlock hr (by rw [rareParamT_def]; omega)

/-- Exact ground-set size formula `|RareExtGround V r| = r * (2 * |V| + 1) * (|V| + r + 3)` for one
rare-coordinate extension step. -/
theorem card_rareExtGround (V : Type*) [Fintype V] (r : ℕ) :
    Fintype.card (RareExtGround V r) =
      r * (2 * Fintype.card V + 1) * (Fintype.card V + r + 3) := by
  rw [card_extGround, principalAuxSize_def, rareParamT_def]; ring

/-- Whenever `ℱ` is nonempty, `rareExtension r ℱ` is nonempty. -/
theorem rareExtension_nonempty {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    {ℱ : Finset (Finset V)} (hℱne : ℱ.Nonempty) :
    (rareExtension r ℱ).Nonempty := by
  rw [rareExtension_def]; exact completedExtension_nonempty_of_nonempty hℱne

/-- For `2 ≤ r` and an empty-free family `ℱ`, `rareExtension r ℱ` is empty-free. -/
theorem empty_notMem_rareExtension {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    {ℱ : Finset (Finset V)} (hr : 2 ≤ r) (hempty : ∅ ∉ ℱ) :
    ∅ ∉ rareExtension r ℱ := by
  rw [rareExtension_def]
  exact empty_notMem_completedExtension hr (by rw [rareParamT_def]; omega) hempty

/-- The rare-coordinate extension `rareExtension r ℱ` is closed under binary unions. -/
theorem supClosed_rareExtension {V : Type*} [Fintype V] [DecidableEq V] (r : ℕ)
    (ℱ : Finset (Finset V)) :
    SupClosed (rareExtension r ℱ : Set (Finset (RareExtGround V r))) := by
  rw [rareExtension_def]; exact supClosed_completedExtension r _ ℱ

/-- The cloned family `rareCloneFamily r ℱ` is contained in `rareExtension r ℱ`. -/
theorem rareCloneFamily_subset_rareExtension {V : Type*} [Fintype V] [DecidableEq V] (r : ℕ)
    (ℱ : Finset (Finset V)) :
    rareCloneFamily r ℱ ⊆ rareExtension r ℱ := by
  rw [rareCloneFamily_def, rareExtension_def]; exact extCloneFamily_subset_completedExtension r _ ℱ

/-- Rare-coordinate frequency bound: for `2 ≤ r` and any empty-free union-closed family `ℱ`, every
inherited coordinate `y ∈ rareInheritedSet V r` has normalized frequency at most `1 / r` in
`rareExtension r ℱ`. -/
theorem coordFreq_rareExtension_le {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    {ℱ : Finset (Finset V)} (hr : 2 ≤ r) (hempty : ∅ ∉ ℱ)
    (huc : SupClosed (ℱ : Set (Finset V))) {y : RareExtGround V r}
    (hy : y ∈ rareInheritedSet V r) :
    coordFreq (rareExtension r ℱ) y ≤ 1 / (r : ℝ) := by
  let n := Fintype.card V; let t := rareParamT n r; let s := principalAuxSize n t
  let L := principalClassSize n r t; let 𝒢 := completedExtension r t ℱ
  let prinU := principalUnion V r t
  have hy_inh : y ∈ inheritedSet V r t := by rwa [rareInheritedSet_def] at hy
  obtain ⟨y₀, rfl⟩ := mem_inheritedSet.mp hy_inh
  have hn_pos : 1 ≤ n := Fintype.card_pos_iff.mpr ⟨y₀.1⟩
  have hnt_ge : 2 ≤ n * t :=
    (by norm_num : 2 ≤ 1 * 2).trans
      (Nat.mul_le_mul hn_pos (by dsimp only [t]; rw [rareParamT_def]; omega))
  have hslice_sub : coordSlice 𝒢 (Sum.inl y₀) ⊆ coordSlice prinU (Sum.inl y₀) ∪ (𝒢 \ prinU) := by
    intro S hS; obtain ⟨hS𝒢, hyS⟩ := mem_coordSlice.mp hS
    exact if hS𝒫 : S ∈ prinU then mem_union_left _ (mem_coordSlice.mpr ⟨hS𝒫, hyS⟩)
      else mem_union_right _ (mem_sdiff.mpr ⟨hS𝒢, hS𝒫⟩)
  have hslice_le : #(coordSlice 𝒢 (Sum.inl y₀)) ≤
      #(coordSlice prinU (Sum.inl y₀)) + extensionRemainder r t ℱ := by
    rw [extensionRemainder_def]; exact (card_le_card hslice_sub).trans (card_union_le _ _)
  have hnum4 : 4 * #(coordSlice 𝒢 (Sum.inl y₀)) ≤ 3 * L := by
    have hprin := two_mul_card_coordSlice_principalUnion hy_inh
    have hrem := four_mul_extensionRemainder_le hr hempty huc
    change 2 * #(coordSlice prinU (Sum.inl y₀)) = L at hprin
    change 4 * extensionRemainder r t ℱ ≤ L at hrem; omega
  have h4_le_pow : 4 ≤ 2 ^ (n * t) :=
    (by norm_num : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by omega) hnt_ge)
  have hL_eq : L = 2 ^ ((r - 1) * s) * 2 ^ (n * t) := by
    dsimp only [L]; rw [principalClassSize_def, pow_add]
  have h3L_le : 3 * L ≤ 4 * (L - 2 ^ ((r - 1) * s)) := by
    let A := 2 ^ ((r - 1) * s); let B := 2 ^ (n * t)
    calc
      3 * L = A * (3 * B) := by rw [hL_eq]; ring
      _ ≤ A * (4 * B - 4) := Nat.mul_le_mul_left A (by omega)
      _ = 4 * (A * B - A) := by rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]; ring_nf
      _ = 4 * (L - A) := by rw [hL_eq]
  have hden4 : 3 * r * L ≤ 4 * #𝒢 :=
    calc
      3 * r * L = r * (3 * L) := by ring
      _ ≤ r * (4 * (L - 2 ^ ((r - 1) * s))) := Nat.mul_le_mul_left r h3L_le
      _ = 4 * (r * (L - 2 ^ ((r - 1) * s))) := by ring
      _ ≤ 4 * #𝒢 := Nat.mul_le_mul_left 4 (card_completedExtension_ge_nat r t ℱ)
  have h𝒢_pos : 0 < #𝒢 := by
    have hpos : 0 < 3 * r * L := Nat.mul_pos (Nat.mul_pos (by omega) (by omega))
      (principalClassSize_pos n r t)
    omega
  have hmul_nat : #(coordSlice 𝒢 (Sum.inl y₀)) * r ≤ #𝒢 := by
    have h1 := Nat.mul_le_mul_left r hnum4
    have h2 : r * (3 * L) = 3 * r * L := by ring
    have h3 : 4 * (#(coordSlice 𝒢 (Sum.inl y₀)) * r) =
        r * (4 * #(coordSlice 𝒢 (Sum.inl y₀))) := by ring
    omega
  rw [rareExtension_def, coordFreq_def,
    div_le_div_iff₀ (Nat.cast_pos.mpr h𝒢_pos) (by positivity : (0 : ℝ) < (r : ℝ)), one_mul]
  exact_mod_cast hmul_nat

/-- Existential packaging of the rare-coordinate extension: for every nonempty, empty-free,
union-closed family `ℱ` on a finite ground type `V` and every integer `2 ≤ r`, there exist a finite
type `W` in the same universe, a partition `W = Y ⊔ X`, a coordinate blow-up `B : V → Finset W` onto
`Y`, and a nonempty, empty-free, union-closed family `𝒢` on `W` containing `blowupFamily B ℱ` such
that every `y ∈ Y` has normalized frequency at most `1 / r` in `𝒢`. -/
theorem exists_rareCoord_extension.{u} {V : Type u} [Fintype V] [DecidableEq V]
    {ℱ : Finset (Finset V)} (hℱne : ℱ.Nonempty) (hempty : ∅ ∉ ℱ)
    (huc : SupClosed (ℱ : Set (Finset V))) {r : ℕ} (hr : 2 ≤ r) :
    ∃ (W : Type u) (_ : Fintype W) (_ : DecidableEq W)
      (Y X : Finset W) (B : V → Finset W) (𝒢 : Finset (Finset W)),
      Disjoint Y X ∧ Y ∪ X = Finset.univ ∧ IsCoordBlowup B Y ∧
        𝒢.Nonempty ∧ ∅ ∉ 𝒢 ∧ SupClosed (𝒢 : Set (Finset W)) ∧
        blowupFamily B ℱ ⊆ 𝒢 ∧ ∀ y ∈ Y, coordFreq 𝒢 y ≤ 1 / (r : ℝ) :=
  ⟨RareExtGround V r, inferInstance, inferInstance,
    rareInheritedSet V r, rareAuxSet V r, rareCloneBlock V r, rareExtension r ℱ,
    disjoint_rareInheritedSet_rareAuxSet V r, rareInheritedSet_union_rareAuxSet V r,
    isCoordBlowup_rareCloneBlock hr, rareExtension_nonempty hℱne,
    empty_notMem_rareExtension hr hempty, supClosed_rareExtension r ℱ,
    by rw [← rareCloneFamily_eq_blowupFamily]; exact rareCloneFamily_subset_rareExtension r ℱ,
    fun _ hy ↦ coordFreq_rareExtension_le hr hempty huc hy⟩

end RareExtension

end Papers.arxiv_2609_25101
