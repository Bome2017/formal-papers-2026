module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jim de Groot, João Marcos, Rodrigo
   Stefanes, "Intuitionistic K is a Bisimulation-Invariant Fragment of Intuitionistic
   First-Order Logic", arXiv:2606.31879 (arXiv:2606.31879v1),
   https://arxiv.org/abs/2606.31879v1, DOI: https://doi.org/10.4204/EPTCS.447.26. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Filter.BoundedUltralimit

/-!
# Countably Incomplete Ultrafilters and Antitone Stage Selectors

This module provides the countably incomplete ultrafilter machinery and greatest-stage selector
along antitone chains of sets with empty countable intersection used in Section 6
(`\label{sec:saturation}`, `AiML.tex:1104-1243`) of Jim de Groot, João Marcos, and Rodrigo
Stefanes, *"Intuitionistic K is a Bisimulation-Invariant Fragment of Intuitionistic First-Order
Logic"* (`arXiv:2606.31879v1`, EPTCS 447, 2026, pp. 464–483), reusing `Ultrafilter.IsFree`,
`Ultrafilter.isFree_hyperfilter`, and `Ultrafilter.isFree_iff_compl_mem_of_finite` from
`PaperLib.Order.Filter.BoundedUltralimit`.

## Main declarations

- `Papers.arxiv_2606_31879.exists_greatest_mem_of_antitone_iInter_eq_empty`,
  `Papers.arxiv_2606_31879.maxStageOfAntitone`,
  `Papers.arxiv_2606_31879.mem_maxStageOfAntitone`,
  `Papers.arxiv_2606_31879.le_maxStageOfAntitone_of_mem`,
  `Papers.arxiv_2606_31879.notMem_succ_maxStageOfAntitone`
- `Papers.arxiv_2606_31879.IsCountablyIncomplete`,
  `Papers.arxiv_2606_31879.isCountablyIncomplete_iff_exists_antitone_iInter_eq_empty`,
  `Papers.arxiv_2606_31879.IsCountablyIncomplete.exists_antitone_iInter_eq_empty_subset`,
  `Papers.arxiv_2606_31879.IsCountablyIncomplete.isFree`,
  `Papers.arxiv_2606_31879.isCountablyIncomplete_of_isFree_of_countable`,
  `Papers.arxiv_2606_31879.isCountablyIncomplete_iff_isFree_of_countable`,
  `Papers.arxiv_2606_31879.isCountablyIncomplete_hyperfilter_nat`,
  `Papers.arxiv_2606_31879.not_isCountablyIncomplete_pure`

## Source correspondence

- `AiML.tex` (`arXiv:2606.31879v1`):
  - Countably incomplete ultrafilters (`AiML.tex:1104-1106`): `IsCountablyIncomplete`,
    `isCountablyIncomplete_iff_exists_antitone_iInter_eq_empty`,
    `IsCountablyIncomplete.exists_antitone_iInter_eq_empty`,
    `IsCountablyIncomplete.exists_antitone_iInter_eq_empty_subset`,
    `isCountablyIncomplete_hyperfilter_nat`, `not_isCountablyIncomplete_pure`.
  - Greatest stage along a descending chain (`AiML.tex:1143-1162`):
    `exists_greatest_mem_of_antitone_iInter_eq_empty`, `maxStageOfAntitone`,
    `mem_maxStageOfAntitone`, `le_maxStageOfAntitone_of_mem`, `notMem_succ_maxStageOfAntitone`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_31879

universe u

/-! ### Greatest-Stage Selector Along Antitone Chains -/

section AntitoneMaxStage

/-- Along an antitone sequence `X : ℕ → Set I` starting at `X 0 = Set.univ` with empty countable
intersection, every element `i : I` belongs to a greatest stage `X n`. -/
theorem exists_greatest_mem_of_antitone_iInter_eq_empty {I : Type u} {X : ℕ → Set I}
    (hX0 : X 0 = Set.univ) (hanti : Antitone X) (hempty : (⋂ n : ℕ, X n) = ∅) (i : I) :
    ∃ n : ℕ, i ∈ X n ∧ ∀ m : ℕ, i ∈ X m → m ≤ n := by
  classical
  have hex : ∃ k : ℕ, i ∉ X k := by
    by_contra hall
    push Not at hall
    have hmem : i ∈ ⋂ k : ℕ, X k := Set.mem_iInter.mpr hall
    rw [hempty] at hmem
    exact hmem
  let k := Nat.find hex
  have hk_notMem : i ∉ X k := Nat.find_spec hex
  have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦
    hk_notMem (hk0 ▸ hX0 ▸ Set.mem_univ i)
  refine ⟨k - 1, ?_, fun m hm ↦ ?_⟩
  · exact not_not.mp (Nat.find_min hex (Nat.sub_one_lt_of_lt hk_pos))
  · by_contra hlt
    exact hk_notMem (hanti (Nat.le_of_pred_lt (lt_of_not_ge hlt)) hm)

/-- Given an antitone sequence `X : ℕ → Set I` with `X 0 = Set.univ` and `(⋂ n, X n) = ∅`,
`maxStageOfAntitone X hX0 hanti hempty i` is the greatest natural number `n` with `i ∈ X n`. -/
noncomputable def maxStageOfAntitone {I : Type u} (X : ℕ → Set I)
    (hX0 : X 0 = Set.univ) (hanti : Antitone X) (hempty : (⋂ n : ℕ, X n) = ∅) (i : I) : ℕ :=
  Classical.choose (exists_greatest_mem_of_antitone_iInter_eq_empty hX0 hanti hempty i)

/-- Definitional unfolding of `maxStageOfAntitone`. -/
theorem maxStageOfAntitone_def {I : Type u} (X : ℕ → Set I)
    (hX0 : X 0 = Set.univ) (hanti : Antitone X) (hempty : (⋂ n : ℕ, X n) = ∅) (i : I) :
    maxStageOfAntitone X hX0 hanti hempty i =
      Classical.choose (exists_greatest_mem_of_antitone_iInter_eq_empty hX0 hanti hempty i) := by
  rfl

/-- Every `i : I` belongs to `X` at its greatest stage
`maxStageOfAntitone X hX0 hanti hempty i`. -/
theorem mem_maxStageOfAntitone {I : Type u} {X : ℕ → Set I}
    (hX0 : X 0 = Set.univ) (hanti : Antitone X) (hempty : (⋂ n : ℕ, X n) = ∅) (i : I) :
    i ∈ X (maxStageOfAntitone X hX0 hanti hempty i) :=
  (Classical.choose_spec (exists_greatest_mem_of_antitone_iInter_eq_empty hX0 hanti hempty i)).1

/-- Any stage `m : ℕ` containing `i` is bounded above by
`maxStageOfAntitone X hX0 hanti hempty i`. -/
theorem le_maxStageOfAntitone_of_mem {I : Type u} {X : ℕ → Set I}
    (hX0 : X 0 = Set.univ) (hanti : Antitone X) (hempty : (⋂ n : ℕ, X n) = ∅)
    {i : I} {m : ℕ} (him : i ∈ X m) :
    m ≤ maxStageOfAntitone X hX0 hanti hempty i :=
  (Classical.choose_spec
    (exists_greatest_mem_of_antitone_iInter_eq_empty hX0 hanti hempty i)).2 m him

/-- Membership `i ∈ X m` holds if and only if `m ≤ maxStageOfAntitone X hX0 hanti hempty i`. -/
theorem mem_iff_le_maxStageOfAntitone {I : Type u} {X : ℕ → Set I}
    (hX0 : X 0 = Set.univ) (hanti : Antitone X) (hempty : (⋂ n : ℕ, X n) = ∅)
    {i : I} {m : ℕ} :
    i ∈ X m ↔ m ≤ maxStageOfAntitone X hX0 hanti hempty i :=
  ⟨le_maxStageOfAntitone_of_mem hX0 hanti hempty,
    fun hm ↦ hanti hm (mem_maxStageOfAntitone hX0 hanti hempty i)⟩

/-- No element `i : I` belongs to the stage strictly following
`maxStageOfAntitone X hX0 hanti hempty i`. -/
theorem notMem_succ_maxStageOfAntitone {I : Type u} {X : ℕ → Set I}
    (hX0 : X 0 = Set.univ) (hanti : Antitone X) (hempty : (⋂ n : ℕ, X n) = ∅) (i : I) :
    i ∉ X (maxStageOfAntitone X hX0 hanti hempty i + 1) :=
  fun him ↦ Nat.not_succ_le_self _ (le_maxStageOfAntitone_of_mem hX0 hanti hempty him)

end AntitoneMaxStage

/-! ### Countably Incomplete Ultrafilters -/

section CountablyIncompleteUltrafilters

/-- An ultrafilter `F` on `I` is *countably incomplete* (`AiML.tex:1104-1106`) if it is not closed
under countable intersections, i.e., there exists a sequence `S : ℕ → Set I` of sets in `F` whose
intersection `(⋂ n : ℕ, S n)` does not belong to `F`. -/
def IsCountablyIncomplete {I : Type u} (F : Ultrafilter I) : Prop :=
  ∃ S : ℕ → Set I, (∀ n : ℕ, S n ∈ F) ∧ (⋂ n : ℕ, S n) ∉ F

/-- Definitional equality characterizing `IsCountablyIncomplete`. -/
theorem isCountablyIncomplete_def {I : Type u} (F : Ultrafilter I) :
    IsCountablyIncomplete F =
      (∃ S : ℕ → Set I, (∀ n : ℕ, S n ∈ F) ∧ (⋂ n : ℕ, S n) ∉ F) := by
  rfl

/-- Logical equivalence unfolding `IsCountablyIncomplete`. -/
@[simp, grind =]
theorem isCountablyIncomplete_iff {I : Type u} {F : Ultrafilter I} :
    IsCountablyIncomplete F ↔ ∃ S : ℕ → Set I, (∀ n : ℕ, S n ∈ F) ∧ (⋂ n : ℕ, S n) ∉ F := by
  rfl

/-- An ultrafilter `F` on `I` is countably incomplete if and only if `F` contains an antitone
sequence `S : ℕ → Set I` with `S 0 = Set.univ` and `(⋂ n : ℕ, S n) = ∅`. -/
theorem isCountablyIncomplete_iff_exists_antitone_iInter_eq_empty
    {I : Type u} {F : Ultrafilter I} :
    IsCountablyIncomplete F ↔
      ∃ S : ℕ → Set I, S 0 = Set.univ ∧ Antitone S ∧ (∀ n : ℕ, S n ∈ F) ∧ (⋂ n : ℕ, S n) = ∅ := by
  rw [isCountablyIncomplete_iff]
  refine ⟨?_, fun ⟨S, _, _, hS_mem, hempty⟩ ↦ ⟨S, hS_mem, hempty ▸ F.empty_notMem⟩⟩
  rintro ⟨T, hT_mem, hT_notMem⟩
  have hcompl : (⋂ k : ℕ, T k)ᶜ ∈ F := F.compl_mem_iff_notMem.mpr hT_notMem
  let S : ℕ → Set I := fun n ↦ Nat.rec Set.univ (fun m acc ↦ acc ∩ (T m ∩ (⋂ k : ℕ, T k)ᶜ)) n
  refine ⟨S, rfl, antitone_nat_of_succ_le fun _ ↦ Set.inter_subset_left, ?_, ?_⟩
  · intro n
    induction n with
    | zero => exact Filter.univ_mem
    | succ n ih => exact Filter.inter_mem ih (Filter.inter_mem (hT_mem n) hcompl)
  · refine Set.eq_empty_iff_forall_notMem.mpr fun i hi ↦ ?_
    have hi1 : i ∈ S 1 := Set.mem_iInter.mp hi 1
    have hnot : i ∈ (⋂ k : ℕ, T k)ᶜ := hi1.2.2
    refine hnot (Set.mem_iInter.mpr fun k ↦ ?_)
    exact (Set.mem_iInter.mp hi (k + 1)).2.1

/-- Every countably incomplete ultrafilter `F` on `I` contains an antitone sequence `S : ℕ → Set I`
starting at `S 0 = Set.univ` with empty countable intersection. -/
theorem IsCountablyIncomplete.exists_antitone_iInter_eq_empty
    {I : Type u} {F : Ultrafilter I} (hF : IsCountablyIncomplete F) :
    ∃ S : ℕ → Set I, S 0 = Set.univ ∧ Antitone S ∧ (∀ n : ℕ, S n ∈ F) ∧ (⋂ n : ℕ, S n) = ∅ :=
  isCountablyIncomplete_iff_exists_antitone_iInter_eq_empty.mp hF

/-- Given a countably incomplete ultrafilter `F` on `I` and any sequence `T : ℕ → Set I` of sets in
`F`, there exists an antitone sequence `X : ℕ → Set I` in `F` starting at `X 0 = Set.univ` with
empty intersection such that `X (n + 1) ⊆ T n` for every `n : ℕ`. -/
theorem IsCountablyIncomplete.exists_antitone_iInter_eq_empty_subset
    {I : Type u} {F : Ultrafilter I} (hF : IsCountablyIncomplete F)
    {T : ℕ → Set I} (hT : ∀ n : ℕ, T n ∈ F) :
    ∃ X : ℕ → Set I, X 0 = Set.univ ∧ Antitone X ∧ (∀ n : ℕ, X n ∈ F) ∧
      (⋂ n : ℕ, X n) = ∅ ∧ ∀ n : ℕ, X (n + 1) ⊆ T n := by
  obtain ⟨S, hS0, _, hS_mem, hS_empty⟩ := hF.exists_antitone_iInter_eq_empty
  let X : ℕ → Set I := fun n ↦ Nat.rec Set.univ (fun m acc ↦ acc ∩ (S (m + 1) ∩ T m)) n
  refine ⟨X, rfl, antitone_nat_of_succ_le fun _ ↦ Set.inter_subset_left, ?_, ?_,
    fun _ ↦ Set.inter_subset_right.trans Set.inter_subset_right⟩
  · intro n
    induction n with
    | zero => exact Filter.univ_mem
    | succ n ih => exact Filter.inter_mem ih (Filter.inter_mem (hS_mem (n + 1)) (hT n))
  · refine Set.eq_empty_of_subset (Set.iInter_mono fun n ↦ ?_) hS_empty
    cases n with
    | zero => exact hS0.symm ▸ Set.subset_univ _
    | succ n => exact Set.inter_subset_right.trans Set.inter_subset_left

/-- No principal ultrafilter `pure a` on `I` is countably incomplete. -/
theorem not_isCountablyIncomplete_pure {I : Type u} (a : I) :
    ¬ IsCountablyIncomplete (pure a : Ultrafilter I) := by
  rw [isCountablyIncomplete_iff]
  rintro ⟨S, hS_mem, hS_notMem⟩
  exact hS_notMem (Ultrafilter.mem_pure.mpr (Set.mem_iInter.mpr fun n ↦
    Ultrafilter.mem_pure.mp (hS_mem n)))

/-- Every countably incomplete ultrafilter is free (non-principal). -/
theorem IsCountablyIncomplete.isFree {I : Type u} {F : Ultrafilter I}
    (hF : IsCountablyIncomplete F) : F.IsFree := by
  rcases F.le_cofinite_or_eq_pure with hcof | ⟨a, rfl⟩
  · exact (Ultrafilter.isFree_iff F).mpr hcof
  · exact False.elim (not_isCountablyIncomplete_pure a hF)

/-- On any countable type `I`, every free ultrafilter is countably incomplete. -/
theorem isCountablyIncomplete_of_isFree_of_countable {I : Type u} [Countable I]
    {F : Ultrafilter I} (hF : F.IsFree) : IsCountablyIncomplete F := by
  obtain ⟨f, hf⟩ := exists_injective_nat I
  rw [isCountablyIncomplete_iff]
  refine ⟨fun n ↦ (f ⁻¹' {n})ᶜ, fun n ↦ ?_, ?_⟩
  · exact (Ultrafilter.isFree_iff_compl_mem_of_finite F).mp hF _
      ((Set.subsingleton_singleton.preimage hf).finite)
  · have hempty : (⋂ n : ℕ, (f ⁻¹' {n})ᶜ) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun i hi ↦
        Set.mem_iInter.mp hi (f i) rfl
    exact hempty ▸ F.empty_notMem

/-- On any countable type `I`, an ultrafilter is countably incomplete if and only if it is free. -/
theorem isCountablyIncomplete_iff_isFree_of_countable {I : Type u} [Countable I]
    (F : Ultrafilter I) : IsCountablyIncomplete F ↔ F.IsFree :=
  ⟨IsCountablyIncomplete.isFree, isCountablyIncomplete_of_isFree_of_countable⟩

/-- Mathlib's `Filter.hyperfilter ℕ` is a countably incomplete ultrafilter on `ℕ`. -/
theorem isCountablyIncomplete_hyperfilter_nat :
    IsCountablyIncomplete (Filter.hyperfilter ℕ) :=
  isCountablyIncomplete_of_isFree_of_countable (Ultrafilter.isFree_hyperfilter ℕ)

end CountablyIncompleteUltrafilters

end Papers.arxiv_2606_31879
