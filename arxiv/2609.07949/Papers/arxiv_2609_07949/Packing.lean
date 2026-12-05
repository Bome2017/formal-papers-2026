module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elfarouk Harb, "Improved Integrality Gap
   for Multicommodity Flow on Trees", arXiv:2609.07949 (v1), https://arxiv.org/abs/2609.07949.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Partition.Finpartition
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card

/-!
# Greedy Pair-Merging Bin-Packing Lemma

This module formalizes the greedy pair-merging bin-packing algorithm and its capacity bound for
indivisible items of positive integer sizes at most `6`, proved under standard Lean axioms.

Given a finite collection of items `I` with sizes `1 ≤ sz i ≤ 6` and total size at most
`4 * u + 2` (`1 ≤ u`), starting from singleton bins and repeatedly merging any two bins whose
combined size is at most `6` terminates in at most `I.card` merge steps at a `Finpartition I`
into at most `u` nonempty bins of size at most `6` without splitting any item.

## Main declarations

- `Papers.arxiv_2609_07949.binSize`: total item size `∑ i ∈ B, sz i` of a bin `B`.
- `Papers.arxiv_2609_07949.singletonBinPartition`: initial discrete `Finpartition I` placing
  each item `i ∈ I` into its own singleton bin `{i}`.
- `Papers.arxiv_2609_07949.HasMergeablePair`: existence of two distinct bins in `P.parts`
  whose combined size is at most `6`.
- `Papers.arxiv_2609_07949.mergeBinPair`, `Papers.arxiv_2609_07949.IsValidMergeStep`:
  single pair-merge operation replacing two distinct bins `B₁, B₂` by `B₁ ∪ B₂`, reducing the
  number of nonempty bins by one while keeping every item and existing bin unsplit.
- `Papers.arxiv_2609_07949.greedyPackFinpartition`,
  `Papers.arxiv_2609_07949.exists_merge_chain_terminating`: iterative greedy pair-merging
  partition and explicit terminating merge chain of length `s ≤ I.card`.
- `Papers.arxiv_2609_07949.four_mul_card_sub_one_le_sum_of_not_hasMergeablePair`: lower bound
  `4 * P.parts.card - 1 ≤ ∑ i ∈ I, sz i` whenever `2 ≤ P.parts.card` and no two bins can be
  merged.
- `Papers.arxiv_2609_07949.lem_packing`,
  `Papers.arxiv_2609_07949.coarsenFinpartition`,
  `Papers.arxiv_2609_07949.exists_coarsening_finpartition_le_six`,
  `Papers.arxiv_2609_07949.not_lem_packing_four_mul_add_three`: main packing bound, block
  coarsening for pre-grouped path bins, and sharpness of the `4 * u + 2` threshold.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.07949v1`), Appendix A
`sec:packing` (`lem:packing`, lines 381--415), the merge-step termination count in
`sec:algorithm` (line 278), and the crossing-block packing applications in `sec:trees` (line 260)
and `sec:ten-colors` (lines 307--311).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_07949

/-! ### 1. Bin Sizes and Singleton Initial Partition -/

/-- Total size `∑ i ∈ B, sz i` of a finite bin `B` of items under item-size function `sz`. -/
def binSize {α : Type*} (sz : α → ℕ) (B : Finset α) : ℕ :=
  ∑ i ∈ B, sz i

theorem binSize_def {α : Type*} (sz : α → ℕ) :
    binSize sz = fun B : Finset α ↦ ∑ i ∈ B, sz i := by rfl

@[simp, grind =]
theorem binSize_apply {α : Type*} (sz : α → ℕ) (B : Finset α) :
    binSize sz B = ∑ i ∈ B, sz i := by rfl

theorem binSize_empty {α : Type*} (sz : α → ℕ) : binSize sz ∅ = 0 := by
  simp

theorem binSize_singleton {α : Type*} (sz : α → ℕ) (i : α) :
    binSize sz {i} = sz i := by
  simp

theorem binSize_union_disjoint {α : Type*} [DecidableEq α] (sz : α → ℕ) {B₁ B₂ : Finset α}
    (hdj : Disjoint B₁ B₂) :
    binSize sz (B₁ ∪ B₂) = binSize sz B₁ + binSize sz B₂ := by
  rw [binSize_apply, binSize_apply, binSize_apply, Finset.sum_union hdj]

theorem sum_parts_binSize {α : Type*} [DecidableEq α] {I : Finset α} (sz : α → ℕ)
    (P : Finpartition I) :
    ∑ B ∈ P.parts, binSize sz B = ∑ i ∈ I, sz i := by
  conv_rhs => rw [← P.biUnion_parts]
  rw [Finset.sum_biUnion P.supIndep.pairwiseDisjoint]
  rfl

theorem one_le_binSize_of_mem_parts {α : Type*} [DecidableEq α] {I : Finset α} {sz : α → ℕ}
    (hpos : ∀ i ∈ I, 1 ≤ sz i) {P : Finpartition I} {B : Finset α} (hB : B ∈ P.parts) :
    1 ≤ binSize sz B := by
  obtain ⟨i, hi⟩ := P.nonempty_of_mem_parts hB
  rw [binSize_apply]
  exact (hpos i (P.subset hB hi)).trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi)

/-- Initial discrete `Finpartition I` placing each item `i ∈ I` into its own singleton bin `{i}`.
-/
def singletonBinPartition {α : Type*} [DecidableEq α] (I : Finset α) : Finpartition I :=
  ⊥

theorem singletonBinPartition_def {α : Type*} [DecidableEq α] (I : Finset α) :
    singletonBinPartition I = (⊥ : Finpartition I) := by rfl

theorem mem_parts_singletonBinPartition_iff {α : Type*} [DecidableEq α] {I B : Finset α} :
    B ∈ (singletonBinPartition I).parts ↔ ∃ i ∈ I, {i} = B := by
  rw [singletonBinPartition_def, Finpartition.mem_bot_iff]

@[simp]
theorem card_parts_singletonBinPartition {α : Type*} [DecidableEq α] (I : Finset α) :
    (singletonBinPartition I).parts.card = I.card := by
  rw [singletonBinPartition_def, Finpartition.card_bot]

theorem singletonBinPartition_le {α : Type*} [DecidableEq α] {I : Finset α}
    (P : Finpartition I) : singletonBinPartition I ≤ P := by
  rw [singletonBinPartition_def]
  exact bot_le

theorem binSize_le_six_of_mem_singletonBinPartition {α : Type*} [DecidableEq α] {I : Finset α}
    {sz : α → ℕ} (hle : ∀ i ∈ I, sz i ≤ 6) {B : Finset α}
    (hB : B ∈ (singletonBinPartition I).parts) :
    binSize sz B ≤ 6 := by
  obtain ⟨i, hi, rfl⟩ := mem_parts_singletonBinPartition_iff.mp hB
  simpa using hle i hi

/-! ### 2. Mergeable Bin Pairs and Single Merge Step -/

/-- Whether a bin partition `P` contains two distinct bins whose combined size is at most `6`. -/
def HasMergeablePair {α : Type*} [DecidableEq α] (sz : α → ℕ) {I : Finset α}
    (P : Finpartition I) : Prop :=
  ∃ B₁ ∈ P.parts, ∃ B₂ ∈ P.parts, B₁ ≠ B₂ ∧ binSize sz B₁ + binSize sz B₂ ≤ 6

theorem hasMergeablePair_def {α : Type*} [DecidableEq α] (sz : α → ℕ) {I : Finset α}
    (P : Finpartition I) :
    HasMergeablePair sz P =
      (∃ B₁ ∈ P.parts, ∃ B₂ ∈ P.parts, B₁ ≠ B₂ ∧ binSize sz B₁ + binSize sz B₂ ≤ 6) := by rfl

@[simp, grind =]
theorem hasMergeablePair_iff {α : Type*} [DecidableEq α] {sz : α → ℕ} {I : Finset α}
    {P : Finpartition I} :
    HasMergeablePair sz P ↔
      ∃ B₁ ∈ P.parts, ∃ B₂ ∈ P.parts, B₁ ≠ B₂ ∧ binSize sz B₁ + binSize sz B₂ ≤ 6 := by rfl

instance instDecidableHasMergeablePair {α : Type*} [DecidableEq α] (sz : α → ℕ) {I : Finset α}
    (P : Finpartition I) : Decidable (HasMergeablePair sz P) := by
  rw [hasMergeablePair_def]
  infer_instance

theorem seven_le_add_binSize_of_not_hasMergeablePair {α : Type*} [DecidableEq α] {sz : α → ℕ}
    {I : Finset α} {P : Finpartition I} (hnot : ¬HasMergeablePair sz P)
    {B₁ B₂ : Finset α} (hB₁ : B₁ ∈ P.parts) (hB₂ : B₂ ∈ P.parts) (hne : B₁ ≠ B₂) :
    7 ≤ binSize sz B₁ + binSize sz B₂ := by
  rw [hasMergeablePair_iff] at hnot
  push Not at hnot
  have hgt := hnot B₁ hB₁ B₂ hB₂ hne
  omega

private theorem insert_erase_two_parts {α : Type*} [DecidableEq α] {I : Finset α}
    (P : Finpartition I) {B₁ B₂ : Finset α} (hB₁ : B₁ ∈ P.parts) (hB₂ : B₂ ∈ P.parts)
    (hne : B₁ ≠ B₂) :
    insert B₁ (insert B₂ ((P.parts.erase B₁).erase B₂)) = P.parts := by
  have hB₂_er : B₂ ∈ P.parts.erase B₁ := Finset.mem_erase.mpr ⟨hne.symm, hB₂⟩
  rw [Finset.insert_erase hB₂_er, Finset.insert_erase hB₁]

private theorem union_notMem_erase_two {α : Type*} [DecidableEq α] {I : Finset α}
    (P : Finpartition I) {B₁ B₂ : Finset α} (hB₁ : B₁ ∈ P.parts) :
    B₁ ∪ B₂ ∉ (P.parts.erase B₁).erase B₂ := by
  intro hmem
  have hmem₁ : B₁ ∪ B₂ ∈ P.parts.erase B₁ := Finset.mem_of_mem_erase hmem
  obtain ⟨hne_u, hmemP⟩ := Finset.mem_erase.mp hmem₁
  have hdj : Disjoint B₁ (B₁ ∪ B₂) := P.disjoint hB₁ hmemP hne_u.symm
  have hdj_self : Disjoint B₁ B₁ := hdj.mono_right Finset.subset_union_left
  exact P.ne_empty hB₁ (disjoint_self.mp hdj_self)

/-- Single pair-merge step on `P : Finpartition I`, replacing two distinct bins `B₁, B₂ ∈ P.parts`
by their union `B₁ ∪ B₂`. -/
def mergeBinPair {α : Type*} [DecidableEq α] {I : Finset α} (P : Finpartition I)
    {B₁ B₂ : Finset α} (hB₁ : B₁ ∈ P.parts) (hB₂ : B₂ ∈ P.parts) (hne : B₁ ≠ B₂) :
    Finpartition I where
  parts := insert (B₁ ∪ B₂) ((P.parts.erase B₁).erase B₂)
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro X hX Y hY hXY
    rw [Finset.mem_coe, Finset.mem_insert] at hX hY
    rcases hX with rfl | hX_er
    · rcases hY with rfl | hY_er
      · exact (hXY rfl).elim
      · obtain ⟨hYB₂, hY₁⟩ := Finset.mem_erase.mp hY_er
        obtain ⟨hYB₁, hYP⟩ := Finset.mem_erase.mp hY₁
        exact Finset.disjoint_union_left.mpr
          ⟨P.disjoint hB₁ hYP hYB₁.symm, P.disjoint hB₂ hYP hYB₂.symm⟩
    · obtain ⟨hXB₂, hX₁⟩ := Finset.mem_erase.mp hX_er
      obtain ⟨hXB₁, hXP⟩ := Finset.mem_erase.mp hX₁
      rcases hY with rfl | hY_er
      · exact Finset.disjoint_union_right.mpr
          ⟨P.disjoint hXP hB₁ hXB₁, P.disjoint hXP hB₂ hXB₂⟩
      · have hYP : Y ∈ P.parts := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hY_er)
        exact P.disjoint hXP hYP hXY
  sup_parts := by
    have hdecomp := insert_erase_two_parts P hB₁ hB₂ hne
    calc
      (insert (B₁ ∪ B₂) ((P.parts.erase B₁).erase B₂)).sup id
        = (B₁ ⊔ B₂) ⊔ ((P.parts.erase B₁).erase B₂).sup id := Finset.sup_insert
      _ = B₁ ⊔ (B₂ ⊔ ((P.parts.erase B₁).erase B₂).sup id) := sup_assoc _ _ _
      _ = (insert B₁ (insert B₂ ((P.parts.erase B₁).erase B₂))).sup id := by
        rw [Finset.sup_insert, Finset.sup_insert]; rfl
      _ = P.parts.sup id := by rw [hdecomp]
      _ = I := P.sup_parts
  bot_notMem := by
    rw [Finset.bot_eq_empty, Finset.mem_insert]
    rintro (hempty | hmem)
    · exact P.ne_empty hB₁ (Finset.union_eq_empty.mp hempty.symm).1
    · exact P.empty_notMem_parts (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hmem))

@[simp]
theorem parts_mergeBinPair {α : Type*} [DecidableEq α] {I : Finset α} (P : Finpartition I)
    {B₁ B₂ : Finset α} (hB₁ : B₁ ∈ P.parts) (hB₂ : B₂ ∈ P.parts) (hne : B₁ ≠ B₂) :
    (mergeBinPair P hB₁ hB₂ hne).parts = insert (B₁ ∪ B₂) ((P.parts.erase B₁).erase B₂) := by
  rfl

theorem card_parts_mergeBinPair_add_one {α : Type*} [DecidableEq α] {I : Finset α}
    (P : Finpartition I) {B₁ B₂ : Finset α} (hB₁ : B₁ ∈ P.parts) (hB₂ : B₂ ∈ P.parts)
    (hne : B₁ ≠ B₂) :
    (mergeBinPair P hB₁ hB₂ hne).parts.card + 1 = P.parts.card := by
  rw [parts_mergeBinPair, Finset.card_insert_of_notMem (union_notMem_erase_two P hB₁)]
  have hB₂_er : B₂ ∈ P.parts.erase B₁ := Finset.mem_erase.mpr ⟨hne.symm, hB₂⟩
  have hc₁ : (P.parts.erase B₁).card + 1 = P.parts.card := Finset.card_erase_add_one hB₁
  have hc₂ : ((P.parts.erase B₁).erase B₂).card + 1 = (P.parts.erase B₁).card :=
    Finset.card_erase_add_one hB₂_er
  omega

theorem le_mergeBinPair {α : Type*} [DecidableEq α] {I : Finset α} (P : Finpartition I)
    {B₁ B₂ : Finset α} (hB₁ : B₁ ∈ P.parts) (hB₂ : B₂ ∈ P.parts) (hne : B₁ ≠ B₂) :
    P ≤ mergeBinPair P hB₁ hB₂ hne := by
  intro B hB
  rw [parts_mergeBinPair]
  by_cases h₁ : B = B₁
  · subst h₁
    exact ⟨B ∪ B₂, Finset.mem_insert_self _ _, Finset.subset_union_left⟩
  · by_cases h₂ : B = B₂
    · subst h₂
      exact ⟨B₁ ∪ B, Finset.mem_insert_self _ _, Finset.subset_union_right⟩
    · refine ⟨B, Finset.mem_insert_of_mem ?_, le_rfl⟩
      exact Finset.mem_erase.mpr ⟨h₂, Finset.mem_erase.mpr ⟨h₁, hB⟩⟩

theorem binSize_le_six_of_mem_mergeBinPair {α : Type*} [DecidableEq α] {I : Finset α}
    {sz : α → ℕ} {P : Finpartition I} {B₁ B₂ : Finset α} (hB₁ : B₁ ∈ P.parts)
    (hB₂ : B₂ ∈ P.parts) (hne : B₁ ≠ B₂) (hP : ∀ B ∈ P.parts, binSize sz B ≤ 6)
    (hmerge : binSize sz B₁ + binSize sz B₂ ≤ 6) {B : Finset α}
    (hB : B ∈ (mergeBinPair P hB₁ hB₂ hne).parts) :
    binSize sz B ≤ 6 := by
  rw [parts_mergeBinPair, Finset.mem_insert] at hB
  rcases hB with rfl | hB_er
  · have hdj : Disjoint B₁ B₂ := P.disjoint hB₁ hB₂ hne
    rw [binSize_union_disjoint sz hdj]
    exact hmerge
  · exact hP B (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hB_er))

/-- Predicate asserting that `Q` is obtained from `P` by merging one pair of distinct bins of
combined size at most `6`. -/
def IsValidMergeStep {α : Type*} [DecidableEq α] (sz : α → ℕ) {I : Finset α}
    (P Q : Finpartition I) : Prop :=
  ∃ (B₁ B₂ : Finset α) (hB₁ : B₁ ∈ P.parts) (hB₂ : B₂ ∈ P.parts) (hne : B₁ ≠ B₂),
    binSize sz B₁ + binSize sz B₂ ≤ 6 ∧ Q = mergeBinPair P hB₁ hB₂ hne

theorem isValidMergeStep_def {α : Type*} [DecidableEq α] (sz : α → ℕ) {I : Finset α}
    (P Q : Finpartition I) :
    IsValidMergeStep sz P Q =
      (∃ (B₁ B₂ : Finset α) (hB₁ : B₁ ∈ P.parts) (hB₂ : B₂ ∈ P.parts) (hne : B₁ ≠ B₂),
        binSize sz B₁ + binSize sz B₂ ≤ 6 ∧ Q = mergeBinPair P hB₁ hB₂ hne) := by rfl

@[simp, grind =]
theorem isValidMergeStep_iff {α : Type*} [DecidableEq α] {sz : α → ℕ} {I : Finset α}
    {P Q : Finpartition I} :
    IsValidMergeStep sz P Q ↔
      ∃ (B₁ B₂ : Finset α) (hB₁ : B₁ ∈ P.parts) (hB₂ : B₂ ∈ P.parts) (hne : B₁ ≠ B₂),
        binSize sz B₁ + binSize sz B₂ ≤ 6 ∧ Q = mergeBinPair P hB₁ hB₂ hne := by rfl

theorem card_parts_add_one_of_isValidMergeStep {α : Type*} [DecidableEq α] {sz : α → ℕ}
    {I : Finset α} {P Q : Finpartition I} (hstep : IsValidMergeStep sz P Q) :
    Q.parts.card + 1 = P.parts.card := by
  obtain ⟨B₁, B₂, hB₁, hB₂, hne, -, rfl⟩ := isValidMergeStep_iff.mp hstep
  exact card_parts_mergeBinPair_add_one P hB₁ hB₂ hne

theorem le_of_isValidMergeStep {α : Type*} [DecidableEq α] {sz : α → ℕ} {I : Finset α}
    {P Q : Finpartition I} (hstep : IsValidMergeStep sz P Q) : P ≤ Q := by
  obtain ⟨B₁, B₂, hB₁, hB₂, hne, -, rfl⟩ := isValidMergeStep_iff.mp hstep
  exact le_mergeBinPair P hB₁ hB₂ hne

/-! ### 3. Iterative Greedy Pair-Merging Process and Terminating Chain -/

/-- Repeatedly merges pairs of distinct bins in `P` whose combined size is at most `6` until no
mergeable pair remains. -/
noncomputable def greedyPackFrom {α : Type*} [DecidableEq α] (sz : α → ℕ) {I : Finset α}
    (P : Finpartition I) : Finpartition I :=
  if h : HasMergeablePair sz P then
    greedyPackFrom sz
      (mergeBinPair P h.choose_spec.1 h.choose_spec.2.choose_spec.1
        h.choose_spec.2.choose_spec.2.1)
  else
    P
termination_by P.parts.card
decreasing_by
  have hcard := card_parts_mergeBinPair_add_one P h.choose_spec.1
    h.choose_spec.2.choose_spec.1 h.choose_spec.2.choose_spec.2.1
  omega

private theorem greedyPackFrom_eq {α : Type*} [DecidableEq α] (sz : α → ℕ) {I : Finset α}
    (P : Finpartition I) :
    greedyPackFrom sz P =
      if h : HasMergeablePair sz P then
        greedyPackFrom sz
          (mergeBinPair P h.choose_spec.1 h.choose_spec.2.choose_spec.1
            h.choose_spec.2.choose_spec.2.1)
      else P := by
  rw [greedyPackFrom]

private theorem exists_merge_chain_from {α : Type*} [DecidableEq α] {I : Finset α} (sz : α → ℕ)
    (P : Finpartition I) :
    ∃ (s : ℕ) (seq : Fin (s + 1) → Finpartition I),
      s ≤ P.parts.card ∧
      seq 0 = P ∧
      seq (Fin.last s) = greedyPackFrom sz P ∧
      P ≤ greedyPackFrom sz P ∧
      (∀ k : Fin s, IsValidMergeStep sz (seq k.castSucc) (seq k.succ)) ∧
      ((∀ B ∈ P.parts, binSize sz B ≤ 6) →
        ∀ k : Fin (s + 1), ∀ B ∈ (seq k).parts, binSize sz B ≤ 6) ∧
      ¬HasMergeablePair sz (seq (Fin.last s)) := by
  generalize hn : P.parts.card = n
  induction n using Nat.strong_induction_on generalizing P with
  | _ n ih =>
    subst hn
    rw [greedyPackFrom_eq]
    split_ifs with h
    · let h₁ := h.choose_spec
      let h₂ := h₁.2.choose_spec
      set P' := mergeBinPair P h₁.1 h₂.1 h₂.2.1
      have hcard_eq : P'.parts.card + 1 = P.parts.card :=
        card_parts_mergeBinPair_add_one P h₁.1 h₂.1 h₂.2.1
      obtain ⟨s', seq', hs', hseq0, hseqlast, hle_rec, hsteps, hbins, hterm⟩ :=
        ih P'.parts.card (by omega) P' rfl
      let seq : Fin (s' + 1 + 1) → Finpartition I :=
        fun i ↦ if hi : i = 0 then P else seq' (i.pred hi)
      have hsucc_eq : ∀ j : Fin (s' + 1), seq j.succ = seq' j := fun j ↦ by
        simp [seq, Fin.succ_ne_zero]
      have hlast_eq : seq (Fin.last (s' + 1)) = seq' (Fin.last s') := by
        have hne : Fin.last (s' + 1) ≠ 0 := Fin.last_pos.ne'
        simp only [seq, hne, ↓reduceDIte]
        congr 1
      refine ⟨s' + 1, seq, by omega, rfl, hlast_eq.trans hseqlast,
        (le_mergeBinPair P h₁.1 h₂.1 h₂.2.1).trans hle_rec, ?_, ?_, ?_⟩
      · intro k
        refine Fin.cases ?_ (fun j ↦ ?_) k
        · simp only [Fin.castSucc_zero, hsucc_eq, hseq0]
          have h0 : seq 0 = P := rfl
          rw [h0, isValidMergeStep_iff]
          exact ⟨h.choose, h₁.2.choose, h₁.1, h₂.1, h₂.2.1, h₂.2.2, rfl⟩
        · simp only [Fin.castSucc_succ, hsucc_eq]
          exact hsteps j
      · intro hP k
        have hP' : ∀ B ∈ P'.parts, binSize sz B ≤ 6 := fun _ hB ↦
          binSize_le_six_of_mem_mergeBinPair h₁.1 h₂.1 h₂.2.1 hP h₂.2.2 hB
        refine Fin.cases hP (fun j ↦ ?_) k
        rw [hsucc_eq]
        exact hbins hP' j
      · rw [hlast_eq]
        exact hterm
    · exact ⟨0, fun _ ↦ P, Nat.zero_le _, rfl, rfl, le_rfl, fun k ↦ Fin.elim0 k,
        fun hP _ ↦ hP, h⟩

theorem le_greedyPackFrom {α : Type*} [DecidableEq α] (sz : α → ℕ) {I : Finset α}
    (P : Finpartition I) : P ≤ greedyPackFrom sz P := by
  obtain ⟨_, _, -, -, -, hle, -, -, -⟩ := exists_merge_chain_from sz P
  exact hle

theorem not_hasMergeablePair_greedyPackFrom {α : Type*} [DecidableEq α] (sz : α → ℕ)
    {I : Finset α} (P : Finpartition I) : ¬HasMergeablePair sz (greedyPackFrom sz P) := by
  obtain ⟨_, _, -, -, hlast, -, -, -, hterm⟩ := exists_merge_chain_from sz P
  rwa [hlast] at hterm

theorem greedyPackFrom_binSize_le_six {α : Type*} [DecidableEq α] (sz : α → ℕ) {I : Finset α}
    (P : Finpartition I) (hP : ∀ B ∈ P.parts, binSize sz B ≤ 6) :
    ∀ B ∈ (greedyPackFrom sz P).parts, binSize sz B ≤ 6 := by
  obtain ⟨s, seq, -, -, hlast, -, -, hbins, -⟩ := exists_merge_chain_from sz P
  rw [← hlast]
  exact hbins hP (Fin.last s)

/-- Greedy pair-merging packing partition of `I`: places each item in its own singleton bin and
repeatedly merges pairs of bins of combined size at most `6` until no mergeable pair remains. -/
noncomputable def greedyPackFinpartition {α : Type*} [DecidableEq α] (I : Finset α)
    (sz : α → ℕ) : Finpartition I :=
  greedyPackFrom sz (singletonBinPartition I)

theorem greedyPackFinpartition_def {α : Type*} [DecidableEq α] (I : Finset α) (sz : α → ℕ) :
    greedyPackFinpartition I sz = greedyPackFrom sz (singletonBinPartition I) := by rfl

theorem not_hasMergeablePair_greedyPackFinpartition {α : Type*} [DecidableEq α] (I : Finset α)
    (sz : α → ℕ) : ¬HasMergeablePair sz (greedyPackFinpartition I sz) := by
  rw [greedyPackFinpartition_def]
  exact not_hasMergeablePair_greedyPackFrom sz (singletonBinPartition I)

theorem greedyPackFinpartition_binSize_le_six {α : Type*} [DecidableEq α] (I : Finset α)
    (sz : α → ℕ) (hle : ∀ i ∈ I, sz i ≤ 6) :
    ∀ B ∈ (greedyPackFinpartition I sz).parts, binSize sz B ≤ 6 := by
  rw [greedyPackFinpartition_def]
  exact greedyPackFrom_binSize_le_six sz (singletonBinPartition I)
    (fun _ hB ↦ binSize_le_six_of_mem_singletonBinPartition hle hB)

/-- Starting from `singletonBinPartition I`, greedy pair-merging produces an explicit chain of
`s ≤ I.card` valid merge steps ending at `greedyPackFinpartition I sz`, where each step merges two
bins of combined size at most `6` and decreases the number of nonempty bins by one. -/
theorem exists_merge_chain_terminating {α : Type*} [DecidableEq α] (I : Finset α) (sz : α → ℕ)
    (hle : ∀ i ∈ I, sz i ≤ 6) :
    ∃ (s : ℕ) (seq : Fin (s + 1) → Finpartition I),
      s ≤ I.card ∧
      seq 0 = singletonBinPartition I ∧
      seq (Fin.last s) = greedyPackFinpartition I sz ∧
      (∀ k : Fin s, IsValidMergeStep sz (seq k.castSucc) (seq k.succ)) ∧
      (∀ k : Fin (s + 1), ∀ B ∈ (seq k).parts, binSize sz B ≤ 6) ∧
      ¬HasMergeablePair sz (seq (Fin.last s)) := by
  obtain ⟨s, seq, hs, h0, hlast, -, hsteps, hbins, hterm⟩ :=
    exists_merge_chain_from sz (singletonBinPartition I)
  rw [card_parts_singletonBinPartition] at hs
  rw [← greedyPackFinpartition_def] at hlast
  exact ⟨s, seq, hs, h0, hlast, hsteps,
    hbins (fun _ hB ↦ binSize_le_six_of_mem_singletonBinPartition hle hB), hterm⟩

/-! ### 4. Unmergeable Lower Bound and Packing Capacity Bound -/

/-- If a partition `P` of `I` has `q = P.parts.card ≥ 2` nonempty bins of items with positive
integer sizes and no two distinct bins have combined size at most `6`, then the total item size is
at least `4 * q - 1`. -/
theorem four_mul_card_sub_one_le_sum_of_not_hasMergeablePair {α : Type*} [DecidableEq α]
    {I : Finset α} {sz : α → ℕ} (hpos : ∀ i ∈ I, 1 ≤ sz i) {P : Finpartition I}
    (hq : 2 ≤ P.parts.card) (hnot : ¬HasMergeablePair sz P) :
    4 * P.parts.card - 1 ≤ ∑ i ∈ I, sz i := by
  rw [← sum_parts_binSize sz P]
  have hne_parts : P.parts.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨B_min, hB_min, hmin⟩ := Finset.exists_min_image P.parts (binSize sz) hne_parts
  set q := P.parts.card
  set s := binSize sz B_min
  have hs_pos : 1 ≤ s := one_le_binSize_of_mem_parts hpos hB_min
  rcases le_or_gt 4 s with hs4 | hs3
  · have hsum4 : 4 * q ≤ ∑ B ∈ P.parts, binSize sz B := by
      have hconst : ∑ _B ∈ P.parts, 4 ≤ ∑ B ∈ P.parts, binSize sz B :=
        Finset.sum_le_sum fun B hB ↦ hs4.trans (hmin B hB)
      simpa [Nat.mul_comm] using hconst
    omega
  · have herase_sum : ∑ B ∈ P.parts, binSize sz B =
        s + ∑ B ∈ P.parts.erase B_min, binSize sz B :=
      (Finset.add_sum_erase P.parts (binSize sz) hB_min).symm
    have hrem_lb : (q - 1) * (7 - s) ≤ ∑ B ∈ P.parts.erase B_min, binSize sz B := by
      have hcard_er : (P.parts.erase B_min).card = q - 1 := Finset.card_erase_of_mem hB_min
      rw [← hcard_er]
      have hconst : ∑ _B ∈ P.parts.erase B_min, (7 - s) ≤
          ∑ B ∈ P.parts.erase B_min, binSize sz B := by
        refine Finset.sum_le_sum fun B hB ↦ ?_
        obtain ⟨hne, hBP⟩ := Finset.mem_erase.mp hB
        have h7 := seven_le_add_binSize_of_not_hasMergeablePair hnot hB_min hBP hne.symm
        omega
      simpa using hconst
    have halg : (4 * q - 1) + (q - 2) * (3 - s) = s + (q - 1) * (7 - s) := by
      have hs_cases : s = 1 ∨ s = 2 ∨ s = 3 := by omega
      rcases hs_cases with hs1 | hs2 | hs3_eq
      · rw [hs1]; omega
      · rw [hs2]; omega
      · rw [hs3_eq]; omega
    omega

/-- Greedy pair-merging packs `I` into at most `u` bins whenever `1 ≤ u`, item sizes are positive,
and the total item size is at most `4 * u + 2`. -/
theorem greedyPackFinpartition_parts_card_le {α : Type*} [DecidableEq α] {u : ℕ} (hu : 1 ≤ u)
    (I : Finset α) (sz : α → ℕ) (hpos : ∀ i ∈ I, 1 ≤ sz i)
    (htot : ∑ i ∈ I, sz i ≤ 4 * u + 2) :
    (greedyPackFinpartition I sz).parts.card ≤ u := by
  set P := greedyPackFinpartition I sz
  by_cases hq : P.parts.card ≤ 1
  · omega
  · have hq2 : 2 ≤ P.parts.card := by omega
    have hlb := four_mul_card_sub_one_le_sum_of_not_hasMergeablePair hpos hq2
      (not_hasMergeablePair_greedyPackFinpartition I sz)
    by_contra hgt
    have hqu : u + 1 ≤ P.parts.card := by omega
    have hcontr : 4 * u + 3 ≤ 4 * P.parts.card - 1 := by omega
    omega

/-- Any finite collection `I` of indivisible items with integer sizes `1 ≤ sz i ≤ 6` and total
size at most `4 * u + 2` (`1 ≤ u`) admits a `Finpartition I` into at most `u` bins, each having
total size at most `6`. -/
theorem lem_packing {α : Type*} [DecidableEq α] {u : ℕ} (hu : 1 ≤ u)
    (I : Finset α) (sz : α → ℕ)
    (hpos : ∀ i ∈ I, 1 ≤ sz i) (hle : ∀ i ∈ I, sz i ≤ 6)
    (htot : ∑ i ∈ I, sz i ≤ 4 * u + 2) :
    ∃ P : Finpartition I, P.parts.card ≤ u ∧ ∀ B ∈ P.parts, ∑ i ∈ B, sz i ≤ 6 :=
  ⟨greedyPackFinpartition I sz,
    greedyPackFinpartition_parts_card_le hu I sz hpos htot,
    fun B hB ↦ by simpa using greedyPackFinpartition_binSize_le_six I sz hle B hB⟩

/-! ### 5. Indexed Bin Assignment, Block Coarsening, and Sharpness -/

/-- Indexed bin-assignment corollary: under the hypotheses of `lem_packing`, items in `I` can be
assigned to `u` bins indexed by `Fin u` so that each bin has total item size at most `6`. -/
theorem exists_bin_assignment_le_six {α : Type*} {u : ℕ} (hu : 1 ≤ u)
    (I : Finset α) (sz : α → ℕ) (hpos : ∀ i ∈ I, 1 ≤ sz i) (hle : ∀ i ∈ I, sz i ≤ 6)
    (htot : ∑ i ∈ I, sz i ≤ 4 * u + 2) :
    ∃ binOf : α → Fin u, ∀ b : Fin u, ∑ i ∈ I.filter (fun i ↦ binOf i = b), sz i ≤ 6 := by
  classical
  obtain ⟨P, hcard, hbins⟩ := lem_packing hu I sz hpos hle htot
  let e := P.parts.equivFin
  refine ⟨fun i ↦ if hi : i ∈ I then
      Fin.castLE hcard (e ⟨P.part i, P.part_mem.mpr hi⟩) else ⟨0, by omega⟩, ?_⟩
  intro b
  by_cases hb : ∃ B : P.parts, Fin.castLE hcard (e B) = b
  · obtain ⟨⟨B, hBP⟩, rfl⟩ := hb
    have hsub : I.filter (fun i ↦
        (if hi : i ∈ I then Fin.castLE hcard (e ⟨P.part i, P.part_mem.mpr hi⟩)
          else ⟨0, by omega⟩) = Fin.castLE hcard (e ⟨B, hBP⟩)) ⊆ B := by
      intro i hi
      obtain ⟨hiI, heq⟩ := Finset.mem_filter.mp hi
      simp only [hiI, ↓reduceDIte] at heq
      have hsub_eq : (⟨P.part i, P.part_mem.mpr hiI⟩ : P.parts) = ⟨B, hBP⟩ :=
        e.injective ((Fin.castLE_injective hcard) heq)
      have hpart_eq : P.part i = B := congrArg Subtype.val hsub_eq
      exact hpart_eq ▸ P.mem_part hiI
    exact (Finset.sum_le_sum_of_subset hsub).trans (hbins B hBP)
  · push Not at hb
    have hemp : I.filter (fun i ↦
        (if hi : i ∈ I then Fin.castLE hcard (e ⟨P.part i, P.part_mem.mpr hi⟩)
          else ⟨0, by omega⟩) = b) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro i hiI heq
      simp only [hiI, ↓reduceDIte] at heq
      exact hb ⟨P.part i, P.part_mem.mpr hiI⟩ heq
    rw [hemp]
    simp

/-- Coarsens `Q : Finpartition S` along a partition `P : Finpartition Q.parts` of its blocks by
taking the union `G.biUnion id` of each group `G ∈ P.parts` of blocks. -/
def coarsenFinpartition {α : Type*} [DecidableEq α] {S : Finset α} (Q : Finpartition S)
    (P : Finpartition Q.parts) : Finpartition S where
  parts := P.parts.image fun G ↦ G.biUnion id
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro C₁ hC₁ C₂ hC₂ hne
    rw [Finset.mem_coe, Finset.mem_image] at hC₁ hC₂
    obtain ⟨G₁, hG₁, rfl⟩ := hC₁
    obtain ⟨G₂, hG₂, rfl⟩ := hC₂
    have hGne : G₁ ≠ G₂ := fun h ↦ hne (h ▸ rfl)
    rw [Function.onFun, id_eq, Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨B₁, hB₁, hxB₁⟩ := Finset.mem_biUnion.mp hx₁
    obtain ⟨B₂, hB₂, hxB₂⟩ := Finset.mem_biUnion.mp hx₂
    have hB_eq : B₁ = B₂ := Q.eq_of_mem_parts (P.subset hG₁ hB₁) (P.subset hG₂ hB₂) hxB₁ hxB₂
    exact Finset.disjoint_left.mp (P.disjoint hG₁ hG₂ hGne) hB₁ (hB_eq ▸ hB₂)
  sup_parts := by
    ext x
    simp only [Finset.sup_eq_biUnion, id_eq, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨G, hG, rfl⟩, hx⟩
      obtain ⟨B, hB, hxB⟩ := Finset.mem_biUnion.mp hx
      exact Q.subset (P.subset hG hB) hxB
    · intro hxS
      obtain ⟨B, hBQ, hxB⟩ := Q.exists_mem hxS
      obtain ⟨G, hGP, hBG⟩ := P.exists_mem hBQ
      exact ⟨G.biUnion id, ⟨G, hGP, rfl⟩, Finset.mem_biUnion.mpr ⟨B, hBG, hxB⟩⟩
  bot_notMem := by
    rw [Finset.bot_eq_empty, Finset.mem_image]
    rintro ⟨G, hG, hemp⟩
    obtain ⟨B, hB⟩ := P.nonempty_of_mem_parts hG
    obtain ⟨x, hx⟩ := Q.nonempty_of_mem_parts (P.subset hG hB)
    exact Finset.notMem_empty x (hemp ▸ Finset.mem_biUnion.mpr ⟨B, hB, hx⟩)

@[simp]
theorem parts_coarsenFinpartition {α : Type*} [DecidableEq α] {S : Finset α}
    (Q : Finpartition S) (P : Finpartition Q.parts) :
    (coarsenFinpartition Q P).parts = P.parts.image fun G ↦ G.biUnion id := by rfl

theorem le_coarsenFinpartition {α : Type*} [DecidableEq α] {S : Finset α} (Q : Finpartition S)
    (P : Finpartition Q.parts) : Q ≤ coarsenFinpartition Q P := by
  intro B hB
  obtain ⟨G, hG, hBG⟩ := P.exists_mem hB
  exact ⟨G.biUnion id, Finset.mem_image_of_mem _ hG, Finset.subset_biUnion_of_mem id hBG⟩

theorem card_parts_coarsenFinpartition_le {α : Type*} [DecidableEq α] {S : Finset α}
    (Q : Finpartition S) (P : Finpartition Q.parts) :
    (coarsenFinpartition Q P).parts.card ≤ P.parts.card :=
  Finset.card_image_le

/-- Given a partition `Q : Finpartition S` of `S` into blocks of size at most `6` with
`S.card ≤ 4 * u + 2` (`1 ≤ u`), merging blocks via `lem_packing` yields a coarsening
`R : Finpartition S` (`Q ≤ R`, so no block of `Q` is split) with at most `u` bins, each of size
at most `6`. -/
theorem exists_coarsening_finpartition_le_six {α : Type*} [DecidableEq α] {u : ℕ} (hu : 1 ≤ u)
    {S : Finset α} (Q : Finpartition S) (hQ : ∀ B ∈ Q.parts, B.card ≤ 6)
    (hS : S.card ≤ 4 * u + 2) :
    ∃ R : Finpartition S, Q ≤ R ∧ R.parts.card ≤ u ∧ ∀ C ∈ R.parts, C.card ≤ 6 := by
  have hpos : ∀ B ∈ Q.parts, 1 ≤ B.card := fun B hB ↦ (Q.nonempty_of_mem_parts hB).card_pos
  have htot : ∑ B ∈ Q.parts, B.card ≤ 4 * u + 2 := by
    rw [Q.sum_card_parts]
    exact hS
  obtain ⟨P, hP_card, hP_six⟩ := lem_packing hu Q.parts Finset.card hpos hQ htot
  refine ⟨coarsenFinpartition Q P, le_coarsenFinpartition Q P,
    (card_parts_coarsenFinpartition_le Q P).trans hP_card, ?_⟩
  intro C hC
  obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp hC
  have hdisj : (G : Set (Finset α)).PairwiseDisjoint id :=
    Q.supIndep.pairwiseDisjoint.subset (P.subset hG)
  rw [Finset.card_biUnion hdisj]
  exact hP_six G hG

/-- Sharpness of the `4 * u + 2` threshold: for every `u : ℕ`, there exists a collection of
`u + 1` items (`u` items of size `4` and one item of size `3`) of total size `4 * u + 3` that
cannot be packed into at most `u` bins of total size at most `6`. -/
theorem not_lem_packing_four_mul_add_three (u : ℕ) :
    ∃ (I : Finset (Fin (u + 1))) (sz : Fin (u + 1) → ℕ),
      (∀ i ∈ I, 1 ≤ sz i) ∧
      (∀ i ∈ I, sz i ≤ 6) ∧
      ∑ i ∈ I, sz i = 4 * u + 3 ∧
      ¬∃ P : Finpartition I, P.parts.card ≤ u ∧ ∀ B ∈ P.parts, ∑ i ∈ B, sz i ≤ 6 := by
  let sz : Fin (u + 1) → ℕ := fun i ↦ if i.1 < u then 4 else 3
  refine ⟨Finset.univ, sz, fun i _ ↦ ?_, fun i _ ↦ ?_, ?_, ?_⟩
  · dsimp [sz]; split_ifs <;> omega
  · dsimp [sz]; split_ifs <;> omega
  · rw [Fin.sum_univ_castSucc]
    have hinit : ∑ i : Fin u, sz i.castSucc = 4 * u := by
      have h4 : ∀ i : Fin u, sz i.castSucc = 4 := fun i ↦ by
        dsimp [sz]
        exact ite_eq_left_iff.mpr fun h ↦ (h i.isLt).elim
      simp [h4, Nat.mul_comm]
    have hlast : sz (Fin.last u) = 3 := by
      dsimp [sz]
      exact ite_eq_right_iff.mpr fun h ↦ (Nat.lt_irrefl u h).elim
    omega
  · rintro ⟨P, hcard, hbins⟩
    have hcard_one : ∀ B ∈ P.parts, B.card ≤ 1 := by
      intro B hB
      by_contra hgt
      have h1lt : 1 < B.card := by omega
      obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp h1lt
      have hsub : ({i, j} : Finset (Fin (u + 1))) ⊆ B := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hi
        · exact (Finset.mem_singleton.mp hx') ▸ hj
      have hpair_le : sz i + sz j ≤ 6 := by
        calc
          sz i + sz j = ∑ x ∈ ({i, j} : Finset (Fin (u + 1))), sz x :=
            (Finset.sum_pair hij).symm
          _ ≤ ∑ x ∈ B, sz x := Finset.sum_le_sum_of_subset hsub
          _ ≤ 6 := hbins B hB
      have hpair_ge : 7 ≤ sz i + sz j := by
        dsimp [sz]
        split_ifs with hiu hju
        · omega
        · omega
        · omega
        · exfalso
          exact hij (Fin.ext (by omega))
      omega
    have hsum_univ : u + 1 ≤ P.parts.card := by
      have htot_card : ∑ B ∈ P.parts, B.card = u + 1 := by
        simpa using P.sum_card_parts
      have hle_ones : ∑ B ∈ P.parts, B.card ≤ P.parts.card := by
        simpa using Finset.sum_le_sum hcard_one
      omega
    omega

end Papers.arxiv_2609_07949
