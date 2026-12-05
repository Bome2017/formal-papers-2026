module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kai Liang, "Infinite Subtraction Games with Periodic Outcomes and Aperiodic SG Values",
arXiv:2608.17654 (revised August 2026 preprint), https://arxiv.org/abs/2608.17654.
Original paper copyright (c) 2026 Kai Liang, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
definitions, statements, and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2608_17654.MainProposition

/-!
# Concrete Infinite Subtraction Game Example and First-120 SG Table Audit

This module formalizes Section 3 (`An Example`) of Kai Liang, *Infinite Subtraction Games with
Periodic Outcomes and Aperiodic SG Values* (`arXiv:2608.17654`, revised August 2026 preprint),
specializing Proposition `\label{main_prop}` to the concrete infinite subtraction set
$$S = \{5\} \cup \{3 \cdot 2^p - 2 \mid p \in \mathbb{N}\}
  = \{5, 1, 4, 10, 22, 46, 94, 190, 382, \ldots\}$$
and auditing the printed table of the first `120` Sprague–Grundy values (`0 ≤ u < 120`).

1. **Concrete subtraction set (`exSubSet`) and special-family realization**:
   defines `exSubSet`, establishes positivity (`exSubSet_pos`), nonemptiness (`exSubSet_nonempty`),
   infinitude (`exSubSet_infinite`), initial elements (`exSubSet_initial_members`), explicit upper
   tails `natSetGt_exSubSet_ten` and `natSetGe_exSubSet_ten`, residue admissibility
   `natSetGt_exSubSet_ten_subset_modOneGtTen`, and the decomposition
   `exSubSet_eq_specialSubSet : exSubSet = specialSubSet (natSetGt exSubSet 10)`.
2. **Level sets, periodic outcomes, bounded Sprague–Grundy values, and aperiodic SG sequence**:
   deduces `sgLevelSet_exSubSet`, the exact value-`3` level-set equations
   `sgLevelSet_exSubSet_three` ($\mathcal{H}_3 = \{5, 7\} \cup (S^{\ge 10} + 6)$) and
   `sgLevelSet_exSubSet_three_explicit` together with `sgLevelSet_exSubSet_three_initial_members`,
   the uniform bound `subtractionSG_exSubSet_le_four`, outcome periodicity with minimal period `3`
   and minimal preperiod `6`, and Sprague–Grundy aperiodicity
   `not_isEventuallyPeriodicSeq_subtractionSG_exSubSet` via exponentially growing gaps in
   `natSetGt exSubSet 10`.
3. **First-120 Sprague–Grundy table formula and discrepancy audit**:
   encodes the literal `120`-entry table from Section 3 (`printedExampleSGList`,
   `printedExampleSGTable`) alongside the closed-form repaired table `correctedExampleSGTable`,
   proves `subtractionSG_exSubSet_fin120 : subtractionSG exSubSet u.1 = correctedExampleSGTable u`
   for all `u : Fin 120`, and identifies the exact eight-element discrepancy set
   `finset_discrepant_printedExampleSGTable` (`{13, 28, 31, 43, 52, 64, 94, 100}`) together with
   pointwise evaluations `subtractionSG_exSubSet_table_counterexamples`.

## Main declarations

- `Papers.arxiv_2608_17654.exSubSet`,
  `Papers.arxiv_2608_17654.mem_exSubSet_iff`,
  `Papers.arxiv_2608_17654.exSubSet_pos`,
  `Papers.arxiv_2608_17654.exSubSet_nonempty`,
  `Papers.arxiv_2608_17654.exSubSet_infinite`,
  `Papers.arxiv_2608_17654.exSubSet_initial_members`,
  `Papers.arxiv_2608_17654.natSetGt_exSubSet_ten`,
  `Papers.arxiv_2608_17654.natSetGt_exSubSet_ten_subset_modOneGtTen`,
  `Papers.arxiv_2608_17654.exSubSet_eq_specialSubSet`,
  `Papers.arxiv_2608_17654.natSetGe_exSubSet_ten`
- `Papers.arxiv_2608_17654.sgLevelSet_exSubSet`,
  `Papers.arxiv_2608_17654.sgLevelSet_exSubSet_three`,
  `Papers.arxiv_2608_17654.sgLevelSet_exSubSet_three_explicit`,
  `Papers.arxiv_2608_17654.sgLevelSet_exSubSet_three_initial_members`,
  `Papers.arxiv_2608_17654.subtractionSG_exSubSet_le_four`,
  `Papers.arxiv_2608_17654.isEventuallyPeriodicSeq_subtractionOutcome_exSubSet`,
  `Papers.arxiv_2608_17654.minimalEventualPeriod_subtractionOutcome_exSubSet`,
  `Papers.arxiv_2608_17654.minimalEventualPreperiod_subtractionOutcome_exSubSet`,
  `Papers.arxiv_2608_17654.not_isEventuallyPeriodicSeq_subtractionSG_exSubSet`
- `Papers.arxiv_2608_17654.printedExampleSGList`,
  `Papers.arxiv_2608_17654.printedExampleSGTable`,
  `Papers.arxiv_2608_17654.correctedExampleSGTable`,
  `Papers.arxiv_2608_17654.mem_natSetAdd_natSetGe_exSubSet_iff_of_lt_120`,
  `Papers.arxiv_2608_17654.subtractionSG_exSubSet_fin120`,
  `Papers.arxiv_2608_17654.finset_discrepant_printedExampleSGTable`,
  `Papers.arxiv_2608_17654.subtractionSG_exSubSet_table_counterexamples`

## Source correspondence

- Section 3, Example `\label{S_e1}` (`main_preprint.tex` lines 176–181):
  `exSubSet`, `exSubSet_pos`, `exSubSet_infinite`, `exSubSet_initial_members`,
  `natSetGt_exSubSet_ten`, `natSetGt_exSubSet_ten_subset_modOneGtTen`,
  `exSubSet_eq_specialSubSet`, `natSetGe_exSubSet_ten`.
- Section 3, first-`120` SG value table (`main_preprint.tex` lines 183–197):
  `printedExampleSGList`, `printedExampleSGTable`, `correctedExampleSGTable`,
  `subtractionSG_exSubSet_fin120`, `finset_discrepant_printedExampleSGTable`,
  `subtractionSG_exSubSet_table_counterexamples`.
- Section 3, SG value-`3` set $\mathcal{H}_3$ and aperiodicity discussion (`main_preprint.tex`
  lines 199–215):
  `sgLevelSet_exSubSet`, `sgLevelSet_exSubSet_three`, `sgLevelSet_exSubSet_three_explicit`,
  `sgLevelSet_exSubSet_three_initial_members`, `subtractionSG_exSubSet_le_four`,
  `isEventuallyPeriodicSeq_subtractionOutcome_exSubSet`,
  `minimalEventualPeriod_subtractionOutcome_exSubSet`,
  `minimalEventualPreperiod_subtractionOutcome_exSubSet`,
  `not_isEventuallyPeriodicSeq_subtractionSG_exSubSet`.

## Formalization Notes

- In Section 3 (`main_preprint.tex` lines 190–193, `arXiv:2608.17654`, revised August 2026
  preprint), the printed table of the first `120` Sprague–Grundy values for Example `\label{S_e1}`
  has a table discrepancy at eight positions on `0 ≤ u < 120`: it marks `3` at
  `u ∈ {13, 16, 31, 43, 64, 94}` instead of `u ∈ {16, 28, 52, 100}`, whereas the paper's own formula
  $\mathcal{H}_3 = \{5, 7\} \cup (S^{\ge 10} + 6) = \{5, 7, 16, 28, 52, 100, 196, 388, \ldots\}$ on
  lines 209 and 213 gives the true value-`3` positions above `10`. Theorems
  `subtractionSG_exSubSet_fin120`, `finset_discrepant_printedExampleSGTable`, and
  `subtractionSG_exSubSet_table_counterexamples` establish the exact `120`-entry evaluation and
  record the discrepancy set `{13, 28, 31, 43, 52, 64, 94, 100}`.
-/

@[expose] public section

namespace Papers.arxiv_2608_17654

open Combinatorics

/-! ### 1. Concrete subtraction set `exSubSet` and upper-tail decompositions -/

section ExSubSet

/-- Concrete infinite subtraction set
$S = \{5\} \cup \{3 \cdot 2^p - 2 \mid p \in \mathbb{N}\}$. -/
def exSubSet : Set ℕ :=
  {5} ∪ Set.range fun p : ℕ ↦ 3 * 2 ^ p - 2

/-- Definitional unfolding of `exSubSet`. -/
theorem exSubSet_def : exSubSet = {5} ∪ Set.range fun p : ℕ ↦ 3 * 2 ^ p - 2 := rfl

@[simp, grind =]
theorem mem_exSubSet_iff {s : ℕ} :
    s ∈ exSubSet ↔ s = 5 ∨ ∃ p : ℕ, 3 * 2 ^ p - 2 = s := by
  simp only [exSubSet, Set.mem_union, Set.mem_singleton_iff, Set.mem_range]

/-- Every element of `exSubSet` is strictly positive. -/
theorem exSubSet_pos : ∀ s ∈ exSubSet, 0 < s := by
  intro s hs
  rw [mem_exSubSet_iff] at hs
  rcases hs with rfl | ⟨p, rfl⟩
  · decide
  · have hpow : 1 ≤ 2 ^ p := Nat.one_le_two_pow
    omega

/-- The subtraction set `exSubSet` is nonempty. -/
@[simp]
theorem exSubSet_nonempty : exSubSet.Nonempty :=
  ⟨5, mem_exSubSet_iff.mpr (Or.inl rfl)⟩

/-- The subtraction set `exSubSet` is infinite because `p ↦ 3 * 2 ^ p - 2` is strictly
increasing. -/
@[simp]
theorem exSubSet_infinite : exSubSet.Infinite := by
  have hstrict : StrictMono (fun p : ℕ ↦ 3 * 2 ^ p - 2) := by
    intro p q hpq
    dsimp only
    have hlt : 2 ^ p < 2 ^ q := Nat.pow_lt_pow_right (by decide) hpq
    have hpos : 1 ≤ 2 ^ p := Nat.one_le_two_pow
    omega
  exact (Set.infinite_range_of_injective hstrict.injective).mono
    (exSubSet_def ▸ Set.subset_union_right)

/-- Initial listed elements `{1, 4, 5, 10, 22, 46, 94, 190, 382}` of `exSubSet`. -/
theorem exSubSet_initial_members :
    1 ∈ exSubSet ∧ 4 ∈ exSubSet ∧ 5 ∈ exSubSet ∧ 10 ∈ exSubSet ∧ 22 ∈ exSubSet ∧
      46 ∈ exSubSet ∧ 94 ∈ exSubSet ∧ 190 ∈ exSubSet ∧ 382 ∈ exSubSet :=
  ⟨mem_exSubSet_iff.mpr (Or.inr ⟨0, by decide⟩),
   mem_exSubSet_iff.mpr (Or.inr ⟨1, by decide⟩),
   mem_exSubSet_iff.mpr (Or.inl rfl),
   mem_exSubSet_iff.mpr (Or.inr ⟨2, by decide⟩),
   mem_exSubSet_iff.mpr (Or.inr ⟨3, by decide⟩),
   mem_exSubSet_iff.mpr (Or.inr ⟨4, by decide⟩),
   mem_exSubSet_iff.mpr (Or.inr ⟨5, by decide⟩),
   mem_exSubSet_iff.mpr (Or.inr ⟨6, by decide⟩),
   mem_exSubSet_iff.mpr (Or.inr ⟨7, by decide⟩)⟩

/-- Strict upper tail $S^{>10}$ of `exSubSet`: consists precisely of $3 \cdot 2^p - 2$ for
$p \ge 3$. -/
theorem natSetGt_exSubSet_ten :
    natSetGt exSubSet 10 = {n : ℕ | ∃ p ≥ 3, n = 3 * 2 ^ p - 2} := by
  ext n
  rw [mem_natSetGt_iff, mem_exSubSet_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨rfl | ⟨p, rfl⟩, h10⟩
    · omega
    · rcases lt_or_ge p 3 with hp | hp
      · interval_cases p <;> omega
      · exact ⟨p, hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    have hpow : 2 ^ 3 ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) hp
    exact ⟨Or.inr ⟨p, rfl⟩, by omega⟩

/-- Every element of `natSetGt exSubSet 10` exceeds `10` and is congruent to `1` modulo `3`, so
`natSetGt exSubSet 10 ⊆ modOneGtTen`. -/
theorem natSetGt_exSubSet_ten_subset_modOneGtTen : natSetGt exSubSet 10 ⊆ modOneGtTen := by
  intro n hn
  rw [natSetGt_exSubSet_ten, Set.mem_ofPred_eq] at hn
  rcases hn with ⟨p, hp, rfl⟩
  have hpow : 2 ^ 3 ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) hp
  rw [mem_modOneGtTen_iff]
  omega

/-- Realization of `exSubSet` as an instance `specialSubSet (natSetGt exSubSet 10)` of the special
subtraction family $\{1, 4, 5, 10\} \cup S^{>10}$. -/
theorem exSubSet_eq_specialSubSet : exSubSet = specialSubSet (natSetGt exSubSet 10) := by
  ext s
  rw [mem_specialSubSet_iff, mem_natSetGt_iff]
  constructor
  · intro hs
    rcases le_or_gt s 10 with hle | hgt
    · rw [mem_exSubSet_iff] at hs
      rcases hs with rfl | ⟨p, rfl⟩
      · exact Or.inr (Or.inr (Or.inl rfl))
      · rcases lt_or_ge p 3 with hp | hp
        · interval_cases p
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · have hpow : 2 ^ 3 ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) hp
          omega
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hs, hgt⟩)))
  · have hinit := exSubSet_initial_members
    rintro (rfl | rfl | rfl | rfl | ⟨hs, -⟩)
    · exact hinit.1
    · exact hinit.2.1
    · exact hinit.2.2.1
    · exact hinit.2.2.2.1
    · exact hs

/-- Weak upper tail $S^{\ge 10}$ of `exSubSet`: consists precisely of $3 \cdot 2^p - 2$ for
$p \ge 2$. -/
theorem natSetGe_exSubSet_ten :
    natSetGe exSubSet 10 = {n : ℕ | ∃ p ≥ 2, n = 3 * 2 ^ p - 2} := by
  ext n
  rw [mem_natSetGe_iff, mem_exSubSet_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨rfl | ⟨p, rfl⟩, h10⟩
    · omega
    · rcases lt_or_ge p 2 with hp | hp
      · interval_cases p <;> omega
      · exact ⟨p, hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    have hpow : 2 ^ 2 ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) hp
    exact ⟨Or.inr ⟨p, rfl⟩, by omega⟩

end ExSubSet

/-! ### 2. Level sets, periodic outcomes, boundedness, and aperiodicity of `exSubSet` -/

section Dynamics

/-- Complete Sprague–Grundy level-set classification for `exSubSet` in terms of `targetLevelSet`. -/
theorem sgLevelSet_exSubSet (g : ℕ) :
    sgLevelSet exSubSet g = targetLevelSet (natSetGt exSubSet 10) g := by
  conv_lhs => rw [exSubSet_eq_specialSubSet]
  exact sgLevelSet_specialSubSet natSetGt_exSubSet_ten_subset_modOneGtTen g

/-- Exact level-set equation $\mathcal{H}_3 = \{5, 7\} \cup (S^{\ge 10} + 6)$ for `exSubSet`. -/
theorem sgLevelSet_exSubSet_three :
    sgLevelSet exSubSet 3 = ({5, 7} : Set ℕ) ∪ natSetAdd (natSetGe exSubSet 10) 6 := by
  have h := sgLevelSet_specialSubSet_three natSetGt_exSubSet_ten_subset_modOneGtTen
  rwa [← exSubSet_eq_specialSubSet] at h

private lemma natSetAdd_natSetGe_exSubSet_ten_six :
    natSetAdd (natSetGe exSubSet 10) 6 = {u : ℕ | ∃ p ≥ 2, u = 3 * 2 ^ p + 4} := by
  ext u
  rw [mem_natSetAdd_iff, natSetGe_exSubSet_ten, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, ⟨p, hp, rfl⟩, rfl⟩
    have hpow : 2 ^ 2 ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) hp
    exact ⟨p, hp, by omega⟩
  · rintro ⟨p, hp, rfl⟩
    have hpow : 2 ^ 2 ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) hp
    exact ⟨3 * 2 ^ p - 2, ⟨p, hp, rfl⟩, by omega⟩

/-- Explicit exponential parametrization
$\mathcal{H}_3 = \{5, 7\} \cup \{3 \cdot 2^p + 4 \mid p \ge 2\}$ of the Sprague–Grundy value-`3`
positions for `exSubSet`. -/
theorem sgLevelSet_exSubSet_three_explicit :
    sgLevelSet exSubSet 3 = ({5, 7} : Set ℕ) ∪ {u : ℕ | ∃ p ≥ 2, u = 3 * 2 ^ p + 4} := by
  rw [sgLevelSet_exSubSet_three, natSetAdd_natSetGe_exSubSet_ten_six]

/-- Initial value-`3` positions $\{5, 7, 16, 28, 52, 100, 196, 388\} \subseteq \mathcal{H}_3$ for
`exSubSet`. -/
theorem sgLevelSet_exSubSet_three_initial_members :
    ({5, 7, 16, 28, 52, 100, 196, 388} : Set ℕ) ⊆ sgLevelSet exSubSet 3 := by
  intro u hu
  rw [sgLevelSet_exSubSet_three_explicit, Set.mem_union]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu ⊢
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (Or.inl rfl)
  · exact Or.inl (Or.inr rfl)
  · exact Or.inr ⟨2, by decide, by decide⟩
  · exact Or.inr ⟨3, by decide, by decide⟩
  · exact Or.inr ⟨4, by decide, by decide⟩
  · exact Or.inr ⟨5, by decide, by decide⟩
  · exact Or.inr ⟨6, by decide, by decide⟩
  · exact Or.inr ⟨7, by decide, by decide⟩

/-- Every position `u : ℕ` has Sprague–Grundy value at most `4` in the subtraction game on
`exSubSet`. -/
theorem subtractionSG_exSubSet_le_four (u : ℕ) : subtractionSG exSubSet u ≤ 4 := by
  rw [exSubSet_eq_specialSubSet]
  exact subtractionSG_specialSubSet_le_four natSetGt_exSubSet_ten_subset_modOneGtTen u

/-- The normal-play outcome sequence `subtractionOutcome exSubSet` is eventually periodic. -/
theorem isEventuallyPeriodicSeq_subtractionOutcome_exSubSet :
    Function.IsEventuallyPeriodicSeq (subtractionOutcome exSubSet) := by
  rw [exSubSet_eq_specialSubSet]
  exact isEventuallyPeriodicSeq_subtractionOutcome_specialSubSet
    natSetGt_exSubSet_ten_subset_modOneGtTen

/-- The outcome sequence `subtractionOutcome exSubSet` has minimal eventual period `3`. -/
theorem minimalEventualPeriod_subtractionOutcome_exSubSet :
    Function.minimalEventualPeriod (subtractionOutcome exSubSet) = 3 := by
  rw [exSubSet_eq_specialSubSet]
  exact minimalEventualPeriod_subtractionOutcome_specialSubSet
    natSetGt_exSubSet_ten_subset_modOneGtTen

/-- The outcome sequence `subtractionOutcome exSubSet` has minimal eventual preperiod `6`. -/
theorem minimalEventualPreperiod_subtractionOutcome_exSubSet :
    Function.minimalEventualPreperiod (subtractionOutcome exSubSet) = 6 := by
  rw [exSubSet_eq_specialSubSet]
  exact minimalEventualPreperiod_subtractionOutcome_specialSubSet
    natSetGt_exSubSet_ten_subset_modOneGtTen

/-- **Aperiodicity of the Sprague–Grundy sequence of `exSubSet`**: although `subtractionOutcome
exSubSet` is eventually periodic with period `3` and `subtractionSG exSubSet` is bounded by `4`,
`subtractionSG exSubSet` is not eventually periodic. -/
theorem not_isEventuallyPeriodicSeq_subtractionSG_exSubSet :
    ¬ Function.IsEventuallyPeriodicSeq (subtractionSG exSubSet) := by
  conv =>
    arg 1
    arg 1
    rw [exSubSet_eq_specialSubSet]
  rw [isEventuallyPeriodicSeq_subtractionSG_specialSubSet_iff
    natSetGt_exSubSet_ten_subset_modOneGtTen]
  have hinf : (natSetGt exSubSet 10).Infinite := by
    rw [← specialSubSet_infinite_iff, ← exSubSet_eq_specialSubSet]
    exact exSubSet_infinite
  refine not_isEventuallyPeriodicSeq_setIndicatorBool_of_unbounded_gaps hinf fun G ↦ ?_
  let k : ℕ := G + 3
  have hk_lt : k < 2 ^ k := Nat.lt_two_pow_self
  refine ⟨3 * 2 ^ k - 1, fun j hj hmem ↦ ?_⟩
  rw [natSetGt_exSubSet_ten, Set.mem_ofPred_eq] at hmem
  rcases hmem with ⟨p, hp3, heq⟩
  rcases le_or_gt p k with hpk | hkp
  · have hpow : 2 ^ p ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hpk
    have hpos : 1 ≤ 2 ^ p := Nat.one_le_two_pow
    omega
  · have hpow : 2 ^ (k + 1) ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) hkp
    rw [pow_succ] at hpow
    omega

end Dynamics

/-! ### 3. Section 3 table of first `120` SG values and discrepancy audit -/

section First120Table

/-- Literal `120`-element list of Sprague–Grundy values reported in the source preprint's four-row
(`0+`, `30+`, `60+`, `90+`) display table for `exSubSet`. -/
def printedExampleSGList : List ℕ :=
  [0, 1, 0, 1, 2, 3, 2, 3, 0, 1, 4, 0, 1, 3, 0, 1, 3, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0,
   1, 3, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 3, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0,
   1, 2, 0, 1, 3, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0,
   1, 2, 0, 1, 3, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0]

/-- Definitional unfolding of `printedExampleSGList`. -/
theorem printedExampleSGList_def :
    printedExampleSGList =
      [0, 1, 0, 1, 2, 3, 2, 3, 0, 1, 4, 0, 1, 3, 0, 1, 3, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0,
       1, 3, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 3, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0,
       1, 2, 0, 1, 3, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0,
       1, 2, 0, 1, 3, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0] :=
  rfl

/-- The printed table list `printedExampleSGList` has exact length `120`. -/
@[simp]
theorem printedExampleSGList_length : printedExampleSGList.length = 120 := rfl

/-- Lookup function on `Fin 120` into `printedExampleSGList`. -/
def printedExampleSGTable (u : Fin 120) : ℕ :=
  printedExampleSGList.getD u.1 0

/-- Definitional unfolding of `printedExampleSGTable`. -/
theorem printedExampleSGTable_def (u : Fin 120) :
    printedExampleSGTable u = printedExampleSGList.getD u.1 0 := rfl

/-- Computable closed-form Sprague–Grundy table on `Fin 120` matching `subtractionSG exSubSet u.1`
for every `u : Fin 120`. -/
def correctedExampleSGTable (u : Fin 120) : ℕ :=
  match u.1 with
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | 3 => 1
  | 4 => 2
  | 5 => 3
  | 6 => 2
  | 7 => 3
  | 8 => 0
  | 9 => 1
  | 10 => 4
  | _ =>
    if u.1 % 3 = 2 then 0
    else if u.1 % 3 = 0 then 1
    else if u.1 ∈ ({16, 28, 52, 100} : Finset ℕ) then 3
    else 2

/-- Definitional unfolding of `correctedExampleSGTable`. -/
theorem correctedExampleSGTable_def (u : Fin 120) :
    correctedExampleSGTable u =
      match u.1 with
      | 0 => 0
      | 1 => 1
      | 2 => 0
      | 3 => 1
      | 4 => 2
      | 5 => 3
      | 6 => 2
      | 7 => 3
      | 8 => 0
      | 9 => 1
      | 10 => 4
      | _ =>
        if u.1 % 3 = 2 then 0
        else if u.1 % 3 = 0 then 1
        else if u.1 ∈ ({16, 28, 52, 100} : Finset ℕ) then 3
        else 2 := rfl

/-- On `u < 120`, membership in $S^{\ge 10} + 6$ for `exSubSet` reduces to the four positions
`{16, 28, 52, 100}` because $3 \cdot 2^p + 4 \ge 196$ for all $p \ge 6$. -/
theorem mem_natSetAdd_natSetGe_exSubSet_iff_of_lt_120 {u : ℕ} (hu : u < 120) :
    u ∈ natSetAdd (natSetGe exSubSet 10) 6 ↔ u ∈ ({16, 28, 52, 100} : Finset ℕ) := by
  rw [natSetAdd_natSetGe_exSubSet_ten_six, Set.mem_ofPred_eq]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨p, hp2, rfl⟩
    rcases lt_or_ge p 6 with hp6 | hp6
    · interval_cases p
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    · have hpow : 2 ^ 6 ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) hp6
      omega
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨3, by decide, by decide⟩
    · exact ⟨4, by decide, by decide⟩
    · exact ⟨5, by decide, by decide⟩

/-- **Exact first-`120` Sprague–Grundy evaluation for `exSubSet`**: for every `u : Fin 120`,
`subtractionSG exSubSet u.1` equals `correctedExampleSGTable u`. -/
theorem subtractionSG_exSubSet_fin120 (u : Fin 120) :
    subtractionSG exSubSet u.1 = correctedExampleSGTable u := by
  rcases u with ⟨n, hn_lt⟩
  rcases le_or_gt n 10 with hle | hgt
  · rw [exSubSet_eq_specialSubSet,
      subtractionSG_specialSubSet_le_ten natSetGt_exSubSet_ten_subset_modOneGtTen hle]
    interval_cases n
    · exact subtractionSG_baseFour_zero
    · exact subtractionSG_baseFour_one
    · exact subtractionSG_baseFour_two
    · exact subtractionSG_baseFour_three
    · exact subtractionSG_baseFour_four
    · exact subtractionSG_baseFour_five
    · exact subtractionSG_baseFour_six
    · exact subtractionSG_baseFour_seven
    · exact subtractionSG_baseFour_eight
    · exact subtractionSG_baseFour_nine
    · exact subtractionSG_baseFour_ten
  · have hcorr :
        correctedExampleSGTable ⟨n, hn_lt⟩ =
          if n % 3 = 2 then 0
          else if n % 3 = 0 then 1
          else if n ∈ ({16, 28, 52, 100} : Finset ℕ) then 3
          else 2 := by
      rw [correctedExampleSGTable_def]
      match n, hgt with
      | m + 11, _ => rfl
    have hsg :=
      subtractionSG_specialSubSet_of_ten_lt_natSetAdd natSetGt_exSubSet_ten_subset_modOneGtTen hgt
    rw [← exSubSet_eq_specialSubSet] at hsg
    rw [hsg, hcorr]
    have hmem := mem_natSetAdd_natSetGe_exSubSet_iff_of_lt_120 hn_lt
    by_cases h2 : n % 3 = 2
    · simp only [h2, ↓reduceIte]
    · by_cases h0 : n % 3 = 0
      · simp [h0]
      · by_cases hm : n ∈ ({16, 28, 52, 100} : Finset ℕ)
        · have hm' : n ∈ natSetAdd (natSetGe exSubSet 10) 6 := hmem.mpr hm
          simp only [h2, h0, hm, hm', ↓reduceIte]
        · have hm' : n ∉ natSetAdd (natSetGe exSubSet 10) 6 := mt hmem.mp hm
          simp only [h2, h0, hm, hm', ↓reduceIte]

/-- **Exact discrepancy set of `printedExampleSGTable` on `0 ≤ u < 120`**: `printedExampleSGTable`
differs from `subtractionSG exSubSet` at precisely `{13, 28, 31, 43, 52, 64, 94, 100}`. -/
theorem finset_discrepant_printedExampleSGTable :
    (Finset.univ.filter fun u : Fin 120 ↦
      subtractionSG exSubSet u.1 ≠ printedExampleSGTable u) =
      ({13, 28, 31, 43, 52, 64, 94, 100} : Finset (Fin 120)) := by
  have hcongr :
      (Finset.univ.filter fun u : Fin 120 ↦
        subtractionSG exSubSet u.1 ≠ printedExampleSGTable u) =
      (Finset.univ.filter fun u : Fin 120 ↦
        correctedExampleSGTable u ≠ printedExampleSGTable u) := by
    refine Finset.filter_congr fun u _ ↦ ?_
    rw [subtractionSG_exSubSet_fin120 u]
  rw [hcongr]
  decide

/-- Explicit pointwise Sprague–Grundy and printed-table values at all eight discrepant indices in
`0 ≤ u < 120`. -/
theorem subtractionSG_exSubSet_table_counterexamples :
    subtractionSG exSubSet 13 = 2 ∧ printedExampleSGTable 13 = 3 ∧
    subtractionSG exSubSet 28 = 3 ∧ printedExampleSGTable 28 = 2 ∧
    subtractionSG exSubSet 31 = 2 ∧ printedExampleSGTable 31 = 3 ∧
    subtractionSG exSubSet 43 = 2 ∧ printedExampleSGTable 43 = 3 ∧
    subtractionSG exSubSet 52 = 3 ∧ printedExampleSGTable 52 = 2 ∧
    subtractionSG exSubSet 64 = 2 ∧ printedExampleSGTable 64 = 3 ∧
    subtractionSG exSubSet 94 = 2 ∧ printedExampleSGTable 94 = 3 ∧
    subtractionSG exSubSet 100 = 3 ∧ printedExampleSGTable 100 = 2 := by
  rw [subtractionSG_exSubSet_fin120 ⟨13, by decide⟩,
    subtractionSG_exSubSet_fin120 ⟨28, by decide⟩,
    subtractionSG_exSubSet_fin120 ⟨31, by decide⟩,
    subtractionSG_exSubSet_fin120 ⟨43, by decide⟩,
    subtractionSG_exSubSet_fin120 ⟨52, by decide⟩,
    subtractionSG_exSubSet_fin120 ⟨64, by decide⟩,
    subtractionSG_exSubSet_fin120 ⟨94, by decide⟩,
    subtractionSG_exSubSet_fin120 ⟨100, by decide⟩]
  decide

end First120Table

end Papers.arxiv_2608_17654
