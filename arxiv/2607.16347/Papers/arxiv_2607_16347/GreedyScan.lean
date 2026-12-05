module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dean Matthew Menezes, C. Gregory Plaxton,
   "Moore's Greedy Algorithm for Minimizing the Number of Late Jobs: Structure and
   Implementation", arXiv:2607.16347 (v1), https://arxiv.org/abs/2607.16347. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_16347.Defs
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.List.Infix

import Mathlib.Data.List.Sublists

/-!
# Optimal Job Families, Processing-Time Tiers, and Moore's Greedy Scan

This module formalizes the remaining definitions of Section 2 of
Dean Matthew Menezes and C. Gregory Plaxton, *"Moore's Greedy Algorithm for Minimizing the Number
of Late Jobs: Structure and Implementation"* (`arXiv:2607.16347v1`), under standard Lean axioms:

* **Optimal feasible families**: `rank`, `bigSubsets`, `shortSubsets`, and `shortSubsetsOfCard`.
* **Processing-time tiers and distributions**: `tierLt`, `tierEq`, `tierLe`, and `SameProcDist`
  (preserving cardinality, total processing time, and lower-tier cardinalities).
* **Moore's greedy scan and acceptance prefixes**: `greedySeqAux`, `greedySeq`,
  `greedyAcceptedAux`, `greedyAccepted`, `greedyPrefix`, `greedySets`, and `greedyPrefixSets`.

## Main declarations

* `rank`, `bigSubsets`, `shortSubsets`, `shortSubsetsOfCard`.
* `tierLt`, `tierEq`, `tierLe`, `SameProcDist`.
* `greedySeqAux`, `greedySeq`, `greedyAcceptedAux`, `greedyAccepted`, `greedyPrefix`,
  `greedySets`, `greedyPrefixSets`.

## Source correspondence

In `main.tex` (`arXiv:2607.16347v1`, Section 2
`\label{sec:prelims}`):

* Greedy scan `\mathrm{greedy}(\sigma)` and `\mathrm{greedy}(S)` (`main.tex:373–390, 740–750`):
  `greedySeq`, `greedySets`, `greedyAccepted`, `greedyPrefix`, `greedyPrefixSets`.
* `\mathrm{big}(S)`, `\mathrm{rank}(S)`, `\mathrm{short}(S)`, `\mathrm{short}(S, i)`,
  `S^{< p}`, `S^{= p}`, `S^{\le p}`, and `X \simeq Y` (`main.tex:466–482`):
  `bigSubsets`, `rank`, `shortSubsets`, `shortSubsetsOfCard`, `tierLt`, `tierEq`, `tierLe`,
  `SameProcDist`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2607_16347

/-- Classical decidability of `IsFeasible`. -/
noncomputable instance instDecidablePredIsFeasible : DecidablePred IsFeasible :=
  Classical.decPred IsFeasible

/-! ### 1. Critical Families, Processing-Time Tiers, and Distributions -/

/-- Maximum cardinality `\mathrm{rank}(S)` of a feasible subset of `S`. -/
noncomputable def rank (S : Finset Job) : ℕ :=
  (S.powerset.filter IsFeasible).sup Finset.card

/-- Definitional formula for `rank`. -/
theorem rank_def (S : Finset Job) :
    rank S = (S.powerset.filter IsFeasible).sup Finset.card := by rfl

@[simp] theorem rank_empty : rank ∅ = 0 := by
  rw [rank_def]
  refine le_antisymm (Finset.sup_le fun X hX ↦ ?_) (Nat.zero_le _)
  have hsub : X ⊆ ∅ := Finset.mem_powerset.mp (Finset.mem_filter.mp hX).1
  rw [Finset.subset_empty.mp hsub, Finset.card_empty]

theorem card_le_rank {S X : Finset Job} (hX : X ∈ feasibleSubsets S) : X.card ≤ rank S := by
  rw [mem_feasibleSubsets_iff] at hX
  rw [rank_def]
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hX.1, hX.2⟩)

theorem exists_feasible_card_eq_rank (S : Finset Job) :
    ∃ X ∈ feasibleSubsets S, X.card = rank S := by
  have hne : (S.powerset.filter IsFeasible).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset S), isFeasible_empty⟩⟩
  obtain ⟨X, hX, hmax⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  rw [Finset.mem_filter, Finset.mem_powerset] at hX
  exact ⟨X, mem_feasibleSubsets_iff.mpr hX, hmax.symm⟩

theorem rank_le_card (S : Finset Job) : rank S ≤ S.card := by
  obtain ⟨X, hX, hcard⟩ := exists_feasible_card_eq_rank S
  rw [mem_feasibleSubsets_iff] at hX
  exact hcard ▸ Finset.card_le_card hX.1

theorem rank_mono {S₁ S₂ : Finset Job} (hS : S₁ ⊆ S₂) : rank S₁ ≤ rank S₂ := by
  obtain ⟨X, hX, hcard⟩ := exists_feasible_card_eq_rank S₁
  rw [mem_feasibleSubsets_iff] at hX
  exact hcard ▸ card_le_rank (mem_feasibleSubsets_iff.mpr ⟨hX.1.trans hS, hX.2⟩)

/-- Family `\mathrm{big}(S)` of maximum-cardinality feasible subsets of `S`. -/
def bigSubsets (S : Finset Job) : Set (Finset Job) :=
  {X ∈ feasibleSubsets S | ∀ Y ∈ feasibleSubsets S, Y.card ≤ X.card}

@[simp, grind =] theorem mem_bigSubsets_iff {S X : Finset Job} :
    X ∈ bigSubsets S ↔ X ∈ feasibleSubsets S ∧ X.card = rank S := by
  change (X ∈ feasibleSubsets S ∧ ∀ Y ∈ feasibleSubsets S, Y.card ≤ X.card) ↔ _
  refine ⟨fun ⟨hX, hmax⟩ ↦ ⟨hX, ?_⟩, fun ⟨hX, hcard⟩ ↦ ⟨hX, fun Y hY ↦ hcard ▸ card_le_rank hY⟩⟩
  obtain ⟨B, hB, hBcard⟩ := exists_feasible_card_eq_rank S
  exact le_antisymm (card_le_rank hX) (hBcard ▸ hmax B hB)

theorem bigSubsets_nonempty (S : Finset Job) : (bigSubsets S).Nonempty := by
  obtain ⟨X, hX, hcard⟩ := exists_feasible_card_eq_rank S
  exact ⟨X, mem_bigSubsets_iff.mpr ⟨hX, hcard⟩⟩

/-- Family `\mathrm{short}(S)` of minimum-work maximum-cardinality feasible subsets of `S`. -/
def shortSubsets (S : Finset Job) : Set (Finset Job) :=
  {X ∈ bigSubsets S | ∀ Y ∈ bigSubsets S, work X ≤ work Y}

@[simp, grind =] theorem mem_shortSubsets_iff {S X : Finset Job} :
    X ∈ shortSubsets S ↔ X ∈ bigSubsets S ∧ ∀ Y ∈ bigSubsets S, work X ≤ work Y := by rfl

theorem shortSubsets_nonempty (S : Finset Job) : (shortSubsets S).Nonempty := by
  let B : Finset (Finset Job) :=
    (S.powerset.filter IsFeasible).filter (fun X ↦ X.card = rank S)
  have hBne : B.Nonempty := by
    obtain ⟨X, hX⟩ := bigSubsets_nonempty S
    rw [mem_bigSubsets_iff, mem_feasibleSubsets_iff] at hX
    exact ⟨X, Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hX.1.1, hX.1.2⟩, hX.2⟩⟩
  obtain ⟨X, hX, hmin⟩ := B.exists_min_image work hBne
  rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_powerset] at hX
  rw [Set.Nonempty]
  refine ⟨X, mem_shortSubsets_iff.mpr
    ⟨mem_bigSubsets_iff.mpr ⟨mem_feasibleSubsets_iff.mpr hX.1, hX.2⟩, fun Y hY ↦ hmin Y ?_⟩⟩
  rw [mem_bigSubsets_iff, mem_feasibleSubsets_iff] at hY
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hY.1.1, hY.1.2⟩, hY.2⟩

/-- Family `\mathrm{short}(S, i)` of minimum-work feasible `i`-subsets of `S`. -/
def shortSubsetsOfCard (S : Finset Job) (i : ℕ) : Set (Finset Job) :=
  {X ∈ feasibleSubsets S | X.card = i ∧ ∀ Y ∈ feasibleSubsets S, Y.card = i → work X ≤ work Y}

@[simp, grind =] theorem mem_shortSubsetsOfCard_iff {S : Finset Job} {i : ℕ} {X : Finset Job} :
    X ∈ shortSubsetsOfCard S i ↔
      X ∈ feasibleSubsets S ∧ X.card = i ∧
        ∀ Y ∈ feasibleSubsets S, Y.card = i → work X ≤ work Y := by rfl

theorem shortSubsets_eq_shortSubsetsOfCard (S : Finset Job) :
    shortSubsets S = shortSubsetsOfCard S (rank S) := by
  ext X
  simp only [mem_shortSubsets_iff, mem_bigSubsets_iff, mem_shortSubsetsOfCard_iff]
  tauto

theorem shortSubsetsOfCard_nonempty {S : Finset Job} {i : ℕ} (hi : i ≤ rank S) :
    (shortSubsetsOfCard S i).Nonempty := by
  let F : Finset (Finset Job) :=
    (S.powerset.filter IsFeasible).filter (fun X ↦ X.card = i)
  have hFne : F.Nonempty := by
    obtain ⟨B, hB, hBcard⟩ := exists_feasible_card_eq_rank S
    rw [mem_feasibleSubsets_iff] at hB
    obtain ⟨X, hXB, hXcard⟩ := Finset.exists_subset_card_eq (hBcard ▸ hi)
    exact ⟨X, Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hXB.trans hB.1), hB.2.subset hXB⟩, hXcard⟩⟩
  obtain ⟨X, hX, hmin⟩ := F.exists_min_image work hFne
  rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_powerset] at hX
  refine ⟨X, mem_shortSubsetsOfCard_iff.mpr
    ⟨mem_feasibleSubsets_iff.mpr hX.1, hX.2, fun Y hY hYc ↦ ?_⟩⟩
  rw [mem_feasibleSubsets_iff] at hY
  exact hmin Y (Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hY.1, hY.2⟩, hYc⟩)

/-- Subset `S^{< p}` of jobs in `S` with processing time strictly less than `p`. -/
noncomputable def tierLt (S : Finset Job) (p : ℝ) : Finset Job := S.filter (fun α ↦ α.p < p)

/-- Definitional formula for `tierLt`. -/
theorem tierLt_def (S : Finset Job) (p : ℝ) :
    tierLt S p = S.filter (fun α ↦ α.p < p) := by rfl

@[simp, grind =] theorem mem_tierLt_iff {S : Finset Job} {p : ℝ} {α : Job} :
    α ∈ tierLt S p ↔ α ∈ S ∧ α.p < p := by
  exact Finset.mem_filter

@[simp] theorem tierLt_empty (p : ℝ) : tierLt ∅ p = ∅ := by simp [tierLt_def]

theorem tierLt_subset (S : Finset Job) (p : ℝ) : tierLt S p ⊆ S := by
  rw [tierLt_def]
  exact Finset.filter_subset _ S

/-- Subset `S^{= p}` of jobs in `S` with processing time equal to `p`. -/
noncomputable def tierEq (S : Finset Job) (p : ℝ) : Finset Job := S.filter (fun α ↦ α.p = p)

/-- Definitional formula for `tierEq`. -/
theorem tierEq_def (S : Finset Job) (p : ℝ) :
    tierEq S p = S.filter (fun α ↦ α.p = p) := by rfl

@[simp, grind =] theorem mem_tierEq_iff {S : Finset Job} {p : ℝ} {α : Job} :
    α ∈ tierEq S p ↔ α ∈ S ∧ α.p = p := by
  exact Finset.mem_filter

@[simp] theorem tierEq_empty (p : ℝ) : tierEq ∅ p = ∅ := by simp [tierEq_def]

theorem tierEq_subset (S : Finset Job) (p : ℝ) : tierEq S p ⊆ S := by
  rw [tierEq_def]
  exact Finset.filter_subset _ S

/-- Subset `S^{\le p}` of jobs in `S` with processing time at most `p`. -/
noncomputable def tierLe (S : Finset Job) (p : ℝ) : Finset Job := S.filter (fun α ↦ α.p ≤ p)

/-- Definitional formula for `tierLe`. -/
theorem tierLe_def (S : Finset Job) (p : ℝ) :
    tierLe S p = S.filter (fun α ↦ α.p ≤ p) := by rfl

@[simp, grind =] theorem mem_tierLe_iff {S : Finset Job} {p : ℝ} {α : Job} :
    α ∈ tierLe S p ↔ α ∈ S ∧ α.p ≤ p := by
  exact Finset.mem_filter

@[simp] theorem tierLe_empty (p : ℝ) : tierLe ∅ p = ∅ := by simp [tierLe_def]

theorem tierLe_subset (S : Finset Job) (p : ℝ) : tierLe S p ⊆ S := by
  rw [tierLe_def]
  exact Finset.filter_subset _ S

theorem tierLt_subset_tierLe (S : Finset Job) (p : ℝ) : tierLt S p ⊆ tierLe S p :=
  fun _ hα ↦ mem_tierLe_iff.mpr ⟨(mem_tierLt_iff.mp hα).1, (mem_tierLt_iff.mp hα).2.le⟩

theorem tierEq_subset_tierLe (S : Finset Job) (p : ℝ) : tierEq S p ⊆ tierLe S p :=
  fun _ hα ↦ mem_tierLe_iff.mpr ⟨(mem_tierEq_iff.mp hα).1, (mem_tierEq_iff.mp hα).2.le⟩

theorem tierLt_union_tierEq (S : Finset Job) (p : ℝ) :
    tierLt S p ∪ tierEq S p = tierLe S p := by
  ext α
  simp only [Finset.mem_union, mem_tierLt_iff, mem_tierEq_iff, mem_tierLe_iff]
  constructor
  · rintro (⟨hS, hlt⟩ | ⟨hS, heq⟩)
    · exact ⟨hS, hlt.le⟩
    · exact ⟨hS, heq.le⟩
  · rintro ⟨hS, hle⟩
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact Or.inl ⟨hS, hlt⟩
    · exact Or.inr ⟨hS, heq⟩

theorem disjoint_tierLt_tierEq (S : Finset Job) (p : ℝ) :
    Disjoint (tierLt S p) (tierEq S p) :=
  Finset.disjoint_left.mpr fun _ h1 h2 ↦
    (mem_tierLt_iff.mp h1).2.ne (mem_tierEq_iff.mp h2).2

/-- Two job collections `X` and `Y` have the *same processing-time distribution* (`X \simeq Y`)
if `|(X^{= p})| = |(Y^{= p})|` for every positive real `p`. -/
def SameProcDist (X Y : Finset Job) : Prop :=
  ∀ p : ℝ, 0 < p → (tierEq X p).card = (tierEq Y p).card

/-- Definitional formula for `SameProcDist`. -/
theorem sameProcDist_def (X Y : Finset Job) :
    SameProcDist X Y = (∀ p : ℝ, 0 < p → (tierEq X p).card = (tierEq Y p).card) := by rfl

@[simp, grind =] theorem sameProcDist_iff {X Y : Finset Job} :
    SameProcDist X Y ↔ ∀ p : ℝ, 0 < p → (tierEq X p).card = (tierEq Y p).card := by rfl

theorem SameProcDist.refl (X : Finset Job) : SameProcDist X X := by
  exact fun _ _ ↦ rfl

theorem SameProcDist.symm {X Y : Finset Job} (h : SameProcDist X Y) : SameProcDist Y X := by
  exact fun p hp ↦ (h p hp).symm

theorem SameProcDist.trans {X Y Z : Finset Job} (h1 : SameProcDist X Y)
    (h2 : SameProcDist Y Z) : SameProcDist X Z := by
  exact fun p hp ↦ (h1 p hp).trans (h2 p hp)

theorem SameProcDist.tierEq_card_eq {X Y : Finset Job} (h : SameProcDist X Y) (p : ℝ) :
    (tierEq X p).card = (tierEq Y p).card := by
  by_cases hp : 0 < p
  · exact sameProcDist_iff.mp h p hp
  · have h1 : tierEq X p = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      fun α hα ↦ hp ((mem_tierEq_iff.mp hα).2 ▸ α.hp)
    have h2 : tierEq Y p = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      fun α hα ↦ hp ((mem_tierEq_iff.mp hα).2 ▸ α.hp)
    rw [h1, h2]

private lemma biUnion_tierEq_of_subset_image (Z : Finset Job) {P : Finset ℝ}
    (hP : Z.image Job.p ⊆ P) :
    P.biUnion (tierEq Z) = Z := by
  ext α
  simp only [Finset.mem_biUnion, mem_tierEq_iff]
  exact ⟨fun ⟨_, _, hα, _⟩ ↦ hα, fun hα ↦ ⟨α.p, hP (Finset.mem_image_of_mem _ hα), hα, rfl⟩⟩

private lemma pairwiseDisjoint_tierEq (Z : Finset Job) (P : Set ℝ) :
    Set.PairwiseDisjoint P (tierEq Z) := fun _ _ _ _ hpq ↦
  Finset.disjoint_left.mpr fun _ h1 h2 ↦
    hpq ((mem_tierEq_iff.mp h1).2.symm.trans (mem_tierEq_iff.mp h2).2)

theorem SameProcDist.work_eq {X Y : Finset Job} (h : SameProcDist X Y) : work X = work Y := by
  let P : Finset ℝ := (X ∪ Y).image Job.p
  have hsubX : X.image Job.p ⊆ P := Finset.image_subset_image Finset.subset_union_left
  have hsubY : Y.image Job.p ⊆ P := Finset.image_subset_image Finset.subset_union_right
  have hX : work X = ∑ p ∈ P, (tierEq X p).card • p := by
    rw [work_def]
    conv_lhs => rw [← biUnion_tierEq_of_subset_image X hsubX]
    rw [Finset.sum_biUnion (pairwiseDisjoint_tierEq X P)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_congr rfl fun α hα ↦ (mem_tierEq_iff.mp hα).2, Finset.sum_const]
  have hY : work Y = ∑ p ∈ P, (tierEq Y p).card • p := by
    rw [work_def]
    conv_lhs => rw [← biUnion_tierEq_of_subset_image Y hsubY]
    rw [Finset.sum_biUnion (pairwiseDisjoint_tierEq Y P)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_congr rfl fun α hα ↦ (mem_tierEq_iff.mp hα).2, Finset.sum_const]
  rw [hX, hY]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [h.tierEq_card_eq p]

theorem SameProcDist.card_eq {X Y : Finset Job} (h : SameProcDist X Y) : X.card = Y.card := by
  let P : Finset ℝ := (X ∪ Y).image Job.p
  have hsubX : X.image Job.p ⊆ P := Finset.image_subset_image Finset.subset_union_left
  have hsubY : Y.image Job.p ⊆ P := Finset.image_subset_image Finset.subset_union_right
  have hX : X.card = ∑ p ∈ P, (tierEq X p).card := by
    conv_lhs => rw [← biUnion_tierEq_of_subset_image X hsubX]
    exact Finset.card_biUnion (pairwiseDisjoint_tierEq X P)
  have hY : Y.card = ∑ p ∈ P, (tierEq Y p).card := by
    conv_lhs => rw [← biUnion_tierEq_of_subset_image Y hsubY]
    exact Finset.card_biUnion (pairwiseDisjoint_tierEq Y P)
  rw [hX, hY]
  exact Finset.sum_congr rfl fun p _ ↦ h.tierEq_card_eq p

theorem SameProcDist.tierLt_card_eq {X Y : Finset Job} (h : SameProcDist X Y) (p : ℝ) :
    (tierLt X p).card = (tierLt Y p).card := by
  have hsub : SameProcDist (tierLt X p) (tierLt Y p) := by
    rw [sameProcDist_iff]
    intro q hq
    by_cases hqp : q < p
    · have heq : ∀ Z : Finset Job, tierEq (tierLt Z p) q = tierEq Z q := fun Z ↦ by
        ext α
        simp only [mem_tierEq_iff, mem_tierLt_iff]
        exact ⟨fun ⟨⟨hZ, _⟩, hαq⟩ ↦ ⟨hZ, hαq⟩, fun ⟨hZ, hαq⟩ ↦ ⟨⟨hZ, hαq ▸ hqp⟩, hαq⟩⟩
      rw [heq X, heq Y]
      exact sameProcDist_iff.mp h q hq
    · have hempty : ∀ Z : Finset Job, tierEq (tierLt Z p) q = ∅ := fun Z ↦
        Finset.eq_empty_iff_forall_notMem.mpr fun α hα ↦ by
          have hm := mem_tierEq_iff.mp hα
          have hlt := (mem_tierLt_iff.mp hm.1).2
          exact hqp (hm.2 ▸ hlt)
      rw [hempty X, hempty Y]
  exact hsub.card_eq

/-! ### 2. Moore's Greedy Algorithm and Acceptance Prefixes -/

/-- Auxiliary accumulator for Moore's greedy algorithm starting from an initial feasible
job-set `X` along a list `σ`. -/
noncomputable def greedySeqAux (X : Finset Job) : List Job → Finset Job
  | [] => X
  | α :: σ => greedySeqAux (if IsFeasible (insert α X) then insert α X else X) σ

@[simp, grind =] theorem greedySeqAux_nil (X : Finset Job) : greedySeqAux X [] = X := by rfl

@[simp, grind =] theorem greedySeqAux_cons (X : Finset Job) (α : Job) (σ : List Job) :
    greedySeqAux X (α :: σ) =
      greedySeqAux (if IsFeasible (insert α X) then insert α X else X) σ := by rfl

/-- Output `\mathrm{greedy}(\sigma)` of Moore's greedy algorithm on job sequence `σ`. -/
noncomputable def greedySeq (σ : List Job) : Finset Job := greedySeqAux ∅ σ

/-- Definitional formula for `greedySeq`. -/
theorem greedySeq_def (σ : List Job) : greedySeq σ = greedySeqAux ∅ σ := by rfl

@[simp] theorem greedySeq_nil : greedySeq [] = ∅ := by rfl

theorem greedySeqAux_append (X : Finset Job) (σ₁ σ₂ : List Job) :
    greedySeqAux X (σ₁ ++ σ₂) = greedySeqAux (greedySeqAux X σ₁) σ₂ := by
  induction σ₁ generalizing X with
  | nil => rfl
  | cons α τ ih => simp [ih]

theorem greedySeq_append (σ₁ σ₂ : List Job) :
    greedySeq (σ₁ ++ σ₂) = greedySeqAux (greedySeq σ₁) σ₂ := by
  rw [greedySeq_def, greedySeq_def]
  exact greedySeqAux_append ∅ σ₁ σ₂

theorem subset_greedySeqAux (X : Finset Job) (σ : List Job) : X ⊆ greedySeqAux X σ := by
  induction σ generalizing X with
  | nil => exact fun _ h ↦ h
  | cons α τ ih =>
    rw [greedySeqAux_cons]
    split_ifs
    · exact (Finset.subset_insert α X).trans (ih _)
    · exact ih X

theorem greedySeqAux_subset_union (X : Finset Job) (σ : List Job) :
    greedySeqAux X σ ⊆ X ∪ σ.toFinset := by
  induction σ generalizing X with
  | nil => simp
  | cons α τ ih =>
    rw [greedySeqAux_cons]
    split_ifs
    · refine (ih (insert α X)).trans fun β hβ ↦ ?_
      simp only [Finset.mem_union, Finset.mem_insert, List.toFinset_cons] at hβ ⊢
      tauto
    · refine (ih X).trans fun β hβ ↦ ?_
      simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert] at hβ ⊢
      tauto

theorem greedySeq_subset (σ : List Job) : greedySeq σ ⊆ σ.toFinset := by
  rw [greedySeq_def]
  exact (greedySeqAux_subset_union ∅ σ).trans (by simp)

theorem greedySeq_prefix_subset {σ₁ σ₂ : List Job} (hpref : σ₁ <+: σ₂) :
    greedySeq σ₁ ⊆ greedySeq σ₂ := by
  obtain ⟨τ, rfl⟩ := hpref
  rw [greedySeq_append]
  exact subset_greedySeqAux _ τ

theorem isFeasible_greedySeqAux {X : Finset Job} (hX : IsFeasible X) (σ : List Job) :
    IsFeasible (greedySeqAux X σ) := by
  induction σ generalizing X with
  | nil => exact hX
  | cons α τ ih =>
    rw [greedySeqAux_cons]
    split_ifs with h
    · exact ih h
    · exact ih hX

theorem isFeasible_greedySeq (σ : List Job) : IsFeasible (greedySeq σ) := by
  rw [greedySeq_def]
  exact isFeasible_greedySeqAux isFeasible_empty σ

theorem greedySeq_mem_feasibleSubsets {S : Finset Job} {σ : List Job} (hsched : IsSchedule S σ) :
    greedySeq σ ∈ feasibleSubsets S :=
  mem_feasibleSubsets_iff.mpr
    ⟨(greedySeq_subset σ).trans (by rw [hsched.toFinset_eq]), isFeasible_greedySeq σ⟩

theorem mem_greedySeqAux_iff_of_disjoint {X : Finset Job} {σ₁ σ₂ : List Job} {α : Job}
    (hnodup : (σ₁ ++ α :: σ₂).Nodup) (hdisj : Disjoint X (σ₁ ++ α :: σ₂).toFinset) :
    α ∈ greedySeqAux X (σ₁ ++ α :: σ₂) ↔ IsFeasible (insert α (greedySeqAux X σ₁)) := by
  have hα_notMem_X : α ∉ X := Finset.disjoint_right.mp hdisj (by simp)
  have hα_notMem_σ₁ : α ∉ σ₁ := by
    rw [List.nodup_append] at hnodup
    exact fun h ↦ hnodup.2.2 α h α List.mem_cons_self rfl
  have hα_notMem_prev : α ∉ greedySeqAux X σ₁ := by
    intro h
    have h1 := greedySeqAux_subset_union X σ₁ h
    rw [Finset.mem_union, List.mem_toFinset] at h1
    exact h1.elim hα_notMem_X hα_notMem_σ₁
  have hα_notMem_σ₂ : α ∉ σ₂ := by
    rw [List.nodup_append, List.nodup_cons] at hnodup
    exact hnodup.2.1.1
  rw [greedySeqAux_append, greedySeqAux_cons]
  split_ifs with hFeas
  · exact iff_of_true (subset_greedySeqAux (insert α (greedySeqAux X σ₁)) σ₂
      (Finset.mem_insert_self _ _)) hFeas
  · refine iff_of_false (fun hmem ↦ ?_) hFeas
    have hsub := greedySeqAux_subset_union (greedySeqAux X σ₁) σ₂ hmem
    rw [Finset.mem_union, List.mem_toFinset] at hsub
    exact hsub.elim hα_notMem_prev hα_notMem_σ₂

theorem mem_greedySeq_iff_of_split {σ₁ σ₂ : List Job} {α : Job}
    (hnodup : (σ₁ ++ α :: σ₂).Nodup) :
    α ∈ greedySeq (σ₁ ++ α :: σ₂) ↔ IsFeasible (insert α (greedySeq σ₁)) := by
  rw [greedySeq_def, greedySeq_def]
  exact mem_greedySeqAux_iff_of_disjoint hnodup (Finset.disjoint_empty_left _)

/-- Every greedy output `greedySeq σ` on a schedule `σ` of `S` is inclusion-maximal among
feasible subsets of `S`. -/
theorem eq_of_greedySeq_subset_of_isFeasible {S Z : Finset Job} {σ : List Job}
    (hsched : IsSchedule S σ) (hsub : greedySeq σ ⊆ Z) (hZS : Z ⊆ S) (hZ : IsFeasible Z) :
    greedySeq σ = Z := by
  by_contra hne
  have hex : ∃ α ∈ Z, α ∉ greedySeq σ := by
    by_contra! hall
    exact hne (Finset.Subset.antisymm hsub hall)
  obtain ⟨α, hαZ, hαG⟩ := hex
  have hασ : α ∈ σ := (hsched.mem_iff α).mpr (hZS hαZ)
  obtain ⟨σ₁, σ₂, hsplit⟩ := List.append_of_mem hασ
  rw [hsplit] at hαG
  have hnodup : (σ₁ ++ α :: σ₂).Nodup := hsplit ▸ hsched.nodup
  have hnotFeas : ¬ IsFeasible (insert α (greedySeq σ₁)) :=
    fun hF ↦ hαG ((mem_greedySeq_iff_of_split hnodup).mpr hF)
  have hins_sub : insert α (greedySeq σ₁) ⊆ Z := by
    refine Finset.insert_subset hαZ ?_
    exact (greedySeq_prefix_subset ⟨α :: σ₂, hsplit.symm⟩).trans hsub
  exact hnotFeas (hZ.subset hins_sub)

/-- Auxiliary ordered list of jobs accepted by Moore's greedy algorithm starting from `X`. -/
noncomputable def greedyAcceptedAux (X : Finset Job) : List Job → List Job
  | [] => []
  | α :: σ =>
    if IsFeasible (insert α X) then
      α :: greedyAcceptedAux (insert α X) σ
    else
      greedyAcceptedAux X σ

@[simp, grind =] theorem greedyAcceptedAux_nil (X : Finset Job) :
    greedyAcceptedAux X [] = [] := by rfl

@[simp, grind =] theorem greedyAcceptedAux_cons (X : Finset Job) (α : Job) (σ : List Job) :
    greedyAcceptedAux X (α :: σ) =
      if IsFeasible (insert α X) then α :: greedyAcceptedAux (insert α X) σ
      else greedyAcceptedAux X σ := by rfl

/-- Ordered list of jobs accepted by Moore's greedy algorithm on `σ`. -/
noncomputable def greedyAccepted (σ : List Job) : List Job :=
  greedyAcceptedAux ∅ σ

/-- Definitional formula for `greedyAccepted`. -/
theorem greedyAccepted_def (σ : List Job) : greedyAccepted σ = greedyAcceptedAux ∅ σ := by rfl

@[simp] theorem greedyAccepted_nil : greedyAccepted [] = [] := by rfl

theorem greedyAcceptedAux_sublist (X : Finset Job) (σ : List Job) :
    (greedyAcceptedAux X σ).Sublist σ := by
  induction σ generalizing X with
  | nil => exact List.Sublist.slnil
  | cons α τ ih =>
    rw [greedyAcceptedAux_cons]
    split_ifs
    · exact (ih (insert α X)).cons_cons α
    · exact (ih X).cons α

theorem greedyAccepted_sublist (σ : List Job) : (greedyAccepted σ).Sublist σ := by
  rw [greedyAccepted_def]
  exact greedyAcceptedAux_sublist ∅ σ

theorem nodup_greedyAcceptedAux {X : Finset Job} {σ : List Job} (h : σ.Nodup) :
    (greedyAcceptedAux X σ).Nodup :=
  h.sublist (greedyAcceptedAux_sublist X σ)

theorem nodup_greedyAccepted {σ : List Job} (h : σ.Nodup) : (greedyAccepted σ).Nodup := by
  rw [greedyAccepted_def]
  exact nodup_greedyAcceptedAux h

theorem toFinset_greedyAcceptedAux {X : Finset Job} {σ : List Job} (hnodup : σ.Nodup)
    (hdisj : Disjoint X σ.toFinset) :
    (greedyAcceptedAux X σ).toFinset = greedySeqAux X σ \ X := by
  induction σ generalizing X with
  | nil => simp
  | cons α τ ih =>
    rw [List.nodup_cons] at hnodup
    have hαX : α ∉ X := Finset.disjoint_right.mp hdisj (by simp)
    have hdisjτ : Disjoint X τ.toFinset :=
      hdisj.mono_right (fun x hx ↦ by simp [hx])
    rw [greedyAcceptedAux_cons, greedySeqAux_cons]
    split_ifs with hFeas
    · have hdisj_ins : Disjoint (insert α X) τ.toFinset :=
        Finset.disjoint_insert_left.mpr ⟨List.mem_toFinset.not.mpr hnodup.1, hdisjτ⟩
      rw [List.toFinset_cons, ih hnodup.2 hdisj_ins]
      ext β
      simp only [Finset.mem_insert, Finset.mem_sdiff]
      constructor
      · rintro (hβα | ⟨h1, h2⟩)
        · rw [hβα]
          exact ⟨subset_greedySeqAux (insert α X) τ (Finset.mem_insert_self α X), hαX⟩
        · exact ⟨h1, fun hX ↦ h2 (Or.inr hX)⟩
      · rintro ⟨h1, h2⟩
        by_cases hβα : β = α
        · exact Or.inl hβα
        · exact Or.inr ⟨h1, fun hmem ↦ hmem.elim hβα h2⟩
    · exact ih hnodup.2 hdisjτ

theorem toFinset_greedyAccepted {σ : List Job} (hnodup : σ.Nodup) :
    (greedyAccepted σ).toFinset = greedySeq σ := by
  rw [greedyAccepted_def, greedySeq_def,
    toFinset_greedyAcceptedAux hnodup (Finset.disjoint_empty_left _), Finset.sdiff_empty]

theorem length_greedyAccepted {σ : List Job} (hnodup : σ.Nodup) :
    (greedyAccepted σ).length = (greedySeq σ).card := by
  rw [← List.toFinset_card_of_nodup (nodup_greedyAccepted hnodup), toFinset_greedyAccepted hnodup]

/-- Set `\mathrm{greedy}(\sigma, i)` of the first `i` jobs accepted by Moore's greedy algorithm on
sequence `σ`. -/
noncomputable def greedyPrefix (σ : List Job) (i : ℕ) : Finset Job :=
  ((greedyAccepted σ).take i).toFinset

/-- Definitional formula for `greedyPrefix`. -/
theorem greedyPrefix_def (σ : List Job) (i : ℕ) :
    greedyPrefix σ i = ((greedyAccepted σ).take i).toFinset := by rfl

@[simp] theorem greedyPrefix_zero (σ : List Job) : greedyPrefix σ 0 = ∅ := by
  simp [greedyPrefix_def]

theorem greedyPrefix_subset (σ : List Job) (i : ℕ) :
    greedyPrefix σ i ⊆ (greedyAccepted σ).toFinset := by
  intro α hα
  rw [greedyPrefix_def, List.mem_toFinset] at hα
  exact List.mem_toFinset.mpr (List.mem_of_mem_take hα)

theorem greedyPrefix_subset_greedySeq {σ : List Job} (hnodup : σ.Nodup) (i : ℕ) :
    greedyPrefix σ i ⊆ greedySeq σ := by
  rw [← toFinset_greedyAccepted hnodup]
  exact greedyPrefix_subset σ i

theorem card_greedyPrefix {σ : List Job} (hnodup : σ.Nodup) {i : ℕ}
    (hi : i ≤ (greedySeq σ).card) :
    (greedyPrefix σ i).card = i := by
  have hnodup_take : ((greedyAccepted σ).take i).Nodup :=
    (nodup_greedyAccepted hnodup).sublist (List.take_sublist i _)
  rw [greedyPrefix_def, List.toFinset_card_of_nodup hnodup_take, List.length_take,
    length_greedyAccepted hnodup, min_eq_left hi]

theorem greedyPrefix_eq_self {σ : List Job} (hnodup : σ.Nodup) {i : ℕ}
    (hi : (greedySeq σ).card ≤ i) :
    greedyPrefix σ i = greedySeq σ := by
  rw [greedyPrefix_def, List.take_of_length_le ((length_greedyAccepted hnodup).trans_le hi),
    toFinset_greedyAccepted hnodup]

private lemma exists_prefix_greedySeqAux_eq_take (X : Finset Job) (σ : List Job) (i : ℕ)
    (hi : i ≤ (greedyAcceptedAux X σ).length) :
    ∃ σ' : List Job, σ' <+: σ ∧
      greedySeqAux X σ' = X ∪ ((greedyAcceptedAux X σ).take i).toFinset := by
  induction σ generalizing X i with
  | nil =>
    rw [greedyAcceptedAux_nil, List.length_nil, Nat.le_zero] at hi
    subst hi
    exact ⟨[], List.nil_prefix, by simp⟩
  | cons α τ ih =>
    by_cases hFeas : IsFeasible (insert α X)
    · rw [greedyAcceptedAux_cons, ite_eq_left_iff.mpr fun h ↦ absurd hFeas h] at hi ⊢
      cases i with
      | zero =>
        exact ⟨[], List.nil_prefix, by simp⟩
      | succ j =>
        rw [List.length_cons, Nat.succ_le_succ_iff] at hi
        obtain ⟨τ', hτ'pref, hτ'eq⟩ := ih (insert α X) j hi
        refine ⟨α :: τ', List.cons_prefix_cons.mpr ⟨rfl, hτ'pref⟩, ?_⟩
        rw [greedySeqAux_cons, ite_eq_left_iff.mpr fun h ↦ absurd hFeas h, hτ'eq]
        ext β
        simp only [List.take_succ_cons, List.toFinset_cons, Finset.mem_union, Finset.mem_insert]
        tauto
    · rw [greedyAcceptedAux_cons, ite_eq_right_iff.mpr fun h ↦ absurd h hFeas] at hi ⊢
      obtain ⟨τ', hτ'pref, hτ'eq⟩ := ih X i hi
      refine ⟨α :: τ', List.cons_prefix_cons.mpr ⟨rfl, hτ'pref⟩, ?_⟩
      rw [greedySeqAux_cons, ite_eq_right_iff.mpr fun h ↦ absurd h hFeas, hτ'eq]

/-- Every acceptance prefix `greedyPrefix σ i` (`i ≤ (greedySeq σ).card`) equals `greedySeq σ'`
for some list prefix `σ' <+: σ`. -/
theorem exists_prefix_greedySeq_eq_greedyPrefix {σ : List Job} (hnodup : σ.Nodup) {i : ℕ}
    (hi : i ≤ (greedySeq σ).card) :
    ∃ σ' : List Job, σ' <+: σ ∧ greedySeq σ' = greedyPrefix σ i := by
  rw [← length_greedyAccepted hnodup, greedyAccepted_def] at hi
  obtain ⟨σ', hpref, heq⟩ := exists_prefix_greedySeqAux_eq_take ∅ σ i hi
  refine ⟨σ', hpref, ?_⟩
  rw [greedySeq_def, greedyPrefix_def, greedyAccepted_def, heq, Finset.empty_union]

/-- Family `\mathrm{greedy}(S) = \{\mathrm{greedy}(\sigma) \mid \sigma \in \mathrm{sjf}(S)\}` of all
outputs of Moore's greedy algorithm over SJF schedules of `S`. -/
noncomputable def greedySets (S : Finset Job) : Set (Finset Job) :=
  {X | ∃ σ ∈ sjfSet S, X = greedySeq σ}

@[simp, grind =] theorem mem_greedySets_iff {S X : Finset Job} :
    X ∈ greedySets S ↔ ∃ σ ∈ sjfSet S, X = greedySeq σ := by rfl

theorem greedySets_nonempty (S : Finset Job) : (greedySets S).Nonempty := by
  obtain ⟨σ, hσ⟩ := sjfSet_nonempty S
  exact ⟨greedySeq σ, mem_greedySets_iff.mpr ⟨σ, hσ, rfl⟩⟩

theorem subset_of_mem_greedySets {S X : Finset Job} (hX : X ∈ greedySets S) : X ⊆ S := by
  obtain ⟨σ, hσ, rfl⟩ := mem_greedySets_iff.mp hX
  exact (greedySeq_subset σ).trans (by rw [(mem_sjfSet_iff.mp hσ).1.toFinset_eq])

theorem isFeasible_of_mem_greedySets {S X : Finset Job} (hX : X ∈ greedySets S) : IsFeasible X := by
  obtain ⟨σ, _, rfl⟩ := mem_greedySets_iff.mp hX
  exact isFeasible_greedySeq σ

theorem mem_feasibleSubsets_of_mem_greedySets {S X : Finset Job} (hX : X ∈ greedySets S) :
    X ∈ feasibleSubsets S :=
  mem_feasibleSubsets_iff.mpr ⟨subset_of_mem_greedySets hX, isFeasible_of_mem_greedySets hX⟩

/-- Family `\mathrm{greedy}(S, i) = \{\mathrm{greedy}(\sigma, i) \mid \sigma \in \mathrm{sjf}(S)\}`
of all `i`-element acceptance prefixes over SJF schedules of `S`. -/
noncomputable def greedyPrefixSets (S : Finset Job) (i : ℕ) : Set (Finset Job) :=
  {X | ∃ σ ∈ sjfSet S, X = greedyPrefix σ i}

@[simp, grind =] theorem mem_greedyPrefixSets_iff {S X : Finset Job} {i : ℕ} :
    X ∈ greedyPrefixSets S i ↔ ∃ σ ∈ sjfSet S, X = greedyPrefix σ i := by rfl

end Papers.arxiv_2607_16347
