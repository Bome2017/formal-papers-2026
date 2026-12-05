module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Dolatkhah, Hossein Hashemi Doulabi,
   Walter Rei, Michel Gendreau, "A Reinforcement-learning-based Column Generation Algorithm for
   Integrated Operating Room Planning and Scheduling", arXiv:2604.22977 (v1),
   https://arxiv.org/abs/2604.22977. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_22977.Formulations
public import Papers.arxiv_2604_22977.GeneticOperators
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Sort

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hybrid RGA-CG Chromosomes, First-Fit Decoder, Local Search, and Dynamic Bandit

Formalizes the Hybrid RGA-CG priority dispatching rules, Phase 1/2 chromosome representations and
genetic operator actions, constructive greedy first-fit decoder, daily operating-room cap
local-search enhancement, roulette-wheel parent selection, and Dynamic Multi-Armed Bandit (D-MAB)
adaptive operator selection over `CrossoverOp` and `MutationOp` for IORPS.

## Main declarations

- `Papers.arxiv_2604_22977.dueDateDurationLe`, `Papers.arxiv_2604_22977.initialSortedSurgeries`,
  `Papers.arxiv_2604_22977.lptLe`, `Papers.arxiv_2604_22977.sptLe`,
  `Papers.arxiv_2604_22977.eddLe`, `Papers.arxiv_2604_22977.lptEddLe`
- `Papers.arxiv_2604_22977.Phase1Chromosome`, `Papers.arxiv_2604_22977.Phase2Chromosome`,
  `Papers.arxiv_2604_22977.Phase1Chromosome.crossover`,
  `Papers.arxiv_2604_22977.Phase1Chromosome.mutate`,
  `Papers.arxiv_2604_22977.Phase2Chromosome.crossover`,
  `Papers.arxiv_2604_22977.Phase2Chromosome.mutate`
- `Papers.arxiv_2604_22977.FirstFitSchedule`, `Papers.arxiv_2604_22977.firstFitSchedule`,
  `Papers.arxiv_2604_22977.firstFitSchedule_greedy_unscheduled`,
  `Papers.arxiv_2604_22977.capDayRoomsProblem`,
  `Papers.arxiv_2604_22977.capDayRooms_toPMIORPSSchedule`
- `Papers.arxiv_2604_22977.meanConfidenceBound`, `Papers.arxiv_2604_22977.ucbScore`,
  `Papers.arxiv_2604_22977.normalizedMCB`, `Papers.arxiv_2604_22977.crossoverNormalizedMCB`,
  `Papers.arxiv_2604_22977.mutationNormalizedMCB`, `Papers.arxiv_2604_22977.rouletteProb`,
  `Papers.arxiv_2604_22977.exists_max_crossover_ucb`,
  `Papers.arxiv_2604_22977.exists_max_mutation_ucb`, `Papers.arxiv_2604_22977.dominatesByHalf`

## Source correspondence

- `main.tex` (`arXiv:2604.22977v1`): Section 6.2,
  Section 6.3 (`\label{Hybrid_RL_GA}`, Eq. `\ref{Eq_44}`), Section 7.4.1 (Eq. `\ref{Eq_45}` and
  benchmark rules), Appendix B, and Appendix D.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_22977

open Optimization (IsBinary)

/-! ### 1. Priority dispatch rules, chromosomes, and genetic operator actions -/

section ProblemHeuristics

variable {ι σ δ ρ : Type*} [DecidableEq ι] [LinearOrder δ]

private lemma sum_startSlots_ite {s : Finset ℕ} {a : Option (δ × ℕ)} {d : δ} :
    (∑ t' ∈ s, if a = some (d, t') then (1 : ℝ) else 0) =
      if ∃ t' ∈ s, a = some (d, t') then 1 else 0 := by
  cases a with
  | none => simp
  | some dt =>
    rcases dt with ⟨d₀, t₀⟩; by_cases hd : d₀ = d
    · subst hd
      have hEq : (∑ t' ∈ s, if some (d₀, t₀) = some (d₀, t') then (1 : ℝ) else 0) =
          ∑ t' ∈ s, if t₀ = t' then (1 : ℝ) else 0 := Finset.sum_congr rfl fun _ _ ↦ by simp
      rw [hEq, Finset.sum_ite_eq]; split_ifs <;> simp_all
    · simp [hd]

/-- Lexicographic priority order by earliest due date (`EDD`) and shortest duration (`SPT`). -/
def dueDateDurationLe (P : IORPSProblem ι σ δ ρ) (i j : ι) : Bool :=
  decide (P.dueDate i < P.dueDate j ∨ (P.dueDate i = P.dueDate j ∧ P.duration i ≤ P.duration j))
@[simp, grind =] lemma dueDateDurationLe_iff (P : IORPSProblem ι σ δ ρ) (i j : ι) :
    dueDateDurationLe P i j = true ↔
      P.dueDate i < P.dueDate j ∨ (P.dueDate i = P.dueDate j ∧ P.duration i ≤ P.duration j) :=
  decide_eq_true_iff
/-- Reflexivity of `dueDateDurationLe`. -/
theorem dueDateDurationLe_refl (P : IORPSProblem ι σ δ ρ) (i : ι) :
    dueDateDurationLe P i i = true := by simp
/-- Totality of `dueDateDurationLe`. -/
theorem dueDateDurationLe_total (P : IORPSProblem ι σ δ ρ) (i j : ι) :
    dueDateDurationLe P i j = true ∨ dueDateDurationLe P j i = true := by
  simp only [dueDateDurationLe_iff]
  rcases lt_trichotomy (P.dueDate i) (P.dueDate j) with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · exact (le_total (P.duration i) (P.duration j)).imp (fun h ↦ Or.inr ⟨heq, h⟩)
      (fun h ↦ Or.inr ⟨heq.symm, h⟩)
  · exact Or.inr (Or.inl hgt)
/-- Transitivity of `dueDateDurationLe`. -/
theorem dueDateDurationLe_trans (P : IORPSProblem ι σ δ ρ) {i j k : ι}
    (hij : dueDateDurationLe P i j = true) (hjk : dueDateDurationLe P j k = true) :
    dueDateDurationLe P i k = true := by
  simp only [dueDateDurationLe_iff] at hij hjk ⊢
  rcases hij with h1 | ⟨e1, d1⟩ <;> rcases hjk with h2 | ⟨e2, d2⟩
  · exact Or.inl (lt_trans h1 h2)
  · exact Or.inl (e2 ▸ h1)
  · exact Or.inl (e1 ▸ h2)
  · exact Or.inr ⟨e1.trans e2, le_trans d1 d2⟩

/-- Initial surgery list sorted by `dueDateDurationLe`. -/
noncomputable def initialSortedSurgeries (P : IORPSProblem ι σ δ ρ) : List ι :=
  P.allSurgeries.toList.mergeSort (dueDateDurationLe P)
/-- `initialSortedSurgeries P` is a permutation of `P.allSurgeries.toList`. -/
theorem initialSortedSurgeries_perm (P : IORPSProblem ι σ δ ρ) :
    (initialSortedSurgeries P).Perm P.allSurgeries.toList :=
  List.mergeSort_perm P.allSurgeries.toList (dueDateDurationLe P)
/-- `initialSortedSurgeries P` has no duplicate entries. -/
theorem initialSortedSurgeries_nodup (P : IORPSProblem ι σ δ ρ) :
    (initialSortedSurgeries P).Nodup :=
  (initialSortedSurgeries_perm P).nodup_iff.mpr P.allSurgeries.nodup_toList

/-- Longest Processing Time (`LPT`) comparator ordering surgeries by decreasing duration. -/
def lptLe (P : IORPSProblem ι σ δ ρ) (i j : ι) : Bool := decide (P.duration j ≤ P.duration i)
/-- Shortest Processing Time (`SPT`) comparator ordering surgeries by increasing duration. -/
def sptLe (P : IORPSProblem ι σ δ ρ) (i j : ι) : Bool := decide (P.duration i ≤ P.duration j)
/-- Earliest Due Date (`EDD`) comparator ordering surgeries by nondecreasing due date. -/
def eddLe (P : IORPSProblem ι σ δ ρ) (i j : ι) : Bool := decide (P.dueDate i ≤ P.dueDate j)
/-- Hybrid `LPT/EDD` comparator ordering by earliest due date with longer-duration tie-break. -/
def lptEddLe (P : IORPSProblem ι σ δ ρ) (i j : ι) : Bool :=
  decide (P.dueDate i < P.dueDate j ∨ (P.dueDate i = P.dueDate j ∧ P.duration j ≤ P.duration i))
/-- Totality and transitivity of the benchmark priority comparators `lptLe`, `sptLe`, `eddLe`, and
`lptEddLe`, together with `List.mergeSort` permutation and duplicate-freeness preservation. -/
theorem benchmarkPriorityRules_spec (P : IORPSProblem ι σ δ ρ) (le : ι → ι → Bool) :
    ((P.allSurgeries.toList.mergeSort le).Perm P.allSurgeries.toList ∧
      (P.allSurgeries.toList.mergeSort le).Nodup) ∧
    (∀ i j, lptLe P i j = true ∨ lptLe P j i = true) ∧
    (∀ i j, sptLe P i j = true ∨ sptLe P j i = true) ∧
    (∀ i j, eddLe P i j = true ∨ eddLe P j i = true) ∧
    (∀ i j, lptEddLe P i j = true ∨ lptEddLe P j i = true) ∧
    (∀ {i j k}, lptEddLe P i j = true → lptEddLe P j k = true → lptEddLe P i k = true) := by
  have hPerm := List.mergeSort_perm P.allSurgeries.toList le
  refine ⟨⟨hPerm, hPerm.nodup_iff.mpr P.allSurgeries.nodup_toList⟩,
    fun i j ↦ by simp only [lptLe, decide_eq_true_iff]; exact le_total _ _,
    fun i j ↦ by simp only [sptLe, decide_eq_true_iff]; exact le_total _ _,
    fun i j ↦ by simp only [eddLe, decide_eq_true_iff]; exact le_total _ _,
    fun i j ↦ ?_, fun hij hjk ↦ ?_⟩
  · simp only [lptEddLe, decide_eq_true_iff]
    rcases lt_trichotomy (P.dueDate i) (P.dueDate j) with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · exact (le_total (P.duration j) (P.duration i)).imp (fun h ↦ Or.inr ⟨heq, h⟩)
        (fun h ↦ Or.inr ⟨heq.symm, h⟩)
    · exact Or.inr (Or.inl hgt)
  · simp only [lptEddLe, decide_eq_true_iff] at hij hjk ⊢
    rcases hij with h1 | ⟨e1, d1⟩ <;> rcases hjk with h2 | ⟨e2, d2⟩
    · exact Or.inl (lt_trans h1 h2)
    · exact Or.inl (e2 ▸ h1)
    · exact Or.inl (e1 ▸ h2)
    · exact Or.inr ⟨e1.trans e2, le_trans d2 d1⟩

/-- Phase 1 RGA chromosome with separate mandatory and elective surgery permutations. -/
structure Phase1Chromosome (P : IORPSProblem ι σ δ ρ) where
  /-- Ordered permutation list of mandatory surgeries `I₁`. -/ mandatoryList : List ι
  /-- Ordered permutation list of elective surgeries `I₂`. -/ electiveList : List ι
  /-- Evaluated objective/fitness value of the chromosome. -/ fitness : ℝ
  /-- `mandatoryList` permutes `P.mandatory.toList`. -/
  mandatory_perm : mandatoryList.Perm P.mandatory.toList
  /-- `electiveList` permutes `P.elective.toList`. -/
  elective_perm : electiveList.Perm P.elective.toList
/-- Mandatory surgery list of a Phase 1 chromosome is duplicate-free. -/
theorem Phase1Chromosome.mandatory_nodup {P : IORPSProblem ι σ δ ρ} (c : Phase1Chromosome P) :
    c.mandatoryList.Nodup := c.mandatory_perm.nodup_iff.mpr P.mandatory.nodup_toList
/-- Elective surgery list of a Phase 1 chromosome is duplicate-free. -/
theorem Phase1Chromosome.elective_nodup {P : IORPSProblem ι σ δ ρ} (c : Phase1Chromosome P) :
    c.electiveList.Nodup := c.elective_perm.nodup_iff.mpr P.elective.nodup_toList

/-- Phase 2 RGA chromosome with a single integrated permutation of `I = I₁ ∪ I₂`. -/
structure Phase2Chromosome (P : IORPSProblem ι σ δ ρ) where
  /-- Integrated ordered permutation list of `I = I₁ ∪ I₂`. -/ surgeryList : List ι
  /-- Evaluated objective/fitness value of the chromosome. -/ fitness : ℝ
  /-- `surgeryList` permutes `P.allSurgeries.toList`. -/
  surgery_perm : surgeryList.Perm P.allSurgeries.toList
/-- Phase 2 chromosome list is duplicate-free. -/
theorem Phase2Chromosome.nodup {P : IORPSProblem ι σ δ ρ} (c : Phase2Chromosome P) :
    c.surgeryList.Nodup := c.surgery_perm.nodup_iff.mpr P.allSurgeries.nodup_toList
/-- Every surgery in a Phase 2 chromosome belongs to `P.allSurgeries`. -/
theorem Phase2Chromosome.mem_allSurgeries {P : IORPSProblem ι σ δ ρ} (c : Phase2Chromosome P)
    {i : ι} (hi : i ∈ c.surgeryList) : i ∈ P.allSurgeries :=
  Finset.mem_toList.mp (c.surgery_perm.mem_iff.mp hi)
/-- Transition from Phase 1 to Phase 2 by concatenating mandatory and elective lists. -/
def Phase1Chromosome.toPhase2 {P : IORPSProblem ι σ δ ρ} (c : Phase1Chromosome P) :
    Phase2Chromosome P where
  surgeryList := c.mandatoryList ++ c.electiveList; fitness := c.fitness
  surgery_perm := by
    rw [IORPSProblem.allSurgeries_def]
    have hnd : (P.mandatory.toList ++ P.elective.toList).Nodup :=
      List.nodup_append.mpr ⟨P.mandatory.nodup_toList, P.elective.nodup_toList,
        fun x hx y hy hxy ↦ Finset.disjoint_left.mp P.disjoint_mandatory_elective
          (Finset.mem_toList.mp hx) (hxy ▸ Finset.mem_toList.mp hy)⟩
    refine (c.mandatory_perm.append c.elective_perm).trans
      ((List.perm_ext_iff_of_nodup hnd (P.mandatory ∪ P.elective).nodup_toList).mpr fun x ↦ ?_)
    simp [Finset.mem_toList]

/-- Crossover action of `op : CrossoverOp` on two Phase 2 chromosomes. -/
def Phase2Chromosome.crossover {P : IORPSProblem ι σ δ ρ} (op : CrossoverOp)
    (c₁ c₂ : Phase2Chromosome P) (lo len : ℕ) (newFitness : ℝ) : Phase2Chromosome P :=
  ⟨op.apply c₁.surgeryList c₂.surgeryList lo len, newFitness,
    (op.apply_perm c₁.nodup (c₁.surgery_perm.trans c₂.surgery_perm.symm) lo len).trans
      c₂.surgery_perm⟩
/-- Phase 2 crossover preserves `Nodup` and permutation of `P.allSurgeries.toList`. -/
theorem Phase2Chromosome.crossover_surgeries_perm {P : IORPSProblem ι σ δ ρ} (op : CrossoverOp)
    (c₁ c₂ : Phase2Chromosome P) (lo len : ℕ) (newFitness : ℝ) :
    let child := Phase2Chromosome.crossover op c₁ c₂ lo len newFitness
    child.surgeryList.Nodup ∧ child.surgeryList.Perm P.allSurgeries.toList :=
  ⟨(Phase2Chromosome.crossover op c₁ c₂ lo len newFitness).nodup,
    (Phase2Chromosome.crossover op c₁ c₂ lo len newFitness).surgery_perm⟩
/-- Mutation action of `op : MutationOp` on a Phase 2 chromosome. -/
def Phase2Chromosome.mutate {P : IORPSProblem ι σ δ ρ} (op : MutationOp)
    (c : Phase2Chromosome P) (a b : ℕ) (mid : List ι) (newFitness : ℝ) : Phase2Chromosome P :=
  ⟨op.apply c.surgeryList a b mid, newFitness,
    (op.apply_perm c.surgeryList a b mid).trans c.surgery_perm⟩
/-- Phase 2 mutation preserves `Nodup` and permutation of `P.allSurgeries.toList`. -/
theorem Phase2Chromosome.mutate_surgeries_perm {P : IORPSProblem ι σ δ ρ} (op : MutationOp)
    (c : Phase2Chromosome P) (a b : ℕ) (mid : List ι) (newFitness : ℝ) :
    (c.mutate op a b mid newFitness).surgeryList.Nodup ∧
      (c.mutate op a b mid newFitness).surgeryList.Perm P.allSurgeries.toList :=
  ⟨(c.mutate op a b mid newFitness).nodup, (c.mutate op a b mid newFitness).surgery_perm⟩
/-- Swap mutation on a Phase 2 chromosome preserving permutation validity. -/
def Phase2Chromosome.swapMutate {P : IORPSProblem ι σ δ ρ} (c : Phase2Chromosome P) (p q : ℕ)
    (newFitness : ℝ) : Phase2Chromosome P := c.mutate .swap p q [] newFitness
/-- Crossover action of `op : CrossoverOp` on two Phase 1 chromosomes. -/
def Phase1Chromosome.crossover {P : IORPSProblem ι σ δ ρ} (op : CrossoverOp)
    (c₁ c₂ : Phase1Chromosome P) (lo₁ len₁ lo₂ len₂ : ℕ) (newFitness : ℝ) : Phase1Chromosome P :=
  ⟨op.apply c₁.mandatoryList c₂.mandatoryList lo₁ len₁,
    op.apply c₁.electiveList c₂.electiveList lo₂ len₂, newFitness,
    (op.apply_perm c₁.mandatory_nodup (c₁.mandatory_perm.trans c₂.mandatory_perm.symm)
      lo₁ len₁).trans c₂.mandatory_perm,
    (op.apply_perm c₁.elective_nodup (c₁.elective_perm.trans c₂.elective_perm.symm)
      lo₂ len₂).trans c₂.elective_perm⟩
/-- Phase 1 crossover preserves `Nodup` and `Perm` on both mandatory and elective surgery lists. -/
theorem Phase1Chromosome.crossover_spec {P : IORPSProblem ι σ δ ρ} (op : CrossoverOp)
    (c₁ c₂ : Phase1Chromosome P) (lo₁ len₁ lo₂ len₂ : ℕ) (newFitness : ℝ) :
    let child := Phase1Chromosome.crossover op c₁ c₂ lo₁ len₁ lo₂ len₂ newFitness
    child.mandatoryList.Nodup ∧ child.electiveList.Nodup ∧
      child.mandatoryList.Perm P.mandatory.toList ∧ child.electiveList.Perm P.elective.toList :=
  let child := Phase1Chromosome.crossover op c₁ c₂ lo₁ len₁ lo₂ len₂ newFitness
  ⟨child.mandatory_nodup, child.elective_nodup, child.mandatory_perm, child.elective_perm⟩
/-- Mutation action of `op : MutationOp` on a Phase 1 chromosome. -/
def Phase1Chromosome.mutate {P : IORPSProblem ι σ δ ρ} (op : MutationOp) (c : Phase1Chromosome P)
    (a₁ b₁ : ℕ) (mid₁ : List ι) (a₂ b₂ : ℕ) (mid₂ : List ι) (newFitness : ℝ) : Phase1Chromosome P :=
  ⟨op.apply c.mandatoryList a₁ b₁ mid₁, op.apply c.electiveList a₂ b₂ mid₂, newFitness,
    (op.apply_perm c.mandatoryList a₁ b₁ mid₁).trans c.mandatory_perm,
    (op.apply_perm c.electiveList a₂ b₂ mid₂).trans c.elective_perm⟩
/-- Phase 1 mutation preserves `Nodup` and `Perm` on both mandatory and elective surgery lists. -/
theorem Phase1Chromosome.mutate_spec {P : IORPSProblem ι σ δ ρ} (op : MutationOp)
    (c : Phase1Chromosome P) (a₁ b₁ : ℕ) (mid₁ : List ι) (a₂ b₂ : ℕ) (mid₂ : List ι)
    (newFitness : ℝ) :
    let child := c.mutate op a₁ b₁ mid₁ a₂ b₂ mid₂ newFitness
    child.mandatoryList.Nodup ∧ child.electiveList.Nodup ∧
      child.mandatoryList.Perm P.mandatory.toList ∧ child.electiveList.Perm P.elective.toList :=
  let child := c.mutate op a₁ b₁ mid₁ a₂ b₂ mid₂ newFitness
  ⟨child.mandatory_nodup, child.elective_nodup, child.mandatory_perm, child.elective_perm⟩

/-! ### 2. Constructive greedy first-fit decoder -/

/-- Decoded schedule returned by the greedy first-fit decoder. -/
structure FirstFitSchedule (P : IORPSProblem ι σ δ ρ) where
  /-- Surgery start indicator `x_{idt}` on day `d` at time slot `t`. -/ x : ι → δ → ℕ → ℝ
  /-- Daily opened operating-room count `y_d`. -/ y : δ → ℤ
  /-- Elective postponement indicator `z_i`. -/ z : ι → ℝ
  /-- Surgery start indicators `x_{idt}` are binary. -/
  binX : ∀ i ∈ P.allSurgeries, ∀ d ∈ P.days, d ≤ P.dueDate i → ∀ t ∈ P.startSlots i,
    IsBinary (x i d t)
  /-- Elective postponement indicators `z_i` are binary. -/ binZ : ∀ i ∈ P.elective, IsBinary (z i)
  /-- Every surgery is scheduled at most once on or before its due date. -/
  atMostOnceAssign : ∀ i ∈ P.allSurgeries,
    (∑ d ∈ P.days with d ≤ P.dueDate i, ∑ t ∈ P.startSlots i, x i d t) ≤ 1
  /-- Every elective surgery is either scheduled once on or before its due date or postponed. -/
  electiveAssign : ∀ i ∈ P.elective,
    (∑ d ∈ P.days with d ≤ P.dueDate i, ∑ t ∈ P.startSlots i, x i d t) + z i = 1
  /-- Active surgeries on day `d` at slot `t` never exceed the opened-OR count `y_d`. -/
  orCapacity : ∀ d ∈ P.days, ∀ t ∈ P.allSlots,
    (∑ i ∈ P.allSurgeries with d ≤ P.dueDate i,
      ∑ t' ∈ P.startSlots i with IsActiveSlot (P.duration i) t t', x i d t') ≤ (y d : ℝ)
  /-- Each surgeon performs at most one active surgery at any time slot. -/
  surgeonNoOverlap : ∀ l ∈ P.surgeons, ∀ d ∈ P.days, ∀ t ∈ P.allSlots,
    (∑ i ∈ P.surgeonSurgeries l with d ≤ P.dueDate i,
      ∑ t' ∈ P.startSlots i with IsActiveSlot (P.duration i) t t', x i d t') ≤ 1
  /-- Daily surgical time of surgeon `l` on day `d` respects daily availability `a_{ld}`. -/
  surgeonAvailBound : ∀ l ∈ P.surgeons, ∀ d ∈ P.days,
    (∑ i ∈ P.surgeonSurgeries l with d ≤ P.dueDate i,
      ∑ t ∈ P.startSlots i, (P.duration i : ℝ) * x i d t) ≤ (P.surgeonAvail l d : ℝ)
  /-- Opened rooms `y_d` respect `|K_d|`. -/ orMaxBound : ∀ d ∈ P.days, y d ≤ (P.availRooms d).card
  /-- Opened operating rooms `y_d` are nonnegative. -/ nonnegY : ∀ d ∈ P.days, 0 ≤ y d

/-- Count of surgeries in `S` active at slot `t` on day `d` under partial schedule `sched`. -/
def slotActiveCount (P : IORPSProblem ι σ δ ρ) (S : Finset ι) (sched : ι → Option (δ × ℕ))
    (d : δ) (t : ℕ) : ℕ :=
  (S.filter (fun i ↦ d ≤ P.dueDate i ∧ ∃ t' ∈ P.startSlots i,
    sched i = some (d, t') ∧ IsActiveSlot (P.duration i) t t')).card
/-- Total duration of surgeon `l`'s surgeries scheduled on day `d` under `sched`. -/
def surgeonDurSum (P : IORPSProblem ι σ δ ρ) (sched : ι → Option (δ × ℕ)) (l : σ) (d : δ) : ℕ :=
  ∑ i ∈ P.surgeonSurgeries l with d ≤ P.dueDate i,
    if ∃ t ∈ P.startSlots i, sched i = some (d, t) then P.duration i else 0
/-- Feasibility check for placing surgery `i` at `(d, t)` in the greedy first-fit decoder. -/
def canPlaceFirstFit (P : IORPSProblem ι σ δ ρ) (sched : ι → Option (δ × ℕ))
    (i : ι) (d : δ) (t : ℕ) : Bool :=
  decide ((∀ s ∈ P.allSlots, IsActiveSlot (P.duration i) s t →
      slotActiveCount P P.allSurgeries sched d s + 1 ≤ (P.availRooms d).card) ∧
    (∀ l ∈ P.surgeons, i ∈ P.surgeonSurgeries l →
      (∀ s ∈ P.allSlots, IsActiveSlot (P.duration i) s t →
        slotActiveCount P (P.surgeonSurgeries l) sched d s + 1 ≤ 1) ∧
      surgeonDurSum P sched l d + P.duration i ≤ P.surgeonAvail l d))
/-- Ordered `(day, slot)` candidate pairs for surgery `i` in the greedy first-fit decoder. -/
def firstFitCandidates (P : IORPSProblem ι σ δ ρ) (i : ι) : List (δ × ℕ) :=
  ((P.days.filter (· ≤ P.dueDate i)).sort (· ≤ ·)).flatMap
    fun d ↦ ((P.startSlots i).sort (· ≤ ·)).map fun t ↦ (d, t)
private lemma mem_firstFitCandidates_iff {P : IORPSProblem ι σ δ ρ} {i : ι} {d : δ} {t : ℕ} :
    (d, t) ∈ firstFitCandidates P i ↔ d ∈ P.days ∧ d ≤ P.dueDate i ∧ t ∈ P.startSlots i := by
  simp [firstFitCandidates, Finset.mem_sort, and_assoc]
/-- Single greedy first-fit insertion step for surgery `i`. -/
def firstFitStep (P : IORPSProblem ι σ δ ρ) (sched : ι → Option (δ × ℕ)) (i : ι) :
    ι → Option (δ × ℕ) :=
  if i ∈ P.allSurgeries then
    if (sched i).isSome then sched
    else match (firstFitCandidates P i).find? (fun p ↦ canPlaceFirstFit P sched i p.1 p.2) with
      | some (d, t) => fun j ↦ if j = i then some (d, t) else sched j | none => sched
  else sched

private def firstFitInv (P : IORPSProblem ι σ δ ρ) (s₀ : ι → Option (δ × ℕ)) : Prop :=
  (∀ d ∈ P.days, ∀ s ∈ P.allSlots,
    slotActiveCount P P.allSurgeries s₀ d s ≤ (P.availRooms d).card) ∧
  (∀ l ∈ P.surgeons, ∀ d ∈ P.days, ∀ s ∈ P.allSlots,
    slotActiveCount P (P.surgeonSurgeries l) s₀ d s ≤ 1) ∧
  (∀ l ∈ P.surgeons, ∀ d ∈ P.days, surgeonDurSum P s₀ l d ≤ P.surgeonAvail l d)
private lemma slotActiveCount_update_le (P : IORPSProblem ι σ δ ρ) (S : Finset ι)
    (sched : ι → Option (δ × ℕ)) {i : ι} {d d' : δ} {t s : ℕ} (bound : ℕ)
    (hOld : slotActiveCount P S sched d' s ≤ bound) (hNew : i ∈ S → d' = d →
      IsActiveSlot (P.duration i) s t → slotActiveCount P S sched d s + 1 ≤ bound) :
    slotActiveCount P S (fun j ↦ if j = i then some (d, t) else sched j) d' s ≤ bound := by
  let sched' := fun j ↦ if j = i then some (d, t) else sched j
  by_cases hCase : i ∈ S ∧ d' = d ∧ IsActiveSlot (P.duration i) s t
  · rcases hCase with ⟨hiS, rfl, hAct⟩
    have hSub : S.filter (fun j ↦ d' ≤ P.dueDate j ∧ ∃ t' ∈ P.startSlots j,
        sched' j = some (d', t') ∧ IsActiveSlot (P.duration j) s t') ⊆
        insert i (S.filter (fun j ↦ d' ≤ P.dueDate j ∧ ∃ t' ∈ P.startSlots j,
          sched j = some (d', t') ∧ IsActiveSlot (P.duration j) s t')) := fun j hj ↦ by
      rw [Finset.mem_filter] at hj; by_cases hji : j = i
      · exact hji ▸ Finset.mem_insert_self j _
      · exact Finset.mem_insert_of_mem
          (Finset.mem_filter.mpr ⟨hj.1, hj.2.1, by simpa [sched', hji] using hj.2.2⟩)
    exact ((Finset.card_le_card hSub).trans (Finset.card_insert_le i _)).trans (hNew hiS rfl hAct)
  · refine (Finset.card_le_card fun j hj ↦ ?_).trans hOld
    rw [Finset.mem_filter] at hj ⊢; rcases hj with ⟨hjS, hdd, t', ht', hjEq, hAct⟩
    have hji : j ≠ i := fun h ↦ by
      subst h; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hjEq
      exact hCase ⟨hjS, hjEq.1.symm, hjEq.2 ▸ hAct⟩
    exact ⟨hjS, hdd, t', ht', by simpa [sched', hji] using hjEq, hAct⟩
private lemma surgeonDurSum_update_le (P : IORPSProblem ι σ δ ρ)
    (sched : ι → Option (δ × ℕ)) {i : ι} (hNone : sched i = none) {l : σ} {d d' : δ} {t : ℕ}
    (ht : t ∈ P.startSlots i) (hOld : surgeonDurSum P sched l d' ≤ P.surgeonAvail l d')
    (hNew : i ∈ P.surgeonSurgeries l → d' = d →
      surgeonDurSum P sched l d + P.duration i ≤ P.surgeonAvail l d) :
    surgeonDurSum P (fun j ↦ if j = i then some (d, t) else sched j) l d' ≤
      P.surgeonAvail l d' := by
  dsimp [surgeonDurSum] at hOld ⊢; by_cases hCase : i ∈ P.surgeonSurgeries l ∧ d' = d
  · rcases hCase with ⟨hil, rfl⟩
    have hPoint : ∀ j ∈ (P.surgeonSurgeries l).filter (fun j ↦ d' ≤ P.dueDate j),
        (if ∃ t' ∈ P.startSlots j, (if j = i then some (d', t) else sched j) = some (d', t')
        then P.duration j else 0) ≤ (if j = i then P.duration i else 0) +
          (if ∃ t' ∈ P.startSlots j, sched j = some (d', t') then P.duration j else 0) :=
      fun j _ ↦ by by_cases hji : j = i <;> simp_all
    have h1 := (Finset.sum_le_sum hPoint).trans_eq Finset.sum_add_distrib
    have h2 : (∑ j ∈ (P.surgeonSurgeries l).filter (fun j ↦ d' ≤ P.dueDate j),
        if j = i then P.duration i else 0) ≤ P.duration i := by
      rw [Finset.sum_ite_eq']; split_ifs <;> omega
    have h3 := hNew hil rfl; dsimp [surgeonDurSum] at h3; omega
  · refine (Finset.sum_le_sum fun j hj ↦ ?_).trans hOld; by_cases hji : j = i
    · subst hji; simp [Ne.symm (fun h ↦ hCase ⟨(Finset.mem_filter.mp hj).1, h⟩)]
    · simp [hji]
private lemma firstFitStep_invariants (P : IORPSProblem ι σ δ ρ)
    (sched : ι → Option (δ × ℕ)) (hInv : firstFitInv P sched) (i : ι) :
    firstFitInv P (firstFitStep P sched i) := by
  dsimp only [firstFitStep]; split_ifs with hi hSome
  · exact hInv
  · have hNone : sched i = none := Option.not_isSome_iff_eq_none.mp hSome
    cases hFind : (firstFitCandidates P i).find? (fun p ↦ canPlaceFirstFit P sched i p.1 p.2) with
    | none => exact hInv
    | some dt =>
      rcases dt with ⟨d, t⟩
      have ht := (mem_firstFitCandidates_iff.mp (List.mem_of_find?_eq_some hFind)).2.2
      have hCan := decide_eq_true_eq.mp
        (List.find?_some (p := fun p : δ × ℕ ↦ canPlaceFirstFit P sched i p.1 p.2) hFind)
      exact ⟨fun d' hd' s hs ↦ slotActiveCount_update_le P P.allSurgeries sched _
          (hInv.1 d' hd' s hs) (fun _ hEq hAct ↦ hEq ▸ hCan.1 s hs hAct),
        fun l hl d' hd' s hs ↦ slotActiveCount_update_le P (P.surgeonSurgeries l) sched _
          (hInv.2.1 l hl d' hd' s hs) (fun hil hEq hAct ↦ hEq ▸ (hCan.2 l hl hil).1 s hs hAct),
        fun l hl d' hd' ↦ surgeonDurSum_update_le P sched hNone ht (hInv.2.2 l hl d' hd')
          (fun hil hEq ↦ hEq ▸ (hCan.2 l hl hil).2)⟩
  · exact hInv
private lemma foldl_firstFitStep_invariants (P : IORPSProblem ι σ δ ρ) (L : List ι) :
    firstFitInv P (L.foldl (firstFitStep P) (fun _ ↦ none)) := by
  suffices hGen : ∀ (M : List ι) (s₀ : ι → Option (δ × ℕ)),
      firstFitInv P s₀ → firstFitInv P (M.foldl (firstFitStep P) s₀) from
    hGen L (fun _ ↦ none) ⟨fun _ _ _ _ ↦ by simp [slotActiveCount],
      fun _ _ _ _ _ _ ↦ by simp [slotActiveCount], fun _ _ _ _ ↦ by simp [surgeonDurSum]⟩
  intro M; induction M with
  | nil => exact fun _ hs₀ ↦ hs₀
  | cons a _ ih => exact fun s₀ hs₀ ↦ ih _ (firstFitStep_invariants P s₀ hs₀ a)
private lemma sum_days_startSlots_ite (P : IORPSProblem ι σ δ ρ)
    (sched : ι → Option (δ × ℕ)) (i : ι) :
    (∑ d ∈ P.days with d ≤ P.dueDate i, ∑ t ∈ P.startSlots i,
        if sched i = some (d, t) then (1 : ℝ) else 0) =
      if ∃ d ∈ P.days, d ≤ P.dueDate i ∧ ∃ t ∈ P.startSlots i, sched i = some (d, t)
      then 1 else 0 := by
  cases hsi : sched i with
  | none => simp
  | some dt =>
    rcases dt with ⟨d₀, t₀⟩
    have hInner : ∀ d, (∑ t ∈ P.startSlots i, if some (d₀, t₀) = some (d, t) then (1 : ℝ) else 0) =
        if d₀ = d ∧ t₀ ∈ P.startSlots i then (1 : ℝ) else 0 := fun _ ↦ by
      rw [sum_startSlots_ite]; split_ifs <;> simp_all
    simp_rw [hInner]; by_cases ht₀ : t₀ ∈ P.startSlots i
    · have hOuter : (∑ d ∈ P.days with d ≤ P.dueDate i,
          if d₀ = d ∧ t₀ ∈ P.startSlots i then (1 : ℝ) else 0) =
          ∑ d ∈ P.days with d ≤ P.dueDate i, if d₀ = d then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun _ _ ↦ by simp [ht₀]
      rw [hOuter, Finset.sum_ite_eq]; simp [ht₀]
    · simp [ht₀]
private lemma sum_active_ite_eq (P : IORPSProblem ι σ δ ρ) (S : Finset ι)
    (sched : ι → Option (δ × ℕ)) (d : δ) (t : ℕ) :
    (∑ i ∈ S with d ≤ P.dueDate i, ∑ t' ∈ P.startSlots i with IsActiveSlot (P.duration i) t t',
        if sched i = some (d, t') then (1 : ℝ) else 0) = (slotActiveCount P S sched d t : ℝ) := by
  simp only [sum_startSlots_ite, Finset.mem_filter]
  rw [Finset.sum_boole, slotActiveCount, Finset.filter_filter]
  congr 2; ext i; simp only [Finset.mem_filter]; tauto

/-- Constructive greedy first-fit decoder on surgery list `L` preserving all constraints. -/
def firstFitSchedule (P : IORPSProblem ι σ δ ρ) (L : List ι) : FirstFitSchedule P :=
  let sched := L.foldl (firstFitStep P) (fun _ ↦ none)
  let xFn : ι → δ → ℕ → ℝ := fun i d t ↦ if sched i = some (d, t) then 1 else 0
  let yFn : δ → ℤ := fun d ↦
    ((P.allSlots.sup (fun t ↦ slotActiveCount P P.allSurgeries sched d t) : ℕ) : ℤ)
  let zFn : ι → ℝ := fun i ↦
    1 - ∑ d ∈ P.days with d ≤ P.dueDate i, ∑ t ∈ P.startSlots i, xFn i d t
  { x := xFn, y := yFn, z := zFn, binX := fun _ _ _ _ _ _ _ ↦ Optimization.isBinary_ite _
    binZ := fun _ _ ↦ by
      dsimp [zFn, xFn]; rw [sum_days_startSlots_ite]; exact (Optimization.isBinary_ite _).one_sub
    atMostOnceAssign := fun _ _ ↦ by
      dsimp [xFn]; rw [sum_days_startSlots_ite]; split_ifs <;> norm_num
    electiveAssign := fun _ _ ↦ by dsimp [zFn]; ring
    orCapacity := fun d _ t ht ↦ by
      dsimp [xFn, yFn]; rw [sum_active_ite_eq]
      exact_mod_cast (Finset.le_sup (f := fun s ↦ slotActiveCount P P.allSurgeries sched d s) ht)
    surgeonNoOverlap := fun l hl d hd t ht ↦ by
      dsimp [xFn]; rw [sum_active_ite_eq]
      exact_mod_cast ((foldl_firstFitStep_invariants P L).2.1 l hl d hd t ht)
    surgeonAvailBound := fun l hl d hd ↦ by
      have hEq : (∑ i ∈ P.surgeonSurgeries l with d ≤ P.dueDate i,
          ∑ t ∈ P.startSlots i, (P.duration i : ℝ) * xFn i d t) =
          (surgeonDurSum P sched l d : ℝ) := by
        simp only [xFn, ← Finset.mul_sum, sum_startSlots_ite, surgeonDurSum]
        push_cast; refine Finset.sum_congr rfl fun _ _ ↦ ?_; split_ifs <;> simp
      rw [hEq]; exact_mod_cast ((foldl_firstFitStep_invariants P L).2.2 l hl d hd)
    orMaxBound := fun d hd ↦ by
      dsimp [yFn]
      exact_mod_cast (Finset.sup_le fun s hs ↦ (foldl_firstFitStep_invariants P L).1 d hd s hs)
    nonnegY := fun _ _ ↦ Int.natCast_nonneg _ }
/-- When all mandatory surgeries are scheduled, `FirstFitSchedule` yields `PMIORPSSchedule P`. -/
def FirstFitSchedule.toPMIORPSSchedule {P : IORPSProblem ι σ δ ρ} (s : FirstFitSchedule P)
    (hMand : ∀ i ∈ P.mandatory,
      (∑ d ∈ P.days with d ≤ P.dueDate i, ∑ t ∈ P.startSlots i, s.x i d t) = 1) :
    PMIORPSSchedule P :=
  ⟨s.x, s.y, s.z, ⟨⟨s.binX, s.binZ, hMand, s.electiveAssign, s.orCapacity,
    s.surgeonNoOverlap, s.surgeonAvailBound, s.orMaxBound⟩, s.nonnegY⟩⟩
private lemma firstFitStep_apply_ne (P : IORPSProblem ι σ δ ρ) (sched : ι → Option (δ × ℕ))
    {i j : ι} (hji : j ≠ i) : firstFitStep P sched j i = sched i := by
  dsimp only [firstFitStep]; split_ifs
  · rfl
  · cases (firstFitCandidates P j).find? (fun p ↦ canPlaceFirstFit P sched j p.1 p.2) with
    | none => rfl | some dt => rcases dt with ⟨_, _⟩; simp [hji.symm]
  · rfl
private lemma foldl_firstFitStep_not_mem (P : IORPSProblem ι σ δ ρ) :
    ∀ (M : List ι) (s₀ : ι → Option (δ × ℕ)) {i : ι} (_ : i ∉ M),
      (M.foldl (firstFitStep P) s₀) i = s₀ i
  | [], _, _, _ => rfl
  | a :: rest, s₀, i, hi => by
    rw [List.foldl_cons,
      foldl_firstFitStep_not_mem P rest _ (fun h ↦ hi (List.mem_cons_of_mem a h)),
      firstFitStep_apply_ne P s₀ (fun h : a = i ↦ hi (h ▸ List.mem_cons_self))]

/-- Greedy completeness on duplicate-free surgery lists `L ⊆ P.allSurgeries`: if `i ∈ L` is left
unscheduled by `firstFitSchedule P L`, then when `i` is processed, no `(d, t)` with `d ∈ P.days`,
`d ≤ P.dueDate i`, and `t ∈ P.startSlots i` passes `canPlaceFirstFit`. -/
theorem firstFitSchedule_greedy_unscheduled {P : IORPSProblem ι σ δ ρ}
    {L : List ι} (hNodup : L.Nodup) (hSub : ∀ j ∈ L, j ∈ P.allSurgeries) {i : ι} (hiL : i ∈ L)
    (hUnsched : ∀ d ∈ P.days, d ≤ P.dueDate i → ∀ t ∈ P.startSlots i,
      (firstFitSchedule P L).x i d t = 0) :
    ∃ L₁ L₂, L = L₁ ++ i :: L₂ ∧ let sched₁ := L₁.foldl (firstFitStep P) (fun _ ↦ none)
      sched₁ i = none ∧ ∀ d ∈ P.days, d ≤ P.dueDate i → ∀ t ∈ P.startSlots i,
        canPlaceFirstFit P sched₁ i d t = false := by
  obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem hiL
  have hnd := List.nodup_append.mp hNodup
  have hiNot1 : i ∉ L₁ := fun h ↦ hnd.2.2 i h i List.mem_cons_self rfl
  have hiNot2 : i ∉ L₂ := (List.nodup_cons.mp hnd.2.1).1
  refine ⟨L₁, L₂, rfl, foldl_firstFitStep_not_mem P L₁ (fun _ ↦ none) hiNot1, ?_⟩
  intro d hd hdd t ht; by_contra hCanNotFalse
  let sched₁ := L₁.foldl (firstFitStep P) (fun _ ↦ none)
  have hFindNe : (firstFitCandidates P i).find?
      (fun p ↦ canPlaceFirstFit P sched₁ i p.1 p.2) ≠ none := by
    rw [ne_eq, List.find?_eq_none]; push Not
    exact ⟨(d, t), mem_firstFitCandidates_iff.mpr ⟨hd, hdd, ht⟩,
      Bool.eq_true_of_not_eq_false hCanNotFalse⟩
  cases hFind : (firstFitCandidates P i).find? (fun p ↦ canPlaceFirstFit P sched₁ i p.1 p.2) with
  | none => exact False.elim (hFindNe hFind)
  | some dt' =>
    rcases dt' with ⟨d', t'⟩
    obtain ⟨hd', hdd', ht'⟩ := mem_firstFitCandidates_iff.mp (List.mem_of_find?_eq_some hFind)
    have hSchedStep : (firstFitStep P sched₁ i) i = some (d', t') := by
      dsimp only [firstFitStep, sched₁]; split_ifs with hIn hSome
      · simp [foldl_firstFitStep_not_mem P L₁ (fun _ ↦ none) hiNot1] at hSome
      · rw [hFind]; simp
      · exact False.elim (hIn (hSub i (by simp)))
    have hX1 : (firstFitSchedule P (L₁ ++ i :: L₂)).x i d' t' = 1 := by
      dsimp [firstFitSchedule]
      rw [List.foldl_append, List.foldl_cons, foldl_firstFitStep_not_mem P L₂ _ hiNot2, hSchedStep]
      simp
    linarith [hUnsched d' hd' hdd' t' ht']

/-! ### 3. Daily room-cap local-search enhancement -/

/-- Modified `IORPSProblem` restricting available rooms on `d₀` to `rooms' ⊆ P.availRooms d₀`. -/
def capDayRoomsProblem (P : IORPSProblem ι σ δ ρ) (d₀ : δ) (rooms' : Finset ρ)
    (hSub : rooms' ⊆ P.availRooms d₀) : IORPSProblem ι σ δ ρ :=
  { P with availRooms := fun d ↦ if d = d₀ then rooms' else P.availRooms d
           availRooms_subset := fun d hd ↦ by
             split_ifs with hEq
             · subst hEq; exact hSub.trans (P.availRooms_subset d hd)
             · exact P.availRooms_subset d hd }
/-- Feasible `PMIORPS` solutions on `capDayRoomsProblem P d₀ rooms' hSub` remain feasible on `P`. -/
theorem isPMIORPSFeasible_of_capDayRooms {P : IORPSProblem ι σ δ ρ} {d₀ : δ} {rooms' : Finset ρ}
    {hSub : rooms' ⊆ P.availRooms d₀} {x : ι → δ → ℕ → ℝ} {y : δ → ℤ} {z : ι → ℝ}
    (hFeas : IsPMIORPSFeasible (capDayRoomsProblem P d₀ rooms' hSub) x y z) :
    IsPMIORPSFeasible P x y z := by
  refine ⟨⟨hFeas.toInt.binX, hFeas.toInt.binZ, hFeas.toInt.mandatoryAssign,
    hFeas.toInt.electiveAssign, hFeas.toInt.orCapacity, hFeas.toInt.surgeonNoOverlap,
    hFeas.toInt.surgeonAvailBound, fun d hd ↦ ?_⟩, hFeas.nonnegY⟩
  have hBound := hFeas.toInt.orMaxBound d hd; by_cases hd₀ : d = d₀
  · subst hd₀; simp only [capDayRoomsProblem, ↓reduceIte] at hBound
    exact hBound.trans (by exact_mod_cast Finset.card_le_card hSub)
  · simpa [capDayRoomsProblem, hd₀] using hBound
/-- Lift of a bundled `PMIORPSSchedule` from `capDayRoomsProblem P d₀ rooms' hSub` to `P`. -/
def liftCapDayRoomsSchedule {P : IORPSProblem ι σ δ ρ} {d₀ : δ} {rooms' : Finset ρ}
    {hSub : rooms' ⊆ P.availRooms d₀}
    (s : PMIORPSSchedule (capDayRoomsProblem P d₀ rooms' hSub)) : PMIORPSSchedule P :=
  ⟨s.x, s.y, s.z, isPMIORPSFeasible_of_capDayRooms s.feasible⟩
/-- Every `s : PMIORPSSchedule (capDayRoomsProblem P d₀ rooms' hSub)` lifts with identical
`(x, y, z)` to `PMIORPSSchedule P`, satisfies `s.y d₀ ≤ (rooms'.card : ℤ)` when `d₀ ∈ P.days`, and
preserves the exact `pmiorpsObjective` value. -/
theorem capDayRooms_toPMIORPSSchedule {P : IORPSProblem ι σ δ ρ} {d₀ : δ} {rooms' : Finset ρ}
    {hSub : rooms' ⊆ P.availRooms d₀}
    (s : PMIORPSSchedule (capDayRoomsProblem P d₀ rooms' hSub)) :
    (liftCapDayRoomsSchedule s).x = s.x ∧ (liftCapDayRoomsSchedule s).y = s.y ∧
      (liftCapDayRoomsSchedule s).z = s.z ∧ (d₀ ∈ P.days → s.y d₀ ≤ (rooms'.card : ℤ)) ∧
      (liftCapDayRoomsSchedule s).objective = pmiorpsObjective P s.x s.y s.z ∧
      (liftCapDayRoomsSchedule s).objective = s.objective :=
  ⟨rfl, rfl, rfl, fun hd₀ ↦ by simpa [capDayRoomsProblem] using s.feasible.toInt.orMaxBound d₀ hd₀,
    rfl, rfl⟩

end ProblemHeuristics

/-! ### 4. Roulette-wheel selection and Dynamic Multi-Armed Bandit (D-MAB) -/

section BanditAndSelection

/-- Mean confidence bound `MCB_{op} = TR_{op} / TOS_{op}` dividing reward by trial count. -/
noncomputable def meanConfidenceBound (totalReward : ℝ) (trials : ℕ) : ℝ :=
  totalReward / (trials : ℝ)
@[simp, grind =] lemma meanConfidenceBound_def (totalReward : ℝ) (trials : ℕ) :
    meanConfidenceBound totalReward trials = totalReward / (trials : ℝ) := rfl
/-- Dynamic Multi-Armed Bandit upper confidence bound score with logarithmic exploration bonus. -/
noncomputable def ucbScore (totalReward : ℝ) (trials : ℕ) : ℝ :=
  meanConfidenceBound totalReward trials + 2 * Real.sqrt (2 * Real.log (trials : ℝ) / (trials : ℝ))
@[simp, grind =] lemma ucbScore_def (totalReward : ℝ) (trials : ℕ) :
    ucbScore totalReward trials = meanConfidenceBound totalReward trials +
      2 * Real.sqrt (2 * Real.log (trials : ℝ) / (trials : ℝ)) := rfl
/-- Normalized mean confidence bound dividing `mcb op` by the category sum over `ops`. -/
noncomputable def normalizedMCB {Op : Type*} (mcb : Op → ℝ) (ops : Finset Op) (op : Op) : ℝ :=
  mcb op / ∑ op' ∈ ops, mcb op'
@[simp, grind =] lemma normalizedMCB_def {Op : Type*} (mcb : Op → ℝ) (ops : Finset Op) (op : Op) :
    normalizedMCB mcb ops op = mcb op / ∑ op' ∈ ops, mcb op' := rfl
/-- For `1 ≤ trials`, the exploration bonus is nonnegative, so `meanConfidenceBound ≤ ucbScore`. -/
theorem meanConfidenceBound_le_ucbScore (tr : ℝ) {trials : ℕ} (htrials : 1 ≤ trials) :
    meanConfidenceBound tr trials ≤ ucbScore tr trials := by
  rw [ucbScore_def]
  have hLog : 0 ≤ Real.log (trials : ℝ) := Real.log_nonneg (by exact_mod_cast htrials)
  have hBonus : 0 ≤ 2 * Real.sqrt (2 * Real.log (trials : ℝ) / (trials : ℝ)) := by positivity
  linarith
/-- On a single trial (`trials = 1`), `ln 1 = 0`, so `ucbScore tr 1 = tr`. -/
theorem ucbScore_one_eq (tr : ℝ) : ucbScore tr 1 = tr := by simp
/-- Normalized MCB values are nonnegative when all category MCB values are nonnegative. -/
theorem normalizedMCB_nonneg {Op : Type*} {mcb : Op → ℝ} {ops : Finset Op} {op : Op}
    (hop : op ∈ ops) (hmcb : ∀ op' ∈ ops, 0 ≤ mcb op') : 0 ≤ normalizedMCB mcb ops op :=
  div_nonneg (hmcb op hop) (Finset.sum_nonneg hmcb)
/-- Normalized MCB values never exceed `1` when all category MCB values are nonnegative. -/
theorem normalizedMCB_le_one {Op : Type*} {mcb : Op → ℝ} {ops : Finset Op} {op : Op}
    (hop : op ∈ ops) (hmcb : ∀ op' ∈ ops, 0 ≤ mcb op') : normalizedMCB mcb ops op ≤ 1 :=
  div_le_one_of_le₀ (Finset.single_le_sum hmcb hop) (Finset.sum_nonneg hmcb)
/-- Normalized MCB values sum to `1` over `ops` whenever the total MCB sum is nonzero. -/
theorem sum_normalizedMCB_eq_one {Op : Type*} (mcb : Op → ℝ) (ops : Finset Op)
    (hsum : (∑ op' ∈ ops, mcb op') ≠ 0) : (∑ op ∈ ops, normalizedMCB mcb ops op) = 1 := by
  simp only [normalizedMCB_def, div_eq_mul_inv, ← Finset.sum_mul]; exact mul_inv_cancel₀ hsum
/-- Normalized mean confidence bound `NMCB_{op}` across the three `CrossoverOp` arms. -/
noncomputable def crossoverNormalizedMCB (mcb : CrossoverOp → ℝ) (op : CrossoverOp) : ℝ :=
  normalizedMCB mcb Finset.univ op
@[simp, grind =] lemma crossoverNormalizedMCB_def (mcb : CrossoverOp → ℝ) (op : CrossoverOp) :
    crossoverNormalizedMCB mcb op = normalizedMCB mcb Finset.univ op := rfl
/-- Normalized MCB values sum to `1` over `(Finset.univ : Finset CrossoverOp)` when the total
crossover MCB sum is nonzero. -/
theorem sum_crossoverNormalizedMCB_eq_one (mcb : CrossoverOp → ℝ)
    (hsum : (∑ op' ∈ (Finset.univ : Finset CrossoverOp), mcb op') ≠ 0) :
    (∑ op ∈ (Finset.univ : Finset CrossoverOp), crossoverNormalizedMCB mcb op) = 1 :=
  sum_normalizedMCB_eq_one mcb Finset.univ hsum
/-- Normalized mean confidence bound `NMCB_{op}` across the four `MutationOp` arms. -/
noncomputable def mutationNormalizedMCB (mcb : MutationOp → ℝ) (op : MutationOp) : ℝ :=
  normalizedMCB mcb Finset.univ op
@[simp, grind =] lemma mutationNormalizedMCB_def (mcb : MutationOp → ℝ) (op : MutationOp) :
    mutationNormalizedMCB mcb op = normalizedMCB mcb Finset.univ op := rfl
/-- Normalized MCB values sum to `1` over `(Finset.univ : Finset MutationOp)` when the total
mutation MCB sum is nonzero. -/
theorem sum_mutationNormalizedMCB_eq_one (mcb : MutationOp → ℝ)
    (hsum : (∑ op' ∈ (Finset.univ : Finset MutationOp), mcb op') ≠ 0) :
    (∑ op ∈ (Finset.univ : Finset MutationOp), mutationNormalizedMCB mcb op) = 1 :=
  sum_normalizedMCB_eq_one mcb Finset.univ hsum
/-- Existence of a `CrossoverOp` arm maximizing `ucbScore` across all three crossover operators. -/
theorem exists_max_crossover_ucb (tr : CrossoverOp → ℝ) (trials : CrossoverOp → ℕ) :
    ∃ op : CrossoverOp, ∀ op' : CrossoverOp,
      ucbScore (tr op') (trials op') ≤ ucbScore (tr op) (trials op) := by
  obtain ⟨op, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset CrossoverOp)
    (fun q ↦ ucbScore (tr q) (trials q)) ⟨.pmx, Finset.mem_univ _⟩
  exact ⟨op, fun op' ↦ hmax op' (Finset.mem_univ op')⟩
/-- Existence of a `MutationOp` arm maximizing `ucbScore` across all four mutation operators. -/
theorem exists_max_mutation_ucb (tr : MutationOp → ℝ) (trials : MutationOp → ℕ) :
    ∃ op : MutationOp, ∀ op' : MutationOp,
      ucbScore (tr op') (trials op') ≤ ucbScore (tr op) (trials op) := by
  obtain ⟨op, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset MutationOp)
    (fun q ↦ ucbScore (tr q) (trials q)) ⟨.swap, Finset.mem_univ _⟩
  exact ⟨op, fun op' ↦ hmax op' (Finset.mem_univ op')⟩
/-- Roulette-wheel selection probability of individual `i` in `pop` under weights `w`. -/
noncomputable def rouletteProb {α : Type*} (w : α → ℝ) (pop : Finset α) (i : α) : ℝ :=
  w i / ∑ j ∈ pop, w j
/-- Roulette-wheel probabilities lie in `[0, 1]`, sum to `1`, and are positive when `0 < w i`. -/
theorem rouletteProb_simplex_and_pos {α : Type*} {w : α → ℝ} {pop : Finset α}
    (hw : ∀ j ∈ pop, 0 ≤ w j) (hsum : (∑ j ∈ pop, w j) ≠ 0) :
    (∀ i ∈ pop, 0 ≤ rouletteProb w pop i ∧ rouletteProb w pop i ≤ 1) ∧
      (∑ i ∈ pop, rouletteProb w pop i) = 1 ∧ ∀ i ∈ pop, 0 < w i → 0 < rouletteProb w pop i :=
  ⟨fun _ hi ↦ ⟨normalizedMCB_nonneg hi hw, normalizedMCB_le_one hi hw⟩,
    sum_normalizedMCB_eq_one w pop hsum,
    fun _ hi hwi ↦ div_pos hwi (lt_of_lt_of_le hwi (Finset.single_le_sum hw hi))⟩
/-- Roulette-wheel probability is monotone and strictly monotone when total weight is positive. -/
theorem rouletteProb_mono {α : Type*} {w : α → ℝ} {pop : Finset α} {i j : α}
    (hsum : 0 < ∑ k ∈ pop, w k) :
    (w i ≤ w j → rouletteProb w pop i ≤ rouletteProb w pop j) ∧
      (w i < w j → rouletteProb w pop i < rouletteProb w pop j) :=
  ⟨fun hij ↦ div_le_div_of_nonneg_right hij hsum.le, fun hij ↦ div_lt_div_of_pos_right hij hsum⟩
/-- Environmental-shift reset trigger: `op ∈ ops` outperforms all other `op' ∈ ops` by `> 50%`. -/
def dominatesByHalf {Op : Type*} (score : Op → ℝ) (ops : Finset Op) (op : Op) : Prop :=
  op ∈ ops ∧ ∀ op' ∈ ops, op' ≠ op → (3 / 2 : ℝ) * score op' < score op
/-- Under nonnegative scores, `dominatesByHalf` implies strict maximality and uniqueness; for
positive total score, `dominatesByHalf` is invariant under `normalizedMCB` rescaling. -/
theorem dominatesByHalf_properties {Op : Type*} {score : Op → ℝ} {ops : Finset Op}
    (hscore : ∀ q ∈ ops, 0 ≤ score q) {op : Op} :
    (dominatesByHalf score ops op → (∀ op' ∈ ops, op' ≠ op → score op' < score op) ∧
        ∀ op₂, dominatesByHalf score ops op₂ → op₂ = op) ∧
    (0 < ∑ q ∈ ops, score q →
      (dominatesByHalf (normalizedMCB score ops) ops op ↔ dominatesByHalf score ops op)) := by
  refine ⟨fun hDom ↦ ⟨fun op' hop' hne ↦ by linarith [hDom.2 op' hop' hne, hscore op' hop'],
    fun op₂ hDom₂ ↦ by
      by_contra hne
      linarith [hDom.2 op₂ hDom₂.1 hne, hDom₂.2 op hDom.1 (Ne.symm hne), hscore op hDom.1]⟩,
    fun hsum ↦ ?_⟩
  simp only [dominatesByHalf, normalizedMCB_def]
  refine and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ imp_congr_right fun _ ↦ ?_
  rw [← mul_div_assoc, div_lt_div_iff_of_pos_right hsum]

end BanditAndSelection
end Papers.arxiv_2604_22977
