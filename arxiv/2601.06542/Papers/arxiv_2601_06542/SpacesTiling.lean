module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Corentin Juvigny, Antonín Novák, Jan Mandík, Zdeněk Hanzálek, "Resource-constrained Project
Scheduling with Time-of-Use Energy Tariffs and Machine States: A Logic-based Benders Decomposition
Approach", arXiv:2601.06542, https://arxiv.org/abs/2601.06542. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Optimization.BigM.IntervalIndicator
public import Papers.arxiv_2601_06542.SpacesSegments

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SPACES Tiling Reconstruction Theorem

Formalization of the SPACES transition-and-task tiling predicate and state-trajectory synthesis
for Corentin Juvigny, Antonín Novák, Jan Mandík, and Zdeněk Hanzálek (*Resource-constrained
Project Scheduling with Time-of-Use Energy Tariffs and Machine States: A Logic-based Benders
Decomposition Approach*, Section 3, `arXiv:2601.06542v2`):

1. **One-hot extraction helper**: `Papers.arxiv_2601_06542.exists_unique_binary_one_Icc`
   extracting the unique active coordinate `i ∈ Finset.Icc a b` of any binary vector summing to
   `1`.
2. **SPACES tiling & energy cost**: `Papers.arxiv_2601_06542.IsSpacesTiling` and
   `Papers.arxiv_2601_06542.spacesTilingTEC`, capturing the repaired time-indexed machine-state
   coverage equality `\eqref{eq:ilp_machine_states}` on `energyTasksFinset I`.
3. **Exact trajectory synthesis**: `Papers.arxiv_2601_06542.exists_statePath_of_isSpacesTiling`,
   inductively stitching optimal SPACES segments and unit-step processing runs into a feasible
   `StatePath I.diagram .off 0 .off I.horizon` whose interval TOU energy cost equals
   `spacesTilingTEC I x z`.

## Main declarations

- **Binary indicator helper**: `Papers.arxiv_2601_06542.exists_unique_binary_one_Icc`.
- **SPACES tiling & reconstruction**: `Papers.arxiv_2601_06542.IsSpacesTiling`,
  `Papers.arxiv_2601_06542.spacesTilingTEC`,
  `Papers.arxiv_2601_06542.exists_statePath_of_isSpacesTiling`.

## Source correspondence

Corresponds to `main_arxiv.tex`, Section 3
(`\eqref{eq:ilp_machine_states}` and `\eqref{eq:ilp_obj}`, lines 486 and 492) and Section 5.1.1
(line 782).

## Source formalization notes

In `main_arxiv.tex` (`arXiv:2601.06542v2`), revision v2 repaired
v1's inner summand `x_{ji}` in `\eqref{eq:ilp_machine_states}` (line 492) to `x_{jt'}`, while
retaining free index `i` in `^i` and `m = i + 1` inside `\forall t \in \mathcal{I}` (whereas the
Master copy at line 782 writes `t` consistently; `erratum_ilp_machine_states_free_index`).
`IsSpacesTiling` uses consistent outer/upper index `i` and inner summand `x j i'`.
-/

@[expose] public section

namespace Papers.arxiv_2601_06542

open Optimization (IsBinary)

section SpacesTiling

variable {Task Res : Type*} [Fintype Task]

/-- Any binary vector `x : ℕ → ℝ` on `Finset.Icc a b` summing to `1` takes the value `1` at a
unique index `i ∈ Finset.Icc a b`. -/
theorem exists_unique_binary_one_Icc {x : ℕ → ℝ} {a b : ℕ}
    (hbin : ∀ i ∈ Finset.Icc a b, IsBinary (x i))
    (hsum : ∑ i ∈ Finset.Icc a b, x i = 1) :
    ∃! i : ℕ, i ∈ Finset.Icc a b ∧ x i = 1 := by
  classical
  have hpos : ∃ i ∈ Finset.Icc a b, x i = 1 := by
    by_contra hnone; push Not at hnone
    have hzero : ∑ i ∈ Finset.Icc a b, x i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ (hbin i hi).eq_zero_of_ne_one (hnone i hi)
    linarith
  obtain ⟨i₀, hi₀, hx₀⟩ := hpos
  refine ⟨i₀, ⟨hi₀, hx₀⟩, fun i' ⟨hi', hx'⟩ ↦ ?_⟩
  by_contra hne
  have hsub : ({i', i₀} : Finset ℕ) ⊆ Finset.Icc a b := fun u hu ↦ by
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact hi'
    · exact Finset.mem_singleton.mp hu' ▸ hi₀
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i hi _ ↦ (hbin i hi).nonneg
  rw [Finset.sum_pair hne, hx', hx₀, hsum] at hle
  linarith

/-- Valid SPACES transition-and-task tiling of `{1, ..., I.horizon}` on `energyTasksFinset I`:
every energy-intensive task `j` has a unique 1-indexed start interval `s₁ j ∈ [2, h - p_j]` and
every horizon interval `i` is covered either by a running energy-intensive task or by a unique
feasible SPACES transition segment `z l m = 1` (`1 ≤ l ≤ i < m ≤ h + 1`). -/
def IsSpacesTiling (I : RCPSPTOUInstance Task Res)
    (x : Task → ℕ → ℝ) (z : ℕ → ℕ → ℝ) : Prop :=
  (∀ j ∈ energyTasksFinset I, ∀ i ∈ Finset.Icc 1 I.horizon, IsBinary (x j i)) ∧
    (∀ j ∈ energyTasksFinset I, ∑ i ∈ Finset.Icc 1 I.horizon, x j i = 1) ∧
    (∀ j ∈ energyTasksFinset I, ∀ i ∈ Finset.Icc 1 I.horizon,
      x j i = 1 → 2 ≤ i ∧ i + I.procTime j ≤ I.horizon) ∧
    (∀ l ∈ Finset.Icc 1 I.horizon, ∀ m ∈ Finset.Icc (l + 1) (I.horizon + 1),
      IsBinary (z l m)) ∧
    (∀ l ∈ Finset.Icc 1 I.horizon, ∀ m ∈ Finset.Icc (l + 1) (I.horizon + 1),
      z l m = 1 → spacesSegCost I (l - 1) (m - 1) ≠ ⊤) ∧
    ∀ i ∈ Finset.Icc 1 I.horizon,
      (∑ j ∈ energyTasksFinset I,
          ∑ i' ∈ Finset.Icc (max 1 (i + 1 - I.procTime j)) i, x j i') +
        ∑ l ∈ Finset.Icc 1 i, ∑ m ∈ Finset.Icc (i + 1) (I.horizon + 1), z l m = 1

lemma isSpacesTiling_def (I : RCPSPTOUInstance Task Res) (x : Task → ℕ → ℝ) (z : ℕ → ℕ → ℝ) :
    IsSpacesTiling I x z =
      ((∀ j ∈ energyTasksFinset I, ∀ i ∈ Finset.Icc 1 I.horizon, IsBinary (x j i)) ∧
        (∀ j ∈ energyTasksFinset I, ∑ i ∈ Finset.Icc 1 I.horizon, x j i = 1) ∧
        (∀ j ∈ energyTasksFinset I, ∀ i ∈ Finset.Icc 1 I.horizon,
          x j i = 1 → 2 ≤ i ∧ i + I.procTime j ≤ I.horizon) ∧
        (∀ l ∈ Finset.Icc 1 I.horizon, ∀ m ∈ Finset.Icc (l + 1) (I.horizon + 1),
          IsBinary (z l m)) ∧
        (∀ l ∈ Finset.Icc 1 I.horizon, ∀ m ∈ Finset.Icc (l + 1) (I.horizon + 1),
          z l m = 1 → spacesSegCost I (l - 1) (m - 1) ≠ ⊤) ∧
        ∀ i ∈ Finset.Icc 1 I.horizon,
          (∑ j ∈ energyTasksFinset I,
              ∑ i' ∈ Finset.Icc (max 1 (i + 1 - I.procTime j)) i, x j i') +
            ∑ l ∈ Finset.Icc 1 i, ∑ m ∈ Finset.Icc (i + 1) (I.horizon + 1), z l m = 1) := rfl

@[simp, grind =]
lemma isSpacesTiling_iff {I : RCPSPTOUInstance Task Res} {x : Task → ℕ → ℝ} {z : ℕ → ℕ → ℝ} :
    IsSpacesTiling I x z ↔
      (∀ j ∈ energyTasksFinset I, ∀ i ∈ Finset.Icc 1 I.horizon, IsBinary (x j i)) ∧
        (∀ j ∈ energyTasksFinset I, ∑ i ∈ Finset.Icc 1 I.horizon, x j i = 1) ∧
        (∀ j ∈ energyTasksFinset I, ∀ i ∈ Finset.Icc 1 I.horizon,
          x j i = 1 → 2 ≤ i ∧ i + I.procTime j ≤ I.horizon) ∧
        (∀ l ∈ Finset.Icc 1 I.horizon, ∀ m ∈ Finset.Icc (l + 1) (I.horizon + 1),
          IsBinary (z l m)) ∧
        (∀ l ∈ Finset.Icc 1 I.horizon, ∀ m ∈ Finset.Icc (l + 1) (I.horizon + 1),
          z l m = 1 → spacesSegCost I (l - 1) (m - 1) ≠ ⊤) ∧
        ∀ i ∈ Finset.Icc 1 I.horizon,
          (∑ j ∈ energyTasksFinset I,
              ∑ i' ∈ Finset.Icc (max 1 (i + 1 - I.procTime j)) i, x j i') +
            ∑ l ∈ Finset.Icc 1 i, ∑ m ∈ Finset.Icc (i + 1) (I.horizon + 1), z l m = 1 :=
  Iff.rfl

/-- Total energy cost of a SPACES tiling `(x, z)` combining energy-intensive task processing costs
`c^{job}` and optimal SPACES transition costs `c^*`. -/
noncomputable def spacesTilingTEC (I : RCPSPTOUInstance Task Res)
    (x : Task → ℕ → ℝ) (z : ℕ → ℕ → ℝ) : ℝ :=
  (∑ j ∈ energyTasksFinset I, ∑ i ∈ Finset.Icc 1 I.horizon,
      jobEnergyCost I j (i - 1) * x j i) +
    ∑ l ∈ Finset.Icc 1 I.horizon, ∑ m ∈ Finset.Icc (l + 1) (I.horizon + 1),
      spacesSegCostReal I (l - 1) (m - 1) * z l m

lemma spacesTilingTEC_def (I : RCPSPTOUInstance Task Res) (x : Task → ℕ → ℝ) (z : ℕ → ℕ → ℝ) :
    spacesTilingTEC I x z =
      (∑ j ∈ energyTasksFinset I, ∑ i ∈ Finset.Icc 1 I.horizon,
          jobEnergyCost I j (i - 1) * x j i) +
        ∑ l ∈ Finset.Icc 1 I.horizon, ∑ m ∈ Finset.Icc (l + 1) (I.horizon + 1),
          spacesSegCostReal I (l - 1) (m - 1) * z l m := rfl

private lemma tiling_split_sum_eq_one {I : RCPSPTOUInstance Task Res} {x : Task → ℕ → ℝ}
    {z : ℕ → ℕ → ℝ} (htil : IsSpacesTiling I x z) {i : ℕ} (hi : i ∈ Finset.Icc 1 I.horizon) :
    (∃ j ∈ energyTasksFinset I,
        ∃ i' ∈ Finset.Icc (max 1 (i + 1 - I.procTime j)) i, x j i' = 1) ∨
      (∃ l ∈ Finset.Icc 1 i, ∃ m ∈ Finset.Icc (i + 1) (I.horizon + 1), z l m = 1) := by
  have hiH : i ≤ I.horizon := (Finset.mem_Icc.mp hi).2
  by_contra hnone
  push Not at hnone
  have h1 : ∑ j ∈ energyTasksFinset I,
      ∑ i' ∈ Finset.Icc (max 1 (i + 1 - I.procTime j)) i, x j i' = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun i' hi' ↦ ?_
    have hi'H : i' ∈ Finset.Icc 1 I.horizon := by
      have hm := Finset.mem_Icc.mp hi'
      exact Finset.mem_Icc.mpr ⟨(le_max_left 1 _).trans hm.1, hm.2.trans hiH⟩
    exact (htil.1 j hj i' hi'H).eq_zero_of_ne_one (hnone.1 j hj i' hi')
  have h2 : ∑ l ∈ Finset.Icc 1 i, ∑ m ∈ Finset.Icc (i + 1) (I.horizon + 1), z l m = 0 := by
    refine Finset.sum_eq_zero fun l hl ↦ Finset.sum_eq_zero fun m hm ↦ ?_
    have hlH : l ∈ Finset.Icc 1 I.horizon := by
      have hlm := Finset.mem_Icc.mp hl
      exact Finset.mem_Icc.mpr ⟨hlm.1, hlm.2.trans hiH⟩
    have hmH : m ∈ Finset.Icc (l + 1) (I.horizon + 1) := by
      have hlm := Finset.mem_Icc.mp hl
      have hmm := Finset.mem_Icc.mp hm
      exact Finset.mem_Icc.mpr ⟨by omega, hmm.2⟩
    exact (htil.2.2.2.1 l hlH m hmH).eq_zero_of_ne_one (hnone.2 l hl m hm)
  have heq := htil.2.2.2.2.2 i hi
  linarith

private lemma tiling_task_covers_interval {I : RCPSPTOUInstance Task Res} {x : Task → ℕ → ℝ}
    {z : ℕ → ℕ → ℝ} (htil : IsSpacesTiling I x z) {j : Task} (hj : j ∈ energyTasksFinset I)
    {s₁ : ℕ} (hs1 : s₁ ∈ Finset.Icc 1 I.horizon) (hxs : x j s₁ = 1)
    {i : ℕ} (hi1 : s₁ ≤ i) (hi2 : i ≤ s₁ + I.procTime j - 1) :
    (∀ j' ∈ energyTasksFinset I,
      ∀ i' ∈ Finset.Icc (max 1 (i + 1 - I.procTime j')) i, (j', i') ≠ (j, s₁) → x j' i' = 0) ∧
    (∀ l ∈ Finset.Icc 1 i, ∀ m ∈ Finset.Icc (i + 1) (I.horizon + 1), z l m = 0) := by
  classical
  have hbnd := htil.2.2.1 j hj s₁ hs1 hxs
  have hp := I.procTime_pos j
  have hiH : i ∈ Finset.Icc 1 I.horizon := by
    have hm := Finset.mem_Icc.mp hs1
    exact Finset.mem_Icc.mpr ⟨hm.1.trans hi1, by omega⟩
  have heq := htil.2.2.2.2.2 i hiH
  have hs1_in : s₁ ∈ Finset.Icc (max 1 (i + 1 - I.procTime j)) i := by
    have hm := Finset.mem_Icc.mp hs1
    exact Finset.mem_Icc.mpr ⟨max_le hm.1 (by omega), hi1⟩
  have hx_nonneg : ∀ j' ∈ energyTasksFinset I,
      ∀ i' ∈ Finset.Icc (max 1 (i + 1 - I.procTime j')) i, 0 ≤ x j' i' := by
    intro j' hj' i' hi'
    have hm := Finset.mem_Icc.mp hi'
    have hi'H : i' ∈ Finset.Icc 1 I.horizon :=
      Finset.mem_Icc.mpr ⟨(le_max_left 1 _).trans hm.1, hm.2.trans (Finset.mem_Icc.mp hiH).2⟩
    exact (htil.1 j' hj' i' hi'H).nonneg
  have hz_nonneg : ∀ l ∈ Finset.Icc 1 i, ∀ m ∈ Finset.Icc (i + 1) (I.horizon + 1),
      0 ≤ z l m := by
    intro l hl m hm
    have hlH : l ∈ Finset.Icc 1 I.horizon :=
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hl).1, (Finset.mem_Icc.mp hl).2.trans
        (Finset.mem_Icc.mp hiH).2⟩
    have hmH : m ∈ Finset.Icc (l + 1) (I.horizon + 1) := by
      have hl' := (Finset.mem_Icc.mp hl).2
      have hm' := (Finset.mem_Icc.mp hm).1
      exact Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hm).2⟩
    exact (htil.2.2.2.1 l hlH m hmH).nonneg
  have hsum_j : ∑ i' ∈ Finset.Icc (max 1 (i + 1 - I.procTime j)) i, x j i' =
      x j s₁ + ∑ i' ∈ (Finset.Icc (max 1 (i + 1 - I.procTime j)) i).erase s₁, x j i' :=
    (Finset.add_sum_erase _ _ hs1_in).symm
  have hsum_all : ∑ j' ∈ energyTasksFinset I,
      ∑ i' ∈ Finset.Icc (max 1 (i + 1 - I.procTime j')) i, x j' i' =
      (∑ i' ∈ Finset.Icc (max 1 (i + 1 - I.procTime j)) i, x j i') +
        ∑ j' ∈ (energyTasksFinset I).erase j,
          ∑ i' ∈ Finset.Icc (max 1 (i + 1 - I.procTime j')) i, x j' i' :=
    (Finset.add_sum_erase _ _ hj).symm
  rw [hsum_all, hsum_j, hxs] at heq
  have hr1 : 0 ≤ ∑ i' ∈ (Finset.Icc (max 1 (i + 1 - I.procTime j)) i).erase s₁, x j i' :=
    Finset.sum_nonneg fun i' hi' ↦ hx_nonneg j hj i' (Finset.mem_of_mem_erase hi')
  have hr2 : 0 ≤ ∑ j' ∈ (energyTasksFinset I).erase j,
      ∑ i' ∈ Finset.Icc (max 1 (i + 1 - I.procTime j')) i, x j' i' :=
    Finset.sum_nonneg fun j' hj' ↦ Finset.sum_nonneg fun i' hi' ↦
      hx_nonneg j' (Finset.mem_of_mem_erase hj') i' hi'
  have hr3 : 0 ≤ ∑ l ∈ Finset.Icc 1 i, ∑ m ∈ Finset.Icc (i + 1) (I.horizon + 1), z l m :=
    Finset.sum_nonneg fun l hl ↦ Finset.sum_nonneg fun m hm ↦ hz_nonneg l hl m hm
  have hzero1 : ∑ i' ∈ (Finset.Icc (max 1 (i + 1 - I.procTime j)) i).erase s₁, x j i' = 0 := by
    linarith
  have hzero2 : ∑ j' ∈ (energyTasksFinset I).erase j,
      ∑ i' ∈ Finset.Icc (max 1 (i + 1 - I.procTime j')) i, x j' i' = 0 := by
    linarith
  have hzero3 : ∑ l ∈ Finset.Icc 1 i, ∑ m ∈ Finset.Icc (i + 1) (I.horizon + 1), z l m = 0 := by
    linarith
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i' hi' ↦
      hx_nonneg j hj i' (Finset.mem_of_mem_erase hi')] at hzero1
  rw [Finset.sum_eq_zero_iff_of_nonneg fun j' hj' ↦ Finset.sum_nonneg fun i' hi' ↦
      hx_nonneg j' (Finset.mem_of_mem_erase hj') i' hi'] at hzero2
  rw [Finset.sum_eq_zero_iff_of_nonneg fun l hl ↦ Finset.sum_nonneg fun m hm ↦
      hz_nonneg l hl m hm] at hzero3
  refine ⟨fun j' hj' i' hi' hne ↦ ?_, fun l hl m hm ↦ ?_⟩
  · by_cases hjeq : j' = j
    · subst hjeq
      have hi'ne : i' ≠ s₁ := fun h ↦ hne (Prod.ext rfl h)
      exact hzero1 i' (Finset.mem_erase.mpr ⟨hi'ne, hi'⟩)
    · have hrow := hzero2 j' (Finset.mem_erase.mpr ⟨hjeq, hj'⟩)
      rw [Finset.sum_eq_zero_iff_of_nonneg fun i'' hi'' ↦ hx_nonneg j' hj' i'' hi''] at hrow
      exact hrow i' hi'
  · have hrow := hzero3 l hl
    rw [Finset.sum_eq_zero_iff_of_nonneg fun m' hm' ↦ hz_nonneg l hl m' hm'] at hrow
    exact hrow m hm

private lemma tiling_z_covers_interval {I : RCPSPTOUInstance Task Res} {x : Task → ℕ → ℝ}
    {z : ℕ → ℕ → ℝ} (htil : IsSpacesTiling I x z)
    {l₀ m₀ : ℕ} (hl₀ : l₀ ∈ Finset.Icc 1 I.horizon)
    (hm₀ : m₀ ∈ Finset.Icc (l₀ + 1) (I.horizon + 1)) (hz : z l₀ m₀ = 1)
    {i : ℕ} (hi1 : l₀ ≤ i) (hi2 : i ≤ m₀ - 1) :
    (∀ j' ∈ energyTasksFinset I,
      ∀ i' ∈ Finset.Icc (max 1 (i + 1 - I.procTime j')) i, x j' i' = 0) ∧
    (∀ l ∈ Finset.Icc 1 i, ∀ m ∈ Finset.Icc (i + 1) (I.horizon + 1),
      (l, m) ≠ (l₀, m₀) → z l m = 0) := by
  have hl₀m := Finset.mem_Icc.mp hl₀
  have hm₀m := Finset.mem_Icc.mp hm₀
  have hiH : i ∈ Finset.Icc 1 I.horizon := Finset.mem_Icc.mpr ⟨hl₀m.1.trans hi1, by omega⟩
  have heq := htil.2.2.2.2.2 i hiH
  have hl₀_in : l₀ ∈ Finset.Icc 1 i := Finset.mem_Icc.mpr ⟨hl₀m.1, hi1⟩
  have hm₀_in : m₀ ∈ Finset.Icc (i + 1) (I.horizon + 1) :=
    Finset.mem_Icc.mpr ⟨by omega, hm₀m.2⟩
  have hx_nonneg : ∀ j' ∈ energyTasksFinset I,
      ∀ i' ∈ Finset.Icc (max 1 (i + 1 - I.procTime j')) i, 0 ≤ x j' i' := by
    intro j' hj' i' hi'
    have hm := Finset.mem_Icc.mp hi'
    have hi'H : i' ∈ Finset.Icc 1 I.horizon :=
      Finset.mem_Icc.mpr ⟨(le_max_left 1 _).trans hm.1, hm.2.trans (Finset.mem_Icc.mp hiH).2⟩
    exact (htil.1 j' hj' i' hi'H).nonneg
  have hz_nonneg : ∀ l ∈ Finset.Icc 1 i, ∀ m ∈ Finset.Icc (i + 1) (I.horizon + 1),
      0 ≤ z l m := by
    intro l hl m hm
    have hlH : l ∈ Finset.Icc 1 I.horizon :=
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hl).1, (Finset.mem_Icc.mp hl).2.trans
        (Finset.mem_Icc.mp hiH).2⟩
    have hmH : m ∈ Finset.Icc (l + 1) (I.horizon + 1) := by
      have hl' := (Finset.mem_Icc.mp hl).2
      have hm' := (Finset.mem_Icc.mp hm).1
      exact Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hm).2⟩
    exact (htil.2.2.2.1 l hlH m hmH).nonneg
  have hsum_l0 : ∑ m ∈ Finset.Icc (i + 1) (I.horizon + 1), z l₀ m =
      z l₀ m₀ + ∑ m ∈ (Finset.Icc (i + 1) (I.horizon + 1)).erase m₀, z l₀ m :=
    (Finset.add_sum_erase _ _ hm₀_in).symm
  have hsum_z : ∑ l ∈ Finset.Icc 1 i, ∑ m ∈ Finset.Icc (i + 1) (I.horizon + 1), z l m =
      (∑ m ∈ Finset.Icc (i + 1) (I.horizon + 1), z l₀ m) +
        ∑ l ∈ (Finset.Icc 1 i).erase l₀, ∑ m ∈ Finset.Icc (i + 1) (I.horizon + 1), z l m :=
    (Finset.add_sum_erase _ _ hl₀_in).symm
  rw [hsum_z, hsum_l0, hz] at heq
  have hr1 : 0 ≤ ∑ j' ∈ energyTasksFinset I,
      ∑ i' ∈ Finset.Icc (max 1 (i + 1 - I.procTime j')) i, x j' i' :=
    Finset.sum_nonneg fun j' hj' ↦ Finset.sum_nonneg fun i' hi' ↦ hx_nonneg j' hj' i' hi'
  have hr2 : 0 ≤ ∑ m ∈ (Finset.Icc (i + 1) (I.horizon + 1)).erase m₀, z l₀ m :=
    Finset.sum_nonneg fun m hm ↦ hz_nonneg l₀ hl₀_in m (Finset.mem_of_mem_erase hm)
  have hr3 : 0 ≤ ∑ l ∈ (Finset.Icc 1 i).erase l₀,
      ∑ m ∈ Finset.Icc (i + 1) (I.horizon + 1), z l m :=
    Finset.sum_nonneg fun l hl ↦ Finset.sum_nonneg fun m hm ↦
      hz_nonneg l (Finset.mem_of_mem_erase hl) m hm
  have hzero1 : ∑ j' ∈ energyTasksFinset I,
      ∑ i' ∈ Finset.Icc (max 1 (i + 1 - I.procTime j')) i, x j' i' = 0 := by linarith
  have hzero2 : ∑ m ∈ (Finset.Icc (i + 1) (I.horizon + 1)).erase m₀, z l₀ m = 0 := by linarith
  have hzero3 : ∑ l ∈ (Finset.Icc 1 i).erase l₀,
      ∑ m ∈ Finset.Icc (i + 1) (I.horizon + 1), z l m = 0 := by linarith
  rw [Finset.sum_eq_zero_iff_of_nonneg fun j' hj' ↦ Finset.sum_nonneg fun i' hi' ↦
      hx_nonneg j' hj' i' hi'] at hzero1
  rw [Finset.sum_eq_zero_iff_of_nonneg fun m hm ↦
      hz_nonneg l₀ hl₀_in m (Finset.mem_of_mem_erase hm)] at hzero2
  rw [Finset.sum_eq_zero_iff_of_nonneg fun l hl ↦ Finset.sum_nonneg fun m hm ↦
      hz_nonneg l (Finset.mem_of_mem_erase hl) m hm] at hzero3
  refine ⟨fun j' hj' i' hi' ↦ ?_, fun l hl m hm hne ↦ ?_⟩
  · have hrow := hzero1 j' hj'
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i'' hi'' ↦ hx_nonneg j' hj' i'' hi''] at hrow
    exact hrow i' hi'
  · by_cases hleq : l = l₀
    · subst hleq
      have hmne : m ≠ m₀ := fun h ↦ hne (Prod.ext rfl h)
      exact hzero2 m (Finset.mem_erase.mpr ⟨hmne, hm⟩)
    · have hrow := hzero3 l (Finset.mem_erase.mpr ⟨hleq, hl⟩)
      rw [Finset.sum_eq_zero_iff_of_nonneg fun m' hm' ↦ hz_nonneg l hl m' hm'] at hrow
      exact hrow m hm

private def TilingBoundaryClean (I : RCPSPTOUInstance Task Res)
    (x : Task → ℕ → ℝ) (z : ℕ → ℕ → ℝ) (k : ℕ) : Prop :=
  (∀ j ∈ energyTasksFinset I, ∀ i' ∈ Finset.Icc 1 I.horizon, x j i' = 1 →
    k < i' ∨ i' + I.procTime j - 1 ≤ k) ∧
  (∀ l ∈ Finset.Icc 1 I.horizon, ∀ m ∈ Finset.Icc (l + 1) (I.horizon + 1), z l m = 1 →
    k < l ∨ m - 1 ≤ k)

private lemma tilingBoundaryClean_zero (I : RCPSPTOUInstance Task Res)
    (x : Task → ℕ → ℝ) (z : ℕ → ℕ → ℝ) : TilingBoundaryClean I x z 0 := by
  refine ⟨fun j _ i' hi' _ ↦ Or.inl (Finset.mem_Icc.mp hi').1,
    fun l hl _ _ _ ↦ Or.inl (Finset.mem_Icc.mp hl).1⟩

private lemma tilingBoundaryClean_of_task {I : RCPSPTOUInstance Task Res} {x : Task → ℕ → ℝ}
    {z : ℕ → ℕ → ℝ} (htil : IsSpacesTiling I x z) {j : Task} (hj : j ∈ energyTasksFinset I)
    {s₁ : ℕ} (hs1 : s₁ ∈ Finset.Icc 1 I.horizon) (hxs : x j s₁ = 1) :
    TilingBoundaryClean I x z (s₁ + I.procTime j - 1) := by
  have hp := I.procTime_pos j
  have hcov := tiling_task_covers_interval htil hj hs1 hxs (i := s₁ + I.procTime j - 1)
    (by omega) le_rfl
  refine ⟨fun j' hj' i' hi' hxi' ↦ ?_, fun l hl m hm hzm ↦ ?_⟩
  · by_cases hlt : s₁ + I.procTime j - 1 < i'
    · exact Or.inl hlt
    · right
      by_contra hgt
      have hi'_in : i' ∈ Finset.Icc (max 1 (s₁ + I.procTime j - 1 + 1 - I.procTime j'))
          (s₁ + I.procTime j - 1) :=
        Finset.mem_Icc.mpr ⟨max_le (Finset.mem_Icc.mp hi').1 (by omega), by omega⟩
      by_cases hpair : (j', i') = (j, s₁)
      · rcases Prod.ext_iff.mp hpair with ⟨rfl, rfl⟩
        exact absurd le_rfl hgt
      · have h0 := hcov.1 j' hj' i' hi'_in hpair
        linarith
  · by_cases hlt : s₁ + I.procTime j - 1 < l
    · exact Or.inl hlt
    · right
      by_contra hgt
      have hl_in : l ∈ Finset.Icc 1 (s₁ + I.procTime j - 1) :=
        Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hl).1, by omega⟩
      have hm_in : m ∈ Finset.Icc (s₁ + I.procTime j - 1 + 1) (I.horizon + 1) :=
        Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hm).2⟩
      have h0 := hcov.2 l hl_in m hm_in
      linarith

private lemma tilingBoundaryClean_of_z {I : RCPSPTOUInstance Task Res} {x : Task → ℕ → ℝ}
    {z : ℕ → ℕ → ℝ} (htil : IsSpacesTiling I x z) {l₀ m₀ : ℕ}
    (hl₀ : l₀ ∈ Finset.Icc 1 I.horizon) (hm₀ : m₀ ∈ Finset.Icc (l₀ + 1) (I.horizon + 1))
    (hz : z l₀ m₀ = 1) :
    TilingBoundaryClean I x z (m₀ - 1) := by
  have hm₀m := Finset.mem_Icc.mp hm₀
  have hcov := tiling_z_covers_interval htil hl₀ hm₀ hz (i := m₀ - 1) (by omega) le_rfl
  refine ⟨fun j' hj' i' hi' hxi' ↦ ?_, fun l hl m hm hzm ↦ ?_⟩
  · by_cases hlt : m₀ - 1 < i'
    · exact Or.inl hlt
    · right
      by_contra hgt
      have hi'_in : i' ∈ Finset.Icc (max 1 (m₀ - 1 + 1 - I.procTime j')) (m₀ - 1) :=
        Finset.mem_Icc.mpr ⟨max_le (Finset.mem_Icc.mp hi').1 (by omega), by omega⟩
      have h0 := hcov.1 j' hj' i' hi'_in
      linarith
  · by_cases hlt : m₀ - 1 < l
    · exact Or.inl hlt
    · right
      by_contra hgt
      have hl_in : l ∈ Finset.Icc 1 (m₀ - 1) :=
        Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hl).1, by omega⟩
      have hm_in : m ∈ Finset.Icc (m₀ - 1 + 1) (I.horizon + 1) :=
        Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hm).2⟩
      by_cases hpair : (l, m) = (l₀, m₀)
      · rcases Prod.ext_iff.mp hpair with ⟨rfl, rfl⟩
        exact absurd le_rfl hgt
      · have h0 := hcov.2 l hl_in m hm_in hpair
        linarith

private lemma tiling_suffix_reconstruct {I : RCPSPTOUInstance Task Res}
    (hproc : I.diagram.transTime .proc .proc = (1 : ℕ))
    {x : Task → ℕ → ℝ} {z : ℕ → ℕ → ℝ} (htil : IsSpacesTiling I x z)
    {s₁ : Task → ℕ}
    (hs1_mem : ∀ j ∈ energyTasksFinset I, s₁ j ∈ Finset.Icc 1 I.horizon)
    (hs1_eq : ∀ j ∈ energyTasksFinset I, x j (s₁ j) = 1)
    (hs1_zero : ∀ j ∈ energyTasksFinset I, ∀ i ∈ Finset.Icc 1 I.horizon,
      i ≠ s₁ j → x j i = 0) :
    ∀ (d k : ℕ), I.horizon - k = d → k ≤ I.horizon →
      TilingBoundaryClean I x z k →
      ∃ p : StatePath I.diagram (spacesStateAt I.horizon k) k .off I.horizon,
        (k = 0 → 0 < I.horizon → p.startsOff) ∧
        (k < I.horizon → p.endsOff) ∧
        (∀ j ∈ energyTasksFinset I, k + 1 ≤ s₁ j →
          ∀ i ∈ Finset.Icc (s₁ j) (s₁ j + I.procTime j - 1), p.isProcInterval i) ∧
        p.energyCost I.energyCost =
          (∑ j ∈ (energyTasksFinset I).filter (fun j ↦ k + 1 ≤ s₁ j),
              jobEnergyCost I j (s₁ j - 1)) +
            ∑ l ∈ Finset.Icc (k + 1) I.horizon,
              ∑ m ∈ Finset.Icc (l + 1) (I.horizon + 1),
                spacesSegCostReal I (l - 1) (m - 1) * z l m := by
  classical
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro k hd hk hclean
    by_cases hkh : k = I.horizon
    · subst hkh
      have hemp_j : (energyTasksFinset I).filter (fun j ↦ I.horizon + 1 ≤ s₁ j) = ∅ := by
        ext j
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hj
        have hm := (Finset.mem_Icc.mp (hs1_mem j hj)).2
        omega
      have hemp_l : Finset.Icc (I.horizon + 1) I.horizon = ∅ := by
        ext l; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      let pNil : StatePath I.diagram (spacesStateAt I.horizon I.horizon) I.horizon .off I.horizon :=
        statePathCast (spacesStateAt_horizon I.horizon).symm rfl (StatePath.nil .off I.horizon)
      refine ⟨pNil, fun hk0 hpos ↦ by omega, fun hlt ↦ by omega, fun j hj hle ↦ by
        have hm := (Finset.mem_Icc.mp (hs1_mem j hj)).2; omega, ?_⟩
      rw [hemp_j, hemp_l, Finset.sum_empty, Finset.sum_empty, add_zero]
      simp [pNil]
    · have hklt : k < I.horizon := lt_of_le_of_ne hk hkh
      have hi_mem : k + 1 ∈ Finset.Icc 1 I.horizon := Finset.mem_Icc.mpr ⟨by omega, hklt⟩
      rcases tiling_split_sum_eq_one htil hi_mem with
          ⟨j₀, hj₀, i₀, hi₀, hx₀⟩ | ⟨l₀, hl₀, m₀, hm₀, hz₀⟩
      · have hi₀_m := Finset.mem_Icc.mp hi₀
        have hi₀H : i₀ ∈ Finset.Icc 1 I.horizon :=
          Finset.mem_Icc.mpr ⟨(le_max_left 1 _).trans hi₀_m.1, hi₀_m.2.trans hklt⟩
        have hp₀ := I.procTime_pos j₀
        have hi₀_eq : i₀ = k + 1 := by
          rcases hclean.1 j₀ hj₀ i₀ hi₀H hx₀ with hgt | hle
          · omega
          · have hmax := (le_max_right 1 _).trans hi₀_m.1
            omega
        subst hi₀_eq
        have hs₁_eq_j₀ : s₁ j₀ = k + 1 := by
          by_contra hne
          have h0 := hs1_zero j₀ hj₀ (k + 1) hi_mem fun h ↦ hne h.symm
          linarith
        have hbnd := htil.2.2.1 j₀ hj₀ (k + 1) hi_mem hx₀
        have hk_pos : 0 < k := by omega
        let k' : ℕ := k + I.procTime j₀
        have hk'_lt : k' < I.horizon := by dsimp [k']; omega
        have hk'_eq : k + 1 + I.procTime j₀ - 1 = k' := by dsimp [k']; omega
        have hk'_le : k' ≤ I.horizon := hk'_lt.le
        have hd' : I.horizon - k' < d := by dsimp [k']; omega
        have hclean' : TilingBoundaryClean I x z k' := by
          rw [← hk'_eq]
          exact tilingBoundaryClean_of_task htil hj₀ hi_mem hx₀
        obtain ⟨pR, _, hR_end, hR_proc, hR_cost⟩ :=
          ih (I.horizon - k') hd' k' rfl hk'_le hclean'
        have hsk : spacesStateAt I.horizon k = .proc := spacesStateAt_interior hk_pos hklt
        have hsk' : spacesStateAt I.horizon k' = .proc :=
          spacesStateAt_interior (by dsimp [k']; omega) hk'_lt
        let pStep : StatePath I.diagram (spacesStateAt I.horizon k) k
            (spacesStateAt I.horizon k') k' :=
          statePathCast hsk.symm hsk'.symm (makeProcPath I.diagram hproc k (I.procTime j₀))
        have hpStep_trans : ∀ i, k + 1 ≤ i → i ≤ k' →
            pStep.transAt i = (.proc, .proc) := fun i hi1 hi2 ↦ by
          dsimp only [pStep]
          rw [statePathCast_transAt]
          exact makeProcPath_transAt I.diagram hproc k (I.procTime j₀) i hi1 hi2
        have hpStep_cost : pStep.energyCost I.energyCost = jobEnergyCost I j₀ k := by
          dsimp only [pStep]
          rw [statePathCast_energyCost, makeProcPath_energyCost, jobEnergyCost_def]
        have hcov : ∀ {i : ℕ}, k + 1 ≤ i → i ≤ k + 1 + I.procTime j₀ - 1 →
            (∀ j' ∈ energyTasksFinset I,
              ∀ i' ∈ Finset.Icc (max 1 (i + 1 - I.procTime j')) i,
                (j', i') ≠ (j₀, k + 1) → x j' i' = 0) ∧
            (∀ l ∈ Finset.Icc 1 i, ∀ m ∈ Finset.Icc (i + 1) (I.horizon + 1), z l m = 0) :=
          fun hi1 hi2 ↦ tiling_task_covers_interval htil hj₀ hi_mem hx₀ hi1 hi2
        have hno_z_mid : ∀ l ∈ Finset.Icc (k + 1) k',
            ∀ m ∈ Finset.Icc (l + 1) (I.horizon + 1), z l m = 0 := by
          intro l hl m hm
          have hlm := Finset.mem_Icc.mp hl
          have hmm := Finset.mem_Icc.mp hm
          exact (hcov hlm.1 (by dsimp [k'] at hlm; omega)).2 l
            (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi_mem).1.trans hlm.1, le_rfl⟩)
            m (Finset.mem_Icc.mpr ⟨hmm.1, hmm.2⟩)
        have hno_j_mid : ∀ j ∈ energyTasksFinset I, j ≠ j₀ →
            k + 1 ≤ s₁ j → k' + 1 ≤ s₁ j := by
          intro j hj hne hge
          by_contra hlt
          have hle_k' : s₁ j ≤ k' := by omega
          have hp := I.procTime_pos j
          have hcov_s := (hcov hge (by dsimp [k'] at hle_k'; omega)).1 j hj (s₁ j)
            (Finset.mem_Icc.mpr ⟨max_le (Finset.mem_Icc.mp (hs1_mem j hj)).1 (by omega), le_rfl⟩)
            (fun hpair ↦ hne (Prod.ext_iff.mp hpair).1)
          have hs_one := hs1_eq j hj
          linarith
        refine ⟨pStep.comp pR, fun hk0 _ ↦ by omega, fun _ ↦ ?_, fun j hj hge i hi ↦ ?_, ?_⟩
        · have he := hR_end hk'_lt
          simp only [StatePath.endsOff_iff] at he ⊢
          refine ⟨by omega, ?_⟩
          rw [StatePath.transAt_comp_right pStep pR (by dsimp [k']; omega) le_rfl]
          exact he.2
        · by_cases hjj₀ : j = j₀
          · subst hjj₀
            rw [hs₁_eq_j₀] at hi
            have him := Finset.mem_Icc.mp hi
            have hi_k' : i ≤ k' := by dsimp [k']; omega
            refine ⟨by omega, hi_k'.trans hk'_le, ?_⟩
            rw [StatePath.transAt_comp_left pStep pR hi_k']
            exact hpStep_trans i him.1 hi_k'
          · have hge' : k' + 1 ≤ s₁ j := hno_j_mid j hj hjj₀ hge
            exact StatePath.isProcInterval_comp_right pStep pR
              (by have := (Finset.mem_Icc.mp hi).1; omega) (hR_proc j hj hge' i hi)
        · rw [StatePath.energyCost_comp, hpStep_cost, hR_cost]
          have hfilt_eq : (energyTasksFinset I).filter (fun j ↦ k + 1 ≤ s₁ j) =
              insert j₀ ((energyTasksFinset I).filter (fun j ↦ k' + 1 ≤ s₁ j)) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨hj, hge⟩
              by_cases hjj₀ : j = j₀
              · exact Or.inl hjj₀
              · exact Or.inr ⟨hj, hno_j_mid j hj hjj₀ hge⟩
            · rintro (rfl | ⟨hj, hge'⟩)
              · exact ⟨hj₀, by rw [hs₁_eq_j₀]⟩
              · exact ⟨hj, by dsimp [k'] at hge'; omega⟩
          have hj₀_not : j₀ ∉ (energyTasksFinset I).filter (fun j ↦ k' + 1 ≤ s₁ j) := by
            simp only [Finset.mem_filter, not_and]
            intro _; rw [hs₁_eq_j₀]; dsimp [k']; omega
          rw [hfilt_eq, Finset.sum_insert hj₀_not, hs₁_eq_j₀]
          have hsub1 : k + 1 - 1 = k := by omega
          rw [hsub1]
          have hpart_l : Finset.Icc (k + 1) I.horizon =
              Finset.Icc (k + 1) k' ∪ Finset.Icc (k' + 1) I.horizon := by
            ext l; simp only [Finset.mem_Icc, Finset.mem_union]; dsimp [k']; omega
          have hdisj_l : Disjoint (Finset.Icc (k + 1) k') (Finset.Icc (k' + 1) I.horizon) := by
            rw [Finset.disjoint_left]; intro l h1 h2
            simp only [Finset.mem_Icc] at h1 h2; omega
          have hsum_z_mid : ∑ l ∈ Finset.Icc (k + 1) k',
              ∑ m ∈ Finset.Icc (l + 1) (I.horizon + 1),
                spacesSegCostReal I (l - 1) (m - 1) * z l m = 0 :=
            Finset.sum_eq_zero fun l hl ↦ Finset.sum_eq_zero fun m hm ↦ by
              rw [hno_z_mid l hl m hm, mul_zero]
          rw [hpart_l, Finset.sum_union hdisj_l, hsum_z_mid, zero_add]
          ring
      · have hl₀_m := Finset.mem_Icc.mp hl₀
        have hm₀_m := Finset.mem_Icc.mp hm₀
        have hl₀H : l₀ ∈ Finset.Icc 1 I.horizon := Finset.mem_Icc.mpr ⟨hl₀_m.1, hl₀_m.2.trans hklt⟩
        have hm₀H : m₀ ∈ Finset.Icc (l₀ + 1) (I.horizon + 1) :=
          Finset.mem_Icc.mpr ⟨by omega, hm₀_m.2⟩
        have hl₀_eq : l₀ = k + 1 := by
          rcases hclean.2 l₀ hl₀H m₀ hm₀H hz₀ with hgt | hle
          · omega
          · omega
        subst hl₀_eq
        let k' : ℕ := m₀ - 1
        have hk_lt_k' : k < k' := by dsimp [k']; omega
        have hk'_le : k' ≤ I.horizon := by dsimp [k']; omega
        have hk_sub : k + 1 - 1 = k := by omega
        have hne_top : spacesSegCost I k k' ≠ ⊤ := by
          have h := htil.2.2.2.2.1 (k + 1) hi_mem m₀ hm₀H hz₀
          rwa [hk_sub] at h
        obtain ⟨_, segStar, hadm, hseg_cost, _⟩ :=
          exists_spacesSeg_eq_cost I ((spacesSegCost_ne_top_iff I).mp hne_top)
        have hd' : I.horizon - k' < d := by omega
        have hclean' : TilingBoundaryClean I x z k' := tilingBoundaryClean_of_z htil hi_mem hm₀H hz₀
        obtain ⟨pR, _, hR_end, hR_proc, hR_cost⟩ :=
          ih (I.horizon - k') hd' k' rfl hk'_le hclean'
        have hcov : ∀ {i : ℕ}, k + 1 ≤ i → i ≤ m₀ - 1 →
            (∀ j' ∈ energyTasksFinset I,
              ∀ i' ∈ Finset.Icc (max 1 (i + 1 - I.procTime j')) i, x j' i' = 0) ∧
            (∀ l ∈ Finset.Icc 1 i, ∀ m ∈ Finset.Icc (i + 1) (I.horizon + 1),
              (l, m) ≠ (k + 1, m₀) → z l m = 0) :=
          fun hi1 hi2 ↦ tiling_z_covers_interval htil hi_mem hm₀H hz₀ hi1 hi2
        have hno_j_mid : ∀ j ∈ energyTasksFinset I, k + 1 ≤ s₁ j → k' + 1 ≤ s₁ j := by
          intro j hj hge
          by_contra hlt
          have hle_k' : s₁ j ≤ k' := by omega
          have hp := I.procTime_pos j
          have h0 := (hcov hge (by dsimp [k'] at hle_k'; omega)).1 j hj (s₁ j)
            (Finset.mem_Icc.mpr ⟨max_le (Finset.mem_Icc.mp (hs1_mem j hj)).1 (by omega), le_rfl⟩)
          have h1 := hs1_eq j hj
          linarith
        have hno_z_mid : ∀ l ∈ Finset.Icc (k + 1) k',
            ∀ m ∈ Finset.Icc (l + 1) (I.horizon + 1), (l, m) ≠ (k + 1, m₀) → z l m = 0 := by
          intro l hl m hm hne
          have hlm := Finset.mem_Icc.mp hl
          have hmm := Finset.mem_Icc.mp hm
          exact (hcov hlm.1 (by dsimp [k'] at hlm; omega)).2 l
            (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi_mem).1.trans hlm.1, le_rfl⟩)
            m (Finset.mem_Icc.mpr ⟨hmm.1, hmm.2⟩) hne
        refine ⟨segStar.comp pR, fun hk0 _ ↦ ?_, fun _ ↦ ?_, fun j hj hge i hi ↦ ?_, ?_⟩
        · simp only [StatePath.startsOff_iff]
          refine ⟨hklt, ?_⟩
          rw [StatePath.transAt_comp_left segStar pR (by omega)]
          have hs := hadm.1 hk0
          simp only [StatePath.startsOff_iff] at hs
          simpa [hk0] using hs.2
        · by_cases hk'h : k' = I.horizon
          · have he := hadm.2 hk'h
            simp only [StatePath.endsOff_iff] at he ⊢
            refine ⟨hklt, ?_⟩
            rw [StatePath.transAt_comp_left segStar pR hk'h.ge]
            exact (congrArg segStar.transAt hk'h.symm).trans he.2
          · have hk'_lt : k' < I.horizon := lt_of_le_of_ne hk'_le hk'h
            have he := hR_end hk'_lt
            simp only [StatePath.endsOff_iff] at he ⊢
            refine ⟨hklt, ?_⟩
            rw [StatePath.transAt_comp_right segStar pR (by omega) le_rfl]
            exact he.2
        · have hge' : k' + 1 ≤ s₁ j := hno_j_mid j hj hge
          exact StatePath.isProcInterval_comp_right segStar pR
            (by have := (Finset.mem_Icc.mp hi).1; omega) (hR_proc j hj hge' i hi)
        · rw [StatePath.energyCost_comp, hseg_cost, hR_cost]
          have hfilt_eq : (energyTasksFinset I).filter (fun j ↦ k + 1 ≤ s₁ j) =
              (energyTasksFinset I).filter (fun j ↦ k' + 1 ≤ s₁ j) := by
            ext j
            simp only [Finset.mem_filter]
            exact ⟨fun ⟨hj, hge⟩ ↦ ⟨hj, hno_j_mid j hj hge⟩,
              fun ⟨hj, hge'⟩ ↦ ⟨hj, by omega⟩⟩
          rw [hfilt_eq]
          have hpart_l : Finset.Icc (k + 1) I.horizon =
              insert (k + 1) (Finset.Icc (k + 2) k' ∪ Finset.Icc (k' + 1) I.horizon) := by
            ext l; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union]; omega
          have hk1_not : k + 1 ∉ Finset.Icc (k + 2) k' ∪ Finset.Icc (k' + 1) I.horizon := by
            simp only [Finset.mem_union, Finset.mem_Icc]; omega
          have hdisj_l : Disjoint (Finset.Icc (k + 2) k') (Finset.Icc (k' + 1) I.horizon) := by
            rw [Finset.disjoint_left]; intro l h1 h2
            simp only [Finset.mem_Icc] at h1 h2; omega
          have hsum_k1 : ∑ m ∈ Finset.Icc (k + 2) (I.horizon + 1),
              spacesSegCostReal I (k + 1 - 1) (m - 1) * z (k + 1) m =
              spacesSegCostReal I k k' := by
            have hm₀_in : m₀ ∈ Finset.Icc (k + 2) (I.horizon + 1) :=
              Finset.mem_Icc.mpr ⟨by dsimp [k'] at hk_lt_k'; omega, hm₀_m.2⟩
            rw [Finset.sum_eq_single m₀]
            · rw [hk_sub, hz₀, mul_one]
            · intro m hm hne
              rw [hno_z_mid (k + 1) (Finset.mem_Icc.mpr ⟨le_rfl, by dsimp [k']; omega⟩) m hm
                (fun hpair ↦ hne (Prod.ext_iff.mp hpair).2), mul_zero]
            · intro hnot; exact absurd hm₀_in hnot
          have hsum_mid : ∑ l ∈ Finset.Icc (k + 2) k',
              ∑ m ∈ Finset.Icc (l + 1) (I.horizon + 1),
                spacesSegCostReal I (l - 1) (m - 1) * z l m = 0 :=
            Finset.sum_eq_zero fun l hl ↦ Finset.sum_eq_zero fun m hm ↦ by
              have hlm := Finset.mem_Icc.mp hl
              rw [hno_z_mid l (Finset.mem_Icc.mpr ⟨by omega, hlm.2⟩) m hm
                (fun hpair ↦ by have := (Prod.ext_iff.mp hpair).1; omega), mul_zero]
          rw [hpart_l, Finset.sum_insert hk1_not, Finset.sum_union hdisj_l, hsum_k1, hsum_mid,
            zero_add]
          ring

/-- **SPACES tiling reconstruction theorem**: every valid SPACES tiling `(x, z)` over a positive
horizon `0 < I.horizon` with unit processing self-loop `T(proc, proc) = 1` constructs a state
trajectory `p : StatePath I.diagram .off 0 .off I.horizon` starting and ending in `off`, covering
every energy-intensive task in `proc`, and attaining `p.energyCost I.energyCost = spacesTilingTEC`.
-/
theorem exists_statePath_of_isSpacesTiling (I : RCPSPTOUInstance Task Res)
    (hpos : 0 < I.horizon) (hproc : I.diagram.transTime .proc .proc = (1 : ℕ))
    {x : Task → ℕ → ℝ} {z : ℕ → ℕ → ℝ} (htil : IsSpacesTiling I x z) :
    ∃ (s₁ : Task → ℕ) (p : StatePath I.diagram .off 0 .off I.horizon),
      (∀ j ∈ energyTasksFinset I, s₁ j ∈ Finset.Icc 1 I.horizon ∧ x j (s₁ j) = 1) ∧
      p.startsOff ∧ p.endsOff ∧
      (∀ j ∈ energyTasksFinset I,
        ∀ i ∈ Finset.Icc ((s₁ j - 1) + 1) ((s₁ j - 1) + I.procTime j), p.isProcInterval i) ∧
      p.energyCost I.energyCost = spacesTilingTEC I x z := by
  classical
  have hs_ex : ∀ j : Task, ∃ i : ℕ,
      (j ∈ energyTasksFinset I → i ∈ Finset.Icc 1 I.horizon ∧ x j i = 1) ∧
      (j ∈ energyTasksFinset I → ∀ i' ∈ Finset.Icc 1 I.horizon, x j i' = 1 → i' = i) := by
    intro j
    by_cases hj : j ∈ energyTasksFinset I
    · obtain ⟨i, ⟨hi_mem, hi_one⟩, hi_uniq⟩ :=
        exists_unique_binary_one_Icc (htil.1 j hj) (htil.2.1 j hj)
      exact ⟨i, fun _ ↦ ⟨hi_mem, hi_one⟩, fun _ i' hi' hx' ↦ hi_uniq i' ⟨hi', hx'⟩⟩
    · exact ⟨1, fun h ↦ absurd h hj, fun h ↦ absurd h hj⟩
  choose s₁ hs₁_spec hs₁_uniq using hs_ex
  have hs1_mem : ∀ j ∈ energyTasksFinset I, s₁ j ∈ Finset.Icc 1 I.horizon :=
    fun j hj ↦ (hs₁_spec j hj).1
  have hs1_eq : ∀ j ∈ energyTasksFinset I, x j (s₁ j) = 1 :=
    fun j hj ↦ (hs₁_spec j hj).2
  have hs1_zero : ∀ j ∈ energyTasksFinset I, ∀ i ∈ Finset.Icc 1 I.horizon,
      i ≠ s₁ j → x j i = 0 := by
    intro j hj i hi hne
    exact (htil.1 j hj i hi).eq_zero_of_ne_one fun h1 ↦ hne (hs₁_uniq j hj i hi h1)
  obtain ⟨p0, hp_start, hp_end, hp_proc, hp_cost⟩ :=
    tiling_suffix_reconstruct hproc htil hs1_mem hs1_eq hs1_zero I.horizon 0
      (Nat.sub_zero I.horizon) (Nat.zero_le _) (tilingBoundaryClean_zero I x z)
  let pCast : StatePath I.diagram .off 0 .off I.horizon :=
    statePathCast (spacesStateAt_zero I.horizon) rfl p0
  refine ⟨s₁, pCast, fun j hj ↦ ⟨hs1_mem j hj, hs1_eq j hj⟩,
    (statePathCast_startsOff _ _ p0).mpr (hp_start rfl hpos),
    (statePathCast_endsOff _ _ p0).mpr (hp_end hpos), fun j hj i hi ↦ ?_, ?_⟩
  · have hge1 : 1 ≤ s₁ j := (Finset.mem_Icc.mp (hs1_mem j hj)).1
    have hp := I.procTime_pos j
    have hi' : i ∈ Finset.Icc (s₁ j) (s₁ j + I.procTime j - 1) := by
      have hm := Finset.mem_Icc.mp hi
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    exact (statePathCast_isProcInterval _ _ p0 i).mpr (hp_proc j hj hge1 i hi')
  · rw [show pCast.energyCost I.energyCost = p0.energyCost I.energyCost from
        statePathCast_energyCost I.energyCost _ _ p0, hp_cost, spacesTilingTEC_def]
    congr 1
    have hfilt_univ : (energyTasksFinset I).filter (fun j ↦ 1 ≤ s₁ j) = energyTasksFinset I := by
      ext j; simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro hj; exact (Finset.mem_Icc.mp (hs1_mem j hj)).1
    rw [hfilt_univ]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.sum_eq_single (s₁ j)]
    · rw [hs1_eq j hj, mul_one]
    · intro i hi hne; rw [hs1_zero j hj i hi hne, mul_zero]
    · intro hnot; exact absurd (hs1_mem j hj) hnot

end SpacesTiling

end Papers.arxiv_2601_06542
