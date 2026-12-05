module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Fitzsimons, "Better Privacy Guarantees
   for Larger Groups", arXiv:2607.14406 (v1), https://arxiv.org/abs/2607.14406. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Renyi.Divergence
public import Mathlib.Data.Multiset.Count
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

import PaperLib.InformationTheory.Renyi.DataProcessing
import PaperLib.InformationTheory.Renyi.Gaussian
import PaperLib.InformationTheory.Renyi.Hellinger
import PaperLib.InformationTheory.Renyi.Monotonicity
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.RadonNikodym

/-!
# Count-Dependent Group-Wise zCDP and Zero-Count Boundary Repair

Foundational definitions and boundary results for count-dependent group-wise zero-concentrated
differential privacy (zCDP) on partitioned histograms, including dataset group counts, single-record
group adjacency, count-dependent $v$-group-wise zCDP, post-processing and composition closure,
impossibility of the literal zero-count relative-error criterion, and feasibility of the trivial
data-independent release at $r = 1$.

## Main declarations

- `Papers.«arxiv-2607.14406».groupCount`, `Papers.«arxiv-2607.14406».NeighborInGroup`,
  `Papers.«arxiv-2607.14406».NeighborDataset`: histogram cell counts and single-record adjacency.
- `Papers.«arxiv-2607.14406».IsGroupZCDP`: count-dependent $v$-group-wise zCDP, together with
  measurable post-processing (`IsGroupZCDP.map`), independent product composition
  (`IsGroupZCDP.prod`, `IsGroupZCDP.pi`), and adaptive Markov-kernel composition
  (`IsGroupZCDP.compProd`).
- `Papers.«arxiv-2607.14406».SatisfiesLiteralUtility`,
  `Papers.«arxiv-2607.14406».SatisfiesWeakLiteralUtility`,
  `Papers.«arxiv-2607.14406».SatisfiesRepairedUtility`,
  `Papers.«arxiv-2607.14406».SatisfiesPositiveUtility`: literal, repaired, and positive-count
  expected absolute relative-error requirements.
- `Papers.«arxiv-2607.14406».literal_utility_impossible_at_zero`,
  `Papers.«arxiv-2607.14406».not_satisfiesLiteralUtility`,
  `Papers.«arxiv-2607.14406».weak_literal_utility_marginal_impossible`,
  `Papers.«arxiv-2607.14406».not_satisfiesWeakLiteralUtility_of_finite_renyi`: impossibility of the
  unrepaired zero-count utility criterion.
- `Papers.«arxiv-2607.14406».constHalfMechanism`,
  `Papers.«arxiv-2607.14406».constHalfMechanism_satisfiesRepairedUtility`,
  `Papers.«arxiv-2607.14406».constHalfMechanism_isGroupZCDP`: data-independent $1/2$ release at
  $r = 1$ with zero privacy loss.

## Source correspondence

From `main.tex` (`arXiv:2607.14406v1`):
- Section `\label{sec:problem}`:
  - Histogram counts and adjacency (lines 189--196): `groupCount`, `NeighborInGroup`,
    `NeighborDataset`.
  - `\label[definition]{def:groupzcdp}`: `IsGroupZCDP`.
  - Equations `\eqref{eq:literal-utility}` and `\eqref{eq:repaired-utility}`:
    `SatisfiesLiteralUtility`, `SatisfiesWeakLiteralUtility`, `SatisfiesRepairedUtility`,
    `SatisfiesPositiveUtility`.
  - `\label[proposition]{prop:zero}`: `literal_utility_impossible_at_zero`,
    `not_satisfiesLiteralUtility`, `weak_literal_utility_marginal_impossible`,
    `not_satisfiesWeakLiteralUtility_of_finite_renyi`.
  - `\label[proposition]{prop:r-one}`: `constHalfMechanism`,
    `constHalfMechanism_satisfiesRepairedUtility`, `constHalfMechanism_isGroupZCDP`.
- Section `\label{sec:discussion}` (lines 1059--1061, composition): `IsGroupZCDP.prod`,
  `IsGroupZCDP.pi`, `IsGroupZCDP.compProd`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2607_14406

/-! ### Partitioned histogram counts and single-record adjacency -/

section DatasetCounts

variable {U : Type*} {k : ℕ}

/-- Number of records $x_i(D)$ in dataset $D$ belonging to group $i$ under partition `groupOf`. -/
def groupCount (groupOf : U → Fin k) (i : Fin k) (D : Multiset U) : ℕ :=
  D.countP (fun u ↦ groupOf u = i)

/-- Definitional unfolding of `groupCount`. -/
lemma groupCount_def (groupOf : U → Fin k) (i : Fin k) (D : Multiset U) :
    groupCount groupOf i D = D.countP (fun u ↦ groupOf u = i) := rfl

/-- The empty dataset has count zero in every group. -/
@[simp, grind =]
lemma groupCount_zero (groupOf : U → Fin k) (i : Fin k) :
    groupCount groupOf i 0 = 0 := by
  simp [groupCount_def]

/-- Adding a single record $u$ increments `groupCount` in group `groupOf u` by $1$ and leaves all
other group counts unchanged. -/
@[simp, grind =]
lemma groupCount_cons (groupOf : U → Fin k) (i : Fin k) (u : U) (D : Multiset U) :
    groupCount groupOf i (u ::ₘ D) = groupCount groupOf i D + if groupOf u = i then 1 else 0 := by
  simp [groupCount_def, Multiset.countP_cons, add_comm]

/-- Replicating a record from group $i$ $n$ times yields count $n$ in group $i$. -/
@[simp, grind =]
lemma groupCount_replicate_self {groupOf : U → Fin k} {u : U} {i : Fin k}
    (hu : groupOf u = i) (n : ℕ) :
    groupCount groupOf i (Multiset.replicate n u) = n := by
  induction n with
  | zero => simp
  | succ n ih => simp [Multiset.replicate_succ, ih, hu]

/-- Replicating a record outside group $i$ yields count $0$ in group $i$. -/
lemma groupCount_replicate_of_ne {groupOf : U → Fin k} {u : U} {i : Fin k}
    (hu : groupOf u ≠ i) (n : ℕ) :
    groupCount groupOf i (Multiset.replicate n u) = 0 := by
  induction n with
  | zero => simp
  | succ n ih => simp [Multiset.replicate_succ, ih, hu]

/-- Two datasets $D$ and $D'$ are neighbors differing by one record from group $i$ if one is
obtained from the other by inserting a single record $u$ with `groupOf u = i`. -/
def NeighborInGroup (groupOf : U → Fin k) (i : Fin k) (D D' : Multiset U) : Prop :=
  (∃ u : U, groupOf u = i ∧ D' = u ::ₘ D) ∨ (∃ u : U, groupOf u = i ∧ D = u ::ₘ D')

/-- Definitional unfolding of `NeighborInGroup`. -/
lemma neighborInGroup_def (groupOf : U → Fin k) (i : Fin k) (D D' : Multiset U) :
    NeighborInGroup groupOf i D D' ↔
      (∃ u : U, groupOf u = i ∧ D' = u ::ₘ D) ∨ (∃ u : U, groupOf u = i ∧ D = u ::ₘ D') :=
  Iff.rfl

/-- Two datasets $D$ and $D'$ are general neighbors if one is obtained from the other by adding or
removing a single record. -/
def NeighborDataset (D D' : Multiset U) : Prop :=
  (∃ u : U, D' = u ::ₘ D) ∨ (∃ u : U, D = u ::ₘ D')

/-- Definitional unfolding of `NeighborDataset`. -/
lemma neighborDataset_def (D D' : Multiset U) :
    NeighborDataset D D' ↔ (∃ u : U, D' = u ::ₘ D) ∨ (∃ u : U, D = u ::ₘ D') :=
  Iff.rfl

/-- Symmetry of `NeighborInGroup`. -/
lemma NeighborInGroup.symm {groupOf : U → Fin k} {i : Fin k} {D D' : Multiset U}
    (h : NeighborInGroup groupOf i D D') : NeighborInGroup groupOf i D' D :=
  Or.symm h

/-- Any group-specific neighboring pair is a general neighboring pair. -/
lemma NeighborInGroup.neighborDataset {groupOf : U → Fin k} {i : Fin k} {D D' : Multiset U}
    (h : NeighborInGroup groupOf i D D') : NeighborDataset D D' := by
  rcases h with ⟨u, _, rfl⟩ | ⟨u, _, rfl⟩
  · exact Or.inl ⟨u, rfl⟩
  · exact Or.inr ⟨u, rfl⟩

/-- Every general neighboring pair differs by one record in `groupOf u` for that record $u$. -/
lemma neighborDataset_iff_exists_group (groupOf : U → Fin k) (D D' : Multiset U) :
    NeighborDataset D D' ↔ ∃ i : Fin k, NeighborInGroup groupOf i D D' := by
  refine ⟨?_, fun ⟨_, h⟩ ↦ h.neighborDataset⟩
  rintro (⟨u, rfl⟩ | ⟨u, rfl⟩)
  · exact ⟨groupOf u, Or.inl ⟨u, rfl, rfl⟩⟩
  · exact ⟨groupOf u, Or.inr ⟨u, rfl, rfl⟩⟩

/-- Neighboring datasets differing in group $i$ have identical counts in every other group
$j \ne i$. -/
lemma NeighborInGroup.groupCount_eq_of_ne {groupOf : U → Fin k} {i j : Fin k}
    {D D' : Multiset U} (h : NeighborInGroup groupOf i D D') (hij : j ≠ i) :
    groupCount groupOf j D = groupCount groupOf j D' := by
  rcases h with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
  · have hne : groupOf u ≠ j := fun h' ↦ hij (h'.symm.trans hu)
    simp [groupCount_cons, hne]
  · have hne : groupOf u ≠ j := fun h' ↦ hij (h'.symm.trans hu)
    simp [groupCount_cons, hne]

/-- Neighboring datasets differing in group $i$ have group-$i$ counts differing by $1$. -/
lemma NeighborInGroup.groupCount_cases {groupOf : U → Fin k} {i : Fin k} {D D' : Multiset U}
    (h : NeighborInGroup groupOf i D D') :
    groupCount groupOf i D' = groupCount groupOf i D + 1 ∨
      groupCount groupOf i D = groupCount groupOf i D' + 1 := by
  rcases h with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
  · left; simp [groupCount_cons, hu]
  · right; simp [groupCount_cons, hu]

/-- Every neighboring edge in group $i$ has maximum count $n_i(D, D') \ge 1$. -/
lemma NeighborInGroup.one_le_max_groupCount {groupOf : U → Fin k} {i : Fin k}
    {D D' : Multiset U} (h : NeighborInGroup groupOf i D D') :
    1 ≤ max (groupCount groupOf i D) (groupCount groupOf i D') := by
  rcases h.groupCount_cases with h1 | h2 <;> omega

/-- Replicating a record $u$ in group $i$ $n$ and $n+1$ times gives a neighboring edge in group $i$
with maximum count $n + 1$. -/
lemma neighborInGroup_replicate_succ {groupOf : U → Fin k} {u : U} {i : Fin k}
    (hu : groupOf u = i) (n : ℕ) :
    NeighborInGroup groupOf i (Multiset.replicate n u) (Multiset.replicate (n + 1) u) :=
  Or.inl ⟨u, hu, (Multiset.replicate_succ u n).symm⟩

end DatasetCounts

/-! ### Count-dependent group-wise zCDP and composition rules -/

section GroupZCDP

variable {U Y Y₁ Y₂ Z : Type*} [MeasurableSpace Y] [MeasurableSpace Y₁]
  [MeasurableSpace Y₂] [MeasurableSpace Z] {k : ℕ}

/-- **Count-dependent $v$-group-wise zCDP** (Definition 2.1): $v : \mathbb{Z}_{\ge 0} \to
\mathbb{R}_{\ge 0}$ is nonincreasing, and for every neighboring pair $D, D'$ differing by one record
from group $i$ and every $\alpha > 1$, both Rényi divergence directions $D_\alpha(\mathcal{M}(D)
\Vert \mathcal{M}(D'))$ and $D_\alpha(\mathcal{M}(D') \Vert \mathcal{M}(D))$ are bounded by
$\alpha v(\max\{x_i(D), x_i(D')\})$. -/
def IsGroupZCDP (groupOf : U → Fin k) (M : Multiset U → Measure Y) (v : ℕ → ℝ) : Prop :=
  (∀ n, 0 ≤ v n) ∧ Antitone v ∧
  ∀ ⦃D D' : Multiset U⦄ ⦃i : Fin k⦄,
    NeighborInGroup groupOf i D D' →
    ∀ α : ℝ, 1 < α →
      max (renyiDiv (ENNReal.ofReal α) (M D) (M D'))
          (renyiDiv (ENNReal.ofReal α) (M D') (M D)) ≤
        ENNReal.ofReal (α * v (max (groupCount groupOf i D) (groupCount groupOf i D')))

/-- Definitional unfolding of `IsGroupZCDP`. -/
lemma isGroupZCDP_def (groupOf : U → Fin k) (M : Multiset U → Measure Y) (v : ℕ → ℝ) :
    IsGroupZCDP groupOf M v ↔
      (∀ n, 0 ≤ v n) ∧ Antitone v ∧
      ∀ ⦃D D' : Multiset U⦄ ⦃i : Fin k⦄,
        NeighborInGroup groupOf i D D' →
        ∀ α : ℝ, 1 < α →
          max (renyiDiv (ENNReal.ofReal α) (M D) (M D'))
              (renyiDiv (ENNReal.ofReal α) (M D') (M D)) ≤
            ENNReal.ofReal (α * v (max (groupCount groupOf i D) (groupCount groupOf i D'))) :=
  Iff.rfl

/-- Budget nonnegativity extracted from `IsGroupZCDP`. -/
lemma IsGroupZCDP.nonneg {groupOf : U → Fin k} {M : Multiset U → Measure Y} {v : ℕ → ℝ}
    (h : IsGroupZCDP groupOf M v) (n : ℕ) : 0 ≤ v n := h.1 n

/-- Budget antitonicity extracted from `IsGroupZCDP`. -/
lemma IsGroupZCDP.antitone {groupOf : U → Fin k} {M : Multiset U → Measure Y} {v : ℕ → ℝ}
    (h : IsGroupZCDP groupOf M v) : Antitone v := h.2.1

/-- Single-direction Rényi divergence bound extracted from `IsGroupZCDP`. -/
lemma IsGroupZCDP.renyiDiv_le {groupOf : U → Fin k} {M : Multiset U → Measure Y} {v : ℕ → ℝ}
    (h : IsGroupZCDP groupOf M v) {D D' : Multiset U} {i : Fin k}
    (hadj : NeighborInGroup groupOf i D D') {α : ℝ} (hα : 1 < α) :
    renyiDiv (ENNReal.ofReal α) (M D) (M D') ≤
      ENNReal.ofReal (α * v (max (groupCount groupOf i D) (groupCount groupOf i D'))) :=
  (le_max_left _ _).trans (h.2.2 hadj α hα)

/-- **Post-processing invariance**: pushing outputs forward through any measurable map preserves
count-dependent $v$-group-wise zCDP. -/
theorem IsGroupZCDP.map {groupOf : U → Fin k} {M : Multiset U → Measure Y}
    [∀ D, IsProbabilityMeasure (M D)] {v : ℕ → ℝ}
    (h : IsGroupZCDP groupOf M v) {f : Y → Z} (hf : Measurable f) :
    IsGroupZCDP groupOf (fun D ↦ (M D).map f) v := by
  refine ⟨h.1, h.2.1, fun D D' i hadj α hα ↦ ?_⟩
  have h1 := renyiDiv_map_le (μ := M D) (ν := M D') (ENNReal.ofReal α) hf
  have h2 := renyiDiv_map_le (μ := M D') (ν := M D) (ENNReal.ofReal α) hf
  exact (max_le_max h1 h2).trans (h.2.2 hadj α hα)

/-- **Independent two-mechanism composition**: running two independent mechanisms with budgets
$v_1$ and $v_2$ satisfies count-dependent $(v_1 + v_2)$-group-wise zCDP. -/
theorem IsGroupZCDP.prod {groupOf : U → Fin k}
    {M₁ : Multiset U → Measure Y₁} {M₂ : Multiset U → Measure Y₂}
    [∀ D, IsProbabilityMeasure (M₁ D)] [∀ D, IsProbabilityMeasure (M₂ D)]
    {v₁ v₂ : ℕ → ℝ} (h₁ : IsGroupZCDP groupOf M₁ v₁) (h₂ : IsGroupZCDP groupOf M₂ v₂) :
    IsGroupZCDP groupOf (fun D ↦ (M₁ D).prod (M₂ D)) (fun n ↦ v₁ n + v₂ n) := by
  refine ⟨fun n ↦ add_nonneg (h₁.nonneg n) (h₂.nonneg n), h₁.antitone.add h₂.antitone,
    fun D D' i hadj α hα ↦ ?_⟩
  have hα₀ : 0 < α := zero_lt_one.trans hα
  set n := max (groupCount groupOf i D) (groupCount groupOf i D')
  have h12 : renyiDiv (ENNReal.ofReal α) ((M₁ D).prod (M₂ D)) ((M₁ D').prod (M₂ D')) ≤
      ENNReal.ofReal (α * (v₁ n + v₂ n)) := by
    rw [renyiDiv_prod (ENNReal.ofReal α)]
    calc renyiDiv (ENNReal.ofReal α) (M₁ D) (M₁ D') + renyiDiv (ENNReal.ofReal α) (M₂ D) (M₂ D')
        ≤ ENNReal.ofReal (α * v₁ n) + ENNReal.ofReal (α * v₂ n) :=
          add_le_add (h₁.renyiDiv_le hadj hα) (h₂.renyiDiv_le hadj hα)
      _ = ENNReal.ofReal (α * (v₁ n + v₂ n)) := by
          rw [← ENNReal.ofReal_add (mul_nonneg hα₀.le (h₁.nonneg n))
            (mul_nonneg hα₀.le (h₂.nonneg n)), mul_add]
  have h21 : renyiDiv (ENNReal.ofReal α) ((M₁ D').prod (M₂ D')) ((M₁ D).prod (M₂ D)) ≤
      ENNReal.ofReal (α * (v₁ n + v₂ n)) := by
    rw [renyiDiv_prod (ENNReal.ofReal α)]
    have h₁' : renyiDiv (ENNReal.ofReal α) (M₁ D') (M₁ D) ≤ ENNReal.ofReal (α * v₁ n) := by
      simpa only [n, max_comm] using h₁.renyiDiv_le hadj.symm hα
    have h₂' : renyiDiv (ENNReal.ofReal α) (M₂ D') (M₂ D) ≤ ENNReal.ofReal (α * v₂ n) := by
      simpa only [n, max_comm] using h₂.renyiDiv_le hadj.symm hα
    calc renyiDiv (ENNReal.ofReal α) (M₁ D') (M₁ D) + renyiDiv (ENNReal.ofReal α) (M₂ D') (M₂ D)
        ≤ ENNReal.ofReal (α * v₁ n) + ENNReal.ofReal (α * v₂ n) := add_le_add h₁' h₂'
      _ = ENNReal.ofReal (α * (v₁ n + v₂ n)) := by
          rw [← ENNReal.ofReal_add (mul_nonneg hα₀.le (h₁.nonneg n))
            (mul_nonneg hα₀.le (h₂.nonneg n)), mul_add]
  exact max_le h12 h21

/-- **Independent finite-family composition**: releasing a finite family of independent mechanisms
with budgets $v_t$ satisfies count-dependent $(\sum_t v_t)$-group-wise zCDP. -/
theorem IsGroupZCDP.pi {groupOf : U → Fin k} {ι : Type*} [Fintype ι]
    {Y : ι → Type*} [∀ t, MeasurableSpace (Y t)]
    (M : ∀ t, Multiset U → Measure (Y t)) [∀ t D, IsProbabilityMeasure (M t D)]
    (v : ι → ℕ → ℝ) (hM : ∀ t, IsGroupZCDP groupOf (M t) (v t)) :
    IsGroupZCDP groupOf (fun D ↦ Measure.pi (fun t ↦ M t D)) (fun n ↦ ∑ t, v t n) := by
  refine ⟨fun n ↦ Finset.sum_nonneg fun t _ ↦ (hM t).nonneg n,
    fun a b hab ↦ Finset.sum_le_sum fun t _ ↦ (hM t).antitone hab,
    fun D D' i hadj α hα ↦ ?_⟩
  have hα₀ : 0 < α := zero_lt_one.trans hα
  have hα_ne : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.mpr hα₀).ne'
  set n := max (groupCount groupOf i D) (groupCount groupOf i D')
  have hdir : ∀ {A B : Multiset U}, NeighborInGroup groupOf i A B →
      max (groupCount groupOf i A) (groupCount groupOf i B) = n →
      renyiDiv (ENNReal.ofReal α) (Measure.pi fun t ↦ M t A) (Measure.pi fun t ↦ M t B) ≤
        ENNReal.ofReal (α * ∑ t, v t n) := fun {A B} hAB hn_eq ↦ by
    rw [renyiDiv_pi _ _ hα_ne]
    calc ∑ t : ι, renyiDiv (ENNReal.ofReal α) (M t A) (M t B)
        ≤ ∑ t : ι, ENNReal.ofReal (α * v t n) :=
          Finset.sum_le_sum fun t _ ↦ hn_eq ▸ (hM t).renyiDiv_le hAB hα
      _ = ENNReal.ofReal (∑ t : ι, α * v t n) :=
          (ENNReal.ofReal_sum_of_nonneg fun t _ ↦ mul_nonneg hα₀.le ((hM t).nonneg n)).symm
      _ = ENNReal.ofReal (α * ∑ t : ι, v t n) := by rw [Finset.mul_sum]
  exact max_le (hdir hadj rfl) (hdir hadj.symm (max_comm _ _))

private lemma renyiDiv_ofReal_eq_top_of_not_ac {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} {α : ℝ} (hα : 1 < α) (hμν : ¬ μ ≪ ν) :
    renyiDiv (ENNReal.ofReal α) μ ν = ∞ := by
  rw [renyiDiv_ofReal (zero_lt_one.trans hα) hα.ne', hellingerIntegral_of_one_lt_of_not_ac hα hμν,
    ENNReal.log_top, EReal.coe_mul_top_of_pos (inv_pos.mpr (sub_pos.mpr hα)), EReal.toENNReal_top]

private lemma exp_mul_renyiDiv_ofReal {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {α : ℝ} (hα : 1 < α) :
    EReal.exp (((α - 1 : ℝ) : EReal) * (renyiDiv (ENNReal.ofReal α) μ ν : EReal)) =
      hellingerIntegral α μ ν := by
  have hα₀ : 0 < α := zero_lt_one.trans hα
  have h0 : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.mpr hα₀).ne'
  have h1 : ENNReal.ofReal α ≠ 1 := fun h ↦
    hα.ne' (by simpa [hα₀.le] using congrArg ENNReal.toReal h)
  have hexp := exp_mul_renyiDiv (μ := μ) (ν := ν) h0 h1 ENNReal.ofReal_ne_top
  rwa [ENNReal.toReal_ofReal hα₀.le] at hexp

private lemma hellingerIntegral_compProd_le {μ₁ μ₂ : Measure Y₁}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (κ₁ κ₂ : Kernel Y₁ Y₂) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    [MeasurableSpace.CountableOrCountablyGenerated Y₁ Y₂]
    {α c₁ c₂ : ℝ} (hα : 1 < α) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hμ : renyiDiv (ENNReal.ofReal α) μ₁ μ₂ ≤ ENNReal.ofReal c₁)
    (hκ : ∀ y₁ : Y₁, renyiDiv (ENNReal.ofReal α) (κ₁ y₁) (κ₂ y₁) ≤ ENNReal.ofReal c₂) :
    renyiDiv (ENNReal.ofReal α) (μ₁ ⊗ₘ κ₁) (μ₂ ⊗ₘ κ₂) ≤ ENNReal.ofReal (c₁ + c₂) := by
  have hα₀ : 0 < α := zero_lt_one.trans hα
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hμ_top : renyiDiv (ENNReal.ofReal α) μ₁ μ₂ ≠ ⊤ :=
    (hμ.trans_lt ENNReal.ofReal_lt_top).ne
  have hκ_top : ∀ y₁, renyiDiv (ENNReal.ofReal α) (κ₁ y₁) (κ₂ y₁) ≠ ⊤ := fun y₁ ↦
    ((hκ y₁).trans_lt ENNReal.ofReal_lt_top).ne
  have hμ_ac : μ₁ ≪ μ₂ := by
    by_contra hnot
    exact hμ_top (renyiDiv_ofReal_eq_top_of_not_ac hα hnot)
  have hκ_ac : ∀ y₁, κ₁ y₁ ≪ κ₂ y₁ := fun y₁ ↦ by
    by_contra hnot
    exact hκ_top y₁ (renyiDiv_ofReal_eq_top_of_not_ac hα hnot)
  have hHμ : hellingerIntegral α μ₁ μ₂ ≤ ENNReal.ofReal (Real.exp ((α - 1) * c₁)) := by
    rw [← exp_mul_renyiDiv_ofReal μ₁ μ₂ hα, ← ENNReal.ofReal_toReal hμ_top,
      EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg, ← EReal.coe_mul,
      EReal.exp_coe]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      ((ENNReal.ofReal_le_ofReal_iff hc₁).mp ((ENNReal.ofReal_toReal hμ_top).symm ▸ hμ)) hα1.le))
  have hHκ : ∀ y₁, hellingerIntegral α (κ₁ y₁) (κ₂ y₁) ≤
      ENNReal.ofReal (Real.exp ((α - 1) * c₂)) := fun y₁ ↦ by
    rw [← exp_mul_renyiDiv_ofReal (κ₁ y₁) (κ₂ y₁) hα, ← ENNReal.ofReal_toReal (hκ_top y₁),
      EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg, ← EReal.coe_mul,
      EReal.exp_coe]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      ((ENNReal.ofReal_le_ofReal_iff hc₂).mp ((ENNReal.ofReal_toReal (hκ_top y₁)).symm ▸ hκ y₁))
      hα1.le))
  have hac_comp : μ₁ ⊗ₘ κ₁ ≪ μ₂ ⊗ₘ κ₂ :=
    hμ_ac.compProd (Filter.Eventually.of_forall hκ_ac)
  have hH_comp : hellingerIntegral α (μ₁ ⊗ₘ κ₁) (μ₂ ⊗ₘ κ₂) ≤
      ENNReal.ofReal (Real.exp ((α - 1) * (c₁ + c₂))) := by
    rw [hellingerIntegral_of_one_lt_of_ac hα hac_comp]
    have hae : (fun p : Y₁ × Y₂ ↦ (μ₁ ⊗ₘ κ₁).rnDeriv (μ₂ ⊗ₘ κ₂) p ^ α) =ᵐ[μ₂ ⊗ₘ κ₂]
        fun p ↦ μ₁.rnDeriv μ₂ p.1 ^ α * κ₁.rnDeriv κ₂ p.1 p.2 ^ α := by
      filter_upwards [rnDeriv_measure_compProd μ₁ μ₂ κ₁ κ₂] with p hp
      rw [hp, ENNReal.mul_rpow_of_nonneg _ _ hα₀.le]
    rw [lintegral_congr_ae hae,
      Measure.lintegral_compProd (f := fun p : Y₁ × Y₂ ↦
        μ₁.rnDeriv μ₂ p.1 ^ α * κ₁.rnDeriv κ₂ p.1 p.2 ^ α) (by fun_prop)]
    have hinner : ∀ y₁ : Y₁,
        (∫⁻ y₂ : Y₂, μ₁.rnDeriv μ₂ y₁ ^ α * κ₁.rnDeriv κ₂ y₁ y₂ ^ α ∂κ₂ y₁) ≤
          μ₁.rnDeriv μ₂ y₁ ^ α * ENNReal.ofReal (Real.exp ((α - 1) * c₂)) := fun y₁ ↦ by
      rw [lintegral_const_mul _ (f := fun y₂ : Y₂ ↦ κ₁.rnDeriv κ₂ y₁ y₂ ^ α) (by fun_prop)]
      refine mul_le_mul_right ?_ _
      have hae_k : (fun y₂ : Y₂ ↦ κ₁.rnDeriv κ₂ y₁ y₂ ^ α) =ᵐ[κ₂ y₁]
          fun y₂ ↦ (κ₁ y₁).rnDeriv (κ₂ y₁) y₂ ^ α := by
        filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ₁) (η := κ₂) (a := y₁)] with y₂ hy₂
        rw [hy₂]
      rw [lintegral_congr_ae hae_k, ← hellingerIntegral_of_one_lt_of_ac hα (hκ_ac y₁)]
      exact hHκ y₁
    calc ∫⁻ y₁ : Y₁, ∫⁻ y₂ : Y₂, μ₁.rnDeriv μ₂ y₁ ^ α * κ₁.rnDeriv κ₂ y₁ y₂ ^ α ∂κ₂ y₁ ∂μ₂
        ≤ ∫⁻ y₁ : Y₁, μ₁.rnDeriv μ₂ y₁ ^ α * ENNReal.ofReal (Real.exp ((α - 1) * c₂)) ∂μ₂ :=
          lintegral_mono hinner
      _ = (∫⁻ y₁ : Y₁, μ₁.rnDeriv μ₂ y₁ ^ α ∂μ₂) * ENNReal.ofReal (Real.exp ((α - 1) * c₂)) :=
          lintegral_mul_const _ ((Measure.measurable_rnDeriv μ₁ μ₂).pow_const α)
      _ = hellingerIntegral α μ₁ μ₂ * ENNReal.ofReal (Real.exp ((α - 1) * c₂)) := by
          rw [hellingerIntegral_of_one_lt_of_ac hα hμ_ac]
      _ ≤ ENNReal.ofReal (Real.exp ((α - 1) * c₁)) * ENNReal.ofReal (Real.exp ((α - 1) * c₂)) := by
          gcongr
      _ = ENNReal.ofReal (Real.exp ((α - 1) * (c₁ + c₂))) := by
          rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, mul_add]
  rw [renyiDiv_ofReal hα₀ hα.ne']
  have hlog_le : ENNReal.log (hellingerIntegral α (μ₁ ⊗ₘ κ₁) (μ₂ ⊗ₘ κ₂)) ≤
      (((α - 1) * (c₁ + c₂) : ℝ) : EReal) := by
    calc ENNReal.log (hellingerIntegral α (μ₁ ⊗ₘ κ₁) (μ₂ ⊗ₘ κ₂))
        ≤ ENNReal.log (ENNReal.ofReal (Real.exp ((α - 1) * (c₁ + c₂)))) :=
          ENNReal.log_monotone hH_comp
      _ = (((α - 1) * (c₁ + c₂) : ℝ) : EReal) := by
          rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp]
  have hmul_le : (((α - 1)⁻¹ : ℝ) : EReal) *
      ENNReal.log (hellingerIntegral α (μ₁ ⊗ₘ κ₁) (μ₂ ⊗ₘ κ₂)) ≤
      ((c₁ + c₂ : ℝ) : EReal) := by
    have hinv_nn : (0 : EReal) ≤ (((α - 1)⁻¹ : ℝ) : EReal) :=
      EReal.coe_nonneg.mpr (inv_nonneg.mpr hα1.le)
    calc (((α - 1)⁻¹ : ℝ) : EReal) * ENNReal.log (hellingerIntegral α (μ₁ ⊗ₘ κ₁) (μ₂ ⊗ₘ κ₂))
        ≤ (((α - 1)⁻¹ : ℝ) : EReal) * (((α - 1) * (c₁ + c₂) : ℝ) : EReal) :=
          mul_le_mul_of_nonneg_left hlog_le hinv_nn
      _ = ((c₁ + c₂ : ℝ) : EReal) := by
          rw [← EReal.coe_mul, ← mul_assoc, inv_mul_cancel₀ hα1.ne', one_mul]
  exact (EReal.toENNReal_le_toENNReal hmul_le).trans_eq (EReal.real_coe_toENNReal _)

/-- **Adaptive composition**: if a first-stage mechanism $M_1$ satisfies $v_1$-group-wise zCDP and
a second-stage Markov kernel $\kappa$ satisfies $v_2$-group-wise zCDP uniformly over every
first-stage transcript $y_1$, their adaptive composition $D \mapsto M_1(D) \otimes_m \kappa(D)$
satisfies $(v_1 + v_2)$-group-wise zCDP. -/
theorem IsGroupZCDP.compProd {groupOf : U → Fin k}
    {M₁ : Multiset U → Measure Y₁} [∀ D, IsProbabilityMeasure (M₁ D)]
    {κ : Multiset U → Kernel Y₁ Y₂} [∀ D, IsMarkovKernel (κ D)]
    [MeasurableSpace.CountableOrCountablyGenerated Y₁ Y₂]
    {v₁ v₂ : ℕ → ℝ} (h₁ : IsGroupZCDP groupOf M₁ v₁)
    (h₂ : ∀ y₁ : Y₁, IsGroupZCDP groupOf (fun D ↦ κ D y₁) v₂) :
    IsGroupZCDP groupOf (fun D ↦ M₁ D ⊗ₘ κ D) (fun n ↦ v₁ n + v₂ n) := by
  have hv₂_nn : ∀ n, 0 ≤ v₂ n := fun n ↦ by
    obtain ⟨y₁⟩ := nonempty_of_isProbabilityMeasure (M₁ 0)
    exact (h₂ y₁).nonneg n
  have hv₂_anti : Antitone v₂ := by
    obtain ⟨y₁⟩ := nonempty_of_isProbabilityMeasure (M₁ 0)
    exact (h₂ y₁).antitone
  refine ⟨fun n ↦ add_nonneg (h₁.nonneg n) (hv₂_nn n), h₁.antitone.add hv₂_anti,
    fun D D' i hadj α hα ↦ ?_⟩
  have hα₀ : 0 < α := zero_lt_one.trans hα
  set n := max (groupCount groupOf i D) (groupCount groupOf i D')
  have h12 : renyiDiv (ENNReal.ofReal α) (M₁ D ⊗ₘ κ D) (M₁ D' ⊗ₘ κ D') ≤
      ENNReal.ofReal (α * (v₁ n + v₂ n)) := by
    rw [mul_add]
    exact hellingerIntegral_compProd_le (κ D) (κ D') hα
      (mul_nonneg hα₀.le (h₁.nonneg n)) (mul_nonneg hα₀.le (hv₂_nn n))
      (h₁.renyiDiv_le hadj hα) (fun y₁ ↦ (h₂ y₁).renyiDiv_le hadj hα)
  have h21 : renyiDiv (ENNReal.ofReal α) (M₁ D' ⊗ₘ κ D') (M₁ D ⊗ₘ κ D) ≤
      ENNReal.ofReal (α * (v₁ n + v₂ n)) := by
    rw [mul_add]
    have h₁' : renyiDiv (ENNReal.ofReal α) (M₁ D') (M₁ D) ≤ ENNReal.ofReal (α * v₁ n) := by
      simpa only [n, max_comm] using h₁.renyiDiv_le hadj.symm hα
    have h₂' : ∀ y₁ : Y₁,
        renyiDiv (ENNReal.ofReal α) (κ D' y₁) (κ D y₁) ≤ ENNReal.ofReal (α * v₂ n) := fun y₁ ↦ by
      simpa only [n, max_comm] using (h₂ y₁).renyiDiv_le hadj.symm hα
    exact hellingerIntegral_compProd_le (κ D') (κ D) hα
      (mul_nonneg hα₀.le (h₁.nonneg n)) (mul_nonneg hα₀.le (hv₂_nn n)) h₁' h₂'
  exact max_le h12 h21

end GroupZCDP

/-! ### Relative expected absolute error criteria and zero-count impossibility -/

section UtilityAndZeroBoundary

variable {U : Type*} {k : ℕ}

/-- Literal strict relative-error criterion: $\mathbb{E}|\widehat{x}_i - x_i| < r x_i$ for every
group $i$ and dataset $D$ (with explicit integrability of the absolute error). -/
def SatisfiesLiteralUtility (groupOf : U → Fin k)
    (M : Multiset U → Measure (Fin k → ℝ)) (r : ℝ) : Prop :=
  ∀ (D : Multiset U) (i : Fin k),
    Integrable (fun y : Fin k → ℝ ↦ |y i - (groupCount groupOf i D : ℝ)|) (M D) ∧
      ∫ y : Fin k → ℝ, |y i - (groupCount groupOf i D : ℝ)| ∂(M D) <
        r * (groupCount groupOf i D : ℝ)

/-- Definitional unfolding of `SatisfiesLiteralUtility`. -/
lemma satisfiesLiteralUtility_def (groupOf : U → Fin k)
    (M : Multiset U → Measure (Fin k → ℝ)) (r : ℝ) :
    SatisfiesLiteralUtility groupOf M r ↔
      ∀ (D : Multiset U) (i : Fin k),
        Integrable (fun y : Fin k → ℝ ↦ |y i - (groupCount groupOf i D : ℝ)|) (M D) ∧
          ∫ y : Fin k → ℝ, |y i - (groupCount groupOf i D : ℝ)| ∂(M D) <
            r * (groupCount groupOf i D : ℝ) :=
  Iff.rfl

/-- Weak variant of the literal relative-error criterion: $\mathbb{E}|\widehat{x}_i - x_i| \le
r x_i$ for every group $i$ and dataset $D$. -/
def SatisfiesWeakLiteralUtility (groupOf : U → Fin k)
    (M : Multiset U → Measure (Fin k → ℝ)) (r : ℝ) : Prop :=
  ∀ (D : Multiset U) (i : Fin k),
    Integrable (fun y : Fin k → ℝ ↦ |y i - (groupCount groupOf i D : ℝ)|) (M D) ∧
      ∫ y : Fin k → ℝ, |y i - (groupCount groupOf i D : ℝ)| ∂(M D) ≤
        r * (groupCount groupOf i D : ℝ)

/-- Definitional unfolding of `SatisfiesWeakLiteralUtility`. -/
lemma satisfiesWeakLiteralUtility_def (groupOf : U → Fin k)
    (M : Multiset U → Measure (Fin k → ℝ)) (r : ℝ) :
    SatisfiesWeakLiteralUtility groupOf M r ↔
      ∀ (D : Multiset U) (i : Fin k),
        Integrable (fun y : Fin k → ℝ ↦ |y i - (groupCount groupOf i D : ℝ)|) (M D) ∧
          ∫ y : Fin k → ℝ, |y i - (groupCount groupOf i D : ℝ)| ∂(M D) ≤
            r * (groupCount groupOf i D : ℝ) :=
  Iff.rfl

/-- **Repaired zero-tolerant utility criterion**: $\mathbb{E}|\widehat{x}_i - x_i| <
r \max\{x_i, 1\}$ for every group $i$ and dataset $D$. -/
def SatisfiesRepairedUtility (groupOf : U → Fin k)
    (M : Multiset U → Measure (Fin k → ℝ)) (r : ℝ) : Prop :=
  ∀ (D : Multiset U) (i : Fin k),
    Integrable (fun y : Fin k → ℝ ↦ |y i - (groupCount groupOf i D : ℝ)|) (M D) ∧
      ∫ y : Fin k → ℝ, |y i - (groupCount groupOf i D : ℝ)| ∂(M D) <
        r * max (groupCount groupOf i D : ℝ) 1

/-- Definitional unfolding of `SatisfiesRepairedUtility`. -/
lemma satisfiesRepairedUtility_def (groupOf : U → Fin k)
    (M : Multiset U → Measure (Fin k → ℝ)) (r : ℝ) :
    SatisfiesRepairedUtility groupOf M r ↔
      ∀ (D : Multiset U) (i : Fin k),
        Integrable (fun y : Fin k → ℝ ↦ |y i - (groupCount groupOf i D : ℝ)|) (M D) ∧
          ∫ y : Fin k → ℝ, |y i - (groupCount groupOf i D : ℝ)| ∂(M D) <
            r * max (groupCount groupOf i D : ℝ) 1 :=
  Iff.rfl

/-- **Positive-count utility criterion**: $\mathbb{E}|\widehat{x}_i - x_i| \le r x_i$ whenever
$x_i(D) \ge 1$. -/
def SatisfiesPositiveUtility (groupOf : U → Fin k)
    (M : Multiset U → Measure (Fin k → ℝ)) (r : ℝ) : Prop :=
  ∀ (D : Multiset U) (i : Fin k),
    1 ≤ groupCount groupOf i D →
      Integrable (fun y : Fin k → ℝ ↦ |y i - (groupCount groupOf i D : ℝ)|) (M D) ∧
        ∫ y : Fin k → ℝ, |y i - (groupCount groupOf i D : ℝ)| ∂(M D) ≤
          r * (groupCount groupOf i D : ℝ)

/-- Definitional unfolding of `SatisfiesPositiveUtility`. -/
lemma satisfiesPositiveUtility_def (groupOf : U → Fin k)
    (M : Multiset U → Measure (Fin k → ℝ)) (r : ℝ) :
    SatisfiesPositiveUtility groupOf M r ↔
      ∀ (D : Multiset U) (i : Fin k),
        1 ≤ groupCount groupOf i D →
          Integrable (fun y : Fin k → ℝ ↦ |y i - (groupCount groupOf i D : ℝ)|) (M D) ∧
            ∫ y : Fin k → ℝ, |y i - (groupCount groupOf i D : ℝ)| ∂(M D) ≤
              r * (groupCount groupOf i D : ℝ) :=
  Iff.rfl

/-- Equivalence between `Integrable` + Bochner expectation bound `≤ B` and extended Lebesgue
integral bound `≤ ENNReal.ofReal B` for `|z - m|`. -/
lemma integrable_and_integral_abs_sub_le_iff_lintegral (P : Measure ℝ) {m B : ℝ} (hB : 0 ≤ B) :
    (Integrable (fun z : ℝ ↦ |z - m|) P ∧ ∫ z, |z - m| ∂P ≤ B) ↔
      ∫⁻ z, ENNReal.ofReal |z - m| ∂P ≤ ENNReal.ofReal B := by
  have hmeas : AEStronglyMeasurable (fun z : ℝ ↦ |z - m|) P :=
    (continuous_abs.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
  have hnn : ∀ z : ℝ, 0 ≤ |z - m| := fun z ↦ abs_nonneg _
  have heq : (∫⁻ z, ‖|z - m|‖ₑ ∂P) = ∫⁻ z, ENNReal.ofReal |z - m| ∂P := by
    refine lintegral_congr fun z ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, abs_abs]
  refine ⟨fun ⟨hint, hle⟩ ↦ ?_, fun hle ↦ ?_⟩
  · rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnn)]
    exact ENNReal.ofReal_le_ofReal hle
  · have hfin : HasFiniteIntegral (fun z : ℝ ↦ |z - m|) P := by
      rw [hasFiniteIntegral_def, heq]
      exact hle.trans_lt ENNReal.ofReal_lt_top
    have hint : Integrable (fun z : ℝ ↦ |z - m|) P := ⟨hmeas, hfin⟩
    refine ⟨hint, ?_⟩
    rw [← ENNReal.ofReal_le_ofReal_iff hB,
      ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnn)]
    exact hle

/-- The repaired strict utility criterion implies the weak positive-count utility criterion. -/
lemma SatisfiesRepairedUtility.toPositiveUtility {groupOf : U → Fin k}
    {M : Multiset U → Measure (Fin k → ℝ)} {r : ℝ}
    (h : SatisfiesRepairedUtility groupOf M r) :
    SatisfiesPositiveUtility groupOf M r := by
  intro D i hi
  obtain ⟨hint, hlt⟩ := h D i
  refine ⟨hint, ?_⟩
  have h1 : (1 : ℝ) ≤ (groupCount groupOf i D : ℝ) := Nat.one_le_cast.mpr hi
  rw [max_eq_left h1] at hlt
  exact hlt.le

/-- **Proposition 2.2 (Part 1)**: No random variable on $\mathbb{R}$ can satisfy the literal strict
relative-error inequality $\mathbb{E}|Z - 0| < r \cdot 0$ at count zero. -/
theorem literal_utility_impossible_at_zero (P : Measure ℝ) (r : ℝ) :
    ¬ (Integrable (fun z : ℝ ↦ |z - (0 : ℕ)|) P ∧ ∫ z, |z - (0 : ℕ)| ∂P < r * (0 : ℕ)) := by
  rintro ⟨_, hlt⟩
  have hnn : 0 ≤ ∫ z, |z - (0 : ℕ)| ∂P := integral_nonneg fun z ↦ abs_nonneg _
  simp only [Nat.cast_zero, sub_zero, mul_zero] at hnn hlt
  linarith

/-- No histogram mechanism on a nonempty group family (`[NeZero k]`) can satisfy the literal
strict relative-error criterion `SatisfiesLiteralUtility`. -/
theorem not_satisfiesLiteralUtility [NeZero k] (groupOf : U → Fin k)
    (M : Multiset U → Measure (Fin k → ℝ)) (r : ℝ) :
    ¬ SatisfiesLiteralUtility groupOf M r := by
  intro h
  have h0 := h 0 ⟨0, Nat.pos_of_ne_zero (NeZero.ne k)⟩
  simp only [groupCount_zero, Nat.cast_zero, mul_zero] at h0
  exact absurd h0.2 (not_lt.mpr (integral_nonneg fun _ ↦ abs_nonneg _))

/-- **Proposition 2.2 (Part 2, marginal form)**: For $r < 1$ and $\alpha > 1$, if $P_0$ satisfies
the weak zero-count utility bound $\mathbb{E}_{P_0}|Z| \le r \cdot 0$ and the two-sided Rényi
divergences $D_\alpha(P_0 \Vert P_1)$ and $D_\alpha(P_1 \Vert P_0)$ are finite, then $P_1$
cannot satisfy $\mathbb{E}_{P_1}|Z - 1| \le r \cdot 1$. -/
theorem weak_literal_utility_marginal_impossible {P₀ P₁ : Measure ℝ}
    [IsProbabilityMeasure P₁] {r α : ℝ}
    (hr : r < 1) (hα : 1 < α)
    (h₀ : Integrable (fun z : ℝ ↦ |z - (0 : ℕ)|) P₀ ∧ ∫ z, |z - (0 : ℕ)| ∂P₀ ≤ r * (0 : ℕ))
    (_hdiv₀₁ : renyiDiv (ENNReal.ofReal α) P₀ P₁ < ⊤)
    (hdiv₁₀ : renyiDiv (ENNReal.ofReal α) P₁ P₀ < ⊤) :
    ¬ (Integrable (fun z : ℝ ↦ |z - (1 : ℕ)|) P₁ ∧ ∫ z, |z - (1 : ℕ)| ∂P₁ ≤ r * (1 : ℕ)) := by
  rintro ⟨hint₁, hle₁⟩
  obtain ⟨hint₀, hle₀⟩ := h₀
  simp only [Nat.cast_zero, sub_zero, mul_zero] at hint₀ hle₀
  have hzero_int : ∫ z, |z| ∂P₀ = 0 :=
    le_antisymm hle₀ (integral_nonneg fun z ↦ abs_nonneg z)
  have hae : (fun z : ℝ ↦ |z|) =ᵐ[P₀] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun z ↦ abs_nonneg z) hint₀).mp hzero_int
  have hP₀_compl : P₀ ({(0 : ℝ)}ᶜ) = 0 := by
    have hcompl : ({(0 : ℝ)}ᶜ : Set ℝ) = {z : ℝ | ¬ z = 0} := rfl
    rw [hcompl, ← ae_iff]
    filter_upwards [hae] with z hz
    simpa [abs_eq_zero] using hz
  have hac : P₁ ≪ P₀ := by
    by_contra hnot
    exact hdiv₁₀.ne (renyiDiv_ofReal_eq_top_of_not_ac hα hnot)
  have hP₁_compl : P₁ ({(0 : ℝ)}ᶜ) = 0 := hac hP₀_compl
  have hP₁_dirac : P₁ = Measure.dirac 0 := by
    ext s hs
    rw [Measure.dirac_apply' 0 hs]
    by_cases h0s : (0 : ℝ) ∈ s
    · rw [Set.indicator_of_mem h0s, Pi.one_apply]
      have huniv : s ∪ {(0 : ℝ)}ᶜ = Set.univ := by
        ext x
        simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_univ,
          iff_true]
        by_cases hx : x = 0
        · exact Or.inl (hx ▸ h0s)
        · exact Or.inr hx
      have h1 : P₁ (s ∪ {(0 : ℝ)}ᶜ) = 1 := by rw [huniv, measure_univ]
      have hle_sum : P₁ (s ∪ {(0 : ℝ)}ᶜ) ≤ P₁ s + P₁ ({(0 : ℝ)}ᶜ) := measure_union_le s _
      rw [h1, hP₁_compl, add_zero] at hle_sum
      exact le_antisymm prob_le_one hle_sum
    · rw [Set.indicator_of_notMem h0s]
      exact measure_mono_null (Set.subset_compl_singleton_iff.mpr h0s) hP₁_compl
  rw [hP₁_dirac, integral_dirac] at hle₁
  norm_num at hle₁
  linarith

/-- **Proposition 2.2 (Part 2, full-mechanism form)**: On a nonempty data universe, no histogram
mechanism with finite two-sided Rényi divergence across neighboring datasets can satisfy the weak
literal utility criterion `SatisfiesWeakLiteralUtility` for $r < 1$. -/
theorem not_satisfiesWeakLiteralUtility_of_finite_renyi [Nonempty U] (groupOf : U → Fin k)
    (M : Multiset U → Measure (Fin k → ℝ)) [∀ D, IsProbabilityMeasure (M D)]
    {r α : ℝ} (hr : r < 1) (hα : 1 < α)
    (hdiv : ∀ ⦃D D' : Multiset U⦄, NeighborDataset D D' →
      renyiDiv (ENNReal.ofReal α) (M D) (M D') < ⊤) :
    ¬ SatisfiesWeakLiteralUtility groupOf M r := by
  intro hutil
  obtain ⟨u₀⟩ := ‹Nonempty U›
  let i : Fin k := groupOf u₀
  let D₀ : Multiset U := 0
  let D₁ : Multiset U := u₀ ::ₘ 0
  have hadj : NeighborDataset D₀ D₁ := Or.inl ⟨u₀, rfl⟩
  let P₀ : Measure ℝ := (M D₀).map (fun y : Fin k → ℝ ↦ y i)
  let P₁ : Measure ℝ := (M D₁).map (fun y : Fin k → ℝ ↦ y i)
  have hmeas_i : Measurable (fun y : Fin k → ℝ ↦ y i) := measurable_pi_apply i
  have hdiv₀₁ : renyiDiv (ENNReal.ofReal α) P₀ P₁ < ⊤ :=
    (renyiDiv_map_le (μ := M D₀) (ν := M D₁) (ENNReal.ofReal α) hmeas_i).trans_lt (hdiv hadj)
  have hdiv₁₀ : renyiDiv (ENNReal.ofReal α) P₁ P₀ < ⊤ :=
    (renyiDiv_map_le (μ := M D₁) (ν := M D₀) (ENNReal.ofReal α) hmeas_i).trans_lt (hdiv hadj.symm)
  have hm₀ : Integrable (fun z : ℝ ↦ |z - (0 : ℕ)|) P₀ ∧ ∫ z, |z - (0 : ℕ)| ∂P₀ ≤ r * (0 : ℕ) := by
    obtain ⟨hint, hle⟩ := hutil D₀ i
    have hc : groupCount groupOf i D₀ = 0 := groupCount_zero groupOf i
    rw [hc] at hint hle
    refine ⟨?_, ?_⟩
    · exact (integrable_map_measure (g := fun z : ℝ ↦ |z - (0 : ℕ)|)
        (by fun_prop) hmeas_i.aemeasurable).mpr hint
    · rw [integral_map hmeas_i.aemeasurable (f := fun z : ℝ ↦ |z - (0 : ℕ)|) (by fun_prop)]
      exact hle
  have hm₁ : Integrable (fun z : ℝ ↦ |z - (1 : ℕ)|) P₁ ∧ ∫ z, |z - (1 : ℕ)| ∂P₁ ≤ r * (1 : ℕ) := by
    obtain ⟨hint, hle⟩ := hutil D₁ i
    have hc : groupCount groupOf i D₁ = 1 := by
      dsimp only [D₁]
      rw [groupCount_cons, groupCount_zero]
      simp [i]
    rw [hc] at hint hle
    refine ⟨?_, ?_⟩
    · exact (integrable_map_measure (g := fun z : ℝ ↦ |z - (1 : ℕ)|)
        (by fun_prop) hmeas_i.aemeasurable).mpr hint
    · rw [integral_map hmeas_i.aemeasurable (f := fun z : ℝ ↦ |z - (1 : ℕ)|) (by fun_prop)]
      exact hle
  exact weak_literal_utility_marginal_impossible hr hα hm₀ hdiv₀₁ hdiv₁₀ hm₁

/-! ### The trivial endpoint at $r = 1$ -/

/-- Data-independent mechanism releasing $1/2$ in every group coordinate regardless of dataset. -/
noncomputable def constHalfMechanism (U : Type*) (k : ℕ) : Multiset U → Measure (Fin k → ℝ) :=
  fun _ ↦ Measure.dirac (fun _ ↦ (1 / 2 : ℝ))

/-- Definitional unfolding of `constHalfMechanism`. -/
lemma constHalfMechanism_def (U : Type*) (k : ℕ) (D : Multiset U) :
    constHalfMechanism U k D = Measure.dirac (fun _ ↦ (1 / 2 : ℝ)) := rfl

instance isProbabilityMeasure_constHalfMechanism (U : Type*) (k : ℕ) (D : Multiset U) :
    IsProbabilityMeasure (constHalfMechanism U k D) := by
  rw [constHalfMechanism_def]; infer_instance

/-- **Proposition 2.3 (Utility)**: At $r = 1$, the data-independent release $\widehat{x}_i = 1/2$
satisfies the repaired strict utility criterion at every count $n \ge 0$. -/
theorem constHalfMechanism_satisfiesRepairedUtility (groupOf : U → Fin k) :
    SatisfiesRepairedUtility groupOf (constHalfMechanism U k) 1 := by
  intro D i
  rw [constHalfMechanism_def]
  refine ⟨integrable_dirac (by simp), ?_⟩
  rw [integral_dirac]
  dsimp only
  rcases eq_or_ne (groupCount groupOf i D) 0 with hc | hc
  · rw [hc]
    norm_num
  · have h1 : (1 : ℝ) ≤ (groupCount groupOf i D : ℝ) :=
      Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hc)
    rw [max_eq_left h1, one_mul, abs_of_nonpos (by linarith)]
    linarith

/-- **Proposition 2.3 (Privacy)**: The data-independent release $\widehat{x}_i = 1/2$ satisfies
count-dependent $v$-group-wise zCDP with $v \equiv 0$. -/
theorem constHalfMechanism_isGroupZCDP (groupOf : U → Fin k) :
    IsGroupZCDP groupOf (constHalfMechanism U k) (fun _ ↦ 0) := by
  refine ⟨fun _ ↦ le_rfl, fun _ _ _ ↦ le_rfl, fun D D' i _ α _ ↦ ?_⟩
  simp [constHalfMechanism_def]

end UtilityAndZeroBoundary

end Papers.arxiv_2607_14406
