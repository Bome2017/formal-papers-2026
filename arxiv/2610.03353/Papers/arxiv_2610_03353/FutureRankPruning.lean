module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Dawid E. Kędzierski, Piotr Krasoń,
"Compatible Bases and Actuator Scheduling", arXiv:2610.03353 (v2),
https://arxiv.org/abs/2610.03353. Original paper copyright (c) 2026 Dawid E. Kędzierski,
Piotr Krasoń, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2610_03353.TailRankProfile
import Mathlib.Combinatorics.Hall.Finite

/-!
# Reachability-Aware Pruning, Residual Capacity, and Future-Rank Feasibility

This module formalizes Sections 6.1–6.3 of Dawid E. Kędzierski and Piotr Krasoń,
*"Compatible Bases and Actuator Scheduling"* (`arXiv:2610.03353v2`).

Given an ordered sequence $B = (B_1, \ldots, B_n)$ of square $d \times d$ matrices over a field
$L$, a partial selection is represented as $\sigma : \mathrm{Fin}\,d \to
\mathrm{Option}\,(\mathrm{Fin}\,n)$, with unassigned families $I(S) = \{i : \sigma(i) =
\mathrm{none}\}$, partial block counts $u_m(S)$, selected tail subsets $S_{\ge k}$, and
individually admissible tail candidates
$$R_{\ge k}(S) = \{b_m^i : i \in I(S),\; m \ge k,\; u_m(S) < r_m,\; b_m^i \neq 0\}.$$
We establish:
- **Future-rank pruning**: every compatible extension satisfies $\mathcal{B}_{\ge k} \subseteq
  S_{\ge k} \cup R_{\ge k}(S)$ and $\dim_L \mathrm{Span}(S_{\ge k} \cup R_{\ge k}(S)) = w_k$, so
  $\dim_L \mathrm{Span}(S_{\ge k} \cup R_{\ge k}(S)) < w_k$ rules out compatible completions.
- **Residual capacity and Hall matching**: remaining quotas $q_m(S) = r_m - u_m(S)$ satisfy
  $\sum_{m \in J} q_m(S) \le |\Gamma_S(J)|$ for every extendable partial selection, equivalent
  over $J \subseteq \{k_0, \ldots, n\}$ both to the static candidate-list neighborhood inequality
  and to the existence of a bipartite matching saturating all remaining block slots.
- **Future-feasibility procedure**: combining trimmed block-capacity and future-rank checks yields
  `Matrix.IsFutureFeasible`, equivalent to checking all blocks when $\sigma$ uses only blocks
  $\ge k_0$.
- **Worked pruning example and sharpness witness**: the $d = 4, n = 3$ pruning instance at level
  $k = 2$, and a $d = 3, n = 2$ witness satisfying both `Matrix.IsFutureFeasible` and Hall
  residual capacity at the empty selection while admitting no compatible basis.

## Main declarations

- `Matrix.ExtendsPartial`, `Matrix.unassignedFamilies`, `Matrix.partialBlockCount`,
  `Matrix.partialSelectedSet`, `Matrix.partialTailSet`, `Matrix.futureTailCandidates`.
- `Matrix.repTailSet_subset_partialTailSet_union_futureTailCandidates`,
  `Matrix.tailRankProfile_le_finrank_partialTailSet_union_futureTailCandidates`,
  `Matrix.not_exists_compatible_extension_of_finrank_lt`.
- `Matrix.IsFutureFeasible`, `Matrix.isFutureFeasible_of_extends_isCompatibleRepBasis`,
  `Matrix.not_exists_compatible_extension_of_not_isFutureFeasible`,
  `Matrix.isFutureFeasible_iff_forall_blocks`.
- `Matrix.residualBlockQuota`, `Matrix.residualNeighbors`, `Matrix.candidateNeighbors`,
  `Matrix.sum_residualBlockQuota_le_card_residualNeighbors`,
  `Matrix.not_exists_compatible_extension_of_card_residualNeighbors_lt`,
  `Matrix.hall_residual_capacity_iff_candidateNeighbors`,
  `Matrix.hall_residual_capacity_iff_exists_matching`.
- `Matrix.exFuturePruneBlocks`, `Matrix.exFuturePrunePartial`,
  `Matrix.finrank_futurePrune_exFuturePruneBlocks`,
  `Matrix.not_isFutureFeasible_exFuturePruneBlocks`,
  `Matrix.not_exists_compatible_extension_exFuturePruneBlocks`.
- `Matrix.remFutureRankInsufficientBlocks`,
  `Matrix.isFutureFeasible_remFutureRankInsufficientBlocks_none`,
  `Matrix.not_exists_isCompatibleRepBasis_remFutureRankInsufficientBlocks`.

## Source correspondence

- Section 6 (`\label{sec:modified}`, lines 1154–1335):
  - Partial selections, $S_{\ge k}$, $I(S)$, $u_j(S)$, and $R_{\ge k}(S)$ (lines 1162–1181):
    `Matrix.ExtendsPartial`, `Matrix.unassignedFamilies`, `Matrix.partialBlockCount`,
    `Matrix.partialSelectedSet`, `Matrix.partialTailSet`, `Matrix.futureTailCandidates`,
    `Matrix.span_partialTailSet_union_futureTailCandidates_le_tailColSpace`,
    `Matrix.finrank_span_partialTailSet_union_futureTailCandidates_le`.
  - Example 6.1 (lines 1183–1215): `Matrix.exFuturePruneBlocks`, `Matrix.exFuturePrunePartial`,
    `Matrix.tailRankProfile_exFuturePruneBlocks`, `Matrix.blockQuota_exFuturePruneBlocks`,
    `Matrix.finrank_futurePrune_exFuturePruneBlocks`,
    `Matrix.not_isFutureFeasible_exFuturePruneBlocks`,
    `Matrix.not_exists_compatible_extension_exFuturePruneBlocks`.
  - Section 6.1, Proposition 6.1 (`\label{eq:future-rank}`, lines 1218–1247):
    `Matrix.repTailSet_subset_partialTailSet_union_futureTailCandidates`,
    `Matrix.tailRankProfile_le_finrank_partialTailSet_union_futureTailCandidates`,
    `Matrix.finrank_span_partialTailSet_union_futureTailCandidates_eq`,
    `Matrix.span_partialTailSet_union_futureTailCandidates_eq_tailColSpace`,
    `Matrix.not_exists_compatible_extension_of_finrank_lt`.
  - Section 6.1, Remark 6.1 (lines 1249–1257): `Matrix.remFutureRankInsufficientBlocks`,
    `Matrix.rank_blockConcat_remFutureRankInsufficientBlocks`,
    `Matrix.tailRankProfile_remFutureRankInsufficientBlocks`,
    `Matrix.blockQuota_remFutureRankInsufficientBlocks`,
    `Matrix.isFutureFeasible_remFutureRankInsufficientBlocks_none`,
    `Matrix.hall_residual_capacity_remFutureRankInsufficientBlocks_none`,
    `Matrix.not_exists_isCompatibleRepBasis_remFutureRankInsufficientBlocks`.
  - Section 6.2 (`\label{eq:hallcondition}`, lines 1265–1287): `Matrix.residualBlockQuota`,
    `Matrix.residualNeighbors`, `Matrix.candidateNeighbors`,
    `Matrix.sum_residualBlockQuota_le_card_residualNeighbors`,
    `Matrix.not_exists_compatible_extension_of_card_residualNeighbors_lt`,
    `Matrix.hall_residual_capacity_iff_candidateNeighbors`,
    `Matrix.hall_residual_capacity_iff_exists_matching`.
  - Section 6.3, Algorithm 2 (`\label{alg:futurefeasible}`, lines 1289–1334):
    `Matrix.IsFutureFeasible`, `Matrix.isFutureFeasible_of_extends_isCompatibleRepBasis`,
    `Matrix.not_exists_compatible_extension_of_not_isFutureFeasible`,
    `Matrix.isFutureFeasible_iff_forall_blocks`.

-/

@[expose] public section

namespace Papers.arxiv_2610_03353

open Matrix

/-! ### Partial selections, unassigned families, and partial block counts -/

section PartialSelectionCombinatorics

variable {d n : ℕ}

/-- Predicate stating that a complete block-index selection `j : Fin d → Fin n` extends a partial
selection `σ : Fin d → Option (Fin n)` by agreeing with every assigned entry `σ i = some m`. -/
def ExtendsPartial (σ : Fin d → Option (Fin n)) (j : Fin d → Fin n) : Prop :=
  ∀ (i : Fin d) (m : Fin n), σ i = some m → j i = m

theorem extendsPartial_def (σ : Fin d → Option (Fin n)) (j : Fin d → Fin n) :
    ExtendsPartial σ j = ∀ (i : Fin d) (m : Fin n), σ i = some m → j i = m := rfl

@[simp, grind =]
theorem extendsPartial_iff {σ : Fin d → Option (Fin n)} {j : Fin d → Fin n} :
    ExtendsPartial σ j ↔ ∀ (i : Fin d) (m : Fin n), σ i = some m → j i = m := Iff.rfl

/-- Every complete selection `j : Fin d → Fin n` extends the empty partial selection. -/
@[grind .]
theorem extendsPartial_none (j : Fin d → Fin n) :
    ExtendsPartial (fun _ : Fin d ↦ (none : Option (Fin n))) j := by
  intro _ _ h; cases h

/-- When `σ i = none`, `j` extends `Function.update σ i (some m)` iff `j` extends `σ` and
`j i = m`. -/
theorem extendsPartial_update_some_iff {σ : Fin d → Option (Fin n)} {i : Fin d}
    (hi : σ i = none) (m : Fin n) (j : Fin d → Fin n) :
    ExtendsPartial (Function.update σ i (some m)) j ↔ ExtendsPartial σ j ∧ j i = m := by
  constructor
  · intro h
    refine ⟨fun i' m' hσ ↦ ?_, h i m (Function.update_self i (some m) σ)⟩
    have hne : i' ≠ i := by rintro rfl; rw [hi] at hσ; cases hσ
    exact h i' m' (by rw [Function.update_of_ne hne, hσ])
  · rintro ⟨hσ, hji⟩ i' m' hupd
    by_cases h : i' = i
    · subst h; rw [Function.update_self, Option.some.injEq] at hupd; exact hji.trans hupd
    · rw [Function.update_of_ne h] at hupd; exact hσ i' m' hupd

/-- Finite set $I(S) = \{i \in \mathrm{Fin}\,d : \sigma(i) = \mathrm{none}\}$ of representative
families not yet assigned by `σ`. -/
def unassignedFamilies (σ : Fin d → Option (Fin n)) : Finset (Fin d) :=
  Finset.univ.filter fun i ↦ σ i = none

theorem unassignedFamilies_def (σ : Fin d → Option (Fin n)) :
    unassignedFamilies σ = Finset.univ.filter fun i ↦ σ i = none := rfl

@[simp, grind =]
theorem mem_unassignedFamilies_iff {σ : Fin d → Option (Fin n)} {i : Fin d} :
    i ∈ unassignedFamilies σ ↔ σ i = none := by simp [unassignedFamilies_def]

@[simp, grind =]
theorem unassignedFamilies_none :
    unassignedFamilies (fun _ : Fin d ↦ (none : Option (Fin n))) = Finset.univ := by ext; simp

/-- Assigning family `i` to `some m` removes `i` from `Matrix.unassignedFamilies σ`. -/
theorem unassignedFamilies_update_some (σ : Fin d → Option (Fin n)) (i : Fin d) (m : Fin n) :
    unassignedFamilies (Function.update σ i (some m)) = (unassignedFamilies σ).erase i := by
  ext i'
  simp only [mem_unassignedFamilies_iff, Finset.mem_erase]
  by_cases h : i' = i
  · subst h; simp
  · simp [h]

/-- `Matrix.unassignedFamilies σ` is empty iff every family `i : Fin d` is assigned to some
block. -/
theorem unassignedFamilies_eq_empty_iff {σ : Fin d → Option (Fin n)} :
    unassignedFamilies σ = ∅ ↔ ∀ i : Fin d, ∃ m : Fin n, σ i = some m := by
  rw [Finset.eq_empty_iff_forall_notMem]
  refine forall_congr' fun i ↦ ?_
  rw [mem_unassignedFamilies_iff, ← ne_eq, Option.ne_none_iff_exists']

/-- Number $u_m(S) = |\{i \in \mathrm{Fin}\,d : \sigma(i) = \mathrm{some}\,m\}|$ of families
already assigned to block `m : Fin n` by `σ`. -/
def partialBlockCount (σ : Fin d → Option (Fin n)) (m : Fin n) : ℕ :=
  (Finset.univ.filter fun i : Fin d ↦ σ i = some m).card

theorem partialBlockCount_def (σ : Fin d → Option (Fin n)) (m : Fin n) :
    partialBlockCount σ m = (Finset.univ.filter fun i : Fin d ↦ σ i = some m).card := rfl

@[simp, grind =]
theorem partialBlockCount_none (m : Fin n) :
    partialBlockCount (fun _ : Fin d ↦ (none : Option (Fin n))) m = 0 := by
  simp [partialBlockCount_def]

/-- Assigning an unassigned family `i` to `some m` increments `partialBlockCount` at `m` by `1`. -/
theorem partialBlockCount_update_some_self {σ : Fin d → Option (Fin n)} {i : Fin d}
    (hi : σ i = none) (m : Fin n) :
    partialBlockCount (Function.update σ i (some m)) m = partialBlockCount σ m + 1 := by
  rw [partialBlockCount_def, partialBlockCount_def]
  have hfilt :
      (Finset.univ.filter fun i' : Fin d ↦ Function.update σ i (some m) i' = some m) =
        insert i (Finset.univ.filter fun i' : Fin d ↦ σ i' = some m) := by
    ext i'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases h : i' = i
    · subst h; simp [hi]
    · simp [h]
  rw [hfilt, Finset.card_insert_of_notMem (by simp [hi])]

/-- Assigning an unassigned family `i` to `some m'` leaves `partialBlockCount` unchanged at every
`m` with `m' ≠ m`. -/
theorem partialBlockCount_update_some_ne {σ : Fin d → Option (Fin n)} {i : Fin d}
    (hi : σ i = none) {m m' : Fin n} (hne : m' ≠ m) :
    partialBlockCount (Function.update σ i (some m')) m = partialBlockCount σ m := by
  rw [partialBlockCount_def, partialBlockCount_def]
  congr 1; ext i'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h : i' = i
  · subst h; simp [hi, hne]
  · simp [h]

/-- Total assigned block counts plus unassigned family count equals `d`. -/
theorem sum_partialBlockCount_add_card_unassignedFamilies (σ : Fin d → Option (Fin n)) :
    (∑ m : Fin n, partialBlockCount σ m) + (unassignedFamilies σ).card = d := by
  have hbi :
      (Finset.univ : Finset (Fin n)).biUnion
          (fun m ↦ Finset.univ.filter fun i : Fin d ↦ σ i = some m) =
        (unassignedFamilies σ)ᶜ := by
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, Finset.mem_compl,
      mem_unassignedFamilies_iff, ← ne_eq, Option.ne_none_iff_exists']
  have hdisj :
      ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
        (fun m ↦ Finset.univ.filter fun i : Fin d ↦ σ i = some m) := by
    intro m₁ _ m₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_filter]
    intro i _ h₁ h₂
    exact hne (Option.some.inj (h₁.symm.trans h₂))
  have hsum : (∑ m : Fin n, partialBlockCount σ m) = ((unassignedFamilies σ)ᶜ).card := by
    simp only [partialBlockCount_def]
    rw [← Finset.card_biUnion hdisj, hbi]
  rw [hsum, Finset.card_compl_add_card, Fintype.card_fin]

/-- If `j` extends `σ`, `partialBlockCount σ m` is at most the number of families assigned to `m`
by `j`. -/
theorem partialBlockCount_le_card_of_extendsPartial {σ : Fin d → Option (Fin n)}
    {j : Fin d → Fin n} (hext : ExtendsPartial σ j) (m : Fin n) :
    partialBlockCount σ m ≤ (Finset.univ.filter fun i : Fin d ↦ j i = m).card := by
  rw [partialBlockCount_def]
  exact Finset.card_le_card fun i hi ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, hext i m (Finset.mem_filter.mp hi).2⟩

end PartialSelectionCombinatorics

/-! ### Selected subsets, partial tail sets, and future tail candidates -/

section PartialSets

variable {L : Type*} {d n : ℕ}

/-- Set $S = \{b_m^i : \sigma(i) = \mathrm{some}\,m\} \subseteq L^d$ of column vectors already
chosen by `σ`. -/
def partialSelectedSet (B : Fin n → Matrix (Fin d) (Fin d) L) (σ : Fin d → Option (Fin n)) :
    Set (Fin d → L) :=
  { v | ∃ (i : Fin d) (m : Fin n), σ i = some m ∧ (B m).col i = v }

theorem partialSelectedSet_def (B : Fin n → Matrix (Fin d) (Fin d) L)
    (σ : Fin d → Option (Fin n)) :
    partialSelectedSet B σ = { v | ∃ (i : Fin d) (m : Fin n), σ i = some m ∧ (B m).col i = v } :=
  rfl

@[simp, grind =]
theorem mem_partialSelectedSet_iff {B : Fin n → Matrix (Fin d) (Fin d) L}
    {σ : Fin d → Option (Fin n)} {v : Fin d → L} :
    v ∈ partialSelectedSet B σ ↔ ∃ (i : Fin d) (m : Fin n), σ i = some m ∧ (B m).col i = v :=
  Iff.rfl

@[simp, grind =]
theorem partialSelectedSet_none (B : Fin n → Matrix (Fin d) (Fin d) L) :
    partialSelectedSet B (fun _ : Fin d ↦ (none : Option (Fin n))) = ∅ := by ext; simp

/-- Updating an unassigned family `i` to `some m` inserts `(B m).col i` into
`Matrix.partialSelectedSet B σ`. -/
theorem partialSelectedSet_update_some (B : Fin n → Matrix (Fin d) (Fin d) L)
    {σ : Fin d → Option (Fin n)} {i : Fin d} (hi : σ i = none) (m : Fin n) :
    partialSelectedSet B (Function.update σ i (some m)) =
      insert ((B m).col i) (partialSelectedSet B σ) := by
  ext v
  simp only [mem_partialSelectedSet_iff, Set.mem_insert_iff]
  constructor
  · rintro ⟨i', m', hupd, rfl⟩
    by_cases h : i' = i
    · subst h; rw [Function.update_self, Option.some.injEq] at hupd; subst hupd; exact Or.inl rfl
    · rw [Function.update_of_ne h] at hupd; exact Or.inr ⟨i', m', hupd, rfl⟩
  · rintro (rfl | ⟨i', m', hσ, rfl⟩)
    · exact ⟨i, m, Function.update_self i (some m) σ, rfl⟩
    · have hne : i' ≠ i := by rintro rfl; rw [hi] at hσ; cases hσ
      exact ⟨i', m', by rw [Function.update_of_ne hne, hσ], rfl⟩

/-- Partial tail subset $S_{\ge k} = \{b_m^i : \sigma(i) = \mathrm{some}\,m,\; k \le m\}$ of
vectors selected by `σ` from blocks `≥ k`. -/
def partialTailSet (B : Fin n → Matrix (Fin d) (Fin d) L) (σ : Fin d → Option (Fin n))
    (k : Fin n) : Set (Fin d → L) :=
  { v | ∃ (i : Fin d) (m : Fin n), σ i = some m ∧ k ≤ m ∧ (B m).col i = v }

theorem partialTailSet_def (B : Fin n → Matrix (Fin d) (Fin d) L) (σ : Fin d → Option (Fin n))
    (k : Fin n) :
    partialTailSet B σ k =
      { v | ∃ (i : Fin d) (m : Fin n), σ i = some m ∧ k ≤ m ∧ (B m).col i = v } := rfl

@[simp, grind =]
theorem mem_partialTailSet_iff {B : Fin n → Matrix (Fin d) (Fin d) L}
    {σ : Fin d → Option (Fin n)} {k : Fin n} {v : Fin d → L} :
    v ∈ partialTailSet B σ k ↔
      ∃ (i : Fin d) (m : Fin n), σ i = some m ∧ k ≤ m ∧ (B m).col i = v := Iff.rfl

@[simp, grind =]
theorem partialTailSet_none (B : Fin n → Matrix (Fin d) (Fin d) L) (k : Fin n) :
    partialTailSet B (fun _ : Fin d ↦ (none : Option (Fin n))) k = ∅ := by ext; simp

@[simp, grind =]
theorem partialTailSet_zero [NeZero n] (B : Fin n → Matrix (Fin d) (Fin d) L)
    (σ : Fin d → Option (Fin n)) :
    partialTailSet B σ 0 = partialSelectedSet B σ := by ext; simp

/-- When `σ` assigns every family `i` to `some (j i)`, `partialTailSet B σ k` equals
`repTailSet B j k`. -/
theorem partialTailSet_eq_repTailSet_of_forall_eq_some (B : Fin n → Matrix (Fin d) (Fin d) L)
    {σ : Fin d → Option (Fin n)} {j : Fin d → Fin n} (hσ : ∀ i : Fin d, σ i = some (j i))
    (k : Fin n) :
    partialTailSet B σ k = repTailSet B j k := by
  ext v
  simp only [mem_partialTailSet_iff, mem_repTailSet_iff, repCol_def]
  refine ⟨fun ⟨i, m, hi, hkm, hv⟩ ↦ ?_, fun ⟨i, hkj, hv⟩ ↦ ⟨i, j i, hσ i, hkj, hv⟩⟩
  rw [hσ i, Option.some.injEq] at hi; subst hi; exact ⟨i, hkm, hv⟩

/-- If `j` extends `σ`, `partialTailSet B σ k` is contained in `repTailSet B j k`. -/
theorem partialTailSet_subset_repTailSet_of_extendsPartial (B : Fin n → Matrix (Fin d) (Fin d) L)
    {σ : Fin d → Option (Fin n)} {j : Fin d → Fin n} (hext : ExtendsPartial σ j) (k : Fin n) :
    partialTailSet B σ k ⊆ repTailSet B j k := by
  rintro v ⟨i, m, hσ, hkm, rfl⟩
  have hjm : j i = m := hext i m hσ
  exact mem_repTailSet_iff.mpr ⟨i, hjm ▸ hkm, by rw [repCol_def, hjm]⟩

end PartialSets

/-! ### Future-rank pruning -/

section FutureRankPruning

variable {L : Type*} [Field L] {d n : ℕ}

/-- Every partial selection extendable to a compatible basis respects all block quotas. -/
theorem partialBlockCount_le_blockQuota_of_extends {B : Fin n → Matrix (Fin d) (Fin d) L}
    {σ : Fin d → Option (Fin n)} {j : Fin d → Fin n} (hext : ExtendsPartial σ j)
    (hc : IsCompatibleRepBasis B j) (m : Fin n) :
    partialBlockCount σ m ≤ blockQuota B m :=
  (partialBlockCount_le_card_of_extendsPartial hext m).trans_eq
    (card_eq_blockQuota_of_isCompatibleRepBasis hc m)

/-- Individually admissible tail candidate set
$R_{\ge k}(S) = \{b_m^i : i \in I(S),\; k \le m,\; u_m(S) < r_m,\; b_m^i \neq 0\}$. -/
noncomputable def futureTailCandidates (B : Fin n → Matrix (Fin d) (Fin d) L)
    (σ : Fin d → Option (Fin n)) (k : Fin n) : Set (Fin d → L) :=
  { v | ∃ (i : Fin d) (m : Fin n),
    i ∈ unassignedFamilies σ ∧ k ≤ m ∧ partialBlockCount σ m < blockQuota B m ∧
      (B m).col i ≠ 0 ∧ (B m).col i = v }

theorem futureTailCandidates_def (B : Fin n → Matrix (Fin d) (Fin d) L)
    (σ : Fin d → Option (Fin n)) (k : Fin n) :
    futureTailCandidates B σ k =
      { v | ∃ (i : Fin d) (m : Fin n),
        i ∈ unassignedFamilies σ ∧ k ≤ m ∧ partialBlockCount σ m < blockQuota B m ∧
          (B m).col i ≠ 0 ∧ (B m).col i = v } := rfl

@[simp, grind =]
theorem mem_futureTailCandidates_iff {B : Fin n → Matrix (Fin d) (Fin d) L}
    {σ : Fin d → Option (Fin n)} {k : Fin n} {v : Fin d → L} :
    v ∈ futureTailCandidates B σ k ↔
      ∃ (i : Fin d) (m : Fin n),
        i ∈ unassignedFamilies σ ∧ k ≤ m ∧ partialBlockCount σ m < blockQuota B m ∧
          (B m).col i ≠ 0 ∧ (B m).col i = v := Iff.rfl

/-- The span of `partialTailSet B σ k ∪ futureTailCandidates B σ k` lies inside
`tailColSpace B k.castSucc`. -/
theorem span_partialTailSet_union_futureTailCandidates_le_tailColSpace
    (B : Fin n → Matrix (Fin d) (Fin d) L) (σ : Fin d → Option (Fin n)) (k : Fin n) :
    Submodule.span L (partialTailSet B σ k ∪ futureTailCandidates B σ k) ≤
      tailColSpace B k.castSucc := by
  rw [Submodule.span_le]
  rintro v (⟨_, _, _, hkm, rfl⟩ | ⟨_, _, _, hkm, _, _, rfl⟩) <;>
    exact col_mem_tailColSpace_castSucc hkm

/-- The dimension of `span (partialTailSet B σ k ∪ futureTailCandidates B σ k)` never exceeds
`tailRankProfile B k`. -/
theorem finrank_span_partialTailSet_union_futureTailCandidates_le
    (B : Fin n → Matrix (Fin d) (Fin d) L) (σ : Fin d → Option (Fin n)) (k : Fin n) :
    Module.finrank L
        (Submodule.span L (partialTailSet B σ k ∪ futureTailCandidates B σ k)) ≤
      tailRankProfile B k := by
  rw [tailRankProfile_eq_finrank_tailColSpace]
  exact Submodule.finrank_mono
    (span_partialTailSet_union_futureTailCandidates_le_tailColSpace B σ k)

/-- For every compatible basis `j` extending `σ`, `repTailSet B j k` is contained in
`partialTailSet B σ k ∪ futureTailCandidates B σ k`. -/
theorem repTailSet_subset_partialTailSet_union_futureTailCandidates
    {B : Fin n → Matrix (Fin d) (Fin d) L} {σ : Fin d → Option (Fin n)} {j : Fin d → Fin n}
    (hext : ExtendsPartial σ j) (hc : IsCompatibleRepBasis B j) (k : Fin n) :
    repTailSet B j k ⊆ partialTailSet B σ k ∪ futureTailCandidates B σ k := by
  rintro v hv
  rcases mem_repTailSet_iff.mp hv with ⟨i, hkj, rfl⟩
  cases hσ : σ i with
  | some m =>
    have hjm : j i = m := hext i m hσ
    exact Or.inl ⟨i, m, hσ, hjm ▸ hkj, by rw [repCol_def, hjm]⟩
  | none =>
    refine Or.inr ⟨i, j i, mem_unassignedFamilies_iff.mpr hσ, hkj, ?_, ?_, rfl⟩
    · rw [← card_eq_blockQuota_of_isCompatibleRepBasis hc (j i), partialBlockCount_def]
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨i, by simp, by simp [hσ]⟩
      · exact fun s hs ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ s, hext s (j i) (Finset.mem_filter.mp hs).2⟩
    · rw [← repCol_def]
      exact repCol_ne_zero_of_isRepBasis hc.isRepBasis i

/-- Necessity of the future-rank bound: if `σ` extends to a compatible basis of representatives,
then `tailRankProfile B k` is at most the dimension of the span of
`partialTailSet B σ k ∪ futureTailCandidates B σ k`. -/
theorem tailRankProfile_le_finrank_partialTailSet_union_futureTailCandidates
    {B : Fin n → Matrix (Fin d) (Fin d) L} {σ : Fin d → Option (Fin n)} {j : Fin d → Fin n}
    (hext : ExtendsPartial σ j) (hc : IsCompatibleRepBasis B j) (k : Fin n) :
    tailRankProfile B k ≤
      Module.finrank L
        (Submodule.span L (partialTailSet B σ k ∪ futureTailCandidates B σ k)) := by
  rw [tailRankProfile_eq_finrank_tailColSpace, ← hc.span_repTailSet k]
  exact Submodule.finrank_mono
    (Submodule.span_mono (repTailSet_subset_partialTailSet_union_futureTailCandidates hext hc k))

/-- When `σ` extends to a compatible basis, the span of
`partialTailSet B σ k ∪ futureTailCandidates B σ k` has dimension equal to `tailRankProfile B k`. -/
theorem finrank_span_partialTailSet_union_futureTailCandidates_eq
    {B : Fin n → Matrix (Fin d) (Fin d) L} {σ : Fin d → Option (Fin n)} {j : Fin d → Fin n}
    (hext : ExtendsPartial σ j) (hc : IsCompatibleRepBasis B j) (k : Fin n) :
    Module.finrank L
        (Submodule.span L (partialTailSet B σ k ∪ futureTailCandidates B σ k)) =
      tailRankProfile B k :=
  le_antisymm
    (finrank_span_partialTailSet_union_futureTailCandidates_le B σ k)
    (tailRankProfile_le_finrank_partialTailSet_union_futureTailCandidates hext hc k)

/-- When `σ` extends to a compatible basis, `partialTailSet B σ k ∪ futureTailCandidates B σ k`
spans the entire tail column space `tailColSpace B k.castSucc`. -/
theorem span_partialTailSet_union_futureTailCandidates_eq_tailColSpace
    {B : Fin n → Matrix (Fin d) (Fin d) L} {σ : Fin d → Option (Fin n)} {j : Fin d → Fin n}
    (hext : ExtendsPartial σ j) (hc : IsCompatibleRepBasis B j) (k : Fin n) :
    Submodule.span L (partialTailSet B σ k ∪ futureTailCandidates B σ k) =
      tailColSpace B k.castSucc :=
  Submodule.eq_of_le_of_finrank_eq
    (span_partialTailSet_union_futureTailCandidates_le_tailColSpace B σ k)
    ((finrank_span_partialTailSet_union_futureTailCandidates_eq hext hc k).trans
      (tailRankProfile_eq_finrank_tailColSpace B k))

/-- Future-rank pruning criterion: if at some level `k` the span of
`partialTailSet B σ k ∪ futureTailCandidates B σ k` has dimension strictly less than
`tailRankProfile B k`, then `σ` admits no compatible extension. -/
theorem not_exists_compatible_extension_of_finrank_lt {B : Fin n → Matrix (Fin d) (Fin d) L}
    {σ : Fin d → Option (Fin n)} {k : Fin n}
    (hlt :
      Module.finrank L
          (Submodule.span L (partialTailSet B σ k ∪ futureTailCandidates B σ k)) <
        tailRankProfile B k) :
    ¬ ∃ j : Fin d → Fin n, ExtendsPartial σ j ∧ IsCompatibleRepBasis B j := by
  rintro ⟨j, hext, hc⟩
  exact hlt.not_ge
    (tailRankProfile_le_finrank_partialTailSet_union_futureTailCandidates hext hc k)

end FutureRankPruning

/-! ### Future-feasibility procedure -/

section FutureFeasibility

variable {L : Type*} [Field L] {d n : ℕ} [NeZero n]

/-- Combined future-feasibility predicate checking both block-quota bounds `u_j(S) ≤ r_j` and
future-rank bounds `w_k ≤ dim Span(S_{≥ k} ∪ R_{≥ k}(S))` across trimmed levels `≥ trimLevel B`. -/
def IsFutureFeasible (B : Fin n → Matrix (Fin d) (Fin d) L) (σ : Fin d → Option (Fin n)) :
    Prop :=
  (∀ j : Fin n, trimLevel B ≤ j → partialBlockCount σ j ≤ blockQuota B j) ∧
    ∀ k : Fin n, trimLevel B ≤ k →
      tailRankProfile B k ≤
        Module.finrank L
          (Submodule.span L (partialTailSet B σ k ∪ futureTailCandidates B σ k))

theorem isFutureFeasible_def (B : Fin n → Matrix (Fin d) (Fin d) L)
    (σ : Fin d → Option (Fin n)) :
    IsFutureFeasible B σ =
      ((∀ j : Fin n, trimLevel B ≤ j → partialBlockCount σ j ≤ blockQuota B j) ∧
        ∀ k : Fin n, trimLevel B ≤ k →
          tailRankProfile B k ≤
            Module.finrank L
              (Submodule.span L (partialTailSet B σ k ∪ futureTailCandidates B σ k))) := rfl

@[simp, grind =]
theorem isFutureFeasible_iff {B : Fin n → Matrix (Fin d) (Fin d) L}
    {σ : Fin d → Option (Fin n)} :
    IsFutureFeasible B σ ↔
      (∀ j : Fin n, trimLevel B ≤ j → partialBlockCount σ j ≤ blockQuota B j) ∧
        ∀ k : Fin n, trimLevel B ≤ k →
          tailRankProfile B k ≤
            Module.finrank L
              (Submodule.span L (partialTailSet B σ k ∪ futureTailCandidates B σ k)) := Iff.rfl

/-- Every partial selection extendable to a compatible basis satisfies `Matrix.IsFutureFeasible`. -/
theorem isFutureFeasible_of_extends_isCompatibleRepBasis {B : Fin n → Matrix (Fin d) (Fin d) L}
    {σ : Fin d → Option (Fin n)} {j : Fin d → Fin n} (hext : ExtendsPartial σ j)
    (hc : IsCompatibleRepBasis B j) :
    IsFutureFeasible B σ :=
  ⟨fun m _ ↦ partialBlockCount_le_blockQuota_of_extends hext hc m,
    fun k _ ↦ tailRankProfile_le_finrank_partialTailSet_union_futureTailCandidates hext hc k⟩

/-- Soundness of pruning by `Matrix.IsFutureFeasible`: if `¬ IsFutureFeasible B σ`, then no
compatible basis of representatives extends `σ`. -/
theorem not_exists_compatible_extension_of_not_isFutureFeasible
    {B : Fin n → Matrix (Fin d) (Fin d) L} {σ : Fin d → Option (Fin n)}
    (h : ¬ IsFutureFeasible B σ) :
    ¬ ∃ j : Fin d → Fin n, ExtendsPartial σ j ∧ IsCompatibleRepBasis B j := by
  rintro ⟨j, hext, hc⟩
  exact h (isFutureFeasible_of_extends_isCompatibleRepBasis hext hc)

/-- When `σ` assigns entries only to blocks `≥ trimLevel B`, testing trimmed levels in
`Matrix.IsFutureFeasible B σ` is equivalent to testing all levels in `Fin n`. -/
theorem isFutureFeasible_iff_forall_blocks {B : Fin n → Matrix (Fin d) (Fin d) L}
    {σ : Fin d → Option (Fin n)} (hσ : ∀ (i : Fin d) (m : Fin n), σ i = some m → trimLevel B ≤ m) :
    IsFutureFeasible B σ ↔
      (∀ j : Fin n, partialBlockCount σ j ≤ blockQuota B j) ∧
        ∀ k : Fin n,
          tailRankProfile B k ≤
            Module.finrank L
              (Submodule.span L (partialTailSet B σ k ∪ futureTailCandidates B σ k)) := by
  rw [isFutureFeasible_iff]
  refine ⟨fun ⟨hq, hr⟩ ↦ ⟨fun j ↦ ?_, fun k ↦ ?_⟩, fun ⟨hq, hr⟩ ↦ ⟨fun j _ ↦ hq j, fun k _ ↦ hr k⟩⟩
  · by_cases hj : trimLevel B ≤ j
    · exact hq j hj
    · have hzero : partialBlockCount σ j = 0 := by
        rw [partialBlockCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        exact fun i _ hi ↦ hj (hσ i j hi)
      rw [hzero]; exact Nat.zero_le _
  · by_cases hk : trimLevel B ≤ k
    · exact hr k hk
    · have hle : k ≤ trimLevel B := le_of_not_ge hk
      have hprof : tailRankProfile B k = tailRankProfile B (trimLevel B) := by
        rw [le_trimLevel_iff_tailRankProfile_eq_rank.mp hle, tailRankProfile_trimLevel]
      have hsub :
          partialTailSet B σ (trimLevel B) ∪ futureTailCandidates B σ (trimLevel B) ⊆
            partialTailSet B σ k ∪ futureTailCandidates B σ k := by
        rintro v (⟨i, m, hi, hm, rfl⟩ | ⟨i, m, hi, hm, hlt, hne, rfl⟩)
        · exact Or.inl ⟨i, m, hi, hle.trans hm, rfl⟩
        · exact Or.inr ⟨i, m, hi, hle.trans hm, hlt, hne, rfl⟩
      rw [hprof]
      exact (hr (trimLevel B) le_rfl).trans (Submodule.finrank_mono (Submodule.span_mono hsub))

end FutureFeasibility

/-! ### Residual capacity and Hall matching condition -/

section ResidualCapacity

variable {L : Type*} [Field L] {d n : ℕ}

/-- Remaining block quota $q_m(S) = r_m - u_m(S)$ at block `m : Fin n` under `σ`. -/
noncomputable def residualBlockQuota (B : Fin n → Matrix (Fin d) (Fin d) L)
    (σ : Fin d → Option (Fin n)) (m : Fin n) : ℕ :=
  blockQuota B m - partialBlockCount σ m

theorem residualBlockQuota_def (B : Fin n → Matrix (Fin d) (Fin d) L)
    (σ : Fin d → Option (Fin n)) (m : Fin n) :
    residualBlockQuota B σ m = blockQuota B m - partialBlockCount σ m := rfl

/-- Non-truncated addition law $u_m(S) + q_m(S) = r_m$ whenever
`partialBlockCount σ m ≤ blockQuota B m`. -/
theorem partialBlockCount_add_residualBlockQuota {B : Fin n → Matrix (Fin d) (Fin d) L}
    {σ : Fin d → Option (Fin n)} {m : Fin n} (h : partialBlockCount σ m ≤ blockQuota B m) :
    partialBlockCount σ m + residualBlockQuota B σ m = blockQuota B m :=
  Nat.add_sub_of_le h

/-- Every block strictly preceding `Matrix.trimLevel B` has zero residual block quota. -/
theorem residualBlockQuota_eq_zero_of_lt_trimLevel [NeZero n]
    {B : Fin n → Matrix (Fin d) (Fin d) L} (σ : Fin d → Option (Fin n)) {m : Fin n}
    (hm : m < trimLevel B) :
    residualBlockQuota B σ m = 0 := by
  rw [residualBlockQuota_def, blockQuota_eq_zero_of_lt_trimLevel hm, Nat.zero_sub]

/-- When `(blockConcat B).rank = d` and no block exceeds its quota, the residual quotas sum to
`(unassignedFamilies σ).card`. -/
theorem sum_residualBlockQuota_eq_card_unassignedFamilies {B : Fin n → Matrix (Fin d) (Fin d) L}
    {σ : Fin d → Option (Fin n)} (hrank : (blockConcat B).rank = d)
    (hu : ∀ m : Fin n, partialBlockCount σ m ≤ blockQuota B m) :
    (∑ m : Fin n, residualBlockQuota B σ m) = (unassignedFamilies σ).card := by
  apply Nat.add_left_cancel (n := ∑ m : Fin n, partialBlockCount σ m)
  rw [← Finset.sum_add_distrib,
    Finset.sum_congr rfl fun m _ ↦ partialBlockCount_add_residualBlockQuota (hu m),
    sum_blockQuota_eq_dim_of_rank_eq hrank, sum_partialBlockCount_add_card_unassignedFamilies]

/-- Residual-capacity neighborhood $\Gamma_S(J)$ of unassigned families possessing an individually
admissible nonzero candidate in some block `m ∈ J` with remaining quota. -/
noncomputable def residualNeighbors (B : Fin n → Matrix (Fin d) (Fin d) L)
    (σ : Fin d → Option (Fin n)) (J : Finset (Fin n)) : Finset (Fin d) :=
  { i : Fin d | i ∈ unassignedFamilies σ ∧
    ∃ m ∈ J, partialBlockCount σ m < blockQuota B m ∧ (B m).col i ≠ 0 }.toFinite.toFinset

theorem residualNeighbors_def (B : Fin n → Matrix (Fin d) (Fin d) L)
    (σ : Fin d → Option (Fin n)) (J : Finset (Fin n)) :
    residualNeighbors B σ J =
      { i : Fin d | i ∈ unassignedFamilies σ ∧
        ∃ m ∈ J, partialBlockCount σ m < blockQuota B m ∧ (B m).col i ≠ 0 }.toFinite.toFinset := rfl

@[simp, grind =]
theorem mem_residualNeighbors_iff {B : Fin n → Matrix (Fin d) (Fin d) L}
    {σ : Fin d → Option (Fin n)} {J : Finset (Fin n)} {i : Fin d} :
    i ∈ residualNeighbors B σ J ↔
      i ∈ unassignedFamilies σ ∧
        ∃ m ∈ J, partialBlockCount σ m < blockQuota B m ∧ (B m).col i ≠ 0 := by
  simp [residualNeighbors_def]

/-- Static candidate-list neighborhood of unassigned families possessing a nonzero column in some
block `m ∈ J`. -/
noncomputable def candidateNeighbors (B : Fin n → Matrix (Fin d) (Fin d) L)
    (σ : Fin d → Option (Fin n)) (J : Finset (Fin n)) : Finset (Fin d) :=
  { i : Fin d | i ∈ unassignedFamilies σ ∧ ∃ m ∈ J, (B m).col i ≠ 0 }.toFinite.toFinset

theorem candidateNeighbors_def (B : Fin n → Matrix (Fin d) (Fin d) L)
    (σ : Fin d → Option (Fin n)) (J : Finset (Fin n)) :
    candidateNeighbors B σ J =
      { i : Fin d | i ∈ unassignedFamilies σ ∧ ∃ m ∈ J, (B m).col i ≠ 0 }.toFinite.toFinset := rfl

@[simp, grind =]
theorem mem_candidateNeighbors_iff {B : Fin n → Matrix (Fin d) (Fin d) L}
    {σ : Fin d → Option (Fin n)} {J : Finset (Fin n)} {i : Fin d} :
    i ∈ candidateNeighbors B σ J ↔ i ∈ unassignedFamilies σ ∧ ∃ m ∈ J, (B m).col i ≠ 0 := by
  simp [candidateNeighbors_def]

/-- Hall-type residual-capacity necessity: if `σ` extends to a compatible basis of representatives,
then `∑ m ∈ J, residualBlockQuota B σ m ≤ (residualNeighbors B σ J).card` for every `J`. -/
theorem sum_residualBlockQuota_le_card_residualNeighbors
    {B : Fin n → Matrix (Fin d) (Fin d) L} {σ : Fin d → Option (Fin n)} {j : Fin d → Fin n}
    (hext : ExtendsPartial σ j) (hc : IsCompatibleRepBasis B j) (J : Finset (Fin n)) :
    (∑ m ∈ J, residualBlockQuota B σ m) ≤ (residualNeighbors B σ J).card := by
  let U : Fin n → Finset (Fin d) := fun m ↦ (unassignedFamilies σ).filter fun i ↦ j i = m
  have hcardU : ∀ m : Fin n, (U m).card = residualBlockQuota B σ m := by
    intro m
    have hpart :
        (Finset.univ.filter fun i : Fin d ↦ j i = m) =
          (Finset.univ.filter fun i : Fin d ↦ σ i = some m) ∪ U m := by
      ext i
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        mem_unassignedFamilies_iff]
      refine ⟨fun hjm ↦ ?_, fun h ↦ h.elim (hext i m) And.right⟩
      cases hσ : σ i with
      | none => exact Or.inr ⟨rfl, hjm⟩
      | some m' => exact Or.inl (congrArg some ((hext i m' hσ).symm.trans hjm))
    have hdisj : Disjoint (Finset.univ.filter fun i : Fin d ↦ σ i = some m) (U m) := by
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      simp only [U, Finset.mem_filter, mem_unassignedFamilies_iff] at hi₁ hi₂
      rw [hi₂.1] at hi₁; cases hi₁.2
    have hadd : partialBlockCount σ m + (U m).card = blockQuota B m := by
      rw [← card_eq_blockQuota_of_isCompatibleRepBasis hc m, hpart,
        Finset.card_union_of_disjoint hdisj, partialBlockCount_def]
    rw [residualBlockQuota_def]; omega
  have hdisjJ : (J : Set (Fin n)).PairwiseDisjoint U := by
    intro m₁ _ m₂ _ hne
    change Disjoint (U m₁) (U m₂)
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    simp only [U, Finset.mem_filter] at hi₁ hi₂
    exact hne (hi₁.2.symm.trans hi₂.2)
  have hsub : J.biUnion U ⊆ residualNeighbors B σ J := by
    intro i hi
    rcases Finset.mem_biUnion.mp hi with ⟨m, hmJ, hiU⟩
    simp only [U, Finset.mem_filter] at hiU
    refine mem_residualNeighbors_iff.mpr ⟨hiU.1, m, hmJ, ?_, ?_⟩
    · have hpos : 0 < (U m).card := Finset.card_pos.mpr ⟨i, by simp [U, hiU.1, hiU.2]⟩
      rw [hcardU m, residualBlockQuota_def] at hpos; omega
    · rw [← hiU.2, ← repCol_def]
      exact repCol_ne_zero_of_isRepBasis hc.isRepBasis i
  calc ∑ m ∈ J, residualBlockQuota B σ m
      = ∑ m ∈ J, (U m).card := Finset.sum_congr rfl fun m _ ↦ (hcardU m).symm
    _ = (J.biUnion U).card := (Finset.card_biUnion hdisjJ).symm
    _ ≤ (residualNeighbors B σ J).card := Finset.card_le_card hsub

/-- Trimmed-tail specialization of `Matrix.sum_residualBlockQuota_le_card_residualNeighbors` across
all subsets `J ⊆ Finset.Ici (trimLevel B)`. -/
theorem forall_Ici_sum_residualBlockQuota_le_card_residualNeighbors [NeZero n]
    {B : Fin n → Matrix (Fin d) (Fin d) L} {σ : Fin d → Option (Fin n)} {j : Fin d → Fin n}
    (hext : ExtendsPartial σ j) (hc : IsCompatibleRepBasis B j) :
    ∀ J ⊆ Finset.Ici (trimLevel B),
      (∑ m ∈ J, residualBlockQuota B σ m) ≤ (residualNeighbors B σ J).card :=
  fun J _ ↦ sum_residualBlockQuota_le_card_residualNeighbors hext hc J

/-- Residual-capacity pruning criterion: if `(residualNeighbors B σ J).card <
∑ m ∈ J, residualBlockQuota B σ m`, then `σ` admits no compatible extension. -/
theorem not_exists_compatible_extension_of_card_residualNeighbors_lt
    {B : Fin n → Matrix (Fin d) (Fin d) L} {σ : Fin d → Option (Fin n)} {J : Finset (Fin n)}
    (hlt : (residualNeighbors B σ J).card < ∑ m ∈ J, residualBlockQuota B σ m) :
    ¬ ∃ j : Fin d → Fin n, ExtendsPartial σ j ∧ IsCompatibleRepBasis B j := by
  rintro ⟨j, hext, hc⟩
  exact hlt.not_ge (sum_residualBlockQuota_le_card_residualNeighbors hext hc J)

/-- Over all `J ⊆ Finset.Ici (trimLevel B)`, the Hall residual-capacity condition with
`residualNeighbors` is equivalent to that with `candidateNeighbors`. -/
theorem hall_residual_capacity_iff_candidateNeighbors [NeZero n]
    (B : Fin n → Matrix (Fin d) (Fin d) L) (σ : Fin d → Option (Fin n)) :
    (∀ J ⊆ Finset.Ici (trimLevel B),
        (∑ m ∈ J, residualBlockQuota B σ m) ≤ (residualNeighbors B σ J).card) ↔
      (∀ J ⊆ Finset.Ici (trimLevel B),
        (∑ m ∈ J, residualBlockQuota B σ m) ≤ (candidateNeighbors B σ J).card) := by
  constructor
  · intro h J hJ
    refine (h J hJ).trans (Finset.card_le_card fun i hi ↦ ?_)
    rcases mem_residualNeighbors_iff.mp hi with ⟨hiu, m, hmJ, _, hcol⟩
    exact mem_candidateNeighbors_iff.mpr ⟨hiu, m, hmJ, hcol⟩
  · intro h J hJ
    classical
    let Jpos : Finset (Fin n) := J.filter fun m ↦ partialBlockCount σ m < blockQuota B m
    have hsum : (∑ m ∈ J, residualBlockQuota B σ m) = ∑ m ∈ Jpos, residualBlockQuota B σ m := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ J)
      intro m hmJ hmnot
      simp only [Finset.mem_filter, hmJ, true_and, not_lt] at hmnot
      exact Nat.sub_eq_zero_of_le hmnot
    have hneigh : candidateNeighbors B σ Jpos = residualNeighbors B σ J := by
      ext i; simp [Jpos, and_assoc]
    rw [hsum, ← hneigh]
    exact h Jpos ((Finset.filter_subset _ J).trans hJ)

/-- Bipartite Hall matching characterization of residual capacity: the residual-capacity
inequalities hold across all `J ⊆ Finset.Ici (trimLevel B)` if and only if there exists an
injective assignment from the `∑ m, residualBlockQuota B σ m` remaining block slots into
`unassignedFamilies σ` using nonzero columns from trimmed blocks `≥ trimLevel B`. -/
theorem hall_residual_capacity_iff_exists_matching [NeZero n]
    (B : Fin n → Matrix (Fin d) (Fin d) L) (σ : Fin d → Option (Fin n)) :
    (∀ J ⊆ Finset.Ici (trimLevel B),
        (∑ m ∈ J, residualBlockQuota B σ m) ≤ (residualNeighbors B σ J).card) ↔
      ∃ f : (Σ m : Fin n, Fin (residualBlockQuota B σ m)) → Fin d,
        Function.Injective f ∧
          ∀ x, f x ∈ unassignedFamilies σ ∧ trimLevel B ≤ x.1 ∧ (B x.1).col (f x) ≠ 0 := by
  let t : (Σ m : Fin n, Fin (residualBlockQuota B σ m)) → Finset (Fin d) :=
    fun x ↦ residualNeighbors B σ {x.1}
  have hmem_t :
      ∀ (x : Σ m : Fin n, Fin (residualBlockQuota B σ m)) (i : Fin d),
        i ∈ t x ↔ i ∈ unassignedFamilies σ ∧ trimLevel B ≤ x.1 ∧ (B x.1).col i ≠ 0 := by
    intro x i
    have hpos : 0 < residualBlockQuota B σ x.1 := x.2.pos
    have hlt : partialBlockCount σ x.1 < blockQuota B x.1 := by
      rw [residualBlockQuota_def] at hpos; omega
    have htrim : trimLevel B ≤ x.1 := by
      by_contra hnot
      have hzero := residualBlockQuota_eq_zero_of_lt_trimLevel σ (lt_of_not_ge hnot)
      omega
    simp [t, hlt, htrim]
  have hhall :
      (∀ s : Finset (Σ m : Fin n, Fin (residualBlockQuota B σ m)),
          s.card ≤ (s.biUnion t).card) ↔
        ∃ f : (Σ m : Fin n, Fin (residualBlockQuota B σ m)) → Fin d,
          Function.Injective f ∧
            ∀ x, f x ∈ unassignedFamilies σ ∧ trimLevel B ≤ x.1 ∧ (B x.1).col (f x) ≠ 0 := by
    rw [Finset.all_card_le_biUnion_card_iff_existsInjective' t]
    simp_rw [hmem_t]
  rw [← hhall]
  constructor
  · intro h s
    let J : Finset (Fin n) := s.image Sigma.fst
    have hJ : J ⊆ Finset.Ici (trimLevel B) := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨x, _, rfl⟩
      rw [Finset.mem_Ici]
      by_contra hnot
      have hzero := residualBlockQuota_eq_zero_of_lt_trimLevel σ (lt_of_not_ge hnot)
      exact Nat.lt_irrefl 0 (hzero ▸ x.2.pos)
    have hs_sub :
        s ⊆ J.sigma (fun m ↦ (Finset.univ : Finset (Fin (residualBlockQuota B σ m)))) :=
      fun x hx ↦ Finset.mem_sigma.mpr ⟨Finset.mem_image_of_mem Sigma.fst hx, Finset.mem_univ x.2⟩
    have hcard_s : s.card ≤ ∑ m ∈ J, residualBlockQuota B σ m := by
      calc s.card
          ≤ (J.sigma (fun m ↦ (Finset.univ : Finset (Fin (residualBlockQuota B σ m))))).card :=
            Finset.card_le_card hs_sub
        _ = ∑ m ∈ J, residualBlockQuota B σ m := by simp
    have hneigh_sub : residualNeighbors B σ J ⊆ s.biUnion t := by
      intro i hi
      rcases mem_residualNeighbors_iff.mp hi with ⟨hiu, m, hmJ, hlt, hcol⟩
      rcases Finset.mem_image.mp hmJ with ⟨x, hxs, rfl⟩
      exact Finset.mem_biUnion.mpr ⟨x, hxs, by simp [t, hiu, hlt, hcol]⟩
    exact hcard_s.trans ((h J hJ).trans (Finset.card_le_card hneigh_sub))
  · intro h J _
    let s : Finset (Σ m : Fin n, Fin (residualBlockQuota B σ m)) := J.sigma fun _ ↦ Finset.univ
    have hbi_sub : s.biUnion t ⊆ residualNeighbors B σ J := by
      intro i hi
      rcases Finset.mem_biUnion.mp hi with ⟨x, hxs, hix⟩
      simp only [t, mem_residualNeighbors_iff, Finset.mem_singleton, exists_eq_left] at hix ⊢
      exact ⟨hix.1, x.1, (Finset.mem_sigma.mp hxs).1, hix.2⟩
    calc ∑ m ∈ J, residualBlockQuota B σ m
        = s.card := by simp [s]
      _ ≤ (s.biUnion t).card := h s
      _ ≤ (residualNeighbors B σ J).card := Finset.card_le_card hbi_sub

end ResidualCapacity

/-! ### Four-dimensional future-rank pruning example -/

section FuturePruneExample

private lemma finrank_span_image_basis (L : Type*) [Field L] {d : ℕ} (I : Finset (Fin d)) :
    Module.finrank L (Submodule.span L (⇑(Pi.basisFun L (Fin d)) '' (I : Set (Fin d)))) =
      I.card := by
  have hli : LinearIndependent L (fun x : I ↦ Pi.basisFun L (Fin d) x.1) :=
    (Pi.basisFun L (Fin d)).linearIndependent.comp Subtype.val Subtype.val_injective
  have hset : (⇑(Pi.basisFun L (Fin d)) '' (I : Set (Fin d))) =
      Set.range (fun x : I ↦ Pi.basisFun L (Fin d) x.1) := by ext v; simp
  rw [hset, finrank_span_eq_card hli, Fintype.card_coe]

/-- Four-dimensional three-block matrix sequence
$B_1 = [0, 0, e_4, 0]$, $B_2 = [e_3, 0, e_1 + e_2, e_2]$, $B_3 = [e_1, e_2, 0, 0]$ over `L`. -/
def exFuturePruneBlocks (L : Type*) [Field L] : Fin 3 → Matrix (Fin 4) (Fin 4) L :=
  ![Matrix.of ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 1, 0]],
    Matrix.of ![![0, 0, 1, 0], ![0, 0, 1, 1], ![1, 0, 0, 0], ![0, 0, 0, 0]],
    Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]]

theorem exFuturePruneBlocks_def (L : Type*) [Field L] :
    exFuturePruneBlocks L =
      ![Matrix.of ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 1, 0]],
        Matrix.of ![![0, 0, 1, 0], ![0, 0, 1, 1], ![1, 0, 0, 0], ![0, 0, 0, 0]],
        Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]] := rfl

/-- Partial selection $S = \{b_3^1, b_3^2\} = \{e_1, e_2\}$ assigning families `0, 1` to block `2`
and leaving families `2, 3` unassigned. -/
def exFuturePrunePartial : Fin 4 → Option (Fin 3) :=
  ![some 2, some 2, none, none]

theorem exFuturePrunePartial_def : exFuturePrunePartial = ![some 2, some 2, none, none] := rfl

@[simp, grind =]
theorem exFuturePrunePartial_apply (i : Fin 4) :
    exFuturePrunePartial i = (![some 2, some 2, none, none] : Fin 4 → Option (Fin 3)) i := rfl

private lemma col_exFuturePruneBlocks (L : Type*) [Field L] :
    (exFuturePruneBlocks L 0).col 2 = Pi.basisFun L (Fin 4) 3 ∧
    (exFuturePruneBlocks L 1).col 0 = Pi.basisFun L (Fin 4) 2 ∧
    (exFuturePruneBlocks L 1).col 1 = 0 ∧
    (exFuturePruneBlocks L 1).col 2 = Pi.basisFun L (Fin 4) 0 + Pi.basisFun L (Fin 4) 1 ∧
    (exFuturePruneBlocks L 1).col 3 = Pi.basisFun L (Fin 4) 1 ∧
    (exFuturePruneBlocks L 2).col 0 = Pi.basisFun L (Fin 4) 0 ∧
    (exFuturePruneBlocks L 2).col 1 = Pi.basisFun L (Fin 4) 1 ∧
    (exFuturePruneBlocks L 2).col 2 = 0 ∧
    (exFuturePruneBlocks L 2).col 3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext r; fin_cases r <;> simp [exFuturePruneBlocks_def, Pi.basisFun_apply])

/-- Tail rank profile $(w_1, w_2, w_3) = (4, 3, 2)$ of `Matrix.exFuturePruneBlocks L`. -/
@[simp, grind =]
theorem tailRankProfile_exFuturePruneBlocks (L : Type*) [Field L] :
    tailRankProfile (exFuturePruneBlocks L) = ![4, 3, 2] := by
  rcases col_exFuturePruneBlocks L with ⟨hc02, hc10, hc11, hc12, hc13, hc20, hc21, hc22, hc23⟩
  ext k; fin_cases k
  · change tailRankProfile (exFuturePruneBlocks L) 0 = 4
    apply le_antisymm (tailRankProfile_le_dim _ 0)
    rw [tailRankProfile_eq_finrank_tailColSpace]
    have hle :
        Submodule.span L (⇑(Pi.basisFun L (Fin 4)) '' ((Finset.univ : Finset (Fin 4)) : Set _)) ≤
          tailColSpace (exFuturePruneBlocks L) 0 := by
      rw [Submodule.span_le]
      rintro v ⟨i, _, rfl⟩; fin_cases i
      · exact hc20 ▸ col_mem_tailColSpace
          (B := exFuturePruneBlocks L) (k := 0) (j := 2) (i := 0) (by decide)
      · exact hc21 ▸ col_mem_tailColSpace
          (B := exFuturePruneBlocks L) (k := 0) (j := 2) (i := 1) (by decide)
      · exact hc10 ▸ col_mem_tailColSpace
          (B := exFuturePruneBlocks L) (k := 0) (j := 1) (i := 0) (by decide)
      · exact hc02 ▸ col_mem_tailColSpace
          (B := exFuturePruneBlocks L) (k := 0) (j := 0) (i := 2) (by decide)
    calc 4 = (Finset.univ : Finset (Fin 4)).card := rfl
      _ = Module.finrank L (Submodule.span L
            (⇑(Pi.basisFun L (Fin 4)) '' ((Finset.univ : Finset (Fin 4)) : Set _))) :=
          (finrank_span_image_basis L Finset.univ).symm
      _ ≤ Module.finrank L (tailColSpace (exFuturePruneBlocks L) 0) :=
          Submodule.finrank_mono hle
  · change tailRankProfile (exFuturePruneBlocks L) 1 = 3
    rw [tailRankProfile_eq_finrank_tailColSpace]
    set S := Submodule.span L
      (⇑(Pi.basisFun L (Fin 4)) '' (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)))
    have hmem : ∀ i ∈ ({0, 1, 2} : Finset (Fin 4)), Pi.basisFun L (Fin 4) i ∈ S :=
      fun i hi ↦ Submodule.subset_span ⟨i, hi, rfl⟩
    have heq : tailColSpace (exFuturePruneBlocks L) 1 = S := by
      apply le_antisymm
      · rw [tailColSpace_def, Submodule.span_le]
        rintro v ⟨j, i, hj, rfl⟩; fin_cases j
        · simp at hj
        · fin_cases i
          · exact hc10.symm ▸ hmem 2 (by decide)
          · exact hc11.symm ▸ S.zero_mem
          · exact hc12.symm ▸ S.add_mem (hmem 0 (by decide)) (hmem 1 (by decide))
          · exact hc13.symm ▸ hmem 1 (by decide)
        · fin_cases i
          · exact hc20.symm ▸ hmem 0 (by decide)
          · exact hc21.symm ▸ hmem 1 (by decide)
          · exact hc22.symm ▸ S.zero_mem
          · exact hc23.symm ▸ S.zero_mem
      · rw [Submodule.span_le]
        rintro v ⟨i, hi, rfl⟩; fin_cases i
        · exact hc20 ▸ col_mem_tailColSpace
            (B := exFuturePruneBlocks L) (k := 1) (j := 2) (i := 0) (by decide)
        · exact hc21 ▸ col_mem_tailColSpace
            (B := exFuturePruneBlocks L) (k := 1) (j := 2) (i := 1) (by decide)
        · exact hc10 ▸ col_mem_tailColSpace
            (B := exFuturePruneBlocks L) (k := 1) (j := 1) (i := 0) (by decide)
        · simp at hi
    change Module.finrank L (tailColSpace (exFuturePruneBlocks L) 1) = 3
    rw [heq, finrank_span_image_basis]; decide
  · change tailRankProfile (exFuturePruneBlocks L) 2 = 2
    rw [tailRankProfile_eq_finrank_tailColSpace]
    set S := Submodule.span L
      (⇑(Pi.basisFun L (Fin 4)) '' (({0, 1} : Finset (Fin 4)) : Set (Fin 4)))
    have hmem : ∀ i ∈ ({0, 1} : Finset (Fin 4)), Pi.basisFun L (Fin 4) i ∈ S :=
      fun i hi ↦ Submodule.subset_span ⟨i, hi, rfl⟩
    have heq : tailColSpace (exFuturePruneBlocks L) 2 = S := by
      apply le_antisymm
      · rw [tailColSpace_def, Submodule.span_le]
        rintro v ⟨j, i, hj, rfl⟩; fin_cases j
        · simp at hj
        · simp at hj
        · fin_cases i
          · exact hc20.symm ▸ hmem 0 (by decide)
          · exact hc21.symm ▸ hmem 1 (by decide)
          · exact hc22.symm ▸ S.zero_mem
          · exact hc23.symm ▸ S.zero_mem
      · rw [Submodule.span_le]
        rintro v ⟨i, hi, rfl⟩; fin_cases i
        · exact hc20 ▸ col_mem_tailColSpace
            (B := exFuturePruneBlocks L) (k := 2) (j := 2) (i := 0) (by decide)
        · exact hc21 ▸ col_mem_tailColSpace
            (B := exFuturePruneBlocks L) (k := 2) (j := 2) (i := 1) (by decide)
        · simp at hi
        · simp at hi
    change Module.finrank L (tailColSpace (exFuturePruneBlocks L) 2) = 2
    rw [heq, finrank_span_image_basis]; decide

/-- Intrinsic block quotas $(r_1, r_2, r_3) = (1, 1, 2)$ of `Matrix.exFuturePruneBlocks L`. -/
@[simp, grind =]
theorem blockQuota_exFuturePruneBlocks (L : Type*) [Field L] :
    blockQuota (exFuturePruneBlocks L) = ![1, 1, 2] := by
  ext k; rw [blockQuota_def]; fin_cases k
  · have hs0 : (0 : Fin 3).succ = (1 : Fin 3).castSucc := rfl
    change tailRankExt (exFuturePruneBlocks L) (0 : Fin 3).castSucc -
      tailRankExt (exFuturePruneBlocks L) (0 : Fin 3).succ = 1
    rw [hs0, tailRankExt_castSucc, tailRankExt_castSucc, tailRankProfile_exFuturePruneBlocks]; simp
  · have hs1 : (1 : Fin 3).succ = (2 : Fin 3).castSucc := rfl
    change tailRankExt (exFuturePruneBlocks L) (1 : Fin 3).castSucc -
      tailRankExt (exFuturePruneBlocks L) (1 : Fin 3).succ = 1
    rw [hs1, tailRankExt_castSucc, tailRankExt_castSucc, tailRankProfile_exFuturePruneBlocks]; simp
  · change tailRankExt (exFuturePruneBlocks L) (Fin.last 2).castSucc -
      tailRankExt (exFuturePruneBlocks L) (Fin.last 2).succ = 2
    rw [Fin.succ_last, tailRankExt_last, tailRankExt_castSucc, tailRankProfile_exFuturePruneBlocks]
    simp

/-- At level `1 : Fin 3` (1-based $k = 2$), the span of
`partialTailSet (exFuturePruneBlocks L) exFuturePrunePartial 1 ∪
futureTailCandidates (exFuturePruneBlocks L) exFuturePrunePartial 1` has dimension `2`. -/
theorem finrank_futurePrune_exFuturePruneBlocks (L : Type*) [Field L] :
    Module.finrank L
      (Submodule.span L
        (partialTailSet (exFuturePruneBlocks L) exFuturePrunePartial 1 ∪
          futureTailCandidates (exFuturePruneBlocks L) exFuturePrunePartial 1)) = 2 := by
  rcases col_exFuturePruneBlocks L with ⟨_, _, _, hc12, hc13, hc20, hc21, _, _⟩
  set S := Submodule.span L
    (⇑(Pi.basisFun L (Fin 4)) '' (({0, 1} : Finset (Fin 4)) : Set (Fin 4)))
  have he0 : Pi.basisFun L (Fin 4) 0 ∈ S := Submodule.subset_span ⟨0, by decide, rfl⟩
  have he1 : Pi.basisFun L (Fin 4) 1 ∈ S := Submodule.subset_span ⟨1, by decide, rfl⟩
  have hspan :
      Submodule.span L
        (partialTailSet (exFuturePruneBlocks L) exFuturePrunePartial 1 ∪
          futureTailCandidates (exFuturePruneBlocks L) exFuturePrunePartial 1) = S := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro v (⟨i, m, hσ, _, rfl⟩ | ⟨i, m, hi, hkm, hlt, _, rfl⟩)
      · fin_cases i
        · exact (Option.some.inj hσ.symm) ▸ hc20.symm ▸ he0
        · exact (Option.some.inj hσ.symm) ▸ hc21.symm ▸ he1
        · simp at hσ
        · simp at hσ
      · rw [blockQuota_exFuturePruneBlocks] at hlt
        fin_cases m
        · simp at hkm
        · rw [mem_unassignedFamilies_iff] at hi
          fin_cases i
          · simp at hi
          · simp at hi
          · exact hc12.symm ▸ S.add_mem he0 he1
          · exact hc13.symm ▸ he1
        · have hu2 : partialBlockCount exFuturePrunePartial 2 = 2 := by decide
          exact (Nat.lt_irrefl 2 (hu2 ▸ hlt)).elim
    · rw [Submodule.span_le]
      rintro v ⟨i, hi, rfl⟩; fin_cases i
      · exact Submodule.subset_span (Or.inl ⟨0, 2, rfl, by decide, hc20⟩)
      · exact Submodule.subset_span (Or.inl ⟨1, 2, rfl, by decide, hc21⟩)
      · simp at hi
      · simp at hi
  rw [hspan, finrank_span_image_basis]; decide

/-- `Matrix.exFuturePrunePartial` fails `Matrix.IsFutureFeasible` for
`Matrix.exFuturePruneBlocks L`. -/
theorem not_isFutureFeasible_exFuturePruneBlocks (L : Type*) [Field L] :
    ¬ IsFutureFeasible (exFuturePruneBlocks L) exFuturePrunePartial := by
  intro h
  have htrim : trimLevel (exFuturePruneBlocks L) = 0 := by
    apply le_antisymm _ (Fin.zero_le _)
    by_contra hgt
    have hge : (1 : Fin 3) ≤ trimLevel (exFuturePruneBlocks L) :=
      Nat.succ_le_of_lt (lt_of_not_ge hgt)
    have hprof := le_trimLevel_iff_tailRankProfile_eq_rank.mp hge
    rw [← tailRankProfile_zero, tailRankProfile_exFuturePruneBlocks] at hprof
    simp at hprof
  have hle := h.2 1 (htrim ▸ Fin.zero_le _)
  rw [tailRankProfile_exFuturePruneBlocks, finrank_futurePrune_exFuturePruneBlocks] at hle
  simp at hle

/-- No compatible basis of representatives for `Matrix.exFuturePruneBlocks L` extends
`Matrix.exFuturePrunePartial`. -/
theorem not_exists_compatible_extension_exFuturePruneBlocks (L : Type*) [Field L] :
    ¬ ∃ j : Fin 4 → Fin 3,
      ExtendsPartial exFuturePrunePartial j ∧ IsCompatibleRepBasis (exFuturePruneBlocks L) j :=
  not_exists_compatible_extension_of_not_isFutureFeasible
    (not_isFutureFeasible_exFuturePruneBlocks L)

end FuturePruneExample

/-! ### Non-sufficiency witness for future-rank and residual-capacity pruning -/

section SharpnessWitness

/-- Three-dimensional two-block sequence $B_1 = [e_1, 0, 0]$, $B_2 = [e_2, e_3, e_3]$ over `L`,
witnessing that future-rank feasibility and Hall residual capacity are not sufficient for
extendability to a compatible basis. -/
def remFutureRankInsufficientBlocks (L : Type*) [Field L] : Fin 2 → Matrix (Fin 3) (Fin 3) L :=
  ![Matrix.of ![![1, 0, 0], ![0, 0, 0], ![0, 0, 0]],
    Matrix.of ![![0, 0, 0], ![1, 0, 0], ![0, 1, 1]]]

theorem remFutureRankInsufficientBlocks_def (L : Type*) [Field L] :
    remFutureRankInsufficientBlocks L =
      ![Matrix.of ![![1, 0, 0], ![0, 0, 0], ![0, 0, 0]],
        Matrix.of ![![0, 0, 0], ![1, 0, 0], ![0, 1, 1]]] := rfl

private lemma col_remFutureRankInsufficientBlocks (L : Type*) [Field L] :
    (remFutureRankInsufficientBlocks L 0).col 0 = Pi.basisFun L (Fin 3) 0 ∧
    (remFutureRankInsufficientBlocks L 0).col 1 = 0 ∧
    (remFutureRankInsufficientBlocks L 0).col 2 = 0 ∧
    (remFutureRankInsufficientBlocks L 1).col 0 = Pi.basisFun L (Fin 3) 1 ∧
    (remFutureRankInsufficientBlocks L 1).col 1 = Pi.basisFun L (Fin 3) 2 ∧
    (remFutureRankInsufficientBlocks L 1).col 2 = Pi.basisFun L (Fin 3) 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext r; fin_cases r <;> simp [remFutureRankInsufficientBlocks_def, Pi.basisFun_apply])

/-- Tail rank profile $(w_1, w_2) = (3, 2)$ of `Matrix.remFutureRankInsufficientBlocks L`. -/
@[simp, grind =]
theorem tailRankProfile_remFutureRankInsufficientBlocks (L : Type*) [Field L] :
    tailRankProfile (remFutureRankInsufficientBlocks L) = ![3, 2] := by
  rcases col_remFutureRankInsufficientBlocks L with ⟨hc00, _, _, hc10, hc11, hc12⟩
  ext k; fin_cases k
  · change tailRankProfile (remFutureRankInsufficientBlocks L) 0 = 3
    apply le_antisymm (tailRankProfile_le_dim _ 0)
    rw [tailRankProfile_eq_finrank_tailColSpace]
    have hle :
        Submodule.span L (⇑(Pi.basisFun L (Fin 3)) '' ((Finset.univ : Finset (Fin 3)) : Set _)) ≤
          tailColSpace (remFutureRankInsufficientBlocks L) 0 := by
      rw [Submodule.span_le]
      rintro v ⟨i, _, rfl⟩; fin_cases i
      · exact hc00 ▸ col_mem_tailColSpace
          (B := remFutureRankInsufficientBlocks L) (k := 0) (j := 0) (i := 0) (by decide)
      · exact hc10 ▸ col_mem_tailColSpace
          (B := remFutureRankInsufficientBlocks L) (k := 0) (j := 1) (i := 0) (by decide)
      · exact hc11 ▸ col_mem_tailColSpace
          (B := remFutureRankInsufficientBlocks L) (k := 0) (j := 1) (i := 1) (by decide)
    calc 3 = (Finset.univ : Finset (Fin 3)).card := rfl
      _ = Module.finrank L (Submodule.span L
            (⇑(Pi.basisFun L (Fin 3)) '' ((Finset.univ : Finset (Fin 3)) : Set _))) :=
          (finrank_span_image_basis L Finset.univ).symm
      _ ≤ Module.finrank L (tailColSpace (remFutureRankInsufficientBlocks L) 0) :=
          Submodule.finrank_mono hle
  · change tailRankProfile (remFutureRankInsufficientBlocks L) 1 = 2
    rw [tailRankProfile_eq_finrank_tailColSpace]
    set S := Submodule.span L
      (⇑(Pi.basisFun L (Fin 3)) '' (({1, 2} : Finset (Fin 3)) : Set (Fin 3)))
    have hmem : ∀ i ∈ ({1, 2} : Finset (Fin 3)), Pi.basisFun L (Fin 3) i ∈ S :=
      fun i hi ↦ Submodule.subset_span ⟨i, hi, rfl⟩
    have heq : tailColSpace (remFutureRankInsufficientBlocks L) 1 = S := by
      apply le_antisymm
      · rw [tailColSpace_def, Submodule.span_le]
        rintro v ⟨j, i, hj, rfl⟩; fin_cases j
        · simp at hj
        · fin_cases i
          · exact hc10.symm ▸ hmem 1 (by decide)
          · exact hc11.symm ▸ hmem 2 (by decide)
          · exact hc12.symm ▸ hmem 2 (by decide)
      · rw [Submodule.span_le]
        rintro v ⟨i, hi, rfl⟩; fin_cases i
        · simp at hi
        · exact hc10 ▸ col_mem_tailColSpace
            (B := remFutureRankInsufficientBlocks L) (k := 1) (j := 1) (i := 0) (by decide)
        · exact hc11 ▸ col_mem_tailColSpace
            (B := remFutureRankInsufficientBlocks L) (k := 1) (j := 1) (i := 1) (by decide)
    change Module.finrank L (tailColSpace (remFutureRankInsufficientBlocks L) 1) = 2
    rw [heq, finrank_span_image_basis]; decide

/-- The full block matrix of `Matrix.remFutureRankInsufficientBlocks L` has full row rank `3`. -/
@[simp, grind =]
theorem rank_blockConcat_remFutureRankInsufficientBlocks (L : Type*) [Field L] :
    (blockConcat (remFutureRankInsufficientBlocks L)).rank = 3 := by
  rw [← tailRankProfile_zero, tailRankProfile_remFutureRankInsufficientBlocks]; rfl

/-- Intrinsic block quotas $(r_1, r_2) = (1, 2)$ of `Matrix.remFutureRankInsufficientBlocks L`. -/
@[simp, grind =]
theorem blockQuota_remFutureRankInsufficientBlocks (L : Type*) [Field L] :
    blockQuota (remFutureRankInsufficientBlocks L) = ![1, 2] := by
  ext k; rw [blockQuota_def]; fin_cases k
  · have hs0 : (0 : Fin 2).succ = (1 : Fin 2).castSucc := rfl
    change tailRankExt (remFutureRankInsufficientBlocks L) (0 : Fin 2).castSucc -
      tailRankExt (remFutureRankInsufficientBlocks L) (0 : Fin 2).succ = 1
    rw [hs0, tailRankExt_castSucc, tailRankExt_castSucc,
      tailRankProfile_remFutureRankInsufficientBlocks]; simp
  · change tailRankExt (remFutureRankInsufficientBlocks L) (Fin.last 1).castSucc -
      tailRankExt (remFutureRankInsufficientBlocks L) (Fin.last 1).succ = 2
    rw [Fin.succ_last, tailRankExt_last, tailRankExt_castSucc,
      tailRankProfile_remFutureRankInsufficientBlocks]; simp

/-- At `fun _ ↦ none`, `Matrix.remFutureRankInsufficientBlocks L` satisfies
`Matrix.IsFutureFeasible` because family `0` contributes both `e₁` and `e₂` to
`futureTailCandidates`. -/
theorem isFutureFeasible_remFutureRankInsufficientBlocks_none (L : Type*) [Field L] :
    IsFutureFeasible (remFutureRankInsufficientBlocks L)
      (fun _ : Fin 3 ↦ (none : Option (Fin 2))) := by
  rcases col_remFutureRankInsufficientBlocks L with ⟨hc00, _, _, hc10, hc11, _⟩
  have hne : ∀ i : Fin 3, Pi.basisFun L (Fin 3) i ≠ 0 := (Pi.basisFun L (Fin 3)).ne_zero
  refine ⟨fun _ _ ↦ by simp, fun k _ ↦ ?_⟩
  fin_cases k
  · change tailRankProfile (remFutureRankInsufficientBlocks L) 0 ≤ _
    have hle :
        Submodule.span L (⇑(Pi.basisFun L (Fin 3)) '' ((Finset.univ : Finset (Fin 3)) : Set _)) ≤
          Submodule.span L
            (partialTailSet (remFutureRankInsufficientBlocks L) (fun _ ↦ none) 0 ∪
              futureTailCandidates (remFutureRankInsufficientBlocks L) (fun _ ↦ none) 0) := by
      rw [Submodule.span_le]
      rintro v ⟨i, _, rfl⟩; fin_cases i
      · exact Submodule.subset_span (Or.inr ⟨0, 0, by simp, by decide, by simp, hc00 ▸ hne 0, hc00⟩)
      · exact Submodule.subset_span (Or.inr ⟨0, 1, by simp, by decide, by simp, hc10 ▸ hne 1, hc10⟩)
      · exact Submodule.subset_span (Or.inr ⟨1, 1, by simp, by decide, by simp, hc11 ▸ hne 2, hc11⟩)
    calc tailRankProfile (remFutureRankInsufficientBlocks L) 0
        = (Finset.univ : Finset (Fin 3)).card := by
            rw [tailRankProfile_remFutureRankInsufficientBlocks]; rfl
      _ = Module.finrank L (Submodule.span L
            (⇑(Pi.basisFun L (Fin 3)) '' ((Finset.univ : Finset (Fin 3)) : Set _))) :=
          (finrank_span_image_basis L Finset.univ).symm
      _ ≤ _ := Submodule.finrank_mono hle
  · change tailRankProfile (remFutureRankInsufficientBlocks L) 1 ≤ _
    have hle : Submodule.span L (⇑(Pi.basisFun L (Fin 3)) '' (({1, 2} : Finset (Fin 3)) : Set _)) ≤
        Submodule.span L
          (partialTailSet (remFutureRankInsufficientBlocks L) (fun _ ↦ none) 1 ∪
            futureTailCandidates (remFutureRankInsufficientBlocks L) (fun _ ↦ none) 1) := by
      rw [Submodule.span_le]
      rintro v ⟨i, hi, rfl⟩; fin_cases i
      · simp at hi
      · exact Submodule.subset_span (Or.inr ⟨0, 1, by simp, by decide, by simp, hc10 ▸ hne 1, hc10⟩)
      · exact Submodule.subset_span (Or.inr ⟨1, 1, by simp, by decide, by simp, hc11 ▸ hne 2, hc11⟩)
    calc tailRankProfile (remFutureRankInsufficientBlocks L) 1
        = ({1, 2} : Finset (Fin 3)).card := by
            rw [tailRankProfile_remFutureRankInsufficientBlocks]; rfl
      _ = Module.finrank L
            (Submodule.span L (⇑(Pi.basisFun L (Fin 3)) '' (({1, 2} : Finset (Fin 3)) : Set _))) :=
          (finrank_span_image_basis L {1, 2}).symm
      _ ≤ _ := Submodule.finrank_mono hle

/-- At `fun _ ↦ none`, `Matrix.remFutureRankInsufficientBlocks L` also satisfies the Hall
residual-capacity condition across all subsets `J : Finset (Fin 2)`. -/
theorem hall_residual_capacity_remFutureRankInsufficientBlocks_none
    (L : Type*) [Field L] (J : Finset (Fin 2)) :
    (∑ m ∈ J,
        residualBlockQuota (remFutureRankInsufficientBlocks L)
          (fun _ : Fin 3 ↦ (none : Option (Fin 2))) m) ≤
      (residualNeighbors (remFutureRankInsufficientBlocks L)
        (fun _ : Fin 3 ↦ (none : Option (Fin 2))) J).card := by
  rcases col_remFutureRankInsufficientBlocks L with ⟨hc00, _, _, _, hc11, hc12⟩
  have hcol00 : (remFutureRankInsufficientBlocks L 0).col 0 ≠ 0 :=
    hc00 ▸ (Pi.basisFun L (Fin 3)).ne_zero 0
  have hcol11 : (remFutureRankInsufficientBlocks L 1).col 1 ≠ 0 :=
    hc11 ▸ (Pi.basisFun L (Fin 3)).ne_zero 2
  have hcol12 : (remFutureRankInsufficientBlocks L 1).col 2 ≠ 0 :=
    hc12 ▸ (Pi.basisFun L (Fin 3)).ne_zero 2
  have hq0 : residualBlockQuota (remFutureRankInsufficientBlocks L) (fun _ ↦ none) 0 = 1 := by
    simp [residualBlockQuota_def]
  have hq1 : residualBlockQuota (remFutureRankInsufficientBlocks L) (fun _ ↦ none) 1 = 2 := by
    simp [residualBlockQuota_def]
  by_cases h0 : (0 : Fin 2) ∈ J <;> by_cases h1 : (1 : Fin 2) ∈ J
  · have hJ : J = {0, 1} := by ext m; fin_cases m <;> simp [h0, h1]
    have hN :
        residualNeighbors (remFutureRankInsufficientBlocks L) (fun _ ↦ none) J = Finset.univ := by
      rw [Finset.eq_univ_iff_forall]
      intro i; rw [mem_residualNeighbors_iff]; fin_cases i
      · exact ⟨by simp, 0, h0, by simp, hcol00⟩
      · exact ⟨by simp, 1, h1, by simp, hcol11⟩
      · exact ⟨by simp, 1, h1, by simp, hcol12⟩
    rw [hN, hJ, Finset.sum_pair (by decide), hq0, hq1]; simp
  · have hJ : J = {0} := by ext m; fin_cases m <;> simp [h0, h1]
    subst hJ; rw [Finset.sum_singleton, hq0]
    exact Finset.card_pos.mpr
      ⟨0, mem_residualNeighbors_iff.mpr ⟨by simp, 0, by simp, by simp, hcol00⟩⟩
  · have hJ : J = {1} := by ext m; fin_cases m <;> simp [h0, h1]
    subst hJ
    have hsub : ({1, 2} : Finset (Fin 3)) ⊆
        residualNeighbors (remFutureRankInsufficientBlocks L) (fun _ ↦ none) {1} := by
      intro i hi; rcases Finset.mem_insert.mp hi with rfl | hi
      · exact mem_residualNeighbors_iff.mpr ⟨by simp, 1, by simp, by simp, hcol11⟩
      · rw [Finset.mem_singleton.mp hi]
        exact mem_residualNeighbors_iff.mpr ⟨by simp, 1, by simp, by simp, hcol12⟩
    calc ∑ m ∈ ({1} : Finset (Fin 2)),
          residualBlockQuota (remFutureRankInsufficientBlocks L) (fun _ ↦ none) m
        = ({1, 2} : Finset (Fin 3)).card := by rw [Finset.sum_singleton, hq1]; rfl
      _ ≤ (residualNeighbors (remFutureRankInsufficientBlocks L) (fun _ ↦ none) {1}).card :=
          Finset.card_le_card hsub
  · have hJ : J = ∅ := by ext m; fin_cases m <;> simp [h0, h1]
    rw [hJ, Finset.sum_empty]; exact Nat.zero_le _

/-- Despite satisfying both `Matrix.IsFutureFeasible` and Hall residual capacity at `fun _ ↦ none`,
`Matrix.remFutureRankInsufficientBlocks L` admits no compatible basis of representatives. -/
theorem not_exists_isCompatibleRepBasis_remFutureRankInsufficientBlocks
    (L : Type*) [Field L] :
    ¬ ∃ j : Fin 3 → Fin 2, IsCompatibleRepBasis (remFutureRankInsufficientBlocks L) j := by
  rcases col_remFutureRankInsufficientBlocks L with ⟨_, hc01, hc02, _, hc11, hc12⟩
  rintro ⟨j, hj⟩
  have hb : IsRepBasis (remFutureRankInsufficientBlocks L) j := hj.isRepBasis
  have hj1 : j 1 = 1 := by
    have hne := repCol_ne_zero_of_isRepBasis hb 1
    rcases Fin.exists_fin_two.mp ⟨j 1, rfl⟩ with h0 | h1
    · exact (hne (by rw [repCol_def, h0, hc01])).elim
    · exact h1
  have hj2 : j 2 = 1 := by
    have hne := repCol_ne_zero_of_isRepBasis hb 2
    rcases Fin.exists_fin_two.mp ⟨j 2, rfl⟩ with h0 | h1
    · exact (hne (by rw [repCol_def, h0, hc02])).elim
    · exact h1
  have heq :
      repCol (remFutureRankInsufficientBlocks L) j 1 =
        repCol (remFutureRankInsufficientBlocks L) j 2 := by
    rw [repCol_def, repCol_def, hj1, hj2, hc11, hc12]
  have hinj : (1 : Fin 3) = 2 := repCol_injective_of_isRepBasis hb heq
  omega

end SharpnessWitness

end Papers.arxiv_2610_03353
