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

public import Papers.arxiv_2610_03353.ActuatorScheduling
public import Papers.arxiv_2610_03353.FutureRankPruning

/-!
# Exact Depth-First Search and Reachability-Aware Pruning

This module formalizes Sections 5, 6.4, 7, and 8 (together with the visited-node accounting
convention of Section 10) of Dawid E. Kędzierski and Piotr Krasoń,
*"Compatible Bases and Actuator Scheduling"* (`arXiv:2610.03353v2`).

Given an ordered sequence $B = (B_1, \ldots, B_n)$ of $d \times d$ matrices over a field $L$ with
$n \ge 1$ and trimming index $k_0 = \mathrm{trimLevel}(B)$, we formalize:
- **Preprocessing and fail-first ordering**: for each representative family
  $i \in \{1, \ldots, d\}$, `Matrix.candidateBlocks` collects the trimmed block indices $m \ge k_0$
  with $b_m^i \neq 0$ in strictly decreasing block order, `Matrix.candidateList` forms
  $L_i = \{(i, m, b_m^i) : k_0 \le m,\; b_m^i \neq 0\}$, `Matrix.failFirstOrder` sorts the families
  by nondecreasing candidate-list cardinality $\#L_{i_1} \le \cdots \le \#L_{i_d}$ breaking ties in
  the original index order, and `Matrix.orderedCandidateLists` assembles
  $\mathbf{OL} = (L_{i_1}, \ldots, L_{i_d})$.
- **Baseline and reachability-aware depth-first search**: `Matrix.baselineDFS` and
  `Matrix.modifiedDFS` traverse $\mathbf{OL}$ using `Matrix.firstSuccessTrace`, checking local
  block-quota availability and linear independence via `Matrix.IsLocalStepAdmissible`, while
  `Matrix.modifiedDFS` additionally tests `Matrix.IsFutureFeasible` after each tentative assignment
  and records exact per-depth recursive call counts and future-rank pruning events.
- **Exactness and equivalence**: `Matrix.baselineSearch` and `Matrix.modifiedSearch` return the
  exact same result (`Matrix.modifiedSearch_eq_baselineSearch`), succeeding if and only if a
  compatible basis of representatives exists, and specializing to `Matrix.reachabilitySlotBlock`
  to decide the existence of reachability-profile preserving single-use actuator schedules.
- **Search-tree complexity bounds**: future-rank pruning never increases the number of visited
  nodes at any depth or in total, and both search trees satisfy the worst-case combinatorial depth
  bound $\prod_{q=1}^\ell \#L_{i_q}$ and total recursive node bound
  $1 + \sum_{\ell=1}^d \prod_{q=1}^\ell \#L_{i_q}$.

## Main declarations

- `Matrix.candidateBlocks`, `Matrix.candidateList`, `Matrix.failFirstLE`, `Matrix.failFirstOrder`,
  `Matrix.orderedCandidateLists`, `Matrix.not_exists_isCompatibleRepBasis_of_candidateList_eq_nil`,
  `Matrix.not_exists_isRepBasis_trimmed_of_candidateList_eq_nil`,
  `Matrix.pairwise_failFirstLE_failFirstOrder`,
  `Matrix.failFirstOrder_eq_finRange_of_const_length`.
- `Matrix.IsLocalStepAdmissible`, `Matrix.firstSuccessTrace`, `Matrix.baselineCandStep`,
  `Matrix.modifiedCandStep`, `Matrix.baselineDFS`, `Matrix.modifiedDFS`, `Matrix.baselineSearch`,
  `Matrix.modifiedSearch`, `Matrix.baselineVisitedByDepth`, `Matrix.baselineVisitedNodes`,
  `Matrix.modifiedVisitedByDepth`, `Matrix.modifiedVisitedNodes`, `Matrix.modifiedPruningEvents`.
- `Matrix.isCompatibleRepBasis_of_baselineSearch_eq_some`,
  `Matrix.isCompatibleRepBasis_of_modifiedSearch_eq_some`,
  `Matrix.baselineSearch_isSome_iff_exists_isCompatibleRepBasis`,
  `Matrix.modifiedSearch_isSome_iff_exists_isCompatibleRepBasis`,
  `Matrix.modifiedSearch_eq_baselineSearch`,
  `Matrix.isReachabilityProfilePreserving_of_modifiedSearch_eq_some`,
  `Matrix.modifiedSearch_reachabilitySlotBlock_isSome_iff`.
- `Matrix.modifiedVisitedByDepth_le_baselineVisitedByDepth`,
  `Matrix.modifiedVisitedNodes_le_baselineVisitedNodes`,
  `Matrix.baselineVisitedByDepth_le_prod`, `Matrix.baselineVisitedByDepth_le_finset_prod`,
  `Matrix.baselineVisitedNodes_le_one_add_sum_prod`,
  `Matrix.baselineVisitedNodes_le_one_add_sum_finset_prod`.

## Source correspondence

- Section 5 (`\label{sec:preprocessing}`, lines 1008–1150):
  - Candidate lists $L_i$ and emptiness obstruction (lines 1029–1039): `Matrix.candidateBlocks`,
    `Matrix.mem_candidateBlocks_iff`, `Matrix.nodup_candidateBlocks`,
    `Matrix.pairwise_gt_candidateBlocks`, `Matrix.candidateBlocks_fin_three_of_trimLevel_eq_one`,
    `Matrix.candidateList`, `Matrix.length_candidateList`, `Matrix.mem_candidateList_iff`,
    `Matrix.not_exists_isCompatibleRepBasis_of_candidateList_eq_nil`,
    `Matrix.not_exists_isRepBasis_trimmed_of_candidateList_eq_nil`.
  - Fail-first ordering $\mathbf{OL}$ (lines 1040–1049): `Matrix.failFirstLE`,
    `Matrix.failFirstOrder`, `Matrix.orderedCandidateLists`, `Matrix.perm_failFirstOrder`,
    `Matrix.nodup_failFirstOrder`, `Matrix.length_failFirstOrder`,
    `Matrix.length_orderedCandidateLists`, `Matrix.mem_failFirstOrder`,
    `Matrix.pairwise_failFirstLE_failFirstOrder`,
    `Matrix.failFirstOrder_eq_finRange_of_const_length`.
  - Algorithm 1 (`\label{alg:baseline}`, lines 1051–1150) and visited-node convention (Section 10,
    lines 1715–1719): `Matrix.IsLocalStepAdmissible`, `Matrix.firstSuccessTrace`,
    `Matrix.baselineCandStep`, `Matrix.baselineDFS`, `Matrix.baselineSearch`,
    `Matrix.baselineVisitedByDepth`, `Matrix.baselineVisitedNodes`.
- Section 6.4 (lines 1336–1353): `Matrix.modifiedCandStep`, `Matrix.modifiedDFS`,
  `Matrix.modifiedSearch`, `Matrix.modifiedVisitedByDepth`, `Matrix.modifiedVisitedNodes`,
  `Matrix.modifiedPruningEvents`.
- Section 7 (`\label{sec:correctness}`, Theorem 7.1 `\label{thm:correctness}` and Corollary 7.2,
  lines 1357–1431): `Matrix.isCompatibleRepBasis_of_baselineSearch_eq_some`,
  `Matrix.isCompatibleRepBasis_of_modifiedSearch_eq_some`,
  `Matrix.baselineSearch_isSome_iff_exists_isCompatibleRepBasis`,
  `Matrix.modifiedSearch_isSome_iff_exists_isCompatibleRepBasis`,
  `Matrix.modifiedSearch_eq_baselineSearch`,
  `Matrix.isReachabilityProfilePreserving_of_baselineSearch_eq_some`,
  `Matrix.isReachabilityProfilePreserving_of_modifiedSearch_eq_some`,
  `Matrix.baselineSearch_reachabilitySlotBlock_isSome_iff`,
  `Matrix.modifiedSearch_reachabilitySlotBlock_isSome_iff`.
- Section 8 (lines 1433–1462): `Matrix.modifiedVisitedByDepth_le_baselineVisitedByDepth`,
  `Matrix.modifiedVisitedNodes_le_baselineVisitedNodes`,
  `Matrix.baselineVisitedByDepth_le_prod`, `Matrix.baselineVisitedByDepth_le_finset_prod`,
  `Matrix.modifiedVisitedByDepth_le_prod`, `Matrix.modifiedVisitedByDepth_le_finset_prod`,
  `Matrix.baselineVisitedNodes_le_one_add_sum_prod`,
  `Matrix.baselineVisitedNodes_le_one_add_sum_finset_prod`,
  `Matrix.modifiedVisitedNodes_le_one_add_sum_prod`,
  `Matrix.modifiedVisitedNodes_le_one_add_sum_finset_prod`.

-/

@[expose] public section

namespace Papers.arxiv_2610_03353

open Matrix

/-! ### Candidate lists and fail-first preprocessing -/

section Preprocessing

variable {L : Type*} [Field L] {d n : ℕ}

/-- Ordered list of admissible candidate block indices $m \in \{k_0, \ldots, n\}$ with nonzero
column $b_m^i \neq 0$ for representative family `i : Fin d`, arranged in strictly decreasing block
order from `n - 1` down to `trimLevel B`. -/
noncomputable def candidateBlocks [NeZero n] (B : Fin n → Matrix (Fin d) (Fin d) L)
    (i : Fin d) : List (Fin n) :=
  (List.finRange n).reverse.filter fun m ↦
    @decide (trimLevel B ≤ m ∧ (B m).col i ≠ 0) (Classical.propDecidable _)

theorem candidateBlocks_def [NeZero n] (B : Fin n → Matrix (Fin d) (Fin d) L) (i : Fin d) :
    candidateBlocks B i =
      (List.finRange n).reverse.filter fun m ↦
        @decide (trimLevel B ≤ m ∧ (B m).col i ≠ 0) (Classical.propDecidable _) := rfl

/-- Membership characterization for `Matrix.candidateBlocks`. -/
@[simp, grind =]
theorem mem_candidateBlocks_iff [NeZero n] {B : Fin n → Matrix (Fin d) (Fin d) L} {i : Fin d}
    {m : Fin n} : m ∈ candidateBlocks B i ↔ trimLevel B ≤ m ∧ (B m).col i ≠ 0 := by
  simp [candidateBlocks_def]

/-- `Matrix.candidateBlocks B i` contains no duplicate block indices. -/
theorem nodup_candidateBlocks [NeZero n] (B : Fin n → Matrix (Fin d) (Fin d) L) (i : Fin d) :
    (candidateBlocks B i).Nodup := by
  rw [candidateBlocks_def]
  exact (List.nodup_reverse.mpr (List.nodup_finRange n)).filter _

/-- `Matrix.candidateBlocks B i` lists block indices in strictly decreasing order. -/
theorem pairwise_gt_candidateBlocks [NeZero n] (B : Fin n → Matrix (Fin d) (Fin d) L)
    (i : Fin d) : (candidateBlocks B i).Pairwise (· > ·) := by
  rw [candidateBlocks_def]
  exact (List.pairwise_reverse.mpr (List.pairwise_lt_finRange n)).filter _

/-- For `B : Fin 3 → Matrix (Fin d) (Fin d) L` with `trimLevel B = 1` and nonzero `i`-th columns
in blocks `2` and `1`, `candidateBlocks B i` equals `[2, 1]`. -/
theorem candidateBlocks_fin_three_of_trimLevel_eq_one {B : Fin 3 → Matrix (Fin d) (Fin d) L}
    {i : Fin d} (htrim : trimLevel B = 1) (h2 : (B 2).col i ≠ 0) (h1 : (B 1).col i ≠ 0) :
    candidateBlocks B i = [2, 1] := by
  have hfr : (List.finRange 3).reverse = ([2, 1, 0] : List (Fin 3)) := by decide
  have hcond2 : trimLevel B ≤ 2 ∧ (B 2).col i ≠ 0 := ⟨by rw [htrim]; decide, h2⟩
  have hcond1 : trimLevel B ≤ 1 ∧ (B 1).col i ≠ 0 := ⟨by rw [htrim], h1⟩
  have hcond0 : ¬ (trimLevel B ≤ 0 ∧ (B 0).col i ≠ 0) := by
    rw [htrim]; exact fun h ↦ absurd h.1 (by decide)
  rw [candidateBlocks_def, hfr]
  simp only [List.filter, @decide_eq_true _ (Classical.propDecidable _) hcond2,
    @decide_eq_true _ (Classical.propDecidable _) hcond1,
    @decide_eq_false _ (Classical.propDecidable _) hcond0]

/-- Candidate list $L_i = \{(i, m, b_m^i) : k_0 \le m,\; b_m^i \neq 0\}$ of triples for
representative family `i : Fin d`, ordered in decreasing block index. -/
noncomputable def candidateList [NeZero n] (B : Fin n → Matrix (Fin d) (Fin d) L) (i : Fin d) :
    List (Fin d × Fin n × (Fin d → L)) :=
  (candidateBlocks B i).map fun m ↦ (i, m, (B m).col i)

theorem candidateList_def [NeZero n] (B : Fin n → Matrix (Fin d) (Fin d) L) (i : Fin d) :
    candidateList B i = (candidateBlocks B i).map fun m ↦ (i, m, (B m).col i) := rfl

/-- Length of `Matrix.candidateList` equals that of `Matrix.candidateBlocks`. -/
@[simp, grind =]
theorem length_candidateList [NeZero n] (B : Fin n → Matrix (Fin d) (Fin d) L) (i : Fin d) :
    (candidateList B i).length = (candidateBlocks B i).length := by simp [candidateList_def]

@[simp, grind =]
theorem candidateList_eq_nil_iff [NeZero n] {B : Fin n → Matrix (Fin d) (Fin d) L} {i : Fin d} :
    candidateList B i = [] ↔ candidateBlocks B i = [] := by simp [candidateList_def]

/-- Membership characterization for `Matrix.candidateList`. -/
@[simp, grind =]
theorem mem_candidateList_iff [NeZero n] {B : Fin n → Matrix (Fin d) (Fin d) L} {i : Fin d}
    {t : Fin d × Fin n × (Fin d → L)} :
    t ∈ candidateList B i ↔
      t.1 = i ∧ trimLevel B ≤ t.2.1 ∧ (B t.2.1).col i ≠ 0 ∧ t.2.2 = (B t.2.1).col i := by
  rcases t with ⟨i', m, v⟩
  simp only [candidateList_def, List.mem_map, mem_candidateBlocks_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨_, ⟨ht, hc⟩, rfl, rfl, rfl⟩; exact ⟨rfl, ht, hc, rfl⟩
  · rintro ⟨rfl, ht, hc, rfl⟩; exact ⟨m, ⟨ht, hc⟩, rfl, rfl, rfl⟩

/-- If `candidateList B i` is empty for some family `i`, then `B` admits no compatible basis of
representatives. -/
theorem not_exists_isCompatibleRepBasis_of_candidateList_eq_nil [NeZero n]
    {B : Fin n → Matrix (Fin d) (Fin d) L} {i : Fin d} (h : candidateList B i = []) :
    ¬ ∃ j, IsCompatibleRepBasis B j := by
  rintro ⟨j, hj⟩
  have hm : j i ∈ candidateBlocks B i := mem_candidateBlocks_iff.mpr
    ⟨trimLevel_le_of_isCompatibleRepBasis hj i,
      by simpa [repCol_def] using repCol_ne_zero_of_isRepBasis hj.isRepBasis i⟩
  rw [candidateList_eq_nil_iff.mp h] at hm; cases hm

/-- If `candidateList B i` is empty for some family `i`, then `trimmedBlockSeq B` admits no basis
of representatives. -/
theorem not_exists_isRepBasis_trimmed_of_candidateList_eq_nil [NeZero n]
    {B : Fin n → Matrix (Fin d) (Fin d) L} {i : Fin d} (h : candidateList B i = []) :
    ¬ ∃ j', IsRepBasis (trimmedBlockSeq B) j' := by
  rintro ⟨j', hj'⟩
  let m : Fin n := ⟨(trimLevel B).val + (j' i).val, by omega⟩
  have hcol : (B m).col i ≠ 0 := by
    have hne := repCol_ne_zero_of_isRepBasis hj' i
    rwa [repCol_def, trimmedBlockSeq_apply] at hne
  have hm : m ∈ candidateBlocks B i :=
    mem_candidateBlocks_iff.mpr ⟨Fin.le_def.mpr (by dsimp [m]; omega), hcol⟩
  rw [candidateList_eq_nil_iff.mp h] at hm; cases hm

/-- Fail-first comparison predicate on representative families `i₁, i₂ : Fin d`: `i₁` precedes or
equals `i₂` when `candidateBlocks B i₁` is strictly shorter than `candidateBlocks B i₂`, or when
their lengths are equal and `i₁ ≤ i₂`. -/
def failFirstLE [NeZero n] (B : Fin n → Matrix (Fin d) (Fin d) L) (i₁ i₂ : Fin d) : Prop :=
  (candidateBlocks B i₁).length < (candidateBlocks B i₂).length ∨
    ((candidateBlocks B i₁).length = (candidateBlocks B i₂).length ∧ i₁ ≤ i₂)

theorem failFirstLE_def [NeZero n] (B : Fin n → Matrix (Fin d) (Fin d) L) (i₁ i₂ : Fin d) :
    failFirstLE B i₁ i₂ =
      ((candidateBlocks B i₁).length < (candidateBlocks B i₂).length ∨
        ((candidateBlocks B i₁).length = (candidateBlocks B i₂).length ∧ i₁ ≤ i₂)) := rfl

@[simp, grind =]
theorem failFirstLE_iff [NeZero n] {B : Fin n → Matrix (Fin d) (Fin d) L} {i₁ i₂ : Fin d} :
    failFirstLE B i₁ i₂ ↔
      (candidateBlocks B i₁).length < (candidateBlocks B i₂).length ∨
        ((candidateBlocks B i₁).length = (candidateBlocks B i₂).length ∧ i₁ ≤ i₂) := Iff.rfl

/-- `Matrix.failFirstLE B` is reflexive. -/
theorem failFirstLE_refl [NeZero n] (B : Fin n → Matrix (Fin d) (Fin d) L) (i : Fin d) :
    failFirstLE B i i := Or.inr ⟨rfl, le_rfl⟩

/-- `Matrix.failFirstLE B` is transitive. -/
theorem failFirstLE_trans [NeZero n] {B : Fin n → Matrix (Fin d) (Fin d) L} {i₁ i₂ i₃ : Fin d}
    (h₁₂ : failFirstLE B i₁ i₂) (h₂₃ : failFirstLE B i₂ i₃) : failFirstLE B i₁ i₃ := by
  rcases h₁₂ with hlt₁₂ | ⟨heq₁₂, hle₁₂⟩ <;> rcases h₂₃ with hlt₂₃ | ⟨heq₂₃, hle₂₃⟩
  · exact Or.inl (hlt₁₂.trans hlt₂₃)
  · exact Or.inl (hlt₁₂.trans_eq heq₂₃)
  · exact Or.inl (heq₁₂.trans_lt hlt₂₃)
  · exact Or.inr ⟨heq₁₂.trans heq₂₃, hle₁₂.trans hle₂₃⟩

/-- `Matrix.failFirstLE B` is antisymmetric. -/
theorem failFirstLE_antisymm [NeZero n] {B : Fin n → Matrix (Fin d) (Fin d) L} {i₁ i₂ : Fin d}
    (h₁₂ : failFirstLE B i₁ i₂) (h₂₁ : failFirstLE B i₂ i₁) : i₁ = i₂ := by
  rcases h₁₂ with hlt₁₂ | ⟨heq₁₂, hle₁₂⟩ <;> rcases h₂₁ with hlt₂₁ | ⟨heq₂₁, hle₂₁⟩
  · exact absurd (hlt₁₂.trans hlt₂₁) (Nat.lt_irrefl _)
  · exact absurd (hlt₁₂.trans_eq heq₂₁) (Nat.lt_irrefl _)
  · exact absurd (hlt₂₁.trans_eq heq₁₂) (Nat.lt_irrefl _)
  · exact le_antisymm hle₁₂ hle₂₁

/-- `Matrix.failFirstLE B` is total on `Fin d`. -/
theorem failFirstLE_total [NeZero n] (B : Fin n → Matrix (Fin d) (Fin d) L) (i₁ i₂ : Fin d) :
    failFirstLE B i₁ i₂ ∨ failFirstLE B i₂ i₁ := by
  rcases lt_trichotomy (candidateBlocks B i₁).length (candidateBlocks B i₂).length with
    hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · exact (le_total i₁ i₂).elim (fun h ↦ Or.inl (Or.inr ⟨heq, h⟩))
      (fun h ↦ Or.inr (Or.inr ⟨heq.symm, h⟩))
  · exact Or.inr (Or.inl hgt)

/-- Fail-first ordering $(i_1, \ldots, i_d)$ of `Fin d`, sorting `List.finRange d` by increasing
candidate-list cardinality `#L_i` and resolving ties in the original actuator order. -/
noncomputable def failFirstOrder [NeZero n] (B : Fin n → Matrix (Fin d) (Fin d) L) :
    List (Fin d) :=
  @List.insertionSort (Fin d) (failFirstLE B) (Classical.decRel _) (List.finRange d)

theorem failFirstOrder_def [NeZero n] (B : Fin n → Matrix (Fin d) (Fin d) L) :
    failFirstOrder B =
      @List.insertionSort (Fin d) (failFirstLE B) (Classical.decRel _) (List.finRange d) := rfl

/-- Fail-first ordered sequence $\mathbf{OL} = (L_{i_1}, \ldots, L_{i_d})$ of candidate lists. -/
noncomputable def orderedCandidateLists [NeZero n] (B : Fin n → Matrix (Fin d) (Fin d) L) :
    List (List (Fin d × Fin n × (Fin d → L))) :=
  (failFirstOrder B).map (candidateList B)

theorem orderedCandidateLists_def [NeZero n] (B : Fin n → Matrix (Fin d) (Fin d) L) :
    orderedCandidateLists B = (failFirstOrder B).map (candidateList B) := rfl

/-- `Matrix.failFirstOrder B` is a permutation of `List.finRange d`. -/
theorem perm_failFirstOrder [NeZero n] (B : Fin n → Matrix (Fin d) (Fin d) L) :
    (failFirstOrder B).Perm (List.finRange d) :=
  @List.perm_insertionSort (Fin d) (failFirstLE B) (Classical.decRel _) (List.finRange d)

/-- `Matrix.failFirstOrder B` contains each representative family at most once. -/
theorem nodup_failFirstOrder [NeZero n] (B : Fin n → Matrix (Fin d) (Fin d) L) :
    (failFirstOrder B).Nodup :=
  (perm_failFirstOrder B).nodup_iff.mpr (List.nodup_finRange d)

/-- `Matrix.failFirstOrder B` has length `d`. -/
@[simp, grind =]
theorem length_failFirstOrder [NeZero n] (B : Fin n → Matrix (Fin d) (Fin d) L) :
    (failFirstOrder B).length = d := by
  rw [(perm_failFirstOrder B).length_eq, List.length_finRange]

/-- `Matrix.orderedCandidateLists B` has length `d`. -/
@[simp, grind =]
theorem length_orderedCandidateLists [NeZero n] (B : Fin n → Matrix (Fin d) (Fin d) L) :
    (orderedCandidateLists B).length = d := by simp [orderedCandidateLists_def]

/-- Every representative family `i : Fin d` appears in `Matrix.failFirstOrder B`. -/
@[simp, grind .]
theorem mem_failFirstOrder [NeZero n] (B : Fin n → Matrix (Fin d) (Fin d) L) (i : Fin d) :
    i ∈ failFirstOrder B :=
  (perm_failFirstOrder B).mem_iff.mpr (List.mem_finRange i)

/-- `Matrix.failFirstOrder B` is pairwise ordered by `Matrix.failFirstLE B`, establishing both
nondecreasing candidate-list cardinalities `#L_{i_1} ≤ ⋯ ≤ #L_{i_d}` and original-order tie
breaking. -/
theorem pairwise_failFirstLE_failFirstOrder [NeZero n] (B : Fin n → Matrix (Fin d) (Fin d) L) :
    (failFirstOrder B).Pairwise (failFirstLE B) := by
  have htot : Std.Total (failFirstLE B) := ⟨failFirstLE_total B⟩
  have htrans : IsTrans (Fin d) (failFirstLE B) := ⟨fun _ _ _ ↦ failFirstLE_trans⟩
  exact @List.pairwise_insertionSort (Fin d) (failFirstLE B) (Classical.decRel _) htot htrans
    (List.finRange d)

private lemma list_eq_of_perm_of_pairwise {α : Type*} {r : α → α → Prop}
    (hanti : ∀ a b, r a b → r b a → a = b) :
    ∀ {l₁ l₂ : List α}, l₁.Perm l₂ → l₁.Pairwise r → l₂.Pairwise r → l₁ = l₂
  | [], _, hp, _, _ => hp.nil_eq
  | _ :: _, [], hp, _, _ => nomatch hp.symm.nil_eq
  | a :: l₁, b :: l₂, hp, hp₁, hp₂ => by
    rw [List.pairwise_cons] at hp₁ hp₂
    have hab : a = b := by
      rcases List.mem_cons.mp (hp.subset List.mem_cons_self) with h | hmem₂
      · exact h
      · rcases List.mem_cons.mp (hp.symm.subset List.mem_cons_self) with h | hmem₁
        · exact h.symm
        · exact hanti a b (hp₁.1 b hmem₁) (hp₂.1 a hmem₂)
    subst hab
    exact congrArg (a :: ·) (list_eq_of_perm_of_pairwise hanti hp.cons_inv hp₁.2 hp₂.2)

/-- When all representative families have the same number of admissible candidates, fail-first
ordering preserves the original actuator order `List.finRange d`. -/
theorem failFirstOrder_eq_finRange_of_const_length [NeZero n]
    {B : Fin n → Matrix (Fin d) (Fin d) L} {c : ℕ}
    (hc : ∀ i : Fin d, (candidateBlocks B i).length = c) :
    failFirstOrder B = List.finRange d := by
  refine list_eq_of_perm_of_pairwise (fun _ _ ↦ failFirstLE_antisymm)
    (perm_failFirstOrder B) (pairwise_failFirstLE_failFirstOrder B) ?_
  exact (List.pairwise_lt_finRange d).imp_of_mem fun {i₁ i₂} _ _ hlt ↦
    Or.inr ⟨(hc i₁).trans (hc i₂).symm, hlt.le⟩

end Preprocessing

/-! ### Sequential first-success trace combinator -/

section FirstSuccessTrace

/-- Sequential first-success trace over a candidate list, accumulating per-depth recursive visit
counts and pruning-event counts across rejected or failed candidates until either a candidate
returns `some j` or the candidate list is exhausted. -/
def firstSuccessTrace {α β : Type*} (step : α → Option β × (ℕ → ℕ) × ℕ) :
    List α → Option β × (ℕ → ℕ) × ℕ
  | [] => (none, fun _ ↦ 0, 0)
  | m :: ms =>
    let s := step m
    match s.1 with
    | some j => (some j, s.2.1, s.2.2)
    | none =>
      let tail := firstSuccessTrace step ms
      (tail.1, fun k ↦ s.2.1 k + tail.2.1 k, s.2.2 + tail.2.2)

@[simp, grind =]
theorem firstSuccessTrace_nil {α β : Type*} (step : α → Option β × (ℕ → ℕ) × ℕ) :
    firstSuccessTrace step [] = (none, fun _ ↦ 0, 0) := rfl

/-- If `step m` succeeds with `some j`, `Matrix.firstSuccessTrace` halts immediately at `m`. -/
theorem firstSuccessTrace_cons_of_eq_some {α β : Type*}
    {step : α → Option β × (ℕ → ℕ) × ℕ} {m : α} {ms : List α} {j : β}
    (h : (step m).1 = some j) :
    firstSuccessTrace step (m :: ms) = (some j, (step m).2.1, (step m).2.2) := by
  simp [firstSuccessTrace, h]

/-- If `(step m).1` is `isSome`, `Matrix.firstSuccessTrace` halts immediately and returns
`step m`. -/
theorem firstSuccessTrace_cons_of_isSome {α β : Type*}
    {step : α → Option β × (ℕ → ℕ) × ℕ} {m : α} {ms : List α}
    (h : ((step m).1).isSome) : firstSuccessTrace step (m :: ms) = step m := by
  rcases Option.isSome_iff_exists.mp h with ⟨j, hj⟩
  rw [firstSuccessTrace_cons_of_eq_some hj]
  rcases hm : step m with ⟨o, v, p⟩
  rw [hm] at hj; dsimp at hj ⊢; rw [hj]

/-- If `step m` returns `none`, `Matrix.firstSuccessTrace` adds `step m`'s visit and pruning counts
to the trace over `ms`. -/
theorem firstSuccessTrace_cons_of_eq_none {α β : Type*}
    {step : α → Option β × (ℕ → ℕ) × ℕ} {m : α} {ms : List α}
    (h : (step m).1 = none) :
    firstSuccessTrace step (m :: ms) =
      ((firstSuccessTrace step ms).1,
        fun k ↦ (step m).2.1 k + (firstSuccessTrace step ms).2.1 k,
        (step m).2.2 + (firstSuccessTrace step ms).2.2) := by
  simp [firstSuccessTrace, h]

@[simp, grind =]
theorem firstSuccessTrace_singleton {α β : Type*}
    (step : α → Option β × (ℕ → ℕ) × ℕ) (m : α) :
    firstSuccessTrace step [m] = step m := by
  rcases hm : step m with ⟨o, v, p⟩
  cases o <;> simp [firstSuccessTrace, hm]

/-- Two-element trace when the first candidate returns `none`. -/
theorem firstSuccessTrace_pair_of_eq_none {α β : Type*}
    {step : α → Option β × (ℕ → ℕ) × ℕ} {m₁ m₂ : α} (h : (step m₁).1 = none) :
    firstSuccessTrace step [m₁, m₂] =
      ((step m₂).1, fun k ↦ (step m₁).2.1 k + (step m₂).2.1 k,
        (step m₁).2.2 + (step m₂).2.2) := by
  rw [firstSuccessTrace_cons_of_eq_none h, firstSuccessTrace_singleton]

/-- Soundness of `Matrix.firstSuccessTrace`: any returned solution `some j` arises from some
candidate `m ∈ cands` with `(step m).1 = some j`. -/
theorem exists_mem_of_firstSuccessTrace_fst_eq_some {α β : Type*}
    {step : α → Option β × (ℕ → ℕ) × ℕ} {cands : List α} {j : β}
    (h : (firstSuccessTrace step cands).1 = some j) :
    ∃ m ∈ cands, (step m).1 = some j := by
  induction cands with
  | nil => simp at h
  | cons m ms ih =>
    cases hm : (step m).1 with
    | some j' =>
      rw [firstSuccessTrace_cons_of_eq_some hm] at h
      exact ⟨m, List.mem_cons_self, hm.trans h⟩
    | none =>
      rw [firstSuccessTrace_cons_of_eq_none hm] at h
      rcases ih h with ⟨m', hm', hstep⟩
      exact ⟨m', List.mem_cons_of_mem m hm', hstep⟩

/-- Completeness characterization of `Matrix.firstSuccessTrace`: the trace succeeds if and only if
some candidate `m ∈ cands` succeeds. -/
theorem firstSuccessTrace_fst_isSome_iff {α β : Type*}
    (step : α → Option β × (ℕ → ℕ) × ℕ) (cands : List α) :
    ((firstSuccessTrace step cands).1).isSome ↔ ∃ m ∈ cands, ((step m).1).isSome := by
  induction cands with
  | nil => simp
  | cons m ms ih =>
    cases hm : (step m).1 with
    | some j =>
      rw [firstSuccessTrace_cons_of_eq_some hm]
      exact ⟨fun _ ↦ ⟨m, List.mem_cons_self, by simp [hm]⟩, fun _ ↦ rfl⟩
    | none =>
      rw [firstSuccessTrace_cons_of_eq_none hm]; dsimp; rw [ih]
      refine ⟨fun ⟨m', hm', hs⟩ ↦ ⟨m', List.mem_cons_of_mem m hm', hs⟩, fun ⟨m', hm', hs⟩ ↦ ?_⟩
      rcases List.mem_cons.mp hm' with rfl | hm'
      · simp [hm] at hs
      · exact ⟨m', hm', hs⟩

/-- First-component congruence for `Matrix.firstSuccessTrace`: two step functions with identical
solution outputs across `cands` yield the exact same first output. -/
theorem firstSuccessTrace_fst_congr {α β : Type*}
    {step₁ step₂ : α → Option β × (ℕ → ℕ) × ℕ} {cands : List α}
    (h : ∀ m ∈ cands, (step₁ m).1 = (step₂ m).1) :
    (firstSuccessTrace step₁ cands).1 = (firstSuccessTrace step₂ cands).1 := by
  induction cands with
  | nil => rfl
  | cons m ms ih =>
    have hm := h m List.mem_cons_self
    cases h1 : (step₁ m).1 with
    | some j =>
      rw [firstSuccessTrace_cons_of_eq_some h1,
        firstSuccessTrace_cons_of_eq_some (hm.symm.trans h1)]
    | none =>
      rw [firstSuccessTrace_cons_of_eq_none h1,
        firstSuccessTrace_cons_of_eq_none (hm.symm.trans h1)]
      exact ih fun m' hm' ↦ h m' (List.mem_cons_of_mem m hm')

/-- Monotonicity of per-depth visit counts in `Matrix.firstSuccessTrace` when two step functions
agree on solution outcomes and satisfy pointwise visit bounds on `cands`. -/
theorem firstSuccessTrace_vis_le_of_fst_eq {α β : Type*}
    {step₁ step₂ : α → Option β × (ℕ → ℕ) × ℕ} {cands : List α} {k : ℕ}
    (hfst : ∀ m ∈ cands, (step₁ m).1 = (step₂ m).1)
    (hvis : ∀ m ∈ cands, (step₁ m).2.1 k ≤ (step₂ m).2.1 k) :
    (firstSuccessTrace step₁ cands).2.1 k ≤ (firstSuccessTrace step₂ cands).2.1 k := by
  induction cands with
  | nil => simp
  | cons m ms ih =>
    have hm := hfst m List.mem_cons_self
    have hvm := hvis m List.mem_cons_self
    cases h1 : (step₁ m).1 with
    | some j =>
      rw [firstSuccessTrace_cons_of_eq_some h1,
        firstSuccessTrace_cons_of_eq_some (hm.symm.trans h1)]
      exact hvm
    | none =>
      rw [firstSuccessTrace_cons_of_eq_none h1,
        firstSuccessTrace_cons_of_eq_none (hm.symm.trans h1)]
      exact Nat.add_le_add hvm
        (ih (fun m' hm' ↦ hfst m' (List.mem_cons_of_mem m hm'))
          (fun m' hm' ↦ hvis m' (List.mem_cons_of_mem m hm')))

/-- Vanishing of `Matrix.firstSuccessTrace` visit counts at depth `k` when every candidate has zero
visits at depth `k`. -/
theorem firstSuccessTrace_vis_eq_zero {α β : Type*}
    {step : α → Option β × (ℕ → ℕ) × ℕ} {cands : List α} {k : ℕ}
    (h : ∀ m ∈ cands, (step m).2.1 k = 0) :
    (firstSuccessTrace step cands).2.1 k = 0 := by
  induction cands with
  | nil => rfl
  | cons m ms ih =>
    have hm := h m List.mem_cons_self
    cases hs : (step m).1 with
    | some j => rw [firstSuccessTrace_cons_of_eq_some hs]; exact hm
    | none =>
      rw [firstSuccessTrace_cons_of_eq_none hs]; dsimp; rw [hm, zero_add]
      exact ih fun m' hm' ↦ h m' (List.mem_cons_of_mem m hm')

/-- Uniform upper bound on `Matrix.firstSuccessTrace` visit counts: if every candidate in `cands`
visits at most `M` nodes at depth `k`, then the trace visits at most `cands.length * M` nodes at
depth `k`. -/
theorem firstSuccessTrace_vis_le_length_mul {α β : Type*}
    {step : α → Option β × (ℕ → ℕ) × ℕ} {cands : List α} {k M : ℕ}
    (h : ∀ m ∈ cands, (step m).2.1 k ≤ M) :
    (firstSuccessTrace step cands).2.1 k ≤ cands.length * M := by
  induction cands with
  | nil => simp
  | cons m ms ih =>
    have hm := h m List.mem_cons_self
    cases hs : (step m).1 with
    | some j =>
      rw [firstSuccessTrace_cons_of_eq_some hs]; dsimp
      exact hm.trans ((one_mul M).symm.le.trans
        (Nat.mul_le_mul_right M (Nat.le_add_left 1 ms.length)))
    | none =>
      rw [firstSuccessTrace_cons_of_eq_none hs]; dsimp
      calc (step m).2.1 k + (firstSuccessTrace step ms).2.1 k
          ≤ M + ms.length * M :=
            Nat.add_le_add hm (ih fun m' hm' ↦ h m' (List.mem_cons_of_mem m hm'))
        _ = (ms.length + 1) * M := by ring

end FirstSuccessTrace

/-! ### Baseline and reachability-aware depth-first search -/

section SearchProcedures

variable {L : Type*} [Field L] {d n : ℕ}

/-- Local step admissibility of assigning representative family `i` to block `m` under partial
selection `σ`: block `m` has remaining quota `partialBlockCount σ m < blockQuota B m` and column
`(B m).col i` is linearly independent of the vectors already selected by `σ`. -/
def IsLocalStepAdmissible (B : Fin n → Matrix (Fin d) (Fin d) L)
    (σ : Fin d → Option (Fin n)) (i : Fin d) (m : Fin n) : Prop :=
  partialBlockCount σ m < blockQuota B m ∧
    (B m).col i ∉ Submodule.span L (partialSelectedSet B σ)

theorem isLocalStepAdmissible_def (B : Fin n → Matrix (Fin d) (Fin d) L)
    (σ : Fin d → Option (Fin n)) (i : Fin d) (m : Fin n) :
    IsLocalStepAdmissible B σ i m =
      (partialBlockCount σ m < blockQuota B m ∧
        (B m).col i ∉ Submodule.span L (partialSelectedSet B σ)) := rfl

@[simp, grind =]
theorem isLocalStepAdmissible_iff {B : Fin n → Matrix (Fin d) (Fin d) L}
    {σ : Fin d → Option (Fin n)} {i : Fin d} {m : Fin n} :
    IsLocalStepAdmissible B σ i m ↔
      partialBlockCount σ m < blockQuota B m ∧
        (B m).col i ∉ Submodule.span L (partialSelectedSet B σ) := Iff.rfl

/-- Single-candidate evaluation for `Matrix.baselineDFS` given child recursion `recCall`: recurses
on `Function.update σ i (some m)` when locally admissible and otherwise rejects `m` with zero
visited nodes. -/
noncomputable def baselineCandStep (B : Fin n → Matrix (Fin d) (Fin d) L)
    (recCall : (Fin d → Option (Fin n)) → Option (Fin d → Fin n) × (ℕ → ℕ))
    (σ : Fin d → Option (Fin n)) (i : Fin d) (m : Fin n) :
    Option (Fin d → Fin n) × (ℕ → ℕ) × ℕ :=
  @ite _ (IsLocalStepAdmissible B σ i m) (Classical.dec _)
    (let c := recCall (Function.update σ i (some m)); (c.1, c.2, 0))
    (none, fun _ ↦ 0, 0)

theorem baselineCandStep_def (B : Fin n → Matrix (Fin d) (Fin d) L)
    (recCall : (Fin d → Option (Fin n)) → Option (Fin d → Fin n) × (ℕ → ℕ))
    (σ : Fin d → Option (Fin n)) (i : Fin d) (m : Fin n) :
    baselineCandStep B recCall σ i m =
      @ite _ (IsLocalStepAdmissible B σ i m) (Classical.dec _)
        (let c := recCall (Function.update σ i (some m)); (c.1, c.2, 0))
        (none, fun _ ↦ 0, 0) := rfl

/-- Evaluation of `Matrix.baselineCandStep` on a locally admissible candidate `m`. -/
theorem baselineCandStep_of_admissible {B : Fin n → Matrix (Fin d) (Fin d) L}
    {recCall : (Fin d → Option (Fin n)) → Option (Fin d → Fin n) × (ℕ → ℕ)}
    {σ : Fin d → Option (Fin n)} {i : Fin d} {m : Fin n}
    (h : IsLocalStepAdmissible B σ i m) :
    baselineCandStep B recCall σ i m =
      ((recCall (Function.update σ i (some m))).1,
        (recCall (Function.update σ i (some m))).2, 0) := by
  rw [baselineCandStep_def]; split_ifs; rfl

/-- Evaluation of `Matrix.baselineCandStep` on a locally inadmissible candidate `m`. -/
theorem baselineCandStep_of_not_admissible {B : Fin n → Matrix (Fin d) (Fin d) L}
    {recCall : (Fin d → Option (Fin n)) → Option (Fin d → Fin n) × (ℕ → ℕ)}
    {σ : Fin d → Option (Fin n)} {i : Fin d} {m : Fin n}
    (h : ¬ IsLocalStepAdmissible B σ i m) :
    baselineCandStep B recCall σ i m = (none, fun _ ↦ 0, 0) := by
  rw [baselineCandStep_def]; split_ifs; rfl

/-- Single-candidate evaluation for `Matrix.modifiedDFS` given child recursion `recCall`: checks
`Matrix.IsLocalStepAdmissible`, then tests `Matrix.IsFutureFeasible` on
`σ' = Function.update σ i (some m)`, recursing on `σ'` if feasible and otherwise backtracking
immediately while recording `1` future-rank pruning event and `0` visited nodes. -/
noncomputable def modifiedCandStep [NeZero n] (B : Fin n → Matrix (Fin d) (Fin d) L)
    (recCall : (Fin d → Option (Fin n)) → Option (Fin d → Fin n) × (ℕ → ℕ) × ℕ)
    (σ : Fin d → Option (Fin n)) (i : Fin d) (m : Fin n) :
    Option (Fin d → Fin n) × (ℕ → ℕ) × ℕ :=
  @ite _ (IsLocalStepAdmissible B σ i m) (Classical.dec _)
    (let σ' := Function.update σ i (some m)
     @ite _ (IsFutureFeasible B σ') (Classical.dec _) (recCall σ') (none, fun _ ↦ 0, 1))
    (none, fun _ ↦ 0, 0)

theorem modifiedCandStep_def [NeZero n] (B : Fin n → Matrix (Fin d) (Fin d) L)
    (recCall : (Fin d → Option (Fin n)) → Option (Fin d → Fin n) × (ℕ → ℕ) × ℕ)
    (σ : Fin d → Option (Fin n)) (i : Fin d) (m : Fin n) :
    modifiedCandStep B recCall σ i m =
      @ite _ (IsLocalStepAdmissible B σ i m) (Classical.dec _)
        (let σ' := Function.update σ i (some m)
         @ite _ (IsFutureFeasible B σ') (Classical.dec _) (recCall σ') (none, fun _ ↦ 0, 1))
        (none, fun _ ↦ 0, 0) := rfl

/-- Evaluation of `Matrix.modifiedCandStep` when `m` is locally admissible and future-feasible. -/
theorem modifiedCandStep_of_admissible_of_feasible [NeZero n]
    {B : Fin n → Matrix (Fin d) (Fin d) L}
    {recCall : (Fin d → Option (Fin n)) → Option (Fin d → Fin n) × (ℕ → ℕ) × ℕ}
    {σ : Fin d → Option (Fin n)} {i : Fin d} {m : Fin n}
    (ha : IsLocalStepAdmissible B σ i m)
    (hf : IsFutureFeasible B (Function.update σ i (some m))) :
    modifiedCandStep B recCall σ i m = recCall (Function.update σ i (some m)) := by
  rw [modifiedCandStep_def]; dsimp only; split_ifs; rfl

/-- Evaluation of `Matrix.modifiedCandStep` when `m` is locally admissible but fails
`Matrix.IsFutureFeasible`, recording one pruning event and zero recursive calls. -/
theorem modifiedCandStep_of_admissible_of_not_feasible [NeZero n]
    {B : Fin n → Matrix (Fin d) (Fin d) L}
    {recCall : (Fin d → Option (Fin n)) → Option (Fin d → Fin n) × (ℕ → ℕ) × ℕ}
    {σ : Fin d → Option (Fin n)} {i : Fin d} {m : Fin n}
    (ha : IsLocalStepAdmissible B σ i m)
    (hf : ¬ IsFutureFeasible B (Function.update σ i (some m))) :
    modifiedCandStep B recCall σ i m = (none, fun _ ↦ 0, 1) := by
  rw [modifiedCandStep_def]; dsimp only; split_ifs; rfl

/-- Evaluation of `Matrix.modifiedCandStep` when `m` is locally inadmissible. -/
theorem modifiedCandStep_of_not_admissible [NeZero n]
    {B : Fin n → Matrix (Fin d) (Fin d) L}
    {recCall : (Fin d → Option (Fin n)) → Option (Fin d → Fin n) × (ℕ → ℕ) × ℕ}
    {σ : Fin d → Option (Fin n)} {i : Fin d} {m : Fin n}
    (ha : ¬ IsLocalStepAdmissible B σ i m) :
    modifiedCandStep B recCall σ i m = (none, fun _ ↦ 0, 0) := by
  rw [modifiedCandStep_def]; dsimp only; split_ifs; rfl

/-- Baseline depth-first search over remaining representative families `rem : List (Fin d)` from
partial selection `σ`, returning the first compatible selection found (if any) together with the
per-relative-depth count of recursive `DFS` calls. -/
noncomputable def baselineDFS [NeZero n] (B : Fin n → Matrix (Fin d) (Fin d) L) :
    List (Fin d) → (Fin d → Option (Fin n)) → Option (Fin d → Fin n) × (ℕ → ℕ)
  | [], σ => (some (fun i ↦ (σ i).getD (trimLevel B)), fun k ↦ if k = 0 then 1 else 0)
  | i :: rest, σ =>
    let loop := firstSuccessTrace
      (fun m ↦ baselineCandStep B (baselineDFS B rest) σ i m) (candidateBlocks B i)
    (loop.1, fun k ↦ match k with | 0 => 1 | k' + 1 => loop.2.1 k')

@[simp, grind =]
theorem baselineDFS_nil [NeZero n] (B : Fin n → Matrix (Fin d) (Fin d) L)
    (σ : Fin d → Option (Fin n)) :
    baselineDFS B [] σ =
      (some (fun i ↦ (σ i).getD (trimLevel B)), fun k ↦ if k = 0 then 1 else 0) := rfl

/-- Recursive step equation for `Matrix.baselineDFS` on `i :: rest`. -/
theorem baselineDFS_cons [NeZero n] (B : Fin n → Matrix (Fin d) (Fin d) L) (i : Fin d)
    (rest : List (Fin d)) (σ : Fin d → Option (Fin n)) :
    baselineDFS B (i :: rest) σ =
      let loop := firstSuccessTrace
        (baselineCandStep B (baselineDFS B rest) σ i) (candidateBlocks B i)
      (loop.1, fun k ↦ match k with | 0 => 1 | k' + 1 => loop.2.1 k') := rfl

@[simp, grind =]
theorem baselineDFS_vis_zero [NeZero n] (B : Fin n → Matrix (Fin d) (Fin d) L)
    (rem : List (Fin d)) (σ : Fin d → Option (Fin n)) :
    (baselineDFS B rem σ).2 0 = 1 := by cases rem <;> rfl

/-- `Matrix.baselineDFS` visits zero nodes at every relative depth strictly exceeding
`rem.length`. -/
theorem baselineDFS_vis_eq_zero_of_length_lt [NeZero n] (B : Fin n → Matrix (Fin d) (Fin d) L) :
    ∀ (rem : List (Fin d)) (σ : Fin d → Option (Fin n)) {k : ℕ},
      rem.length < k → (baselineDFS B rem σ).2 k = 0
  | [], _, k, hk => by simp only [baselineDFS_nil, ite_eq_right_iff]; omega
  | i :: rest, σ, k, hk => by
    cases k with
    | zero => simp at hk
    | succ k' =>
      rw [baselineDFS_cons]; dsimp
      refine firstSuccessTrace_vis_eq_zero fun m _ ↦ ?_
      by_cases ha : IsLocalStepAdmissible B σ i m
      · rw [baselineCandStep_of_admissible ha]
        exact baselineDFS_vis_eq_zero_of_length_lt B rest (Function.update σ i (some m))
          (Nat.lt_of_succ_lt_succ hk)
      · rw [baselineCandStep_of_not_admissible ha]

/-- Reachability-aware depth-first search over remaining representative families
`rem : List (Fin d)` from partial selection `σ`, applying `Matrix.IsFutureFeasible` after each
locally admissible tentative assignment and returning `(result, visitedByRelDepth, prunings)`. -/
noncomputable def modifiedDFS [NeZero n] (B : Fin n → Matrix (Fin d) (Fin d) L) :
    List (Fin d) → (Fin d → Option (Fin n)) → Option (Fin d → Fin n) × (ℕ → ℕ) × ℕ
  | [], σ => (some (fun i ↦ (σ i).getD (trimLevel B)), (fun k ↦ if k = 0 then 1 else 0), 0)
  | i :: rest, σ =>
    let loop := firstSuccessTrace
      (fun m ↦ modifiedCandStep B (modifiedDFS B rest) σ i m) (candidateBlocks B i)
    (loop.1, (fun k ↦ match k with | 0 => 1 | k' + 1 => loop.2.1 k'), loop.2.2)

@[simp, grind =]
theorem modifiedDFS_nil [NeZero n] (B : Fin n → Matrix (Fin d) (Fin d) L)
    (σ : Fin d → Option (Fin n)) :
    modifiedDFS B [] σ =
      (some (fun i ↦ (σ i).getD (trimLevel B)), (fun k ↦ if k = 0 then 1 else 0), 0) := rfl

/-- Recursive step equation for `Matrix.modifiedDFS` on `i :: rest`. -/
theorem modifiedDFS_cons [NeZero n] (B : Fin n → Matrix (Fin d) (Fin d) L) (i : Fin d)
    (rest : List (Fin d)) (σ : Fin d → Option (Fin n)) :
    modifiedDFS B (i :: rest) σ =
      let loop := firstSuccessTrace
        (modifiedCandStep B (modifiedDFS B rest) σ i) (candidateBlocks B i)
      (loop.1, (fun k ↦ match k with | 0 => 1 | k' + 1 => loop.2.1 k'), loop.2.2) := rfl

@[simp, grind =]
theorem modifiedDFS_vis_zero [NeZero n] (B : Fin n → Matrix (Fin d) (Fin d) L)
    (rem : List (Fin d)) (σ : Fin d → Option (Fin n)) :
    (modifiedDFS B rem σ).2.1 0 = 1 := by cases rem <;> rfl

/-- `Matrix.modifiedDFS` visits zero nodes at every relative depth strictly exceeding
`rem.length`. -/
theorem modifiedDFS_vis_eq_zero_of_length_lt [NeZero n] (B : Fin n → Matrix (Fin d) (Fin d) L) :
    ∀ (rem : List (Fin d)) (σ : Fin d → Option (Fin n)) {k : ℕ},
      rem.length < k → (modifiedDFS B rem σ).2.1 k = 0
  | [], _, k, hk => by simp only [modifiedDFS_nil, ite_eq_right_iff]; omega
  | i :: rest, σ, k, hk => by
    cases k with
    | zero => simp at hk
    | succ k' =>
      rw [modifiedDFS_cons]; dsimp
      refine firstSuccessTrace_vis_eq_zero fun m _ ↦ ?_
      by_cases ha : IsLocalStepAdmissible B σ i m
      · by_cases hf : IsFutureFeasible B (Function.update σ i (some m))
        · rw [modifiedCandStep_of_admissible_of_feasible ha hf]
          exact modifiedDFS_vis_eq_zero_of_length_lt B rest (Function.update σ i (some m))
            (Nat.lt_of_succ_lt_succ hk)
        · rw [modifiedCandStep_of_admissible_of_not_feasible ha hf]
      · rw [modifiedCandStep_of_not_admissible ha]

/-! #### Two-candidate evaluation lemmas for `baselineDFS` and `modifiedDFS` -/

/-- Two-candidate step for `Matrix.baselineDFS` when `m₁` is locally admissible and its recursive
branch succeeds: `m₂` is never explored. -/
theorem baselineDFS_cons_two_of_admissible_of_isSome [NeZero n]
    {B : Fin n → Matrix (Fin d) (Fin d) L} {i : Fin d} {rest : List (Fin d)}
    {σ : Fin d → Option (Fin n)} {m₁ m₂ : Fin n}
    (hcands : candidateBlocks B i = [m₁, m₂]) (h₁ : IsLocalStepAdmissible B σ i m₁)
    (hs : ((baselineDFS B rest (Function.update σ i (some m₁))).1).isSome) :
    baselineDFS B (i :: rest) σ =
      ((baselineDFS B rest (Function.update σ i (some m₁))).1,
        fun k ↦ match k with
          | 0 => 1 | k' + 1 => (baselineDFS B rest (Function.update σ i (some m₁))).2 k') := by
  have hs' : ((baselineCandStep B (baselineDFS B rest) σ i m₁).1).isSome := by
    rw [baselineCandStep_of_admissible h₁]; exact hs
  rw [baselineDFS_cons, hcands]; dsimp only
  rw [firstSuccessTrace_cons_of_isSome hs', baselineCandStep_of_admissible h₁]

/-- Two-candidate step for `Matrix.baselineDFS` when `m₁` is locally admissible and fails with
`none`, while `m₂` is locally admissible: both recursive branches contribute to visit counts. -/
theorem baselineDFS_cons_two_of_admissible_of_eq_none_of_admissible [NeZero n]
    {B : Fin n → Matrix (Fin d) (Fin d) L} {i : Fin d} {rest : List (Fin d)}
    {σ : Fin d → Option (Fin n)} {m₁ m₂ : Fin n}
    (hcands : candidateBlocks B i = [m₁, m₂]) (h₁ : IsLocalStepAdmissible B σ i m₁)
    (hn : (baselineDFS B rest (Function.update σ i (some m₁))).1 = none)
    (h₂ : IsLocalStepAdmissible B σ i m₂) :
    baselineDFS B (i :: rest) σ =
      ((baselineDFS B rest (Function.update σ i (some m₂))).1,
        fun k ↦ match k with
          | 0 => 1
          | k' + 1 =>
            (baselineDFS B rest (Function.update σ i (some m₁))).2 k' +
              (baselineDFS B rest (Function.update σ i (some m₂))).2 k') := by
  have hn' : (baselineCandStep B (baselineDFS B rest) σ i m₁).1 = none := by
    rw [baselineCandStep_of_admissible h₁]; exact hn
  rw [baselineDFS_cons, hcands]; dsimp only
  rw [firstSuccessTrace_pair_of_eq_none hn', baselineCandStep_of_admissible h₁,
    baselineCandStep_of_admissible h₂]

/-- Two-candidate step for `Matrix.baselineDFS` when `m₁` is locally admissible and fails with
`none`, while `m₂` is locally inadmissible. -/
theorem baselineDFS_cons_two_of_admissible_of_eq_none_of_not_admissible [NeZero n]
    {B : Fin n → Matrix (Fin d) (Fin d) L} {i : Fin d} {rest : List (Fin d)}
    {σ : Fin d → Option (Fin n)} {m₁ m₂ : Fin n}
    (hcands : candidateBlocks B i = [m₁, m₂]) (h₁ : IsLocalStepAdmissible B σ i m₁)
    (hn : (baselineDFS B rest (Function.update σ i (some m₁))).1 = none)
    (h₂ : ¬ IsLocalStepAdmissible B σ i m₂) :
    baselineDFS B (i :: rest) σ =
      (none, fun k ↦ match k with
        | 0 => 1 | k' + 1 => (baselineDFS B rest (Function.update σ i (some m₁))).2 k') := by
  have hn' : (baselineCandStep B (baselineDFS B rest) σ i m₁).1 = none := by
    rw [baselineCandStep_of_admissible h₁]; exact hn
  rw [baselineDFS_cons, hcands]; dsimp only
  rw [firstSuccessTrace_pair_of_eq_none hn', baselineCandStep_of_admissible h₁,
    baselineCandStep_of_not_admissible h₂]; simp

/-- Two-candidate step for `Matrix.baselineDFS` when `m₁` is locally inadmissible and `m₂` is
locally admissible. -/
theorem baselineDFS_cons_two_of_not_admissible_of_admissible [NeZero n]
    {B : Fin n → Matrix (Fin d) (Fin d) L} {i : Fin d} {rest : List (Fin d)}
    {σ : Fin d → Option (Fin n)} {m₁ m₂ : Fin n}
    (hcands : candidateBlocks B i = [m₁, m₂]) (h₁ : ¬ IsLocalStepAdmissible B σ i m₁)
    (h₂ : IsLocalStepAdmissible B σ i m₂) :
    baselineDFS B (i :: rest) σ =
      ((baselineDFS B rest (Function.update σ i (some m₂))).1,
        fun k ↦ match k with
          | 0 => 1 | k' + 1 => (baselineDFS B rest (Function.update σ i (some m₂))).2 k') := by
  have hn' : (baselineCandStep B (baselineDFS B rest) σ i m₁).1 = none := by
    rw [baselineCandStep_of_not_admissible h₁]
  rw [baselineDFS_cons, hcands]; dsimp only
  rw [firstSuccessTrace_pair_of_eq_none hn', baselineCandStep_of_not_admissible h₁,
    baselineCandStep_of_admissible h₂]; simp

/-- Two-candidate step for `Matrix.baselineDFS` when both `m₁` and `m₂` are locally inadmissible:
returns `none` while counting only the current node at relative depth `0`. -/
theorem baselineDFS_cons_two_of_not_admissible_of_not_admissible [NeZero n]
    {B : Fin n → Matrix (Fin d) (Fin d) L} {i : Fin d} {rest : List (Fin d)}
    {σ : Fin d → Option (Fin n)} {m₁ m₂ : Fin n}
    (hcands : candidateBlocks B i = [m₁, m₂]) (h₁ : ¬ IsLocalStepAdmissible B σ i m₁)
    (h₂ : ¬ IsLocalStepAdmissible B σ i m₂) :
    baselineDFS B (i :: rest) σ = (none, fun k ↦ if k = 0 then 1 else 0) := by
  have hn' : (baselineCandStep B (baselineDFS B rest) σ i m₁).1 = none := by
    rw [baselineCandStep_of_not_admissible h₁]
  rw [baselineDFS_cons, hcands]; dsimp only
  rw [firstSuccessTrace_pair_of_eq_none hn', baselineCandStep_of_not_admissible h₁,
    baselineCandStep_of_not_admissible h₂]
  ext k; · rfl
  cases k <;> rfl

/-- Two-candidate step for `Matrix.modifiedDFS` when `m₁` is locally admissible, future-feasible,
and its recursive branch succeeds: `m₂` is never explored and no extra pruning is added. -/
theorem modifiedDFS_cons_two_of_admissible_of_feasible_of_isSome [NeZero n]
    {B : Fin n → Matrix (Fin d) (Fin d) L} {i : Fin d} {rest : List (Fin d)}
    {σ : Fin d → Option (Fin n)} {m₁ m₂ : Fin n}
    (hcands : candidateBlocks B i = [m₁, m₂]) (h₁ : IsLocalStepAdmissible B σ i m₁)
    (hf₁ : IsFutureFeasible B (Function.update σ i (some m₁)))
    (hs : ((modifiedDFS B rest (Function.update σ i (some m₁))).1).isSome) :
    modifiedDFS B (i :: rest) σ =
      ((modifiedDFS B rest (Function.update σ i (some m₁))).1,
        (fun k ↦ match k with
          | 0 => 1 | k' + 1 => (modifiedDFS B rest (Function.update σ i (some m₁))).2.1 k'),
        (modifiedDFS B rest (Function.update σ i (some m₁))).2.2) := by
  have hs' : ((modifiedCandStep B (modifiedDFS B rest) σ i m₁).1).isSome := by
    rw [modifiedCandStep_of_admissible_of_feasible h₁ hf₁]; exact hs
  rw [modifiedDFS_cons, hcands]; dsimp only
  rw [firstSuccessTrace_cons_of_isSome hs', modifiedCandStep_of_admissible_of_feasible h₁ hf₁]

/-- Two-candidate step for `Matrix.modifiedDFS` when `m₁` is locally admissible yet rejected by
`Matrix.IsFutureFeasible` (recording `+1` pruning event and `0` visited nodes), and `m₂` is both
locally admissible and future-feasible. -/
theorem modifiedDFS_cons_two_of_not_feasible_of_admissible_of_feasible [NeZero n]
    {B : Fin n → Matrix (Fin d) (Fin d) L} {i : Fin d} {rest : List (Fin d)}
    {σ : Fin d → Option (Fin n)} {m₁ m₂ : Fin n}
    (hcands : candidateBlocks B i = [m₁, m₂]) (h₁ : IsLocalStepAdmissible B σ i m₁)
    (hf₁ : ¬ IsFutureFeasible B (Function.update σ i (some m₁)))
    (h₂ : IsLocalStepAdmissible B σ i m₂)
    (hf₂ : IsFutureFeasible B (Function.update σ i (some m₂))) :
    modifiedDFS B (i :: rest) σ =
      ((modifiedDFS B rest (Function.update σ i (some m₂))).1,
        (fun k ↦ match k with
          | 0 => 1 | k' + 1 => (modifiedDFS B rest (Function.update σ i (some m₂))).2.1 k'),
        1 + (modifiedDFS B rest (Function.update σ i (some m₂))).2.2) := by
  have hn' : (modifiedCandStep B (modifiedDFS B rest) σ i m₁).1 = none := by
    rw [modifiedCandStep_of_admissible_of_not_feasible h₁ hf₁]
  rw [modifiedDFS_cons, hcands]; dsimp only
  rw [firstSuccessTrace_pair_of_eq_none hn',
    modifiedCandStep_of_admissible_of_not_feasible h₁ hf₁,
    modifiedCandStep_of_admissible_of_feasible h₂ hf₂]; simp

/-- Two-candidate step for `Matrix.modifiedDFS` when both `m₁` and `m₂` are locally
inadmissible. -/
theorem modifiedDFS_cons_two_of_not_admissible_of_not_admissible [NeZero n]
    {B : Fin n → Matrix (Fin d) (Fin d) L} {i : Fin d} {rest : List (Fin d)}
    {σ : Fin d → Option (Fin n)} {m₁ m₂ : Fin n}
    (hcands : candidateBlocks B i = [m₁, m₂]) (h₁ : ¬ IsLocalStepAdmissible B σ i m₁)
    (h₂ : ¬ IsLocalStepAdmissible B σ i m₂) :
    modifiedDFS B (i :: rest) σ = (none, (fun k ↦ if k = 0 then 1 else 0), 0) := by
  have hn' : (modifiedCandStep B (modifiedDFS B rest) σ i m₁).1 = none := by
    rw [modifiedCandStep_of_not_admissible h₁]
  rw [modifiedDFS_cons, hcands]; dsimp only
  rw [firstSuccessTrace_pair_of_eq_none hn', modifiedCandStep_of_not_admissible h₁,
    modifiedCandStep_of_not_admissible h₂]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  ext k; cases k <;> rfl

/-! #### Top-level search procedures and node-count metrics -/

/-- Complete baseline search procedure: checks `(blockConcat B).rank = d` and executes
`Matrix.baselineDFS` from the empty partial selection along `Matrix.failFirstOrder B`. -/
noncomputable def baselineSearch [NeZero n] (B : Fin n → Matrix (Fin d) (Fin d) L) :
    Option (Fin d → Fin n) :=
  if (blockConcat B).rank = d then (baselineDFS B (failFirstOrder B) (fun _ ↦ none)).1 else none

theorem baselineSearch_def [NeZero n] (B : Fin n → Matrix (Fin d) (Fin d) L) :
    baselineSearch B =
      if (blockConcat B).rank = d then
        (baselineDFS B (failFirstOrder B) (fun _ ↦ none)).1
      else none := rfl

/-- Complete reachability-aware search procedure: checks `(blockConcat B).rank = d` and executes
`Matrix.modifiedDFS` with future-rank pruning from the empty partial selection along
`Matrix.failFirstOrder B`. -/
noncomputable def modifiedSearch [NeZero n] (B : Fin n → Matrix (Fin d) (Fin d) L) :
    Option (Fin d → Fin n) :=
  if (blockConcat B).rank = d then (modifiedDFS B (failFirstOrder B) (fun _ ↦ none)).1 else none

theorem modifiedSearch_def [NeZero n] (B : Fin n → Matrix (Fin d) (Fin d) L) :
    modifiedSearch B =
      if (blockConcat B).rank = d then
        (modifiedDFS B (failFirstOrder B) (fun _ ↦ none)).1
      else none := rfl

/-- Number of recursive `DFS` calls visited at depth `ℓ` by `Matrix.baselineDFS` starting from the
root along `Matrix.failFirstOrder B`. -/
noncomputable def baselineVisitedByDepth [NeZero n] (B : Fin n → Matrix (Fin d) (Fin d) L)
    (ℓ : ℕ) : ℕ :=
  (baselineDFS B (failFirstOrder B) (fun _ ↦ none)).2 ℓ

theorem baselineVisitedByDepth_def [NeZero n] (B : Fin n → Matrix (Fin d) (Fin d) L) (ℓ : ℕ) :
    baselineVisitedByDepth B ℓ = (baselineDFS B (failFirstOrder B) (fun _ ↦ none)).2 ℓ := rfl

@[simp, grind =]
theorem baselineVisitedByDepth_zero [NeZero n] (B : Fin n → Matrix (Fin d) (Fin d) L) :
    baselineVisitedByDepth B 0 = 1 := baselineDFS_vis_zero B _ _

/-- `Matrix.baselineVisitedByDepth B ℓ` vanishes for every `ℓ > d`. -/
theorem baselineVisitedByDepth_eq_zero_of_lt [NeZero n] (B : Fin n → Matrix (Fin d) (Fin d) L)
    {ℓ : ℕ} (hℓ : d < ℓ) : baselineVisitedByDepth B ℓ = 0 :=
  baselineDFS_vis_eq_zero_of_length_lt B (failFirstOrder B) (fun _ ↦ none)
    ((length_failFirstOrder B).symm ▸ hℓ)

/-- Total number $N_{\mathrm{base}}$ of recursive `DFS` nodes visited across depths `0, …, d` by
the baseline search. -/
noncomputable def baselineVisitedNodes [NeZero n] (B : Fin n → Matrix (Fin d) (Fin d) L) : ℕ :=
  ∑ ℓ ∈ Finset.range (d + 1), baselineVisitedByDepth B ℓ

theorem baselineVisitedNodes_def [NeZero n] (B : Fin n → Matrix (Fin d) (Fin d) L) :
    baselineVisitedNodes B = ∑ ℓ ∈ Finset.range (d + 1), baselineVisitedByDepth B ℓ := rfl

/-- Number of recursive `DFS` calls visited at depth `ℓ` by `Matrix.modifiedDFS` starting from the
root along `Matrix.failFirstOrder B`. -/
noncomputable def modifiedVisitedByDepth [NeZero n] (B : Fin n → Matrix (Fin d) (Fin d) L)
    (ℓ : ℕ) : ℕ :=
  (modifiedDFS B (failFirstOrder B) (fun _ ↦ none)).2.1 ℓ

theorem modifiedVisitedByDepth_def [NeZero n] (B : Fin n → Matrix (Fin d) (Fin d) L) (ℓ : ℕ) :
    modifiedVisitedByDepth B ℓ = (modifiedDFS B (failFirstOrder B) (fun _ ↦ none)).2.1 ℓ := rfl

@[simp, grind =]
theorem modifiedVisitedByDepth_zero [NeZero n] (B : Fin n → Matrix (Fin d) (Fin d) L) :
    modifiedVisitedByDepth B 0 = 1 := modifiedDFS_vis_zero B _ _

/-- `Matrix.modifiedVisitedByDepth B ℓ` vanishes for every `ℓ > d`. -/
theorem modifiedVisitedByDepth_eq_zero_of_lt [NeZero n] (B : Fin n → Matrix (Fin d) (Fin d) L)
    {ℓ : ℕ} (hℓ : d < ℓ) : modifiedVisitedByDepth B ℓ = 0 :=
  modifiedDFS_vis_eq_zero_of_length_lt B (failFirstOrder B) (fun _ ↦ none)
    ((length_failFirstOrder B).symm ▸ hℓ)

/-- Total number $N_{\mathrm{future}}$ of recursive `DFS` nodes visited across depths `0, …, d` by
the reachability-aware search. -/
noncomputable def modifiedVisitedNodes [NeZero n] (B : Fin n → Matrix (Fin d) (Fin d) L) : ℕ :=
  ∑ ℓ ∈ Finset.range (d + 1), modifiedVisitedByDepth B ℓ

theorem modifiedVisitedNodes_def [NeZero n] (B : Fin n → Matrix (Fin d) (Fin d) L) :
    modifiedVisitedNodes B = ∑ ℓ ∈ Finset.range (d + 1), modifiedVisitedByDepth B ℓ := rfl

/-- Total number of future-rank pruning events recorded by `Matrix.modifiedDFS` starting from the
root along `Matrix.failFirstOrder B`. -/
noncomputable def modifiedPruningEvents [NeZero n] (B : Fin n → Matrix (Fin d) (Fin d) L) : ℕ :=
  (modifiedDFS B (failFirstOrder B) (fun _ ↦ none)).2.2

theorem modifiedPruningEvents_def [NeZero n] (B : Fin n → Matrix (Fin d) (Fin d) L) :
    modifiedPruningEvents B = (modifiedDFS B (failFirstOrder B) (fun _ ↦ none)).2.2 := rfl

end SearchProcedures

/-! ### Exactness, solution agreement, and actuator-scheduling specialization -/

section Correctness

variable {L : Type*} [Field L] {d n : ℕ}

private def DFSStateInv (B : Fin n → Matrix (Fin d) (Fin d) L)
    (rem : List (Fin d)) (σ : Fin d → Option (Fin n)) : Prop :=
  rem.Nodup ∧ (∀ i : Fin d, i ∈ rem ↔ σ i = none) ∧
    (∀ m : Fin n, partialBlockCount σ m ≤ blockQuota B m) ∧
    Module.finrank L (Submodule.span L (partialSelectedSet B σ)) + rem.length = d

private lemma dfsStateInv_root [NeZero n] (B : Fin n → Matrix (Fin d) (Fin d) L) :
    DFSStateInv B (failFirstOrder B) (fun _ ↦ none) :=
  ⟨nodup_failFirstOrder B, fun _ ↦ by simp,
    fun _ ↦ by rw [partialBlockCount_none]; exact Nat.zero_le _, by simp⟩

private lemma dfsStateInv_step {B : Fin n → Matrix (Fin d) (Fin d) L}
    {i : Fin d} {rest : List (Fin d)} {σ : Fin d → Option (Fin n)} {m : Fin n}
    (hinv : DFSStateInv B (i :: rest) σ) (hadm : IsLocalStepAdmissible B σ i m) :
    DFSStateInv B rest (Function.update σ i (some m)) := by
  rcases hinv with ⟨hnodup, hmem, hquota, hfin⟩
  have hi_none : σ i = none := (hmem i).mp List.mem_cons_self
  have hcons := List.nodup_cons.mp hnodup
  refine ⟨hcons.2, fun x ↦ ?_, fun m' ↦ ?_, ?_⟩
  · refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · have hne : x ≠ i := fun h ↦ hcons.1 (h ▸ hx)
      rw [Function.update_of_ne hne]
      exact (hmem x).mp (List.mem_cons_of_mem i hx)
    · have hne : x ≠ i := by rintro rfl; simp at hx
      rw [Function.update_of_ne hne] at hx
      exact (List.mem_cons.mp ((hmem x).mpr hx)).resolve_left hne
  · by_cases hmm : m = m'
    · subst hmm; rw [partialBlockCount_update_some_self hi_none m]; exact Nat.succ_le_of_lt hadm.1
    · rw [partialBlockCount_update_some_ne hi_none hmm]; exact hquota m'
  · let W := Submodule.span L (partialSelectedSet B σ)
    have hv0 : (B m).col i ≠ 0 := fun h0 ↦ hadm.2 (h0 ▸ W.zero_mem)
    have hdisj : Disjoint (L ∙ (B m).col i) W := by
      rw [Submodule.disjoint_def]
      intro x hx1 hx2
      rcases Submodule.mem_span_singleton.mp hx1 with ⟨c, rfl⟩
      by_cases hc : c = 0
      · simp [hc]
      · exact absurd ((Submodule.smul_mem_iff W hc).mp hx2) hadm.2
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq (L ∙ (B m).col i) W
    rw [disjoint_iff.mp hdisj, finrank_bot, add_zero, finrank_span_singleton hv0] at hsup
    rw [partialSelectedSet_update_some B hi_none m, Submodule.span_insert, hsup]
    have hlen : Module.finrank L W + (rest.length + 1) = d := hfin
    omega

private lemma baselineDFS_sound [NeZero n] {B : Fin n → Matrix (Fin d) (Fin d) L} :
    ∀ (rem : List (Fin d)) {σ : Fin d → Option (Fin n)} {j : Fin d → Fin n},
      DFSStateInv B rem σ → (baselineDFS B rem σ).1 = some j →
      ExtendsPartial σ j ∧ IsCompatibleRepBasis B j
  | [], σ, j, hinv, hj => by
    rw [baselineDFS_nil, Option.some.injEq] at hj; subst hj
    have hsome : ∀ i : Fin d, ∃ m : Fin n, σ i = some m := fun i ↦
      Option.ne_none_iff_exists'.mp fun hnone ↦ List.not_mem_nil ((hinv.2.1 i).mpr hnone)
    have hext : ExtendsPartial σ (fun i ↦ (σ i).getD (trimLevel B)) := by
      rw [extendsPartial_iff]; intro i m hm; simp [hm]
    have hsel : partialSelectedSet B σ =
        Set.range (repCol B (fun i ↦ (σ i).getD (trimLevel B))) := by
      ext v
      simp only [mem_partialSelectedSet_iff, Set.mem_range, repCol_def]
      constructor
      · rintro ⟨i, m, hm, rfl⟩; exact ⟨i, by simp [hm]⟩
      · rintro ⟨i, rfl⟩; rcases hsome i with ⟨m, hm⟩; exact ⟨i, m, hm, by simp [hm]⟩
    have hspan : Submodule.span L (Set.range (repCol B (fun i ↦ (σ i).getD (trimLevel B)))) =
        ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      have hfin := hinv.2.2.2
      simp only [List.length_nil, add_zero] at hfin
      rw [← hsel, hfin, Module.finrank_fin_fun]
    have hb : IsRepBasis B (fun i ↦ (σ i).getD (trimLevel B)) :=
      isRepBasis_iff_span_eq_top.mpr hspan
    refine ⟨hext, isCompatibleRepBasis_of_card_le_blockQuota hb fun k ↦ ?_⟩
    have hcard :
        (Finset.univ.filter fun i : Fin d ↦ (σ i).getD (trimLevel B) = k).card =
          partialBlockCount σ k := by
      rw [partialBlockCount_def]; congr 1; ext i; rcases hsome i with ⟨m, hm⟩; simp [hm]
    rw [hcard]; exact hinv.2.2.1 k
  | i :: rest, σ, j, hinv, hj => by
    rw [baselineDFS_cons] at hj
    rcases exists_mem_of_firstSuccessTrace_fst_eq_some hj with ⟨m, _, hstep⟩
    by_cases hadm : IsLocalStepAdmissible B σ i m
    · rw [baselineCandStep_of_admissible hadm] at hstep
      have hi_none : σ i = none := (hinv.2.1 i).mp List.mem_cons_self
      rcases baselineDFS_sound rest (dfsStateInv_step hinv hadm) hstep with ⟨hext', hc⟩
      exact ⟨((extendsPartial_update_some_iff hi_none m j).mp hext').1, hc⟩
    · rw [baselineCandStep_of_not_admissible hadm] at hstep; cases hstep

private lemma baselineDFS_complete [NeZero n] {B : Fin n → Matrix (Fin d) (Fin d) L} :
    ∀ (rem : List (Fin d)) {σ : Fin d → Option (Fin n)} {j : Fin d → Fin n},
      DFSStateInv B rem σ → ExtendsPartial σ j → IsCompatibleRepBasis B j →
      ((baselineDFS B rem σ).1).isSome
  | [], _, _, _, _, _ => by simp
  | i :: rest, σ, j, hinv, hext, hc => by
    have hi_none : σ i = none := (hinv.2.1 i).mp List.mem_cons_self
    let m : Fin n := j i
    have hm_cands : m ∈ candidateBlocks B i := mem_candidateBlocks_iff.mpr
      ⟨trimLevel_le_of_isCompatibleRepBasis hc i,
        by simpa [repCol_def, m] using repCol_ne_zero_of_isRepBasis hc.isRepBasis i⟩
    have hquota : partialBlockCount σ m < blockQuota B m := by
      rw [← card_eq_blockQuota_of_isCompatibleRepBasis hc m, partialBlockCount_def]
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨i, by simp [m], by simp [hi_none]⟩
      · exact fun x hx ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ x, hext x m (Finset.mem_filter.mp hx).2⟩
    have hindep : (B m).col i ∉ Submodule.span L (partialSelectedSet B σ) := by
      intro hmem
      have hsub : partialSelectedSet B σ ⊆ repCol B j '' ({i}ᶜ : Set (Fin d)) := by
        rintro v hv
        rcases mem_partialSelectedSet_iff.mp hv with ⟨x, m', hσx, rfl⟩
        have hne : x ≠ i := by rintro rfl; rw [hi_none] at hσx; cases hσx
        exact ⟨x, hne, by rw [repCol_def, hext x m' hσx]⟩
      exact (LinearIndependent.notMem_span_image hc.isRepBasis.linearIndependent
        (by simp : i ∉ ({i}ᶜ : Set (Fin d)))) (Submodule.span_mono hsub hmem)
    have hadm : IsLocalStepAdmissible B σ i m := ⟨hquota, hindep⟩
    have hext' : ExtendsPartial (Function.update σ i (some m)) j :=
      (extendsPartial_update_some_iff hi_none m j).mpr ⟨hext, rfl⟩
    have hrec := baselineDFS_complete rest (dfsStateInv_step hinv hadm) hext' hc
    rw [baselineDFS_cons, firstSuccessTrace_fst_isSome_iff]
    exact ⟨m, hm_cands, by rw [baselineCandStep_of_admissible hadm]; exact hrec⟩

private lemma modifiedDFS_fst_eq_and_vis_le [NeZero n] {B : Fin n → Matrix (Fin d) (Fin d) L} :
    ∀ (rem : List (Fin d)) {σ : Fin d → Option (Fin n)},
      DFSStateInv B rem σ →
      (modifiedDFS B rem σ).1 = (baselineDFS B rem σ).1 ∧
        ∀ k : ℕ, (modifiedDFS B rem σ).2.1 k ≤ (baselineDFS B rem σ).2 k
  | [], _, _ => ⟨rfl, fun _ ↦ le_rfl⟩
  | i :: rest, σ, hinv => by
    have hstep :
        ∀ m ∈ candidateBlocks B i,
          (modifiedCandStep B (modifiedDFS B rest) σ i m).1 =
              (baselineCandStep B (baselineDFS B rest) σ i m).1 ∧
            ∀ k : ℕ,
              (modifiedCandStep B (modifiedDFS B rest) σ i m).2.1 k ≤
                (baselineCandStep B (baselineDFS B rest) σ i m).2.1 k := by
      intro m _
      by_cases hadm : IsLocalStepAdmissible B σ i m
      · have hinv' := dfsStateInv_step hinv hadm
        rcases modifiedDFS_fst_eq_and_vis_le rest hinv' with ⟨hfst_rec, hvis_rec⟩
        by_cases hf : IsFutureFeasible B (Function.update σ i (some m))
        · rw [modifiedCandStep_of_admissible_of_feasible hadm hf,
            baselineCandStep_of_admissible hadm]
          exact ⟨hfst_rec, hvis_rec⟩
        · rw [modifiedCandStep_of_admissible_of_not_feasible hadm hf,
            baselineCandStep_of_admissible hadm]
          refine ⟨?_, fun _ ↦ Nat.zero_le _⟩
          dsimp; symm
          rw [Option.eq_none_iff_forall_not_mem]
          intro j hj
          rcases baselineDFS_sound rest hinv' hj with ⟨hext', hc⟩
          exact hf (isFutureFeasible_of_extends_isCompatibleRepBasis hext' hc)
      · rw [modifiedCandStep_of_not_admissible hadm, baselineCandStep_of_not_admissible hadm]
        exact ⟨rfl, fun _ ↦ le_rfl⟩
    rw [modifiedDFS_cons, baselineDFS_cons]
    refine ⟨firstSuccessTrace_fst_congr fun m hm ↦ (hstep m hm).1, fun k ↦ ?_⟩
    cases k with
    | zero => exact le_rfl
    | succ k' =>
      exact firstSuccessTrace_vis_le_of_fst_eq
        (fun m hm ↦ (hstep m hm).1) (fun m hm ↦ (hstep m hm).2 k')

/-- Reachability-aware pruning never alters the returned solution: `Matrix.modifiedSearch` and
`Matrix.baselineSearch` return the exact same `Option (Fin d → Fin n)` on every input `B`. -/
theorem modifiedSearch_eq_baselineSearch [NeZero n] (B : Fin n → Matrix (Fin d) (Fin d) L) :
    modifiedSearch B = baselineSearch B := by
  rw [modifiedSearch_def, baselineSearch_def,
    (modifiedDFS_fst_eq_and_vis_le (failFirstOrder B) (dfsStateInv_root B)).1]

/-- Soundness of `Matrix.baselineSearch`: if `baselineSearch B = some j`, then `j` is a compatible
basis of representatives for `B`. -/
theorem isCompatibleRepBasis_of_baselineSearch_eq_some [NeZero n]
    {B : Fin n → Matrix (Fin d) (Fin d) L} {j : Fin d → Fin n}
    (h : baselineSearch B = some j) : IsCompatibleRepBasis B j := by
  rw [baselineSearch_def] at h
  split_ifs at h with hrank
  exact (baselineDFS_sound (failFirstOrder B) (dfsStateInv_root B) h).2

/-- Soundness of `Matrix.modifiedSearch`: if `modifiedSearch B = some j`, then `j` is a compatible
basis of representatives for `B`. -/
theorem isCompatibleRepBasis_of_modifiedSearch_eq_some [NeZero n]
    {B : Fin n → Matrix (Fin d) (Fin d) L} {j : Fin d → Fin n}
    (h : modifiedSearch B = some j) : IsCompatibleRepBasis B j := by
  rw [modifiedSearch_eq_baselineSearch] at h
  exact isCompatibleRepBasis_of_baselineSearch_eq_some h

/-- Exactness of `Matrix.baselineSearch`: the baseline algorithm returns a compatible basis of
representatives if and only if one exists. -/
theorem baselineSearch_isSome_iff_exists_isCompatibleRepBasis [NeZero n]
    (B : Fin n → Matrix (Fin d) (Fin d) L) :
    (baselineSearch B).isSome ↔ ∃ j, IsCompatibleRepBasis B j := by
  constructor
  · intro h
    rcases Option.isSome_iff_exists.mp h with ⟨j, hj⟩
    exact ⟨j, isCompatibleRepBasis_of_baselineSearch_eq_some hj⟩
  · rintro ⟨j, hj⟩
    have hrank : (blockConcat B).rank = d := rank_blockConcat_eq_of_isRepBasis hj.isRepBasis
    rw [baselineSearch_def]; split_ifs
    exact baselineDFS_complete (failFirstOrder B) (dfsStateInv_root B) (extendsPartial_none j) hj

/-- Exactness of `Matrix.modifiedSearch`: the reachability-aware algorithm returns a compatible
basis of representatives if and only if one exists. -/
theorem modifiedSearch_isSome_iff_exists_isCompatibleRepBasis [NeZero n]
    (B : Fin n → Matrix (Fin d) (Fin d) L) :
    (modifiedSearch B).isSome ↔ ∃ j, IsCompatibleRepBasis B j := by
  rw [modifiedSearch_eq_baselineSearch, baselineSearch_isSome_iff_exists_isCompatibleRepBasis]

/-- `Matrix.baselineSearch B` returns `none` if and only if no compatible basis of representatives
exists. -/
theorem baselineSearch_eq_none_iff_not_exists_isCompatibleRepBasis [NeZero n]
    (B : Fin n → Matrix (Fin d) (Fin d) L) :
    baselineSearch B = none ↔ ¬ ∃ j, IsCompatibleRepBasis B j := by
  rw [← Option.not_isSome_iff_eq_none, baselineSearch_isSome_iff_exists_isCompatibleRepBasis]

/-- `Matrix.modifiedSearch B` returns `none` if and only if no compatible basis of representatives
exists. -/
theorem modifiedSearch_eq_none_iff_not_exists_isCompatibleRepBasis [NeZero n]
    (B : Fin n → Matrix (Fin d) (Fin d) L) :
    modifiedSearch B = none ↔ ¬ ∃ j, IsCompatibleRepBasis B j := by
  rw [modifiedSearch_eq_baselineSearch, baselineSearch_eq_none_iff_not_exists_isCompatibleRepBasis]

/-- Unconditional soundness of `Matrix.baselineSearch` on `reachabilitySlotBlock A G N`: any
returned schedule `τ` is reachability-profile preserving. -/
theorem isReachabilityProfilePreserving_of_baselineSearch_eq_some {N : ℕ} [NeZero N]
    {A G : Matrix (Fin d) (Fin d) L} {τ : Fin d → Fin N}
    (h : baselineSearch (reachabilitySlotBlock A G N) = some τ) :
    IsReachabilityProfilePreserving A G τ := by
  have hc := isCompatibleRepBasis_of_baselineSearch_eq_some h
  have hreach := rank_blockConcat_eq_of_isRepBasis hc.isRepBasis
  exact (isReachabilityProfilePreserving_iff_isCompatibleRepBasis hreach τ).mpr hc

/-- Unconditional terminal-controllability soundness of `Matrix.baselineSearch` on
`reachabilitySlotBlock A G N`. -/
theorem isTerminallyControllable_of_baselineSearch_eq_some {N : ℕ} [NeZero N]
    {A G : Matrix (Fin d) (Fin d) L} {τ : Fin d → Fin N}
    (h : baselineSearch (reachabilitySlotBlock A G N) = some τ) :
    IsTerminallyControllable A G τ :=
  isTerminallyControllable_iff_isRepBasis.mpr
    (isCompatibleRepBasis_of_baselineSearch_eq_some h).isRepBasis

/-- Unconditional soundness of `Matrix.modifiedSearch` on `reachabilitySlotBlock A G N`: any
returned schedule `τ` is reachability-profile preserving. -/
theorem isReachabilityProfilePreserving_of_modifiedSearch_eq_some {N : ℕ} [NeZero N]
    {A G : Matrix (Fin d) (Fin d) L} {τ : Fin d → Fin N}
    (h : modifiedSearch (reachabilitySlotBlock A G N) = some τ) :
    IsReachabilityProfilePreserving A G τ := by
  rw [modifiedSearch_eq_baselineSearch] at h
  exact isReachabilityProfilePreserving_of_baselineSearch_eq_some h

/-- Unconditional terminal-controllability soundness of `Matrix.modifiedSearch` on
`reachabilitySlotBlock A G N`. -/
theorem isTerminallyControllable_of_modifiedSearch_eq_some {N : ℕ} [NeZero N]
    {A G : Matrix (Fin d) (Fin d) L} {τ : Fin d → Fin N}
    (h : modifiedSearch (reachabilitySlotBlock A G N) = some τ) :
    IsTerminallyControllable A G τ := by
  rw [modifiedSearch_eq_baselineSearch] at h
  exact isTerminallyControllable_of_baselineSearch_eq_some h

/-- Under finite-horizon reachability `(blockConcat (reachabilitySlotBlock A G N)).rank = d`,
`Matrix.baselineSearch` on `reachabilitySlotBlock A G N` succeeds if and only if a
reachability-profile preserving single-use actuator schedule exists. -/
theorem baselineSearch_reachabilitySlotBlock_isSome_iff {N : ℕ} [NeZero N]
    {A G : Matrix (Fin d) (Fin d) L}
    (hreach : (blockConcat (reachabilitySlotBlock A G N)).rank = d) :
    (baselineSearch (reachabilitySlotBlock A G N)).isSome ↔
      ∃ τ : Fin d → Fin N, IsReachabilityProfilePreserving A G τ := by
  rw [baselineSearch_isSome_iff_exists_isCompatibleRepBasis]
  exact exists_congr fun τ ↦
    (isReachabilityProfilePreserving_iff_isCompatibleRepBasis hreach τ).symm

/-- Under finite-horizon reachability `(blockConcat (reachabilitySlotBlock A G N)).rank = d`,
`Matrix.modifiedSearch` on `reachabilitySlotBlock A G N` succeeds if and only if a
reachability-profile preserving single-use actuator schedule exists. -/
theorem modifiedSearch_reachabilitySlotBlock_isSome_iff {N : ℕ} [NeZero N]
    {A G : Matrix (Fin d) (Fin d) L}
    (hreach : (blockConcat (reachabilitySlotBlock A G N)).rank = d) :
    (modifiedSearch (reachabilitySlotBlock A G N)).isSome ↔
      ∃ τ : Fin d → Fin N, IsReachabilityProfilePreserving A G τ := by
  rw [modifiedSearch_eq_baselineSearch, baselineSearch_reachabilitySlotBlock_isSome_iff hreach]

/-- Unconditional control equivalence: `Matrix.modifiedSearch` on `reachabilitySlotBlock A G N`
succeeds if and only if there exists a single-use actuator schedule that is both terminally
controllable and reachability-profile preserving. -/
theorem modifiedSearch_reachabilitySlotBlock_isSome_iff_terminallyControllable_and
    {N : ℕ} [NeZero N] (A G : Matrix (Fin d) (Fin d) L) :
    (modifiedSearch (reachabilitySlotBlock A G N)).isSome ↔
      ∃ τ : Fin d → Fin N,
        IsTerminallyControllable A G τ ∧ IsReachabilityProfilePreserving A G τ := by
  constructor
  · intro h
    rcases Option.isSome_iff_exists.mp h with ⟨τ, hτ⟩
    exact ⟨τ, isTerminallyControllable_of_modifiedSearch_eq_some hτ,
      isReachabilityProfilePreserving_of_modifiedSearch_eq_some hτ⟩
  · rintro ⟨τ, htc, hprof⟩
    have hreach : (blockConcat (reachabilitySlotBlock A G N)).rank = d :=
      rank_blockConcat_eq_of_isRepBasis (isTerminallyControllable_iff_isRepBasis.mp htc)
    exact (modifiedSearch_reachabilitySlotBlock_isSome_iff hreach).mpr ⟨τ, hprof⟩

/-- Unconditional control equivalence for `Matrix.baselineSearch` on
`reachabilitySlotBlock A G N`. -/
theorem baselineSearch_reachabilitySlotBlock_isSome_iff_terminallyControllable_and
    {N : ℕ} [NeZero N] (A G : Matrix (Fin d) (Fin d) L) :
    (baselineSearch (reachabilitySlotBlock A G N)).isSome ↔
      ∃ τ : Fin d → Fin N,
        IsTerminallyControllable A G τ ∧ IsReachabilityProfilePreserving A G τ := by
  rw [← modifiedSearch_eq_baselineSearch,
    modifiedSearch_reachabilitySlotBlock_isSome_iff_terminallyControllable_and]

end Correctness

/-! ### Search-tree monotonicity and combinatorial complexity bounds -/

section ComplexityBounds

variable {L : Type*} [Field L] {d n : ℕ} [NeZero n]

/-- Future-rank pruning never increases the number of visited nodes at any depth `ℓ`:
`modifiedVisitedByDepth B ℓ ≤ baselineVisitedByDepth B ℓ`. -/
theorem modifiedVisitedByDepth_le_baselineVisitedByDepth
    (B : Fin n → Matrix (Fin d) (Fin d) L) (ℓ : ℕ) :
    modifiedVisitedByDepth B ℓ ≤ baselineVisitedByDepth B ℓ :=
  (modifiedDFS_fst_eq_and_vis_le (failFirstOrder B) (dfsStateInv_root B)).2 ℓ

/-- Future-rank pruning never increases the total number of visited nodes:
`modifiedVisitedNodes B ≤ baselineVisitedNodes B`. -/
theorem modifiedVisitedNodes_le_baselineVisitedNodes (B : Fin n → Matrix (Fin d) (Fin d) L) :
    modifiedVisitedNodes B ≤ baselineVisitedNodes B :=
  Finset.sum_le_sum fun ℓ _ ↦ modifiedVisitedByDepth_le_baselineVisitedByDepth B ℓ

private lemma baselineDFS_vis_le_prod_take (B : Fin n → Matrix (Fin d) (Fin d) L) :
    ∀ (rem : List (Fin d)) (σ : Fin d → Option (Fin n)) (ℓ : ℕ),
      (baselineDFS B rem σ).2 ℓ ≤
        ((rem.take ℓ).map fun i ↦ (candidateList B i).length).prod
  | _, _, 0 => by simp
  | [], σ, ℓ + 1 => by
    rw [baselineDFS_vis_eq_zero_of_length_lt B [] σ (Nat.succ_pos ℓ)]
    exact Nat.zero_le _
  | i :: rest, σ, ℓ + 1 => by
    rw [baselineDFS_cons]
    simp only [List.take_succ_cons, List.map_cons, List.prod_cons]
    rw [length_candidateList]
    refine firstSuccessTrace_vis_le_length_mul fun m _ ↦ ?_
    by_cases ha : IsLocalStepAdmissible B σ i m
    · rw [baselineCandStep_of_admissible ha]; dsimp only
      exact baselineDFS_vis_le_prod_take B rest (Function.update σ i (some m)) ℓ
    · rw [baselineCandStep_of_not_admissible ha]; exact Nat.zero_le _

private lemma list_prod_map_take_eq_finset_prod {α : Type*} (f : α → ℕ) :
    ∀ (l : List α) {ℓ : ℕ} (hℓ : ℓ ≤ l.length),
      ((l.take ℓ).map f).prod =
        ∏ q : Fin ℓ, f (l[q.val]'(Nat.lt_of_lt_of_le q.isLt hℓ))
  | _, 0, _ => by simp
  | [], ℓ + 1, hℓ => by simp at hℓ
  | a :: l, ℓ + 1, hℓ => by
    have hℓ' : ℓ ≤ l.length := Nat.le_of_succ_le_succ hℓ
    simp only [List.take_succ_cons, List.map_cons, List.prod_cons]
    rw [list_prod_map_take_eq_finset_prod f l hℓ', Fin.prod_univ_succ]; rfl

/-- Combinatorial upper bound on nodes visited at depth `ℓ` by `Matrix.baselineDFS`: at most the
product $\prod_{q=1}^\ell \#L_{i_q}$ of the first `ℓ` ordered candidate-list lengths. -/
theorem baselineVisitedByDepth_le_prod (B : Fin n → Matrix (Fin d) (Fin d) L) (ℓ : ℕ) :
    baselineVisitedByDepth B ℓ ≤
      (((failFirstOrder B).take ℓ).map fun i ↦ (candidateList B i).length).prod :=
  baselineDFS_vis_le_prod_take B (failFirstOrder B) (fun _ ↦ none) ℓ

/-- Indexed `Finset.prod` form of the depth-`ℓ` node bound for `Matrix.baselineVisitedByDepth` when
`ℓ ≤ d`. -/
theorem baselineVisitedByDepth_le_finset_prod (B : Fin n → Matrix (Fin d) (Fin d) L) {ℓ : ℕ}
    (hℓ : ℓ ≤ d) :
    baselineVisitedByDepth B ℓ ≤
      ∏ q : Fin ℓ,
        (candidateList B ((failFirstOrder B)[q.val]'(by
          rw [length_failFirstOrder]; exact lt_of_lt_of_le q.isLt hℓ))).length := by
  have hℓ' : ℓ ≤ (failFirstOrder B).length := by rwa [length_failFirstOrder]
  rw [← list_prod_map_take_eq_finset_prod (fun i ↦ (candidateList B i).length)
    (failFirstOrder B) hℓ']
  exact baselineVisitedByDepth_le_prod B ℓ

/-- Combinatorial upper bound on nodes visited at depth `ℓ` by `Matrix.modifiedDFS`. -/
theorem modifiedVisitedByDepth_le_prod (B : Fin n → Matrix (Fin d) (Fin d) L) (ℓ : ℕ) :
    modifiedVisitedByDepth B ℓ ≤
      (((failFirstOrder B).take ℓ).map fun i ↦ (candidateList B i).length).prod :=
  (modifiedVisitedByDepth_le_baselineVisitedByDepth B ℓ).trans (baselineVisitedByDepth_le_prod B ℓ)

/-- Indexed `Finset.prod` form of the depth-`ℓ` node bound for `Matrix.modifiedVisitedByDepth` when
`ℓ ≤ d`. -/
theorem modifiedVisitedByDepth_le_finset_prod (B : Fin n → Matrix (Fin d) (Fin d) L) {ℓ : ℕ}
    (hℓ : ℓ ≤ d) :
    modifiedVisitedByDepth B ℓ ≤
      ∏ q : Fin ℓ,
        (candidateList B ((failFirstOrder B)[q.val]'(by
          rw [length_failFirstOrder]; exact lt_of_lt_of_le q.isLt hℓ))).length :=
  (modifiedVisitedByDepth_le_baselineVisitedByDepth B ℓ).trans
    (baselineVisitedByDepth_le_finset_prod B hℓ)

private lemma range_succ_eq_insert_zero_Icc (d : ℕ) :
    Finset.range (d + 1) = insert 0 (Finset.Icc 1 d) := by
  ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega

/-- Root-plus-depths decomposition $N_{\mathrm{base}} = 1 + \sum_{\ell=1}^d N_\ell$ of
`Matrix.baselineVisitedNodes`. -/
theorem baselineVisitedNodes_eq_one_add_sum_Icc (B : Fin n → Matrix (Fin d) (Fin d) L) :
    baselineVisitedNodes B = 1 + ∑ ℓ ∈ Finset.Icc 1 d, baselineVisitedByDepth B ℓ := by
  rw [baselineVisitedNodes_def, range_succ_eq_insert_zero_Icc,
    Finset.sum_insert (by simp), baselineVisitedByDepth_zero]

/-- Root-plus-depths decomposition $N_{\mathrm{future}} = 1 + \sum_{\ell=1}^d N_\ell$ of
`Matrix.modifiedVisitedNodes`. -/
theorem modifiedVisitedNodes_eq_one_add_sum_Icc (B : Fin n → Matrix (Fin d) (Fin d) L) :
    modifiedVisitedNodes B = 1 + ∑ ℓ ∈ Finset.Icc 1 d, modifiedVisitedByDepth B ℓ := by
  rw [modifiedVisitedNodes_def, range_succ_eq_insert_zero_Icc,
    Finset.sum_insert (by simp), modifiedVisitedByDepth_zero]

/-- Worst-case total node bound $N_{\mathrm{base}} \le 1 + \sum_{\ell=1}^d \prod_{q=1}^\ell N_{i_q}$
for `Matrix.baselineVisitedNodes`. -/
theorem baselineVisitedNodes_le_one_add_sum_prod (B : Fin n → Matrix (Fin d) (Fin d) L) :
    baselineVisitedNodes B ≤
      1 + ∑ ℓ ∈ Finset.Icc 1 d,
        (((failFirstOrder B).take ℓ).map fun i ↦ (candidateList B i).length).prod := by
  rw [baselineVisitedNodes_eq_one_add_sum_Icc]
  exact Nat.add_le_add_left (Finset.sum_le_sum fun ℓ _ ↦ baselineVisitedByDepth_le_prod B ℓ) 1

/-- Worst-case total node bound for `Matrix.baselineVisitedNodes` written with indexed `Finset.prod`
over depths $\ell = 1, \ldots, d$ (`ℓ : Fin d` representing depth `ℓ.val + 1`). -/
theorem baselineVisitedNodes_le_one_add_sum_finset_prod (B : Fin n → Matrix (Fin d) (Fin d) L) :
    baselineVisitedNodes B ≤
      1 + ∑ ℓ : Fin d,
        ∏ q : Fin (ℓ.val + 1),
          (candidateList B ((failFirstOrder B)[q.val]'(by
            rw [length_failFirstOrder]; exact lt_of_lt_of_le q.isLt ℓ.isLt))).length := by
  refine (baselineVisitedNodes_le_one_add_sum_prod B).trans (Nat.add_le_add_left ?_ 1)
  have hbij :
      (∑ ℓ ∈ Finset.Icc 1 d,
          (((failFirstOrder B).take ℓ).map fun i ↦ (candidateList B i).length).prod) =
        ∑ ℓ : Fin d,
          (((failFirstOrder B).take (ℓ.val + 1)).map fun i ↦ (candidateList B i).length).prod := by
    symm
    refine Finset.sum_bij (fun (ℓ : Fin d) _ ↦ ℓ.val + 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · exact fun ℓ _ ↦ Finset.mem_Icc.mpr ⟨by omega, ℓ.isLt⟩
    · exact fun _ _ _ _ h ↦ Fin.ext (by omega)
    · intro k hk
      rcases Finset.mem_Icc.mp hk with ⟨_, _⟩
      exact ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
  rw [hbij]
  refine Finset.sum_le_sum fun ℓ _ ↦ ?_
  have hℓ : ℓ.val + 1 ≤ (failFirstOrder B).length := by rw [length_failFirstOrder]; exact ℓ.isLt
  rw [list_prod_map_take_eq_finset_prod (fun i ↦ (candidateList B i).length)
    (failFirstOrder B) hℓ]

/-- Worst-case total node bound $N_{\mathrm{future}} \le 1 + \sum_{\ell=1}^d \prod_{q=1}^\ell
N_{i_q}$ for `Matrix.modifiedVisitedNodes`. -/
theorem modifiedVisitedNodes_le_one_add_sum_prod (B : Fin n → Matrix (Fin d) (Fin d) L) :
    modifiedVisitedNodes B ≤
      1 + ∑ ℓ ∈ Finset.Icc 1 d,
        (((failFirstOrder B).take ℓ).map fun i ↦ (candidateList B i).length).prod :=
  (modifiedVisitedNodes_le_baselineVisitedNodes B).trans
    (baselineVisitedNodes_le_one_add_sum_prod B)

/-- Worst-case total node bound for `Matrix.modifiedVisitedNodes` written with indexed
`Finset.prod`. -/
theorem modifiedVisitedNodes_le_one_add_sum_finset_prod (B : Fin n → Matrix (Fin d) (Fin d) L) :
    modifiedVisitedNodes B ≤
      1 + ∑ ℓ : Fin d,
        ∏ q : Fin (ℓ.val + 1),
          (candidateList B ((failFirstOrder B)[q.val]'(by
            rw [length_failFirstOrder]; exact lt_of_lt_of_le q.isLt ℓ.isLt))).length :=
  (modifiedVisitedNodes_le_baselineVisitedNodes B).trans
    (baselineVisitedNodes_le_one_add_sum_finset_prod B)

end ComplexityBounds

end Papers.arxiv_2610_03353
