module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Martínez, Iker Malaina,
   "Wythoff-Fibonacci Sequences and a Perturbed Greedy Almost-involution",
   arXiv:2607.00814 (v1, 2026-07-01), https://arxiv.org/abs/2607.00814v1. Original paper
   copyright (c) 2026 Luis Martínez, Iker Malaina, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5
   of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement
   by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_00814.DifferencePartition

/-!
# Main Inductive Characterization Theorem for `q⋆_j`

This module proves Theorem 3.1 of Martínez and Malaina (`arXiv:2607.00814v1`,
Section 3) under standard Lean axioms, establishing by strong induction on $j \ge 6$ the exact
identities for $W^\star_j$, $n^\star(j)$, $S^\star_j \cap \mathbb{Z}_{\ge 0}$, and $q^\star_j$.

## Main declarations

* `Papers.arxiv_2607_00814.four_le_perturbedGreedyLowerBound`: lower bound $4 \le m^\star(j)$ for
  all $j \ge 6$, guarding all natural-number subtractions $m^\star(j) - 1$ and $m^\star(j) - 2$.
* `Papers.arxiv_2607_00814.perturbedGreedyShiftSet_eq_Icc`: part (i),
  $W^\star_j = \{m^\star(j), \dots, M^\star(j)\}$ for $j \ge 6$.
* `Papers.arxiv_2607_00814.perturbedGreedyPrefixLimit_eq`,
  `Papers.arxiv_2607_00814.intCast_perturbedGreedyPrefixLimit_eq`: parts (ii)–(iv),
  $n^\star(j) = m^\star(j) - 2$ on $T^\star_1$, $m^\star(j) - 1$ on $T^\star_2$, and $m^\star(j)$
  on $T^\star_3$ for $j \ge 6$.
* `Papers.arxiv_2607_00814.perturbedGreedyExcludedSet_inter_nonneg`,
  `Papers.arxiv_2607_00814.perturbedGreedyExcludedSet_inter_Ici_zero`: part (v), characterizing
  $S^\star_j \cap \mathbb{Z}_{\ge 0}$ both on $\mathbb{N}$ and as an explicit `Set ℤ` identity.
* `Papers.arxiv_2607_00814.perturbedGreedySeq_ge_six`,
  `Papers.arxiv_2607_00814.intCast_perturbedGreedySeq_ge_six`,
  `Papers.arxiv_2607_00814.perturbedGreedySeq_eq_formula`: part (vi) and combined Theorem 3.1.

## Source correspondence

* Theorem 3.1 (`\label{propqsj}`, `paper.tex`, lines 182–193 and
  238–253):
  `Papers.arxiv_2607_00814.perturbedGreedyShiftSet_eq_Icc`,
  `Papers.arxiv_2607_00814.perturbedGreedyPrefixLimit_eq`,
  `Papers.arxiv_2607_00814.intCast_perturbedGreedyPrefixLimit_eq`,
  `Papers.arxiv_2607_00814.perturbedGreedyExcludedSet_inter_nonneg`,
  `Papers.arxiv_2607_00814.perturbedGreedyExcludedSet_inter_Ici_zero`,
  `Papers.arxiv_2607_00814.perturbedGreedySeq_ge_six`,
  `Papers.arxiv_2607_00814.intCast_perturbedGreedySeq_ge_six`,
  `Papers.arxiv_2607_00814.perturbedGreedySeq_eq_formula`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_00814

section StructureTheorem

/-- Lower bound $4 \le m^\star(j)$ for every $j \ge 6$. -/
theorem four_le_perturbedGreedyLowerBound {j : ℕ} (hj : 6 ≤ j) :
    4 ≤ perturbedGreedyLowerBound j := by
  have hz := intCast_perturbedGreedyLowerBound (by omega : 1 ≤ j)
  rw [perturbedGreedyUpperBound_def] at hz
  have hdiff : ∀ t, 6 ≤ t → t + 3 ≤ lowerWythoffFib t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      have hl6 := lowerWythoffFib_small_values.2.2.2.2.2.1
      omega
    | succ t ht iht =>
      have := lowerWythoffFib_lt_lowerWythoffFib_succ t
      omega
  have := hdiff j hj
  omega

private lemma mem_perturbedGreedyPrefixSet_of_pos {j : ℕ} (hj : 1 ≤ j) {z : ℤ} :
    z ∈ perturbedGreedyPrefixSet j ↔
      z ∈ perturbedGreedyPrefixSet (j - 1) ∨ (perturbedGreedySeq (j - 1) : ℤ) = z := by
  conv_lhs => rw [show j = (j - 1) + 1 by omega]
  exact mem_perturbedGreedyPrefixSet_succ_iff

private lemma mem_perturbedGreedyShiftSet_of_pos {j : ℕ} (hj : 1 ≤ j) {z : ℤ} :
    z ∈ perturbedGreedyShiftSet j ↔
      z - 1 ∈ perturbedGreedyShiftSet (j - 1) ∨ z = (perturbedGreedySeq (j - 1) : ℤ) + 1 := by
  conv_lhs => rw [show j = (j - 1) + 1 by omega]
  exact mem_perturbedGreedyShiftSet_succ_iff

private lemma perturbedGreedyShiftSet_six :
    perturbedGreedyShiftSet 6 = Set.Icc (perturbedGreedyLowerBound 6 : ℤ)
      (perturbedGreedyUpperBound 6 : ℤ) := by
  have hl6 : lowerWythoffFib 6 = 9 := lowerWythoffFib_small_values.2.2.2.2.2.1
  have hM6 : perturbedGreedyUpperBound 6 = 9 := by rw [perturbedGreedyUpperBound_def, hl6]
  have hm6 : perturbedGreedyLowerBound 6 = 4 := by
    rw [perturbedGreedyLowerBound_def, hM6]
  rw [hM6, hm6]
  have h0 := perturbedGreedySeq_le_five (j := 0) (by omega)
  have h1 := perturbedGreedySeq_le_five (j := 1) (by omega)
  have h2 := perturbedGreedySeq_le_five (j := 2) (by omega)
  have h3 := perturbedGreedySeq_le_five (j := 3) (by omega)
  have h4 := perturbedGreedySeq_le_five (j := 4) (by omega)
  have h5 := perturbedGreedySeq_le_five (j := 5) (by omega)
  simp only [perturbedGreedyInitial_zero, perturbedGreedyInitial_one, perturbedGreedyInitial_two,
    perturbedGreedyInitial_three, perturbedGreedyInitial_four, perturbedGreedyInitial_five]
    at h0 h1 h2 h3 h4 h5
  ext z
  simp only [mem_perturbedGreedyShiftSet_iff, Set.mem_Icc]
  constructor
  · rintro ⟨k, hk, rfl⟩
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · rintro ⟨hz1, hz2⟩
    have hz_cases : z = 4 ∨ z = 5 ∨ z = 6 ∨ z = 7 ∨ z = 8 ∨ z = 9 := by omega
    rcases hz_cases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨4, by omega, by omega⟩
    · exact ⟨2, by omega, by omega⟩
    · exact ⟨0, by omega, by omega⟩
    · exact ⟨3, by omega, by omega⟩
    · exact ⟨1, by omega, by omega⟩
    · exact ⟨5, by omega, by omega⟩

private lemma perturbedGreedyPrefixLimit_six :
    perturbedGreedyPrefixLimit 6 = perturbedGreedyLowerBound 6 := by
  have hl6 : lowerWythoffFib 6 = 9 := lowerWythoffFib_small_values.2.2.2.2.2.1
  have hM6 : perturbedGreedyUpperBound 6 = 9 := by rw [perturbedGreedyUpperBound_def, hl6]
  have hm6 : perturbedGreedyLowerBound 6 = 4 := by
    rw [perturbedGreedyLowerBound_def, hM6]
  rw [hm6, perturbedGreedyPrefixLimit_eq_iff (by omega)]
  have h0 := perturbedGreedySeq_le_five (j := 0) (by omega)
  have h1 := perturbedGreedySeq_le_five (j := 1) (by omega)
  have h2 := perturbedGreedySeq_le_five (j := 2) (by omega)
  have h3 := perturbedGreedySeq_le_five (j := 3) (by omega)
  have h4 := perturbedGreedySeq_le_five (j := 4) (by omega)
  have h5 := perturbedGreedySeq_le_five (j := 5) (by omega)
  simp only [perturbedGreedyInitial_zero, perturbedGreedyInitial_one, perturbedGreedyInitial_two,
    perturbedGreedyInitial_three, perturbedGreedyInitial_four, perturbedGreedyInitial_five]
    at h0 h1 h2 h3 h4 h5
  constructor
  · intro i hi
    rw [mem_perturbedGreedyPrefixSet_iff]
    interval_cases i
    · exact ⟨0, by omega, by omega⟩
    · exact ⟨2, by omega, by omega⟩
    · exact ⟨4, by omega, by omega⟩
    · exact ⟨1, by omega, by omega⟩
    · exact ⟨3, by omega, by omega⟩
  · rw [mem_perturbedGreedyPrefixSet_iff]
    rintro ⟨k, hk, heq⟩
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma mem_lowerWythoffFibSet_pred_of_mem_partitionSetOne {j : ℕ} (hj : 7 ≤ j)
    (hj1 : j ∈ partitionSetOne) : j - 1 ∈ lowerWythoffFibSet := by
  obtain ⟨n, hn1, hnj⟩ := mem_partitionSetOne_iff.1 hj1
  rw [partitionSeqOne_def] at hnj
  have hn3 : 3 ≤ n := by
    by_contra hnlt
    obtain ⟨hu1, hu2, _⟩ := upperWythoffFib_small_values
    interval_cases n <;> omega
  have hj1_ge1 : 1 ≤ j - 1 := by omega
  rw [← notMem_upperWythoffFibSet_iff_mem_lowerWythoffFibSet hj1_ge1]
  intro hjB
  obtain ⟨m, hm1, hmj⟩ := mem_upperWythoffFibSet_iff.1 hjB
  have hmlt : m < n := by
    by_contra hnm
    have hle := strictMono_upperWythoffFib.monotone (by omega : n ≤ m)
    omega
  have hge2 : 2 ≤ upperWythoffFib n - upperWythoffFib (n - 1) := by
    rcases eq_or_lt_of_le hn3 with rfl | hn4
    · obtain ⟨_, hu2, hu3, _⟩ := upperWythoffFib_small_values
      rw [show (3 : ℕ) - 1 = 2 by rfl, hu2, hu3]
      omega
    · rw [upperWythoffFib_eq_lowerWythoffFib_add hn3,
        upperWythoffFib_eq_lowerWythoffFib_add (by omega : 3 ≤ n - 1)]
      have hmono_l : lowerWythoffFib (n - 1) < lowerWythoffFib n := by
        have hlt := lowerWythoffFib_lt_lowerWythoffFib_succ (n - 1)
        rwa [Nat.sub_add_cancel (by omega)] at hlt
      omega
  have hle_m : upperWythoffFib m ≤ upperWythoffFib (n - 1) :=
    strictMono_upperWythoffFib.monotone (by omega)
  omega

private lemma pred_mem_partitionSetOne_of_mem_partitionSetThree {j : ℕ} (hj : 7 ≤ j)
    (hj3 : j ∈ partitionSetThree) : j - 1 ∈ partitionSetOne := by
  obtain ⟨n, hn1, hnj⟩ := mem_partitionSetThree_iff.1 hj3
  have hn3 : 3 ≤ n := by
    by_contra hnlt
    interval_cases n <;> simp at hnj <;> omega
  have hu5 : 5 ≤ upperWythoffFib n := le_trans (by omega) (eight_le_upperWythoffFib hn3)
  have hj_eq : j = lowerWythoffFib (upperWythoffFib n) := by
    rw [← hnj, lowerWythoffFib_comp_upperWythoffFib (by omega)]
  have hprev_in_A : upperWythoffFib n - 1 ∈ lowerWythoffFibSet := by
    have hprev_eq : upperWythoffFib n - 1 = lowerWythoffFib (lowerWythoffFib n) := by
      rw [lowerWythoffFib_comp_lowerWythoffFib hn3, partitionSeqTwo_def]
    exact mem_lowerWythoffFibSet_iff.2
      ⟨lowerWythoffFib n, le_trans (by omega) (le_lowerWythoffFib hn1), hprev_eq.symm⟩
  have hM_diff := (perturbedGreedyUpperBound_sub_pred hu5).1 hprev_in_A
  rw [perturbedGreedyUpperBound_def, perturbedGreedyUpperBound_def] at hM_diff
  have hpred_notA : j - 1 ∉ lowerWythoffFibSet := by
    intro hA
    obtain ⟨m, _, hmj⟩ := mem_lowerWythoffFibSet_iff.1 hA
    have hmlt : m < upperWythoffFib n := by
      by_contra hmge
      have := strictMono_lowerWythoffFib.monotone (by omega : upperWythoffFib n ≤ m)
      omega
    have hm_le : lowerWythoffFib m ≤ lowerWythoffFib (upperWythoffFib n - 1) :=
      strictMono_lowerWythoffFib.monotone (by omega)
    omega
  rw [partitionSetOne_eq_upperWythoffFibSet,
    ← notMem_lowerWythoffFibSet_iff_mem_upperWythoffFibSet (by omega)]
  exact hpred_notA

private lemma pred_mem_partitionSetTwo_of_mem_partitionSetOne {j : ℕ} (hj : 7 ≤ j)
    (hj1 : j ∈ partitionSetOne) : j - 1 ∈ partitionSetTwo := by
  have hjA : j - 1 ∈ lowerWythoffFibSet :=
    mem_lowerWythoffFibSet_pred_of_mem_partitionSetOne hj hj1
  by_contra hnT2
  have hjT3 : j - 1 ∈ partitionSetThree :=
    ((Set.mem_union _ _ _).1 (partitionSetTwo_union_three ▸ hjA)).resolve_left hnT2
  obtain ⟨m, _, hm_eq⟩ := mem_partitionSetThree_iff.1 hjT3
  obtain ⟨n, _, hn_eq⟩ := mem_partitionSetOne_iff.1 hj1
  rw [partitionSeqOne_def] at hn_eq
  have hm3 : 3 ≤ m := by
    by_contra hmlt
    have hm_le : j - 1 = 5 ∨ j - 1 = 6 := by interval_cases m <;> simp at hm_eq <;> omega
    have hn3 : 3 ≤ n := by
      by_contra hnlt
      obtain ⟨hu1, hu2, _⟩ := upperWythoffFib_small_values
      interval_cases n <;> omega
    have h8 := eight_le_upperWythoffFib hn3
    omega
  have hn3 : 3 ≤ n := by
    by_contra hnlt
    obtain ⟨hu1, hu2, _⟩ := upperWythoffFib_small_values
    interval_cases n <;> omega
  have hu8m : 8 ≤ upperWythoffFib m := eight_le_upperWythoffFib hm3
  have hm_ge3_3 : 3 ≤ upperWythoffFib m := by omega
  have hLHS : lowerWythoffFib j = 2 * lowerWythoffFib n + n := by
    rw [← hn_eq, lowerWythoffFib_comp_upperWythoffFib (by omega), partitionSeqThree_of_three_le hn3]
  have hRHS : lowerWythoffFib (j - 1) =
      3 * lowerWythoffFib m + 2 * m - 1 := by
    rw [← hm_eq, ← lowerWythoffFib_comp_upperWythoffFib (by omega : 2 ≤ m),
      lowerWythoffFib_comp_lowerWythoffFib hm_ge3_3, partitionSeqTwo_def,
      upperWythoffFib_eq_lowerWythoffFib_add hm_ge3_3,
      lowerWythoffFib_comp_upperWythoffFib (by omega : 2 ≤ m), partitionSeqThree_of_three_le hm3,
      upperWythoffFib_eq_lowerWythoffFib_add hm3]
    omega
  have hdiff := (perturbedGreedyUpperBound_sub_pred (by omega : 5 ≤ j)).1 hjA
  rw [perturbedGreedyUpperBound_def, perturbedGreedyUpperBound_def] at hdiff
  have hl_ub : 5 ≤ lowerWythoffFib m := five_le_lowerWythoffFib hm3
  have hj_lhs : j = lowerWythoffFib n + n := by
    rw [← hn_eq, upperWythoffFib_eq_lowerWythoffFib_add hn3]
  have hj_rhs : j - 1 = 2 * lowerWythoffFib m + m := by
    rw [← hm_eq, partitionSeqThree_of_three_le hm3]
  have hln_val : lowerWythoffFib n = lowerWythoffFib m + m := by omega
  have h_n_val : n = lowerWythoffFib m + 1 := by omega
  have h_comp := lowerWythoffFib_comp_lowerWythoffFib hm3
  rw [partitionSeqTwo_def, upperWythoffFib_eq_lowerWythoffFib_add hm3] at h_comp
  have hdiff_l := (perturbedGreedyUpperBound_sub_pred (j := n) (by
    have := five_le_lowerWythoffFib hm3; omega)).1
    (mem_lowerWythoffFibSet_iff.2 ⟨m, by omega, by omega⟩)
  rw [perturbedGreedyUpperBound_def, perturbedGreedyUpperBound_def, h_n_val,
    show lowerWythoffFib m + 1 - 1 = lowerWythoffFib m by omega, h_comp] at hdiff_l
  rw [← h_n_val] at hdiff_l
  omega

private lemma perturbedGreedyLowerBound_partitionSeqTwo {n : ℕ} (hn : 3 ≤ n) :
    perturbedGreedyLowerBound (partitionSeqTwo n) = lowerWythoffFib n := by
  have hg_ge : 1 ≤ partitionSeqTwo n := by
    rw [partitionSeqTwo_def]
    have := eight_le_upperWythoffFib hn
    omega
  have hcomp := lowerWythoffFib_comp_lowerWythoffFib hn
  have hz := intCast_perturbedGreedyLowerBound hg_ge
  have hl_ge3 : 3 ≤ lowerWythoffFib n := le_trans (by omega) (five_le_lowerWythoffFib hn)
  have h_val : lowerWythoffFib (partitionSeqTwo n) = lowerWythoffFib n + partitionSeqTwo n - 1 := by
    rw [← hcomp, lowerWythoffFib_comp_lowerWythoffFib hl_ge3, partitionSeqTwo_def,
      upperWythoffFib_eq_lowerWythoffFib_add hl_ge3, hcomp]
    have := five_le_lowerWythoffFib hn
    omega
  rw [perturbedGreedyUpperBound_def, h_val] at hz
  omega

private lemma perturbedGreedyLowerBound_upperWythoffFib {n : ℕ} (hn : 3 ≤ n) :
    perturbedGreedyLowerBound (upperWythoffFib n) = lowerWythoffFib n + 1 := by
  have hz := intCast_perturbedGreedyLowerBound (le_trans (by omega) (eight_le_upperWythoffFib hn))
  rw [perturbedGreedyUpperBound_def, lowerWythoffFib_comp_upperWythoffFib (by omega),
    partitionSeqThree_of_three_le hn] at hz
  have hu := upperWythoffFib_eq_lowerWythoffFib_add hn
  omega

private lemma perturbedGreedyLowerBound_partitionSeqThree {n : ℕ} (hn : 3 ≤ n) :
    perturbedGreedyLowerBound (partitionSeqThree n) = upperWythoffFib n := by
  have hcomp : lowerWythoffFib (partitionSeqThree n) = partitionSeqTwo (upperWythoffFib n) := by
    rw [← lowerWythoffFib_comp_upperWythoffFib (by omega),
      lowerWythoffFib_comp_lowerWythoffFib (le_trans (by omega) (eight_le_upperWythoffFib hn))]
  have h3 : 3 ≤ partitionSeqThree n := by
    rw [partitionSeqThree_of_three_le hn]
    have := five_le_lowerWythoffFib hn
    omega
  have hz := intCast_perturbedGreedyLowerBound (by omega : 1 ≤ partitionSeqThree n)
  rw [perturbedGreedyUpperBound_def, hcomp, partitionSeqTwo_def,
    upperWythoffFib_eq_lowerWythoffFib_add (le_trans (by omega) (eight_le_upperWythoffFib hn)),
    lowerWythoffFib_comp_upperWythoffFib (by omega)] at hz
  have hp3 := partitionSeqThree_of_three_le hn
  have hu := upperWythoffFib_eq_lowerWythoffFib_add hn
  have := five_le_lowerWythoffFib hn
  omega

private lemma upperWythoffFib_mem_lowerWythoffFibSet_false {x : ℕ}
    (h1 : x ∈ lowerWythoffFibSet) (h2 : x ∈ upperWythoffFibSet) : False :=
  Set.disjoint_left.1 lowerWythoffFibSet_disjoint_upperWythoffFibSet h1 h2

private lemma step_shiftSet {j : ℕ} (hj : 7 ≤ j)
    (hW_prev : perturbedGreedyShiftSet (j - 1) =
      Set.Icc (perturbedGreedyLowerBound (j - 1) : ℤ) (perturbedGreedyUpperBound (j - 1) : ℤ))
    (hqA_prev : j - 1 ∈ lowerWythoffFibSet →
      perturbedGreedySeq (j - 1) = perturbedGreedyUpperBound (j - 1) + 1)
    (hqB_prev : j - 1 ∈ upperWythoffFibSet →
      perturbedGreedySeq (j - 1) = perturbedGreedyLowerBound (j - 1) - 1) :
    perturbedGreedyShiftSet j =
      Set.Icc (perturbedGreedyLowerBound j : ℤ) (perturbedGreedyUpperBound j : ℤ) := by
  ext z
  rw [mem_perturbedGreedyShiftSet_of_pos (by omega : 1 ≤ j), hW_prev, Set.mem_Icc, Set.mem_Icc]
  obtain ⟨hMA, hMB⟩ := perturbedGreedyUpperBound_sub_pred (by omega : 5 ≤ j)
  obtain ⟨hmA, hmB⟩ := perturbedGreedyLowerBound_sub_pred (by omega : 5 ≤ j)
  have hm1_prev := one_le_perturbedGreedyLowerBound (by omega : 1 ≤ j - 1)
  have hmM_prev := perturbedGreedyLowerBound_le_upperBound (by omega : 1 ≤ j - 1)
  have hm1_j := one_le_perturbedGreedyLowerBound (by omega : 1 ≤ j)
  rcases mem_lowerWythoffFibSet_or_mem_upperWythoffFibSet (by omega : 1 ≤ j - 1) with hA | hB
  · have hq := hqA_prev hA; have hM := hMA hA; have hm := hmA hA; omega
  · have hq := hqB_prev hB; have hM := hMB hB; have hm := hmB hB; omega

private lemma step_prefixLimit_T1 {j : ℕ} (hj7 : 7 ≤ j)
    (hn2_prev : j - 1 ∈ partitionSetTwo →
      perturbedGreedyPrefixLimit (j - 1) = perturbedGreedyLowerBound (j - 1) - 1)
    (hqA_prev : j - 1 ∈ lowerWythoffFibSet →
      perturbedGreedySeq (j - 1) = perturbedGreedyUpperBound (j - 1) + 1)
    (hj1 : j ∈ partitionSetOne) :
    perturbedGreedyPrefixLimit j = perturbedGreedyLowerBound j - 2 := by
  have hjA : j - 1 ∈ lowerWythoffFibSet :=
    mem_lowerWythoffFibSet_pred_of_mem_partitionSetOne hj7 hj1
  have hjT2 : j - 1 ∈ partitionSetTwo :=
    pred_mem_partitionSetTwo_of_mem_partitionSetOne hj7 hj1
  have hlim_prev := hn2_prev hjT2
  rw [perturbedGreedyPrefixLimit_eq_iff (by omega : 1 ≤ j - 1)] at hlim_prev
  obtain ⟨hcov_prev, hnot_prev⟩ := hlim_prev
  have hq_prev := hqA_prev hjA
  obtain ⟨hmA, _⟩ := perturbedGreedyLowerBound_sub_pred (by omega : 5 ≤ j)
  have hm_step := hmA hjA
  have hm1_prev := one_le_perturbedGreedyLowerBound (by omega : 1 ≤ j - 1)
  have hM_j1 := intCast_perturbedGreedyLowerBound (by omega : 1 ≤ j - 1)
  have hm4_j := four_le_perturbedGreedyLowerBound (by omega : 6 ≤ j)
  rw [perturbedGreedyPrefixLimit_eq_iff (by omega : 1 ≤ j)]
  constructor
  · intro i hi
    rw [mem_perturbedGreedyPrefixSet_of_pos (by omega : 1 ≤ j)]
    exact Or.inl (hcov_prev i (by omega))
  · rw [mem_perturbedGreedyPrefixSet_of_pos (by omega : 1 ≤ j)]
    have h_add_eq :
        ((perturbedGreedyLowerBound j - 2 : ℕ) : ℤ) + 1 =
          ((perturbedGreedyLowerBound (j - 1) - 1 : ℕ) : ℤ) + 1 := by omega
    rw [h_add_eq]
    rintro (h_in | h_eq)
    · exact hnot_prev h_in
    · have hj_ge6 : 6 ≤ j - 1 := by omega
      have hle_j : j - 1 ≤ perturbedGreedyUpperBound (j - 1) := by
        rw [perturbedGreedyUpperBound_def]; exact le_lowerWythoffFib (by omega)
      have hM_ge9 : 9 ≤ lowerWythoffFib (j - 1) := by
        have hl6 := lowerWythoffFib_small_values.2.2.2.2.2.1
        exact hl6 ▸ strictMono_lowerWythoffFib.monotone hj_ge6
      omega

private lemma step_prefixLimit_T2_cov {j n : ℕ} (hj7 : 7 ≤ j) (hn3 : 3 ≤ n)
    (hnj : partitionSeqTwo n = j)
    (hn1_prev : j - 1 ∈ partitionSetOne →
      perturbedGreedyPrefixLimit (j - 1) = perturbedGreedyLowerBound (j - 1) - 2)
    (hn3_prev : j - 1 ∈ partitionSetThree →
      perturbedGreedyPrefixLimit (j - 1) = perturbedGreedyLowerBound (j - 1))
    (hqB_prev : j - 1 ∈ upperWythoffFibSet →
      perturbedGreedySeq (j - 1) = perturbedGreedyLowerBound (j - 1) - 1) :
    ∀ i ≤ perturbedGreedyLowerBound j - 1, (i : ℤ) ∈ perturbedGreedyPrefixSet j := by
  have hj2 : j ∈ partitionSetTwo := mem_partitionSetTwo_iff.2 ⟨n, by omega, hnj⟩
  obtain ⟨hmA, hmB⟩ := perturbedGreedyLowerBound_sub_pred (by omega : 5 ≤ j)
  rcases mem_lowerWythoffFibSet_or_mem_upperWythoffFibSet (by omega : 1 ≤ j - 1) with hjA | hjB
  · have hjT3 : j - 1 ∈ partitionSetThree := by
      rcases (Set.mem_union _ _ _).1 (partitionSetTwo_union_three ▸ hjA) with hjT2 | hjT3
      · exfalso
        obtain ⟨r, hr1, hrj⟩ := mem_partitionSetTwo_iff.1 hjT2
        have hr3 : 3 ≤ r := by
          by_contra hrlt
          interval_cases r <;> simp [partitionSeqTwo_def] at hrj <;> omega
        have hj_val2 : j = upperWythoffFib r := by
          rw [partitionSeqTwo_def] at hrj; have := eight_le_upperWythoffFib hr3; omega
        exact upperWythoffFib_mem_lowerWythoffFibSet_false
          (partitionSetTwo_union_three ▸ Or.inl hj2)
          (mem_upperWythoffFibSet_iff.2 ⟨r, hr1, hj_val2.symm⟩)
      · exact hjT3
    have hlim_prev := hn3_prev hjT3
    rw [perturbedGreedyPrefixLimit_eq_iff (by omega : 1 ≤ j - 1)] at hlim_prev
    have hm_step := hmA hjA
    intro i hi
    rw [mem_perturbedGreedyPrefixSet_of_pos (by omega : 1 ≤ j)]
    exact Or.inl (hlim_prev.1 i (by omega))
  · have hj1_prev : j - 1 ∈ partitionSetOne := partitionSetOne_eq_upperWythoffFibSet.symm ▸ hjB
    have hlim_prev := hn1_prev hj1_prev
    rw [perturbedGreedyPrefixLimit_eq_iff (by omega : 1 ≤ j - 1)] at hlim_prev
    have hq_prev := hqB_prev hjB
    have hm_step := hmB hjB
    have hm4_j := four_le_perturbedGreedyLowerBound (by omega : 6 ≤ j)
    have hm4_prev := four_le_perturbedGreedyLowerBound (by omega : 6 ≤ j - 1)
    intro i hi
    rw [mem_perturbedGreedyPrefixSet_of_pos (by omega : 1 ≤ j)]
    rcases eq_or_lt_of_le hi with rfl | hlt
    · exact Or.inr (by omega)
    · exact Or.inl (hlim_prev.1 i (by omega))

private lemma step_prefixLimit_T2 {j : ℕ} (hj7 : 7 ≤ j)
    (ih_q : ∀ k < j, 6 ≤ k →
      (k ∈ lowerWythoffFibSet → perturbedGreedySeq k = perturbedGreedyUpperBound k + 1) ∧
      (k ∈ upperWythoffFibSet → perturbedGreedySeq k = perturbedGreedyLowerBound k - 1))
    (hn1_prev : j - 1 ∈ partitionSetOne →
      perturbedGreedyPrefixLimit (j - 1) = perturbedGreedyLowerBound (j - 1) - 2)
    (hn3_prev : j - 1 ∈ partitionSetThree →
      perturbedGreedyPrefixLimit (j - 1) = perturbedGreedyLowerBound (j - 1))
    (hqB_prev : j - 1 ∈ upperWythoffFibSet →
      perturbedGreedySeq (j - 1) = perturbedGreedyLowerBound (j - 1) - 1)
    (hj2 : j ∈ partitionSetTwo) :
    perturbedGreedyPrefixLimit j = perturbedGreedyLowerBound j - 1 := by
  obtain ⟨n, hn1, hnj⟩ := mem_partitionSetTwo_iff.1 hj2
  have hn3 : 3 ≤ n := by
    by_contra hnlt
    interval_cases n <;> simp [partitionSeqTwo_def] at hnj <;> omega
  have hm_val : perturbedGreedyLowerBound j = lowerWythoffFib n := by
    rw [← hnj]; exact perturbedGreedyLowerBound_partitionSeqTwo hn3
  have hcov_all := step_prefixLimit_T2_cov hj7 hn3 hnj hn1_prev hn3_prev hqB_prev
  have hm_not : (perturbedGreedyLowerBound j : ℤ) ∉ perturbedGreedyPrefixSet j := by
    intro hmem
    obtain ⟨k, hkj, hkeq⟩ := mem_perturbedGreedyPrefixSet_iff.1 hmem
    have hk_eq : perturbedGreedySeq k = lowerWythoffFib n := by omega
    by_cases hk5 : k ≤ 5
    · rw [perturbedGreedySeq_le_five hk5] at hk_eq
      have hl3_5 := five_le_lowerWythoffFib hn3
      have h8 : k = 5 := by interval_cases k <;> simp at hk_eq <;> omega
      subst h8
      have hln8 : lowerWythoffFib n = 8 := by simpa using hk_eq.symm
      exact upperWythoffFib_mem_lowerWythoffFibSet_false
        (mem_lowerWythoffFibSet_iff.2 ⟨n, hn1, hln8⟩)
        (mem_upperWythoffFibSet_iff.2 ⟨3, by omega, upperWythoffFib_small_values.2.2.1⟩)
    · obtain ⟨hqA_k, hqB_k⟩ := ih_q k hkj (by omega)
      rcases mem_lowerWythoffFibSet_or_mem_upperWythoffFibSet (by omega : 1 ≤ k) with hkA | hkB
      · have hk_val := hqA_k hkA
        rw [perturbedGreedyUpperBound_def] at hk_val
        have hk_eq' : lowerWythoffFib k + 1 = lowerWythoffFib n := by omega
        have hnotA : lowerWythoffFib k + 1 ∉ lowerWythoffFibSet := by
          intro hA'
          obtain ⟨s, _, hsk⟩ := mem_lowerWythoffFibSet_iff.1 hA'
          have hs1' : k < s := by
            by_contra hle
            have := strictMono_lowerWythoffFib.monotone (by omega : s ≤ k); omega
          have hs2' : s < k + 1 := by
            by_contra hge
            have hle := strictMono_lowerWythoffFib.monotone (by omega : k + 1 ≤ s)
            have hM := (perturbedGreedyUpperBound_sub_pred (j := k + 1) (by omega)).1 hkA
            rw [perturbedGreedyUpperBound_def, perturbedGreedyUpperBound_def,
              show k + 1 - 1 = k by omega] at hM
            omega
          omega
        exact upperWythoffFib_mem_lowerWythoffFibSet_false
          (mem_lowerWythoffFibSet_iff.2 ⟨n, hn1, hk_eq'.symm⟩)
          ((notMem_lowerWythoffFibSet_iff_mem_upperWythoffFibSet (by omega)).1 hnotA)
      · obtain ⟨r, hr1, hrk⟩ := mem_upperWythoffFibSet_iff.1 hkB
        have hr3 : 3 ≤ r := by
          by_contra hrlt
          obtain ⟨hu1, hu2, _⟩ := upperWythoffFib_small_values
          interval_cases r <;> omega
        have hm_k := perturbedGreedyLowerBound_upperWythoffFib hr3
        rw [hrk] at hm_k
        have hk_val := hqB_k hkB
        have hrn : r = n :=
          strictMono_lowerWythoffFib.injective (by omega : lowerWythoffFib r = lowerWythoffFib n)
        subst hrn
        have hkj' : upperWythoffFib r < partitionSeqTwo r := by omega
        rw [partitionSeqTwo_def] at hkj'
        omega
  rw [perturbedGreedyPrefixLimit_eq_iff (by omega : 1 ≤ j)]
  have hm1 : 1 ≤ perturbedGreedyLowerBound j := one_le_perturbedGreedyLowerBound (by omega)
  have h_add_eq : ((perturbedGreedyLowerBound j - 1 : ℕ) : ℤ) + 1 =
      (perturbedGreedyLowerBound j : ℤ) := by omega
  exact ⟨hcov_all, by rwa [h_add_eq]⟩

private lemma step_prefixLimit_T3 {j : ℕ} (hj7 : 7 ≤ j)
    (ih_q : ∀ k < j, 6 ≤ k →
      (k ∈ lowerWythoffFibSet → perturbedGreedySeq k = perturbedGreedyUpperBound k + 1) ∧
      (k ∈ upperWythoffFibSet → perturbedGreedySeq k = perturbedGreedyLowerBound k - 1))
    (hn1_prev : j - 1 ∈ partitionSetOne →
      perturbedGreedyPrefixLimit (j - 1) = perturbedGreedyLowerBound (j - 1) - 2)
    (hqB_prev : j - 1 ∈ upperWythoffFibSet →
      perturbedGreedySeq (j - 1) = perturbedGreedyLowerBound (j - 1) - 1)
    (hj3 : j ∈ partitionSetThree) :
    perturbedGreedyPrefixLimit j = perturbedGreedyLowerBound j := by
  obtain ⟨n, hn1, hnj⟩ := mem_partitionSetThree_iff.1 hj3
  have hn3 : 3 ≤ n := by
    by_contra hnlt
    interval_cases n <;> simp at hnj <;> omega
  have hm_val : perturbedGreedyLowerBound j = upperWythoffFib n := by
    rw [← hnj]; exact perturbedGreedyLowerBound_partitionSeqThree hn3
  have hj1_prev : j - 1 ∈ partitionSetOne :=
    pred_mem_partitionSetOne_of_mem_partitionSetThree hj7 hj3
  have hjB : j - 1 ∈ upperWythoffFibSet := partitionSetOne_eq_upperWythoffFibSet ▸ hj1_prev
  have hlim_prev := hn1_prev hj1_prev
  rw [perturbedGreedyPrefixLimit_eq_iff (by omega : 1 ≤ j - 1)] at hlim_prev
  have hq_prev := hqB_prev hjB
  obtain ⟨_, hmB⟩ := perturbedGreedyLowerBound_sub_pred (by omega : 5 ≤ j)
  have hm_step := hmB hjB
  have hm4_prev := four_le_perturbedGreedyLowerBound (by omega : 6 ≤ j - 1)
  have hm4_j := four_le_perturbedGreedyLowerBound (by omega : 6 ≤ j)
  have hm_in_cov : (perturbedGreedyLowerBound j : ℤ) ∈ perturbedGreedyPrefixSet j := by
    have hk_lt : lowerWythoffFib n < j := by
      rw [← hnj, partitionSeqThree_of_three_le hn3]; have := five_le_lowerWythoffFib hn3; omega
    refine mem_perturbedGreedyPrefixSet_iff.2 ⟨lowerWythoffFib n, hk_lt, ?_⟩
    rw [hm_val]
    by_cases hn3' : n = 3
    · subst hn3'
      have hl3 := lowerWythoffFib_small_values.2.2.1
      have hu3 := upperWythoffFib_small_values.2.2.1
      have hq5 := perturbedGreedySeq_le_five (j := 5) (by omega)
      simp [hl3, hu3, hq5]
    · have hn4 : 4 ≤ n := by omega
      have hl_ge6 : 6 ≤ lowerWythoffFib n := by
        have hl4 := lowerWythoffFib_small_values.2.2.2.1
        exact hl4 ▸ strictMono_lowerWythoffFib.monotone hn4
      have hq_ln := (ih_q (lowerWythoffFib n) hk_lt hl_ge6).1
        (mem_lowerWythoffFibSet_iff.2 ⟨n, hn1, rfl⟩)
      rw [perturbedGreedyUpperBound_def, lowerWythoffFib_comp_lowerWythoffFib hn3,
        partitionSeqTwo_def] at hq_ln
      have := eight_le_upperWythoffFib hn3
      omega
  have hcov_exact : ∀ i ≤ perturbedGreedyLowerBound j, (i : ℤ) ∈ perturbedGreedyPrefixSet j := by
    intro i hi
    rcases eq_or_lt_of_le hi with rfl | hlt
    · exact hm_in_cov
    · rw [mem_perturbedGreedyPrefixSet_of_pos (by omega : 1 ≤ j)]
      by_cases hi_last : i = perturbedGreedyLowerBound j - 1
      · subst hi_last; exact Or.inr (by omega)
      · exact Or.inl (hlim_prev.1 i (by omega))
  have hm1_not : (perturbedGreedyLowerBound j + 1 : ℤ) ∉ perturbedGreedyPrefixSet j := by
    intro hmem
    obtain ⟨k, hkj, hkeq⟩ := mem_perturbedGreedyPrefixSet_iff.1 hmem
    have hk_eq : perturbedGreedySeq k = upperWythoffFib n + 1 := by omega
    by_cases hk5 : k ≤ 5
    · rw [perturbedGreedySeq_le_five hk5] at hk_eq
      have hu3 := eight_le_upperWythoffFib hn3
      interval_cases k <;> simp at hk_eq <;> omega
    · obtain ⟨hqA_k, hqB_k⟩ := ih_q k hkj (by omega)
      rcases mem_lowerWythoffFibSet_or_mem_upperWythoffFibSet (by omega : 1 ≤ k) with hkA | hkB
      · have hk_val := hqA_k hkA
        rw [perturbedGreedyUpperBound_def] at hk_val
        exact upperWythoffFib_mem_lowerWythoffFibSet_false
          (mem_lowerWythoffFibSet_iff.2 ⟨k, by omega, rfl⟩)
          (mem_upperWythoffFibSet_iff.2 ⟨n, hn1, by omega⟩)
      · obtain ⟨r, _, hrk⟩ := mem_upperWythoffFibSet_iff.1 hkB
        have hr3 : 3 ≤ r := by
          by_contra hrlt
          obtain ⟨hu1, hu2, _⟩ := upperWythoffFib_small_values
          interval_cases r <;> omega
        have hm_k := perturbedGreedyLowerBound_upperWythoffFib hr3
        rw [hrk] at hm_k
        have hk_val := hqB_k hkB
        have hln_ge4 : 4 ≤ lowerWythoffFib n := le_trans (by omega) (five_le_lowerWythoffFib hn3)
        have hdiff2 := (perturbedGreedyUpperBound_sub_pred (j := lowerWythoffFib n + 1)
          (by omega)).1 (mem_lowerWythoffFibSet_iff.2 ⟨n, hn1, rfl⟩)
        rw [perturbedGreedyUpperBound_def, perturbedGreedyUpperBound_def,
          show lowerWythoffFib n + 1 - 1 = lowerWythoffFib n by omega,
          lowerWythoffFib_comp_lowerWythoffFib hn3, partitionSeqTwo_def] at hdiff2
        have h_succ : lowerWythoffFib (lowerWythoffFib n + 1) = upperWythoffFib n + 1 := by
          have := eight_le_upperWythoffFib hn3; omega
        have hr_eq : r = lowerWythoffFib n + 1 := strictMono_lowerWythoffFib.injective
          ((by omega : lowerWythoffFib r = upperWythoffFib n + 1).trans h_succ.symm)
        have hkj' : upperWythoffFib (lowerWythoffFib n + 1) < partitionSeqThree n := by
          have h_r : k = upperWythoffFib (lowerWythoffFib n + 1) := by rw [← hrk, hr_eq]
          exact h_r ▸ (hnj ▸ hkj)
        have hln_ge3 : 3 ≤ lowerWythoffFib n + 1 := by have := five_le_lowerWythoffFib hn3; omega
        rw [upperWythoffFib_eq_lowerWythoffFib_add hln_ge3,
          partitionSeqThree_of_three_le hn3] at hkj'
        have hu_n := upperWythoffFib_eq_lowerWythoffFib_add hn3
        have := five_le_lowerWythoffFib hn3
        omega
  rw [perturbedGreedyPrefixLimit_eq_iff (by omega : 1 ≤ j)]
  exact ⟨hcov_exact, hm1_not⟩

private lemma step_seq_A {j : ℕ} (hj6 : 6 ≤ j)
    (ih_q : ∀ k < j, 6 ≤ k →
      (k ∈ lowerWythoffFibSet → perturbedGreedySeq k = perturbedGreedyUpperBound k + 1) ∧
      (k ∈ upperWythoffFibSet → perturbedGreedySeq k = perturbedGreedyLowerBound k - 1))
    (hW : perturbedGreedyShiftSet j =
      Set.Icc (perturbedGreedyLowerBound j : ℤ) (perturbedGreedyUpperBound j : ℤ))
    (hn2 : j ∈ partitionSetTwo → perturbedGreedyPrefixLimit j = perturbedGreedyLowerBound j - 1)
    (hn3 : j ∈ partitionSetThree → perturbedGreedyPrefixLimit j = perturbedGreedyLowerBound j)
    (hjA : j ∈ lowerWythoffFibSet) :
    perturbedGreedySeq j = perturbedGreedyUpperBound j + 1 := by
  have hm1 := one_le_perturbedGreedyLowerBound (by omega : 1 ≤ j)
  have hmM := perturbedGreedyLowerBound_le_upperBound (by omega : 1 ≤ j)
  have hn_ge : perturbedGreedyLowerBound j - 1 ≤ perturbedGreedyPrefixLimit j := by
    rcases (Set.mem_union _ _ _).1 (partitionSetTwo_union_three ▸ hjA) with hj2 | hj3
    · rw [hn2 hj2]
    · rw [hn3 hj3]; omega
  obtain ⟨hcov_lim, _⟩ := (perturbedGreedyPrefixLimit_eq_iff (by omega : 1 ≤ j)).1 rfl
  have h_no_M1 : (perturbedGreedyUpperBound j + 1 : ℤ) ∉ perturbedGreedyPrefixSet j := by
    intro hmem
    obtain ⟨k, hkj, hkeq⟩ := mem_perturbedGreedyPrefixSet_iff.1 hmem
    by_cases hk5 : k ≤ 5
    · rw [perturbedGreedySeq_le_five hk5] at hkeq
      have hl6 := lowerWythoffFib_small_values.2.2.2.2.2.1
      have hM6 : 9 ≤ perturbedGreedyUpperBound j := by
        rw [perturbedGreedyUpperBound_def, ← hl6]; exact strictMono_lowerWythoffFib.monotone hj6
      interval_cases k <;> simp at hkeq <;> omega
    · obtain ⟨hqA_k, hqB_k⟩ := ih_q k hkj (by omega)
      have hlt_M : perturbedGreedyUpperBound k < perturbedGreedyUpperBound j := by
        rw [perturbedGreedyUpperBound_def, perturbedGreedyUpperBound_def]
        exact strictMono_lowerWythoffFib hkj
      rcases mem_lowerWythoffFibSet_or_mem_upperWythoffFibSet (by omega : 1 ≤ k) with hkA | hkB
      · have := hqA_k hkA; omega
      · have := hqB_k hkB; have := perturbedGreedyLowerBound_le_upperBound (by omega : 1 ≤ k); omega
  rw [perturbedGreedySeq_eq_iff (by omega : 2 ≤ j)]
  constructor
  · rw [mem_perturbedGreedyExcludedSet_iff, hW, Set.mem_Icc]
    rintro (h_in_U | h_in_W)
    · exact h_no_M1 h_in_U
    · omega
  · intro x hx
    rw [mem_perturbedGreedyExcludedSet_iff, hW, Set.mem_Icc]
    by_cases hx_lo : x ≤ perturbedGreedyLowerBound j - 1
    · exact Or.inl (hcov_lim x (le_trans hx_lo hn_ge))
    · exact Or.inr (by omega)

private lemma step_seq_B {j : ℕ} (hj6 : 6 ≤ j)
    (hW : perturbedGreedyShiftSet j =
      Set.Icc (perturbedGreedyLowerBound j : ℤ) (perturbedGreedyUpperBound j : ℤ))
    (hn1 : j ∈ partitionSetOne → perturbedGreedyPrefixLimit j = perturbedGreedyLowerBound j - 2)
    (hjB : j ∈ upperWythoffFibSet) :
    perturbedGreedySeq j = perturbedGreedyLowerBound j - 1 := by
  have hm4 := four_le_perturbedGreedyLowerBound hj6
  have hmM := perturbedGreedyLowerBound_le_upperBound (by omega : 1 ≤ j)
  have hlim := hn1 (by rwa [partitionSetOne_eq_upperWythoffFibSet])
  obtain ⟨hcov_lim, hnot_lim⟩ := (perturbedGreedyPrefixLimit_eq_iff (by omega : 1 ≤ j)).1 hlim
  rw [perturbedGreedySeq_eq_iff (by omega : 2 ≤ j)]
  constructor
  · rw [mem_perturbedGreedyExcludedSet_iff, hW, Set.mem_Icc]
    rintro (h_in_U | h_in_W)
    · have h_add :
          ((perturbedGreedyLowerBound j - 1 : ℕ) : ℤ) =
            ((perturbedGreedyLowerBound j - 2 : ℕ) : ℤ) + 1 := by omega
      rw [h_add] at h_in_U
      exact hnot_lim h_in_U
    · omega
  · intro x hx
    rw [mem_perturbedGreedyExcludedSet_iff, hW, Set.mem_Icc]
    exact Or.inl (hcov_lim x (by omega))

private lemma struct_induction_step :
    ∀ j : ℕ, 6 ≤ j →
      perturbedGreedyShiftSet j =
        Set.Icc (perturbedGreedyLowerBound j : ℤ) (perturbedGreedyUpperBound j : ℤ) ∧
      ((j ∈ partitionSetOne → perturbedGreedyPrefixLimit j = perturbedGreedyLowerBound j - 2) ∧
       (j ∈ partitionSetTwo → perturbedGreedyPrefixLimit j = perturbedGreedyLowerBound j - 1) ∧
       (j ∈ partitionSetThree → perturbedGreedyPrefixLimit j = perturbedGreedyLowerBound j)) ∧
      ((j ∈ lowerWythoffFibSet → perturbedGreedySeq j = perturbedGreedyUpperBound j + 1) ∧
       (j ∈ upperWythoffFibSet → perturbedGreedySeq j = perturbedGreedyLowerBound j - 1)) := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj6
    have ih_q : ∀ k < j, 6 ≤ k →
        (k ∈ lowerWythoffFibSet → perturbedGreedySeq k = perturbedGreedyUpperBound k + 1) ∧
        (k ∈ upperWythoffFibSet → perturbedGreedySeq k = perturbedGreedyLowerBound k - 1) :=
      fun k hkj hk6 ↦ (ih k hkj hk6).2.2
    have step_W_and_lim :
        perturbedGreedyShiftSet j =
          Set.Icc (perturbedGreedyLowerBound j : ℤ) (perturbedGreedyUpperBound j : ℤ) ∧
        ((j ∈ partitionSetOne → perturbedGreedyPrefixLimit j = perturbedGreedyLowerBound j - 2) ∧
         (j ∈ partitionSetTwo → perturbedGreedyPrefixLimit j = perturbedGreedyLowerBound j - 1) ∧
         (j ∈ partitionSetThree → perturbedGreedyPrefixLimit j = perturbedGreedyLowerBound j)) := by
      rcases eq_or_lt_of_le hj6 with rfl | hj7
      · refine ⟨perturbedGreedyShiftSet_six, ?_, ?_, ?_⟩
        · intro h61
          exact False.elim (Set.disjoint_right.1 partitionSets_disjoint.2.1
            (mem_partitionSetThree_iff.2 ⟨2, by omega, partitionSeqThree_two⟩) h61)
        · intro h62
          exact False.elim (Set.disjoint_right.1 partitionSets_disjoint.2.2
            (mem_partitionSetThree_iff.2 ⟨2, by omega, partitionSeqThree_two⟩) h62)
        · intro _; exact perturbedGreedyPrefixLimit_six
      · obtain ⟨hW_prev, ⟨hn1_prev, hn2_prev, hn3_prev⟩, ⟨hqA_prev, hqB_prev⟩⟩ :=
          ih (j - 1) (by omega) (by omega)
        exact ⟨step_shiftSet hj7 hW_prev hqA_prev hqB_prev,
          step_prefixLimit_T1 hj7 hn2_prev hqA_prev,
          step_prefixLimit_T2 hj7 ih_q hn1_prev hn3_prev hqB_prev,
          step_prefixLimit_T3 hj7 ih_q hn1_prev hqB_prev⟩
    rcases step_W_and_lim with ⟨hW, hn1, hn2, hn3⟩
    exact ⟨hW, ⟨hn1, hn2, hn3⟩,
      step_seq_A hj6 ih_q hW hn2 hn3, step_seq_B hj6 hW hn1⟩

/-- For every $j \ge 6$, $W^\star_j = \{m^\star(j), \dots, M^\star(j)\}$. -/
theorem perturbedGreedyShiftSet_eq_Icc {j : ℕ} (hj : 6 ≤ j) :
    perturbedGreedyShiftSet j =
      Set.Icc (perturbedGreedyLowerBound j : ℤ) (perturbedGreedyUpperBound j : ℤ) :=
  (struct_induction_step j hj).1

/-- For every $j \ge 6$, $n^\star(j) = m^\star(j) - 2$ if $j \in T^\star_1$,
$m^\star(j) - 1$ if $j \in T^\star_2$, and $m^\star(j)$ if $j \in T^\star_3$. -/
theorem perturbedGreedyPrefixLimit_eq {j : ℕ} (hj : 6 ≤ j) :
    (j ∈ partitionSetOne → perturbedGreedyPrefixLimit j = perturbedGreedyLowerBound j - 2) ∧
    (j ∈ partitionSetTwo → perturbedGreedyPrefixLimit j = perturbedGreedyLowerBound j - 1) ∧
    (j ∈ partitionSetThree → perturbedGreedyPrefixLimit j = perturbedGreedyLowerBound j) :=
  (struct_induction_step j hj).2.1

/-- Integer-cast version of `perturbedGreedyPrefixLimit_eq` for $j \ge 6$, avoiding truncated
subtraction. -/
theorem intCast_perturbedGreedyPrefixLimit_eq {j : ℕ} (hj : 6 ≤ j) :
    (j ∈ partitionSetOne →
      (perturbedGreedyPrefixLimit j : ℤ) = (perturbedGreedyLowerBound j : ℤ) - 2) ∧
    (j ∈ partitionSetTwo →
      (perturbedGreedyPrefixLimit j : ℤ) = (perturbedGreedyLowerBound j : ℤ) - 1) ∧
    (j ∈ partitionSetThree →
      (perturbedGreedyPrefixLimit j : ℤ) = (perturbedGreedyLowerBound j : ℤ)) := by
  have hm4 := four_le_perturbedGreedyLowerBound hj
  obtain ⟨h1, h2, h3⟩ := perturbedGreedyPrefixLimit_eq hj
  exact ⟨fun hj1 ↦ by rw [h1 hj1]; omega,
    fun hj2 ↦ by rw [h2 hj2]; omega,
    fun hj3 ↦ by rw [h3 hj3]⟩

/-- For every $j \ge 6$, $S^\star_j \cap \mathbb{Z}_{\ge 0} = \{0, \dots, M^\star(j)\}$ if
$j \in A^\star$, and $\{0, \dots, M^\star(j)\} \setminus \{m^\star(j) - 1\}$ if
$j \in B^\star$ (elementwise over $\mathbb{N}$). -/
theorem perturbedGreedyExcludedSet_inter_nonneg {j : ℕ} (hj : 6 ≤ j) :
    (j ∈ lowerWythoffFibSet → ∀ x : ℕ,
      (x : ℤ) ∈ perturbedGreedyExcludedSet j ↔ x ≤ perturbedGreedyUpperBound j) ∧
    (j ∈ upperWythoffFibSet → ∀ x : ℕ,
      (x : ℤ) ∈ perturbedGreedyExcludedSet j ↔
        x ≤ perturbedGreedyUpperBound j ∧ x ≠ perturbedGreedyLowerBound j - 1) := by
  have hm4 : 4 ≤ perturbedGreedyLowerBound j := four_le_perturbedGreedyLowerBound hj
  have hmM : perturbedGreedyLowerBound j ≤ perturbedGreedyUpperBound j :=
    perturbedGreedyLowerBound_le_upperBound (by omega)
  have hW := perturbedGreedyShiftSet_eq_Icc hj
  obtain ⟨hn1, hn2, hn3⟩ := perturbedGreedyPrefixLimit_eq hj
  obtain ⟨hcov_lim, _⟩ := (perturbedGreedyPrefixLimit_eq_iff (by omega : 1 ≤ j)).1 rfl
  have hU_lt : ∀ x : ℕ, (x : ℤ) ∈ perturbedGreedyPrefixSet j →
      x ≤ perturbedGreedyUpperBound j := by
    intro x hx
    obtain ⟨k, hkj, hkeq⟩ := mem_perturbedGreedyPrefixSet_iff.1 hx
    by_cases hk5 : k ≤ 5
    · rw [perturbedGreedySeq_le_five hk5] at hkeq
      have hl6 : lowerWythoffFib 6 = 9 := lowerWythoffFib_small_values.2.2.2.2.2.1
      have hM6 : 9 ≤ perturbedGreedyUpperBound j := by
        rw [perturbedGreedyUpperBound_def, ← hl6]
        exact strictMono_lowerWythoffFib.monotone hj
      interval_cases k <;> simp at hkeq <;> omega
    · obtain ⟨_, _, hqA_k, hqB_k⟩ := struct_induction_step k (by omega)
      rcases mem_lowerWythoffFibSet_or_mem_upperWythoffFibSet (by omega : 1 ≤ k) with hkA | hkB
      · rw [hqA_k hkA] at hkeq
        have hlt : perturbedGreedyUpperBound k < perturbedGreedyUpperBound j := by
          rw [perturbedGreedyUpperBound_def, perturbedGreedyUpperBound_def]
          exact strictMono_lowerWythoffFib hkj
        omega
      · rw [hqB_k hkB] at hkeq
        have hle := perturbedGreedyLowerBound_le_upperBound (by omega : 1 ≤ k)
        have hlt : perturbedGreedyUpperBound k < perturbedGreedyUpperBound j := by
          rw [perturbedGreedyUpperBound_def, perturbedGreedyUpperBound_def]
          exact strictMono_lowerWythoffFib hkj
        omega
  constructor
  · intro hjA x
    have hn_ge : perturbedGreedyLowerBound j - 1 ≤ perturbedGreedyPrefixLimit j := by
      have hmem : j ∈ partitionSetTwo ∪ partitionSetThree := partitionSetTwo_union_three ▸ hjA
      rcases (Set.mem_union _ _ _).1 hmem with hj2 | hj3
      · rw [hn2 hj2]
      · rw [hn3 hj3]; omega
    rw [mem_perturbedGreedyExcludedSet_iff, hW, Set.mem_Icc]
    constructor
    · rintro (hU | hW')
      · exact hU_lt x hU
      · omega
    · intro hx
      by_cases hx_lo : x ≤ perturbedGreedyLowerBound j - 1
      · exact Or.inl (hcov_lim x (le_trans hx_lo hn_ge))
      · exact Or.inr (by omega)
  · intro hjB x
    have hlim := hn1 (by rwa [partitionSetOne_eq_upperWythoffFibSet])
    obtain ⟨hcov, hnot⟩ := (perturbedGreedyPrefixLimit_eq_iff (by omega : 1 ≤ j)).1 hlim
    rw [mem_perturbedGreedyExcludedSet_iff, hW, Set.mem_Icc]
    constructor
    · rintro (hU | hW')
      · refine ⟨hU_lt x hU, ?_⟩
        intro hx_eq
        apply hnot
        have h_add :
            ((perturbedGreedyLowerBound j - 2 : ℕ) : ℤ) + 1 = (x : ℤ) := by omega
        rwa [h_add]
      · omega
    · rintro ⟨hxM, hx_ne⟩
      by_cases hx_lo : x ≤ perturbedGreedyLowerBound j - 2
      · exact Or.inl (hcov x hx_lo)
      · exact Or.inr (by omega)

/-- Direct `Set ℤ` equality form of Theorem 3.1(v) for $j \ge 6$:
$S^\star_j \cap \mathbb{Z}_{\ge 0} = \{0, \dots, M^\star(j)\}$ for $j \in A^\star$, and
$\{0, \dots, M^\star(j)\} \setminus \{m^\star(j) - 1\}$ for $j \in B^\star$. -/
theorem perturbedGreedyExcludedSet_inter_Ici_zero {j : ℕ} (hj : 6 ≤ j) :
    (j ∈ lowerWythoffFibSet →
      perturbedGreedyExcludedSet j ∩ Set.Ici 0 =
        Set.Icc 0 (perturbedGreedyUpperBound j : ℤ)) ∧
    (j ∈ upperWythoffFibSet →
      perturbedGreedyExcludedSet j ∩ Set.Ici 0 =
        Set.Icc 0 (perturbedGreedyUpperBound j : ℤ) \
          {(perturbedGreedyLowerBound j : ℤ) - 1}) := by
  have hm4 := four_le_perturbedGreedyLowerBound hj
  obtain ⟨hA, hB⟩ := perturbedGreedyExcludedSet_inter_nonneg hj
  constructor
  · intro hjA
    ext z
    simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Icc]
    constructor
    · rintro ⟨hzS, hz0⟩
      obtain ⟨x, rfl⟩ := Int.eq_ofNat_of_zero_le hz0
      exact ⟨hz0, by exact_mod_cast (hA hjA x).1 hzS⟩
    · rintro ⟨hz0, hzM⟩
      obtain ⟨x, rfl⟩ := Int.eq_ofNat_of_zero_le hz0
      exact ⟨(hA hjA x).2 (by exact_mod_cast hzM), hz0⟩
  · intro hjB
    ext z
    simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_sdiff, Set.mem_Icc,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨hzS, hz0⟩
      obtain ⟨x, rfl⟩ := Int.eq_ofNat_of_zero_le hz0
      obtain ⟨hxM, hxne⟩ := (hB hjB x).1 hzS
      exact ⟨⟨hz0, by exact_mod_cast hxM⟩, by omega⟩
    · rintro ⟨⟨hz0, hzM⟩, hzne⟩
      obtain ⟨x, rfl⟩ := Int.eq_ofNat_of_zero_le hz0
      exact ⟨(hB hjB x).2 ⟨by exact_mod_cast hzM, by omega⟩, hz0⟩

/-- For every $j \ge 6$, $q^\star_j = M^\star(j) + 1$ if $j \in A^\star$, and $m^\star(j) - 1$
if $j \in B^\star$. -/
theorem perturbedGreedySeq_ge_six {j : ℕ} (hj : 6 ≤ j) :
    (j ∈ lowerWythoffFibSet → perturbedGreedySeq j = perturbedGreedyUpperBound j + 1) ∧
    (j ∈ upperWythoffFibSet → perturbedGreedySeq j = perturbedGreedyLowerBound j - 1) :=
  (struct_induction_step j hj).2.2

/-- Integer-cast version of `perturbedGreedySeq_ge_six` for $j \ge 6$. -/
theorem intCast_perturbedGreedySeq_ge_six {j : ℕ} (hj : 6 ≤ j) :
    (j ∈ lowerWythoffFibSet →
      (perturbedGreedySeq j : ℤ) = (perturbedGreedyUpperBound j : ℤ) + 1) ∧
    (j ∈ upperWythoffFibSet →
      (perturbedGreedySeq j : ℤ) = (perturbedGreedyLowerBound j : ℤ) - 1) := by
  have hm4 := four_le_perturbedGreedyLowerBound hj
  obtain ⟨hA, hB⟩ := perturbedGreedySeq_ge_six hj
  exact ⟨fun hjA ↦ by rw [hA hjA]; omega, fun hjB ↦ by rw [hB hjB]; omega⟩

/-- Complete piecewise characterization of $q^\star_j$ for all $j \in \mathbb{N}$:
$q^\star_j = L(j)$ for $0 \le j \le 5$, $M^\star(j) + 1$ for $j \ge 6$ in $A^\star$, and
$m^\star(j) - 1$ for $j \ge 6$ in $B^\star$. -/
theorem perturbedGreedySeq_eq_formula (j : ℕ) :
    (j ≤ 5 → perturbedGreedySeq j = perturbedGreedyInitial j) ∧
    (6 ≤ j → j ∈ lowerWythoffFibSet → perturbedGreedySeq j = perturbedGreedyUpperBound j + 1) ∧
    (6 ≤ j → j ∈ upperWythoffFibSet → perturbedGreedySeq j = perturbedGreedyLowerBound j - 1) :=
  ⟨perturbedGreedySeq_le_five,
   fun hj hA ↦ (perturbedGreedySeq_ge_six hj).1 hA,
   fun hj hB ↦ (perturbedGreedySeq_ge_six hj).2 hB⟩

end StructureTheorem

end Papers.arxiv_2607_00814
