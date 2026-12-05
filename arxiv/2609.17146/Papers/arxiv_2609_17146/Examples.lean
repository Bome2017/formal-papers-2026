module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Como, Fabio Fagnani, Stephane
   Durand, "Intervention problems in the Linear Threshold Model: a general formulation and new
   results", arXiv:2609.17146, https://arxiv.org/abs/2609.17146. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_17146.GeneralBounds
public import Papers.arxiv_2609_17146.Undirected

/-!
# Analytical LCIS Solutions on Line, Ring, and Tree Graphs

This module formalizes Examples 5.4 and 5.5 of Subsection 5.1 (*Some basic examples*), deriving
closed-form permutation costs, optimal activation orderings, and optimal intervention costs for the
unit-linear Least Cost Influence Problem (LCIS) on line, ring, and tree graphs:

1. **Line graphs `L_n = SimpleGraph.pathGraph n` and ring graphs `R_n = SimpleGraph.cycleGraph n`**:
   - Exact cost formula for the identity activation order (`lcisPermCost_pathGraph_one`,
     `lcisPermCost_pathGraph_one_of_bounds`, `lcisPermCost_cycleGraph_one`,
     `lcisPermCost_cycleGraph_one_of_bounds`) and its specialization to constant thresholds
     `c ∈ [0, 1 / 2]` (`lcisPermCost_pathGraph_one_const_of_le_half`,
     `one_mem_lcisOptimalPerms_pathGraph_const_of_le_half`,
     `lcisPermCost_cycleGraph_one_const_of_le_half`,
     `one_mem_lcisOptimalPerms_cycleGraph_const_of_le_half`).
   - Optimality in the low-threshold regime `0 ≤ θ i ≤ 1 / 2`
     (`lcisOptimalCost_pathGraph_of_le_half`, `one_mem_lcisOptimalPerms_pathGraph_iff`,
     `mem_lcisOptimalPerms_pathGraph_iff_of_le_half_of_isGreedy`,
     `lcisOptimalCost_cycleGraph_of_le_half`, `one_mem_lcisOptimalPerms_cycleGraph_iff`,
     `mem_lcisOptimalPerms_cycleGraph_iff_of_le_half_of_isGreedy`).
   - Exact solution and reversed-greedy optimal permutation characterization in the complementary
     high-threshold regime `1 / 2 ≤ θ i ≤ 1` via reversal duality
     (`lcisOptimalCost_pathGraph_of_half_le`, `lcisOptimalCost_cycleGraph_of_half_le`,
     `mem_lcisOptimalPerms_pathGraph_iff_of_half_le_of_isGreedy_reversePerm`,
     `mem_lcisOptimalPerms_cycleGraph_iff_of_half_le_of_isGreedy_reversePerm`), together with a
     witness on `pathGraph 3` showing an optimal high-threshold ordering need not be greedy or start
     at a minimizer of `θ_i w_i` (`exists_pathGraph_three_high_threshold_optimal_not_greedy`) and a
     counterexample on `pathGraph 2` isolating the degree-`1` endpoint factor
     (`exists_pathGraph_two_high_threshold_endpoint_counterexample`).
2. **Unweighted trees `T : SimpleGraph (Fin n)` (`T.IsTree`)**:
   - Exact maximum endogenous weight `maxActivatedWeight (T.adjMatrix ℝ) = n - 1`, coincidence
     `lcisCostMin = lcisCostMax = lcisOptimalCost = ∑ i, θ i * w_i - (n - 1)` whenever
     `∀ i, 1 ≤ θ i * w_i`, and optimality of *every* greedy permutation
     (`SimpleGraph.IsTree.mem_lcisOptimalPerms_of_isGreedyPerm`).

## Main declarations

- **Line and ring graphs**:
  - `pathGraph_degree_zero`, `pathGraph_degree_last`, `pathGraph_degree_interior`,
    `pathGraph_degree_le_two`, `cycleGraph_degree_eq_two`.
  - `lcisPermCost_pathGraph_one`, `lcisPermCost_pathGraph_one_of_bounds`,
    `lcisPermCost_cycleGraph_one`, `lcisPermCost_cycleGraph_one_of_bounds`,
    `lcisPermCost_pathGraph_one_const_of_le_half`,
    `one_mem_lcisOptimalPerms_pathGraph_const_of_le_half`,
    `lcisPermCost_cycleGraph_one_const_of_le_half`,
    `one_mem_lcisOptimalPerms_cycleGraph_const_of_le_half`.
  - `isGreedyPerm_pathGraph_one`, `isGreedyPerm_cycleGraph_one`,
    `lcisOptimalCost_pathGraph_of_le_half`, `one_mem_lcisOptimalPerms_pathGraph_iff`,
    `mem_lcisOptimalPerms_pathGraph_iff_of_le_half_of_isGreedy`,
    `lcisOptimalCost_cycleGraph_of_le_half`, `one_mem_lcisOptimalPerms_cycleGraph_iff`,
    `mem_lcisOptimalPerms_cycleGraph_iff_of_le_half_of_isGreedy`.
  - `lcisOptimalCost_pathGraph_of_half_le`, `lcisOptimalCost_cycleGraph_of_half_le`,
    `mem_lcisOptimalPerms_pathGraph_iff_of_half_le_of_isGreedy_reversePerm`,
    `mem_lcisOptimalPerms_cycleGraph_iff_of_half_le_of_isGreedy_reversePerm`,
    `exists_pathGraph_three_high_threshold_optimal_not_greedy`,
    `exists_pathGraph_two_high_threshold_endpoint_counterexample`.
- **Unweighted trees**:
  - `SimpleGraph.IsTree.maxActivatedWeight_adjMatrix`,
    `SimpleGraph.IsTree.lcisCostMin_eq_sum_sub`,
    `SimpleGraph.IsTree.lcisCostMax_eq_sum_sub`,
    `SimpleGraph.IsTree.lcisOptimalCost_eq_sum_sub`,
    `SimpleGraph.IsTree.lcisPermCost_eq_sum_sub_of_isGreedyPerm`,
    `SimpleGraph.IsTree.mem_lcisOptimalPerms_of_isGreedyPerm`.

## Source correspondence

- `Mitter-arxiv.tex`:
  - Subsection 5.1, Example 5.4 (`\label{ex:ring0}`,
    Figure `\ref{fig:line}`, lines 547–595):
    `lcisPermCost_pathGraph_one`, `lcisPermCost_pathGraph_one_of_bounds`,
    `lcisPermCost_cycleGraph_one`, `lcisPermCost_cycleGraph_one_of_bounds`,
    `lcisPermCost_pathGraph_one_const_of_le_half`,
    `one_mem_lcisOptimalPerms_pathGraph_const_of_le_half`,
    `lcisPermCost_cycleGraph_one_const_of_le_half`,
    `one_mem_lcisOptimalPerms_cycleGraph_const_of_le_half`,
    `isGreedyPerm_pathGraph_one`, `isGreedyPerm_cycleGraph_one`,
    `lcisOptimalCost_pathGraph_of_le_half`, `one_mem_lcisOptimalPerms_pathGraph_iff`,
    `mem_lcisOptimalPerms_pathGraph_iff_of_le_half_of_isGreedy`,
    `lcisOptimalCost_cycleGraph_of_le_half`, `one_mem_lcisOptimalPerms_cycleGraph_iff`,
    `mem_lcisOptimalPerms_cycleGraph_iff_of_le_half_of_isGreedy`,
    `lcisOptimalCost_pathGraph_of_half_le`, `lcisOptimalCost_cycleGraph_of_half_le`,
    `mem_lcisOptimalPerms_pathGraph_iff_of_half_le_of_isGreedy_reversePerm`,
    `mem_lcisOptimalPerms_cycleGraph_iff_of_half_le_of_isGreedy_reversePerm`,
    `exists_pathGraph_three_high_threshold_optimal_not_greedy`,
    `exists_pathGraph_two_high_threshold_endpoint_counterexample`.
  - Subsection 5.1, Example 5.5 (lines 598–601):
    `SimpleGraph.IsTree.maxActivatedWeight_adjMatrix`,
    `SimpleGraph.IsTree.lcisCostMin_eq_sum_sub`,
    `SimpleGraph.IsTree.lcisCostMax_eq_sum_sub`,
    `SimpleGraph.IsTree.lcisOptimalCost_eq_sum_sub`,
    `SimpleGraph.IsTree.lcisPermCost_eq_sum_sub_of_isGreedyPerm`,
    `SimpleGraph.IsTree.mem_lcisOptimalPerms_of_isGreedyPerm`.

## Formalization Notes

- **Internal consistency of greedy optimality in Example 5.4 (line 567)**:
  Line 567 invokes Proposition 4.4's overstated claim that any `\mathcal{G}`-greedy permutation is
  optimal when `\theta_i \le 1 / 2`, yet immediately remarks that `id` is optimal if and only if
  `w_1 \theta_1 = \min_i \{w_i \theta_i\}`. On connected unweighted graphs of maximum degree at
  most `2` (such as `L_n` and `R_n`), greedy permutations are optimal if and only if their initial
  agent minimizes `\theta_i w_i` (`mem_lcisOptimalPerms_pathGraph_iff_of_le_half_of_isGreedy`,
  `mem_lcisOptimalPerms_cycleGraph_iff_of_le_half_of_isGreedy`).
- **Endpoint degree factor in Example 5.4 (`\label{ex:ring0}`, lines 583–584)**:
  Lines 583–584 express the optimal cost for `\theta_i \ge 1 / 2` jointly for `L_n` and `R_n` as
  `\min_i (1 - \theta_i) w_i + \sum_i (2 \theta_i - 1)`, substituting `w_i = 2` inside the sum.
  While exact on `R_n` (`lcisOptimalCost_cycleGraph_of_half_le`), on `L_n` the two endpoints have
  degree `1`, so the true cost is `\min_i (1 - \theta_i) w_i + \sum_i (\theta_i - 1 / 2) w_i`
  (`lcisOptimalCost_pathGraph_of_half_le`). On `SimpleGraph.pathGraph 2` with `\theta_i = 3 / 4`,
  `lcisOptimalCost W \theta = 3 / 4 \ne 5 / 4`
  (`exists_pathGraph_two_high_threshold_endpoint_counterexample`).
-/

public section

namespace Papers.arxiv_2609_17146

/-! ### Example 5.4: Line and ring graphs -/

section LineAndRing

private lemma pathGraph_neighborFinset_zero {n : ℕ} (hn : 2 ≤ n) :
    (SimpleGraph.pathGraph n).neighborFinset ⟨0, by omega⟩ = {⟨1, by omega⟩} := by
  ext j
  simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj, Finset.mem_singleton,
    Fin.ext_iff]
  constructor
  · rintro (hj | hj) <;> omega
  · intro hj; exact Or.inl (by omega)

private lemma pathGraph_neighborFinset_last {n : ℕ} (hn : 2 ≤ n) :
    (SimpleGraph.pathGraph n).neighborFinset ⟨n - 1, by omega⟩ = {⟨n - 2, by omega⟩} := by
  ext j
  simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj, Finset.mem_singleton,
    Fin.ext_iff]
  constructor
  · rintro (hj | hj) <;> omega
  · intro hj; exact Or.inr (by omega)

private lemma pathGraph_neighborFinset_interior {n : ℕ} {i : Fin n}
    (hi0 : 0 < (i : ℕ)) (hin : (i : ℕ) + 1 < n) :
    (SimpleGraph.pathGraph n).neighborFinset i =
      {⟨(i : ℕ) - 1, by omega⟩, ⟨(i : ℕ) + 1, hin⟩} := by
  ext j
  simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj, Finset.mem_insert,
    Finset.mem_singleton, Fin.ext_iff]
  constructor
  · rintro (hj | hj)
    · right; omega
    · left; omega
  · rintro (hj | hj)
    · right; omega
    · left; omega

/-- Endpoint degree of vertex `0` in `SimpleGraph.pathGraph n` for `n ≥ 2`. -/
theorem pathGraph_degree_zero {n : ℕ} (hn : 2 ≤ n) :
    (SimpleGraph.pathGraph n).degree ⟨0, by omega⟩ = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, pathGraph_neighborFinset_zero hn,
    Finset.card_singleton]

/-- Endpoint degree of vertex `n - 1` in `SimpleGraph.pathGraph n` for `n ≥ 2`. -/
theorem pathGraph_degree_last {n : ℕ} (hn : 2 ≤ n) :
    (SimpleGraph.pathGraph n).degree ⟨n - 1, by omega⟩ = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, pathGraph_neighborFinset_last hn,
    Finset.card_singleton]

/-- Interior vertex degree `2` in `SimpleGraph.pathGraph n`. -/
theorem pathGraph_degree_interior {n : ℕ} {i : Fin n}
    (hi0 : 0 < (i : ℕ)) (hin : (i : ℕ) + 1 < n) :
    (SimpleGraph.pathGraph n).degree i = 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, pathGraph_neighborFinset_interior hi0 hin,
    Finset.card_pair (by intro h; simp [Fin.ext_iff] at h)]

/-- Every vertex in `SimpleGraph.pathGraph n` has degree at most `2`. -/
theorem pathGraph_degree_le_two (n : ℕ) (i : Fin n) :
    (SimpleGraph.pathGraph n).degree i ≤ 2 := by
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
  · have hn : n = 0 := by omega
    subst hn
    exact i.elim0
  · fin_cases i
    decide
  · by_cases hi0 : (i : ℕ) = 0
    · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi, pathGraph_degree_zero (by omega)]; norm_num
    · by_cases hilast : (i : ℕ) = n - 1
      · have hi : i = ⟨n - 1, by omega⟩ := Fin.ext hilast
        rw [hi, pathGraph_degree_last (by omega)]; norm_num
      · rw [pathGraph_degree_interior (by omega) (by omega)]

/-- Every vertex in `SimpleGraph.cycleGraph n` (`n ≥ 3`) has degree `2`. -/
theorem cycleGraph_degree_eq_two {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    (SimpleGraph.cycleGraph n).degree i = 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  exact SimpleGraph.cycleGraph_degree_three_le

private lemma activatedWeight_pathGraph_one_zero {n : ℕ} (hn : 2 ≤ n) :
    activatedWeight ((SimpleGraph.pathGraph n).adjMatrix ℝ) 1 ⟨0, by omega⟩ = 0 := by
  rw [activatedWeight_def]
  have hzero : Finset.univ.filter
      (fun s : Fin n ↦ s < (1 : Equiv.Perm (Fin n)).symm ⟨0, by omega⟩) = ∅ := by
    ext s
    have hsymm : (1 : Equiv.Perm (Fin n)).symm ⟨0, by omega⟩ = ⟨0, by omega⟩ := rfl
    simp [hsymm, Fin.lt_def]
  rw [hzero, Finset.sum_empty]

private lemma activatedWeight_pathGraph_one_of_pos {n : ℕ} {i : Fin n} (hi0 : 0 < (i : ℕ)) :
    activatedWeight ((SimpleGraph.pathGraph n).adjMatrix ℝ) 1 i = 1 := by
  rw [activatedWeight_def]
  have hfilt : Finset.univ.filter (fun s : Fin n ↦ s < (1 : Equiv.Perm (Fin n)).symm i ∧
      (SimpleGraph.pathGraph n).Adj i ((1 : Equiv.Perm (Fin n)) s)) =
      {⟨(i : ℕ) - 1, by omega⟩} := by
    ext s
    have hsymm : (1 : Equiv.Perm (Fin n)).symm i = i := rfl
    have happ : ∀ x : Fin n, (1 : Equiv.Perm (Fin n)) x = x := fun _ ↦ rfl
    simp only [Finset.mem_filter, Finset.mem_univ, hsymm, happ, true_and,
      SimpleGraph.pathGraph_adj, Fin.lt_def, Finset.mem_singleton, Fin.ext_iff]
    constructor
    · rintro ⟨hslt, hadj | hadj⟩ <;> omega
    · intro hs; refine ⟨by omega, Or.inr (by omega)⟩
  have hsum : ∑ s ∈ Finset.univ.filter (· < (1 : Equiv.Perm (Fin n)).symm i),
      ((SimpleGraph.pathGraph n).adjMatrix ℝ) i ((1 : Equiv.Perm (Fin n)) s) =
      ∑ s ∈ Finset.univ.filter (fun s : Fin n ↦ s < (1 : Equiv.Perm (Fin n)).symm i ∧
        (SimpleGraph.pathGraph n).Adj i ((1 : Equiv.Perm (Fin n)) s)), (1 : ℝ) := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hslt : s < (1 : Equiv.Perm (Fin n)).symm i
    · by_cases hadj : (SimpleGraph.pathGraph n).Adj i ((1 : Equiv.Perm (Fin n)) s)
      · simp [hslt, SimpleGraph.adjMatrix_apply]
      · simp [hslt, SimpleGraph.adjMatrix_apply]
    · simp [hslt]
  rw [hsum, hfilt, Finset.sum_singleton]

private lemma activatedWeight_cycleGraph_one_zero {n : ℕ} (hn : 3 ≤ n) :
    activatedWeight ((SimpleGraph.cycleGraph n).adjMatrix ℝ) 1 ⟨0, by omega⟩ = 0 := by
  rw [activatedWeight_def]
  have hzero : Finset.univ.filter
      (fun s : Fin n ↦ s < (1 : Equiv.Perm (Fin n)).symm ⟨0, by omega⟩) = ∅ := by
    ext s
    have hsymm : (1 : Equiv.Perm (Fin n)).symm ⟨0, by omega⟩ = ⟨0, by omega⟩ := rfl
    simp [hsymm, Fin.lt_def]
  rw [hzero, Finset.sum_empty]

private lemma cycleGraph_adj_iff_nat {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) :
    (SimpleGraph.cycleGraph n).Adj i j ↔
      (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) ∨
      ((i : ℕ) = 0 ∧ (j : ℕ) = n - 1) ∨ ((i : ℕ) = n - 1 ∧ (j : ℕ) = 0) := by
  rcases eq_or_ne j i with rfl | hne
  · have hj := j.isLt
    have hloopless : ¬ (SimpleGraph.cycleGraph n).Adj j j :=
      (SimpleGraph.cycleGraph n).loopless.irrefl j
    constructor
    · intro h; exact (hloopless h).elim
    · intro h; rcases h with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  · rw [SimpleGraph.cycleGraph_adj']
    have hi := i.isLt
    have hj := j.isLt
    by_cases hji : j ≤ i
    · have hlt : j < i := lt_of_le_of_ne hji hne
      have hval1 : ((i - j : Fin n) : ℕ) = (i : ℕ) - (j : ℕ) := Fin.coe_sub_iff_le.mpr hji
      have hval2 : ((j - i : Fin n) : ℕ) = n + (j : ℕ) - (i : ℕ) := Fin.coe_sub_iff_lt.mpr hlt
      have hji_nat : (j : ℕ) < (i : ℕ) := hlt
      rw [hval1, hval2]
      omega
    · have hlt : i < j := lt_of_not_ge hji
      have hval1 : ((i - j : Fin n) : ℕ) = n + (i : ℕ) - (j : ℕ) := Fin.coe_sub_iff_lt.mpr hlt
      have hval2 : ((j - i : Fin n) : ℕ) = (j : ℕ) - (i : ℕ) :=
        Fin.coe_sub_iff_le.mpr (le_of_lt hlt)
      have hij_nat : (i : ℕ) < (j : ℕ) := hlt
      rw [hval1, hval2]
      omega

private lemma activatedWeight_cycleGraph_one_interior {n : ℕ} (hn : 3 ≤ n) {i : Fin n}
    (hi0 : 0 < (i : ℕ)) (hin : (i : ℕ) + 1 < n) :
    activatedWeight ((SimpleGraph.cycleGraph n).adjMatrix ℝ) 1 i = 1 := by
  rw [activatedWeight_def]
  have hfilt : Finset.univ.filter (fun s : Fin n ↦ s < (1 : Equiv.Perm (Fin n)).symm i ∧
      (SimpleGraph.cycleGraph n).Adj i ((1 : Equiv.Perm (Fin n)) s)) =
      {⟨(i : ℕ) - 1, by omega⟩} := by
    ext s
    have hsymm : (1 : Equiv.Perm (Fin n)).symm i = i := rfl
    have happ : ∀ x : Fin n, (1 : Equiv.Perm (Fin n)) x = x := fun _ ↦ rfl
    simp only [Finset.mem_filter, Finset.mem_univ, hsymm, happ, true_and,
      cycleGraph_adj_iff_nat hn, Fin.lt_def, Finset.mem_singleton, Fin.ext_iff]
    constructor
    · rintro ⟨hslt, h1 | h2 | h3 | h4⟩ <;> omega
    · intro hs; refine ⟨by omega, Or.inr (Or.inl (by omega))⟩
  have hsum : ∑ s ∈ Finset.univ.filter (· < (1 : Equiv.Perm (Fin n)).symm i),
      ((SimpleGraph.cycleGraph n).adjMatrix ℝ) i ((1 : Equiv.Perm (Fin n)) s) =
      ∑ s ∈ Finset.univ.filter (fun s : Fin n ↦ s < (1 : Equiv.Perm (Fin n)).symm i ∧
        (SimpleGraph.cycleGraph n).Adj i ((1 : Equiv.Perm (Fin n)) s)), (1 : ℝ) := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hslt : s < (1 : Equiv.Perm (Fin n)).symm i
    · by_cases hadj : (SimpleGraph.cycleGraph n).Adj i ((1 : Equiv.Perm (Fin n)) s)
      · simp [hslt, SimpleGraph.adjMatrix_apply]
      · simp [hslt, SimpleGraph.adjMatrix_apply]
    · simp [hslt]
  rw [hsum, hfilt, Finset.sum_singleton]

private lemma activatedWeight_cycleGraph_one_last {n : ℕ} (hn : 3 ≤ n) :
    activatedWeight ((SimpleGraph.cycleGraph n).adjMatrix ℝ) 1 ⟨n - 1, by omega⟩ = 2 := by
  rw [activatedWeight_def]
  have hfilt : Finset.univ.filter (fun s : Fin n ↦
      s < (1 : Equiv.Perm (Fin n)).symm ⟨n - 1, by omega⟩ ∧
      (SimpleGraph.cycleGraph n).Adj ⟨n - 1, by omega⟩ ((1 : Equiv.Perm (Fin n)) s)) =
      {⟨0, by omega⟩, ⟨n - 2, by omega⟩} := by
    ext s
    have hsymm : (1 : Equiv.Perm (Fin n)).symm ⟨n - 1, by omega⟩ = ⟨n - 1, by omega⟩ := rfl
    have happ : ∀ x : Fin n, (1 : Equiv.Perm (Fin n)) x = x := fun _ ↦ rfl
    simp only [Finset.mem_filter, Finset.mem_univ, hsymm, happ, true_and,
      cycleGraph_adj_iff_nat hn, Fin.lt_def, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff]
    constructor
    · rintro ⟨hslt, h1 | h2 | h3 | h4⟩ <;> omega
    · rintro (hs | hs)
      · refine ⟨by omega, Or.inr (Or.inr (Or.inr (by omega)))⟩
      · refine ⟨by omega, Or.inr (Or.inl (by omega))⟩
  have hsum : ∑ s ∈ Finset.univ.filter (· < (1 : Equiv.Perm (Fin n)).symm ⟨n - 1, by omega⟩),
      ((SimpleGraph.cycleGraph n).adjMatrix ℝ) ⟨n - 1, by omega⟩
        ((1 : Equiv.Perm (Fin n)) s) =
      ∑ s ∈ Finset.univ.filter (fun s : Fin n ↦
        s < (1 : Equiv.Perm (Fin n)).symm ⟨n - 1, by omega⟩ ∧
        (SimpleGraph.cycleGraph n).Adj ⟨n - 1, by omega⟩ ((1 : Equiv.Perm (Fin n)) s)),
        (1 : ℝ) := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hslt : s < (1 : Equiv.Perm (Fin n)).symm ⟨n - 1, by omega⟩
    · by_cases hadj : (SimpleGraph.cycleGraph n).Adj ⟨n - 1, by omega⟩
          ((1 : Equiv.Perm (Fin n)) s)
      · simp [hslt, SimpleGraph.adjMatrix_apply]
      · simp [hslt, SimpleGraph.adjMatrix_apply]
    · simp [hslt]
  rw [hsum, hfilt, Finset.sum_pair (by intro h; simp [Fin.ext_iff] at h; omega)]
  norm_num

private lemma sum_fin_split_endpoints {n : ℕ} (hn : 2 ≤ n) (f : Fin n → ℝ) :
    ∑ i : Fin n, f i =
      f ⟨0, by omega⟩ +
        (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ 0 < (k : ℕ) ∧ (k : ℕ) + 1 < n), f k) +
        f ⟨n - 1, by omega⟩ := by
  let S := Finset.univ.filter (fun k : Fin n ↦ 0 < (k : ℕ) ∧ (k : ℕ) + 1 < n)
  have h0_not : ⟨0, by omega⟩ ∉ S := by simp [S]
  have hlast_not : ⟨n - 1, by omega⟩ ∉ S := by
    intro h
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h
    omega
  have h0_ne : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by
    simp [Fin.ext_iff]; omega
  have hlast_not_ins : (⟨0, by omega⟩ : Fin n) ∉ insert ⟨n - 1, by omega⟩ S := by
    simp [h0_ne, h0_not]
  have huniv : (Finset.univ : Finset (Fin n)) =
      insert ⟨0, by omega⟩ (insert ⟨n - 1, by omega⟩ S) := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_insert, S, Finset.mem_filter, true_and,
      Fin.ext_iff, true_iff]
    omega
  conv_lhs => rw [huniv]
  rw [Finset.sum_insert hlast_not_ins, Finset.sum_insert hlast_not]
  ring

/-- Exact LCIS cost of the identity permutation `1` on the line graph `SimpleGraph.pathGraph n`
(`n ≥ 2`) for an arbitrary threshold vector `θ`. -/
theorem lcisPermCost_pathGraph_one {n : ℕ} (hn : 2 ≤ n) (θ : Fin n → ℝ) :
    lcisPermCost ((SimpleGraph.pathGraph n).adjMatrix ℝ) θ 1 =
      max 0 (θ ⟨0, by omega⟩) +
        (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ 0 < (k : ℕ) ∧ (k : ℕ) + 1 < n),
          max 0 (2 * θ k - 1)) +
        max 0 (θ ⟨n - 1, by omega⟩ - 1) := by
  rw [lcisPermCost_eq_sum, sum_fin_split_endpoints hn]
  congr 1
  · congr 1
    · rw [outWeight_adjMatrix, pathGraph_degree_zero hn,
        activatedWeight_pathGraph_one_zero hn]
      simp
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      rw [outWeight_adjMatrix, pathGraph_degree_interior hk.1 hk.2,
        activatedWeight_pathGraph_one_of_pos hk.1]
      push_cast; ring_nf
  · rw [outWeight_adjMatrix, pathGraph_degree_last hn,
      activatedWeight_pathGraph_one_of_pos (by simp; omega)]
    push_cast; ring_nf

/-- Under `0 ≤ θ₀` and `θ_{n-1} ≤ 1`, the identity permutation cost on `SimpleGraph.pathGraph n`
(`n ≥ 2`) equals `w₀ * θ₀ + ∑_{1 ≤ k < n - 1} max 0 (2 * θ_k - 1)`. -/
theorem lcisPermCost_pathGraph_one_of_bounds {n : ℕ} (hn : 2 ≤ n) {θ : Fin n → ℝ}
    (hθ0 : 0 ≤ θ ⟨0, by omega⟩) (hθn : θ ⟨n - 1, by omega⟩ ≤ 1) :
    lcisPermCost ((SimpleGraph.pathGraph n).adjMatrix ℝ) θ 1 =
      ((SimpleGraph.pathGraph n).adjMatrix ℝ).outWeight ⟨0, by omega⟩ * θ ⟨0, by omega⟩ +
        ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ 0 < (k : ℕ) ∧ (k : ℕ) + 1 < n),
          max 0 (2 * θ k - 1) := by
  rw [lcisPermCost_pathGraph_one hn θ, max_eq_right hθ0, max_eq_left (sub_nonpos.mpr hθn),
    outWeight_adjMatrix, pathGraph_degree_zero hn]
  push_cast; ring

/-- Exact LCIS cost of the identity permutation `1` on the ring graph `SimpleGraph.cycleGraph n`
(`n ≥ 3`) for an arbitrary threshold vector `θ`. -/
theorem lcisPermCost_cycleGraph_one {n : ℕ} (hn : 3 ≤ n) (θ : Fin n → ℝ) :
    lcisPermCost ((SimpleGraph.cycleGraph n).adjMatrix ℝ) θ 1 =
      max 0 (2 * θ ⟨0, by omega⟩) +
        (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ 0 < (k : ℕ) ∧ (k : ℕ) + 1 < n),
          max 0 (2 * θ k - 1)) +
        max 0 (2 * θ ⟨n - 1, by omega⟩ - 2) := by
  rw [lcisPermCost_eq_sum, sum_fin_split_endpoints (by omega)]
  congr 1
  · congr 1
    · rw [outWeight_adjMatrix, cycleGraph_degree_eq_two hn,
        activatedWeight_cycleGraph_one_zero hn]
      push_cast; ring_nf
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      rw [outWeight_adjMatrix, cycleGraph_degree_eq_two hn,
        activatedWeight_cycleGraph_one_interior hn hk.1 hk.2]
      push_cast; ring_nf
  · rw [outWeight_adjMatrix, cycleGraph_degree_eq_two hn,
      activatedWeight_cycleGraph_one_last hn]
    push_cast; ring_nf

/-- Under `0 ≤ θ₀` and `θ_{n-1} ≤ 1`, the identity permutation cost on `SimpleGraph.cycleGraph n`
(`n ≥ 3`) equals `w₀ * θ₀ + ∑_{1 ≤ k < n - 1} max 0 (2 * θ_k - 1)`. -/
theorem lcisPermCost_cycleGraph_one_of_bounds {n : ℕ} (hn : 3 ≤ n) {θ : Fin n → ℝ}
    (hθ0 : 0 ≤ θ ⟨0, by omega⟩) (hθn : θ ⟨n - 1, by omega⟩ ≤ 1) :
    lcisPermCost ((SimpleGraph.cycleGraph n).adjMatrix ℝ) θ 1 =
      ((SimpleGraph.cycleGraph n).adjMatrix ℝ).outWeight ⟨0, by omega⟩ * θ ⟨0, by omega⟩ +
        ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ 0 < (k : ℕ) ∧ (k : ℕ) + 1 < n),
          max 0 (2 * θ k - 1) := by
  rw [lcisPermCost_cycleGraph_one hn θ, max_eq_right (by linarith),
    max_eq_left (by linarith), outWeight_adjMatrix, cycleGraph_degree_eq_two hn]
  push_cast; ring

/-- The identity permutation `1` is greedy on `SimpleGraph.pathGraph n` for `n ≥ 2`. -/
theorem isGreedyPerm_pathGraph_one {n : ℕ} (hn : 2 ≤ n) :
    IsGreedyPerm ((SimpleGraph.pathGraph n).adjMatrix ℝ) 1 := by
  intro t ht
  have ht0 : 0 < (t : ℕ) := lt_of_lt_of_le (sinkCount_pos (by omega) _) ht
  refine ⟨⟨(t : ℕ) - 1, by omega⟩, Fin.lt_def.mpr (by dsimp only; omega), ?_⟩
  have happ : ∀ x : Fin n, (1 : Equiv.Perm (Fin n)) x = x := fun _ ↦ rfl
  rw [supportDigraph_adjMatrix, SimpleGraph.toDigraph_adj, happ, happ, SimpleGraph.pathGraph_adj]
  exact Or.inr (by dsimp only; omega)

/-- The identity permutation `1` is greedy on `SimpleGraph.cycleGraph n` for `n ≥ 3`. -/
theorem isGreedyPerm_cycleGraph_one {n : ℕ} (hn : 3 ≤ n) :
    IsGreedyPerm ((SimpleGraph.cycleGraph n).adjMatrix ℝ) 1 := by
  intro t ht
  have ht0 : 0 < (t : ℕ) := lt_of_lt_of_le (sinkCount_pos (by omega) _) ht
  refine ⟨⟨(t : ℕ) - 1, by omega⟩, Fin.lt_def.mpr (by dsimp only; omega), ?_⟩
  have happ : ∀ x : Fin n, (1 : Equiv.Perm (Fin n)) x = x := fun _ ↦ rfl
  rw [supportDigraph_adjMatrix, SimpleGraph.toDigraph_adj, happ, happ, cycleGraph_adj_iff_nat hn]
  exact Or.inr (Or.inl (by dsimp only; omega))

private lemma walk_to_reflTransGen {V : Type*} {G : SimpleGraph V} {u v : V} (w : G.Walk u v) :
    Relation.ReflTransGen G.Adj u v := by
  induction w with
  | nil => exact .refl
  | @cons _ b _ hadj _ ih => exact .head hadj ih

private lemma sinkMinCost_adjMatrix_of_connected {n : ℕ} (hn : 0 < n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hConn : G.Connected) (θ : Fin n → ℝ) :
    sinkMinCost (G.adjMatrix ℝ) θ =
      Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun i ↦ θ i * (G.adjMatrix ℝ).outWeight i) := by
  let W := G.adjMatrix ℝ
  have hsymm : W.supportDigraph.IsSymmetric :=
    (isUndirectedWeightMatrix_adjMatrix G).isSymmetric_supportDigraph
  have hall : ∀ i : Fin n, W.supportDigraph.toSCC i = W.supportDigraph.toSCC ⟨0, hn⟩ := by
    intro i
    rw [Digraph.toSCC_eq_iff, supportDigraph_adjMatrix]
    obtain ⟨w1⟩ := hConn.preconnected i ⟨0, hn⟩
    obtain ⟨w2⟩ := hConn.preconnected ⟨0, hn⟩ i
    exact ⟨walk_to_reflTransGen w1, walk_to_reflTransGen w2⟩
  have hsinkFinset : sinkSCCFinset W = {W.supportDigraph.toSCC ⟨0, hn⟩} := by
    ext C
    rw [mem_sinkSCCFinset_iff, Finset.mem_singleton]
    refine ⟨fun _ ↦ ?_, fun hC ↦ hC ▸ Digraph.isSink_of_isSymmetric hsymm _⟩
    obtain ⟨i, rfl⟩ := W.supportDigraph.toSCC_surjective C
    exact hall i
  have hfin_univ : (W.supportDigraph.toSCC ⟨0, hn⟩).finset = Finset.univ := by
    ext i; simp [hall i]
  rw [sinkMinCost_def, hsinkFinset, Finset.sum_singleton]
  refine le_antisymm ?_ ?_
  · exact Finset.le_inf' _ _ fun i _ ↦
      Finset.inf'_le (fun j ↦ θ j * W.outWeight j) (by rw [hfin_univ]; simp)
  · exact Finset.le_inf' _ _ fun i _ ↦
      Finset.inf'_le (fun j ↦ θ j * W.outWeight j) (Finset.mem_univ i)

private lemma sinkCount_adjMatrix_of_connected {n : ℕ} (hn : 0 < n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hConn : G.Connected) :
    sinkCount (G.adjMatrix ℝ) = 1 := by
  let W := G.adjMatrix ℝ
  have hsymm : W.supportDigraph.IsSymmetric :=
    (isUndirectedWeightMatrix_adjMatrix G).isSymmetric_supportDigraph
  have hall : ∀ i : Fin n, W.supportDigraph.toSCC i = W.supportDigraph.toSCC ⟨0, hn⟩ := by
    intro i
    rw [Digraph.toSCC_eq_iff, supportDigraph_adjMatrix]
    obtain ⟨w1⟩ := hConn.preconnected i ⟨0, hn⟩
    obtain ⟨w2⟩ := hConn.preconnected ⟨0, hn⟩ i
    exact ⟨walk_to_reflTransGen w1, walk_to_reflTransGen w2⟩
  have hsinkFinset : sinkSCCFinset W = {W.supportDigraph.toSCC ⟨0, hn⟩} := by
    ext C
    rw [mem_sinkSCCFinset_iff, Finset.mem_singleton]
    refine ⟨fun _ ↦ ?_, fun hC ↦ hC ▸ Digraph.isSink_of_isSymmetric hsymm _⟩
    obtain ⟨i, rfl⟩ := W.supportDigraph.toSCC_surjective C
    exact hall i
  rw [sinkCount_def, hsinkFinset, Finset.card_singleton]

private lemma lcisOptimalCost_of_connected_degree_le_two_of_le_half {n : ℕ} (hn : 0 < n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hConn : G.Connected)
    (hdeg2 : ∀ i, G.degree i ≤ 2) {θ : Fin n → ℝ} (hθ0 : 0 ≤ θ) (hθhalf : ∀ i, θ i ≤ 1 / 2) :
    lcisOptimalCost (G.adjMatrix ℝ) θ =
      Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun i ↦ θ i * (G.adjMatrix ℝ).outWeight i) := by
  have hdeg1 : ∀ i, θ i * (G.adjMatrix ℝ).outWeight i ≤ 1 := fun i ↦ by
    rw [outWeight_adjMatrix]
    have hdi : (G.degree i : ℝ) ≤ 2 := by exact_mod_cast hdeg2 i
    nlinarith [hθ0 i, hθhalf i]
  rw [lcisOptimalCost_eq_sinkMinCost_of_isUnweightedMatrix (isUnweightedMatrix_adjMatrix G)
    hθ0 hdeg1, sinkMinCost_adjMatrix_of_connected hn hConn θ]

private lemma mem_lcisOptimalPerms_iff_of_connected_degree_le_two_of_le_half {n : ℕ} (hn : 0 < n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hConn : G.Connected)
    (hdeg2 : ∀ i, G.degree i ≤ 2) {θ : Fin n → ℝ} (hθ0 : 0 ≤ θ) (hθhalf : ∀ i, θ i ≤ 1 / 2)
    {σ : Equiv.Perm (Fin n)} (hg : IsGreedyPerm (G.adjMatrix ℝ) σ) :
    σ ∈ lcisOptimalPerms (G.adjMatrix ℝ) θ ↔
      θ (σ ⟨0, hn⟩) * (G.adjMatrix ℝ).outWeight (σ ⟨0, hn⟩) =
        Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
          (fun i ↦ θ i * (G.adjMatrix ℝ).outWeight i) := by
  have hdeg1 : ∀ i, θ i * (G.adjMatrix ℝ).outWeight i ≤ 1 := fun i ↦ by
    rw [outWeight_adjMatrix]
    have hdi : (G.degree i : ℝ) ≤ 2 := by exact_mod_cast hdeg2 i
    nlinarith [hθ0 i, hθhalf i]
  have hcost_eq : lcisPermCost (G.adjMatrix ℝ) θ σ =
      θ (σ ⟨0, hn⟩) * (G.adjMatrix ℝ).outWeight (σ ⟨0, hn⟩) := by
    rw [lcisPermCost_eq_sum_of_isGreedyPerm_of_isUnweightedMatrix (isUnweightedMatrix_adjMatrix G)
      hθ0 hdeg1 hg, sinkCount_adjMatrix_of_connected hn hConn]
    have hfilt : Finset.univ.filter (fun t : Fin n ↦ (t : ℕ) < 1) = {⟨0, hn⟩} := by
      ext t; simp [Fin.ext_iff]
    rw [hfilt, Finset.sum_singleton]
  rw [mem_lcisOptimalPerms_iff_lcisPermCost_eq
    (isUnweightedMatrix_adjMatrix G).isNonnegWeightMatrix θ σ, hcost_eq,
    lcisOptimalCost_of_connected_degree_le_two_of_le_half hn hConn hdeg2 hθ0 hθhalf]

/-- Optimal LCIS cost on `SimpleGraph.pathGraph n` (`n ≥ 2`) when `0 ≤ θ i ≤ 1 / 2` for all `i`.
-/
theorem lcisOptimalCost_pathGraph_of_le_half {n : ℕ} (hn : 2 ≤ n) {θ : Fin n → ℝ}
    (hθ0 : 0 ≤ θ) (hθhalf : ∀ i, θ i ≤ 1 / 2) :
    lcisOptimalCost ((SimpleGraph.pathGraph n).adjMatrix ℝ) θ =
      Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        (fun i ↦ θ i * ((SimpleGraph.pathGraph n).adjMatrix ℝ).outWeight i) :=
  lcisOptimalCost_of_connected_degree_le_two_of_le_half (by omega)
    (SimpleGraph.connected_pathGraph_add_one (n - 1) |> fun h ↦ by
      have hn1 : n - 1 + 1 = n := by omega
      exact hn1 ▸ h)
    (pathGraph_degree_le_two n) hθ0 hθhalf

/-- On `SimpleGraph.pathGraph n` (`n ≥ 2`) with `0 ≤ θ i ≤ 1 / 2`, the identity permutation `1` is
optimal if and only if `θ₀ * w₀ = min_i (θ_i * w_i)`. -/
theorem one_mem_lcisOptimalPerms_pathGraph_iff {n : ℕ} (hn : 2 ≤ n) {θ : Fin n → ℝ}
    (hθ0 : 0 ≤ θ) (hθhalf : ∀ i, θ i ≤ 1 / 2) :
    (1 : Equiv.Perm (Fin n)) ∈ lcisOptimalPerms ((SimpleGraph.pathGraph n).adjMatrix ℝ) θ ↔
      θ ⟨0, by omega⟩ * ((SimpleGraph.pathGraph n).adjMatrix ℝ).outWeight ⟨0, by omega⟩ =
        Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
          (fun i ↦ θ i * ((SimpleGraph.pathGraph n).adjMatrix ℝ).outWeight i) := by
  have hConn : (SimpleGraph.pathGraph n).Connected := by
    have hn1 : n - 1 + 1 = n := by omega
    exact hn1 ▸ SimpleGraph.connected_pathGraph_add_one (n - 1)
  simpa using mem_lcisOptimalPerms_iff_of_connected_degree_le_two_of_le_half (by omega) hConn
    (pathGraph_degree_le_two n) hθ0 hθhalf (isGreedyPerm_pathGraph_one hn)

/-- Optimal LCIS cost on `SimpleGraph.cycleGraph n` (`n ≥ 3`) when `0 ≤ θ i ≤ 1 / 2` for all `i`.
-/
theorem lcisOptimalCost_cycleGraph_of_le_half {n : ℕ} (hn : 3 ≤ n) {θ : Fin n → ℝ}
    (hθ0 : 0 ≤ θ) (hθhalf : ∀ i, θ i ≤ 1 / 2) :
    lcisOptimalCost ((SimpleGraph.cycleGraph n).adjMatrix ℝ) θ =
      Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        (fun i ↦ θ i * ((SimpleGraph.cycleGraph n).adjMatrix ℝ).outWeight i) := by
  have hConn : (SimpleGraph.cycleGraph n).Connected := by
    have hn1 : n - 1 + 1 = n := by omega
    exact hn1 ▸ SimpleGraph.connected_cycleGraph_add_one
  exact lcisOptimalCost_of_connected_degree_le_two_of_le_half (by omega) hConn
    (fun i ↦ le_of_eq (cycleGraph_degree_eq_two hn i)) hθ0 hθhalf

/-- On `SimpleGraph.cycleGraph n` (`n ≥ 3`) with `0 ≤ θ i ≤ 1 / 2`, the identity permutation `1` is
optimal if and only if `θ₀ * w₀ = min_i (θ_i * w_i)`. -/
theorem one_mem_lcisOptimalPerms_cycleGraph_iff {n : ℕ} (hn : 3 ≤ n) {θ : Fin n → ℝ}
    (hθ0 : 0 ≤ θ) (hθhalf : ∀ i, θ i ≤ 1 / 2) :
    (1 : Equiv.Perm (Fin n)) ∈ lcisOptimalPerms ((SimpleGraph.cycleGraph n).adjMatrix ℝ) θ ↔
      θ ⟨0, by omega⟩ * ((SimpleGraph.cycleGraph n).adjMatrix ℝ).outWeight ⟨0, by omega⟩ =
        Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
          (fun i ↦ θ i * ((SimpleGraph.cycleGraph n).adjMatrix ℝ).outWeight i) := by
  have hConn : (SimpleGraph.cycleGraph n).Connected := by
    have hn1 : n - 1 + 1 = n := by omega
    exact hn1 ▸ SimpleGraph.connected_cycleGraph_add_one
  simpa using mem_lcisOptimalPerms_iff_of_connected_degree_le_two_of_le_half (by omega) hConn
    (fun i ↦ le_of_eq (cycleGraph_degree_eq_two hn i)) hθ0 hθhalf (isGreedyPerm_cycleGraph_one hn)

/-- For a constant threshold `c ∈ [0, 1 / 2]`, the identity permutation cost on
`SimpleGraph.pathGraph n` (`n ≥ 2`) equals `c * w₀`. -/
theorem lcisPermCost_pathGraph_one_const_of_le_half {n : ℕ} (hn : 2 ≤ n) {c : ℝ}
    (hc0 : 0 ≤ c) (hchalf : c ≤ 1 / 2) :
    lcisPermCost ((SimpleGraph.pathGraph n).adjMatrix ℝ) (fun _ ↦ c) 1 =
      c * ((SimpleGraph.pathGraph n).adjMatrix ℝ).outWeight ⟨0, by omega⟩ := by
  rw [lcisPermCost_pathGraph_one_of_bounds hn hc0 (by linarith)]
  have hzero : ∑ _ ∈ Finset.univ.filter (fun k : Fin n ↦ 0 < (k : ℕ) ∧ (k : ℕ) + 1 < n),
      max (0 : ℝ) (2 * c - 1) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ max_eq_left (by linarith)
  rw [hzero, add_zero, mul_comm]

/-- For a constant threshold `c ∈ [0, 1 / 2]`, the identity permutation `1` is optimal on
`SimpleGraph.pathGraph n` (`n ≥ 2`). -/
theorem one_mem_lcisOptimalPerms_pathGraph_const_of_le_half {n : ℕ} (hn : 2 ≤ n) {c : ℝ}
    (hc0 : 0 ≤ c) (hchalf : c ≤ 1 / 2) :
    (1 : Equiv.Perm (Fin n)) ∈
      lcisOptimalPerms ((SimpleGraph.pathGraph n).adjMatrix ℝ) (fun _ ↦ c) := by
  rw [one_mem_lcisOptimalPerms_pathGraph_iff hn (fun _ ↦ hc0) (fun _ ↦ hchalf)]
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' _ _ fun i _ ↦ ?_
    rw [outWeight_adjMatrix, outWeight_adjMatrix, pathGraph_degree_zero hn]
    have hi : 1 ≤ (SimpleGraph.pathGraph n).degree i := by
      by_cases hi0 : (i : ℕ) = 0
      · have hi' : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [hi', pathGraph_degree_zero hn]
      · by_cases hilast : (i : ℕ) = n - 1
        · have hi' : i = ⟨n - 1, by omega⟩ := Fin.ext hilast
          rw [hi', pathGraph_degree_last hn]
        · rw [pathGraph_degree_interior (by omega) (by omega)]
          norm_num
    have hi_real : (1 : ℝ) ≤ ((SimpleGraph.pathGraph n).degree i : ℝ) := by exact_mod_cast hi
    push_cast
    nlinarith
  · exact Finset.inf'_le (fun i ↦ c * ((SimpleGraph.pathGraph n).adjMatrix ℝ).outWeight i)
      (Finset.mem_univ ⟨0, by omega⟩)

/-- For a constant threshold `c ∈ [0, 1 / 2]`, the identity permutation cost on
`SimpleGraph.cycleGraph n` (`n ≥ 3`) equals `c * w₀`. -/
theorem lcisPermCost_cycleGraph_one_const_of_le_half {n : ℕ} (hn : 3 ≤ n) {c : ℝ}
    (hc0 : 0 ≤ c) (hchalf : c ≤ 1 / 2) :
    lcisPermCost ((SimpleGraph.cycleGraph n).adjMatrix ℝ) (fun _ ↦ c) 1 =
      c * ((SimpleGraph.cycleGraph n).adjMatrix ℝ).outWeight ⟨0, by omega⟩ := by
  rw [lcisPermCost_cycleGraph_one_of_bounds hn hc0 (by linarith)]
  have hzero : ∑ _ ∈ Finset.univ.filter (fun k : Fin n ↦ 0 < (k : ℕ) ∧ (k : ℕ) + 1 < n),
      max (0 : ℝ) (2 * c - 1) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ max_eq_left (by linarith)
  rw [hzero, add_zero, mul_comm]

/-- For a constant threshold `c ∈ [0, 1 / 2]`, the identity permutation `1` is optimal on
`SimpleGraph.cycleGraph n` (`n ≥ 3`). -/
theorem one_mem_lcisOptimalPerms_cycleGraph_const_of_le_half {n : ℕ} (hn : 3 ≤ n) {c : ℝ}
    (hc0 : 0 ≤ c) (hchalf : c ≤ 1 / 2) :
    (1 : Equiv.Perm (Fin n)) ∈
      lcisOptimalPerms ((SimpleGraph.cycleGraph n).adjMatrix ℝ) (fun _ ↦ c) := by
  rw [one_mem_lcisOptimalPerms_cycleGraph_iff hn (fun _ ↦ hc0) (fun _ ↦ hchalf)]
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' _ _ fun i _ ↦ ?_
    rw [outWeight_adjMatrix, outWeight_adjMatrix, cycleGraph_degree_eq_two hn,
      cycleGraph_degree_eq_two hn]
  · exact Finset.inf'_le (fun i ↦ c * ((SimpleGraph.cycleGraph n).adjMatrix ℝ).outWeight i)
      (Finset.mem_univ ⟨0, by omega⟩)

/-- On `SimpleGraph.pathGraph n` (`n ≥ 2`) with `0 ≤ θ i ≤ 1 / 2`, a greedy permutation `σ` is
optimal if and only if its initial vertex `σ 0` minimizes `θ_i * w_i`. -/
theorem mem_lcisOptimalPerms_pathGraph_iff_of_le_half_of_isGreedy {n : ℕ} (hn : 2 ≤ n)
    {θ : Fin n → ℝ} (hθ0 : 0 ≤ θ) (hθhalf : ∀ i, θ i ≤ 1 / 2) {σ : Equiv.Perm (Fin n)}
    (hg : IsGreedyPerm ((SimpleGraph.pathGraph n).adjMatrix ℝ) σ) :
    σ ∈ lcisOptimalPerms ((SimpleGraph.pathGraph n).adjMatrix ℝ) θ ↔
      θ (σ ⟨0, by omega⟩) *
          ((SimpleGraph.pathGraph n).adjMatrix ℝ).outWeight (σ ⟨0, by omega⟩) =
        Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
          (fun i ↦ θ i * ((SimpleGraph.pathGraph n).adjMatrix ℝ).outWeight i) := by
  have hConn : (SimpleGraph.pathGraph n).Connected := by
    have hn1 : n - 1 + 1 = n := by omega
    exact hn1 ▸ SimpleGraph.connected_pathGraph_add_one (n - 1)
  exact mem_lcisOptimalPerms_iff_of_connected_degree_le_two_of_le_half (by omega) hConn
    (pathGraph_degree_le_two n) hθ0 hθhalf hg

/-- On `SimpleGraph.cycleGraph n` (`n ≥ 3`) with `0 ≤ θ i ≤ 1 / 2`, a greedy permutation `σ` is
optimal if and only if its initial vertex `σ 0` minimizes `θ_i * w_i`. -/
theorem mem_lcisOptimalPerms_cycleGraph_iff_of_le_half_of_isGreedy {n : ℕ} (hn : 3 ≤ n)
    {θ : Fin n → ℝ} (hθ0 : 0 ≤ θ) (hθhalf : ∀ i, θ i ≤ 1 / 2) {σ : Equiv.Perm (Fin n)}
    (hg : IsGreedyPerm ((SimpleGraph.cycleGraph n).adjMatrix ℝ) σ) :
    σ ∈ lcisOptimalPerms ((SimpleGraph.cycleGraph n).adjMatrix ℝ) θ ↔
      θ (σ ⟨0, by omega⟩) *
          ((SimpleGraph.cycleGraph n).adjMatrix ℝ).outWeight (σ ⟨0, by omega⟩) =
        Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
          (fun i ↦ θ i * ((SimpleGraph.cycleGraph n).adjMatrix ℝ).outWeight i) := by
  have hConn : (SimpleGraph.cycleGraph n).Connected := by
    have hn1 : n - 1 + 1 = n := by omega
    exact hn1 ▸ SimpleGraph.connected_cycleGraph_add_one
  exact mem_lcisOptimalPerms_iff_of_connected_degree_le_two_of_le_half (by omega) hConn
    (fun i ↦ le_of_eq (cycleGraph_degree_eq_two hn i)) hθ0 hθhalf hg

private lemma lcisOptimalCost_of_connected_degree_le_two_of_half_le {n : ℕ} (hn : 0 < n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hConn : G.Connected)
    (hdeg2 : ∀ i, G.degree i ≤ 2) {θ : Fin n → ℝ}
    (hθhalf : ∀ i, 1 / 2 ≤ θ i) (hθ1 : ∀ i, θ i ≤ 1) :
    lcisOptimalCost (G.adjMatrix ℝ) θ =
      Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun i ↦ (1 - θ i) * (G.adjMatrix ℝ).outWeight i) +
        ∑ i, (θ i - 1 / 2) * (G.adjMatrix ℝ).outWeight i := by
  have hcomp0 : 0 ≤ 1 - θ := fun i ↦ sub_nonneg.mpr (hθ1 i)
  have hcomphalf : ∀ i, (1 - θ) i ≤ 1 / 2 := fun i ↦ by
    simp only [Pi.sub_apply, Pi.one_apply]; linarith [hθhalf i]
  rw [lcisOptimalCost_eq_one_sub_add_sum (isUndirectedWeightMatrix_adjMatrix G) θ,
    lcisOptimalCost_of_connected_degree_le_two_of_le_half hn hConn hdeg2 hcomp0 hcomphalf]
  simp only [Pi.sub_apply, Pi.one_apply]

/-- Exact optimal LCIS cost on `SimpleGraph.pathGraph n` (`n ≥ 2`) in the high-threshold regime
`1 / 2 ≤ θ i ≤ 1`, obtained via reversal duality. -/
theorem lcisOptimalCost_pathGraph_of_half_le {n : ℕ} (hn : 2 ≤ n) {θ : Fin n → ℝ}
    (hθhalf : ∀ i, 1 / 2 ≤ θ i) (hθ1 : ∀ i, θ i ≤ 1) :
    lcisOptimalCost ((SimpleGraph.pathGraph n).adjMatrix ℝ) θ =
      Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        (fun i ↦ (1 - θ i) * ((SimpleGraph.pathGraph n).adjMatrix ℝ).outWeight i) +
        ∑ i, (θ i - 1 / 2) * ((SimpleGraph.pathGraph n).adjMatrix ℝ).outWeight i := by
  have hConn : (SimpleGraph.pathGraph n).Connected := by
    have hn1 : n - 1 + 1 = n := by omega
    exact hn1 ▸ SimpleGraph.connected_pathGraph_add_one (n - 1)
  exact lcisOptimalCost_of_connected_degree_le_two_of_half_le (by omega) hConn
    (pathGraph_degree_le_two n) hθhalf hθ1

/-- Exact optimal LCIS cost on `SimpleGraph.cycleGraph n` (`n ≥ 3`) in the high-threshold regime
`1 / 2 ≤ θ i ≤ 1`, where every vertex has degree `2`. -/
theorem lcisOptimalCost_cycleGraph_of_half_le {n : ℕ} (hn : 3 ≤ n) {θ : Fin n → ℝ}
    (hθhalf : ∀ i, 1 / 2 ≤ θ i) (hθ1 : ∀ i, θ i ≤ 1) :
    lcisOptimalCost ((SimpleGraph.cycleGraph n).adjMatrix ℝ) θ =
      Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        (fun i ↦ (1 - θ i) * ((SimpleGraph.cycleGraph n).adjMatrix ℝ).outWeight i) +
        ∑ i, (2 * θ i - 1) := by
  have hConn : (SimpleGraph.cycleGraph n).Connected := by
    have hn1 : n - 1 + 1 = n := by omega
    exact hn1 ▸ SimpleGraph.connected_cycleGraph_add_one
  rw [lcisOptimalCost_of_connected_degree_le_two_of_half_le (by omega) hConn
    (fun i ↦ le_of_eq (cycleGraph_degree_eq_two hn i)) hθhalf hθ1]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [outWeight_adjMatrix, cycleGraph_degree_eq_two hn i]
  push_cast; ring

/-- Concrete counterexample on `SimpleGraph.pathGraph 2`: for `θ_i = 3 / 4 ∈ [1 / 2, 1]`, the
optimal cost is `3 / 4`, whereas replacing `w_i` by `2` inside the sum yields `5 / 4`. -/
theorem exists_pathGraph_two_high_threshold_endpoint_counterexample :
    ∃ θ : Fin 2 → ℝ,
      let W : Matrix (Fin 2) (Fin 2) ℝ := (SimpleGraph.pathGraph 2).adjMatrix ℝ
      IsUndirectedWeightMatrix W ∧
        IsUnweightedMatrix W ∧
        (SimpleGraph.pathGraph 2).Connected ∧
        (∀ i, θ i ∈ Set.Icc (1 / 2) 1) ∧
        lcisOptimalCost W θ = 3 / 4 ∧
        Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (1 - θ i) * W.outWeight i) +
          ∑ i, (2 * θ i - 1) = 5 / 4 ∧
        lcisOptimalCost W θ ≠
          Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (1 - θ i) * W.outWeight i) +
            ∑ i, (2 * θ i - 1) := by
  refine ⟨fun _ ↦ 3 / 4, ?_⟩
  dsimp only
  set G : SimpleGraph (Fin 2) := SimpleGraph.pathGraph 2
  set W : Matrix (Fin 2) (Fin 2) ℝ := G.adjMatrix ℝ
  set θ : Fin 2 → ℝ := fun _ ↦ 3 / 4
  have hw0 : W.outWeight 0 = 1 := by
    change ((SimpleGraph.pathGraph 2).adjMatrix ℝ).outWeight ⟨0, by omega⟩ = 1
    rw [outWeight_adjMatrix, pathGraph_degree_zero (by omega)]; norm_num
  have hw1 : W.outWeight 1 = 1 := by
    change ((SimpleGraph.pathGraph 2).adjMatrix ℝ).outWeight ⟨1, by omega⟩ = 1
    rw [outWeight_adjMatrix, pathGraph_degree_last (by omega)]; norm_num
  have hOpt : lcisOptimalCost W θ = 3 / 4 := by
    rw [lcisOptimalCost_pathGraph_of_half_le (by omega)
      (fun _ ↦ by norm_num [θ]) (fun _ ↦ by norm_num [θ]), Fin.sum_univ_two]
    have hinf : Finset.univ.inf' Finset.univ_nonempty (fun i : Fin 2 ↦ (1 - θ i) * W.outWeight i) =
        1 / 4 := by
      refine le_antisymm ?_ ?_
      · exact (Finset.inf'_le _ (Finset.mem_univ (0 : Fin 2))).trans_eq
          (by norm_num [θ, hw0])
      · rw [Finset.le_inf'_iff]; intro i _; fin_cases i <;> norm_num [θ, hw0, hw1]
    rw [hinf]
    simp only [outWeight_adjMatrix, θ]
    have hd0 : (SimpleGraph.pathGraph 2).degree 0 = 1 := pathGraph_degree_zero (by omega)
    have hd1 : (SimpleGraph.pathGraph 2).degree 1 = 1 := pathGraph_degree_last (by omega)
    rw [hd0, hd1]
    norm_num
  have hrhs : Finset.univ.inf' Finset.univ_nonempty (fun i : Fin 2 ↦ (1 - θ i) * W.outWeight i) +
      ∑ i : Fin 2, (2 * θ i - 1) = 5 / 4 := by
    have hinf : Finset.univ.inf' Finset.univ_nonempty (fun i : Fin 2 ↦ (1 - θ i) * W.outWeight i) =
        1 / 4 := by
      refine le_antisymm ?_ ?_
      · exact (Finset.inf'_le _ (Finset.mem_univ (0 : Fin 2))).trans_eq
          (by norm_num [θ, hw0])
      · rw [Finset.le_inf'_iff]; intro i _; fin_cases i <;> norm_num [θ, hw0, hw1]
    rw [hinf, Fin.sum_univ_two]; norm_num [θ]
  exact ⟨isUndirectedWeightMatrix_adjMatrix G, isUnweightedMatrix_adjMatrix G,
    SimpleGraph.connected_pathGraph_add_one 1, fun _ ↦ by norm_num [θ], hOpt, hrhs, by linarith⟩

private lemma
    mem_lcisOptimalPerms_iff_of_connected_degree_le_two_of_half_le_of_isGreedy_reversePerm
    {n : ℕ} (hn : 0 < n) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hConn : G.Connected)
    (hdeg2 : ∀ i, G.degree i ≤ 2) {θ : Fin n → ℝ} (hθhalf : ∀ i, 1 / 2 ≤ θ i)
    (hθ1 : ∀ i, θ i ≤ 1) {σ : Equiv.Perm (Fin n)}
    (hg : IsGreedyPerm (G.adjMatrix ℝ) (reversePerm σ)) :
    σ ∈ lcisOptimalPerms (G.adjMatrix ℝ) θ ↔
      (1 - θ (σ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)) *
          (G.adjMatrix ℝ).outWeight (σ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) =
        Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
          (fun i ↦ (1 - θ i) * (G.adjMatrix ℝ).outWeight i) := by
  have hcomp0 : 0 ≤ 1 - θ := fun i ↦ sub_nonneg.mpr (hθ1 i)
  have hcomphalf : ∀ i, (1 - θ) i ≤ 1 / 2 := fun i ↦ by
    simp only [Pi.sub_apply, Pi.one_apply]; linarith [hθhalf i]
  have hrev0 : reversePerm σ ⟨0, hn⟩ = σ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := by
    rw [reversePerm_apply]
    congr 1
  rw [(isUndirectedWeightMatrix_adjMatrix G).mem_lcisOptimalPerms_iff_reversePerm_mem_one_sub θ σ,
    mem_lcisOptimalPerms_iff_of_connected_degree_le_two_of_le_half hn hConn hdeg2 hcomp0 hcomphalf
      hg,
    hrev0]
  simp only [Pi.sub_apply, Pi.one_apply]

/-- On `SimpleGraph.pathGraph n` (`n ≥ 2`) with `1 / 2 ≤ θ i ≤ 1`, a reverse-greedy permutation
`σ` (`IsGreedyPerm _ (reversePerm σ)`) is optimal if and only if its final vertex `σ (n - 1)`
minimizes `(1 - θ_i) * w_i`. -/
theorem mem_lcisOptimalPerms_pathGraph_iff_of_half_le_of_isGreedy_reversePerm {n : ℕ} (hn : 2 ≤ n)
    {θ : Fin n → ℝ} (hθhalf : ∀ i, 1 / 2 ≤ θ i) (hθ1 : ∀ i, θ i ≤ 1)
    {σ : Equiv.Perm (Fin n)}
    (hg : IsGreedyPerm ((SimpleGraph.pathGraph n).adjMatrix ℝ) (reversePerm σ)) :
    σ ∈ lcisOptimalPerms ((SimpleGraph.pathGraph n).adjMatrix ℝ) θ ↔
      (1 - θ (σ ⟨n - 1, by omega⟩)) *
          ((SimpleGraph.pathGraph n).adjMatrix ℝ).outWeight (σ ⟨n - 1, by omega⟩) =
        Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
          (fun i ↦ (1 - θ i) * ((SimpleGraph.pathGraph n).adjMatrix ℝ).outWeight i) := by
  have hConn : (SimpleGraph.pathGraph n).Connected := by
    have hn1 : n - 1 + 1 = n := by omega
    exact hn1 ▸ SimpleGraph.connected_pathGraph_add_one (n - 1)
  exact
    mem_lcisOptimalPerms_iff_of_connected_degree_le_two_of_half_le_of_isGreedy_reversePerm
      (by omega) hConn (pathGraph_degree_le_two n) hθhalf hθ1 hg

/-- On `SimpleGraph.cycleGraph n` (`n ≥ 3`) with `1 / 2 ≤ θ i ≤ 1`, a reverse-greedy permutation
`σ` (`IsGreedyPerm _ (reversePerm σ)`) is optimal if and only if its final vertex `σ (n - 1)`
minimizes `(1 - θ_i) * w_i`. -/
theorem mem_lcisOptimalPerms_cycleGraph_iff_of_half_le_of_isGreedy_reversePerm {n : ℕ}
    (hn : 3 ≤ n) {θ : Fin n → ℝ} (hθhalf : ∀ i, 1 / 2 ≤ θ i) (hθ1 : ∀ i, θ i ≤ 1)
    {σ : Equiv.Perm (Fin n)}
    (hg : IsGreedyPerm ((SimpleGraph.cycleGraph n).adjMatrix ℝ) (reversePerm σ)) :
    σ ∈ lcisOptimalPerms ((SimpleGraph.cycleGraph n).adjMatrix ℝ) θ ↔
      (1 - θ (σ ⟨n - 1, by omega⟩)) *
          ((SimpleGraph.cycleGraph n).adjMatrix ℝ).outWeight (σ ⟨n - 1, by omega⟩) =
        Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
          (fun i ↦ (1 - θ i) * ((SimpleGraph.cycleGraph n).adjMatrix ℝ).outWeight i) := by
  have hConn : (SimpleGraph.cycleGraph n).Connected := by
    have hn1 : n - 1 + 1 = n := by omega
    exact hn1 ▸ SimpleGraph.connected_cycleGraph_add_one
  exact
    mem_lcisOptimalPerms_iff_of_connected_degree_le_two_of_half_le_of_isGreedy_reversePerm
      (by omega) hConn (fun i ↦ le_of_eq (cycleGraph_degree_eq_two hn i)) hθhalf hθ1 hg

/-- Witness on `SimpleGraph.pathGraph 3` with `θ = ![3 / 4, 7 / 8, 5 / 8]` (`θ_i ∈ (1 / 2, 1)`):
the permutation `σ = Equiv.swap 1 2` (`(0, 2, 1)`) is optimal (`σ ∈ lcisOptimalPerms W θ`), yet
`σ` is not `𝒢`-greedy (`¬ IsGreedyPerm W σ`) and its initial vertex `σ 0` does not minimize
`θ_i * w_i`. -/
theorem exists_pathGraph_three_high_threshold_optimal_not_greedy :
    ∃ (θ : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)),
      let W : Matrix (Fin 3) (Fin 3) ℝ := (SimpleGraph.pathGraph 3).adjMatrix ℝ
      IsUndirectedWeightMatrix W ∧
        IsUnweightedMatrix W ∧
        (SimpleGraph.pathGraph 3).Connected ∧
        (∀ i, θ i ∈ Set.Ioo (1 / 2) 1) ∧
        σ ∈ lcisOptimalPerms W θ ∧
        ¬ IsGreedyPerm W σ ∧
        Finset.univ.inf' Finset.univ_nonempty (fun i ↦ θ i * W.outWeight i) <
          θ (σ 0) * W.outWeight (σ 0) := by
  let θ : Fin 3 → ℝ := ![3 / 4, 7 / 8, 5 / 8]
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  refine ⟨θ, σ, ?_⟩
  dsimp only
  set G : SimpleGraph (Fin 3) := SimpleGraph.pathGraph 3
  set W : Matrix (Fin 3) (Fin 3) ℝ := G.adjMatrix ℝ
  have hConn : G.Connected := SimpleGraph.connected_pathGraph_add_one 2
  have hq : sinkCount W = 1 := sinkCount_adjMatrix_of_connected (by omega) hConn
  have hadj01 : G.Adj 0 1 := SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)
  have hadj12 : G.Adj 1 2 := SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)
  have hnadj20 : ¬ G.Adj 2 0 := by rw [SimpleGraph.pathGraph_adj]; decide
  have hw0 : W.outWeight 0 = 1 := by
    change ((SimpleGraph.pathGraph 3).adjMatrix ℝ).outWeight ⟨0, by decide⟩ = 1
    rw [outWeight_adjMatrix, pathGraph_degree_zero (by decide)]; norm_num
  have hw1 : W.outWeight 1 = 2 := by
    change ((SimpleGraph.pathGraph 3).adjMatrix ℝ).outWeight ⟨1, by decide⟩ = 2
    rw [outWeight_adjMatrix, pathGraph_degree_interior (by decide) (by decide)]; norm_num
  have hw2 : W.outWeight 2 = 1 := by
    change ((SimpleGraph.pathGraph 3).adjMatrix ℝ).outWeight ⟨2, by decide⟩ = 1
    rw [outWeight_adjMatrix, pathGraph_degree_last (by decide)]; norm_num
  have hrev_greedy : IsGreedyPerm W (reversePerm σ) := by
    intro t ht
    rw [hq] at ht
    fin_cases t
    · simp at ht
    · refine ⟨0, by decide, ?_⟩
      change (W.supportDigraph).Adj (reversePerm σ 1) (reversePerm σ 0)
      rw [supportDigraph_adjMatrix, SimpleGraph.toDigraph_adj, reversePerm_apply,
        reversePerm_apply]
      have hr1 : (1 : Fin 3).rev = 1 := by decide
      have hr0 : (0 : Fin 3).rev = 2 := by decide
      rw [hr1, hr0]
      simp only [σ, Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact hadj12.symm
    · refine ⟨0, by decide, ?_⟩
      change (W.supportDigraph).Adj (reversePerm σ 2) (reversePerm σ 0)
      rw [supportDigraph_adjMatrix, SimpleGraph.toDigraph_adj, reversePerm_apply,
        reversePerm_apply]
      have hr2 : (2 : Fin 3).rev = 0 := by decide
      have hr0 : (0 : Fin 3).rev = 2 := by decide
      rw [hr2, hr0]
      simp only [σ, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2)]
      exact hadj01
  have hθ_mem : ∀ i, θ i ∈ Set.Ioo (1 / 2) 1 := fun i ↦ by
    rw [Set.mem_Ioo]
    fin_cases i <;> dsimp only [θ] <;> norm_num
  have hσ_opt : σ ∈ lcisOptimalPerms W θ := by
    rw [mem_lcisOptimalPerms_pathGraph_iff_of_half_le_of_isGreedy_reversePerm (by omega)
      (fun i ↦ (hθ_mem i).1.le) (fun i ↦ (hθ_mem i).2.le) hrev_greedy]
    have hσ2 : σ ⟨3 - 1, by omega⟩ = 1 := by
      change σ 2 = 1
      simp [σ]
    rw [hσ2, hw1]
    refine le_antisymm ?_ ?_
    · refine Finset.le_inf' _ _ fun i _ ↦ ?_
      fin_cases i
      · change (1 - θ 1) * 2 ≤ (1 - θ 0) * W.outWeight 0
        rw [hw0]; dsimp only [θ]; norm_num
      · change (1 - θ 1) * 2 ≤ (1 - θ 1) * W.outWeight 1
        rw [hw1]
      · change (1 - θ 1) * 2 ≤ (1 - θ 2) * W.outWeight 2
        rw [hw2]; dsimp only [θ]; norm_num
    · refine (Finset.inf'_le (fun i ↦ (1 - θ i) * W.outWeight i)
        (Finset.mem_univ (1 : Fin 3))).trans_eq ?_
      rw [hw1]
  have hnot_greedy : ¬ IsGreedyPerm W σ := by
    intro hg
    obtain ⟨s, hs, hadj⟩ := hg 1 (by rw [hq]; simp)
    have hs0 : s = 0 := Fin.ext (by have : (s : ℕ) < 1 := hs; omega)
    subst hs0
    rw [supportDigraph_adjMatrix, SimpleGraph.toDigraph_adj] at hadj
    have hσ0 : σ 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
    have hσ1 : σ 1 = 2 := Equiv.swap_apply_left 1 2
    rw [hσ1, hσ0] at hadj
    exact hnadj20 hadj
  have hnot_min : Finset.univ.inf' Finset.univ_nonempty (fun i ↦ θ i * W.outWeight i) <
      θ (σ 0) * W.outWeight (σ 0) := by
    have hσ0 : σ 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
    have hle : Finset.univ.inf' Finset.univ_nonempty (fun i ↦ θ i * W.outWeight i) ≤
        θ 2 * W.outWeight 2 :=
      Finset.inf'_le (fun i ↦ θ i * W.outWeight i) (Finset.mem_univ (2 : Fin 3))
    rw [hσ0, hw0]
    simp only [θ, hw2, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons] at hle ⊢
    linarith
  exact ⟨isUndirectedWeightMatrix_adjMatrix G, isUnweightedMatrix_adjMatrix G, hConn, hθ_mem,
    hσ_opt, hnot_greedy, hnot_min⟩

end LineAndRing

/-! ### Example 5.5: Unweighted trees -/

section Trees

/-- For a finite unweighted tree `T`, the maximum aggregate endogenous activated weight equals
`n - 1`. -/
theorem SimpleGraph.IsTree.maxActivatedWeight_adjMatrix {n : ℕ} {T : SimpleGraph (Fin n)}
    [DecidableRel T.Adj] (hT : T.IsTree) :
    maxActivatedWeight (T.adjMatrix ℝ) = (n : ℝ) - 1 := by
  rw [Papers.arxiv_2609_17146.maxActivatedWeight_adjMatrix T]
  have hsum_nat : ∑ i : Fin n, T.degree i = 2 * T.edgeFinset.card :=
    T.sum_degrees_eq_twice_card_edges
  have hcard_nat : T.edgeFinset.card + 1 = n := by
    simpa [Fintype.card_fin] using hT.card_edgeFinset
  have hsum_real : ∑ i : Fin n, (T.degree i : ℝ) = 2 * ((n : ℝ) - 1) := by
    have hcast : (∑ i : Fin n, (T.degree i : ℝ)) = ((∑ i : Fin n, T.degree i : ℕ) : ℝ) := by
      simp
    rw [hcast, hsum_nat]
    have hed : (T.edgeFinset.card : ℝ) = (n : ℝ) - 1 := by
      have : (T.edgeFinset.card : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hcard_nat
      linarith
    push_cast; linarith
  rw [hsum_real]; ring

private lemma sinkMinCost_eq_apply_of_isSinkMinimizerSet_singleton {n : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} {θ : Fin n → ℝ} {i₀ : Fin n}
    (hv : IsSinkMinimizerSet W θ {i₀}) :
    sinkMinCost W θ = θ i₀ * W.outWeight i₀ := by
  have hq : (sinkSCCFinset W).card = 1 := by
    rw [← sinkCount_def, ← hv.card_eq_sinkCount, Finset.card_singleton]
  obtain ⟨C, hC⟩ := Finset.card_eq_one.mp hq
  have hi₀C : W.supportDigraph.toSCC i₀ = C := by
    have hmem : W.supportDigraph.toSCC i₀ ∈ sinkSCCFinset W :=
      mem_sinkSCCFinset_iff.mpr (hv.1 i₀ (Finset.mem_singleton_self i₀))
    rw [hC, Finset.mem_singleton] at hmem
    exact hmem
  rw [sinkMinCost_def, hC, Finset.sum_singleton, ← hi₀C]
  refine le_antisymm ?_ ?_
  · exact Finset.inf'_le (fun j ↦ θ j * W.outWeight j) (Digraph.SCC.mem_finset.mpr rfl)
  · rw [Finset.le_inf'_iff]
    exact fun j hj ↦ hv.2.2 i₀ (Finset.mem_singleton_self i₀) j hj

/-- On an unweighted tree `T` with `θ_i * w_i ≥ 1` for every `i`, the sink-refined lower bound
`lcisCostMin` equals `∑ i, θ_i * w_i - (n - 1)`. -/
theorem SimpleGraph.IsTree.lcisCostMin_eq_sum_sub {n : ℕ} {T : SimpleGraph (Fin n)}
    [DecidableRel T.Adj] (hT : T.IsTree) {θ : Fin n → ℝ}
    (hdeg : ∀ i, 1 ≤ θ i * (T.adjMatrix ℝ).outWeight i) :
    lcisCostMin (T.adjMatrix ℝ) θ = (∑ i, θ i * (T.adjMatrix ℝ).outWeight i) - ((n : ℝ) - 1) := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exact False.elim (not_nonempty_iff.mpr inferInstance hT.connected.nonempty)
    · exact hpos
  let W := T.adjMatrix ℝ
  obtain ⟨vStar, hv⟩ := exists_isSinkMinimizerSet W θ
  have hq : sinkCount W = 1 := sinkCount_adjMatrix_of_connected hn hT.connected
  obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp (hv.card_eq_sinkCount.trans hq)
  subst hi₀
  have hcard : ((Finset.univ \ ({i₀} : Finset (Fin n))).card : ℝ) = (n : ℝ) - 1 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin, Finset.card_singleton,
      Nat.cast_sub hn]
    simp
  have hsum_ge : (n : ℝ) - 1 ≤ ∑ i ∈ Finset.univ \ {i₀}, θ i * W.outWeight i := by
    calc (n : ℝ) - 1 = ∑ _ ∈ Finset.univ \ ({i₀} : Finset (Fin n)), (1 : ℝ) := by simp [← hcard]
      _ ≤ ∑ i ∈ Finset.univ \ {i₀}, θ i * W.outWeight i :=
        Finset.sum_le_sum fun i _ ↦ hdeg i
  have hmaxW : maxActivatedWeight W = (n : ℝ) - 1 :=
    SimpleGraph.IsTree.maxActivatedWeight_adjMatrix hT
  have hsum_vStar : ∑ i ∈ ({i₀} : Finset (Fin n)), θ i * W.outWeight i = sinkMinCost W θ := by
    rw [Finset.sum_singleton, sinkMinCost_eq_apply_of_isSinkMinimizerSet_singleton hv]
  rw [lcisCostMin_eq_of_isSinkMinimizerSet hv, hmaxW, max_eq_right (sub_nonneg.mpr hsum_ge),
    ← hsum_vStar, ← add_sub_assoc, add_comm (∑ i ∈ {i₀}, _),
    Finset.sum_sdiff (Finset.subset_univ ({i₀} : Finset (Fin n)))]

/-- On an unweighted tree `T` with `θ_i * w_i ≥ 1` for every `i`, the sink-refined upper bound
`lcisCostMax` equals `∑ i, θ_i * w_i - (n - 1)`. -/
theorem SimpleGraph.IsTree.lcisCostMax_eq_sum_sub {n : ℕ} {T : SimpleGraph (Fin n)}
    [DecidableRel T.Adj] (hT : T.IsTree) {θ : Fin n → ℝ}
    (hdeg : ∀ i, 1 ≤ θ i * (T.adjMatrix ℝ).outWeight i) :
    lcisCostMax (T.adjMatrix ℝ) θ = (∑ i, θ i * (T.adjMatrix ℝ).outWeight i) - ((n : ℝ) - 1) := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exact False.elim (not_nonempty_iff.mpr inferInstance hT.connected.nonempty)
    · exact hpos
  let W := T.adjMatrix ℝ
  have hex_edge : ∃ a b : Fin n, 0 < W a b := by
    have h0 : 0 < (T.adjMatrix ℝ).outWeight ⟨0, hn⟩ := by
      have h1 := hdeg ⟨0, hn⟩
      by_contra hle
      have hw0 : (T.adjMatrix ℝ).outWeight ⟨0, hn⟩ = 0 :=
        le_antisymm (le_of_not_gt hle)
          (by rw [outWeight_adjMatrix]; exact Nat.cast_nonneg _)
      rw [hw0, mul_zero] at h1
      linarith
    rw [Matrix.outWeight_def] at h0
    by_contra hall
    push Not at hall
    have hle0 : ∑ j : Fin n, (T.adjMatrix ℝ) ⟨0, hn⟩ j ≤ 0 :=
      Finset.sum_nonpos fun j _ ↦ hall ⟨0, hn⟩ j
    linarith
  have hmin1 : minPosWeight W = 1 :=
    minPosWeight_eq_one_of_isUnweightedMatrix (isUnweightedMatrix_adjMatrix T) hex_edge
  obtain ⟨vStar, hv⟩ := exists_isSinkMinimizerSet W θ
  have hq : sinkCount W = 1 := sinkCount_adjMatrix_of_connected hn hT.connected
  obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp (hv.card_eq_sinkCount.trans hq)
  subst hi₀
  have hcard : ((Finset.univ \ ({i₀} : Finset (Fin n))).card : ℝ) = (n : ℝ) - 1 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin, Finset.card_singleton,
      Nat.cast_sub hn]
    simp
  have hsum_vStar : ∑ i ∈ ({i₀} : Finset (Fin n)), θ i * W.outWeight i = sinkMinCost W θ := by
    rw [Finset.sum_singleton, sinkMinCost_eq_apply_of_isSinkMinimizerSet_singleton hv]
  rw [lcisCostMax_eq_of_isSinkMinimizerSet hv, hmin1]
  have hrest : ∑ i ∈ Finset.univ \ {i₀}, max 0 (θ i * W.outWeight i - 1) =
      (∑ i ∈ Finset.univ \ {i₀}, θ i * W.outWeight i) - ((n : ℝ) - 1) := by
    calc ∑ i ∈ Finset.univ \ {i₀}, max 0 (θ i * W.outWeight i - 1)
        = ∑ i ∈ Finset.univ \ {i₀}, (θ i * W.outWeight i - 1) :=
          Finset.sum_congr rfl fun i _ ↦ max_eq_right (sub_nonneg.mpr (hdeg i))
      _ = (∑ i ∈ Finset.univ \ {i₀}, θ i * W.outWeight i) -
            ∑ _ ∈ Finset.univ \ ({i₀} : Finset (Fin n)), (1 : ℝ) := by
          rw [Finset.sum_sub_distrib]
      _ = (∑ i ∈ Finset.univ \ {i₀}, θ i * W.outWeight i) - ((n : ℝ) - 1) := by
          simp [← hcard]
  rw [hrest, ← hsum_vStar, ← add_sub_assoc, add_comm (∑ i ∈ {i₀}, _),
    Finset.sum_sdiff (Finset.subset_univ ({i₀} : Finset (Fin n)))]

/-- On an unweighted tree `T` with `θ_i * w_i ≥ 1` for every `i`, the optimal LCIS cost equals
`∑ i, θ_i * w_i - (n - 1)`. -/
theorem SimpleGraph.IsTree.lcisOptimalCost_eq_sum_sub {n : ℕ} {T : SimpleGraph (Fin n)}
    [DecidableRel T.Adj] (hT : T.IsTree) {θ : Fin n → ℝ}
    (hdeg : ∀ i, 1 ≤ θ i * (T.adjMatrix ℝ).outWeight i) :
    lcisOptimalCost (T.adjMatrix ℝ) θ =
      (∑ i, θ i * (T.adjMatrix ℝ).outWeight i) - ((n : ℝ) - 1) := by
  have hθ0 : 0 ≤ θ := fun i ↦ by
    have h1 := hdeg i
    have hw : 0 ≤ (T.adjMatrix ℝ).outWeight i := by
      rw [outWeight_adjMatrix]; exact Nat.cast_nonneg _
    by_contra hlt
    rw [not_le] at hlt
    have hneg : θ i * (T.adjMatrix ℝ).outWeight i ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hlt.le hw
    linarith
  have hW : (T.adjMatrix ℝ).IsNonnegWeightMatrix :=
    (isUnweightedMatrix_adjMatrix T).isNonnegWeightMatrix
  exact le_antisymm
    ((lcisOptimalCost_le_lcisCostMax hW hθ0).trans_eq
      (SimpleGraph.IsTree.lcisCostMax_eq_sum_sub hT hdeg))
    ((SimpleGraph.IsTree.lcisCostMin_eq_sum_sub hT hdeg).symm.trans_le
      (lcisCostMin_le_lcisOptimalCost hW hθ0))

/-- On an unweighted tree `T` with `θ_i * w_i ≥ 1` for every `i`, *every* greedy permutation `σ`
has LCIS cost `∑ i, θ_i * w_i - (n - 1)`. -/
theorem SimpleGraph.IsTree.lcisPermCost_eq_sum_sub_of_isGreedyPerm {n : ℕ} {T : SimpleGraph (Fin n)}
    [DecidableRel T.Adj] (hT : T.IsTree) {θ : Fin n → ℝ}
    (hdeg : ∀ i, 1 ≤ θ i * (T.adjMatrix ℝ).outWeight i) {σ : Equiv.Perm (Fin n)}
    (hg : IsGreedyPerm (T.adjMatrix ℝ) σ) :
    lcisPermCost (T.adjMatrix ℝ) θ σ =
      (∑ i, θ i * (T.adjMatrix ℝ).outWeight i) - ((n : ℝ) - 1) := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exact False.elim (not_nonempty_iff.mpr inferInstance hT.connected.nonempty)
    · exact hpos
  let W := T.adjMatrix ℝ
  have hW : IsUnweightedMatrix W := isUnweightedMatrix_adjMatrix T
  have hq : sinkCount W = 1 := sinkCount_adjMatrix_of_connected hn hT.connected
  have hle : lcisPermCost W θ σ ≤ (∑ i, θ i * W.outWeight i) - ((n : ℝ) - 1) := by
    let I₀ : Finset (Fin n) := Finset.univ.filter (fun t : Fin n ↦ (t : ℕ) < 1)
    have hI₀ : I₀ = {⟨0, hn⟩} := by ext t; simp [I₀, Fin.ext_iff]
    have hcard : ((Finset.univ \ I₀).card : ℝ) = (n : ℝ) - 1 := by
      rw [hI₀, Finset.card_sdiff, Finset.inter_univ, Finset.card_fin, Finset.card_singleton,
        Nat.cast_sub hn]
      simp
    rw [lcisPermCost_eq_sum,
      ← Equiv.sum_comp σ (fun i ↦ max 0 (θ i * W.outWeight i - activatedWeight W σ i)),
      ← Finset.sum_sdiff (Finset.subset_univ I₀)]
    have hfirst : ∑ t ∈ I₀, max 0 (θ (σ t) * W.outWeight (σ t) - activatedWeight W σ (σ t)) =
        ∑ t ∈ I₀, θ (σ t) * W.outWeight (σ t) := by
      rw [hI₀, Finset.sum_singleton, Finset.sum_singleton,
        hg.activatedWeight_eq_zero_of_lt hW.isNonnegWeightMatrix (by rw [hq]; norm_num), sub_zero,
        max_eq_right (by linarith [hdeg (σ ⟨0, hn⟩)])]
    have hrest : ∑ t ∈ Finset.univ \ I₀,
          max 0 (θ (σ t) * W.outWeight (σ t) - activatedWeight W σ (σ t)) ≤
        (∑ t ∈ Finset.univ \ I₀, θ (σ t) * W.outWeight (σ t)) - ((n : ℝ) - 1) := by
      calc ∑ t ∈ Finset.univ \ I₀,
              max 0 (θ (σ t) * W.outWeight (σ t) - activatedWeight W σ (σ t))
          ≤ ∑ t ∈ Finset.univ \ I₀, (θ (σ t) * W.outWeight (σ t) - 1) := by
            refine Finset.sum_le_sum fun t ht ↦ ?_
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, I₀, Finset.mem_filter,
              not_lt] at ht
            have hact1 : 1 ≤ activatedWeight W σ (σ t) :=
              hg.one_le_activatedWeight_of_le_of_isUnweightedMatrix hW (by rw [hq]; exact ht)
            exact max_le (by linarith [hdeg (σ t)]) (by linarith)
        _ = (∑ t ∈ Finset.univ \ I₀, θ (σ t) * W.outWeight (σ t)) -
              ∑ _ ∈ Finset.univ \ I₀, (1 : ℝ) := by
            rw [Finset.sum_sub_distrib]
        _ = (∑ t ∈ Finset.univ \ I₀, θ (σ t) * W.outWeight (σ t)) - ((n : ℝ) - 1) := by
            simp [← hcard]
    have htot : (∑ t ∈ Finset.univ \ I₀, θ (σ t) * W.outWeight (σ t)) +
        ∑ t ∈ I₀, θ (σ t) * W.outWeight (σ t) = ∑ i, θ i * W.outWeight i := by
      rw [Finset.sum_sdiff (Finset.subset_univ I₀)]
      exact Equiv.sum_comp σ (fun i ↦ θ i * W.outWeight i)
    linarith
  exact le_antisymm hle
    ((SimpleGraph.IsTree.lcisOptimalCost_eq_sum_sub hT hdeg).symm.trans_le
      (lcisOptimalCost_le_lcisPermCost hW.isNonnegWeightMatrix θ σ))

/-- On an unweighted tree `T` with `θ_i * w_i ≥ 1` for every `i`, *every* greedy permutation `σ`
is optimal (`σ ∈ lcisOptimalPerms (T.adjMatrix ℝ) θ`). -/
theorem SimpleGraph.IsTree.mem_lcisOptimalPerms_of_isGreedyPerm {n : ℕ} {T : SimpleGraph (Fin n)}
    [DecidableRel T.Adj] (hT : T.IsTree) {θ : Fin n → ℝ}
    (hdeg : ∀ i, 1 ≤ θ i * (T.adjMatrix ℝ).outWeight i) {σ : Equiv.Perm (Fin n)}
    (hg : IsGreedyPerm (T.adjMatrix ℝ) σ) :
    σ ∈ lcisOptimalPerms (T.adjMatrix ℝ) θ := by
  rw [mem_lcisOptimalPerms_iff_lcisPermCost_eq
    (isUnweightedMatrix_adjMatrix T).isNonnegWeightMatrix θ σ,
    SimpleGraph.IsTree.lcisPermCost_eq_sum_sub_of_isGreedyPerm hT hdeg hg,
    SimpleGraph.IsTree.lcisOptimalCost_eq_sum_sub hT hdeg]

end Trees

end Papers.arxiv_2609_17146
