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

public import Papers.arxiv_2607_00814.PerturbedDefs

/-!
# First-Difference Lemma and Three-Way Partition Structure

This module formalizes Lemma 3.2 (`\label{mjmmmo}`, first differences of $M^\star(j)$ and
$m^\star(j)$ for $j \ge 5$) and Lemma 3.3 (`\label{ts1ts2ts3p}`, composition identities
`\label{lwflwf}` and `\label{lwfuwf}` and the three-way partition
$\mathbb{N}_{\ge 1} = T^\star_1 \sqcup T^\star_2 \sqcup T^\star_3$) from Section 3 of Martínez
and Malaina (`arXiv:2607.00814v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_00814.perturbedGreedyUpperBound_sub_pred`,
  `Papers.arxiv_2607_00814.perturbedGreedyLowerBound_sub_pred`: first-difference identities for
  $M^\star(j)$ and $m^\star(j)$ for all $j \ge 5$.
* `Papers.arxiv_2607_00814.lowerWythoffFib_comp_lowerWythoffFib`,
  `Papers.arxiv_2607_00814.lowerWythoffFib_comp_upperWythoffFib`: iterated composition
  identities $\mathrm{LWF}(\mathrm{LWF}(n)) = g^\star(n)$ ($n \ge 3$) and
  $\mathrm{LWF}(\mathrm{UWF}(n)) = h^\star(n)$ ($n \ge 2$).
* `Papers.arxiv_2607_00814.partitionSetTwo_union_three`,
  `Papers.arxiv_2607_00814.partitionSets_disjoint`,
  `Papers.arxiv_2607_00814.partitionSets_union`,
  `Papers.arxiv_2607_00814.mem_partitionSets_trichotomy`: decomposition
  $A^\star = T^\star_2 \sqcup T^\star_3$ and three-way partition of $\mathbb{N}_{\ge 1}$.

## Source correspondence

* Lemma 3.2 (`\label{mjmmmo}`, `paper.tex`, lines 197–218):
  `Papers.arxiv_2607_00814.perturbedGreedyUpperBound_sub_pred`,
  `Papers.arxiv_2607_00814.perturbedGreedyLowerBound_sub_pred`.
* Lemma 3.3 (`\label{ts1ts2ts3p}`, `paper.tex`, lines 220–234):
  * Equation `\label{lwflwf}`: `Papers.arxiv_2607_00814.lowerWythoffFib_comp_lowerWythoffFib`.
  * Equation `\label{lwfuwf}`: `Papers.arxiv_2607_00814.lowerWythoffFib_comp_upperWythoffFib`.
  * Partition conclusion: `Papers.arxiv_2607_00814.partitionSetTwo_union_three`,
    `Papers.arxiv_2607_00814.partitionSets_disjoint`,
    `Papers.arxiv_2607_00814.partitionSets_union`,
    `Papers.arxiv_2607_00814.mem_partitionSets_trichotomy`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_00814

/-!
## First-difference lemma for `M⋆` and `m⋆`
-/

section DifferenceLemma

private lemma five_le_fib_of_four_le {k : ℕ} (h : 4 ≤ Nat.fib k) : 5 ≤ k := by
  by_contra hklt
  have hle : Nat.fib k ≤ Nat.fib 4 := Nat.fib_mono (by omega)
  have hf4 : Nat.fib 4 = 3 := by decide
  omega

private lemma mem_fibSet_one_of_natSeq_goldenRatio_pred {j n : ℕ} (hj : 6 ≤ j)
    (hjn : j - 1 = Beatty.natSeq Real.goldenRatio n) (hnF : n ∉ fibSet 1) :
    j - 1 ∉ fibSet 1 ∧ j ∉ fibSet 1 := by
  constructor
  · intro hmem
    obtain ⟨k, _, hk⟩ := mem_fibSet_iff.1 hmem
    have hk5 : 5 ≤ k := five_le_fib_of_four_le (by omega)
    obtain ⟨_, rfl⟩ := (natSeq_goldenRatio_eq_fib_iff (by omega : 4 ≤ k)).1
      (hjn.symm.trans hk.symm)
    exact hnF (mem_fibSet_iff.2 ⟨k - 1, by omega, rfl⟩)
  · intro hmem
    obtain ⟨k, _, hk⟩ := mem_fibSet_iff.1 hmem
    have hk5 : 5 ≤ k := five_le_fib_of_four_le (by omega)
    rcases Nat.even_or_odd k with he | ho
    · have hb : Beatty.natSeq (Real.goldenRatio ^ 2) (Nat.fib (k - 2)) = Nat.fib k - 1 := by
        have h := natSeq_goldenRatio_sq_fib_even (k := k - 2) (by
          obtain ⟨m, rfl⟩ := he; exact ⟨m - 1, by omega⟩)
        simpa [show k - 2 + 2 = k by omega] using h
      have hpos_n : 0 < n := by
        rcases Nat.eq_zero_or_pos n with rfl | hn0
        · rw [Beatty.natSeq_zero] at hjn; omega
        · exact hn0
      exact Set.disjoint_left.1 Beatty.disjoint_natSeq_goldenRatio
        ⟨n, hpos_n, rfl⟩
        ⟨Nat.fib (k - 2), Nat.fib_pos.2 (by omega), by omega⟩
    · have ha : Beatty.natSeq Real.goldenRatio (Nat.fib (k - 1)) = Nat.fib k - 1 := by
        have h := natSeq_goldenRatio_fib_even (k := k - 1) (by
          obtain ⟨m, rfl⟩ := ho; exact ⟨m, by omega⟩)
        simpa [show k - 1 + 1 = k by omega] using h
      have hneq :
          Beatty.natSeq Real.goldenRatio n = Beatty.natSeq Real.goldenRatio (Nat.fib (k - 1)) := by
        omega
      have hn_eq : n = Nat.fib (k - 1) := Beatty.natSeq_injective Real.one_lt_goldenRatio hneq
      exact hnF (mem_fibSet_iff.2 ⟨k - 1, by omega, hn_eq.symm⟩)

private lemma mem_fibSet_one_of_natSeq_goldenRatio_sq_pred {j n : ℕ} (hj : 6 ≤ j)
    (hjn : j - 1 = Beatty.natSeq (Real.goldenRatio ^ 2) n) (hnF : n ∉ fibSet 1) :
    j - 1 ∉ fibSet 1 ∧ j ∉ fibSet 1 := by
  constructor
  · intro hmem
    obtain ⟨k, _, hk⟩ := mem_fibSet_iff.1 hmem
    have hk5 : 5 ≤ k := five_le_fib_of_four_le (by omega)
    obtain ⟨_, rfl⟩ := (natSeq_goldenRatio_sq_eq_fib_iff (by omega : 3 ≤ k)).1
      (hjn.symm.trans hk.symm)
    exact hnF (mem_fibSet_iff.2 ⟨k - 2, by omega, rfl⟩)
  · intro hmem
    obtain ⟨k, _, hk⟩ := mem_fibSet_iff.1 hmem
    have hk5 : 5 ≤ k := five_le_fib_of_four_le (by omega)
    rcases Nat.even_or_odd k with he | ho
    · have he2 : Even (k - 2) := by obtain ⟨m, rfl⟩ := he; exact ⟨m - 1, by omega⟩
      have hb : Beatty.natSeq (Real.goldenRatio ^ 2) (Nat.fib (k - 2)) = Nat.fib k - 1 := by
        have h := natSeq_goldenRatio_sq_fib_even he2
        simpa [show k - 2 + 2 = k by omega] using h
      have hn_eq := Beatty.natSeq_injective Beatty.holderConjugate_goldenRatio.symm.lt
        (show Beatty.natSeq (Real.goldenRatio ^ 2) n =
          Beatty.natSeq (Real.goldenRatio ^ 2) (Nat.fib (k - 2)) by omega)
      exact hnF (mem_fibSet_iff.2 ⟨k - 2, by omega, hn_eq.symm⟩)
    · have ha : Beatty.natSeq Real.goldenRatio (Nat.fib (k - 1)) = Nat.fib k - 1 := by
        have h := natSeq_goldenRatio_fib_even (k := k - 1) (by
          obtain ⟨m, rfl⟩ := ho; exact ⟨m, by omega⟩)
        simpa [show k - 1 + 1 = k by omega] using h
      have hpos_n : 0 < n := by
        rcases Nat.eq_zero_or_pos n with rfl | hn0
        · rw [Beatty.natSeq_zero] at hjn; omega
        · exact hn0
      exact Set.disjoint_left.1 Beatty.disjoint_natSeq_goldenRatio
        ⟨Nat.fib (k - 1), Nat.fib_pos.2 (by omega), rfl⟩
        ⟨n, hpos_n, by omega⟩

private lemma notMem_fibSet_one_of_succ_fib {k : ℕ} (hk : 4 ≤ k) :
    Nat.fib k + 1 ∉ fibSet 1 := by
  intro hmem
  obtain ⟨m, _, hfm⟩ := mem_fibSet_iff.1 hmem
  have hf3 : Nat.fib 3 = 2 := by decide
  have hk2 : 2 ≤ k := by omega
  have hkm : k < m := (Nat.fib_lt_fib hk2).1 (by omega)
  have hle : Nat.fib (k + 1) ≤ Nat.fib m := Nat.fib_mono hkm
  have hfib_prev : 2 ≤ Nat.fib (k - 1) := hf3 ▸ Nat.fib_mono (by omega : 3 ≤ k - 1)
  have hrec : Nat.fib (k + 1) = Nat.fib (k - 1) + Nat.fib k := by
    simpa [show k - 1 + 2 = k + 1 by omega, show k - 1 + 1 = k by omega] using
      Nat.fib_add_two (n := k - 1)
  omega

private lemma notMem_fibSet_one_of_fib_sub_one_succ {k : ℕ} (hk : 5 ≤ k) :
    Nat.fib k - 1 ∉ fibSet 1 := by
  intro hmem
  obtain ⟨m, _, hfm⟩ := mem_fibSet_iff.1 hmem
  have hf5 : Nat.fib 5 = 5 := by decide
  have hf3 : Nat.fib 3 = 2 := by decide
  have hge5 : 5 ≤ Nat.fib k := hf5 ▸ Nat.fib_mono hk
  have hm3 : 3 ≤ m := by
    by_contra hmlt
    have : Nat.fib m ≤ Nat.fib 2 := Nat.fib_mono (by omega)
    have hf2 : Nat.fib 2 = 1 := by decide
    omega
  have hmk : m < k := (Nat.fib_lt_fib (by omega : 2 ≤ m)).1 (by omega)
  have hle : Nat.fib m ≤ Nat.fib (k - 1) := Nat.fib_mono (by omega)
  have hrec : Nat.fib k = Nat.fib (k - 2) + Nat.fib (k - 1) := by
    simpa [show k - 2 + 2 = k by omega, show k - 2 + 1 = k - 1 by omega] using
      Nat.fib_add_two (n := k - 2)
  have hfk2 : 2 ≤ Nat.fib (k - 2) := hf3 ▸ Nat.fib_mono (by omega : 3 ≤ k - 2)
  omega

/-- First-difference identity for $M^\star(j) = \mathrm{LWF}(j)$ for $j \ge 5$:
$M^\star(j) - M^\star(j - 1) = 2$ if $j - 1 \in A^\star$, and $1$ if $j - 1 \in B^\star$. -/
theorem perturbedGreedyUpperBound_sub_pred {j : ℕ} (hj : 5 ≤ j) :
    (j - 1 ∈ lowerWythoffFibSet →
      (perturbedGreedyUpperBound j : ℤ) - (perturbedGreedyUpperBound (j - 1) : ℤ) = 2) ∧
    (j - 1 ∈ upperWythoffFibSet →
      (perturbedGreedyUpperBound j : ℤ) - (perturbedGreedyUpperBound (j - 1) : ℤ) = 1) := by
  classical
  suffices h :
      (perturbedGreedyUpperBound j : ℤ) - (perturbedGreedyUpperBound (j - 1) : ℤ) =
        if j - 1 ∈ lowerWythoffFibSet then 2 else 1 by
    constructor
    · intro hA
      rw [h, ite_eq_left hA]
    · intro hB
      have hnA : j - 1 ∉ lowerWythoffFibSet := fun hA ↦
        Set.disjoint_left.1 lowerWythoffFibSet_disjoint_upperWythoffFibSet hA hB
      rw [h, ite_eq_right hnA]
  rw [perturbedGreedyUpperBound_def, perturbedGreedyUpperBound_def]
  rcases eq_or_lt_of_le hj with rfl | hj6
  · obtain ⟨_, _, _, hl4, hl5, _⟩ := lowerWythoffFib_small_values
    obtain ⟨_, hu2, _⟩ := upperWythoffFib_small_values
    have h4B : 4 ∈ upperWythoffFibSet := mem_upperWythoffFibSet_iff.2 ⟨2, by omega, hu2⟩
    have h4nA : 4 ∉ lowerWythoffFibSet := fun hA ↦
      Set.disjoint_left.1 lowerWythoffFibSet_disjoint_upperWythoffFibSet hA h4B
    rw [show (5 : ℕ) - 1 = 4 by omega, ite_eq_right h4nA, hl4, hl5]
    decide
  have hcov : j - 1 ∈ lowerWythoffFib '' Set.Ici 3 ∪ upperWythoffFib '' Set.Ici 3 := by
    rw [lowerWythoffFibSet_partition_ge_five, Set.mem_Ici]
    omega
  have ha_step :
      (lowerWythoffFib j : ℤ) - (lowerWythoffFib (j - 1) : ℤ) =
        ((Beatty.natSeq Real.goldenRatio j : ℤ) -
          (Beatty.natSeq Real.goldenRatio (j - 1) : ℤ)) +
          (wythoffFibEps j - wythoffFibEps (j - 1)) := by
    rw [intCast_lowerWythoffFib_of_three_le (by omega),
      intCast_lowerWythoffFib_of_three_le (by omega)]
    omega
  rw [ha_step]
  rcases hcov with ⟨n, hn3, hjn⟩ | ⟨n, hn3, hjn⟩
  · have hn3' : 3 ≤ n := hn3
    have hmemA : j - 1 ∈ lowerWythoffFibSet := mem_lowerWythoffFibSet_iff.2 ⟨n, by omega, hjn⟩
    rw [ite_eq_left hmemA]
    by_cases hnF : n ∈ fibSet 1
    · obtain ⟨k, _, rfl⟩ := mem_fibSet_iff.1 hnF
      have hk4 : 4 ≤ k := by
        by_contra hklt
        have : Nat.fib k ≤ Nat.fib 3 := Nat.fib_mono (by omega)
        have hf3 : Nat.fib 3 = 2 := by decide
        omega
      have hjn_b : j - 1 = Beatty.natSeq (Real.goldenRatio ^ 2) (Nat.fib (k - 1)) := by
        rw [← hjn, lowerWythoffFib_fib_eq_upper_wythoff hk4]
      have hadiff := Beatty.intCast_natSeq_goldenRatio_diff_of_pred_eq_sq
        (by omega : 2 ≤ j) hjn_b
      rcases Nat.even_or_odd k with he | ho
      · have hjn_val : j - 1 = Nat.fib (k + 1) := by
          rw [← hjn, lowerWythoffFib_fib_even hk4 he]
        have heps1 : wythoffFibEps (j - 1) = (-1 : ℤ) ^ (k + 1) :=
          wythoffFibEps_eq_neg_one_pow_of_fib (by omega) hjn_val.symm
        rw [he.add_one.neg_one_pow] at heps1
        have hj_notF : j ∉ fibSet 1 := by
          have hj_eq : j = Nat.fib (k + 1) + 1 := by omega
          rw [hj_eq]
          exact notMem_fibSet_one_of_succ_fib (by omega)
        have heps2 : wythoffFibEps j = 0 := wythoffFibEps_eq_zero (by omega) hj_notF
        omega
      · have hk5 : 5 ≤ k := by
          by_contra hklt
          have hkeq : k = 4 := by omega
          subst hkeq
          exact Nat.not_even_iff_odd.2 ho (by decide)
        have hjn_val : j - 1 = Nat.fib (k + 1) - 1 := by
          rw [← hjn, lowerWythoffFib_fib_odd hk5 ho]
        have hj_notF : j - 1 ∉ fibSet 1 := by
          rw [hjn_val]
          exact notMem_fibSet_one_of_fib_sub_one_succ (by omega)
        have heps1 : wythoffFibEps (j - 1) = 0 := wythoffFibEps_eq_zero (by omega) hj_notF
        have hfk1 : 1 ≤ Nat.fib (k + 1) := Nat.fib_pos.2 (by omega)
        have hj_val : Nat.fib (k + 1) = j := by omega
        have heps2 : wythoffFibEps j = (-1 : ℤ) ^ (k + 1) :=
          wythoffFibEps_eq_neg_one_pow_of_fib (by omega) hj_val
        rw [ho.add_one.neg_one_pow] at heps2
        omega
    · have hjn_a : j - 1 = Beatty.natSeq Real.goldenRatio n := by
        rw [← hjn, lowerWythoffFib_of_not_mem_fib hn3' hnF]
      have hadiff := Beatty.intCast_natSeq_goldenRatio_diff_of_pred_eq_natSeq
        (by omega : 2 ≤ j) (by omega : 1 ≤ n) hjn_a
      obtain ⟨h1nF, h2nF⟩ := mem_fibSet_one_of_natSeq_goldenRatio_pred hj6 hjn_a hnF
      rw [wythoffFibEps_eq_zero (by omega) h1nF, wythoffFibEps_eq_zero (by omega) h2nF]
      omega
  · have hn3' : 3 ≤ n := hn3
    have hmemB : j - 1 ∈ upperWythoffFibSet := mem_upperWythoffFibSet_iff.2 ⟨n, by omega, hjn⟩
    have hnmemA : j - 1 ∉ lowerWythoffFibSet := fun hA ↦
      Set.disjoint_left.1 lowerWythoffFibSet_disjoint_upperWythoffFibSet hA hmemB
    rw [ite_eq_right hnmemA]
    by_cases hnF : n ∈ fibSet 1
    · obtain ⟨k, _, rfl⟩ := mem_fibSet_iff.1 hnF
      have hk4 : 4 ≤ k := by
        by_contra hklt
        have : Nat.fib k ≤ Nat.fib 3 := Nat.fib_mono (by omega)
        have hf3 : Nat.fib 3 = 2 := by decide
        omega
      have hjn_a : j - 1 = Beatty.natSeq Real.goldenRatio (Nat.fib (k + 1)) := by
        rw [← hjn, upperWythoffFib_fib_eq_lower_wythoff (by omega)]
      have hadiff := Beatty.intCast_natSeq_goldenRatio_diff_of_pred_eq_natSeq
        (by omega : 2 ≤ j) (Nat.fib_pos.2 (by omega : 0 < k + 1)) hjn_a
      rcases Nat.even_or_odd k with he | ho
      · have hjn_val : j - 1 = Nat.fib (k + 2) := by
          rw [← hjn, upperWythoffFib_fib_even hk4 he]
        have heps1 : wythoffFibEps (j - 1) = (-1 : ℤ) ^ (k + 2) :=
          wythoffFibEps_eq_neg_one_pow_of_fib (by omega) hjn_val.symm
        rw [(he.add (by decide : Even 2)).neg_one_pow] at heps1
        have hj_notF : j ∉ fibSet 1 := by
          have hj_eq : j = Nat.fib (k + 2) + 1 := by omega
          rw [hj_eq]
          exact notMem_fibSet_one_of_succ_fib (by omega)
        have heps2 : wythoffFibEps j = 0 := wythoffFibEps_eq_zero (by omega) hj_notF
        omega
      · have hjn_val : j - 1 = Nat.fib (k + 2) - 1 := by
          rw [← hjn, upperWythoffFib_fib_odd (by omega) ho]
        have hj_notF : j - 1 ∉ fibSet 1 := by
          rw [hjn_val]
          exact notMem_fibSet_one_of_fib_sub_one_succ (by omega)
        have heps1 : wythoffFibEps (j - 1) = 0 := wythoffFibEps_eq_zero (by omega) hj_notF
        have hfk2 : 1 ≤ Nat.fib (k + 2) := Nat.fib_pos.2 (by omega)
        have hj_val : Nat.fib (k + 2) = j := by omega
        have heps2 : wythoffFibEps j = (-1 : ℤ) ^ (k + 2) :=
          wythoffFibEps_eq_neg_one_pow_of_fib (by omega) hj_val
        rw [(ho.add_even (by decide : Even 2)).neg_one_pow] at heps2
        omega
    · have hjn_b : j - 1 = Beatty.natSeq (Real.goldenRatio ^ 2) n := by
        rw [← hjn, upperWythoffFib_of_not_mem_fib (by omega) hnF]
      have hadiff := Beatty.intCast_natSeq_goldenRatio_diff_of_pred_eq_sq
        (by omega : 2 ≤ j) hjn_b
      obtain ⟨h1nF, h2nF⟩ := mem_fibSet_one_of_natSeq_goldenRatio_sq_pred hj6 hjn_b hnF
      rw [wythoffFibEps_eq_zero (by omega) h1nF, wythoffFibEps_eq_zero (by omega) h2nF]
      omega

/-- First-difference identity for $m^\star(j) = M^\star(j) - j + 1$ for $j \ge 5$:
$m^\star(j) - m^\star(j - 1) = 1$ if $j - 1 \in A^\star$, and $0$ if
$j - 1 \in B^\star$. -/
theorem perturbedGreedyLowerBound_sub_pred {j : ℕ} (hj : 5 ≤ j) :
    (j - 1 ∈ lowerWythoffFibSet →
      (perturbedGreedyLowerBound j : ℤ) - (perturbedGreedyLowerBound (j - 1) : ℤ) = 1) ∧
    (j - 1 ∈ upperWythoffFibSet →
      (perturbedGreedyLowerBound j : ℤ) - (perturbedGreedyLowerBound (j - 1) : ℤ) = 0) := by
  have h1 := intCast_perturbedGreedyLowerBound (by omega : 1 ≤ j)
  have h2 := intCast_perturbedGreedyLowerBound (by omega : 1 ≤ j - 1)
  obtain ⟨hMA, hMB⟩ := perturbedGreedyUpperBound_sub_pred hj
  exact ⟨fun hA ↦ by have := hMA hA; omega, fun hB ↦ by have := hMB hB; omega⟩

end DifferenceLemma

/-!
## Wythoff–Fibonacci compositions and partition by `T⋆₁, T⋆₂, T⋆₃`
-/

section PartitionThree

/-- Composition identity $\mathrm{LWF}(\mathrm{LWF}(n)) = g^\star(n)$ for all $n \ge 3$. -/
theorem lowerWythoffFib_comp_lowerWythoffFib {n : ℕ} (hn : 3 ≤ n) :
    lowerWythoffFib (lowerWythoffFib n) = partitionSeqTwo n := by
  rw [partitionSeqTwo_def]
  rcases eq_or_lt_of_le hn with rfl | hn4
  · obtain ⟨_, _, hl3, _, hl5, _⟩ := lowerWythoffFib_small_values
    obtain ⟨_, _, hu3, _⟩ := upperWythoffFib_small_values
    rw [hl3, hl5, hu3]
  by_cases hnF : n ∈ fibSet 1
  · obtain ⟨k, _, rfl⟩ := mem_fibSet_iff.1 hnF
    have hk5 : 5 ≤ k := five_le_fib_of_four_le (by omega)
    rcases Nat.even_or_odd k with he | ho
    · have hl_val : lowerWythoffFib (Nat.fib k) = Nat.fib (k + 1) :=
        lowerWythoffFib_fib_even (by omega) he
      have hu_val : upperWythoffFib (Nat.fib k) = Nat.fib (k + 2) :=
        upperWythoffFib_fib_even (by omega) he
      have hl_ll : lowerWythoffFib (Nat.fib (k + 1)) = Nat.fib (k + 2) - 1 :=
        lowerWythoffFib_fib_odd (by omega) he.add_one
      rw [hl_val, hu_val, hl_ll]
    · have hl_val : lowerWythoffFib (Nat.fib k) = Nat.fib (k + 1) - 1 :=
        lowerWythoffFib_fib_odd hk5 ho
      have hu_val : upperWythoffFib (Nat.fib k) = Nat.fib (k + 2) - 1 :=
        upperWythoffFib_fib_odd (by omega) ho
      have hnotF : Nat.fib (k + 1) - 1 ∉ fibSet 1 :=
        notMem_fibSet_one_of_fib_sub_one_succ (by omega)
      have hf6 : Nat.fib 6 = 8 := by decide
      have hf7 : Nat.fib 7 = 13 := by decide
      have hge3 : 3 ≤ Nat.fib (k + 1) - 1 := by
        have := hf6 ▸ Nat.fib_mono (by omega : 6 ≤ k + 1)
        omega
      have hl_ll : lowerWythoffFib (Nat.fib (k + 1) - 1) =
          Beatty.natSeq Real.goldenRatio (Nat.fib (k + 1) - 1) :=
        lowerWythoffFib_of_not_mem_fib hge3 hnotF
      have ha_sub : Beatty.natSeq Real.goldenRatio (Nat.fib (k + 1) - 1) = Nat.fib (k + 2) - 2 :=
        natSeq_goldenRatio_fib_sub_one (by omega)
      have hfk2 : 2 ≤ Nat.fib (k + 2) := by
        have := hf7 ▸ Nat.fib_mono (by omega : 7 ≤ k + 2)
        omega
      rw [hl_val, hu_val, hl_ll, ha_sub]
      omega
  · have hln : lowerWythoffFib n = Beatty.natSeq Real.goldenRatio n :=
      lowerWythoffFib_of_not_mem_fib (by omega) hnF
    have hun : upperWythoffFib n = Beatty.natSeq (Real.goldenRatio ^ 2) n :=
      upperWythoffFib_of_not_mem_fib (by omega) hnF
    have ha4 : Beatty.natSeq Real.goldenRatio 4 = 6 := Beatty.wythoff_small_values.1.2.2.2.2.1
    have ha_ge3 : 3 ≤ Beatty.natSeq Real.goldenRatio n := by
      have := ha4 ▸ (Beatty.natSeq_strictMono Real.one_lt_goldenRatio).monotone hn4
      omega
    have ha_notF := (notMem_fibSet_one_of_four_le_of_notMem hn4 hnF).1
    rw [hln, hun, lowerWythoffFib_of_not_mem_fib ha_ge3 ha_notF,
      Beatty.natSeq_goldenRatio_comp_self (by omega)]

/-- Composition identity $\mathrm{LWF}(\mathrm{UWF}(n)) = h^\star(n)$ for all $n \ge 2$. -/
theorem lowerWythoffFib_comp_upperWythoffFib {n : ℕ} (hn : 2 ≤ n) :
    lowerWythoffFib (upperWythoffFib n) = partitionSeqThree n := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · obtain ⟨_, _, _, hl4, _⟩ := lowerWythoffFib_small_values
    rw [upperWythoffFib_two, hl4, partitionSeqThree_two]
  · rw [partitionSeqThree_of_three_le hn3]
    rcases eq_or_lt_of_le (show 3 ≤ n from hn3) with rfl | hn4
    · obtain ⟨_, _, hl3, _, _, _, _, hl8, _⟩ := lowerWythoffFib_small_values
      obtain ⟨_, _, hu3, _⟩ := upperWythoffFib_small_values
      rw [hu3, hl8, hl3]
    · by_cases hnF : n ∈ fibSet 1
      · obtain ⟨k, _, rfl⟩ := mem_fibSet_iff.1 hnF
        have hk5 : 5 ≤ k := five_le_fib_of_four_le (by omega)
        rcases Nat.even_or_odd k with he | ho
        · have hu_val : upperWythoffFib (Nat.fib k) = Nat.fib (k + 2) :=
            upperWythoffFib_fib_even (by omega) he
          have hl_val : lowerWythoffFib (Nat.fib k) = Nat.fib (k + 1) :=
            lowerWythoffFib_fib_even (by omega) he
          have hll : lowerWythoffFib (Nat.fib (k + 2)) = Nat.fib (k + 3) :=
            lowerWythoffFib_fib_even (by omega) (he.add (by decide : Even 2))
          have hfib1 : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
          have hfib2 : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
          rw [hu_val, hl_val, hll]
          omega
        · have hu_val : upperWythoffFib (Nat.fib k) = Nat.fib (k + 2) - 1 :=
            upperWythoffFib_fib_odd (by omega) ho
          have hl_val : lowerWythoffFib (Nat.fib k) = Nat.fib (k + 1) - 1 :=
            lowerWythoffFib_fib_odd hk5 ho
          have hnotF : Nat.fib (k + 2) - 1 ∉ fibSet 1 :=
            notMem_fibSet_one_of_fib_sub_one_succ (by omega)
          have hf7 : Nat.fib 7 = 13 := by decide
          have hge3 : 3 ≤ Nat.fib (k + 2) - 1 := by
            have := hf7 ▸ Nat.fib_mono (by omega : 7 ≤ k + 2)
            omega
          have hll : lowerWythoffFib (Nat.fib (k + 2) - 1) =
              Beatty.natSeq Real.goldenRatio (Nat.fib (k + 2) - 1) :=
            lowerWythoffFib_of_not_mem_fib hge3 hnotF
          have ha_sub : Beatty.natSeq Real.goldenRatio (Nat.fib (k + 2) - 1) =
              Nat.fib (k + 3) - 2 :=
            natSeq_goldenRatio_fib_sub_one (by omega)
          have hfib1 : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
          have hfib2 : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
          have hf5 : Nat.fib 5 = 5 := by decide
          have hk1_ge : 1 ≤ Nat.fib (k + 1) := Nat.fib_pos.2 (by omega)
          have hk3_ge : 2 ≤ Nat.fib (k + 3) := by
            have := hf5 ▸ Nat.fib_mono (by omega : 5 ≤ k + 3)
            omega
          rw [hu_val, hl_val, hll, ha_sub]
          omega
      · have hun : upperWythoffFib n = Beatty.natSeq (Real.goldenRatio ^ 2) n :=
          upperWythoffFib_of_not_mem_fib (by omega) hnF
        have hln : lowerWythoffFib n = Beatty.natSeq Real.goldenRatio n :=
          lowerWythoffFib_of_not_mem_fib (by omega) hnF
        have hb4 : Beatty.natSeq (Real.goldenRatio ^ 2) 4 = 10 := by
          rw [Beatty.natSeq_goldenRatio_sq, Beatty.wythoff_small_values.1.2.2.2.2.1]
        have hb_ge3 : 3 ≤ Beatty.natSeq (Real.goldenRatio ^ 2) n := by
          have := hb4 ▸
            (Beatty.natSeq_strictMono Beatty.holderConjugate_goldenRatio.symm.lt).monotone hn4
          omega
        have hb_notF := (notMem_fibSet_one_of_four_le_of_notMem hn4 hnF).2
        rw [hun, hln, lowerWythoffFib_of_not_mem_fib hb_ge3 hb_notF,
          Beatty.natSeq_goldenRatio_comp_sq]

/-- Union of $T^\star_2$ and $T^\star_3$ equals $A^\star = \mathrm{lowerWythoffFibSet}$. -/
theorem partitionSetTwo_union_three :
    partitionSetTwo ∪ partitionSetThree = lowerWythoffFibSet := by
  ext x
  simp only [Set.mem_union, mem_partitionSetTwo_iff, mem_partitionSetThree_iff,
    mem_lowerWythoffFibSet_iff]
  constructor
  · rintro (⟨n, hn1, rfl⟩ | ⟨n, hn1, rfl⟩)
    · by_cases hn3 : 3 ≤ n
      · exact ⟨lowerWythoffFib n, le_trans (by omega) (le_lowerWythoffFib hn1),
          lowerWythoffFib_comp_lowerWythoffFib hn3⟩
      · interval_cases n
        · exact ⟨1, le_rfl, by simp [partitionSeqTwo_def]⟩
        · exact ⟨2, by omega, by simp [partitionSeqTwo_def]⟩
    · by_cases hn2 : 2 ≤ n
      · exact ⟨upperWythoffFib n, le_trans (by omega) (lt_upperWythoffFib hn1).le,
          lowerWythoffFib_comp_upperWythoffFib hn2⟩
      · have hn1' : n = 1 := by omega
        subst hn1'
        exact ⟨3, by omega, by simp [lowerWythoffFib_small_values.2.2.1]⟩
  · rintro ⟨m, hm1, rfl⟩
    by_cases hm5 : 5 ≤ m
    · have hm_pos : 1 ≤ m := by omega
      rcases mem_lowerWythoffFibSet_or_mem_upperWythoffFibSet hm_pos with hA | hB
      · obtain ⟨n, hn1, rfl⟩ := mem_lowerWythoffFibSet_iff.1 hA
        have hn3 : 3 ≤ n := by
          by_contra hnlt
          obtain ⟨hl1, hl2, _⟩ := lowerWythoffFib_small_values
          interval_cases n <;> omega
        exact Or.inl ⟨n, hn1, (lowerWythoffFib_comp_lowerWythoffFib hn3).symm⟩
      · obtain ⟨n, hn1, rfl⟩ := mem_upperWythoffFibSet_iff.1 hB
        have hn2 : 2 ≤ n := by
          by_contra hnlt
          have hn1' : n = 1 := by omega
          subst hn1'
          simp at hm5
        exact Or.inr ⟨n, hn1, (lowerWythoffFib_comp_upperWythoffFib hn2).symm⟩
    · obtain ⟨hl1, hl2, hl3, hl4, _⟩ := lowerWythoffFib_small_values
      interval_cases m
      · exact Or.inl ⟨1, le_rfl, by simp [partitionSeqTwo_def]⟩
      · exact Or.inl ⟨2, by omega, by simp [partitionSeqTwo_def]⟩
      · exact Or.inr ⟨1, le_rfl, by simp [hl3]⟩
      · exact Or.inr ⟨2, by omega, by simp [hl4]⟩

/-- Pairwise disjointness of $T^\star_1, T^\star_2, T^\star_3$. -/
theorem partitionSets_disjoint :
    Disjoint partitionSetOne partitionSetTwo ∧
      Disjoint partitionSetOne partitionSetThree ∧
      Disjoint partitionSetTwo partitionSetThree := by
  have hdisjAB := lowerWythoffFibSet_disjoint_upperWythoffFibSet
  have h23 : partitionSetTwo ∪ partitionSetThree = lowerWythoffFibSet := partitionSetTwo_union_three
  have h12 : Disjoint partitionSetOne partitionSetTwo := by
    rw [Set.disjoint_left, partitionSetOne_eq_upperWythoffFibSet]
    intro x hx1 hx2
    exact Set.disjoint_left.1 hdisjAB (h23 ▸ Or.inl hx2) hx1
  have h13 : Disjoint partitionSetOne partitionSetThree := by
    rw [Set.disjoint_left, partitionSetOne_eq_upperWythoffFibSet]
    intro x hx1 hx3
    exact Set.disjoint_left.1 hdisjAB (h23 ▸ Or.inr hx3) hx1
  refine ⟨h12, h13, ?_⟩
  rw [Set.disjoint_left]
  intro x hx2 hx3
  obtain ⟨n, hn1, rfl⟩ := mem_partitionSetTwo_iff.1 hx2
  obtain ⟨m, hm1, hm_eq⟩ := mem_partitionSetThree_iff.1 hx3
  by_cases hn2 : n ≤ 2
  · obtain ⟨hu1, hu2, _⟩ := upperWythoffFib_small_values
    have hx_lt5 : partitionSeqTwo n < 5 := by
      rw [partitionSeqTwo_def]
      interval_cases n <;> omega
    have hm_ge5 : 5 ≤ partitionSeqThree m := by
      by_cases hm3 : 3 ≤ m
      · rw [partitionSeqThree_of_three_le hm3]
        have := five_le_lowerWythoffFib hm3
        omega
      · interval_cases m <;> simp
    omega
  · by_cases hm1' : m = 1
    · subst hm1'
      rw [partitionSeqThree_one, partitionSeqTwo_def] at hm_eq
      have hu3 : 8 ≤ upperWythoffFib n := eight_le_upperWythoffFib (by omega)
      omega
    · have hm2 : 2 ≤ m := by omega
      have hLHS : partitionSeqTwo n = lowerWythoffFib (lowerWythoffFib n) :=
        (lowerWythoffFib_comp_lowerWythoffFib (by omega)).symm
      have hRHS : partitionSeqThree m = lowerWythoffFib (upperWythoffFib m) :=
        (lowerWythoffFib_comp_upperWythoffFib hm2).symm
      rw [hLHS, hRHS] at hm_eq
      have heq_arg := strictMono_lowerWythoffFib.injective hm_eq
      have hmemA : lowerWythoffFib n ∈ lowerWythoffFibSet :=
        mem_lowerWythoffFibSet_iff.2 ⟨n, hn1, rfl⟩
      have hmemB : upperWythoffFib m ∈ upperWythoffFibSet :=
        mem_upperWythoffFibSet_iff.2 ⟨m, hm1, rfl⟩
      exact Set.disjoint_left.1 hdisjAB (heq_arg ▸ hmemA) hmemB

/-- Covering union $T^\star_1 \cup T^\star_2 \cup T^\star_3 = \mathbb{N}_{\ge 1}$. -/
theorem partitionSets_union :
    partitionSetOne ∪ partitionSetTwo ∪ partitionSetThree = Set.Ici 1 := by
  rw [Set.union_assoc, partitionSetTwo_union_three, partitionSetOne_eq_upperWythoffFibSet,
    Set.union_comm, lowerWythoffFibSet_union_upperWythoffFibSet]

/-- Every positive integer $j \ge 1$ lies in a unique member of
$\{T^\star_1, T^\star_2, T^\star_3\}$. -/
theorem mem_partitionSets_trichotomy {j : ℕ} (hj : 1 ≤ j) :
    (j ∈ partitionSetOne ∧ j ∉ partitionSetTwo ∧ j ∉ partitionSetThree) ∨
      (j ∉ partitionSetOne ∧ j ∈ partitionSetTwo ∧ j ∉ partitionSetThree) ∨
      (j ∉ partitionSetOne ∧ j ∉ partitionSetTwo ∧ j ∈ partitionSetThree) := by
  obtain ⟨h12, h13, h23⟩ := partitionSets_disjoint
  have hcov : j ∈ partitionSetOne ∪ partitionSetTwo ∪ partitionSetThree := by
    rw [partitionSets_union]
    exact hj
  rcases hcov with (h1 | h2) | h3
  · exact Or.inl ⟨h1, Set.disjoint_left.1 h12 h1, Set.disjoint_left.1 h13 h1⟩
  · exact Or.inr (Or.inl ⟨Set.disjoint_right.1 h12 h2, h2, Set.disjoint_left.1 h23 h2⟩)
  · exact Or.inr (Or.inr ⟨Set.disjoint_right.1 h13 h3, Set.disjoint_right.1 h23 h3, h3⟩)

end PartitionThree

end Papers.arxiv_2607_00814
