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

public import Papers.arxiv_2607_00814.AlmostInvolution

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Integer Arithmetic-Mean Greedy Characterization and Initial 100 Values

This module completes the formalization of Section 3 of Martínez and Malaina (`arXiv:2607.00814v1`)
under standard Lean axioms, proving the prefix sum identity, the congruence characterization,
Theorem 3.9 (both in divisibility form and via `IsLeast` on the rational
arithmetic mean $\frac{q^\star_0 + \dots + q^\star_j}{j + 1} \in \mathbb{Z}$ for $j \ge 3$,
alongside sharpness at $j = 1, 2$), and exact verification of all 100 initial terms
$q^\star_0, \dots, q^\star_{99}$ listed in Section 3.

## Main declarations

* `Papers.arxiv_2607_00814.sum_range_perturbedGreedySeq`: prefix sum formula
  $\sum_{k < j} q^\star_k = j (m^\star(j) - 1)$ for $j \ge 6$.
* `Papers.arxiv_2607_00814.dvd_sum_add_iff`: congruence characterization
  $(j + 1) \mid \sum_{k < j} q^\star_k + x \iff x \equiv m^\star(j) - 1 \pmod{j + 1}$.
* `Papers.arxiv_2607_00814.perturbedGreedySeq_eq_mean_greedy`,
  `Papers.arxiv_2607_00814.isLeast_perturbedGreedySeq_rat_mean`,
  `Papers.arxiv_2607_00814.perturbedGreedySeq_mean_sharpness`: Theorem 3.9 integer-mean greedy
  characterization for $j \ge 3$ and sharpness at $j = 1, 2$.
* `Papers.arxiv_2607_00814.perturbedGreedySeq_first_hundred`: exact verification of all 100
  initial values $q^\star_0, \dots, q^\star_{99}$.

## Source correspondence

* Theorem 3.9 (`paper.tex`, lines 319–331):
  * Prefix sum identity (line 322): `Papers.arxiv_2607_00814.sum_range_perturbedGreedySeq`.
  * Congruence `\label{cmint}` (line 322): `Papers.arxiv_2607_00814.dvd_sum_add_iff`.
  * Theorem conclusion: `Papers.arxiv_2607_00814.perturbedGreedySeq_eq_mean_greedy`,
    `Papers.arxiv_2607_00814.isLeast_perturbedGreedySeq_rat_mean`,
    `Papers.arxiv_2607_00814.perturbedGreedySeq_mean_sharpness`.
* Section 3 first 100 terms (`paper.tex`, lines 161–168):
  `Papers.arxiv_2607_00814.perturbedGreedySeq_first_hundred`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_00814

/-!
## Integer arithmetic-mean greedy theorem
-/

section MeanGreedy

/-- Prefix sum identity $\sum_{k < j} q^\star_k = j (m^\star(j) - 1)$ for all $j \ge 6$. -/
theorem sum_range_perturbedGreedySeq {j : ℕ} (hj : 6 ≤ j) :
    ∑ k ∈ Finset.range j, perturbedGreedySeq k = j * (perturbedGreedyLowerBound j - 1) := by
  have hW := perturbedGreedyShiftSet_eq_Icc hj
  let f : ℕ → ℤ := fun k ↦ (perturbedGreedySeq k : ℤ) - (k : ℤ) + (j : ℤ)
  have hf_inj : Set.InjOn f (Finset.range j) := by
    intro a _ b _ hab
    have hdiff : (perturbedGreedySeq a : ℤ) - (a : ℤ) = (perturbedGreedySeq b : ℤ) - (b : ℤ) := by
      dsimp only [f] at hab; omega
    exact perturbedGreedySeq_sub_self_bijective.injective hdiff
  have himage : (Finset.range j).image f =
      Finset.Icc (perturbedGreedyLowerBound j : ℤ) (perturbedGreedyUpperBound j : ℤ) := by
    ext z
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
    have hW_mem := Set.ext_iff.1 hW z
    simpa only [mem_perturbedGreedyShiftSet_iff, Set.mem_Icc, f] using hW_mem
  have hsum_eq : ∑ k ∈ Finset.range j, f k =
      ∑ z ∈ Finset.Icc (perturbedGreedyLowerBound j : ℤ) (perturbedGreedyUpperBound j : ℤ), z := by
    rw [← himage, Finset.sum_image (by intro a ha b hb h; exact hf_inj ha hb h)]
  have hm1 : 1 ≤ perturbedGreedyLowerBound j := one_le_perturbedGreedyLowerBound (by omega)
  have hm_cast := intCast_perturbedGreedyLowerBound (by omega : 1 ≤ j)
  have hIcc_eq : Finset.Icc (perturbedGreedyLowerBound j : ℤ) (perturbedGreedyUpperBound j : ℤ) =
      (Finset.range j).image (fun k : ℕ ↦ (perturbedGreedyLowerBound j : ℤ) + k) := by
    ext z
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨hlo, hhi⟩
      obtain ⟨k, hk⟩ :=
        Int.eq_ofNat_of_zero_le (by omega : 0 ≤ z - (perturbedGreedyLowerBound j : ℤ))
      exact ⟨k, by omega, by omega⟩
    · rintro ⟨k, hk, rfl⟩
      omega
  have hsum_rhs :
      ∑ z ∈ Finset.Icc (perturbedGreedyLowerBound j : ℤ) (perturbedGreedyUpperBound j : ℤ), z =
        ∑ k ∈ Finset.range j, ((perturbedGreedyLowerBound j : ℤ) + k) := by
    rw [hIcc_eq, Finset.sum_image]
    intro a _ b _ hab
    exact Nat.cast_injective (add_left_cancel hab)
  rw [hsum_rhs] at hsum_eq
  have hsum_lhs : ∑ k ∈ Finset.range j, f k =
      ∑ k ∈ Finset.range j, (perturbedGreedySeq k : ℤ) - ∑ k ∈ Finset.range j, (k : ℤ) +
        ∑ _k ∈ Finset.range j, (j : ℤ) := by
    simp only [f, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hsum_rhs' : ∑ k ∈ Finset.range j, ((perturbedGreedyLowerBound j : ℤ) + k) =
      ∑ _k ∈ Finset.range j, (perturbedGreedyLowerBound j : ℤ) + ∑ k ∈ Finset.range j, (k : ℤ) :=
    Finset.sum_add_distrib
  rw [hsum_lhs, hsum_rhs', Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_eq
  have hsum_nat_range : 2 * (∑ k ∈ Finset.range j, k) = j * (j - 1) := by
    simpa [Nat.mul_comm] using Finset.sum_range_id_mul_two j
  have hsum_int_range : 2 * (∑ k ∈ Finset.range j, (k : ℤ)) = (j : ℤ) * ((j : ℤ) - 1) := by
    have hnat_z : (2 : ℤ) * ((∑ k ∈ Finset.range j, k : ℕ) : ℤ) =
        ((j * (j - 1) : ℕ) : ℤ) := by exact_mod_cast hsum_nat_range
    rw [Nat.cast_sum, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one] at hnat_z
    exact hnat_z
  have h_mul : 2 * (∑ k ∈ Finset.range j, (perturbedGreedySeq k : ℤ)) =
      2 * ((j : ℤ) * ((perturbedGreedyLowerBound j : ℤ) - 1)) := by
    linarith [hsum_eq, hsum_int_range]
  have h_int : ∑ k ∈ Finset.range j, (perturbedGreedySeq k : ℤ) =
      (j : ℤ) * ((perturbedGreedyLowerBound j - 1 : ℕ) : ℤ) := by
    have : (j : ℤ) * ((perturbedGreedyLowerBound j - 1 : ℕ) : ℤ) =
        (j : ℤ) * ((perturbedGreedyLowerBound j : ℤ) - 1) := by
      rw [Nat.cast_sub hm1, Nat.cast_one]
    linarith [h_mul]
  exact_mod_cast h_int

/-- Congruence characterization of divisibility of the $(j + 1)$-element sum for $j \ge 6$:
$(j + 1) \mid \sum_{k < j} q^\star_k + x$ if and only if
$x \equiv m^\star(j) - 1 \pmod{j + 1}$. -/
theorem dvd_sum_add_iff {j x : ℕ} (hj : 6 ≤ j) :
    j + 1 ∣ (∑ k ∈ Finset.range j, perturbedGreedySeq k) + x ↔
      (x : ℤ) ≡ (perturbedGreedyLowerBound j : ℤ) - 1 [ZMOD (j + 1 : ℤ)] := by
  rw [sum_range_perturbedGreedySeq hj]
  have hm1 : 1 ≤ perturbedGreedyLowerBound j := one_le_perturbedGreedyLowerBound (by omega)
  constructor
  · rintro ⟨c, hc⟩
    have hzc : (j : ℤ) * ((perturbedGreedyLowerBound j : ℤ) - 1) + (x : ℤ) =
        ((j : ℤ) + 1) * (c : ℤ) := by
      have hc' : ((j * (perturbedGreedyLowerBound j - 1) + x : ℕ) : ℤ) =
          (((j + 1) * c : ℕ) : ℤ) := congrArg Nat.cast hc
      push_cast [Nat.cast_sub hm1] at hc'
      exact hc'
    rw [Int.modEq_iff_dvd]
    refine ⟨(perturbedGreedyLowerBound j : ℤ) - 1 - (c : ℤ), ?_⟩
    linarith
  · intro hmod
    rw [Int.modEq_iff_dvd] at hmod
    obtain ⟨d, hd⟩ := hmod
    have hzd : ((j * (perturbedGreedyLowerBound j - 1) + x : ℕ) : ℤ) =
        ((j + 1 : ℕ) : ℤ) * ((perturbedGreedyLowerBound j : ℤ) - 1 - d) := by
      push_cast [Nat.cast_sub hm1]
      linarith
    have hdvd_z : ((j + 1 : ℕ) : ℤ) ∣ ((j * (perturbedGreedyLowerBound j - 1) + x : ℕ) : ℤ) :=
      ⟨_, hzd⟩
    exact Int.natCast_dvd_natCast.1 hdvd_z

/-- Integer arithmetic-mean greedy characterization: for every $j \ge 3$, $q^\star_j$ is the least
nonnegative integer distinct from $q^\star_0, \dots, q^\star_{j-1}$ for which $(j + 1)$ divides
$\sum_{k < j} q^\star_k + x$. -/
theorem perturbedGreedySeq_eq_mean_greedy {j : ℕ} (hj : 3 ≤ j) :
    ((j + 1) ∣ (∑ k ∈ Finset.range j, perturbedGreedySeq k) + perturbedGreedySeq j ∧
      (∀ k < j, perturbedGreedySeq k ≠ perturbedGreedySeq j)) ∧
    ∀ x : ℕ, (∀ k < j, perturbedGreedySeq k ≠ x) →
      (j + 1) ∣ (∑ k ∈ Finset.range j, perturbedGreedySeq k) + x →
      perturbedGreedySeq j ≤ x := by
  by_cases hj6 : 6 ≤ j
  · have hm1 : 1 ≤ perturbedGreedyLowerBound j := one_le_perturbedGreedyLowerBound (by omega)
    have hm_cast := intCast_perturbedGreedyLowerBound (by omega : 1 ≤ j)
    have hM_eq : perturbedGreedyUpperBound j + 1 = perturbedGreedyLowerBound j + j := by omega
    obtain ⟨hn1, hn2, hn3⟩ := perturbedGreedyPrefixLimit_eq hj6
    rcases mem_lowerWythoffFibSet_or_mem_upperWythoffFibSet (by omega : 1 ≤ j) with hjA | hjB
    · have hqj : perturbedGreedySeq j = perturbedGreedyLowerBound j + j := by
        rw [(perturbedGreedySeq_ge_six hj6).1 hjA, hM_eq]
      have hnotU : ∀ k < j, perturbedGreedySeq k ≠ perturbedGreedySeq j := by
        intro k hk heq
        have h_not_in := (perturbedGreedySeq_eq_iff (by omega : 2 ≤ j)).1 rfl |>.1
        apply h_not_in
        rw [natCast_mem_perturbedGreedyExcludedSet_iff]
        exact Or.inl ⟨k, hk, heq⟩
      have hdvd_q :
          j + 1 ∣ (∑ k ∈ Finset.range j, perturbedGreedySeq k) + perturbedGreedySeq j := by
        rw [dvd_sum_add_iff hj6, hqj, Int.modEq_iff_dvd]
        refine ⟨-1, ?_⟩
        push_cast
        ring
      refine ⟨⟨hdvd_q, hnotU⟩, fun x hx_fresh hx_dvd ↦ ?_⟩
      rw [dvd_sum_add_iff hj6] at hx_dvd
      have hn_ge : perturbedGreedyLowerBound j - 1 ≤ perturbedGreedyPrefixLimit j := by
        have hmem : j ∈ partitionSetTwo ∪ partitionSetThree := partitionSetTwo_union_three ▸ hjA
        rcases (Set.mem_union _ _ _).1 hmem with hj2 | hj3
        · rw [hn2 hj2]
        · rw [hn3 hj3]; omega
      obtain ⟨hcov_lim, _⟩ := (perturbedGreedyPrefixLimit_eq_iff (by omega : 1 ≤ j)).1 rfl
      have hx_ne : x ≠ perturbedGreedyLowerBound j - 1 := by
        intro hxeq
        obtain ⟨k, hk, hkeq⟩ := mem_perturbedGreedyPrefixSet_iff.1 (hcov_lim x (by omega))
        exact hx_fresh k hk (Int.ofNat.inj hkeq)
      have hx_ge : perturbedGreedyLowerBound j - 1 ≤ x := by
        by_contra hlt
        obtain ⟨k, hk, hkeq⟩ := mem_perturbedGreedyPrefixSet_iff.1 (hcov_lim x (by omega))
        exact hx_fresh k hk (Int.ofNat.inj hkeq)
      rw [hqj]
      by_contra hx_lt
      push Not at hx_lt
      rw [Int.modEq_iff_dvd] at hx_dvd
      obtain ⟨d, hd⟩ := hx_dvd
      have h_eq1 : (x : ℤ) - ((perturbedGreedyLowerBound j : ℤ) - 1) = (j + 1 : ℤ) * (-d) := by
        linarith
      have h_bds : 0 < (x : ℤ) - ((perturbedGreedyLowerBound j : ℤ) - 1) ∧
          (x : ℤ) - ((perturbedGreedyLowerBound j : ℤ) - 1) < (j + 1 : ℤ) := by omega
      have hd_pos : 0 < -d := by nlinarith
      have hd_ge1 : 1 ≤ -d := by omega
      nlinarith
    · have hqj : perturbedGreedySeq j = perturbedGreedyLowerBound j - 1 :=
        (perturbedGreedySeq_ge_six hj6).2 hjB
      have hnotU : ∀ k < j, perturbedGreedySeq k ≠ perturbedGreedySeq j := by
        intro k hk heq
        have h_not_in := (perturbedGreedySeq_eq_iff (by omega : 2 ≤ j)).1 rfl |>.1
        apply h_not_in
        rw [natCast_mem_perturbedGreedyExcludedSet_iff]
        exact Or.inl ⟨k, hk, heq⟩
      have hdvd_q :
          j + 1 ∣ (∑ k ∈ Finset.range j, perturbedGreedySeq k) + perturbedGreedySeq j := by
        rw [dvd_sum_add_iff hj6, hqj, Nat.cast_sub hm1, Nat.cast_one]
      refine ⟨⟨hdvd_q, hnotU⟩, fun x hx_fresh hx_dvd ↦ ?_⟩
      have hj1 : j ∈ partitionSetOne := by rwa [partitionSetOne_eq_upperWythoffFibSet]
      obtain ⟨hcov, _⟩ := (perturbedGreedyPrefixLimit_eq_iff (by omega : 1 ≤ j)).1 (hn1 hj1)
      rw [hqj]
      by_contra hx_lt
      push Not at hx_lt
      obtain ⟨k, hk, hkeq⟩ := mem_perturbedGreedyPrefixSet_iff.1 (hcov x (by omega))
      exact hx_fresh k hk (Int.ofNat.inj hkeq)
  · obtain ⟨h0, h1, h3, h4, h2⟩ := perturbedGreedySeq_four_cycle
    have h5 : perturbedGreedySeq 5 = 8 := by
      simpa using perturbedGreedySeq_le_five (j := 5) (by omega)
    have hj_cases : j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases hj_cases with rfl | rfl | rfl
    · have hsum : ∑ k ∈ Finset.range 3, perturbedGreedySeq k = 4 := by
        simp [Finset.sum_range_succ, h0, h1, h2]
      refine ⟨⟨by rw [hsum, h3]; norm_num, fun k hk ↦ ?_⟩, fun x hfresh hdvd ↦ ?_⟩
      · interval_cases k <;> omega
      · rw [hsum] at hdvd
        by_contra hxlt
        have hx_le : x < 4 := by omega
        interval_cases x
        · exact hfresh 0 (by omega) h0
        · norm_num at hdvd
        · norm_num at hdvd
        · exact hfresh 1 (by omega) h1
    · have hsum : ∑ k ∈ Finset.range 4, perturbedGreedySeq k = 8 := by
        simp [Finset.sum_range_succ, h0, h1, h2, h3]
      refine ⟨⟨by rw [hsum, h4]; norm_num, fun k hk ↦ ?_⟩, fun x hfresh hdvd ↦ ?_⟩
      · interval_cases k <;> omega
      · rw [hsum] at hdvd
        by_contra hxlt
        have hx_le : x < 2 := by omega
        interval_cases x
        · exact hfresh 0 (by omega) h0
        · exact hfresh 2 (by omega) h2
    · have hsum : ∑ k ∈ Finset.range 5, perturbedGreedySeq k = 10 := by
        simp [Finset.sum_range_succ, h0, h1, h2, h3, h4]
      refine ⟨⟨by rw [hsum, h5]; norm_num, fun k hk ↦ ?_⟩, fun x hfresh hdvd ↦ ?_⟩
      · interval_cases k <;> omega
      · rw [hsum] at hdvd
        by_contra hxlt
        have hx_le : x < 8 := by omega
        interval_cases x
        · exact hfresh 0 (by omega) h0
        · exact hfresh 2 (by omega) h2
        · exact hfresh 4 (by omega) h4
        · exact hfresh 1 (by omega) h1
        · exact hfresh 3 (by omega) h3
        · norm_num at hdvd
        · norm_num at hdvd
        · norm_num at hdvd

private lemma dvd_iff_exists_int_rat_div {N d : ℕ} (hd : 0 < d) :
    d ∣ N ↔ ∃ m : ℤ, (N : ℚ) / (d : ℚ) = (m : ℚ) := by
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨(c : ℤ), ?_⟩
    push_cast
    exact mul_div_cancel_left₀ (c : ℚ) hdq
  · rintro ⟨m, hm⟩
    have hmul : (N : ℚ) = (d : ℚ) * (m : ℚ) := by
      rw [div_eq_iff hdq] at hm
      linarith
    have hz : (N : ℤ) = (d : ℤ) * m := by exact_mod_cast hmul
    have hm_nn : 0 ≤ m := by nlinarith
    refine ⟨m.toNat, ?_⟩
    have : (N : ℤ) = ((d * m.toNat : ℕ) : ℤ) := by
      rw [Nat.cast_mul, Int.toNat_of_nonneg hm_nn]
      exact hz
    exact Int.ofNat.inj this

/-- `IsLeast` formulation of Theorem 3.9 in terms of the rational arithmetic mean: for every
$j \ge 3$, $q^\star_j$ is the least nonnegative integer distinct from
$q^\star_0, \dots, q^\star_{j-1}$ whose arithmetic mean
$\frac{q^\star_0 + \dots + q^\star_{j-1} + x}{j + 1} \in \mathbb{Q}$ takes an integer value. -/
theorem isLeast_perturbedGreedySeq_rat_mean {j : ℕ} (hj : 3 ≤ j) :
    IsLeast
      {x : ℕ | (∀ k < j, perturbedGreedySeq k ≠ x) ∧
        ∃ m : ℤ, ((∑ k ∈ Finset.range j, (perturbedGreedySeq k : ℚ)) + (x : ℚ)) /
          ((j : ℚ) + 1) = (m : ℚ)}
      (perturbedGreedySeq j) := by
  obtain ⟨⟨hdvd_q, hfresh_q⟩, hmin⟩ := perturbedGreedySeq_eq_mean_greedy hj
  have hcast : ∀ y : ℕ,
      (∃ m : ℤ, ((∑ k ∈ Finset.range j, (perturbedGreedySeq k : ℚ)) + (y : ℚ)) /
        ((j : ℚ) + 1) = (m : ℚ)) ↔
      (j + 1) ∣ (∑ k ∈ Finset.range j, perturbedGreedySeq k) + y := by
    intro y
    rw [dvd_iff_exists_int_rat_div (Nat.succ_pos j)]
    push_cast
    rfl
  refine ⟨⟨hfresh_q, (hcast (perturbedGreedySeq j)).2 hdvd_q⟩, ?_⟩
  rintro x ⟨hfresh_x, hmean_x⟩
  exact hmin x hfresh_x ((hcast x).1 hmean_x)

/-- Sharpness of the threshold $j \ge 3$ in Theorem 3.9: at $j = 1$ and $j = 2$, the arithmetic
means $\frac{q^\star_0 + q^\star_1}{2} = \frac{3}{2}$ and
$\frac{q^\star_0 + q^\star_1 + q^\star_2}{3} = \frac{4}{3}$ are not integers. -/
theorem perturbedGreedySeq_mean_sharpness :
    ¬ (2 ∣ (∑ k ∈ Finset.range 1, perturbedGreedySeq k) + perturbedGreedySeq 1) ∧
    ¬ (3 ∣ (∑ k ∈ Finset.range 2, perturbedGreedySeq k) + perturbedGreedySeq 2) := by
  obtain ⟨h0, h1, _, _, h2⟩ := perturbedGreedySeq_four_cycle
  simp [Finset.sum_range_succ, h0, h1, h2]

end MeanGreedy

/-!
## Exact verification of the first 100 values `q⋆_0, ..., q⋆_99`
-/

section FirstHundred

private lemma natSeq_goldenRatio_eq_of_sq_bounds {n q : ℕ}
    (hlo : 5 * (n : ℝ) ^ 2 ≥ (2 * (q : ℝ) - (n : ℝ)) ^ 2)
    (hlo_sign : (n : ℝ) ≤ 2 * (q : ℝ))
    (hhi : (2 * ((q : ℝ) + 1) - (n : ℝ)) ^ 2 > 5 * (n : ℝ) ^ 2) :
    Beatty.natSeq Real.goldenRatio n = q := by
  have hsqrt5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hphi : Real.goldenRatio = (1 + Real.sqrt 5) / 2 := rfl
  rw [Beatty.natSeq_def, Nat.floor_eq_iff (mul_nonneg n.cast_nonneg Real.goldenRatio_pos.le)]
  have h_nonneg : 0 ≤ (n : ℝ) * Real.sqrt 5 := mul_nonneg n.cast_nonneg (Real.sqrt_nonneg 5)
  constructor
  · have hsq : (2 * (q : ℝ) - (n : ℝ)) ^ 2 ≤ ((n : ℝ) * Real.sqrt 5) ^ 2 := by
      calc (2 * (q : ℝ) - (n : ℝ)) ^ 2 ≤ 5 * (n : ℝ) ^ 2 := hlo
        _ = ((n : ℝ) * Real.sqrt 5) ^ 2 := by nlinarith [hsqrt5]
    have h_abs : 2 * (q : ℝ) - (n : ℝ) ≤ (n : ℝ) * Real.sqrt 5 :=
      le_of_sq_le_sq hsq h_nonneg
    rw [hphi]
    linarith
  · have hpos2 : 0 < 2 * ((q : ℝ) + 1) - (n : ℝ) := by linarith
    have hsq : ((n : ℝ) * Real.sqrt 5) ^ 2 < (2 * ((q : ℝ) + 1) - (n : ℝ)) ^ 2 := by
      calc ((n : ℝ) * Real.sqrt 5) ^ 2 = 5 * (n : ℝ) ^ 2 := by nlinarith [hsqrt5]
        _ < (2 * ((q : ℝ) + 1) - (n : ℝ)) ^ 2 := hhi
    have h_abs : (n : ℝ) * Real.sqrt 5 < 2 * ((q : ℝ) + 1) - (n : ℝ) := by
      nlinarith
    rw [hphi]
    linarith

private lemma natSeq_goldenRatio_eq_of_nat_sq {n q : ℕ}
    (hlo_le : n ≤ 2 * q)
    (hlo : (2 * q - n) ^ 2 ≤ 5 * n ^ 2)
    (hhi : 5 * n ^ 2 < (2 * (q + 1) - n) ^ 2) :
    Beatty.natSeq Real.goldenRatio n = q := by
  have h1 : (n : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast hlo_le
  have h2 : (2 * (q : ℝ) - (n : ℝ)) ^ 2 ≤ 5 * (n : ℝ) ^ 2 := by
    have hz : ((2 * q - n : ℕ) : ℝ) = 2 * (q : ℝ) - (n : ℝ) := by
      rw [Nat.cast_sub hlo_le]; push_cast; ring
    rw [← hz]
    exact_mod_cast hlo
  have h3 : 5 * (n : ℝ) ^ 2 < (2 * ((q : ℝ) + 1) - (n : ℝ)) ^ 2 := by
    have hz : ((2 * (q + 1) - n : ℕ) : ℝ) = 2 * ((q : ℝ) + 1) - (n : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [← hz]
    exact_mod_cast hhi
  exact natSeq_goldenRatio_eq_of_sq_bounds h2 h1 h3

private def checkLowerWythoffTable : List ℕ :=
  [0, 1, 3, 4, 6, 8, 9, 11, 12, 14, 16, 17, 19, 21, 22, 24, 25, 27, 29, 30,
   32, 33, 35, 37, 38, 40, 42, 43, 45, 46, 48, 50, 51, 53, 55, 56, 58, 59, 61, 63,
   64, 66, 67, 69, 71, 72, 74, 76, 77, 79, 80, 82, 84, 85, 87, 88, 90, 92, 93, 95,
   97, 98, 100]

private lemma checkLowerWythoffTable_ok :
    (List.range 63).all (fun n ↦
      let q := checkLowerWythoffTable.getD n 0
      n ≤ 2 * q && (2 * q - n) ^ 2 ≤ 5 * n ^ 2 && 5 * n ^ 2 < (2 * (q + 1) - n) ^ 2) = true := by
  decide

private lemma natSeq_goldenRatio_eq_table {n : ℕ} (hn : n < 63) :
    Beatty.natSeq Real.goldenRatio n = checkLowerWythoffTable.getD n 0 := by
  have hall := (List.all_eq_true.1 checkLowerWythoffTable_ok) n (List.mem_range.2 hn)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
  exact natSeq_goldenRatio_eq_of_nat_sq hall.1.1 hall.1.2 hall.2

private def checkExpectedQStar : List ℕ :=
  [0, 3, 1, 4, 2, 8, 10, 12, 5, 15, 6, 18, 7, 21, 23, 9, 26, 28, 11, 31,
   33, 13, 36, 14, 39, 41, 16, 44, 17, 47, 49, 19, 52, 20, 55, 57, 22,
   60, 62, 24, 65, 25, 68, 70, 27, 73, 75, 29, 78, 30, 81, 83, 32, 86,
   88, 34, 91, 35, 94, 96, 37, 99, 38, 102, 104, 40, 107, 109, 42, 112,
   43, 115, 117, 45, 120, 46, 123, 125, 48, 128, 130, 50, 133, 51, 136,
   138, 53, 141, 54, 144, 146, 56, 149, 151, 58, 154, 59, 157, 159, 61]

private def fibBool63 (n : ℕ) : ℤ :=
  if n = 2 then -1
  else if n = 3 then 1
  else if n = 5 then -1
  else if n = 8 then 1
  else if n = 13 then -1
  else if n = 21 then 1
  else if n = 34 then -1
  else if n = 55 then 1
  else 0

private lemma wythoffFibEps_eq_fibBool63 {n : ℕ} (hn : n < 63) :
    wythoffFibEps n = fibBool63 n := by
  by_cases hnF : n ∈ fibSet 1
  · obtain ⟨k, _, rfl⟩ := mem_fibSet_iff.1 hnF
    have hk_lt : k ≤ 10 := by
      by_contra hk11
      have hf11 : Nat.fib 11 = 89 := by decide
      have := hf11 ▸ Nat.fib_mono (by omega : 11 ≤ k)
      omega
    have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨
        k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by omega
    rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [fibBool63]
    · simp [fibBool63]
    · simp [fibBool63]
    · rw [wythoffFibEps_fib (by omega)]; decide
    · rw [wythoffFibEps_fib (by omega)]; decide
    · rw [wythoffFibEps_fib (by omega)]; decide
    · rw [wythoffFibEps_fib (by omega)]; decide
    · rw [wythoffFibEps_fib (by omega)]; decide
    · rw [wythoffFibEps_fib (by omega)]; decide
    · rw [wythoffFibEps_fib (by omega)]; decide
    · rw [wythoffFibEps_fib (by omega)]; decide
  · by_cases hn2 : 2 ≤ n
    · rw [wythoffFibEps_eq_zero hn2 hnF]
      have hne : n ≠ 2 ∧ n ≠ 3 ∧ n ≠ 5 ∧ n ≠ 8 ∧ n ≠ 13 ∧ n ≠ 21 ∧ n ≠ 34 ∧ n ≠ 55 := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> subst h
        · exact hnF (mem_fibSet_iff.2 ⟨3, by omega, by decide⟩)
        · exact hnF (mem_fibSet_iff.2 ⟨4, by omega, by decide⟩)
        · exact hnF (mem_fibSet_iff.2 ⟨5, by omega, by decide⟩)
        · exact hnF (mem_fibSet_iff.2 ⟨6, by omega, by decide⟩)
        · exact hnF (mem_fibSet_iff.2 ⟨7, by omega, by decide⟩)
        · exact hnF (mem_fibSet_iff.2 ⟨8, by omega, by decide⟩)
        · exact hnF (mem_fibSet_iff.2 ⟨9, by omega, by decide⟩)
        · exact hnF (mem_fibSet_iff.2 ⟨10, by omega, by decide⟩)
      simp [fibBool63, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1,
        hne.2.2.2.2.2.1, hne.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2]
    · have : n = 0 ∨ n = 1 := by omega
      rcases this with rfl | rfl <;> simp [fibBool63]

private def checkLwfTable : List ℕ :=
  (List.range 63).map fun n ↦
    if n = 0 then 0
    else if n = 1 then 1
    else if n = 2 then 3
    else ((checkLowerWythoffTable.getD n 0 : ℤ) + fibBool63 n).toNat

private def checkUwfTable : List ℕ :=
  (List.range 63).map fun n ↦
    if n = 0 then 0
    else if n = 1 then 2
    else if n = 2 then 4
    else checkLwfTable.getD n 0 + n

private lemma lowerWythoffFib_eq_table {n : ℕ} (hn : n < 63) :
    lowerWythoffFib n = checkLwfTable.getD n 0 := by
  have hget : checkLwfTable.getD n 0 =
      if n = 0 then 0
      else if n = 1 then 1
      else if n = 2 then 3
      else ((checkLowerWythoffTable.getD n 0 : ℤ) + fibBool63 n).toNat := by
    simp [checkLwfTable, List.getD, hn]
  rw [hget]
  by_cases hn0 : n = 0
  · subst hn0; simp
  · by_cases hn1 : n = 1
    · subst hn1; simp
    · by_cases hn2 : n = 2
      · subst hn2; simp
      · have hn3 : 3 ≤ n := by omega
        rw [ite_eq_right hn0, ite_eq_right hn1, ite_eq_right hn2,
          ← natSeq_goldenRatio_eq_table hn, ← wythoffFibEps_eq_fibBool63 hn]
        have hz := intCast_lowerWythoffFib_of_three_le hn3
        omega

private lemma upperWythoffFib_eq_table {n : ℕ} (hn : n < 63) :
    upperWythoffFib n = checkUwfTable.getD n 0 := by
  have hget : checkUwfTable.getD n 0 =
      if n = 0 then 0
      else if n = 1 then 2
      else if n = 2 then 4
      else checkLwfTable.getD n 0 + n := by
    simp [checkUwfTable, List.getD, hn]
  rw [hget]
  by_cases hn0 : n = 0
  · subst hn0; simp
  · by_cases hn1 : n = 1
    · subst hn1; simp
    · by_cases hn2 : n = 2
      · subst hn2; simp
      · have hn3 : 3 ≤ n := by omega
        rw [ite_eq_right hn0, ite_eq_right hn1, ite_eq_right hn2,
          ← lowerWythoffFib_eq_table hn, upperWythoffFib_eq_lowerWythoffFib_add hn3]

private def checkInitTable : List ℕ :=
  [0, 3, 1, 4, 2, 8]

private lemma checkQStar_consistency :
    checkExpectedQStar.length = 100 ∧
    (List.range 100).all (fun j ↦
      let q := checkExpectedQStar.getD j 0
      if j ≤ 5 then q == checkInitTable.getD j 0
      else ((List.range 60).map (· + 3)).any fun n ↦
        (checkLwfTable.getD n 0 == j && checkUwfTable.getD n 0 == q) ||
        (checkUwfTable.getD n 0 == j && checkLwfTable.getD n 0 == q)) = true := by
  decide

/-- Exact verification of all 100 initial terms $q^\star_0, \dots, q^\star_{99}$. -/
theorem perturbedGreedySeq_first_hundred (j : Fin 100) :
    perturbedGreedySeq j.1 =
      ([0, 3, 1, 4, 2, 8, 10, 12, 5, 15, 6, 18, 7, 21, 23, 9, 26, 28, 11, 31,
        33, 13, 36, 14, 39, 41, 16, 44, 17, 47, 49, 19, 52, 20, 55, 57, 22,
        60, 62, 24, 65, 25, 68, 70, 27, 73, 75, 29, 78, 30, 81, 83, 32, 86,
        88, 34, 91, 35, 94, 96, 37, 99, 38, 102, 104, 40, 107, 109, 42, 112,
        43, 115, 117, 45, 120, 46, 123, 125, 48, 128, 130, 50, 133, 51, 136,
        138, 53, 141, 54, 144, 146, 56, 149, 151, 58, 154, 59, 157, 159, 61] : List ℕ)[j.1]'
        (by simp [j.isLt]) := by
  have hall := (List.all_eq_true.1 checkQStar_consistency.2) j.1 (List.mem_range.2 j.isLt)
  have hget :
      ([0, 3, 1, 4, 2, 8, 10, 12, 5, 15, 6, 18, 7, 21, 23, 9, 26, 28, 11, 31,
        33, 13, 36, 14, 39, 41, 16, 44, 17, 47, 49, 19, 52, 20, 55, 57, 22,
        60, 62, 24, 65, 25, 68, 70, 27, 73, 75, 29, 78, 30, 81, 83, 32, 86,
        88, 34, 91, 35, 94, 96, 37, 99, 38, 102, 104, 40, 107, 109, 42, 112,
        43, 115, 117, 45, 120, 46, 123, 125, 48, 128, 130, 50, 133, 51, 136,
        138, 53, 141, 54, 144, 146, 56, 149, 151, 58, 154, 59, 157, 159, 61] : List ℕ)[j.1]'
        (by simp [j.isLt]) = checkExpectedQStar.getD j.1 0 := by
    simp [checkExpectedQStar, List.getD]
  rw [hget]
  by_cases hj5 : j.1 ≤ 5
  · simp only [hj5, reduceIte, beq_iff_eq] at hall
    rw [perturbedGreedySeq_le_five hj5, hall]
    set k := j.1
    interval_cases k <;> simp [checkInitTable, List.getD]
  · simp only [hj5, reduceIte, List.any_eq_true, List.mem_map, List.mem_range,
      Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hall
    obtain ⟨n, ⟨m, hm60, rfl⟩, hcases⟩ := hall
    have hn_lt : m + 3 < 63 := by omega
    have hn3 : 3 ≤ m + 3 := by omega
    rcases hcases with ⟨hln, hun⟩ | ⟨hun, hln⟩
    · rw [← lowerWythoffFib_eq_table hn_lt] at hln
      rw [← upperWythoffFib_eq_table hn_lt] at hun
      calc
        perturbedGreedySeq j.1 = perturbedGreedySeq (lowerWythoffFib (m + 3)) := by rw [hln]
        _ = upperWythoffFib (m + 3) := perturbedGreedySeq_lowerWythoffFib hn3
        _ = checkExpectedQStar.getD j.1 0 := hun
    · rw [← upperWythoffFib_eq_table hn_lt] at hun
      rw [← lowerWythoffFib_eq_table hn_lt] at hln
      calc
        perturbedGreedySeq j.1 = perturbedGreedySeq (upperWythoffFib (m + 3)) := by rw [hun]
        _ = lowerWythoffFib (m + 3) := perturbedGreedySeq_upperWythoffFib hn3
        _ = checkExpectedQStar.getD j.1 0 := hln

end FirstHundred

end Papers.arxiv_2607_00814
