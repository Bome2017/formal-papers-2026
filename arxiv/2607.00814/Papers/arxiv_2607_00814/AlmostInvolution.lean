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

public import Mathlib.GroupTheory.OrderOfElement
public import Papers.arxiv_2607_00814.StructureTheorem

import Mathlib.Tactic.Ring

/-!
# Explicit Floor Formula, Almost-Involution, Permutation Order, and Signed Differences

This module formalizes Corollary 3.4, Theorem 3.5 (`\label{atpebtpe}`, and $q^\star_{q^\star_j}
= j$ for $j \ge 5$), Corollary 3.6 (permutation of
$\mathbb{Z}_{\ge 0}$ of order $4$), Theorem 3.7, and Corollary 3.8 (bijection of signed differences
$j \mapsto q^\star_j - j$) from Section 3 of Martínez and Malaina (`arXiv:2607.00814v1`) under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_00814.perturbedGreedySeq_floor_formula`,
  `Papers.arxiv_2607_00814.perturbedGreedySeq_eq_ite_floor`: five-branch explicit floor formula.
* `Papers.arxiv_2607_00814.eq_A1_floor_odd`, `Papers.arxiv_2607_00814.eq_A2_floor_odd`:
  Fibonacci-predecessor floor identities
  $\lfloor \varphi(F_{k+1} - 1) \rfloor_+ + 1 = F_{k+2} - 1$ and
  $\lfloor (\varphi - 1)(F_{k+2} - 1) \rfloor_+ = F_{k+1} - 1$ for $k \ge 1$.
* `Papers.arxiv_2607_00814.perturbedGreedySeq_lowerWythoffFib`,
  `Papers.arxiv_2607_00814.perturbedGreedySeq_upperWythoffFib`,
  `Papers.arxiv_2607_00814.perturbedGreedySeq_involutive_of_five_le`,
  `Papers.arxiv_2607_00814.perturbedGreedySeq_involutive_iff`: swap identities on
  $\mathrm{LWF}$ and $\mathrm{UWF}$, almost-involution $q^\star_{q^\star_j} = j$ for $j \ge 5$,
  and exact involution locus $j = 0 \lor j \ge 5$.
* `Papers.arxiv_2607_00814.perturbedGreedySeq_bijective`,
  `Papers.arxiv_2607_00814.perturbedGreedyPerm`,
  `Papers.arxiv_2607_00814.perturbedGreedyPerm_pow_four`,
  `Papers.arxiv_2607_00814.orderOf_perturbedGreedyPerm`: bijection on $\mathbb{N}$ packaged as
  `Equiv.Perm ℕ` of exact group order $4$.
* `Papers.arxiv_2607_00814.perturbedGreedySeq_sub_lowerWythoffFib`,
  `Papers.arxiv_2607_00814.perturbedGreedySeq_sub_upperWythoffFib`,
  `Papers.arxiv_2607_00814.perturbedGreedySeq_sub_self_bijective`,
  `Papers.arxiv_2607_00814.existsUnique_perturbedGreedySeq_sub_self`: signed differences along
  $A^\star$ and $B^\star$ and bijection $j \mapsto q^\star_j - j$ onto $\mathbb{Z}$.

## Source correspondence

* Corollary 3.4 (`\label{fqs}`, `paper.tex`, lines 257–263):
  `Papers.arxiv_2607_00814.perturbedGreedySeq_floor_formula`,
  `Papers.arxiv_2607_00814.perturbedGreedySeq_eq_ite_floor`.
* Theorem 3.5 (`paper.tex`, lines 106 and 273–293):
  * Equation `\label{atpebtpe}`: `Papers.arxiv_2607_00814.perturbedGreedySeq_lowerWythoffFib`,
    `Papers.arxiv_2607_00814.perturbedGreedySeq_upperWythoffFib`.
  * Equations `\label{A1}` and `\label{A2}`: `Papers.arxiv_2607_00814.eq_A1_floor_odd`,
    `Papers.arxiv_2607_00814.eq_A2_floor_odd`.
  * Theorem conclusion: `Papers.arxiv_2607_00814.perturbedGreedySeq_involutive_of_five_le`,
    `Papers.arxiv_2607_00814.perturbedGreedySeq_involutive_on`,
    `Papers.arxiv_2607_00814.perturbedGreedySeq_involutive_iff`.
* Corollary 3.6 (`paper.tex`, lines 295–301):
  `Papers.arxiv_2607_00814.perturbedGreedySeq_four_cycle`,
  `Papers.arxiv_2607_00814.perturbedGreedySeq_bijective`,
  `Papers.arxiv_2607_00814.perturbedGreedyPerm`,
  `Papers.arxiv_2607_00814.perturbedGreedyPerm_pow_four`,
  `Papers.arxiv_2607_00814.orderOf_perturbedGreedyPerm`.
* Theorem 3.7 (`paper.tex`, lines 305–309):
  `Papers.arxiv_2607_00814.perturbedGreedySeq_sub_lowerWythoffFib`,
  `Papers.arxiv_2607_00814.perturbedGreedySeq_sub_upperWythoffFib`.
* Corollary 3.8 (`paper.tex`, lines 311–315):
  `Papers.arxiv_2607_00814.perturbedGreedySeq_sub_self_bijective`,
  `Papers.arxiv_2607_00814.existsUnique_perturbedGreedySeq_sub_self`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_00814

/-!
## Explicit floor formula
-/

section FloorFormula

private lemma floor_goldenRatio_sub_one (j : ℕ) :
    ⌊(Real.goldenRatio - 1) * (j : ℝ)⌋₊ = Beatty.natSeq Real.goldenRatio j - j := by
  rw [← Beatty.natSeq_goldenRatio_sub_one j, Beatty.natSeq_def, mul_comm]

private lemma five_le_fib_of_four_le_ai {k : ℕ} (h : 4 ≤ Nat.fib k) : 5 ≤ k := by
  by_contra hklt
  have hle : Nat.fib k ≤ Nat.fib 4 := Nat.fib_mono (by omega)
  have hf4 : Nat.fib 4 = 3 := by decide
  omega

private lemma mem_fibSet_one_iff_four_le {j : ℕ} (hj : 4 ≤ j) :
    j ∈ fibSet 1 ↔ ∃ k ≥ 5, Nat.fib k = j := by
  constructor
  · intro h
    obtain ⟨k, _, rfl⟩ := mem_fibSet_iff.1 h
    exact ⟨k, five_le_fib_of_four_le_ai hj, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact mem_fibSet_iff.2 ⟨k, by omega, rfl⟩

private lemma perturbedGreedySeq_eq_of_ge_six_not_mem_fib_A {j : ℕ} (hj : 6 ≤ j)
    (hjA : j ∈ lowerWythoffFibSet) (hjF : j ∉ fibSet 1) :
    perturbedGreedySeq j = ⌊Real.goldenRatio * (j : ℝ)⌋₊ + 1 := by
  rw [perturbedGreedySeq_ge_six hj |>.1 hjA, perturbedGreedyUpperBound_def,
    lowerWythoffFib_of_not_mem_fib (by omega) hjF, Beatty.natSeq_def, mul_comm]

private lemma perturbedGreedySeq_eq_of_ge_six_mem_fib_A {j : ℕ} (hj : 6 ≤ j)
    (hjA : j ∈ lowerWythoffFibSet) (hjF : j ∈ fibSet 1) :
    perturbedGreedySeq j = ⌊Real.goldenRatio * (j : ℝ)⌋₊ := by
  obtain ⟨k, hk5, rfl⟩ := (mem_fibSet_one_iff_four_le (by omega)).1 hjF
  have hk_odd : Odd k := (mem_lowerWythoffFibSet_fib_iff hk5).1 hjA
  have ha := natSeq_goldenRatio_fib_odd hk_odd
  have h1 := (perturbedGreedySeq_ge_six hj).1 hjA
  have h2 := intCast_lowerWythoffFib_of_three_le (by omega : 3 ≤ Nat.fib k)
  have heps := wythoffFibEps_fib (by omega : 3 ≤ k)
  rw [hk_odd.neg_one_pow] at heps
  rw [perturbedGreedyUpperBound_def] at h1
  have hnat : ⌊Real.goldenRatio * (Nat.fib k : ℝ)⌋₊ =
      Beatty.natSeq Real.goldenRatio (Nat.fib k) := by
    rw [Beatty.natSeq_def, mul_comm]
  omega

private lemma perturbedGreedySeq_eq_of_ge_six_not_mem_fib_B {j : ℕ} (hj : 6 ≤ j)
    (hjB : j ∈ upperWythoffFibSet) (hjF : j ∉ fibSet 1) :
    perturbedGreedySeq j = ⌊(Real.goldenRatio - 1) * (j : ℝ)⌋₊ := by
  have h1 := (perturbedGreedySeq_ge_six hj).2 hjB
  have h2 := intCast_perturbedGreedyLowerBound (by omega : 1 ≤ j)
  rw [perturbedGreedyUpperBound_def, lowerWythoffFib_of_not_mem_fib (by omega) hjF] at h2
  rw [floor_goldenRatio_sub_one]
  omega

private lemma perturbedGreedySeq_eq_of_ge_six_mem_fib_B {j : ℕ} (hj : 6 ≤ j)
    (hjB : j ∈ upperWythoffFibSet) (hjF : j ∈ fibSet 1) :
    perturbedGreedySeq j = ⌊(Real.goldenRatio - 1) * (j : ℝ)⌋₊ + 1 := by
  obtain ⟨k, hk5, rfl⟩ := (mem_fibSet_one_iff_four_le (by omega)).1 hjF
  have hk_even : Even k := (mem_upperWythoffFibSet_fib_iff hk5).1 hjB
  have h1 := (perturbedGreedySeq_ge_six hj).2 hjB
  have h2 := intCast_perturbedGreedyLowerBound (by omega : 1 ≤ Nat.fib k)
  have h3 := intCast_lowerWythoffFib_of_three_le (by omega : 3 ≤ Nat.fib k)
  have heps := wythoffFibEps_fib (by omega : 3 ≤ k)
  rw [hk_even.neg_one_pow] at heps
  rw [perturbedGreedyUpperBound_def] at h2
  rw [floor_goldenRatio_sub_one]
  have hle := Beatty.le_natSeq_goldenRatio (Nat.fib k)
  omega

/-- Explicit 5-branch floor characterization of $q^\star_j$ for all $j \in \mathbb{N}$. -/
theorem perturbedGreedySeq_floor_formula (j : ℕ) :
    (j ≤ 2 → perturbedGreedySeq j = perturbedGreedyInitial j) ∧
    (3 ≤ j → j ∈ lowerWythoffFibSet → j ∉ fibSet 1 →
      perturbedGreedySeq j = ⌊Real.goldenRatio * (j : ℝ)⌋₊ + 1) ∧
    (3 ≤ j → j ∈ lowerWythoffFibSet → j ∈ fibSet 1 →
      perturbedGreedySeq j = ⌊Real.goldenRatio * (j : ℝ)⌋₊) ∧
    (3 ≤ j → j ∈ upperWythoffFibSet → j ∉ fibSet 1 →
      perturbedGreedySeq j = ⌊(Real.goldenRatio - 1) * (j : ℝ)⌋₊) ∧
    (3 ≤ j → j ∈ upperWythoffFibSet → j ∈ fibSet 1 →
      perturbedGreedySeq j = ⌊(Real.goldenRatio - 1) * (j : ℝ)⌋₊ + 1) := by
  obtain ⟨⟨_, ha1, ha2, ha3, ha4, ha5, _⟩, _⟩ := Beatty.wythoff_small_values
  obtain ⟨hl1, hl2, hl3, hl4, hl5, _⟩ := lowerWythoffFib_small_values
  obtain ⟨hu1, hu2, hu3, _⟩ := upperWythoffFib_small_values
  have hdisj := Set.disjoint_left.1 lowerWythoffFibSet_disjoint_upperWythoffFibSet
  have h3A : 3 ∈ lowerWythoffFibSet := mem_lowerWythoffFibSet_iff.2 ⟨2, by omega, hl2⟩
  have h5A : 5 ∈ lowerWythoffFibSet := mem_lowerWythoffFibSet_iff.2 ⟨3, by omega, hl3⟩
  have h4B : 4 ∈ upperWythoffFibSet := mem_upperWythoffFibSet_iff.2 ⟨2, by omega, hu2⟩
  have h3F : 3 ∈ fibSet 1 := mem_fibSet_iff.2 ⟨4, by omega, by decide⟩
  have h5F : 5 ∈ fibSet 1 := mem_fibSet_iff.2 ⟨5, by omega, by decide⟩
  have h4nF : 4 ∉ fibSet 1 := by
    intro h
    obtain ⟨k, _, hk⟩ := mem_fibSet_iff.1 h
    have hk5 : 5 ≤ k := five_le_fib_of_four_le_ai (by omega)
    have hf5 : Nat.fib 5 = 5 := by decide
    have := hf5 ▸ Nat.fib_mono hk5
    omega
  refine ⟨fun hj ↦ perturbedGreedySeq_le_five (by omega), ?_, ?_, ?_, ?_⟩
  · intro hj hjA hjF
    by_cases hj6 : 6 ≤ j
    · exact perturbedGreedySeq_eq_of_ge_six_not_mem_fib_A hj6 hjA hjF
    · have hj_cases : j = 3 ∨ j = 4 ∨ j = 5 := by omega
      rcases hj_cases with rfl | rfl | rfl
      · exact False.elim (hjF h3F)
      · exact False.elim (hdisj hjA h4B)
      · exact False.elim (hjF h5F)
  · intro hj hjA hjF
    by_cases hj6 : 6 ≤ j
    · exact perturbedGreedySeq_eq_of_ge_six_mem_fib_A hj6 hjA hjF
    · have hj_cases : j = 3 ∨ j = 4 ∨ j = 5 := by omega
      rcases hj_cases with rfl | rfl | rfl
      · rw [perturbedGreedySeq_le_five (by omega), perturbedGreedyInitial_three, mul_comm]
        simpa [Beatty.natSeq_def] using ha3.symm
      · exact False.elim (hdisj hjA h4B)
      · rw [perturbedGreedySeq_le_five (by omega), perturbedGreedyInitial_five, mul_comm]
        simpa [Beatty.natSeq_def] using ha5.symm
  · intro hj hjB hjF
    by_cases hj6 : 6 ≤ j
    · exact perturbedGreedySeq_eq_of_ge_six_not_mem_fib_B hj6 hjB hjF
    · have hj_cases : j = 3 ∨ j = 4 ∨ j = 5 := by omega
      rcases hj_cases with rfl | rfl | rfl
      · exact False.elim (hdisj h3A hjB)
      · rw [perturbedGreedySeq_le_five (by omega), perturbedGreedyInitial_four,
          floor_goldenRatio_sub_one, ha4]
      · exact False.elim (hdisj h5A hjB)
  · intro hj hjB hjF
    by_cases hj6 : 6 ≤ j
    · exact perturbedGreedySeq_eq_of_ge_six_mem_fib_B hj6 hjB hjF
    · have hj_cases : j = 3 ∨ j = 4 ∨ j = 5 := by omega
      rcases hj_cases with rfl | rfl | rfl
      · exact False.elim (hdisj h3A hjB)
      · exact False.elim (h4nF hjF)
      · exact False.elim (hdisj h5A hjB)

/-- Totalized 5-branch `if`-formula for $q^\star_j$ over $\mathbb{N}$. -/
theorem perturbedGreedySeq_eq_ite_floor (j : ℕ) :
    perturbedGreedySeq j =
      let _ := Classical.propDecidable
      if j ≤ 2 then perturbedGreedyInitial j
      else if j ∈ lowerWythoffFibSet then
        if j ∈ fibSet 1 then ⌊Real.goldenRatio * (j : ℝ)⌋₊
        else ⌊Real.goldenRatio * (j : ℝ)⌋₊ + 1
      else
        if j ∈ fibSet 1 then ⌊(Real.goldenRatio - 1) * (j : ℝ)⌋₊ + 1
        else ⌊(Real.goldenRatio - 1) * (j : ℝ)⌋₊ := by
  classical
  have hF := perturbedGreedySeq_floor_formula j
  by_cases hj2 : j ≤ 2
  · rw [ite_eq_left hj2]
    exact hF.1 hj2
  · rw [ite_eq_right hj2]
    have hj3 : 3 ≤ j := by omega
    rcases mem_lowerWythoffFibSet_or_mem_upperWythoffFibSet (by omega : 1 ≤ j) with hjA | hjB
    · rw [ite_eq_left hjA]
      by_cases hjF : j ∈ fibSet 1
      · rw [ite_eq_left hjF]; exact hF.2.2.1 hj3 hjA hjF
      · rw [ite_eq_right hjF]; exact hF.2.1 hj3 hjA hjF
    · have hnA : j ∉ lowerWythoffFibSet := fun hA ↦
        Set.disjoint_left.1 lowerWythoffFibSet_disjoint_upperWythoffFibSet hA hjB
      rw [ite_eq_right hnA]
      by_cases hjF : j ∈ fibSet 1
      · rw [ite_eq_left hjF]; exact hF.2.2.2.2 hj3 hjB hjF
      · rw [ite_eq_right hjF]; exact hF.2.2.2.1 hj3 hjB hjF

end FloorFormula

/-!
## Almost-involution theorem
-/

section AlmostInvolution

private lemma notMem_fibSet_one_of_fib_sub_one_ai {k : ℕ} (hk : 5 ≤ k) :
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

/-- Fibonacci-predecessor lower Wythoff floor identity
$\lfloor \varphi (F_{k+1} - 1) \rfloor_+ + 1 = F_{k+2} - 1$ for every $k \ge 1$. -/
theorem eq_A1_floor_odd {k : ℕ} (hk : 1 ≤ k) :
    ⌊Real.goldenRatio * ((Nat.fib (k + 1) - 1 : ℕ) : ℝ)⌋₊ + 1 = Nat.fib (k + 2) - 1 := by
  have h := natSeq_goldenRatio_fib_sub_one (k := k + 1) (by omega)
  have hf3 : Nat.fib 3 = 2 := by decide
  have hge2 : 2 ≤ Nat.fib (k + 2) := hf3 ▸ Nat.fib_mono (by omega : 3 ≤ k + 2)
  rw [Beatty.natSeq_def, mul_comm, show k + 1 + 1 = k + 2 by omega] at h
  omega

/-- Fibonacci-predecessor conjugate Wythoff floor identity
$\lfloor (\varphi - 1)(F_{k+2} - 1) \rfloor_+ = F_{k+1} - 1$ for every $k \ge 1$. -/
theorem eq_A2_floor_odd {k : ℕ} (hk : 1 ≤ k) :
    ⌊(Real.goldenRatio - 1) * ((Nat.fib (k + 2) - 1 : ℕ) : ℝ)⌋₊ = Nat.fib (k + 1) - 1 := by
  have h := natSeq_goldenRatio_sub_one_fib_sub_one (k := k + 2) (by omega)
  rw [Beatty.natSeq_def, mul_comm, show k + 2 - 1 = k + 1 by omega] at h
  exact h

/-- First swap identity: $q^\star_{\mathrm{LWF}(t)} = \mathrm{UWF}(t)$ for every $t \ge 3$. -/
theorem perturbedGreedySeq_lowerWythoffFib {t : ℕ} (ht : 3 ≤ t) :
    perturbedGreedySeq (lowerWythoffFib t) = upperWythoffFib t := by
  rcases eq_or_lt_of_le ht with rfl | ht4
  · rw [lowerWythoffFib_small_values.2.2.1, upperWythoffFib_small_values.2.2.1,
      perturbedGreedySeq_le_five (by omega), perturbedGreedyInitial_five]
  have hA : lowerWythoffFib t ∈ lowerWythoffFibSet :=
    mem_lowerWythoffFibSet_iff.2 ⟨t, by omega, rfl⟩
  have hL5 : 5 ≤ lowerWythoffFib t := five_le_lowerWythoffFib ht
  by_cases htF : t ∈ fibSet 1
  · obtain ⟨k, _, rfl⟩ := mem_fibSet_iff.1 htF
    have hk5 : 5 ≤ k := five_le_fib_of_four_le_ai ht4
    rcases Nat.even_or_odd k with he | ho
    · have hl_val := lowerWythoffFib_fib_even (by omega) he
      have hu_val := upperWythoffFib_fib_even (by omega) he
      have hfib_mem : Nat.fib (k + 1) ∈ fibSet 1 :=
        mem_fibSet_iff.2 ⟨k + 1, by omega, rfl⟩
      have h_odd1 : Odd (k + 1) := he.add_one
      have hfl := (perturbedGreedySeq_floor_formula (lowerWythoffFib (Nat.fib k))).2.2.1
        (by omega) hA (hl_val ▸ hfib_mem)
      rw [hfl, hl_val, hu_val, mul_comm, ← Beatty.natSeq_def,
        natSeq_goldenRatio_fib_odd h_odd1, show k + 1 + 1 = k + 2 by omega]
    · have hl_val := lowerWythoffFib_fib_odd hk5 ho
      have hu_val := upperWythoffFib_fib_odd (by omega) ho
      have h_notF : Nat.fib (k + 1) - 1 ∉ fibSet 1 :=
        notMem_fibSet_one_of_fib_sub_one_ai (by omega)
      have hfl := (perturbedGreedySeq_floor_formula (lowerWythoffFib (Nat.fib k))).2.1
        (by omega) hA (hl_val ▸ h_notF)
      rw [hfl, hl_val, hu_val, eq_A1_floor_odd (by omega)]
  · have hl_val := lowerWythoffFib_of_not_mem_fib ht htF
    have hu_val := upperWythoffFib_of_not_mem_fib (by omega) htF
    have h_notF : Beatty.natSeq Real.goldenRatio t ∉ fibSet 1 :=
      (notMem_fibSet_one_of_four_le_of_notMem ht4 htF).1
    have hfl := (perturbedGreedySeq_floor_formula (lowerWythoffFib t)).2.1
      (by omega) hA (hl_val ▸ h_notF)
    rw [hfl, hl_val]
    have hnat : ⌊Real.goldenRatio * (Beatty.natSeq Real.goldenRatio t : ℝ)⌋₊ =
        Beatty.natSeq Real.goldenRatio (Beatty.natSeq Real.goldenRatio t) := by
      rw [mul_comm, ← Beatty.natSeq_def]
    have hswap := Beatty.wythoffSwap_eq_of_mem_natSeq_goldenRatio
      ⟨t, Set.mem_Ioi.2 (by omega), rfl⟩
    rw [hnat, ← hswap, Beatty.wythoffSwap_natSeq_goldenRatio, hu_val]

/-- Second swap identity: $q^\star_{\mathrm{UWF}(t)} = \mathrm{LWF}(t)$ for every $t \ge 3$. -/
theorem perturbedGreedySeq_upperWythoffFib {t : ℕ} (ht : 3 ≤ t) :
    perturbedGreedySeq (upperWythoffFib t) = lowerWythoffFib t := by
  have hB : upperWythoffFib t ∈ upperWythoffFibSet :=
    mem_upperWythoffFibSet_iff.2 ⟨t, by omega, rfl⟩
  have hU8 : 8 ≤ upperWythoffFib t := eight_le_upperWythoffFib ht
  rcases eq_or_lt_of_le ht with rfl | ht4
  · obtain ⟨_, _, hl3, _⟩ := lowerWythoffFib_small_values
    obtain ⟨_, _, hu3, _⟩ := upperWythoffFib_small_values
    have ha8 : Beatty.natSeq Real.goldenRatio 8 = 12 := by
      have h := natSeq_goldenRatio_fib_even (k := 6) (by decide)
      have hf6 : Nat.fib 6 = 8 := by decide
      have hf7 : Nat.fib 7 = 13 := by decide
      rw [hf6, hf7] at h
      exact h
    have h8F : 8 ∈ fibSet 1 := mem_fibSet_iff.2 ⟨6, by omega, by decide⟩
    have hfl := (perturbedGreedySeq_floor_formula 8).2.2.2.2 (by omega)
      (hu3 ▸ hB) h8F
    rw [hu3, hl3, hfl, floor_goldenRatio_sub_one, ha8]
  by_cases htF : t ∈ fibSet 1
  · obtain ⟨k, _, rfl⟩ := mem_fibSet_iff.1 htF
    have hk5 : 5 ≤ k := five_le_fib_of_four_le_ai ht4
    rcases Nat.even_or_odd k with he | ho
    · have hl_val := lowerWythoffFib_fib_even (by omega) he
      have hu_val := upperWythoffFib_fib_even (by omega) he
      have hfib_mem : Nat.fib (k + 2) ∈ fibSet 1 :=
        mem_fibSet_iff.2 ⟨k + 2, by omega, rfl⟩
      have hfl := (perturbedGreedySeq_floor_formula (upperWythoffFib (Nat.fib k))).2.2.2.2
        (by omega) hB (hu_val ▸ hfib_mem)
      rw [hfl, hu_val, hl_val, floor_goldenRatio_sub_one,
        natSeq_goldenRatio_fib_even (he.add (by decide : Even 2))]
      have hrec : Nat.fib (k + 2 + 1) = Nat.fib (k + 1) + Nat.fib (k + 2) := by
        simpa [Nat.add_assoc] using Nat.fib_add_two (n := k + 1)
      have hle : Nat.fib (k + 2) ≤ Nat.fib (k + 2 + 1) := Nat.fib_mono (by omega)
      have hpos : 1 ≤ Nat.fib (k + 2 + 1) := Nat.fib_pos.2 (by omega)
      have hle' : 1 ≤ Nat.fib (k + 1) := Nat.fib_pos.2 (by omega)
      omega
    · have hl_val := lowerWythoffFib_fib_odd hk5 ho
      have hu_val := upperWythoffFib_fib_odd (by omega) ho
      have h_notF : Nat.fib (k + 2) - 1 ∉ fibSet 1 :=
        notMem_fibSet_one_of_fib_sub_one_ai (by omega)
      have hfl := (perturbedGreedySeq_floor_formula (upperWythoffFib (Nat.fib k))).2.2.2.1
        (by omega) hB (hu_val ▸ h_notF)
      rw [hfl, hu_val, hl_val, eq_A2_floor_odd (by omega)]
  · have hl_val := lowerWythoffFib_of_not_mem_fib ht htF
    have hu_val := upperWythoffFib_of_not_mem_fib (by omega) htF
    have h_notF : Beatty.natSeq (Real.goldenRatio ^ 2) t ∉ fibSet 1 :=
      (notMem_fibSet_one_of_four_le_of_notMem ht4 htF).2
    have hfl := (perturbedGreedySeq_floor_formula (upperWythoffFib t)).2.2.2.1
      (by omega) hB (hu_val ▸ h_notF)
    rw [hfl, hu_val]
    have hsub : ⌊(Real.goldenRatio - 1) * (Beatty.natSeq (Real.goldenRatio ^ 2) t : ℝ)⌋₊ =
        Beatty.natSeq (Real.goldenRatio - 1) (Beatty.natSeq (Real.goldenRatio ^ 2) t) := by
      rw [mul_comm, ← Beatty.natSeq_def]
    have hswap := Beatty.wythoffSwap_eq_of_mem_natSeq_goldenRatio_sq
      ⟨t, Set.mem_Ioi.2 (by omega), rfl⟩
    rw [hsub, ← hswap, Beatty.wythoffSwap_natSeq_goldenRatio_sq, hl_val]

/-- Main almost-involution theorem: $q^\star_{q^\star_j} = j$ for all $j \ge 5$. -/
theorem perturbedGreedySeq_involutive_of_five_le {j : ℕ} (hj : 5 ≤ j) :
    perturbedGreedySeq (perturbedGreedySeq j) = j := by
  have hcov : j ∈ lowerWythoffFib '' Set.Ici 3 ∪ upperWythoffFib '' Set.Ici 3 := by
    rw [lowerWythoffFibSet_partition_ge_five]
    exact hj
  rcases hcov with ⟨t, ht3, rfl⟩ | ⟨t, ht3, rfl⟩
  · rw [perturbedGreedySeq_lowerWythoffFib ht3, perturbedGreedySeq_upperWythoffFib ht3]
  · rw [perturbedGreedySeq_upperWythoffFib ht3, perturbedGreedySeq_lowerWythoffFib ht3]

/-- Involution property on $\{0\} \cup \mathbb{Z}_{\ge 5}$: $q^\star_{q^\star_j} = j$ whenever
$j = 0$ or $j \ge 5$. -/
theorem perturbedGreedySeq_involutive_on {j : ℕ} (hj : j = 0 ∨ 5 ≤ j) :
    perturbedGreedySeq (perturbedGreedySeq j) = j := by
  rcases hj with rfl | hj5
  · simp
  · exact perturbedGreedySeq_involutive_of_five_le hj5

/-- Exact involution locus: $q^\star_{q^\star_j} = j$ if and only if $j = 0$ or $j \ge 5$. -/
theorem perturbedGreedySeq_involutive_iff (j : ℕ) :
    perturbedGreedySeq (perturbedGreedySeq j) = j ↔ j = 0 ∨ 5 ≤ j := by
  refine ⟨fun h ↦ ?_, perturbedGreedySeq_involutive_on⟩
  by_cases hj5 : 5 ≤ j
  · exact Or.inr hj5
  · have h1 : perturbedGreedySeq 1 = 3 := perturbedGreedySeq_one
    have h2 : perturbedGreedySeq 2 = 1 := by
      simpa using perturbedGreedySeq_le_five (j := 2) (by omega)
    have h3 : perturbedGreedySeq 3 = 4 := by
      simpa using perturbedGreedySeq_le_five (j := 3) (by omega)
    have h4 : perturbedGreedySeq 4 = 2 := by
      simpa using perturbedGreedySeq_le_five (j := 4) (by omega)
    interval_cases j
    · exact Or.inl rfl
    · rw [h1, h3] at h; omega
    · rw [h2, h1] at h; omega
    · rw [h3, h4] at h; omega
    · rw [h4, h2] at h; omega

end AlmostInvolution

/-!
## Order-4 permutation and signed-difference bijection
-/

section PermutationAndDifferences

/-- The four-cycle $(1, 3, 4, 2)$ on $\{1, 2, 3, 4\}$ together with fixed point $0$:
$q^\star_0 = 0$, $q^\star_1 = 3$, $q^\star_3 = 4$, $q^\star_4 = 2$, $q^\star_2 = 1$. -/
theorem perturbedGreedySeq_four_cycle :
    perturbedGreedySeq 0 = 0 ∧ perturbedGreedySeq 1 = 3 ∧ perturbedGreedySeq 3 = 4 ∧
      perturbedGreedySeq 4 = 2 ∧ perturbedGreedySeq 2 = 1 :=
  ⟨perturbedGreedySeq_zero, perturbedGreedySeq_one,
    by simpa using perturbedGreedySeq_le_five (j := 3) (by omega),
    by simpa using perturbedGreedySeq_le_five (j := 4) (by omega),
    by simpa using perturbedGreedySeq_le_five (j := 2) (by omega)⟩

/-- Applying $q^\star$ four times is the identity everywhere on $\mathbb{N}$. -/
theorem perturbedGreedySeq_iterate_four (j : ℕ) :
    perturbedGreedySeq (perturbedGreedySeq (perturbedGreedySeq (perturbedGreedySeq j))) = j := by
  by_cases hj5 : 5 ≤ j
  · rw [perturbedGreedySeq_involutive_of_five_le hj5,
      perturbedGreedySeq_involutive_of_five_le hj5]
  · obtain ⟨h0, h1, h3, h4, h2⟩ := perturbedGreedySeq_four_cycle
    interval_cases j
    · simp [h0]
    · rw [h1, h3, h4, h2]
    · rw [h2, h1, h3, h4]
    · rw [h3, h4, h2, h1]
    · rw [h4, h2, h1, h3]

/-- The perturbed greedy sequence $q^\star$ is a bijection $\mathbb{N} \to \mathbb{N}$
(a permutation of $\mathbb{Z}_{\ge 0}$). -/
theorem perturbedGreedySeq_bijective : Function.Bijective perturbedGreedySeq := by
  refine Function.bijective_iff_has_inverse.2
    ⟨fun j ↦ perturbedGreedySeq (perturbedGreedySeq (perturbedGreedySeq j)),
      perturbedGreedySeq_iterate_four, perturbedGreedySeq_iterate_four⟩

/-- The perturbed greedy bijection packaged as an explicit permutation `Equiv.Perm ℕ`. -/
noncomputable def perturbedGreedyPerm : Equiv.Perm ℕ :=
  Equiv.ofBijective perturbedGreedySeq perturbedGreedySeq_bijective

@[simp, grind =]
theorem perturbedGreedyPerm_apply (j : ℕ) : perturbedGreedyPerm j = perturbedGreedySeq j := by
  rfl

/-- Power relations $(q^\star)^4 = 1$, $(q^\star)^2 \ne 1$, $(q^\star)^3 \ne 1$, and
$(q^\star)^1 \ne 1$ in `Equiv.Perm ℕ`. -/
theorem perturbedGreedyPerm_pow_four :
    perturbedGreedyPerm ^ 4 = 1 ∧ perturbedGreedyPerm ^ 2 ≠ 1 ∧
      perturbedGreedyPerm ^ 3 ≠ 1 ∧ perturbedGreedyPerm ^ 1 ≠ 1 := by
  obtain ⟨_, hq1, hq3, hq4, _⟩ := perturbedGreedySeq_four_cycle
  have hpow4 : perturbedGreedyPerm ^ 4 = 1 := by
    ext j
    simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply,
      perturbedGreedyPerm_apply, Equiv.Perm.one_apply]
    exact perturbedGreedySeq_iterate_four j
  have hpow2 : perturbedGreedyPerm ^ 2 ≠ 1 := by
    intro h
    have h1 := congrArg (fun p : Equiv.Perm ℕ ↦ p 1) h
    simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply,
      perturbedGreedyPerm_apply, Equiv.Perm.one_apply, hq1, hq3] at h1
    omega
  have hpow3 : perturbedGreedyPerm ^ 3 ≠ 1 := by
    intro h
    have h1 := congrArg (fun p : Equiv.Perm ℕ ↦ p 1) h
    simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply,
      perturbedGreedyPerm_apply, Equiv.Perm.one_apply, hq1, hq3, hq4] at h1
    omega
  have hpow1 : perturbedGreedyPerm ^ 1 ≠ 1 := by
    intro h
    have h1 := congrArg (fun p : Equiv.Perm ℕ ↦ p 1) h
    simp only [pow_one, perturbedGreedyPerm_apply, Equiv.Perm.one_apply, hq1] at h1
    omega
  exact ⟨hpow4, hpow2, hpow3, hpow1⟩

/-- The permutation `perturbedGreedyPerm` has exact group order $4$ in `Equiv.Perm ℕ`. -/
theorem orderOf_perturbedGreedyPerm : orderOf perturbedGreedyPerm = 4 := by
  obtain ⟨hp4, hp2, hp3, hp1⟩ := perturbedGreedyPerm_pow_four
  rw [orderOf_eq_iff (by omega : 0 < 4)]
  refine ⟨hp4, fun m hm4 hm0 ↦ ?_⟩
  interval_cases m
  · exact hp1
  · exact hp2
  · exact hp3

/-- Positive signed difference along $A^\star$:
$q^\star_{\mathrm{LWF}(i)} - \mathrm{LWF}(i) = i$ for all $i \ge 3$. -/
theorem perturbedGreedySeq_sub_lowerWythoffFib {i : ℕ} (hi : 3 ≤ i) :
    (perturbedGreedySeq (lowerWythoffFib i) : ℤ) - (lowerWythoffFib i : ℤ) = (i : ℤ) := by
  rw [perturbedGreedySeq_lowerWythoffFib hi, upperWythoffFib_eq_lowerWythoffFib_add hi]
  omega

/-- Negative signed difference along $B^\star$:
$q^\star_{\mathrm{UWF}(i)} - \mathrm{UWF}(i) = -i$ for all $i \ge 3$. -/
theorem perturbedGreedySeq_sub_upperWythoffFib {i : ℕ} (hi : 3 ≤ i) :
    (perturbedGreedySeq (upperWythoffFib i) : ℤ) - (upperWythoffFib i : ℤ) = -(i : ℤ) := by
  rw [perturbedGreedySeq_upperWythoffFib hi, upperWythoffFib_eq_lowerWythoffFib_add hi]
  omega

private lemma mem_Ici_three_of_five_le {j : ℕ} (hj : 5 ≤ j) :
    j ∈ lowerWythoffFib '' Set.Ici 3 ∪ upperWythoffFib '' Set.Ici 3 := by
  rw [lowerWythoffFibSet_partition_ge_five]
  exact hj

private lemma eq_of_perturbedGreedySeq_sub_self_eq {j : ℕ} {z : ℤ}
    (hz : (perturbedGreedySeq j : ℤ) - (j : ℤ) = z) :
    (z = 0 → j = 0) ∧ (z = 2 → j = 1) ∧ (z = -1 → j = 2) ∧
    (z = 1 → j = 3) ∧ (z = -2 → j = 4) ∧
    (∀ i : ℕ, 3 ≤ i → z = (i : ℤ) → j = lowerWythoffFib i) ∧
    (∀ i : ℕ, 3 ≤ i → z = -(i : ℤ) → j = upperWythoffFib i) := by
  obtain ⟨h0, h1, h3, h4, h2⟩ := perturbedGreedySeq_four_cycle
  by_cases hj5 : 5 ≤ j
  · rcases mem_Ici_three_of_five_le hj5 with ⟨r, hr3, rfl⟩ | ⟨r, hr3, rfl⟩
    · have hr3' : 3 ≤ r := hr3
      rw [perturbedGreedySeq_sub_lowerWythoffFib hr3'] at hz
      refine ⟨fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega,
        fun h ↦ by omega, fun i _ hi ↦ ?_, fun i hi3 hi ↦ by omega⟩
      rw [show r = i by omega]
    · have hr3' : 3 ≤ r := hr3
      rw [perturbedGreedySeq_sub_upperWythoffFib hr3'] at hz
      refine ⟨fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega,
        fun h ↦ by omega, fun i hi3 hi ↦ by omega, fun i _ hi ↦ ?_⟩
      rw [show r = i by omega]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hz0; interval_cases j <;> simp [h0, h1, h2, h3, h4] at hz <;> omega
    · intro hz0; interval_cases j <;> simp [h0, h1, h2, h3, h4] at hz <;> omega
    · intro hz0; interval_cases j <;> simp [h0, h1, h2, h3, h4] at hz <;> omega
    · intro hz0; interval_cases j <;> simp [h0, h1, h2, h3, h4] at hz <;> omega
    · intro hz0; interval_cases j <;> simp [h0, h1, h2, h3, h4] at hz <;> omega
    · intro i hi hz0; interval_cases j <;> simp [h0, h1, h2, h3, h4] at hz <;> omega
    · intro i hi hz0; interval_cases j <;> simp [h0, h1, h2, h3, h4] at hz <;> omega

/-- The sequence of signed differences $j \mapsto q^\star_j - j$ takes every integer value
at least and at most once ($\mathbb{N} \to \mathbb{Z}$ is bijective). -/
theorem perturbedGreedySeq_sub_self_bijective :
    Function.Bijective (fun j : ℕ ↦ (perturbedGreedySeq j : ℤ) - (j : ℤ)) := by
  obtain ⟨h0, h1, h3, h4, h2⟩ := perturbedGreedySeq_four_cycle
  constructor
  · intro j₁ j₂ heq
    dsimp only at heq
    set z : ℤ := (perturbedGreedySeq j₂ : ℤ) - (j₂ : ℤ)
    obtain ⟨c0, c2, cn1, c1, cn2, cpos, cneg⟩ := eq_of_perturbedGreedySeq_sub_self_eq heq
    obtain ⟨d0, d2, dn1, d1, dn2, dpos, dneg⟩ :=
      eq_of_perturbedGreedySeq_sub_self_eq (rfl : (perturbedGreedySeq j₂ : ℤ) - (j₂ : ℤ) = z)
    rcases le_or_gt 3 z with hz3 | hzlt3
    · obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ z)
      have hi3 : 3 ≤ i := by omega
      exact (cpos i hi3 hi).trans (dpos i hi3 hi).symm
    · rcases le_or_gt z (-3) with hzn3 | hzgt
      · obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -z)
        have hi3 : 3 ≤ i := by omega
        exact (cneg i hi3 (by omega)).trans (dneg i hi3 (by omega)).symm
      · have hz_small : z = -2 ∨ z = -1 ∨ z = 0 ∨ z = 1 ∨ z = 2 := by omega
        rcases hz_small with hzw | hzw | hzw | hzw | hzw
        · exact (cn2 hzw).trans (dn2 hzw).symm
        · exact (cn1 hzw).trans (dn1 hzw).symm
        · exact (c0 hzw).trans (d0 hzw).symm
        · exact (c1 hzw).trans (d1 hzw).symm
        · exact (c2 hzw).trans (d2 hzw).symm
  · intro z
    dsimp only
    rcases le_or_gt 3 z with hz3 | hzlt3
    · obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ z)
      have hi3 : 3 ≤ i := by omega
      refine ⟨lowerWythoffFib i, ?_⟩
      rw [perturbedGreedySeq_sub_lowerWythoffFib hi3, hi]
    · rcases le_or_gt z (-3) with hzn3 | hzgt
      · obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -z)
        have hi3 : 3 ≤ i := by omega
        refine ⟨upperWythoffFib i, ?_⟩
        rw [perturbedGreedySeq_sub_upperWythoffFib hi3]; omega
      · have hz_small : z = -2 ∨ z = -1 ∨ z = 0 ∨ z = 1 ∨ z = 2 := by omega
        rcases hz_small with rfl | rfl | rfl | rfl | rfl
        · exact ⟨4, by simp [h4]⟩
        · exact ⟨2, by simp [h2]⟩
        · exact ⟨0, by simp [h0]⟩
        · exact ⟨3, by simp [h3]⟩
        · exact ⟨1, by simp [h1]⟩

/-- Unique-occurrence corollary: every integer $z \in \mathbb{Z}$ appears at a unique index
$j \in \mathbb{N}$ as $q^\star_j - j = z$. -/
theorem existsUnique_perturbedGreedySeq_sub_self (z : ℤ) :
    ∃! j : ℕ, (perturbedGreedySeq j : ℤ) - (j : ℤ) = z :=
  perturbedGreedySeq_sub_self_bijective.existsUnique z

end PermutationAndDifferences

end Papers.arxiv_2607_00814
