module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibrahim Mian, Shayaan Siddique, "A
   Kernel-Checked Exclusion Certificate for Erdős Problem 647", arXiv:2608.17880 (v1),
   https://arxiv.org/abs/2608.17880. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2608_17880.Defs
public import «Papers».arxiv_2608_17880.SmallChainCertificate1
public import «Papers».arxiv_2608_17880.SmallChainCertificate2
public import «Papers».arxiv_2608_17880.SmallChainCertificate3
public import «Papers».arxiv_2608_17880.SmallChainCertificate4
public import «Papers».arxiv_2608_17880.CandidateCertificate2

/-!
# Main Exclusion Theorem for Erdős Problem 647 on (24, 10^9]

Combines the kernel-checked greedy witness chains covering `(24, 233375]` with the structural
modular sieve and kernel-checked smooth-factorization kill witnesses for all `1,378` surviving
Chinese Remainder Theorem candidates in `(233375, 10 ^ 9]` to prove Theorem 1.1 (`thm:main`)
under standard Lean axioms.

## Main declarations

- `no_erdos647_solution_in_Ioc_24_10_pow_9`: no `n` with `24 < n ≤ 10 ^ 9` satisfies
  `IsErdos647Solution n`.
- `no_erdos647_fin_sup_in_Ioc_24_10_pow_9`: exclusion stated directly on the `Fin n` supremum
  predicate `erdos647FinSup n ≤ n + 2` from `formal-conjectures`.
- `no_erdos647_range_sup_in_Ioc_24_10_pow_9`: exclusion stated on `(Finset.range n).sup`.
- `no_erdos647_divisors_in_Ioc_24_10_pow_9`: exclusion stated via `#m.divisors`.
- `exists_killWitness_in_Ioc_24_10_pow_9`: every `n ∈ (24, 10 ^ 9]` admits a kill witness
  `m < n` with `n + 3 ≤ m + σ 0 m`.
- `no_erdos647_solution_in_Ioc_24_10_pow_5`, `greedyChain_24_to_10_pow_5_length`: `10 ^ 5` rung
  via the `2,829`-witness greedy chain.
- `isErdos647Solution_Icc_2_10_pow_9_iff`, `isErdos647Solution_Icc_5_10_pow_9_iff`: exact
  classifications of inequality solutions in `[2, 10 ^ 9]` (`{2, 3, 4, 5, 6, 8, 10, 12, 24}`) and
  `[5, 10 ^ 9]`.
- `erdos647RangeSup_eq_add_two_le_10_pow_9_iff`, `erdos647FinSup_eq_add_two_le_10_pow_9_iff`:
  exact classification of equality solutions in `[0, 10 ^ 9]` as `{5, 8, 10, 12, 24}` (OEIS
  A087280).
- `dvd_2520_of_isErdos647Solution_of_gt_24`: Dutta's `2520 ∣ n` divisibility for all `n > 24`.

## Source correspondence

- `main.tex`, Theorem 1.1 (`\label{thm:main}`, lines 76–79) and
  Section 6 (`\label{sec:claims}`, lines 399–406): exclusion of all `24 < n ≤ 10 ^ 7`, `10 ^ 8`,
  and `10 ^ 9` under the three standard Lean axioms.
-/

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

namespace Papers.arxiv_2608_17880

public section

/-- **Theorem 1.1 (`thm:main`)**: No integer `n` with `24 < n ≤ 10 ^ 9` satisfies
`∀ m < n, m + σ 0 m ≤ n + 2`. -/
theorem no_erdos647_solution_in_Ioc_24_10_pow_9 {n : ℕ}
    (hgt : 24 < n) (hle : n ≤ 10 ^ 9) :
    ¬ IsErdos647Solution n := by
  by_cases h1 : n ≤ 40021
  · exact no_erdos647_solution_in_Ioc_24_40021 hgt h1
  by_cases h2 : n ≤ 100053
  · exact no_erdos647_solution_in_Ioc_40021_100053 (by omega) h2
  by_cases h3 : n ≤ 160021
  · exact no_erdos647_solution_in_Ioc_100053_160021 (by omega) h3
  by_cases h4 : n ≤ 233375
  · exact no_erdos647_solution_in_Ioc_160021_233375 (by omega) h4
  intro hsol
  rcases mod_filters_of_isErdos647Solution (by omega) hsol with
    ⟨h2520, h11, h13, h17, h19, h23⟩
  exact not_isErdos647Solution_of_crt_candidate (by omega) hle h2520 h11 h13 h17 h19 h23 hsol

/-- **Theorem 1.1 (`Fin n` supremum formulation)**: No `n` with `24 < n ≤ 10 ^ 9` satisfies
`((Finset.univ : Finset (Fin n)).sup fun m => (m : ℕ) + σ 0 m) ≤ n + 2`, matching the inner
predicate of the `formal-conjectures` statement of Erdős Problem 647. -/
theorem no_erdos647_fin_sup_in_Ioc_24_10_pow_9 {n : ℕ}
    (hgt : 24 < n) (hle : n ≤ 10 ^ 9) :
    ¬ (erdos647FinSup n ≤ n + 2) := by
  rw [← isErdos647Solution_iff_finSup_le]
  exact no_erdos647_solution_in_Ioc_24_10_pow_9 hgt hle

/-- **Theorem 1.1 (`Finset.range n` supremum formulation)**: No `n` with `24 < n ≤ 10 ^ 9`
satisfies `(Finset.range n).sup (fun m => m + σ 0 m) ≤ n + 2`. -/
theorem no_erdos647_range_sup_in_Ioc_24_10_pow_9 {n : ℕ}
    (hgt : 24 < n) (hle : n ≤ 10 ^ 9) :
    ¬ (erdos647RangeSup n ≤ n + 2) := by
  rw [← isErdos647Solution_iff_rangeSup_le]
  exact no_erdos647_solution_in_Ioc_24_10_pow_9 hgt hle

/-- **Theorem 1.1 (`Nat.divisors` formulation)**: No `n` with `24 < n ≤ 10 ^ 9` satisfies
`∀ m < n, m + #m.divisors ≤ n + 2`. -/
theorem no_erdos647_divisors_in_Ioc_24_10_pow_9 {n : ℕ}
    (hgt : 24 < n) (hle : n ≤ 10 ^ 9) :
    ¬ (∀ m < n, m + #m.divisors ≤ n + 2) := by
  rw [← isErdos647Solution_iff_divisors_le]
  exact no_erdos647_solution_in_Ioc_24_10_pow_9 hgt hle

/-- Every integer `n` with `24 < n ≤ 10 ^ 9` admits a kill witness `m < n` satisfying
`n + 3 ≤ m + σ 0 m`. -/
theorem exists_killWitness_in_Ioc_24_10_pow_9 {n : ℕ}
    (hgt : 24 < n) (hle : n ≤ 10 ^ 9) :
    ∃ m, IsKillWitness m n :=
  (not_isErdos647Solution_iff_exists_killWitness n).mp
    (no_erdos647_solution_in_Ioc_24_10_pow_9 hgt hle)

/-- The `10 ^ 5` rung: no `n` with `24 < n ≤ 10 ^ 5` satisfies `IsErdos647Solution n`
(verified directly by the `2,829`-witness greedy chain in `SmallChainCertificate1` and
`SmallChainCertificate2`, `main.tex:229`). -/
theorem no_erdos647_solution_in_Ioc_24_10_pow_5 {n : ℕ}
    (hgt : 24 < n) (hle : n ≤ 10 ^ 5) :
    ¬ IsErdos647Solution n := by
  by_cases h1 : n ≤ 40021
  · exact no_erdos647_solution_in_Ioc_24_40021 hgt h1
  · exact no_erdos647_solution_in_Ioc_40021_100053 (by omega) (by omega)

/-- The greedy witness chain covering `(24, 10 ^ 5]` across `SmallChainCertificate1` and
`SmallChainCertificate2` has total length `2,829` (matching `main.tex:229`). -/
theorem greedyChain_24_to_10_pow_5_length :
    (greedyChain24To40021Seg1.length + greedyChain24To40021Seg2.length +
      greedyChain24To40021Seg3.length + greedyChain24To40021Seg4.length +
      greedyChain24To40021Seg5.length + greedyChain24To40021Seg6.length) +
    (greedyChain40021To100053Seg1.length + greedyChain40021To100053Seg2.length +
      greedyChain40021To100053Seg3.length + greedyChain40021To100053Seg4.length) = 2829 := by
  rw [greedyChain24To40021_length, greedyChain40021To100053_length]

/-- The `10 ^ 7` rung: no `n` with `24 < n ≤ 10 ^ 7` satisfies `IsErdos647Solution n`. -/
theorem no_erdos647_solution_in_Ioc_24_10_pow_7 {n : ℕ}
    (hgt : 24 < n) (hle : n ≤ 10 ^ 7) :
    ¬ IsErdos647Solution n :=
  no_erdos647_solution_in_Ioc_24_10_pow_9 hgt (by omega)

/-- The `10 ^ 8` rung: no `n` with `24 < n ≤ 10 ^ 8` satisfies `IsErdos647Solution n`. -/
theorem no_erdos647_solution_in_Ioc_24_10_pow_8 {n : ℕ}
    (hgt : 24 < n) (hle : n ≤ 10 ^ 8) :
    ¬ IsErdos647Solution n :=
  no_erdos647_solution_in_Ioc_24_10_pow_9 hgt (by omega)

/-- Complete classification of solutions to the Problem 647 inequality in `[2, 10 ^ 9]`:
`IsErdos647Solution n` holds if and only if `n ∈ {2, 3, 4, 5, 6, 8, 10, 12, 24}`
(matching Section 5, `main.tex:327-328`). -/
theorem isErdos647Solution_Icc_2_10_pow_9_iff {n : ℕ}
    (hlo : 2 ≤ n) (hhi : n ≤ 10 ^ 9) :
    IsErdos647Solution n ↔ n ∈ ({2, 3, 4, 5, 6, 8, 10, 12, 24} : List ℕ) := by
  by_cases h24 : n ≤ 24
  · exact isErdos647Solution_Icc_2_24_iff n hlo h24
  · constructor
    · intro hsol
      exact absurd hsol (no_erdos647_solution_in_Ioc_24_10_pow_9 (by omega) hhi)
    · intro hmem
      have hle24 : ∀ k ∈ ({2, 3, 4, 5, 6, 8, 10, 12, 24} : List ℕ), k ≤ 24 := by decide
      exact absurd (hle24 n hmem) h24

/-- Complete classification of solutions to the Problem 647 inequality in `[5, 10 ^ 9]`:
`IsErdos647Solution n` holds if and only if `n ∈ {5, 6, 8, 10, 12, 24}`. -/
theorem isErdos647Solution_Icc_5_10_pow_9_iff {n : ℕ}
    (hlo : 5 ≤ n) (hhi : n ≤ 10 ^ 9) :
    IsErdos647Solution n ↔ n ∈ ({5, 6, 8, 10, 12, 24} : List ℕ) := by
  by_cases h24 : n ≤ 24
  · exact isErdos647Solution_Icc_5_24_iff n hlo h24
  · constructor
    · intro hsol
      exact absurd hsol (no_erdos647_solution_in_Ioc_24_10_pow_9 (by omega) hhi)
    · intro hmem
      have hle24 : ∀ k ∈ ({5, 6, 8, 10, 12, 24} : List ℕ), k ≤ 24 := by decide
      exact absurd (hle24 n hmem) h24

/-- Complete classification of solutions to the associated equality `erdos647RangeSup n = n + 2`
for `n ≤ 10 ^ 9`: exactly `{5, 8, 10, 12, 24}` (OEIS A087280, `main.tex:66-67`). -/
theorem erdos647RangeSup_eq_add_two_le_10_pow_9_iff {n : ℕ} (hhi : n ≤ 10 ^ 9) :
    erdos647RangeSup n = n + 2 ↔ n ∈ ({5, 8, 10, 12, 24} : List ℕ) := by
  by_cases h24 : n ≤ 24
  · exact erdos647RangeSup_eq_add_two_le_24_iff n h24
  · constructor
    · intro heq
      have hsol : IsErdos647Solution n :=
        (isErdos647Solution_iff_rangeSup_le n).mpr (le_of_eq heq)
      exact absurd hsol (no_erdos647_solution_in_Ioc_24_10_pow_9 (by omega) hhi)
    · intro hmem
      have hle24 : ∀ k ∈ ({5, 8, 10, 12, 24} : List ℕ), k ≤ 24 := by decide
      exact absurd (hle24 n hmem) h24

/-- Complete classification of solutions to `erdos647FinSup n = n + 2` for `n ≤ 10 ^ 9`:
exactly `{5, 8, 10, 12, 24}` (OEIS A087280). -/
theorem erdos647FinSup_eq_add_two_le_10_pow_9_iff {n : ℕ} (hhi : n ≤ 10 ^ 9) :
    erdos647FinSup n = n + 2 ↔ n ∈ ({5, 8, 10, 12, 24} : List ℕ) := by
  rw [finSup_eq_rangeSup]
  exact erdos647RangeSup_eq_add_two_le_10_pow_9_iff hhi

/-- Dutta's divisibility theorem extended down to all `n > 24` (in particular all `n > 84`,
`main.tex:154-155`): every solution `n > 24` to Erdős Problem 647 is divisible by `2520`. -/
theorem dvd_2520_of_isErdos647Solution_of_gt_24 {n : ℕ} (hn : 24 < n)
    (h : IsErdos647Solution n) : 2520 ∣ n := by
  by_cases hle : n ≤ 40021
  · exact absurd h (no_erdos647_solution_in_Ioc_24_40021 hn hle)
  · exact dvd_2520_of_isErdos647Solution (by omega) h

end

end Papers.arxiv_2608_17880
