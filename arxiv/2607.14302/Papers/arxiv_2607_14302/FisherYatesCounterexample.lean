module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingqi Zhang, "Exact Online Rank Recycling
   in Floyd's Uniform Subset Sampler", arXiv:2607.14302, https://arxiv.org/abs/2607.14302.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yingqi Zhang,
"Exact Online Rank Recycling in Floyd's Uniform Subset Sampler",
arXiv:2607.14302 (v1), https://arxiv.org/abs/2607.14302.
Original paper copyright (c) 2026 Yingqi Zhang, licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2607.14302/README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Probability.UniformOn
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Partial Fisher--Yates Online Rank-Recycling Counterexample

This module formalizes the finite counterexample from Section 3 (Table 1) and Appendix A of
Yingqi Zhang, *"Exact Online Rank Recycling in Floyd's Uniform Subset Sampler"*
(`arXiv:2607.14302v1`).

While a completed $k$-step partial Fisher--Yates shuffle factors globally into an unordered
$k$-subset and one of $k!$ internal orders, immediately recycling the zero-based insertion rank
$d_i$ of the newly selected element among the first $i + 1$ selected elements during round $i$
biases subsequent draws because $d_i$ is correlated with the ordering of the unselected array
suffix. For $n = 6$, $k = 3$, and initial uniform modulus $M_0 = 120$, the three range splits
by $6, 5, 4$ are exact (with successive pre-split moduli $120, 20, 8$ and final modulus $6$),
yet the 120 equiprobable initial states produce four 3-subsets with multiplicity 8, four
3-subsets with multiplicity 4, and twelve 3-subsets with the uniform multiplicity 6.

## Main declarations

* `Papers.arxiv_2607_14302.swapList`: swap elements at indices `i` and `j` of a `List ℕ`.
* `Papers.arxiv_2607_14302.prefixInsertionRank`: zero-based rank of `a[i]` among the prefix
  `a[0..i]`.
* `Papers.arxiv_2607_14302.badFisherYatesStep`: single round of partial Fisher--Yates with
  immediate online insertion-rank recycling.
* `Papers.arxiv_2607_14302.badFisherYatesRun`: $k$-round execution of partial Fisher--Yates
  with online insertion-rank recycling starting from `([0, ..., n - 1], z₀, M₀)`.
* `Papers.arxiv_2607_14302.badFisherYatesSubset`: the $k$-element subset produced by taking the
  first $k$ array entries after `badFisherYatesRun`.
* `Papers.arxiv_2607_14302.badFisherYatesMultiplicity`: output multiplicity of a subset `S`
  over the 120 initial states `z ∈ [120]` for $n = 6, k = 3, M_0 = 120$.
* `Papers.arxiv_2607_14302.badFisherYatesRun_modulus_three`,
  `Papers.arxiv_2607_14302.badFisherYatesRun_state_lt_six`,
  `Papers.arxiv_2607_14302.badFisherYates_moduli_dvd`,
  `Papers.arxiv_2607_14302.badFisherYatesSubset_mem_powersetCard`: exact modulus divisibility,
  residual state bounds, and 3-subset validity for $n = 6, k = 3, M_0 = 120$.
* `Papers.arxiv_2607_14302.multEightSubsets`, `Papers.arxiv_2607_14302.multFourSubsets`: the
  families of 3-subsets of `[6]` occurring with multiplicity 8 and 4 respectively.
* `Papers.arxiv_2607_14302.badFisherYatesMultiplicity_eq_eight_iff`,
  `Papers.arxiv_2607_14302.badFisherYatesMultiplicity_eq_four_iff`,
  `Papers.arxiv_2607_14302.badFisherYatesMultiplicity_eq_six_iff`: complete multiplicity
  classification over all 20 subsets in `(Finset.range 6).powersetCard 3`.
* `Papers.arxiv_2607_14302.card_badFisherYates_multiplicity_four`,
  `Papers.arxiv_2607_14302.card_badFisherYates_multiplicity_six`,
  `Papers.arxiv_2607_14302.card_badFisherYates_multiplicity_eight`,
  `Papers.arxiv_2607_14302.sum_badFisherYatesMultiplicity`: Table 1 subset counts and total
  multiplicity sum.
* `Papers.arxiv_2607_14302.badFisherYates_not_uniform`: combinatorial non-uniformity of partial
  Fisher--Yates with immediate online insertion-rank recycling.
* `Papers.arxiv_2607_14302.uniformOn_badFisherYatesSubset_eq`,
  `Papers.arxiv_2607_14302.uniformOn_badFisherYatesSubset_zero_three_four`,
  `Papers.arxiv_2607_14302.uniformOn_badFisherYatesSubset_zero_two_three`,
  `Papers.arxiv_2607_14302.uniformOn_badFisherYatesSubset_not_uniform`: measure-theoretic law
  under `ProbabilityTheory.uniformOn (Finset.range 120 : Set ℕ)` showing exact probabilities
  `8 / 120 = 1 / 15 ≠ 1 / 20` and `4 / 120 = 1 / 30 ≠ 1 / 20`.

## Source correspondence

* Section 3 (`\label{sec:failed-fy}`), Table 1 (`\label{tab:bad-fy}`):
  `badFisherYatesRun_modulus_one`, `badFisherYatesRun_modulus_two`,
  `badFisherYatesRun_modulus_three`, `badFisherYatesRun_state_lt_six`,
  `badFisherYates_moduli_dvd`, `badFisherYatesSubset_mem_powersetCard`,
  `card_badFisherYates_multiplicity_four`, `card_badFisherYates_multiplicity_six`,
  `card_badFisherYates_multiplicity_eight`, `sum_badFisherYatesMultiplicity`,
  `badFisherYates_not_uniform`, `uniformOn_badFisherYatesSubset_eq`,
  `uniformOn_badFisherYatesSubset_zero_three_four`,
  `uniformOn_badFisherYatesSubset_zero_two_three`,
  `uniformOn_badFisherYatesSubset_not_uniform`.
* Appendix A (`\label{app:counterexample}`):
  `swapList`, `prefixInsertionRank`, `badFisherYatesStep`, `badFisherYatesRun`,
  `badFisherYatesSubset`, `badFisherYatesMultiplicity`, `multEightSubsets`, `multFourSubsets`,
  `badFisherYatesMultiplicity_eq_eight_of_mem`, `badFisherYatesMultiplicity_eq_four_of_mem`,
  `badFisherYatesMultiplicity_eq_eight_iff`, `badFisherYatesMultiplicity_eq_four_iff`,
  `badFisherYatesMultiplicity_eq_six_iff`.
-/

public section

namespace Papers.arxiv_2607_14302

/-! ### Partial Fisher--Yates with online insertion-rank recycling -/

/-- Swap the entries at positions `i` and `j` of a list `a : List ℕ` (defaulting out-of-bounds
accesses to `0`). -/
def swapList (a : List ℕ) (i j : ℕ) : List ℕ :=
  (a.set i (a.getD j 0)).set j (a.getD i 0)

/-- Definitional expansion of `swapList`. -/
theorem swapList_def (a : List ℕ) (i j : ℕ) :
    swapList a i j = (a.set i (a.getD j 0)).set j (a.getD i 0) := by rfl

/-- The zero-based insertion rank of `a[i]` among the first `i + 1` entries `a[0], ..., a[i]`,
defined as the number of elements in `a.take (i + 1)` strictly less than `a.getD i 0`. -/
def prefixInsertionRank (a : List ℕ) (i : ℕ) : ℕ :=
  ((a.take (i + 1)).filter (· < a.getD i 0)).length

/-- Definitional expansion of `prefixInsertionRank`. -/
theorem prefixInsertionRank_def (a : List ℕ) (i : ℕ) :
    prefixInsertionRank a i = ((a.take (i + 1)).filter (· < a.getD i 0)).length := by rfl

/-- One round `i` of the modified partial Fisher--Yates procedure on population size `n` with
immediate online insertion-rank recycling:
1. split `(Z, M)` by `n - i` into `x = Z % (n - i)` and `(Z', M') = (Z / (n - i), M / (n - i))`;
2. swap array positions `i` and `i + x`;
3. compute the zero-based rank `d` of the newly placed element `a'[i]` in `{a'[0], ..., a'[i]}`;
4. merge `(d, i + 1)` back into the state pool to obtain `((i + 1) * Z' + d, (i + 1) * M')`. -/
def badFisherYatesStep (n i : ℕ) (st : List ℕ × ℕ × ℕ) : List ℕ × ℕ × ℕ :=
  let (a, Z, M) := st
  let x := Z % (n - i)
  let Z' := Z / (n - i)
  let M' := M / (n - i)
  let a' := swapList a i (i + x)
  let d := prefixInsertionRank a' i
  (a', (i + 1) * Z' + d, (i + 1) * M')

/-- Definitional expansion of `badFisherYatesStep`. -/
theorem badFisherYatesStep_def (n i : ℕ) (st : List ℕ × ℕ × ℕ) :
    badFisherYatesStep n i st =
      let (a, Z, M) := st
      let x := Z % (n - i)
      let Z' := Z / (n - i)
      let M' := M / (n - i)
      let a' := swapList a i (i + x)
      let d := prefixInsertionRank a' i
      (a', (i + 1) * Z' + d, (i + 1) * M') := by rfl

/-- Run `k` rounds `i = 0, ..., k - 1` of partial Fisher--Yates with online insertion-rank
recycling starting from the identity array `List.range n` and initial state `(z₀, M₀)`. -/
def badFisherYatesRun (n k z₀ M₀ : ℕ) : List ℕ × ℕ × ℕ :=
  (List.range k).foldl (fun st i ↦ badFisherYatesStep n i st) (List.range n, z₀, M₀)

/-- Definitional expansion of `badFisherYatesRun`. -/
theorem badFisherYatesRun_def (n k z₀ M₀ : ℕ) :
    badFisherYatesRun n k z₀ M₀ =
      (List.range k).foldl (fun st i ↦ badFisherYatesStep n i st) (List.range n, z₀, M₀) := by rfl

/-- The unordered subset of selected elements returned after `k` rounds of partial Fisher--Yates
with online insertion-rank recycling, obtained by converting the first `k` entries of the final
array to a `Finset ℕ`. -/
def badFisherYatesSubset (n k z₀ M₀ : ℕ) : Finset ℕ :=
  ((badFisherYatesRun n k z₀ M₀).1.take k).toFinset

/-- Definitional expansion of `badFisherYatesSubset`. -/
theorem badFisherYatesSubset_def (n k z₀ M₀ : ℕ) :
    badFisherYatesSubset n k z₀ M₀ =
      ((badFisherYatesRun n k z₀ M₀).1.take k).toFinset := by rfl

/-- Output multiplicity of a subset `S : Finset ℕ` in the `n = 6, k = 3, M₀ = 120` counterexample,
counting the number of initial states `z ∈ Finset.range 120` for which
`badFisherYatesSubset 6 3 z 120 = S`. -/
def badFisherYatesMultiplicity (S : Finset ℕ) : ℕ :=
  ((Finset.range 120).filter (fun z ↦ badFisherYatesSubset 6 3 z 120 = S)).card

/-- Definitional expansion of `badFisherYatesMultiplicity`. -/
theorem badFisherYatesMultiplicity_def (S : Finset ℕ) :
    badFisherYatesMultiplicity S =
      ((Finset.range 120).filter (fun z ↦ badFisherYatesSubset 6 3 z 120 = S)).card := by rfl

/-! ### Exact divisibility and output validity for $n = 6, k = 3, M_0 = 120$ -/

/-- After round 1 ($i = 0$) of the $n = 6, M_0 = 120$ run, the updated modulus is $20$. -/
@[simp, grind =]
theorem badFisherYatesRun_modulus_one (z : ℕ) :
    (badFisherYatesRun 6 1 z 120).2.2 = 20 := by rfl

/-- After round 2 ($i = 1$) of the $n = 6, M_0 = 120$ run, the updated modulus is $8$. -/
@[simp, grind =]
theorem badFisherYatesRun_modulus_two (z : ℕ) :
    (badFisherYatesRun 6 2 z 120).2.2 = 8 := by rfl

/-- After all 3 rounds of the $n = 6, k = 3, M_0 = 120$ run, the final residual modulus is $6$
for every initial state $z < 120$. -/
theorem badFisherYatesRun_modulus_three :
    ∀ z < 120, (badFisherYatesRun 6 3 z 120).2.2 = 6 := by
  intro z _
  rfl

/-- In the $n = 6, k = 3, M_0 = 120$ counterexample, the three successive pre-split moduli
$120$, `(badFisherYatesRun 6 1 z 120).2.2 = 20`, and `(badFisherYatesRun 6 2 z 120).2.2 = 8` are
exactly divisible by the draw ranges $6, 5, 4$ respectively. -/
theorem badFisherYates_moduli_dvd (z : ℕ) :
    (6 ∣ 120) ∧
      (5 ∣ (badFisherYatesRun 6 1 z 120).2.2) ∧
      (4 ∣ (badFisherYatesRun 6 2 z 120).2.2) := by
  rw [badFisherYatesRun_modulus_one, badFisherYatesRun_modulus_two]
  decide

/-- After all 3 rounds of the $n = 6, k = 3, M_0 = 120$ run, the final residual state value lies
in $[6]$ for every initial state $z < 120$. -/
theorem badFisherYatesRun_state_lt_six :
    ∀ z < 120, (badFisherYatesRun 6 3 z 120).2.1 < 6 := by
  decide

private lemma badFisherYatesRun_take_three_valid :
    ∀ z < 120,
      ((badFisherYatesRun 6 3 z 120).1.take 3).length = 3 ∧
        ((badFisherYatesRun 6 3 z 120).1.take 3).Nodup ∧
        ∀ x ∈ (badFisherYatesRun 6 3 z 120).1.take 3, x < 6 := by
  decide

/-- For every initial state $z \in \mathrm{range}(120)$, the output `badFisherYatesSubset 6 3 z 120`
is a valid $3$-element subset of $[6]$. -/
theorem badFisherYatesSubset_mem_powersetCard :
    ∀ z ∈ Finset.range 120,
      badFisherYatesSubset 6 3 z 120 ∈ (Finset.range 6).powersetCard 3 := by
  intro z hz
  obtain ⟨hlen, hnodup, hlt⟩ := badFisherYatesRun_take_three_valid z (Finset.mem_range.mp hz)
  rw [Finset.mem_powersetCard, badFisherYatesSubset_def]
  refine ⟨fun x hx ↦ Finset.mem_range.mpr (hlt x (List.mem_toFinset.mp hx)), ?_⟩
  rw [List.toFinset_card_of_nodup hnodup, hlen]

/-! ### Exact multiplicity distribution (Table 1 and Appendix A) -/

/-- The four 3-subsets of $[6]$ that occur with multiplicity 8 under partial Fisher--Yates with
immediate online insertion-rank recycling (Appendix A). -/
def multEightSubsets : Finset (Finset ℕ) :=
  {{0, 3, 4}, {1, 2, 3}, {1, 2, 5}, {1, 4, 5}}

/-- Definitional expansion of `multEightSubsets`. -/
theorem multEightSubsets_def :
    multEightSubsets = ({{0, 3, 4}, {1, 2, 3}, {1, 2, 5}, {1, 4, 5}} : Finset (Finset ℕ)) := by
  rfl

/-- The four 3-subsets of $[6]$ that occur with multiplicity 4 under partial Fisher--Yates with
immediate online insertion-rank recycling (Appendix A). -/
def multFourSubsets : Finset (Finset ℕ) :=
  {{0, 2, 3}, {0, 2, 5}, {0, 4, 5}, {1, 3, 4}}

/-- Definitional expansion of `multFourSubsets`. -/
theorem multFourSubsets_def :
    multFourSubsets = ({{0, 2, 3}, {0, 2, 5}, {0, 4, 5}, {1, 3, 4}} : Finset (Finset ℕ)) := by
  rfl

private lemma badFisherYatesMultiplicity_eq_ite :
    ∀ S ∈ (Finset.range 6).powersetCard 3,
      badFisherYatesMultiplicity S =
        if S ∈ multEightSubsets then 8 else if S ∈ multFourSubsets then 4 else 6 := by
  decide

private lemma multEightSubsets_subset_powersetCard :
    multEightSubsets ⊆ (Finset.range 6).powersetCard 3 := by
  decide

private lemma multFourSubsets_subset_powersetCard :
    multFourSubsets ⊆ (Finset.range 6).powersetCard 3 := by
  decide

private lemma disjoint_multEightSubsets_multFourSubsets :
    Disjoint multEightSubsets multFourSubsets := by
  decide

/-- Every subset in `multEightSubsets` occurs with multiplicity 8 across the 120 equiprobable
initial states. -/
theorem badFisherYatesMultiplicity_eq_eight_of_mem {S : Finset ℕ} (hS : S ∈ multEightSubsets) :
    badFisherYatesMultiplicity S = 8 := by
  rw [badFisherYatesMultiplicity_eq_ite S (multEightSubsets_subset_powersetCard hS)]
  simp only [hS, ↓reduceIte]

/-- Every subset in `multFourSubsets` occurs with multiplicity 4 across the 120 equiprobable
initial states. -/
theorem badFisherYatesMultiplicity_eq_four_of_mem {S : Finset ℕ} (hS : S ∈ multFourSubsets) :
    badFisherYatesMultiplicity S = 4 := by
  have hnot8 : S ∉ multEightSubsets :=
    Finset.disjoint_right.mp disjoint_multEightSubsets_multFourSubsets hS
  rw [badFisherYatesMultiplicity_eq_ite S (multFourSubsets_subset_powersetCard hS)]
  simp only [hnot8, ↓reduceIte, hS]

/-- Among all 20 subsets in `(Finset.range 6).powersetCard 3`, a subset has multiplicity 8 if and
only if it belongs to `multEightSubsets`. -/
theorem badFisherYatesMultiplicity_eq_eight_iff {S : Finset ℕ}
    (hS : S ∈ (Finset.range 6).powersetCard 3) :
    badFisherYatesMultiplicity S = 8 ↔ S ∈ multEightSubsets := by
  rw [badFisherYatesMultiplicity_eq_ite S hS]
  by_cases h8 : S ∈ multEightSubsets <;> by_cases h4 : S ∈ multFourSubsets <;>
    simp only [h8, h4, ↓reduceIte, Nat.reduceEqDiff]

/-- Among all 20 subsets in `(Finset.range 6).powersetCard 3`, a subset has multiplicity 4 if and
only if it belongs to `multFourSubsets`. -/
theorem badFisherYatesMultiplicity_eq_four_iff {S : Finset ℕ}
    (hS : S ∈ (Finset.range 6).powersetCard 3) :
    badFisherYatesMultiplicity S = 4 ↔ S ∈ multFourSubsets := by
  rw [badFisherYatesMultiplicity_eq_ite S hS]
  by_cases h8 : S ∈ multEightSubsets
  · have hnot4 : S ∉ multFourSubsets :=
      Finset.disjoint_left.mp disjoint_multEightSubsets_multFourSubsets h8
    simp only [h8, ↓reduceIte, Nat.reduceEqDiff, hnot4]
  · by_cases h4 : S ∈ multFourSubsets <;>
      simp only [h8, h4, ↓reduceIte, Nat.reduceEqDiff]

/-- Among all 20 subsets in `(Finset.range 6).powersetCard 3`, a subset has the uniform
multiplicity 6 if and only if it belongs neither to `multEightSubsets` nor to `multFourSubsets`. -/
theorem badFisherYatesMultiplicity_eq_six_iff {S : Finset ℕ}
    (hS : S ∈ (Finset.range 6).powersetCard 3) :
    badFisherYatesMultiplicity S = 6 ↔ S ∉ multEightSubsets ∧ S ∉ multFourSubsets := by
  rw [badFisherYatesMultiplicity_eq_ite S hS]
  by_cases h8 : S ∈ multEightSubsets <;> by_cases h4 : S ∈ multFourSubsets <;>
    simp only [h8, h4, ↓reduceIte, Nat.reduceEqDiff, not_true_eq_false, not_false_eq_true,
      and_self, and_false, false_and]

/-- Table 1 row 1: exactly 4 of the 20 subsets of size 3 in $[6]$ occur with multiplicity 4. -/
theorem card_badFisherYates_multiplicity_four :
    (((Finset.range 6).powersetCard 3).filter
      (fun S ↦ badFisherYatesMultiplicity S = 4)).card = 4 := by
  have hfilter :
      ((Finset.range 6).powersetCard 3).filter (fun S ↦ badFisherYatesMultiplicity S = 4) =
        ((Finset.range 6).powersetCard 3).filter (fun S ↦ S ∈ multFourSubsets) :=
    Finset.filter_congr fun _ hS ↦ badFisherYatesMultiplicity_eq_four_iff hS
  rw [hfilter]
  decide

/-- Table 1 row 2: exactly 12 of the 20 subsets of size 3 in $[6]$ occur with multiplicity 6. -/
theorem card_badFisherYates_multiplicity_six :
    (((Finset.range 6).powersetCard 3).filter
      (fun S ↦ badFisherYatesMultiplicity S = 6)).card = 12 := by
  have hfilter :
      ((Finset.range 6).powersetCard 3).filter (fun S ↦ badFisherYatesMultiplicity S = 6) =
        ((Finset.range 6).powersetCard 3).filter
          (fun S ↦ S ∉ multEightSubsets ∧ S ∉ multFourSubsets) :=
    Finset.filter_congr fun _ hS ↦ badFisherYatesMultiplicity_eq_six_iff hS
  rw [hfilter]
  decide

/-- Table 1 row 3: exactly 4 of the 20 subsets of size 3 in $[6]$ occur with multiplicity 8. -/
theorem card_badFisherYates_multiplicity_eight :
    (((Finset.range 6).powersetCard 3).filter
      (fun S ↦ badFisherYatesMultiplicity S = 8)).card = 4 := by
  have hfilter :
      ((Finset.range 6).powersetCard 3).filter (fun S ↦ badFisherYatesMultiplicity S = 8) =
        ((Finset.range 6).powersetCard 3).filter (fun S ↦ S ∈ multEightSubsets) :=
    Finset.filter_congr fun _ hS ↦ badFisherYatesMultiplicity_eq_eight_iff hS
  rw [hfilter]
  decide

/-- The sum of output multiplicities over all 20 subsets in `(Finset.range 6).powersetCard 3`
equals the total number of initial states $120$. -/
theorem sum_badFisherYatesMultiplicity :
    ∑ S ∈ (Finset.range 6).powersetCard 3, badFisherYatesMultiplicity S = 120 := by
  have hsum :
      ∑ S ∈ (Finset.range 6).powersetCard 3, badFisherYatesMultiplicity S =
        ∑ S ∈ (Finset.range 6).powersetCard 3,
          (if S ∈ multEightSubsets then 8 else if S ∈ multFourSubsets then 4 else 6) :=
    Finset.sum_congr rfl badFisherYatesMultiplicity_eq_ite
  rw [hsum]
  decide

/-- Immediate online insertion-rank recycling in partial Fisher--Yates fails to produce a uniform
distribution over 3-subsets of $[6]$: not every 3-subset occurs with the uniform multiplicity 6. -/
theorem badFisherYates_not_uniform :
    ¬ ∀ S ∈ (Finset.range 6).powersetCard 3, badFisherYatesMultiplicity S = 6 := by
  intro h
  have hmem : ({0, 3, 4} : Finset ℕ) ∈ multEightSubsets := by decide
  have h6 := h {0, 3, 4} (multEightSubsets_subset_powersetCard hmem)
  have h8 := badFisherYatesMultiplicity_eq_eight_of_mem hmem
  omega

/-! ### Measure-theoretic non-uniformity under `uniformOn` -/

/-- Under `ProbabilityTheory.uniformOn (Finset.range 120 : Set ℕ)`, the probability that the
`n = 6, k = 3, M₀ = 120` partial Fisher--Yates run outputs `S` equals
`badFisherYatesMultiplicity S / 120`. -/
theorem uniformOn_badFisherYatesSubset_eq (S : Finset ℕ) :
    ProbabilityTheory.uniformOn (Finset.range 120 : Set ℕ)
        {z : ℕ | badFisherYatesSubset 6 3 z 120 = S} =
      (badFisherYatesMultiplicity S : ENNReal) / 120 := by
  let t : Finset ℕ := (Finset.range 120).filter (fun z ↦ badFisherYatesSubset 6 3 z 120 = S)
  have hset : (Finset.range 120 : Set ℕ) ∩ {z : ℕ | badFisherYatesSubset 6 3 z 120 = S} =
      (t : Set ℕ) := by
    ext z; simp only [Set.mem_inter_iff, Finset.mem_coe, Set.mem_ofPred_eq, Finset.mem_filter, t]
  rw [← ProbabilityTheory.uniformOn_inter_self (Finset.range 120).finite_toSet, hset,
    ProbabilityTheory.uniformOn_apply_finset, Finset.inter_eq_right.mpr (Finset.filter_subset _ _),
    Finset.card_range, badFisherYatesMultiplicity_def]
  rfl

private lemma ennreal_natDiv_eq_iff {a b c d : ℕ} (hb : b ≠ 0) (hd : d ≠ 0) :
    (a : ENNReal) / (b : ENNReal) = (c : ENNReal) / (d : ENNReal) ↔ d * a = b * c := by
  rw [ENNReal.div_eq_div_iff (Nat.cast_ne_zero.mpr hd) (ENNReal.natCast_ne_top d)
    (Nat.cast_ne_zero.mpr hb) (ENNReal.natCast_ne_top b)]
  exact_mod_cast Iff.rfl

/-- Under `ProbabilityTheory.uniformOn (Finset.range 120 : Set ℕ)`, the subset `{0, 3, 4}` is
returned with probability `8 / 120 = 1 / 15`, which differs from `1 / Nat.choose 6 3 = 1 / 20`. -/
theorem uniformOn_badFisherYatesSubset_zero_three_four :
    ProbabilityTheory.uniformOn (Finset.range 120 : Set ℕ)
        {z : ℕ | badFisherYatesSubset 6 3 z 120 = {0, 3, 4}} = 1 / 15 ∧
      ProbabilityTheory.uniformOn (Finset.range 120 : Set ℕ)
        {z : ℕ | badFisherYatesSubset 6 3 z 120 = {0, 3, 4}} ≠
        1 / (Nat.choose 6 3 : ENNReal) := by
  have hprob : ProbabilityTheory.uniformOn (Finset.range 120 : Set ℕ)
      {z : ℕ | badFisherYatesSubset 6 3 z 120 = {0, 3, 4}} = 1 / 15 := by
    rw [uniformOn_badFisherYatesSubset_eq, badFisherYatesMultiplicity_eq_eight_of_mem (by decide)]
    exact_mod_cast (ennreal_natDiv_eq_iff (a := 8) (b := 120) (c := 1) (d := 15)
      (by decide) (by decide)).mpr (by decide)
  exact ⟨hprob, fun h ↦ (by decide : Nat.choose 6 3 * 1 ≠ 15 * 1)
    ((ennreal_natDiv_eq_iff (a := 1) (b := 15) (c := 1) (d := Nat.choose 6 3)
      (by decide) (by decide)).mp (by simpa using hprob.symm.trans h))⟩

/-- Under `ProbabilityTheory.uniformOn (Finset.range 120 : Set ℕ)`, the subset `{0, 2, 3}` is
returned with probability `4 / 120 = 1 / 30`, which differs from `1 / Nat.choose 6 3 = 1 / 20`. -/
theorem uniformOn_badFisherYatesSubset_zero_two_three :
    ProbabilityTheory.uniformOn (Finset.range 120 : Set ℕ)
        {z : ℕ | badFisherYatesSubset 6 3 z 120 = {0, 2, 3}} = 1 / 30 ∧
      ProbabilityTheory.uniformOn (Finset.range 120 : Set ℕ)
        {z : ℕ | badFisherYatesSubset 6 3 z 120 = {0, 2, 3}} ≠
        1 / (Nat.choose 6 3 : ENNReal) := by
  have hprob : ProbabilityTheory.uniformOn (Finset.range 120 : Set ℕ)
      {z : ℕ | badFisherYatesSubset 6 3 z 120 = {0, 2, 3}} = 1 / 30 := by
    rw [uniformOn_badFisherYatesSubset_eq, badFisherYatesMultiplicity_eq_four_of_mem (by decide)]
    exact_mod_cast (ennreal_natDiv_eq_iff (a := 4) (b := 120) (c := 1) (d := 30)
      (by decide) (by decide)).mpr (by decide)
  exact ⟨hprob, fun h ↦ (by decide : Nat.choose 6 3 * 1 ≠ 30 * 1)
    ((ennreal_natDiv_eq_iff (a := 1) (b := 30) (c := 1) (d := Nat.choose 6 3)
      (by decide) (by decide)).mp (by simpa using hprob.symm.trans h))⟩

/-- Measure-theoretic non-uniformity of partial Fisher--Yates with immediate online insertion-rank
recycling: under `ProbabilityTheory.uniformOn (Finset.range 120 : Set ℕ)`, the output law over
`(Finset.range 6).powersetCard 3` does not assign `1 / Nat.choose 6 3` to every 3-subset. -/
theorem uniformOn_badFisherYatesSubset_not_uniform :
    ¬ ∀ S ∈ (Finset.range 6).powersetCard 3,
        ProbabilityTheory.uniformOn (Finset.range 120 : Set ℕ)
          {z : ℕ | badFisherYatesSubset 6 3 z 120 = S} =
          1 / (Nat.choose 6 3 : ENNReal) :=
  fun h ↦ uniformOn_badFisherYatesSubset_zero_three_four.2 (h {0, 3, 4} (by decide))

end Papers.arxiv_2607_14302
