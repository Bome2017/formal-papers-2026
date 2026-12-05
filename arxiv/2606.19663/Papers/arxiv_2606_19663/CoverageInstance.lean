module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arjun Ramachandra, Karthik Natarajan,
   "Counterexample to a conjecture on the pairwise independent correlation gap using AI",
   arXiv:2606.19663, https://arxiv.org/abs/2606.19663v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
* Title: Counterexample to a conjecture on the pairwise independent correlation gap using AI
* Creators: Arjun Ramachandra, Karthik Natarajan
* Source: arXiv:2606.19663v1 (https://arxiv.org/abs/2606.19663v1)
* Copyright: Copyright (c) 2026 Arjun Ramachandra, Karthik Natarajan (retained)
* License: Creative Commons Attribution 4.0 International (CC BY 4.0,
  https://creativecommons.org/licenses/by/4.0/,
  legalcode https://creativecommons.org/licenses/by/4.0/legalcode)
* Disclaimer: Provided without warranties under Section 5 disclaimer of warranties of CC BY 4.0.
* Modifications: This file is an AI-generated Lean 4 formalization adapted from the source
  preprint; no endorsement by the original creators is implied.
-/

public import PaperLib.Optimization.Submodular.CorrelationGap.Basic

/-!
# Five-Element Coverage Instance and Concave Closure Evaluation

This module constructs the five-element unweighted coverage function and marginal probability
vector used to refute the $4/3$ upper-bound conjecture on the pairwise independent correlation gap,
proves its polymatroid rank structure and exact subset evaluations, certifies optimality of the
three-point primal set distribution attaining concave closure value $f^+(x) = 4$, and computes the
exact multilinear extension value $F(x) = 2817 / 1000$.

* **Feature universe and coverage family**: four-element feature type `Feature` ($\{A, B, C, D\}$)
  and five-element family `featureSet : Fin 5 → Finset Feature` (`0..4` indexing $\{1, \dots, 5\}$)
  with $E_1 = \{A, B\}$, $E_2 = \{A, B, C, D\}$, $E_3 = \{C, D\}$, $E_4 = \{A, C\}$, and
  $E_5 = \{B, D\}$.
* **Coverage set function**: natural union-cardinality `coverageCounterexampleCount` and real
  coverage function `coverageCounterexampleFn`, polymatroid rank structure
  (`IsPolymatroidFn coverageCounterexampleFn`), global bound $f(S) \le 4$, full-coverage subset
  characterization, and exact values on singletons and pairs.
* **Marginal vector and three-point primal distribution**: marginal vector
  `counterexampleMarginals` representing $x = (3/10, 7/20, 3/10, 7/20, 7/20) \in [0, 1]^5$,
  three-point distribution `table1PrimalDist` supported on $\{0, 2\}$, $\{1\}$, and $\{3, 4\}$ with
  weights $3/10$, $7/20$, and $7/20$, membership in `Optimization.marginalDistSet`, expectation
  $\mathbb{E}_\theta[f(S)] = 4$, maximum attainment (`IsGreatest`), and
  `Optimization.concaveClosure coverageCounterexampleFn counterexampleMarginals = 4`.
* **Multilinear and pairwise independent extensions**: exact product-Bernoulli expectation
  `Optimization.multilinearExt coverageCounterexampleFn counterexampleMarginals = 2817 / 1000` and
  strict positivity of both `Optimization.multilinearExt` and `Optimization.pairwiseIndepExt` on
  this instance.

## Main declarations

* `Papers.arxiv_2606_19663.Feature`,
  `Papers.arxiv_2606_19663.card_feature`,
  `Papers.arxiv_2606_19663.featureSet`
* `Papers.arxiv_2606_19663.coverageCounterexampleCount`,
  `Papers.arxiv_2606_19663.coverageCounterexampleFn`,
  `Papers.arxiv_2606_19663.isPolymatroidFn_coverageCounterexampleFn`,
  `Papers.arxiv_2606_19663.coverageCounterexampleFn_le_four`,
  `Papers.arxiv_2606_19663.coverageCounterexampleFn_eq_four_iff`
* `Papers.arxiv_2606_19663.counterexampleMarginalsRat`,
  `Papers.arxiv_2606_19663.counterexampleMarginals`,
  `Papers.arxiv_2606_19663.counterexampleMarginals_mem_Icc`
* `Papers.arxiv_2606_19663.table1PrimalDistRat`,
  `Papers.arxiv_2606_19663.table1PrimalDist`,
  `Papers.arxiv_2606_19663.isProbDist_table1PrimalDist`,
  `Papers.arxiv_2606_19663.marginalProb_table1PrimalDist`,
  `Papers.arxiv_2606_19663.table1PrimalDist_mem_marginalDistSet`,
  `Papers.arxiv_2606_19663.setExpectation_table1PrimalDist`,
  `Papers.arxiv_2606_19663.isGreatest_table1PrimalDist`,
  `Papers.arxiv_2606_19663.concaveClosure_coverageCounterexampleFn_eq`
* `Papers.arxiv_2606_19663.multilinearExt_coverageCounterexampleFn_eq`,
  `Papers.arxiv_2606_19663.multilinearExt_coverageCounterexampleFn_pos`,
  `Papers.arxiv_2606_19663.pairwiseIndepExt_coverageCounterexampleFn_pos`

## Source correspondence

Source paper: Arjun Ramachandra and Karthik Natarajan, *Counterexample to a conjecture on the
pairwise independent correlation gap using AI*, `arXiv:2606.19663v1` (`submitted.tex`):

* Section 1, concave-closure linear program (`\label{eq:univprimal}`, `submitted.tex`,
  lines 61–67): `table1PrimalDist_mem_marginalDistSet`, `isGreatest_table1PrimalDist`,
  `concaveClosure_coverageCounterexampleFn_eq`.
* Section 2, five-element coverage instance and marginal vector (`submitted.tex`, lines 93–106):
  `Feature`, `card_feature`, `featureSet`, `coverageCounterexampleCount`,
  `coverageCounterexampleFn`, `coverageCounterexampleFn_empty`,
  `coverageCounterexampleFn_nonneg`, `monotone_coverageCounterexampleFn`,
  `isSubmodular_coverageCounterexampleFn`, `isPolymatroidFn_coverageCounterexampleFn`,
  `coverageCounterexampleFn_le_four`, `counterexampleMarginalsRat`, `counterexampleMarginals`,
  `counterexampleMarginals_mem_Icc`, `multilinearExt_coverageCounterexampleFn_eq`,
  `multilinearExt_coverageCounterexampleFn_pos`, `pairwiseIndepExt_coverageCounterexampleFn_pos`.
* Section 2, Table 1 primal feasible and optimal distribution (`\label{tab:feas}`, `submitted.tex`,
  lines 107–122): `table1PrimalDistRat`, `table1PrimalDist`, `isProbDist_table1PrimalDist`,
  `marginalProb_table1PrimalDist`, `table1PrimalDist_mem_marginalDistSet`,
  `setExpectation_table1PrimalDist`, `isGreatest_table1PrimalDist`,
  `concaveClosure_coverageCounterexampleFn_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators

open PaperLib

namespace Papers.arxiv_2606_19663

/-! ### Four-feature universe and five-element coverage family -/

/-- Four-element universe $\{A, B, C, D\}$ of features covered by the five ground elements. -/
inductive Feature : Type
  /-- First feature $A$. -/
  | A
  /-- Second feature $B$. -/
  | B
  /-- Third feature $C$. -/
  | C
  /-- Fourth feature $D$. -/
  | D
  deriving DecidableEq, Repr

/-- Explicit enumeration of `Feature` as the four-element finite type $\{A, B, C, D\}$. -/
instance instFintypeFeature : Fintype Feature where
  elems := {.A, .B, .C, .D}
  complete x := by cases x <;> simp

/-- The feature universe `Feature` has cardinality $4$. -/
@[simp] theorem card_feature : Fintype.card Feature = 4 := by decide

/-- Explicit enumeration of `Finset.univ` on `Feature` as $\{A, B, C, D\}$. -/
theorem univ_feature : (Finset.univ : Finset Feature) = {.A, .B, .C, .D} := rfl

/-- Five-element family of feature subsets on `Fin 5` (`0..4` indexing $\{1, 2, 3, 4, 5\}$),
mapping $0 \mapsto \{A, B\}$, $1 \mapsto \{A, B, C, D\}$, $2 \mapsto \{C, D\}$,
$3 \mapsto \{A, C\}$, and $4 \mapsto \{B, D\}$. -/
def featureSet : Fin 5 → Finset Feature :=
  ![{.A, .B}, {.A, .B, .C, .D}, {.C, .D}, {.A, .C}, {.B, .D}]

/-- Definitional vector formula for `featureSet`. -/
theorem featureSet_def :
    featureSet = ![{.A, .B}, {.A, .B, .C, .D}, {.C, .D}, {.A, .C}, {.B, .D}] := rfl

/-- Ground element $0$ covers $\{A, B\}$. -/
@[simp, grind =] theorem featureSet_zero : featureSet 0 = {.A, .B} := rfl

/-- Ground element $1$ covers the entire four-feature universe $\{A, B, C, D\}$. -/
@[simp, grind =] theorem featureSet_one : featureSet 1 = {.A, .B, .C, .D} := rfl

/-- Ground element $2$ covers $\{C, D\}$. -/
@[simp, grind =] theorem featureSet_two : featureSet 2 = {.C, .D} := rfl

/-- Ground element $3$ covers $\{A, C\}$. -/
@[simp, grind =] theorem featureSet_three : featureSet 3 = {.A, .C} := rfl

/-- Ground element $4$ covers $\{B, D\}$. -/
@[simp, grind =] theorem featureSet_four : featureSet 4 = {.B, .D} := rfl

/-- Natural-number count $|\bigcup_{i \in S} E_i|$ of features covered by $S \subseteq
\mathrm{Fin}\,5$. -/
def coverageCounterexampleCount (S : Finset (Fin 5)) : ℕ :=
  (S.biUnion featureSet).card

/-- Definitional formula for `coverageCounterexampleCount`. -/
theorem coverageCounterexampleCount_def (S : Finset (Fin 5)) :
    coverageCounterexampleCount S = (S.biUnion featureSet).card := rfl

/-- At the empty subset, `coverageCounterexampleCount` evaluates to $0$. -/
@[simp, grind =] theorem coverageCounterexampleCount_empty : coverageCounterexampleCount ∅ = 0 := by
  decide

/-- Every subset $S \subseteq \mathrm{Fin}\,5$ covers at most $4$ features. -/
theorem coverageCounterexampleCount_le_four (S : Finset (Fin 5)) :
    coverageCounterexampleCount S ≤ 4 := by
  calc
    coverageCounterexampleCount S = (S.biUnion featureSet).card := rfl
    _ ≤ Fintype.card Feature := Finset.card_le_univ _
    _ = 4 := card_feature

/-- Monotonicity of `coverageCounterexampleCount` with respect to subset inclusion. -/
theorem monotone_coverageCounterexampleCount : Monotone coverageCounterexampleCount :=
  fun _ _ hST ↦ Finset.card_le_card (Finset.biUnion_subset_biUnion_of_subset_left featureSet hST)

/-- A subset $S \subseteq \mathrm{Fin}\,5$ covers all $4$ features if and only if $1 \in S$,
$\{0, 2\} \subseteq S$, or $\{3, 4\} \subseteq S$. -/
theorem coverageCounterexampleCount_eq_four_iff (S : Finset (Fin 5)) :
    coverageCounterexampleCount S = 4 ↔
      (1 : Fin 5) ∈ S ∨ ({0, 2} : Finset (Fin 5)) ⊆ S ∨ ({3, 4} : Finset (Fin 5)) ⊆ S := by
  revert S; decide

/-- Unweighted real-valued coverage function $f(S) = |\bigcup_{i \in S} E_i|$ on `Fin 5`. -/
def coverageCounterexampleFn : Finset (Fin 5) → ℝ :=
  Optimization.coverageFn featureSet

/-- Definitional formula expressing `coverageCounterexampleFn` via `Optimization.coverageFn`. -/
theorem coverageCounterexampleFn_def :
    coverageCounterexampleFn = Optimization.coverageFn featureSet := rfl

/-- Pointwise coercion identity `coverageCounterexampleFn S = (coverageCounterexampleCount S : ℝ)`.
-/
@[simp, grind =] theorem coverageCounterexampleFn_eq_natCast (S : Finset (Fin 5)) :
    coverageCounterexampleFn S = (coverageCounterexampleCount S : ℝ) := by
  rw [coverageCounterexampleFn_def, Optimization.coverageFn_def, coverageCounterexampleCount_def]

/-- Pointwise rational-cast rewrite for `coverageCounterexampleFn`. -/
theorem coverageCounterexampleFn_eq_ratCast (S : Finset (Fin 5)) :
    coverageCounterexampleFn S = ((coverageCounterexampleCount S : ℚ) : ℝ) := by
  rw [coverageCounterexampleFn_eq_natCast, Rat.cast_natCast]

/-- Evaluating `coverageCounterexampleFn` at $\emptyset$ yields $0$. -/
theorem coverageCounterexampleFn_empty : coverageCounterexampleFn ∅ = 0 := by
  rw [coverageCounterexampleFn_def, Optimization.coverageFn_empty]

/-- Nonnegativity of `coverageCounterexampleFn` on every subset $S \subseteq \mathrm{Fin}\,5$. -/
theorem coverageCounterexampleFn_nonneg (S : Finset (Fin 5)) :
    0 ≤ coverageCounterexampleFn S := by
  rw [coverageCounterexampleFn_def]
  exact Optimization.coverageFn_nonneg featureSet S

/-- Monotonicity of `coverageCounterexampleFn` with respect to subset inclusion. -/
theorem monotone_coverageCounterexampleFn : Monotone coverageCounterexampleFn := by
  rw [coverageCounterexampleFn_def]
  exact Optimization.monotone_coverageFn featureSet

/-- Submodularity of `coverageCounterexampleFn` on `Finset (Fin 5)`. -/
theorem isSubmodular_coverageCounterexampleFn : TauCeti.IsSubmodular coverageCounterexampleFn := by
  rw [coverageCounterexampleFn_def]
  exact Optimization.isSubmodular_coverageFn featureSet

/-- `coverageCounterexampleFn` is a normalized monotone submodular polymatroid rank function. -/
theorem isPolymatroidFn_coverageCounterexampleFn : IsPolymatroidFn coverageCounterexampleFn := by
  rw [coverageCounterexampleFn_def]
  exact Optimization.isPolymatroidFn_coverageFn featureSet

/-- Global upper bound `coverageCounterexampleFn S ≤ 4` for all $S \subseteq \mathrm{Fin}\,5$. -/
theorem coverageCounterexampleFn_le_four (S : Finset (Fin 5)) :
    coverageCounterexampleFn S ≤ 4 := by
  have h := Optimization.coverageFn_le_card_univ featureSet S
  rwa [← coverageCounterexampleFn_def, card_feature, Nat.cast_ofNat] at h

/-- Every nonempty subset $S \subseteq \mathrm{Fin}\,5$ covers at least $2$ features. -/
theorem two_le_coverageCounterexampleFn_of_nonempty {S : Finset (Fin 5)} (hS : S.Nonempty) :
    2 ≤ coverageCounterexampleFn S := by
  have hnat : ∀ T : Finset (Fin 5), T ≠ ∅ → 2 ≤ coverageCounterexampleCount T := by decide
  rw [coverageCounterexampleFn_eq_natCast]
  exact_mod_cast hnat S hS.ne_empty

/-- Characterization of full-coverage subsets satisfying `coverageCounterexampleFn S = 4`. -/
theorem coverageCounterexampleFn_eq_four_iff (S : Finset (Fin 5)) :
    coverageCounterexampleFn S = 4 ↔
      (1 : Fin 5) ∈ S ∨ ({0, 2} : Finset (Fin 5)) ⊆ S ∨ ({3, 4} : Finset (Fin 5)) ⊆ S := by
  rw [coverageCounterexampleFn_eq_natCast,
    show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Nat.cast_inj]
  exact coverageCounterexampleCount_eq_four_iff S

private lemma coverageCounterexampleFn_of_count {S : Finset (Fin 5)} {k : ℕ}
    (h : coverageCounterexampleCount S = k) : coverageCounterexampleFn S = (k : ℝ) := by
  rw [coverageCounterexampleFn_eq_natCast, h]

/-- Singleton $\{0\}$ covers $2$ features. -/
theorem coverageCounterexampleFn_singleton_zero : coverageCounterexampleFn {0} = 2 :=
  coverageCounterexampleFn_of_count (by decide)

/-- Singleton $\{1\}$ covers all $4$ features. -/
theorem coverageCounterexampleFn_singleton_one : coverageCounterexampleFn {1} = 4 :=
  coverageCounterexampleFn_of_count (by decide)

/-- Singleton $\{2\}$ covers $2$ features. -/
theorem coverageCounterexampleFn_singleton_two : coverageCounterexampleFn {2} = 2 :=
  coverageCounterexampleFn_of_count (by decide)

/-- Singleton $\{3\}$ covers $2$ features. -/
theorem coverageCounterexampleFn_singleton_three : coverageCounterexampleFn {3} = 2 :=
  coverageCounterexampleFn_of_count (by decide)

/-- Singleton $\{4\}$ covers $2$ features. -/
theorem coverageCounterexampleFn_singleton_four : coverageCounterexampleFn {4} = 2 :=
  coverageCounterexampleFn_of_count (by decide)

/-- Complementary pair $\{0, 2\}$ covers all $4$ features. -/
theorem coverageCounterexampleFn_pair_zero_two : coverageCounterexampleFn {0, 2} = 4 :=
  coverageCounterexampleFn_of_count (by decide)

/-- Complementary pair $\{3, 4\}$ covers all $4$ features. -/
theorem coverageCounterexampleFn_pair_three_four : coverageCounterexampleFn {3, 4} = 4 :=
  coverageCounterexampleFn_of_count (by decide)

/-- Mixed pair $\{0, 3\}$ covers $3$ features ($\{A, B, C\}$). -/
theorem coverageCounterexampleFn_pair_zero_three : coverageCounterexampleFn {0, 3} = 3 :=
  coverageCounterexampleFn_of_count (by decide)

/-- Mixed pair $\{0, 4\}$ covers $3$ features ($\{A, B, D\}$). -/
theorem coverageCounterexampleFn_pair_zero_four : coverageCounterexampleFn {0, 4} = 3 :=
  coverageCounterexampleFn_of_count (by decide)

/-- Mixed pair $\{2, 3\}$ covers $3$ features ($\{A, C, D\}$). -/
theorem coverageCounterexampleFn_pair_two_three : coverageCounterexampleFn {2, 3} = 3 :=
  coverageCounterexampleFn_of_count (by decide)

/-- Mixed pair $\{2, 4\}$ covers $3$ features ($\{B, C, D\}$). -/
theorem coverageCounterexampleFn_pair_two_four : coverageCounterexampleFn {2, 4} = 3 :=
  coverageCounterexampleFn_of_count (by decide)

/-- Pair $\{0, 1\}$ covers all $4$ features. -/
theorem coverageCounterexampleFn_pair_zero_one : coverageCounterexampleFn {0, 1} = 4 :=
  coverageCounterexampleFn_of_count (by decide)

/-- Pair $\{1, 2\}$ covers all $4$ features. -/
theorem coverageCounterexampleFn_pair_one_two : coverageCounterexampleFn {1, 2} = 4 :=
  coverageCounterexampleFn_of_count (by decide)

/-- Pair $\{1, 3\}$ covers all $4$ features. -/
theorem coverageCounterexampleFn_pair_one_three : coverageCounterexampleFn {1, 3} = 4 :=
  coverageCounterexampleFn_of_count (by decide)

/-- Pair $\{1, 4\}$ covers all $4$ features. -/
theorem coverageCounterexampleFn_pair_one_four : coverageCounterexampleFn {1, 4} = 4 :=
  coverageCounterexampleFn_of_count (by decide)

/-- Every subset $S \subseteq \mathrm{Fin}\,5$ of cardinality at least $3$ covers all $4$ features.
-/
theorem coverageCounterexampleFn_eq_four_of_three_le_card {S : Finset (Fin 5)}
    (hcard : 3 ≤ S.card) : coverageCounterexampleFn S = 4 := by
  have hnat : ∀ T : Finset (Fin 5), 3 ≤ T.card → coverageCounterexampleCount T = 4 := by decide
  exact coverageCounterexampleFn_of_count (hnat S hcard)

/-- The full ground set `Finset.univ` covers all $4$ features. -/
theorem coverageCounterexampleFn_univ : coverageCounterexampleFn Finset.univ = 4 :=
  coverageCounterexampleFn_of_count (by decide)

/-! ### Marginal probability vector $x = (3/10, 7/20, 3/10, 7/20, 7/20)$ -/

/-- Exact rational marginal probability vector $(3/10, 7/20, 3/10, 7/20, 7/20)$ on `Fin 5`. -/
def counterexampleMarginalsRat : Fin 5 → ℚ :=
  ![3 / 10, 7 / 20, 3 / 10, 7 / 20, 7 / 20]

/-- Definitional vector formula for `counterexampleMarginalsRat`. -/
theorem counterexampleMarginalsRat_def :
    counterexampleMarginalsRat = ![3 / 10, 7 / 20, 3 / 10, 7 / 20, 7 / 20] := rfl

/-- Coordinate $0$ of `counterexampleMarginalsRat` equals $3 / 10$. -/
@[simp, grind =] theorem counterexampleMarginalsRat_zero :
    counterexampleMarginalsRat 0 = 3 / 10 := rfl

/-- Coordinate $1$ of `counterexampleMarginalsRat` equals $7 / 20$. -/
@[simp, grind =] theorem counterexampleMarginalsRat_one :
    counterexampleMarginalsRat 1 = 7 / 20 := rfl

/-- Coordinate $2$ of `counterexampleMarginalsRat` equals $3 / 10$. -/
@[simp, grind =] theorem counterexampleMarginalsRat_two :
    counterexampleMarginalsRat 2 = 3 / 10 := rfl

/-- Coordinate $3$ of `counterexampleMarginalsRat` equals $7 / 20$. -/
@[simp, grind =] theorem counterexampleMarginalsRat_three :
    counterexampleMarginalsRat 3 = 7 / 20 := rfl

/-- Coordinate $4$ of `counterexampleMarginalsRat` equals $7 / 20$. -/
@[simp, grind =] theorem counterexampleMarginalsRat_four :
    counterexampleMarginalsRat 4 = 7 / 20 := rfl

/-- Real-valued marginal probability vector $x = (3/10, 7/20, 3/10, 7/20, 7/20)$ on `Fin 5`. -/
def counterexampleMarginals (i : Fin 5) : ℝ :=
  (counterexampleMarginalsRat i : ℝ)

/-- Definitional coercion formula for `counterexampleMarginals`. -/
theorem counterexampleMarginals_def (i : Fin 5) :
    counterexampleMarginals i = (counterexampleMarginalsRat i : ℝ) := rfl

/-- Marginal probability at index $0$ is $3 / 10$. -/
@[simp, grind =] theorem counterexampleMarginals_zero : counterexampleMarginals 0 = 3 / 10 := by
  rw [counterexampleMarginals_def, counterexampleMarginalsRat_zero]; norm_num

/-- Marginal probability at index $1$ is $7 / 20$. -/
@[simp, grind =] theorem counterexampleMarginals_one : counterexampleMarginals 1 = 7 / 20 := by
  rw [counterexampleMarginals_def, counterexampleMarginalsRat_one]; norm_num

/-- Marginal probability at index $2$ is $3 / 10$. -/
@[simp, grind =] theorem counterexampleMarginals_two : counterexampleMarginals 2 = 3 / 10 := by
  rw [counterexampleMarginals_def, counterexampleMarginalsRat_two]; norm_num

/-- Marginal probability at index $3$ is $7 / 20$. -/
@[simp, grind =] theorem counterexampleMarginals_three : counterexampleMarginals 3 = 7 / 20 := by
  rw [counterexampleMarginals_def, counterexampleMarginalsRat_three]; norm_num

/-- Marginal probability at index $4$ is $7 / 20$. -/
@[simp, grind =] theorem counterexampleMarginals_four : counterexampleMarginals 4 = 7 / 20 := by
  rw [counterexampleMarginals_def, counterexampleMarginalsRat_four]; norm_num

/-- Every coordinate of `counterexampleMarginals` lies in the unit interval $[0, 1]$. -/
theorem counterexampleMarginals_mem_Icc : ∀ i, counterexampleMarginals i ∈ Set.Icc 0 1 := by
  have hrat : ∀ i : Fin 5, 0 ≤ counterexampleMarginalsRat i ∧ counterexampleMarginalsRat i ≤ 1 := by
    decide +kernel
  intro i
  rw [Set.mem_Icc, counterexampleMarginals_def]
  exact ⟨Rat.cast_nonneg.mpr (hrat i).1, by exact_mod_cast (hrat i).2⟩

/-- Every coordinate of `counterexampleMarginals` is strictly positive. -/
theorem counterexampleMarginals_pos (i : Fin 5) : 0 < counterexampleMarginals i := by
  have hrat : ∀ j : Fin 5, 0 < counterexampleMarginalsRat j := by decide +kernel
  rw [counterexampleMarginals_def]
  exact Rat.cast_pos.mpr (hrat i)

/-! ### Three-point primal distribution and concave-closure evaluation $f^+(x) = 4$ -/

/-- Exact rational three-point primal set distribution assigning weight $3 / 10$ to $\{0, 2\}$,
weight $7 / 20$ to $\{1\}$, weight $7 / 20$ to $\{3, 4\}$, and $0$ to all other subsets. -/
def table1PrimalDistRat (S : Finset (Fin 5)) : ℚ :=
  if S = {0, 2} then 3 / 10 else if S = {1} then 7 / 20 else if S = {3, 4} then 7 / 20 else 0

/-- Definitional formula for `table1PrimalDistRat`. -/
theorem table1PrimalDistRat_def (S : Finset (Fin 5)) :
    table1PrimalDistRat S =
      if S = {0, 2} then 3 / 10
      else if S = {1} then 7 / 20
      else if S = {3, 4} then 7 / 20
      else 0 := rfl

/-- Weight of $\{0, 2\}$ under `table1PrimalDistRat` is $3 / 10$. -/
@[simp, grind =] theorem table1PrimalDistRat_pair_zero_two :
    table1PrimalDistRat {0, 2} = 3 / 10 := by decide +kernel

/-- Weight of $\{1\}$ under `table1PrimalDistRat` is $7 / 20$. -/
@[simp, grind =] theorem table1PrimalDistRat_singleton_one :
    table1PrimalDistRat {1} = 7 / 20 := by decide +kernel

/-- Weight of $\{3, 4\}$ under `table1PrimalDistRat` is $7 / 20$. -/
@[simp, grind =] theorem table1PrimalDistRat_pair_three_four :
    table1PrimalDistRat {3, 4} = 7 / 20 := by decide +kernel

/-- Outside $\{0, 2\}$, $\{1\}$, and $\{3, 4\}$, `table1PrimalDistRat` vanishes. -/
theorem table1PrimalDistRat_of_ne {S : Finset (Fin 5)} (h02 : S ≠ {0, 2}) (h1 : S ≠ {1})
    (h34 : S ≠ {3, 4}) : table1PrimalDistRat S = 0 := by
  simp [table1PrimalDistRat_def, h02, h1, h34]

/-- Real-valued three-point primal set distribution supported on $\{0, 2\}$, $\{1\}$, and
$\{3, 4\}$ with weights $3 / 10$, $7 / 20$, and $7 / 20$. -/
def table1PrimalDist (S : Finset (Fin 5)) : ℝ :=
  (table1PrimalDistRat S : ℝ)

/-- Definitional coercion formula for `table1PrimalDist`. -/
theorem table1PrimalDist_def (S : Finset (Fin 5)) :
    table1PrimalDist S = (table1PrimalDistRat S : ℝ) := rfl

/-- Weight of $\{0, 2\}$ under `table1PrimalDist` is $3 / 10$. -/
@[simp, grind =] theorem table1PrimalDist_pair_zero_two : table1PrimalDist {0, 2} = 3 / 10 := by
  rw [table1PrimalDist_def, table1PrimalDistRat_pair_zero_two]; norm_num

/-- Weight of $\{1\}$ under `table1PrimalDist` is $7 / 20$. -/
@[simp, grind =] theorem table1PrimalDist_singleton_one : table1PrimalDist {1} = 7 / 20 := by
  rw [table1PrimalDist_def, table1PrimalDistRat_singleton_one]; norm_num

/-- Weight of $\{3, 4\}$ under `table1PrimalDist` is $7 / 20$. -/
@[simp, grind =] theorem table1PrimalDist_pair_three_four : table1PrimalDist {3, 4} = 7 / 20 := by
  rw [table1PrimalDist_def, table1PrimalDistRat_pair_three_four]; norm_num

/-- Outside $\{0, 2\}$, $\{1\}$, and $\{3, 4\}$, `table1PrimalDist` vanishes. -/
theorem table1PrimalDist_of_ne {S : Finset (Fin 5)} (h02 : S ≠ {0, 2}) (h1 : S ≠ {1})
    (h34 : S ≠ {3, 4}) : table1PrimalDist S = 0 := by
  rw [table1PrimalDist_def, table1PrimalDistRat_of_ne h02 h1 h34, Rat.cast_zero]

/-- At the empty subset, `table1PrimalDist` evaluates to $0$. -/
@[simp, grind =] theorem table1PrimalDist_empty : table1PrimalDist ∅ = 0 :=
  table1PrimalDist_of_ne (by decide) (by decide) (by decide)

private lemma table1PrimalDistRat_nonneg (S : Finset (Fin 5)) : 0 ≤ table1PrimalDistRat S := by
  revert S; decide +kernel

private lemma sum_table1PrimalDistRat : (∑ S : Finset (Fin 5), table1PrimalDistRat S) = 1 := by
  decide +kernel

private lemma sum_filter_mem_table1PrimalDistRat (i : Fin 5) :
    (∑ S ∈ Finset.univ.filter (i ∈ ·), table1PrimalDistRat S) = counterexampleMarginalsRat i := by
  revert i; decide +kernel

private lemma sum_table1PrimalDistRat_mul_count :
    (∑ S : Finset (Fin 5), table1PrimalDistRat S * (coverageCounterexampleCount S : ℚ)) = 4 := by
  decide +kernel

/-- `table1PrimalDist` is a valid probability distribution on `Finset (Fin 5)`. -/
theorem isProbDist_table1PrimalDist : ProbabilityTheory.IsProbDist table1PrimalDist := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun S ↦ ?_, ?_⟩
  · rw [table1PrimalDist_def]
    exact Rat.cast_nonneg.mpr (table1PrimalDistRat_nonneg S)
  · simp only [table1PrimalDist_def]
    exact_mod_cast sum_table1PrimalDistRat

/-- Every unary marginal of `table1PrimalDist` matches `counterexampleMarginals`. -/
theorem marginalProb_table1PrimalDist (i : Fin 5) :
    Optimization.marginalProb table1PrimalDist i = counterexampleMarginals i := by
  rw [Optimization.marginalProb_eq_sum_filter, counterexampleMarginals_def]
  simp only [table1PrimalDist_def]
  exact_mod_cast sum_filter_mem_table1PrimalDistRat i

/-- `table1PrimalDist` belongs to the marginal distribution polytope
`Optimization.marginalDistSet counterexampleMarginals`. -/
theorem table1PrimalDist_mem_marginalDistSet :
    table1PrimalDist ∈ Optimization.marginalDistSet counterexampleMarginals := by
  rw [Optimization.mem_marginalDistSet_iff]
  exact ⟨isProbDist_table1PrimalDist, marginalProb_table1PrimalDist⟩

/-- `table1PrimalDist` violates pairwise independence at $(0, 2)$ and therefore lies outside
`Optimization.pairwiseIndepDistSet counterexampleMarginals`. -/
theorem table1PrimalDist_notMem_pairwiseIndepDistSet :
    table1PrimalDist ∉ Optimization.pairwiseIndepDistSet counterexampleMarginals := by
  rw [Optimization.mem_pairwiseIndepDistSet_iff]
  intro hmem
  have hp := hmem.2 0 2 (by decide)
  have hpair_rat : (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 5) ↦ 0 ∈ S ∧ 2 ∈ S),
      table1PrimalDistRat S) = 3 / 10 := by decide +kernel
  have hpair : Optimization.pairProb table1PrimalDist 0 2 = 3 / 10 := by
    rw [Optimization.pairProb_eq_sum_filter]
    simp only [table1PrimalDist_def]
    have hcast := congrArg (Rat.cast (K := ℝ)) hpair_rat
    push_cast at hcast
    exact hcast
  rw [hpair, counterexampleMarginals_zero, counterexampleMarginals_two] at hp
  norm_num at hp

/-- Expected value of `coverageCounterexampleFn` under `table1PrimalDist` equals $4$. -/
theorem setExpectation_table1PrimalDist :
    Optimization.setExpectation coverageCounterexampleFn table1PrimalDist = 4 := by
  rw [Optimization.setExpectation_def]
  simp only [table1PrimalDist_def, coverageCounterexampleFn_eq_natCast]
  exact_mod_cast sum_table1PrimalDistRat_mul_count

/-- `4` is the greatest expected value of `coverageCounterexampleFn` over all distributions in
`Optimization.marginalDistSet counterexampleMarginals`. -/
theorem isGreatest_table1PrimalDist :
    IsGreatest
      (Optimization.setExpectation coverageCounterexampleFn ''
        Optimization.marginalDistSet counterexampleMarginals)
      4 := by
  refine ⟨⟨table1PrimalDist, table1PrimalDist_mem_marginalDistSet,
    setExpectation_table1PrimalDist⟩, ?_⟩
  rintro _ ⟨θ, hθ, rfl⟩
  rw [Optimization.mem_marginalDistSet_iff] at hθ
  exact Optimization.setExpectation_le_of_forall_le hθ.1 coverageCounterexampleFn_le_four

/-- Exact concave-closure value $f^+(x) = 4$ for `coverageCounterexampleFn` at
`counterexampleMarginals`. -/
theorem concaveClosure_coverageCounterexampleFn_eq :
    Optimization.concaveClosure coverageCounterexampleFn counterexampleMarginals = 4 := by
  rw [Optimization.concaveClosure_eq_of_mem_of_forall_le table1PrimalDist_mem_marginalDistSet]
  · exact setExpectation_table1PrimalDist
  · intro θ hθ
    rw [setExpectation_table1PrimalDist]
    exact isGreatest_table1PrimalDist.2 ⟨θ, hθ, rfl⟩

/-- Strict positivity of `Optimization.concaveClosure` on this instance. -/
theorem concaveClosure_coverageCounterexampleFn_pos :
    0 < Optimization.concaveClosure coverageCounterexampleFn counterexampleMarginals := by
  rw [concaveClosure_coverageCounterexampleFn_eq]; norm_num

/-! ### Exact multilinear extension evaluation and pairwise-independent positivity -/

private def counterexampleIndepProdDistRat (S : Finset (Fin 5)) : ℚ :=
  ∏ i : Fin 5, if i ∈ S then counterexampleMarginalsRat i else 1 - counterexampleMarginalsRat i

private lemma indepProdDist_counterexampleMarginals_eq_ratCast (S : Finset (Fin 5)) :
    Optimization.indepProdDist counterexampleMarginals S =
      (counterexampleIndepProdDistRat S : ℝ) := by
  rw [Optimization.indepProdDist_eq_prod, counterexampleIndepProdDistRat, Rat.cast_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  split_ifs <;> simp [counterexampleMarginals_def]

private lemma sum_counterexampleIndepProdDistRat_mul_count :
    (∑ S : Finset (Fin 5),
      counterexampleIndepProdDistRat S * (coverageCounterexampleCount S : ℚ)) = 2817 / 1000 := by
  decide +kernel

/-- Under independent Bernoulli sampling with marginals `counterexampleMarginals`, the multilinear
extension of `coverageCounterexampleFn` evaluates to $2817 / 1000$. -/
theorem multilinearExt_coverageCounterexampleFn_eq :
    Optimization.multilinearExt coverageCounterexampleFn counterexampleMarginals = 2817 / 1000 := by
  rw [Optimization.multilinearExt_def, Optimization.setExpectation_def]
  simp only [indepProdDist_counterexampleMarginals_eq_ratCast, coverageCounterexampleFn_eq_natCast]
  have hcast := congrArg (Rat.cast (K := ℝ)) sum_counterexampleIndepProdDistRat_mul_count
  push_cast at hcast
  exact hcast

/-- Strict positivity of the multilinear extension at `counterexampleMarginals`. -/
theorem multilinearExt_coverageCounterexampleFn_pos :
    0 < Optimization.multilinearExt coverageCounterexampleFn counterexampleMarginals := by
  rw [multilinearExt_coverageCounterexampleFn_eq]
  norm_num

/-- Explicit lower bound $2817 / 1000 \le f^{++}(x)$ on the pairwise independent extension from the
independent product distribution. -/
theorem le_pairwiseIndepExt_coverageCounterexampleFn :
    2817 / 1000 ≤
      Optimization.pairwiseIndepExt coverageCounterexampleFn counterexampleMarginals := by
  rw [← multilinearExt_coverageCounterexampleFn_eq]
  exact Optimization.multilinearExt_le_pairwiseIndepExt coverageCounterexampleFn
    counterexampleMarginals_mem_Icc

/-- Strict positivity of the pairwise independent extension at `counterexampleMarginals`. -/
theorem pairwiseIndepExt_coverageCounterexampleFn_pos :
    0 < Optimization.pairwiseIndepExt coverageCounterexampleFn counterexampleMarginals :=
  multilinearExt_coverageCounterexampleFn_pos.trans_le
    (Optimization.multilinearExt_le_pairwiseIndepExt coverageCounterexampleFn
      counterexampleMarginals_mem_Icc)

end Papers.arxiv_2606_19663

end
