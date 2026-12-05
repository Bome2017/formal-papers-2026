module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrico Formenti and Supreeti Kamilya,
   "The Curious Case of Reversible Elementary Second Order Cellular Automaton 115",
   arXiv:2606.13159 (v1), https://arxiv.org/abs/2606.13159v1, EPTCS 445 (2026), pp. 95-103,
   doi:10.4204/EPTCS.445.12. Original paper copyright (c) 2026 Enrico Formenti and
   Supreeti Kamilya, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Group.Pointwise.Set.SyndeticThickSet
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Papers.arxiv_2606_13159.Families

import Mathlib.Tactic.Ring

/-!
# Open Questions and Conjectures on Periods of RESOCA 115

This module formalizes as `Prop` definitions the open questions and conjectures stated in Sections 3
and 6.3 of Enrico Formenti and Supreeti Kamilya, *The Curious Case of Reversible Elementary Second
Order Cellular Automaton 115* (`arXiv:2606.13159v1`, EPTCS 445, 2026), together with proved
equivalences, conditional implications, and base-case verifications under standard Lean axioms:

- **Question 1 / Question 1\* (`\label{question:are-all-n-congruent-to-0-periods}`)**:
  `AllPositiveMultiplesOfThreeArePeriods` ($\forall k \ge 1,\; 3k \in \Pi$) and
  `ReducedPeriodSetEqPosNat` ($H = \mathbb{N} \setminus \{0\}$, noting the $\mathbb{N}$ vs
  $\mathbb{N}_{>0}$ convention since $0$ is not a positive period), proved equivalent in
  `Papers.arxiv_2606_13159.allPositiveMultiplesOfThree_iff_reducedPeriodSet`.
- **Question 2 (Section 3, square of a period)**:
  `Papers.arxiv_2606_13159.PeriodSquareQuestion` ($\forall p,\; \mathrm{IsPeriod}\;p \to
  \mathrm{IsPeriod}\;(p^2)$), implied by `AllPositiveMultiplesOfThreeArePeriods`.
- **Conjecture 1 (Section 3, next twin-period pair)**:
  `Papers.arxiv_2606_13159.NextTwinPeriodConjecture` and `Papers.arxiv_2606_13159.nextTwinStart`
  ($p' = 2p + \frac{9 - 3(-1)^p}{2}$, i.e. $2p + 3$ when $p$ is even and $2p + 6$ when $p$ is odd),
  with explicit verification of the first twin step $(3, 6) \mapsto (12, 15)$
  (`areTwinPeriods_three_six`, `areTwinPeriods_twelve_fifteen`) and conditional
  deduction that `NextTwinPeriodConjecture` excludes period $9$ (`¬ IsPeriod 9`) and hence refutes
  `AllPositiveMultiplesOfThreeArePeriods`.
- **Question 3 (Section 3, syndeticity and thickness of $H$)**:
  `ReducedPeriodSetSyndeticQuestion` (`Set.IsAddSyndeticSet reducedPeriodSet`) and
  `ReducedPeriodSetThickQuestion` (`Set.IsAddThickSet reducedPeriodSet`), together with
  equivalence proofs matching the paper's bounded-gaps and arbitrarily-large-intervals formulations
  (`Papers.arxiv_2606_13159.reducedPeriodSetSyndeticQuestion_iff_bounded_gaps`,
  `Papers.arxiv_2606_13159.reducedPeriodSetThickQuestion_iff_large_intervals`).
- **Conjectures 2 & 3 (Section 6.3, period formulas for $1(01)^k$,
  `\label{conjecture:base4power4}` and `\label{conjecture:base4power4even}`)**:
  `Papers.arxiv_2606_13159.FamilyAltOddPeriodConjecture` ($P(2i + 1) = 4^{2i + 3} - 1$) and
  `Papers.arxiv_2606_13159.FamilyAltEvenPeriodConjecture`
  ($P(2i) = \frac{2 \cdot 4^{2i + 2} - 7 \cdot 4^{i + 1} + 5}{3}$, with exact divisibility by $3$
  proved in `three_dvd_altEvenNumerator` and the base-$4$ representation derivation
  verified in `Papers.arxiv_2606_13159.altEvenBase4Formula_eq`).

## Main declarations

* `AllPositiveMultiplesOfThreeArePeriods`, `ReducedPeriodSetEqPosNat`,
  `Papers.arxiv_2606_13159.allPositiveMultiplesOfThree_iff_reducedPeriodSet`.
* `PeriodSquareQuestion`, `periodSquare_of_allMultiplesOfThree`.
* `Papers.arxiv_2606_13159.nextTwinStart`, `Papers.arxiv_2606_13159.NextTwinPeriodConjecture`,
  `areTwinPeriods_three_six`, `areTwinPeriods_twelve_fifteen`,
  `Papers.arxiv_2606_13159.not_isPeriod_nine_of_nextTwinPeriodConjecture`,
  `Papers.arxiv_2606_13159.not_allPositiveMultiplesOfThree_of_nextTwinPeriodConjecture`.
* `Papers.arxiv_2606_13159.ReducedPeriodSetSyndeticQuestion`,
  `Papers.arxiv_2606_13159.reducedPeriodSetSyndeticQuestion_iff_bounded_gaps`,
  `Papers.arxiv_2606_13159.ReducedPeriodSetThickQuestion`,
  `Papers.arxiv_2606_13159.reducedPeriodSetThickQuestion_iff_large_intervals`.
* `FamilyAltOddPeriodConjecture`, `FamilyAltEvenPeriodConjecture`,
  `three_dvd_altEvenNumerator`, `altEvenBase4Formula_eq`.

## Source correspondence

Corresponds to the open questions and conjectures in Sections 3 and 6.3 of
`RESOCA115-revised.tex` (`arXiv:2606.13159v1`):

- Question 1 & Question 1\* (`\label{question:are-all-n-congruent-to-0-periods}`):
  `AllPositiveMultiplesOfThreeArePeriods`, `ReducedPeriodSetEqPosNat`,
  `Papers.arxiv_2606_13159.allPositiveMultiplesOfThree_iff_reducedPeriodSet`.
- Question 2 (square of a period): `Papers.arxiv_2606_13159.PeriodSquareQuestion`.
- Conjecture 1 (twin periods): `nextTwinStart`, `NextTwinPeriodConjecture`,
  `areTwinPeriods_three_six`, `areTwinPeriods_twelve_fifteen`.
- Question 3 (syndetic / thick $H$): `Papers.arxiv_2606_13159.ReducedPeriodSetSyndeticQuestion`,
  `Papers.arxiv_2606_13159.ReducedPeriodSetThickQuestion`,
  `Papers.arxiv_2606_13159.reducedPeriodSetSyndeticQuestion_iff_bounded_gaps`,
  `Papers.arxiv_2606_13159.reducedPeriodSetThickQuestion_iff_large_intervals`.
- Conjecture 2 (`\label{conjecture:base4power4}`): `FamilyAltOddPeriodConjecture`.
- Conjecture 3 (`\label{conjecture:base4power4even}`): `FamilyAltEvenPeriodConjecture`,
  `three_dvd_altEvenNumerator`, `altEvenBase4Formula_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2606_13159

/-! ### Multiples of 3 and Squares of Periods -/

/-- Open question asking whether every positive multiple of $3$ is the minimal period of some
finite configuration for RESOCA 115. -/
def AllPositiveMultiplesOfThreeArePeriods : Prop :=
  ∀ k : ℕ, 1 ≤ k → IsPeriod (3 * k)

/-- Definitional expansion of `AllPositiveMultiplesOfThreeArePeriods`. -/
theorem allPositiveMultiplesOfThreeArePeriods_def :
    AllPositiveMultiplesOfThreeArePeriods ↔ ∀ k : ℕ, 1 ≤ k → IsPeriod (3 * k) := Iff.rfl

/-- Reformulation via the reduced period set $H = \{k \in \mathbb{N} \mid 3k \in \Pi\}$: since
periods satisfy $p \ge 3$ (`0 ∉ H`), whether $H = \{k \in \mathbb{N} \mid 1 \le k\}$. -/
def ReducedPeriodSetEqPosNat : Prop :=
  reducedPeriodSet = {k : ℕ | 1 ≤ k}

/-- Definitional expansion of `ReducedPeriodSetEqPosNat`. -/
theorem reducedPeriodSetEqPosNat_def :
    ReducedPeriodSetEqPosNat ↔ reducedPeriodSet = {k : ℕ | 1 ≤ k} := Iff.rfl

/-- $0 \notin H$, since every period is positive. -/
theorem zero_not_mem_reducedPeriodSet : 0 ∉ reducedPeriodSet := by
  rintro ⟨_, _, hpos, _⟩
  omega

/-- Equivalence between `AllPositiveMultiplesOfThreeArePeriods` and `ReducedPeriodSetEqPosNat`. -/
theorem allPositiveMultiplesOfThree_iff_reducedPeriodSet :
    AllPositiveMultiplesOfThreeArePeriods ↔ ReducedPeriodSetEqPosNat := by
  rw [allPositiveMultiplesOfThreeArePeriods_def, reducedPeriodSetEqPosNat_def]
  constructor
  · intro h
    ext k
    rw [mem_reducedPeriodSet]
    change IsPeriod (3 * k) ↔ 1 ≤ k
    constructor
    · intro hk
      by_contra hk0
      have hk_eq : k = 0 := by omega
      subst hk_eq
      exact zero_not_mem_reducedPeriodSet hk
    · exact h k
  · intro h k hk
    have hmem : k ∈ ({m : ℕ | 1 ≤ m} : Set ℕ) := hk
    rw [← h] at hmem
    exact hmem

/-- Open question asking whether the square $p^2$ of any period $p$ for RESOCA 115 is again a
period for RESOCA 115. -/
def PeriodSquareQuestion : Prop :=
  ∀ p : ℕ, IsPeriod p → IsPeriod (p ^ 2)

/-- Definitional expansion of `PeriodSquareQuestion`. -/
theorem periodSquareQuestion_def :
    PeriodSquareQuestion ↔ ∀ p : ℕ, IsPeriod p → IsPeriod (p ^ 2) := Iff.rfl

/-- If every positive multiple of $3$ is a period, then the square of every period is a period. -/
theorem periodSquare_of_allMultiplesOfThree (h : AllPositiveMultiplesOfThreeArePeriods) :
    PeriodSquareQuestion := by
  intro p hp
  rcases hp with ⟨x, hfin, _, rfl⟩
  have ⟨hge3, hdvd3⟩ := period_ge_three_and_three_dvd hfin
  rcases hdvd3 with ⟨k, hk⟩
  have hk1 : 1 ≤ k := by omega
  have hsq : Function.minimalPeriod resoca115 x ^ 2 = 3 * (3 * k ^ 2) := by
    rw [hk]; ring
  rw [hsq]
  exact h (3 * k ^ 2) (by nlinarith)

/-! ### Twin Periods -/

/-- Candidate next twin-pair base $p' = 2p + \frac{9 - 3(-1)^p}{2}$, equal to $2p + 3$ when $p$ is
even and $2p + 6$ when $p$ is odd. -/
def nextTwinStart (p : ℕ) : ℕ :=
  if Even p then 2 * p + 3 else 2 * p + 6

/-- Definitional expansion of `nextTwinStart`. -/
theorem nextTwinStart_def (p : ℕ) :
    nextTwinStart p = if Even p then 2 * p + 3 else 2 * p + 6 := rfl

/-- Agreement between `nextTwinStart p` and the closed formula $2p + \frac{9 - 3(-1)^p}{2}$ in
$\mathbb{Z}$. -/
theorem nextTwinStart_int_eq (p : ℕ) :
    2 * (nextTwinStart p : ℤ) = 4 * (p : ℤ) + (9 - 3 * (-1 : ℤ) ^ p) := by
  rw [nextTwinStart_def]
  by_cases hp : Even p
  · simp only [hp, ↓reduceIte, Even.neg_one_pow]
    push_cast; ring
  · have hodd : Odd p := Nat.not_even_iff_odd.mp hp
    simp only [hp, ↓reduceIte, hodd.neg_one_pow]
    push_cast; ring

/-- Conjecture stating that if $p$ and $p + 3$ are twin periods, then the next twin-period pair
above $p$ is `nextTwinStart p` and `nextTwinStart p + 3` (meaning they are twin periods and no
$q$ with $p < q < \mathrm{nextTwinStart}\;p$ forms a twin-period pair $(q, q + 3)$). -/
def NextTwinPeriodConjecture : Prop :=
  ∀ p : ℕ, AreTwinPeriods p (p + 3) →
    AreTwinPeriods (nextTwinStart p) (nextTwinStart p + 3) ∧
    ∀ q : ℕ, p < q → q < nextTwinStart p → ¬ AreTwinPeriods q (q + 3)

/-- Definitional expansion of `NextTwinPeriodConjecture`. -/
theorem nextTwinPeriodConjecture_def :
    NextTwinPeriodConjecture ↔
      ∀ p : ℕ, AreTwinPeriods p (p + 3) →
        AreTwinPeriods (nextTwinStart p) (nextTwinStart p + 3) ∧
        ∀ q : ℕ, p < q → q < nextTwinStart p → ¬ AreTwinPeriods q (q + 3) := Iff.rfl

/-- Explicit verification that $(3, 6)$ is a twin-period pair for RESOCA 115. -/
theorem areTwinPeriods_three_six : AreTwinPeriods 3 6 :=
  ⟨⟨(zeroConfig, zeroConfig), ⟨isFiniteConfig_zero, isFiniteConfig_zero⟩,
      by omega, minimalPeriod_resoca115_zero⟩,
   isPeriod_six, rfl⟩

/-- Explicit verification that $(12, 15)$ equals `(nextTwinStart 3, nextTwinStart 3 + 3)` and
forms a twin-period pair for RESOCA 115. -/
theorem areTwinPeriods_twelve_fifteen :
    AreTwinPeriods (nextTwinStart 3) (nextTwinStart 3 + 3) := by
  have hstart : nextTwinStart 3 = 12 := by decide
  rw [hstart]
  refine ⟨⟨familyOnesPair 1, isFinitePair_familyPair 1 (onesWord 1),
    by omega, minimalPeriod_familyOnesPair_one⟩,
    ⟨(zeroConfig, unitConfig), ⟨isFiniteConfig_zero, isFiniteConfig_unit⟩,
      by omega, minimalPeriod_zero_unit⟩, rfl⟩

/-- If `NextTwinPeriodConjecture` holds, then $9$ is not the minimal period of any finite
configuration pair under RESOCA 115 (since $(3, 6)$ is a twin-period pair, `nextTwinStart 3 = 12`,
and $6 \in \Pi$ would otherwise form an intermediate twin pair $(6, 9)$). -/
theorem not_isPeriod_nine_of_nextTwinPeriodConjecture (h : NextTwinPeriodConjecture) :
    ¬ IsPeriod 9 := by
  intro h9
  have hstep := (h 3 areTwinPeriods_three_six).2 6 (by omega) (by decide)
  exact hstep ⟨isPeriod_six, h9, rfl⟩

/-- `NextTwinPeriodConjecture` implies a negative answer to `AllPositiveMultiplesOfThreeArePeriods`
(via $9 = 3 \cdot 3 \notin \Pi$). -/
theorem not_allPositiveMultiplesOfThree_of_nextTwinPeriodConjecture
    (h : NextTwinPeriodConjecture) :
    ¬ AllPositiveMultiplesOfThreeArePeriods :=
  fun hall ↦ not_isPeriod_nine_of_nextTwinPeriodConjecture h (hall 3 (by omega))

/-! ### Syndeticity and Thickness of $H$ -/

/-- Open question asking whether the reduced period set $H$ is additively syndetic in $\mathbb{N}$
(`Set.IsAddSyndeticSet reducedPeriodSet`). -/
def ReducedPeriodSetSyndeticQuestion : Prop :=
  Set.IsAddSyndeticSet reducedPeriodSet

/-- Definitional expansion of `ReducedPeriodSetSyndeticQuestion`. -/
theorem reducedPeriodSetSyndeticQuestion_def :
    ReducedPeriodSetSyndeticQuestion ↔ Set.IsAddSyndeticSet reducedPeriodSet := Iff.rfl

/-- `ReducedPeriodSetSyndeticQuestion` is equivalent to the bounded-gaps condition: there exists
$B \in \mathbb{N}$ such that every interval $[n, n + B]$ intersects $H$. -/
theorem reducedPeriodSetSyndeticQuestion_iff_bounded_gaps :
    ReducedPeriodSetSyndeticQuestion ↔
      ∃ B : ℕ, ∀ n : ℕ, ∃ m ∈ reducedPeriodSet, n ≤ m ∧ m ≤ n + B := by
  rw [reducedPeriodSetSyndeticQuestion_def, Set.isAddSyndeticSet_iff]
  constructor
  · rintro ⟨F, hF⟩
    rcases F.eq_empty_or_nonempty with rfl | hne
    · obtain ⟨t, ht, _⟩ := hF 0
      exact absurd ht (Finset.notMem_empty t)
    · refine ⟨F.max' hne, fun n ↦ ?_⟩
      obtain ⟨t, ht, hmem⟩ := hF n
      have hle : t ≤ F.max' hne := Finset.le_max' F t ht
      exact ⟨t + n, hmem, by omega, by omega⟩
  · rintro ⟨B, hB⟩
    refine ⟨Finset.range (B + 1), fun n ↦ ?_⟩
    obtain ⟨m, hm, hnm, hmB⟩ := hB n
    refine ⟨m - n, Finset.mem_range.mpr (by omega), ?_⟩
    have heq : m - n + n = m := by omega
    rwa [heq]

/-- Open question asking whether the reduced period set $H$ is additively thick in $\mathbb{N}$
(`Set.IsAddThickSet reducedPeriodSet`). -/
def ReducedPeriodSetThickQuestion : Prop :=
  Set.IsAddThickSet reducedPeriodSet

/-- Definitional expansion of `ReducedPeriodSetThickQuestion`. -/
theorem reducedPeriodSetThickQuestion_def :
    ReducedPeriodSetThickQuestion ↔ Set.IsAddThickSet reducedPeriodSet := Iff.rfl

/-- `ReducedPeriodSetThickQuestion` is equivalent to containing arbitrarily large intervals: for
every $L \in \mathbb{N}$ there exists $n \in \mathbb{N}$ such that $[n, n + L] \subseteq H$. -/
theorem reducedPeriodSetThickQuestion_iff_large_intervals :
    ReducedPeriodSetThickQuestion ↔
      ∀ L : ℕ, ∃ n : ℕ, ∀ j : ℕ, j ≤ L → n + j ∈ reducedPeriodSet := by
  rw [reducedPeriodSetThickQuestion_def, Set.isAddThickSet_iff]
  constructor
  · intro h L
    obtain ⟨n, hn⟩ := h (Finset.range (L + 1))
    refine ⟨n, fun j hj ↦ ?_⟩
    have hmem := hn j (Finset.mem_range.mpr (by omega))
    rwa [add_comm] at hmem
  · intro h F
    rcases F.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, fun t ht ↦ absurd ht (Finset.notMem_empty t)⟩
    · obtain ⟨n, hn⟩ := h (F.max' hne)
      refine ⟨n, fun t ht ↦ ?_⟩
      rw [add_comm]
      exact hn t (Finset.le_max' F t ht)

/-! ### Conjectured Period Formulas for $1(01)^k$ -/

/-- Conjecture stating that for all $i \in \mathbb{N}$, the minimal period of the odd-parameter
configuration `familyAltPair (2 * i + 1)` ($1(01)^{2i+1}$) under RESOCA 115 is
$4^{2i+3} - 1$. -/
def FamilyAltOddPeriodConjecture : Prop :=
  ∀ i : ℕ, Function.minimalPeriod resoca115 (familyAltPair (2 * i + 1)) = 4 ^ (2 * i + 3) - 1

/-- Definitional expansion of `FamilyAltOddPeriodConjecture`. -/
theorem familyAltOddPeriodConjecture_def :
    FamilyAltOddPeriodConjecture ↔
      ∀ i : ℕ, Function.minimalPeriod resoca115 (familyAltPair (2 * i + 1)) = 4 ^ (2 * i + 3) - 1 :=
  Iff.rfl

/-- For every $i \in \mathbb{N}$, $7 \cdot 4^{i + 1} \le 2 \cdot 4^{2 * i + 2}$ and $3$ divides
$2 \cdot 4^{2 * i + 2} - 7 \cdot 4^{i + 1} + 5$, ensuring the subtraction and division by $3$ in
`FamilyAltEvenPeriodConjecture` are exact in $\mathbb{N}$ without truncation. -/
theorem three_dvd_altEvenNumerator (i : ℕ) :
    7 * 4 ^ (i + 1) ≤ 2 * 4 ^ (2 * i + 2) ∧
    3 ∣ (2 * 4 ^ (2 * i + 2) - 7 * 4 ^ (i + 1) + 5) := by
  have hpow : 4 ^ (2 * i + 2) = 4 * 4 ^ i * 4 ^ (i + 1) := by ring
  have h1 : 1 ≤ 4 ^ i := Nat.one_le_pow i 4 (by omega)
  have hle : 7 * 4 ^ (i + 1) ≤ 2 * 4 ^ (2 * i + 2) := by
    rw [hpow]
    have h8 : 7 ≤ 2 * (4 * 4 ^ i) := by omega
    calc
      7 * 4 ^ (i + 1) ≤ (2 * (4 * 4 ^ i)) * 4 ^ (i + 1) := Nat.mul_le_mul_right _ h8
      _ = 2 * (4 * 4 ^ i * 4 ^ (i + 1)) := by ring
  refine ⟨hle, ?_⟩
  have hmod4 : ∀ n : ℕ, 4 ^ n % 3 = 1 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => omega
  have h_sub : (2 * 4 ^ (2 * i + 2) - 7 * 4 ^ (i + 1) + 5) % 3 = 0 := by
    have hA := hmod4 (2 * i + 2)
    have hB := hmod4 (i + 1)
    omega
  exact Nat.dvd_of_mod_eq_zero h_sub

private lemma three_mul_sum_range_pow_four (n : ℕ) :
    3 * ∑ j ∈ Finset.range n, 4 ^ j = 4 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have h1 : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by omega)
    have hpow : 4 ^ (n + 1) = 4 * 4 ^ n := by ring
    omega

private lemma three_mul_sum_Icc_pow_four {a b : ℕ} (hab : a ≤ b + 1) :
    3 * ∑ j ∈ Finset.Icc a b, 4 ^ j = 4 ^ (b + 1) - 4 ^ a := by
  have hunion : Finset.range a ∪ Finset.Icc a b = Finset.range (b + 1) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.range a) (Finset.Icc a b) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_range, Finset.mem_Icc] at hx1 hx2
    omega
  have hsum : (∑ j ∈ Finset.range a, 4 ^ j) + (∑ j ∈ Finset.Icc a b, 4 ^ j) =
      ∑ j ∈ Finset.range (b + 1), 4 ^ j := by
    rw [← Finset.sum_union hdisj, hunion]
  have hA := three_mul_sum_range_pow_four a
  have hB := three_mul_sum_range_pow_four (b + 1)
  have h1a : 1 ≤ 4 ^ a := Nat.one_le_pow a 4 (by omega)
  have hle_pow : 4 ^ a ≤ 4 ^ (b + 1) := Nat.pow_le_pow_right (by omega) hab
  omega

/-- Algebraic verification of the base-$4$ representation derivation for $i \ge 2$:
for $q_i = 3 + 2 \sum_{j=1}^{i-2} 4^j + \sum_{j=i+1}^{2i} 4^j$ (base-$4$ word $1^i 0^2 2^{i-2} 3$),
$8 q_i - 1 = \frac{2 \cdot 4^{2i+2} - 7 \cdot 4^{i+1} + 5}{3}$. -/
theorem altEvenBase4Formula_eq {i : ℕ} (hi : 2 ≤ i) :
    8 * (3 + 2 * (∑ j ∈ Finset.Icc 1 (i - 2), 4 ^ j) +
      ∑ j ∈ Finset.Icc (i + 1) (2 * i), 4 ^ j) - 1 =
      (2 * 4 ^ (2 * i + 2) - 7 * 4 ^ (i + 1) + 5) / 3 := by
  set q := 3 + 2 * (∑ j ∈ Finset.Icc 1 (i - 2), 4 ^ j) +
    ∑ j ∈ Finset.Icc (i + 1) (2 * i), 4 ^ j
  have hs1 : 3 * ∑ j ∈ Finset.Icc 1 (i - 2), 4 ^ j = 4 ^ (i - 1) - 4 := by
    have h := three_mul_sum_Icc_pow_four (a := 1) (b := i - 2) (by omega)
    have hb : i - 2 + 1 = i - 1 := by omega
    rw [hb] at h
    simpa using h
  have hs2 : 3 * ∑ j ∈ Finset.Icc (i + 1) (2 * i), 4 ^ j = 4 ^ (2 * i + 1) - 4 ^ (i + 1) :=
    three_mul_sum_Icc_pow_four (by omega)
  have hpow1 : 4 ^ (i + 1) = 16 * 4 ^ (i - 1) := by
    have heq : i + 1 = (i - 1) + 2 := by omega
    rw [heq]; ring
  have hpow2 : 4 ^ (2 * i + 2) = 4 * 4 ^ (2 * i + 1) := by ring
  have h4ge : 4 ≤ 4 ^ (i - 1) := by
    calc 4 = 4 ^ 1 := rfl
      _ ≤ 4 ^ (i - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hbig : 4 ^ (i + 1) ≤ 4 ^ (2 * i + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3q : 3 * q = 9 + 2 * (4 ^ (i - 1) - 4) + (4 ^ (2 * i + 1) - 4 ^ (i + 1)) := by
    dsimp only [q]
    omega
  have hnum : 3 * (8 * q - 1) = 2 * 4 ^ (2 * i + 2) - 7 * 4 ^ (i + 1) + 5 := by
    omega
  rw [← hnum, Nat.mul_div_right _ (by omega)]

/-- Conjecture stating that for all $i \in \mathbb{N}$, the minimal period of the even-parameter
configuration `familyAltPair (2 * i)` ($1(01)^{2i}$) under RESOCA 115 equals
$\frac{2 \cdot 4^{2i+2} - 7 \cdot 4^{i+1} + 5}{3}$. -/
def FamilyAltEvenPeriodConjecture : Prop :=
  ∀ i : ℕ,
    Function.minimalPeriod resoca115 (familyAltPair (2 * i)) =
      (2 * 4 ^ (2 * i + 2) - 7 * 4 ^ (i + 1) + 5) / 3

/-- Definitional expansion of `FamilyAltEvenPeriodConjecture`. -/
theorem familyAltEvenPeriodConjecture_def :
    FamilyAltEvenPeriodConjecture ↔
      ∀ i : ℕ,
        Function.minimalPeriod resoca115 (familyAltPair (2 * i)) =
          (2 * 4 ^ (2 * i + 2) - 7 * 4 ^ (i + 1) + 5) / 3 :=
  Iff.rfl

end Papers.arxiv_2606_13159
