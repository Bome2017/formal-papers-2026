module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kai Liang, "Infinite Subtraction Games with Periodic Outcomes and Aperiodic SG Values",
arXiv:2608.17654 (revised August 2026 preprint), https://arxiv.org/abs/2608.17654.
Original paper copyright (c) 2026 Kai Liang, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
definitions, statements, and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2608_17654.MainProposition

/-!
# Period-Ratio Families, Bounded Aperiodic SG Sequences, and Uncountability Corollaries

This module formalizes the two-part main corollary and its constructive and cardinality refinements
from Section 4 of Kai Liang, *Infinite Subtraction Games with Periodic Outcomes and Aperiodic SG
Values* (`arXiv:2608.17654`, revised August 2026 preprint, lines 319–337), built over
`Papers.arxiv_2608_17654.MainProposition`.

1. **Corollary Part (1) — Prescribed Sprague–Grundy-to-outcome period ratio $k \ge 1$**:
   for $k \ge 1$ and $p \in (3\mathbb{N} + 1)^{>10}$, defines the congruence tail
   `periodicTailSet k p` ($(3k\mathbb{N} + 1)^{>p}$) and the subtraction set
   `periodicFamilySubSet k p` ($S = \{1, 4, 5, 10\} \cup (3k\mathbb{N} + 1)^{>p}$), proves the
   prefix/tail identities $S^{\le p} = \{1, 4, 5, 10\}$ and $S^{>p} = (3k\mathbb{N} + 1)^{>p}$,
   establishes exact minimal eventual outcome period `3` and Sprague–Grundy period `3 * k` (from
   preperiod `p + 7`), shows that varying $p \in (3\mathbb{N} + 1)^{>10}$ yields infinitely many
   distinct sets (`infinite_image_periodicFamilySubSet`), and deduces both set-level and
   `Digraph ℕ`-level infinitude (`corollary_part_one`, `corollary_part_one_digraph`) together with
   the concrete witness $k = 2, p = 13$ (`periodicFamilySubSet_two_thirteen_witness`).
2. **Corollary Part (2) — Periodic outcomes with bounded aperiodic Sprague–Grundy sequences**:
   packages the general sufficient condition `periodic_outcome_and_aperiodic_sg_of_specialSubSet`
   for any infinite $S^{>10} \subseteq (3\mathbb{N} + 1)^{>10}$ with aperiodic Boolean indicator,
   constructs an explicit injective countable family `dyadicTailSubSet` generalizing Example 3.1
   via unbounded dyadic gaps, and builds an injective continuum family `cantorSubSet : Set ℕ →
   Set ℕ` to prove uncountability (`corollary_part_two_uncountable`) and infinitude
   (`corollary_part_two_bounded`, `corollary_part_two`) on both subtraction sets and subtraction
   game digraphs (`corollary_part_two_digraph`, `corollary_part_two_digraph_uncountable`).

## Main declarations

- `Papers.arxiv_2608_17654.periodicTailSet`,
  `Papers.arxiv_2608_17654.periodicTailSet_eq_natSetGt`,
  `Papers.arxiv_2608_17654.periodicFamilySubSet`,
  `Papers.arxiv_2608_17654.periodicTailSet_subset_modOneGtTen`,
  `Papers.arxiv_2608_17654.periodicTailSet_infinite`,
  `Papers.arxiv_2608_17654.periodicFamilySubSet_infinite`,
  `Papers.arxiv_2608_17654.periodicFamilySubSet_pos`,
  `Papers.arxiv_2608_17654.periodicFamilySubSet_le_eq`,
  `Papers.arxiv_2608_17654.periodicFamilySubSet_gt_eq`
- `Papers.arxiv_2608_17654.minimalEventualPeriod_subtractionOutcome_periodicFamilySubSet`,
  `Papers.arxiv_2608_17654.isEventuallyPeriodicFrom_setIndicatorBool_periodicTailSet`,
  `Papers.arxiv_2608_17654.minimalEventualPeriod_setIndicatorBool_periodicTailSet`,
  `Papers.arxiv_2608_17654.isEventuallyPeriodicFrom_subtractionSG_periodicFamilySubSet`,
  `Papers.arxiv_2608_17654.isEventuallyPeriodicSeq_subtractionSG_periodicFamilySubSet`,
  `Papers.arxiv_2608_17654.minimalEventualPeriod_subtractionSG_periodicFamilySubSet`,
  `Papers.arxiv_2608_17654.infinite_image_periodicFamilySubSet`,
  `Papers.arxiv_2608_17654.corollary_part_one`,
  `Papers.arxiv_2608_17654.corollary_part_one_digraph`,
  `Papers.arxiv_2608_17654.periodicFamilySubSet_two_thirteen_witness`
- `Papers.arxiv_2608_17654.periodic_outcome_and_aperiodic_sg_of_specialSubSet`,
  `Papers.arxiv_2608_17654.dyadicTailSubSet`,
  `Papers.arxiv_2608_17654.dyadicTailSubSet_zero_eq`,
  `Papers.arxiv_2608_17654.dyadicTailSubSet_injective`,
  `Papers.arxiv_2608_17654.periodic_outcome_and_aperiodic_sg_dyadicTailSubSet`
- `Papers.arxiv_2608_17654.cantorTailSet`,
  `Papers.arxiv_2608_17654.cantorSubSet`,
  `Papers.arxiv_2608_17654.cantorSubSet_pos`,
  `Papers.arxiv_2608_17654.cantorSubSet_infinite`,
  `Papers.arxiv_2608_17654.cantorSubSet_injective`,
  `Papers.arxiv_2608_17654.countable_setOf_isEventuallyPeriodicSeq_cantorTailSet`,
  `Papers.arxiv_2608_17654.corollary_part_two_uncountable`,
  `Papers.arxiv_2608_17654.corollary_part_two_uncountable'`,
  `Papers.arxiv_2608_17654.corollary_part_two_bounded`,
  `Papers.arxiv_2608_17654.corollary_part_two`,
  `Papers.arxiv_2608_17654.corollary_part_two_bounded_digraph`,
  `Papers.arxiv_2608_17654.corollary_part_two_bounded_digraph_uncountable`,
  `Papers.arxiv_2608_17654.corollary_part_two_digraph`,
  `Papers.arxiv_2608_17654.corollary_part_two_digraph_uncountable`

## Source correspondence

- Section 4, Corollary (1) and proof (`main_preprint.tex` lines 319–321, 326–333):
  `periodicTailSet`, `periodicFamilySubSet`, `periodicFamilySubSet_le_eq`,
  `periodicFamilySubSet_gt_eq`, `minimalEventualPeriod_subtractionOutcome_periodicFamilySubSet`,
  `minimalEventualPeriod_subtractionSG_periodicFamilySubSet`,
  `infinite_image_periodicFamilySubSet`, `corollary_part_one`, `corollary_part_one_digraph`.
- Section 4, Corollary (2) and proof (`main_preprint.tex` lines 322–323, 335–337):
  `periodic_outcome_and_aperiodic_sg_of_specialSubSet`, `dyadicTailSubSet`, `cantorTailSet`,
  `cantorSubSet`, `corollary_part_two_uncountable`, `corollary_part_two_bounded`,
  `corollary_part_two`, `corollary_part_two_digraph`, `corollary_part_two_digraph_uncountable`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_17654

open Combinatorics

/-! ### 1. Corollary Part (1): Periodic outcome and Sprague–Grundy sequences with ratio `k` -/

section CorollaryPartOne

/-- Congruence upper-tail set $(3k\mathbb{N} + 1)^{>p} = \{n \in \mathbb{N} \mid p < n \wedge
n \bmod (3k) = 1\}$. -/
def periodicTailSet (k p : ℕ) : Set ℕ :=
  {n : ℕ | p < n ∧ n % (3 * k) = 1}

/-- Definitional unfolding of `periodicTailSet`. -/
theorem periodicTailSet_def (k p : ℕ) :
    periodicTailSet k p = {n : ℕ | p < n ∧ n % (3 * k) = 1} := rfl

@[simp, grind =]
theorem mem_periodicTailSet_iff {k p n : ℕ} :
    n ∈ periodicTailSet k p ↔ p < n ∧ n % (3 * k) = 1 := Iff.rfl

/-- Explicit multiple-of-`3 * k` characterization of `periodicTailSet k p` when `1 ≤ k`. -/
theorem mem_periodicTailSet_iff_exists {k p n : ℕ} (hk : 1 ≤ k) :
    n ∈ periodicTailSet k p ↔ p < n ∧ ∃ m : ℕ, n = 3 * k * m + 1 := by
  rw [mem_periodicTailSet_iff]
  constructor
  · rintro ⟨hpn, hmod⟩
    refine ⟨hpn, n / (3 * k), ?_⟩
    have hdiv := Nat.div_add_mod n (3 * k)
    omega
  · rintro ⟨hpn, m, rfl⟩
    refine ⟨hpn, ?_⟩
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

/-- Set-algebra representation of `periodicTailSet k p` as $(3k\mathbb{N} + 1)^{>p}$ when
`1 ≤ k`. -/
theorem periodicTailSet_eq_natSetGt {k : ℕ} (hk : 1 ≤ k) (p : ℕ) :
    periodicTailSet k p = natSetGt (natSetAdd (natSetScale (3 * k) Set.univ) 1) p := by
  ext n
  rw [mem_periodicTailSet_iff_exists hk, mem_natSetGt_iff, mem_natSetAdd_iff]
  constructor
  · rintro ⟨hpn, m, rfl⟩
    exact ⟨⟨3 * k * m, mem_natSetScale_iff.mpr ⟨m, Set.mem_univ m, rfl⟩, rfl⟩, hpn⟩
  · rintro ⟨⟨_, hm, rfl⟩, hpn⟩
    rcases mem_natSetScale_iff.mp hm with ⟨m, -, rfl⟩
    exact ⟨hpn, m, rfl⟩

/-- Infinite subtraction set $S = \{1, 4, 5, 10\} \cup (3k\mathbb{N} + 1)^{>p}$ realizing
Sprague–Grundy period `3 * k` and outcome period `3`. -/
def periodicFamilySubSet (k p : ℕ) : Set ℕ :=
  specialSubSet (periodicTailSet k p)

/-- Definitional unfolding of `periodicFamilySubSet`. -/
theorem periodicFamilySubSet_def (k p : ℕ) :
    periodicFamilySubSet k p = specialSubSet (periodicTailSet k p) := rfl

@[simp, grind =]
theorem mem_periodicFamilySubSet_iff {k p s : ℕ} :
    s ∈ periodicFamilySubSet k p ↔
      s = 1 ∨ s = 4 ∨ s = 5 ∨ s = 10 ∨ (p < s ∧ s % (3 * k) = 1) := by
  rw [periodicFamilySubSet_def, mem_specialSubSet_iff, mem_periodicTailSet_iff]

/-- Whenever `1 ≤ k` and `10 ≤ p`, every element of `periodicTailSet k p` belongs to
`modOneGtTen`. -/
theorem periodicTailSet_subset_modOneGtTen {k p : ℕ} (hk : 1 ≤ k) (hp : 10 ≤ p) :
    periodicTailSet k p ⊆ modOneGtTen := by
  intro n hn
  rcases (mem_periodicTailSet_iff_exists hk).mp hn with ⟨hpn, m, rfl⟩
  rw [Nat.mul_assoc] at hpn
  rw [mem_modOneGtTen_iff, Nat.mul_assoc]
  exact ⟨by omega, by omega⟩

/-- For every `k ≥ 1` and `p : ℕ`, the upper-tail set `periodicTailSet k p` is infinite. -/
theorem periodicTailSet_infinite {k p : ℕ} (hk : 1 ≤ k) :
    (periodicTailSet k p).Infinite := by
  let f : ℕ → ℕ := fun m ↦ 3 * k * (m + p + 1) + 1
  have hf_inj : Function.Injective f := by
    intro a b hab
    dsimp only [f] at hab
    have hmul : 3 * k * (a + p + 1) = 3 * k * (b + p + 1) := by omega
    have hpos : 0 < 3 * k := by omega
    have heq := Nat.eq_of_mul_eq_mul_left hpos hmul
    omega
  refine (Set.infinite_range_of_injective hf_inj).mono ?_
  rintro _ ⟨m, rfl⟩
  rw [mem_periodicTailSet_iff_exists hk]
  have hge : 1 * (m + p + 1) ≤ 3 * k * (m + p + 1) :=
    Nat.mul_le_mul_right (m + p + 1) (by omega)
  exact ⟨by dsimp only [f]; omega, m + p + 1, rfl⟩

/-- For every `k ≥ 1` and `p : ℕ`, the subtraction set `periodicFamilySubSet k p` is infinite. -/
theorem periodicFamilySubSet_infinite {k p : ℕ} (hk : 1 ≤ k) :
    (periodicFamilySubSet k p).Infinite := by
  rw [periodicFamilySubSet_def, specialSubSet_infinite_iff]
  exact periodicTailSet_infinite hk

/-- When `1 ≤ k` and `p ∈ modOneGtTen`, every element of `periodicFamilySubSet k p` is strictly
positive. -/
theorem periodicFamilySubSet_pos {k p : ℕ} (hk : 1 ≤ k) (hp : p ∈ modOneGtTen) :
    ∀ s ∈ periodicFamilySubSet k p, 0 < s := by
  rw [periodicFamilySubSet_def]
  exact specialSubSet_pos
    (periodicTailSet_subset_modOneGtTen hk (mem_modOneGtTen_iff.mp hp).1.le)

/-- Prefix truncation identity $\{s \in \mathrm{periodicFamilySubSet}(k, p) \mid s \le p\} =
\{1, 4, 5, 10\}$ for `p ∈ modOneGtTen`. -/
theorem periodicFamilySubSet_le_eq {k p : ℕ} (hp : p ∈ modOneGtTen) :
    {s ∈ periodicFamilySubSet k p | s ≤ p} = {1, 4, 5, 10} := by
  have hp10 : 10 < p := (mem_modOneGtTen_iff.mp hp).1
  ext s
  simp only [Set.mem_ofPred_eq, mem_periodicFamilySubSet_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  omega

/-- Strict upper-tail identity $\mathrm{periodicFamilySubSet}(k, p)^{>p} = (3k\mathbb{N} + 1)^{>p}$
for `p ∈ modOneGtTen`. -/
theorem periodicFamilySubSet_gt_eq {k p : ℕ} (hp : p ∈ modOneGtTen) :
    natSetGt (periodicFamilySubSet k p) p = periodicTailSet k p := by
  have hp10 : 10 < p := (mem_modOneGtTen_iff.mp hp).1
  ext s
  simp only [mem_natSetGt_iff, mem_periodicFamilySubSet_iff, mem_periodicTailSet_iff]
  omega

/-- For `1 ≤ k` and `p ∈ modOneGtTen`, the outcome sequence of `periodicFamilySubSet k p` is
eventually periodic. -/
theorem isEventuallyPeriodicSeq_subtractionOutcome_periodicFamilySubSet {k p : ℕ}
    (hk : 1 ≤ k) (hp : p ∈ modOneGtTen) :
    Function.IsEventuallyPeriodicSeq (subtractionOutcome (periodicFamilySubSet k p)) := by
  rw [periodicFamilySubSet_def]
  exact isEventuallyPeriodicSeq_subtractionOutcome_specialSubSet
    (periodicTailSet_subset_modOneGtTen hk (mem_modOneGtTen_iff.mp hp).1.le)

/-- For `1 ≤ k` and `p ∈ modOneGtTen`, the minimal eventual period of
`subtractionOutcome (periodicFamilySubSet k p)` is `3`. -/
theorem minimalEventualPeriod_subtractionOutcome_periodicFamilySubSet {k p : ℕ}
    (hk : 1 ≤ k) (hp : p ∈ modOneGtTen) :
    Function.minimalEventualPeriod (subtractionOutcome (periodicFamilySubSet k p)) = 3 := by
  rw [periodicFamilySubSet_def]
  exact minimalEventualPeriod_subtractionOutcome_specialSubSet
    (periodicTailSet_subset_modOneGtTen hk (mem_modOneGtTen_iff.mp hp).1.le)

/-- For `1 ≤ k`, the Boolean indicator `setIndicatorBool (periodicTailSet k p)` is eventually
periodic from preperiod `p + 1` with period `3 * k`. -/
theorem isEventuallyPeriodicFrom_setIndicatorBool_periodicTailSet {k p : ℕ} (hk : 1 ≤ k) :
    Function.IsEventuallyPeriodicFrom (setIndicatorBool (periodicTailSet k p))
      (p + 1) (3 * k) := by
  rw [Function.isEventuallyPeriodicFrom_iff]
  refine ⟨by omega, fun i hi ↦ ?_⟩
  rw [Bool.eq_iff_iff, setIndicatorBool_eq_true_iff, setIndicatorBool_eq_true_iff,
    mem_periodicTailSet_iff, mem_periodicTailSet_iff, Nat.add_mod_right]
  exact ⟨fun ⟨_, hmod⟩ ↦ ⟨by omega, hmod⟩, fun ⟨_, hmod⟩ ↦ ⟨by omega, hmod⟩⟩

/-- For `1 ≤ k`, the minimal eventual period of `setIndicatorBool (periodicTailSet k p)` is
`3 * k`. -/
theorem minimalEventualPeriod_setIndicatorBool_periodicTailSet {k p : ℕ} (hk : 1 ≤ k) :
    Function.minimalEventualPeriod (setIndicatorBool (periodicTailSet k p)) = 3 * k := by
  set a := setIndicatorBool (periodicTailSet k p)
  have hper : Function.IsEventuallyPeriodicFrom a (p + 1) (3 * k) :=
    isEventuallyPeriodicFrom_setIndicatorBool_periodicTailSet hk
  have ha : Function.IsEventuallyPeriodicSeq a := hper.isEventuallyPeriodicSeq
  have hle : Function.minimalEventualPeriod a ≤ 3 * k := Function.minimalEventualPeriod_le hper
  obtain ⟨q, hq⟩ := Function.exists_isEventuallyPeriodicFrom_minimalEventualPeriod ha
  rw [Function.isEventuallyPeriodicFrom_iff] at hq
  rcases hq with ⟨ht_pos, hq_step⟩
  let i : ℕ := 3 * k * (q + p + 1) + 1
  have hmul_ge : 3 * (q + p + 1) ≤ 3 * k * (q + p + 1) :=
    Nat.mul_le_mul_right (q + p + 1) (by omega)
  have hi_mem : i ∈ periodicTailSet k p :=
    (mem_periodicTailSet_iff_exists hk).mpr ⟨by dsimp only [i]; omega, q + p + 1, rfl⟩
  have hit_true : a (i + Function.minimalEventualPeriod a) = true := by
    rw [hq_step i (by dsimp only [i]; omega)]
    exact setIndicatorBool_of_mem hi_mem
  have hit_mem : i + Function.minimalEventualPeriod a ∈ periodicTailSet k p :=
    setIndicatorBool_eq_true_iff.mp hit_true
  rcases (mem_periodicTailSet_iff_exists hk).mp hit_mem with ⟨-, m, hm⟩
  dsimp only [i] at hm
  have hlt_m : q + p + 1 < m := by
    by_contra hnot
    have hm_le : 3 * k * m ≤ 3 * k * (q + p + 1) :=
      Nat.mul_le_mul_left (3 * k) (Nat.not_lt.mp hnot)
    omega
  have hm_ge : 3 * k * (q + p + 1 + 1) ≤ 3 * k * m :=
    Nat.mul_le_mul_left (3 * k) hlt_m
  have hge : 3 * k ≤ Function.minimalEventualPeriod a := by
    rw [Nat.mul_add, Nat.mul_one] at hm_ge
    omega
  exact le_antisymm hle hge

/-- For `1 ≤ k` and `p ∈ modOneGtTen`, the Sprague–Grundy sequence
`subtractionSG (periodicFamilySubSet k p)` is eventually periodic from preperiod `p + 7` with
period `3 * k`. -/
theorem isEventuallyPeriodicFrom_subtractionSG_periodicFamilySubSet {k p : ℕ}
    (hk : 1 ≤ k) (hp : p ∈ modOneGtTen) :
    Function.IsEventuallyPeriodicFrom (subtractionSG (periodicFamilySubSet k p))
      (p + 7) (3 * k) := by
  have hp10 : 10 < p := (mem_modOneGtTen_iff.mp hp).1
  have hSgt := periodicTailSet_subset_modOneGtTen hk hp10.le
  have hsg := isEventuallyPeriodicFrom_subtractionSG_specialSubSet_of_dvd hSgt
    (isEventuallyPeriodicFrom_setIndicatorBool_periodicTailSet (p := p) hk)
    (Nat.dvd_mul_right 3 k)
  have hmax : max (p + 1 + 6) 17 = p + 7 := by omega
  rw [periodicFamilySubSet_def, ← hmax]
  exact hsg

/-- For `1 ≤ k` and `p ∈ modOneGtTen`, the Sprague–Grundy sequence
`subtractionSG (periodicFamilySubSet k p)` is eventually periodic. -/
theorem isEventuallyPeriodicSeq_subtractionSG_periodicFamilySubSet {k p : ℕ}
    (hk : 1 ≤ k) (hp : p ∈ modOneGtTen) :
    Function.IsEventuallyPeriodicSeq (subtractionSG (periodicFamilySubSet k p)) :=
  (isEventuallyPeriodicFrom_subtractionSG_periodicFamilySubSet hk hp).isEventuallyPeriodicSeq

/-- For `1 ≤ k` and `p ∈ modOneGtTen`, the minimal eventual period of
`subtractionSG (periodicFamilySubSet k p)` is `3 * k`. -/
theorem minimalEventualPeriod_subtractionSG_periodicFamilySubSet {k p : ℕ}
    (hk : 1 ≤ k) (hp : p ∈ modOneGtTen) :
    Function.minimalEventualPeriod (subtractionSG (periodicFamilySubSet k p)) = 3 * k := by
  rw [periodicFamilySubSet_def,
    minimalEventualPeriod_subtractionSG_specialSubSet
      (periodicTailSet_subset_modOneGtTen hk (mem_modOneGtTen_iff.mp hp).1.le),
    minimalEventualPeriod_setIndicatorBool_periodicTailSet hk]
  exact Nat.dvd_antisymm
    (Nat.lcm_dvd (Nat.dvd_mul_right 3 k) (dvd_refl (3 * k)))
    (Nat.dvd_lcm_right 3 (3 * k))

/-- Varying the threshold `p ∈ modOneGtTen` yields infinitely many distinct subtraction sets
`periodicFamilySubSet k p` for every fixed `k ≥ 1`. -/
theorem infinite_image_periodicFamilySubSet {k : ℕ} (hk : 1 ≤ k) :
    (periodicFamilySubSet k '' modOneGtTen).Infinite := by
  let q : ℕ → ℕ := fun m ↦ 3 * k * (m + 4) + 1
  have hq_mem : ∀ m : ℕ, q m ∈ modOneGtTen := by
    intro m
    rw [mem_modOneGtTen_iff]
    have hge : 3 * (m + 4) ≤ 3 * k * (m + 4) := Nat.mul_le_mul_right (m + 4) (by omega)
    have hmod : (3 * (k * (m + 4)) + 1) % 3 = 1 := by omega
    refine ⟨by dsimp only [q]; omega, ?_⟩
    simpa only [q, Nat.mul_assoc] using hmod
  have hlt_ne : ∀ {m₁ m₂ : ℕ}, m₁ < m₂ →
      periodicFamilySubSet k (q m₁) ≠ periodicFamilySubSet k (q m₂) := by
    intro m₁ m₂ hm heq
    have hq_lt : q m₁ < q m₂ := by
      dsimp only [q]
      have hmul : 3 * k * (m₁ + 4) < 3 * k * (m₂ + 4) :=
        Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      omega
    have hmem₁ : q m₂ ∈ periodicFamilySubSet k (q m₁) := by
      rw [periodicFamilySubSet_def, mem_specialSubSet_iff]
      refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
      exact (mem_periodicTailSet_iff_exists hk).mpr ⟨hq_lt, m₂ + 4, rfl⟩
    rw [heq, mem_periodicFamilySubSet_iff] at hmem₁
    have hgt10 : 10 < q m₂ := (mem_modOneGtTen_iff.mp (hq_mem m₂)).1
    omega
  have hinj : Function.Injective (fun m : ℕ ↦ periodicFamilySubSet k (q m)) := by
    intro m₁ m₂ heq
    rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
    · exact (hlt_ne hlt heq).elim
    · rfl
    · exact (hlt_ne hgt heq.symm).elim
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨m, rfl⟩
  exact ⟨q m, hq_mem m, rfl⟩

/-- **Infinitely many infinite subtraction sets with prescribed SG-to-outcome period ratio**: for
every `k ≥ 1`, there exist infinitely many infinite positive subtraction sets `S ⊆ ℕ` whose outcome
sequence and Sprague–Grundy sequence are both eventually periodic with Sprague–Grundy period equal
to `k` times the outcome period. -/
theorem corollary_part_one {k : ℕ} (hk : 1 ≤ k) :
    {S : Set ℕ | (∀ s ∈ S, 0 < s) ∧ S.Infinite ∧
      Function.IsEventuallyPeriodicSeq (subtractionOutcome S) ∧
      Function.IsEventuallyPeriodicSeq (subtractionSG S) ∧
      Function.minimalEventualPeriod (subtractionSG S) =
        k * Function.minimalEventualPeriod (subtractionOutcome S)}.Infinite := by
  refine (infinite_image_periodicFamilySubSet hk).mono ?_
  rintro _ ⟨p, hp, rfl⟩
  refine ⟨periodicFamilySubSet_pos hk hp, periodicFamilySubSet_infinite hk,
    isEventuallyPeriodicSeq_subtractionOutcome_periodicFamilySubSet hk hp,
    isEventuallyPeriodicSeq_subtractionSG_periodicFamilySubSet hk hp, ?_⟩
  rw [minimalEventualPeriod_subtractionSG_periodicFamilySubSet hk hp,
    minimalEventualPeriod_subtractionOutcome_periodicFamilySubSet hk hp, Nat.mul_comm]

/-- **Infinitely many infinite subtraction game digraphs with prescribed SG-to-outcome period
ratio**: for every `k ≥ 1`, there exist infinitely many distinct infinite subtraction game digraphs
on `ℕ` whose outcome sequence and Sprague–Grundy sequence are both eventually periodic with
Sprague–Grundy period `k` times the outcome period. -/
theorem corollary_part_one_digraph {k : ℕ} (hk : 1 ≤ k) :
    {G : Digraph ℕ | ∃ S : Set ℕ, (∀ s ∈ S, 0 < s) ∧ S.Infinite ∧
      G = subtractionDigraph S ∧
      Function.IsEventuallyPeriodicSeq (subtractionOutcome S) ∧
      Function.IsEventuallyPeriodicSeq (subtractionSG S) ∧
      Function.minimalEventualPeriod (subtractionSG S) =
        k * Function.minimalEventualPeriod (subtractionOutcome S)}.Infinite := by
  set fam := {S : Set ℕ | (∀ s ∈ S, 0 < s) ∧ S.Infinite ∧
    Function.IsEventuallyPeriodicSeq (subtractionOutcome S) ∧
    Function.IsEventuallyPeriodicSeq (subtractionSG S) ∧
    Function.minimalEventualPeriod (subtractionSG S) =
      k * Function.minimalEventualPeriod (subtractionOutcome S)}
  have hinj : Set.InjOn subtractionDigraph fam := fun S₁ hS₁ S₂ hS₂ heq ↦
    (subtractionDigraph_eq_iff hS₁.1 hS₂.1).mp heq
  refine ((corollary_part_one hk).image hinj).mono ?_
  rintro _ ⟨S, hS, rfl⟩
  exact ⟨S, hS.1, hS.2.1, rfl, hS.2.2⟩

/-- Concrete intended-domain witness (`k = 2`, `p = 13`): `periodicFamilySubSet 2 13` is an
infinite positive subtraction set whose outcome sequence has minimal eventual period `3` and whose
Sprague–Grundy sequence has minimal eventual period `6`. -/
theorem periodicFamilySubSet_two_thirteen_witness :
    (∀ s ∈ periodicFamilySubSet 2 13, 0 < s) ∧
      (periodicFamilySubSet 2 13).Infinite ∧
      Function.IsEventuallyPeriodicSeq (subtractionOutcome (periodicFamilySubSet 2 13)) ∧
      Function.IsEventuallyPeriodicSeq (subtractionSG (periodicFamilySubSet 2 13)) ∧
      Function.minimalEventualPeriod (subtractionOutcome (periodicFamilySubSet 2 13)) = 3 ∧
      Function.minimalEventualPeriod (subtractionSG (periodicFamilySubSet 2 13)) = 6 := by
  have hk : 1 ≤ 2 := by decide
  have hp : (13 : ℕ) ∈ modOneGtTen := by
    rw [mem_modOneGtTen_iff]
    decide
  exact ⟨periodicFamilySubSet_pos hk hp, periodicFamilySubSet_infinite hk,
    isEventuallyPeriodicSeq_subtractionOutcome_periodicFamilySubSet hk hp,
    isEventuallyPeriodicSeq_subtractionSG_periodicFamilySubSet hk hp,
    minimalEventualPeriod_subtractionOutcome_periodicFamilySubSet hk hp,
    minimalEventualPeriod_subtractionSG_periodicFamilySubSet hk hp⟩

end CorollaryPartOne

/-! ### 2. Corollary Part (2): Periodic outcomes with bounded aperiodic Sprague–Grundy values -/

section CorollaryPartTwo

/-- Sufficient condition for periodic outcomes with bounded aperiodic Sprague–Grundy values: for any
infinite `Sgt ⊆ modOneGtTen` whose Boolean indicator `setIndicatorBool Sgt` is not eventually
periodic, `specialSubSet Sgt` is an infinite positive subtraction set with eventually periodic
outcome sequence of minimal period `3`, Sprague–Grundy values uniformly bounded by `4`, and
aperiodic Sprague–Grundy sequence. -/
theorem periodic_outcome_and_aperiodic_sg_of_specialSubSet {Sgt : Set ℕ}
    (hSgt : Sgt ⊆ modOneGtTen) (hinf : Sgt.Infinite)
    (hap : ¬ Function.IsEventuallyPeriodicSeq (setIndicatorBool Sgt)) :
    (∀ s ∈ specialSubSet Sgt, 0 < s) ∧
      (specialSubSet Sgt).Infinite ∧
      Function.IsEventuallyPeriodicSeq (subtractionOutcome (specialSubSet Sgt)) ∧
      Function.minimalEventualPeriod (subtractionOutcome (specialSubSet Sgt)) = 3 ∧
      (∀ u : ℕ, subtractionSG (specialSubSet Sgt) u ≤ 4) ∧
      ¬ Function.IsEventuallyPeriodicSeq (subtractionSG (specialSubSet Sgt)) :=
  ⟨specialSubSet_pos hSgt,
    specialSubSet_infinite_iff.mpr hinf,
    isEventuallyPeriodicSeq_subtractionOutcome_specialSubSet hSgt,
    minimalEventualPeriod_subtractionOutcome_specialSubSet hSgt,
    subtractionSG_specialSubSet_le_four hSgt,
    mt (isEventuallyPeriodicSeq_subtractionSG_specialSubSet_iff hSgt).mp hap⟩

/-- Explicit countable family of infinite subtraction sets adjoining the sparse dyadic tail
$\{3 \cdot 2^p - 2 \mid p \ge m + 3\}$ to $\{1, 4, 5, 10\}$. -/
def dyadicTailSubSet (m : ℕ) : Set ℕ :=
  specialSubSet {n : ℕ | ∃ p ≥ m + 3, n = 3 * 2 ^ p - 2}

/-- Definitional unfolding of `dyadicTailSubSet`. -/
theorem dyadicTailSubSet_def (m : ℕ) :
    dyadicTailSubSet m = specialSubSet {n : ℕ | ∃ p ≥ m + 3, n = 3 * 2 ^ p - 2} := rfl

@[simp, grind =]
theorem mem_dyadicTailSubSet_iff {m s : ℕ} :
    s ∈ dyadicTailSubSet m ↔
      s = 1 ∨ s = 4 ∨ s = 5 ∨ s = 10 ∨ ∃ p ≥ m + 3, s = 3 * 2 ^ p - 2 := by
  rw [dyadicTailSubSet_def, mem_specialSubSet_iff]
  rfl

/-- At `m = 0`, `dyadicTailSubSet 0` equals `{5} ∪ {n : ℕ | ∃ p : ℕ, n = 3 * 2 ^ p - 2}`. -/
theorem dyadicTailSubSet_zero_eq :
    dyadicTailSubSet 0 = {5} ∪ {n : ℕ | ∃ p : ℕ, n = 3 * 2 ^ p - 2} := by
  ext s
  rw [mem_dyadicTailSubSet_iff, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  constructor
  · rintro (rfl | rfl | rfl | rfl | ⟨p, _, rfl⟩)
    · exact Or.inr ⟨0, rfl⟩
    · exact Or.inr ⟨1, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨2, rfl⟩
    · exact Or.inr ⟨p, rfl⟩
  · rintro (rfl | ⟨p, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · rcases lt_or_ge p 3 with hp | hp
      · interval_cases p <;> simp
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨p, hp, rfl⟩)))

private lemma dyadicTail_subset_modOneGtTen (m : ℕ) :
    {n : ℕ | ∃ p ≥ m + 3, n = 3 * 2 ^ p - 2} ⊆ modOneGtTen := by
  rintro n ⟨p, hp, rfl⟩
  have hpow8 : 8 ≤ 2 ^ p :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ p)
  rw [mem_modOneGtTen_iff]
  refine ⟨by omega, ?_⟩
  have hrewrite : 3 * 2 ^ p - 2 = 3 * (2 ^ p - 1) + 1 := by omega
  omega

private lemma dyadicTail_infinite (m : ℕ) :
    {n : ℕ | ∃ p ≥ m + 3, n = 3 * 2 ^ p - 2}.Infinite := by
  let g : ℕ → ℕ := fun k ↦ 3 * 2 ^ (k + m + 3) - 2
  have hg_sm : StrictMono g := by
    intro a b hab
    dsimp only [g]
    have hlt : 2 ^ (a + m + 3) < 2 ^ (b + m + 3) :=
      Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
    have ha8 : 8 ≤ 2 ^ (a + m + 3) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ a + m + 3)
    omega
  refine (Set.infinite_range_of_injective hg_sm.injective).mono ?_
  rintro _ ⟨k, rfl⟩
  exact ⟨k + m + 3, by omega, rfl⟩

private lemma not_isEventuallyPeriodicSeq_setIndicatorBool_dyadicTail (m : ℕ) :
    ¬ Function.IsEventuallyPeriodicSeq
      (setIndicatorBool {n : ℕ | ∃ p ≥ m + 3, n = 3 * 2 ^ p - 2}) := by
  refine not_isEventuallyPeriodicSeq_setIndicatorBool_of_unbounded_gaps
    (dyadicTail_infinite m) fun G ↦ ?_
  let P : ℕ := G + m + 3
  have hP8 : 8 ≤ 2 ^ P :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by dsimp only [P]; omega : 3 ≤ P)
  have hG_lt : G < 2 ^ P :=
    lt_of_lt_of_le Nat.lt_two_pow_self
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by dsimp only [P]; omega : G ≤ P))
  refine ⟨3 * 2 ^ P - 1, fun j hj ⟨p, _, hp_eq⟩ ↦ ?_⟩
  rcases le_or_gt p P with hle | hgt
  · have hpow_le : 2 ^ p ≤ 2 ^ P := Nat.pow_le_pow_right (by decide : 0 < 2) hle
    omega
  · have hpow_ge : 2 * 2 ^ P ≤ 2 ^ p := by
      have h1 : 2 ^ (P + 1) ≤ 2 ^ p := Nat.pow_le_pow_right (by decide : 0 < 2) hgt
      have h2 : 2 ^ (P + 1) = 2 * 2 ^ P := by ring
      omega
    omega

/-- The countable family `dyadicTailSubSet : ℕ → Set ℕ` is injective. -/
theorem dyadicTailSubSet_injective : Function.Injective dyadicTailSubSet := by
  have hlt_ne : ∀ {m₁ m₂ : ℕ}, m₁ < m₂ → dyadicTailSubSet m₁ ≠ dyadicTailSubSet m₂ := by
    intro m₁ m₂ hm heq
    let x : ℕ := 3 * 2 ^ (m₁ + 3) - 2
    have hx8 : 8 ≤ 2 ^ (m₁ + 3) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ m₁ + 3)
    have hmem₁ : x ∈ dyadicTailSubSet m₁ := by
      rw [mem_dyadicTailSubSet_iff]
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨m₁ + 3, le_refl _, rfl⟩)))
    rw [heq, mem_dyadicTailSubSet_iff] at hmem₁
    rcases hmem₁ with h1 | h4 | h5 | h10 | ⟨p, hp, hxp⟩
    · dsimp only [x] at h1; omega
    · dsimp only [x] at h4; omega
    · dsimp only [x] at h5; omega
    · dsimp only [x] at h10; omega
    · have hpow_lt : 2 ^ (m₁ + 3) < 2 ^ p :=
        Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
      dsimp only [x] at hxp
      omega
  intro m₁ m₂ heq
  rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
  · exact (hlt_ne hlt heq).elim
  · rfl
  · exact (hlt_ne hgt heq.symm).elim

/-- Every member `dyadicTailSubSet m` (`m : ℕ`) is an infinite positive subtraction set whose
outcome sequence is eventually periodic with minimal eventual period `3` and whose Sprague–Grundy
sequence is bounded by `4` and not eventually periodic. -/
theorem periodic_outcome_and_aperiodic_sg_dyadicTailSubSet (m : ℕ) :
    (∀ s ∈ dyadicTailSubSet m, 0 < s) ∧
      (dyadicTailSubSet m).Infinite ∧
      Function.IsEventuallyPeriodicSeq (subtractionOutcome (dyadicTailSubSet m)) ∧
      Function.minimalEventualPeriod (subtractionOutcome (dyadicTailSubSet m)) = 3 ∧
      (∀ u : ℕ, subtractionSG (dyadicTailSubSet m) u ≤ 4) ∧
      ¬ Function.IsEventuallyPeriodicSeq (subtractionSG (dyadicTailSubSet m)) :=
  periodic_outcome_and_aperiodic_sg_of_specialSubSet
    (dyadicTail_subset_modOneGtTen m)
    (dyadicTail_infinite m)
    (not_isEventuallyPeriodicSeq_setIndicatorBool_dyadicTail m)

/-! ### 3. Continuum family and uncountability in Corollary Part (2) -/

/-- Continuum-indexed upper-tail set encoding an arbitrary subset `A : Set ℕ` on `{6n + 13}` while
adjoining the fixed infinite congruence class `{6n + 16}` inside `modOneGtTen`. -/
def cantorTailSet (A : Set ℕ) : Set ℕ :=
  {m : ℕ | ∃ n ∈ A, m = 6 * n + 13} ∪ {m : ℕ | ∃ n : ℕ, m = 6 * n + 16}

/-- Definitional unfolding of `cantorTailSet`. -/
theorem cantorTailSet_def (A : Set ℕ) :
    cantorTailSet A =
      {m : ℕ | ∃ n ∈ A, m = 6 * n + 13} ∪ {m : ℕ | ∃ n : ℕ, m = 6 * n + 16} := rfl

@[simp, grind =]
theorem mem_cantorTailSet_iff {A : Set ℕ} {m : ℕ} :
    m ∈ cantorTailSet A ↔
      (∃ n ∈ A, m = 6 * n + 13) ∨ (∃ n : ℕ, m = 6 * n + 16) := Iff.rfl

/-- Continuum-indexed subtraction set `specialSubSet (cantorTailSet A)` parameterized by
`A : Set ℕ`. -/
def cantorSubSet (A : Set ℕ) : Set ℕ :=
  specialSubSet (cantorTailSet A)

/-- Definitional unfolding of `cantorSubSet`. -/
theorem cantorSubSet_def (A : Set ℕ) :
    cantorSubSet A = specialSubSet (cantorTailSet A) := rfl

@[simp, grind =]
theorem mem_cantorSubSet_iff {A : Set ℕ} {s : ℕ} :
    s ∈ cantorSubSet A ↔
      s = 1 ∨ s = 4 ∨ s = 5 ∨ s = 10 ∨
        (∃ n ∈ A, s = 6 * n + 13) ∨ (∃ n : ℕ, s = 6 * n + 16) := by
  rw [cantorSubSet_def, mem_specialSubSet_iff, mem_cantorTailSet_iff]

/-- For every `A : Set ℕ`, `cantorTailSet A` is contained in `modOneGtTen`. -/
theorem cantorTailSet_subset_modOneGtTen (A : Set ℕ) :
    cantorTailSet A ⊆ modOneGtTen := by
  rintro m (⟨n, -, rfl⟩ | ⟨n, rfl⟩) <;>
    exact mem_modOneGtTen_iff.mpr ⟨by omega, by omega⟩

/-- For every `A : Set ℕ`, `cantorTailSet A` is infinite (witnessed by `{6n + 16}`). -/
theorem cantorTailSet_infinite (A : Set ℕ) : (cantorTailSet A).Infinite := by
  have hinj : Function.Injective (fun n : ℕ ↦ 6 * n + 16) := fun a b hab ↦ by
    dsimp only at hab
    omega
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨n, rfl⟩
  exact Or.inr ⟨n, rfl⟩

/-- For every `A : Set ℕ`, every element of `cantorSubSet A` is strictly positive. -/
theorem cantorSubSet_pos (A : Set ℕ) : ∀ s ∈ cantorSubSet A, 0 < s := by
  rw [cantorSubSet_def]
  exact specialSubSet_pos (cantorTailSet_subset_modOneGtTen A)

/-- For every `A : Set ℕ`, `cantorSubSet A` is infinite. -/
theorem cantorSubSet_infinite (A : Set ℕ) : (cantorSubSet A).Infinite := by
  rw [cantorSubSet_def, specialSubSet_infinite_iff]
  exact cantorTailSet_infinite A

/-- Exact coordinate recovery for `cantorTailSet`: `6 * n + 13 ∈ cantorTailSet A` holds if and
only if `n ∈ A`. -/
@[grind =]
theorem six_mul_add_thirteen_mem_cantorTailSet_iff {A : Set ℕ} {n : ℕ} :
    6 * n + 13 ∈ cantorTailSet A ↔ n ∈ A := by
  rw [mem_cantorTailSet_iff]
  constructor
  · rintro (⟨n', hn', heq⟩ | ⟨n', heq⟩)
    · have hnn : n' = n := by omega
      exact hnn ▸ hn'
    · omega
  · exact fun hn ↦ Or.inl ⟨n, hn, rfl⟩

/-- Exact coordinate recovery for `cantorSubSet`: `6 * n + 13 ∈ cantorSubSet A` holds if and only
if `n ∈ A`. -/
@[grind =]
theorem six_mul_add_thirteen_mem_cantorSubSet_iff {A : Set ℕ} {n : ℕ} :
    6 * n + 13 ∈ cantorSubSet A ↔ n ∈ A := by
  rw [cantorSubSet_def, mem_specialSubSet_iff, six_mul_add_thirteen_mem_cantorTailSet_iff]
  have hne : ¬ (6 * n + 13 = 1 ∨ 6 * n + 13 = 4 ∨ 6 * n + 13 = 5 ∨ 6 * n + 13 = 10) := by omega
  tauto

/-- The map `cantorSubSet : Set ℕ → Set ℕ` is injective. -/
theorem cantorSubSet_injective : Function.Injective cantorSubSet := by
  intro A B heq
  ext n
  rw [← six_mul_add_thirteen_mem_cantorSubSet_iff, heq,
    six_mul_add_thirteen_mem_cantorSubSet_iff]

private lemma countable_of_injOn_mapsTo {α β : Type*} {s : Set α} {t : Set β} {f : α → β}
    (hmaps : Set.MapsTo f s t) (hinj : Set.InjOn f s) (ht : t.Countable) : s.Countable := by
  have hct : Countable t := Set.countable_coe_iff.mpr ht
  let g : s → t := fun x ↦ ⟨f x.1, hmaps x.2⟩
  have hg : Function.Injective g := fun x y hxy ↦
    Subtype.ext (hinj x.2 y.2 (congrArg Subtype.val hxy))
  exact Set.countable_coe_iff.mp (@Function.Injective.countable s t hct g hg)

/-- Only countably many subsets `A : Set ℕ` yield an eventually periodic Boolean indicator
`setIndicatorBool (cantorTailSet A)`. -/
theorem countable_setOf_isEventuallyPeriodicSeq_cantorTailSet :
    {A : Set ℕ |
      Function.IsEventuallyPeriodicSeq (setIndicatorBool (cantorTailSet A))}.Countable := by
  refine countable_of_injOn_mapsTo (f := fun A : Set ℕ ↦ setIndicatorBool (cantorTailSet A))
    (fun _ hA ↦ hA) ?_ Function.countable_setOf_isEventuallyPeriodicSeq
  intro A _ B _ hab
  ext n
  have hval := congrFun hab (6 * n + 13)
  rw [Bool.eq_iff_iff, setIndicatorBool_eq_true_iff, setIndicatorBool_eq_true_iff,
    six_mul_add_thirteen_mem_cantorTailSet_iff,
    six_mul_add_thirteen_mem_cantorTailSet_iff] at hval
  exact hval

private lemma not_countable_univ_set_nat : ¬ (Set.univ : Set (Set ℕ)).Countable := by
  intro hcount
  have htype : Countable (Set ℕ) := Set.countable_univ_iff.mp hcount
  obtain ⟨f, hf⟩ := @exists_surjective_nat (Set ℕ) inferInstance htype
  exact Function.cantor_surjective f hf

/-- **Uncountably many infinite subtraction sets with periodic outcomes and bounded aperiodic
Sprague–Grundy sequences**: the family of infinite positive subtraction sets whose outcome sequence
is eventually periodic and whose Sprague–Grundy sequence is bounded yet not eventually periodic is
uncountable. -/
theorem corollary_part_two_uncountable :
    ¬ {S : Set ℕ | (∀ s ∈ S, 0 < s) ∧ S.Infinite ∧
      Function.IsEventuallyPeriodicSeq (subtractionOutcome S) ∧
      (∃ B : ℕ, ∀ u : ℕ, subtractionSG S u ≤ B) ∧
      ¬ Function.IsEventuallyPeriodicSeq (subtractionSG S)}.Countable := by
  set good := {S : Set ℕ | (∀ s ∈ S, 0 < s) ∧ S.Infinite ∧
    Function.IsEventuallyPeriodicSeq (subtractionOutcome S) ∧
    (∃ B : ℕ, ∀ u : ℕ, subtractionSG S u ≤ B) ∧
    ¬ Function.IsEventuallyPeriodicSeq (subtractionSG S)}
  intro hgood
  have hpre : (cantorSubSet ⁻¹' good).Countable :=
    countable_of_injOn_mapsTo (f := cantorSubSet) (fun _ hA ↦ hA)
      cantorSubSet_injective.injOn hgood
  have hcover : (Set.univ : Set (Set ℕ)) ⊆
      {A : Set ℕ | Function.IsEventuallyPeriodicSeq (setIndicatorBool (cantorTailSet A))} ∪
        cantorSubSet ⁻¹' good := by
    intro A _
    by_cases hper : Function.IsEventuallyPeriodicSeq (setIndicatorBool (cantorTailSet A))
    · exact Or.inl hper
    · refine Or.inr ?_
      have hprop := periodic_outcome_and_aperiodic_sg_of_specialSubSet
        (cantorTailSet_subset_modOneGtTen A) (cantorTailSet_infinite A) hper
      rw [Set.mem_preimage, cantorSubSet_def]
      exact ⟨hprop.1, hprop.2.1, hprop.2.2.1, ⟨4, hprop.2.2.2.2.1⟩, hprop.2.2.2.2.2⟩
  exact not_countable_univ_set_nat
    ((countable_setOf_isEventuallyPeriodicSeq_cantorTailSet.union hpre).mono hcover)

/-- Uncountability of the family of infinite positive subtraction sets with eventually periodic
outcome sequence and aperiodic Sprague–Grundy sequence (without restricting by a uniform upper
bound). -/
theorem corollary_part_two_uncountable' :
    ¬ {S : Set ℕ | (∀ s ∈ S, 0 < s) ∧ S.Infinite ∧
      Function.IsEventuallyPeriodicSeq (subtractionOutcome S) ∧
      ¬ Function.IsEventuallyPeriodicSeq (subtractionSG S)}.Countable := by
  refine mt (Set.Countable.mono ?_) corollary_part_two_uncountable
  rintro _ ⟨hpos, hinf, hout, -, hap⟩
  exact ⟨hpos, hinf, hout, hap⟩

/-- **Infinitely many infinite subtraction sets with periodic outcomes and bounded aperiodic
Sprague–Grundy sequences**: there exist infinitely many infinite positive subtraction sets whose
outcome sequence is eventually periodic and whose Sprague–Grundy sequence is bounded yet not
eventually periodic. -/
theorem corollary_part_two_bounded :
    {S : Set ℕ | (∀ s ∈ S, 0 < s) ∧ S.Infinite ∧
      Function.IsEventuallyPeriodicSeq (subtractionOutcome S) ∧
      (∃ B : ℕ, ∀ u : ℕ, subtractionSG S u ≤ B) ∧
      ¬ Function.IsEventuallyPeriodicSeq (subtractionSG S)}.Infinite := by
  refine (Set.infinite_range_of_injective dyadicTailSubSet_injective).mono ?_
  rintro _ ⟨m, rfl⟩
  have hm := periodic_outcome_and_aperiodic_sg_dyadicTailSubSet m
  exact ⟨hm.1, hm.2.1, hm.2.2.1, ⟨4, hm.2.2.2.2.1⟩, hm.2.2.2.2.2⟩

/-- **Infinitely many infinite subtraction sets with periodic outcomes and aperiodic Sprague–Grundy
sequences**: there exist infinitely many infinite positive subtraction sets whose outcome sequence
is eventually periodic while their Sprague–Grundy sequence is not eventually periodic. -/
theorem corollary_part_two :
    {S : Set ℕ | (∀ s ∈ S, 0 < s) ∧ S.Infinite ∧
      Function.IsEventuallyPeriodicSeq (subtractionOutcome S) ∧
      ¬ Function.IsEventuallyPeriodicSeq (subtractionSG S)}.Infinite := by
  refine corollary_part_two_bounded.mono ?_
  rintro _ ⟨hpos, hinf, hout, -, hap⟩
  exact ⟨hpos, hinf, hout, hap⟩

/-- **Uncountability of infinite subtraction game digraphs with periodic outcomes and bounded
aperiodic Sprague–Grundy sequences**: the family of subtraction game digraphs on `ℕ` induced by
infinite positive subtraction sets with eventually periodic outcome sequence and bounded aperiodic
Sprague–Grundy sequence is uncountable. -/
theorem corollary_part_two_bounded_digraph_uncountable :
    ¬ {G : Digraph ℕ | ∃ S : Set ℕ, (∀ s ∈ S, 0 < s) ∧ S.Infinite ∧
      G = subtractionDigraph S ∧
      Function.IsEventuallyPeriodicSeq (subtractionOutcome S) ∧
      (∃ B : ℕ, ∀ u : ℕ, subtractionSG S u ≤ B) ∧
      ¬ Function.IsEventuallyPeriodicSeq (subtractionSG S)}.Countable := by
  set good := {S : Set ℕ | (∀ s ∈ S, 0 < s) ∧ S.Infinite ∧
    Function.IsEventuallyPeriodicSeq (subtractionOutcome S) ∧
    (∃ B : ℕ, ∀ u : ℕ, subtractionSG S u ≤ B) ∧
    ¬ Function.IsEventuallyPeriodicSeq (subtractionSG S)}
  intro hdig
  refine corollary_part_two_uncountable
    (countable_of_injOn_mapsTo (s := good) (f := subtractionDigraph) ?_
      (fun _ hS₁ _ hS₂ heq ↦ (subtractionDigraph_eq_iff hS₁.1 hS₂.1).mp heq) hdig)
  intro S hS
  exact ⟨S, hS.1, hS.2.1, rfl, hS.2.2⟩

/-- **Infinitely many infinite subtraction game digraphs with periodic outcomes and bounded
aperiodic Sprague–Grundy sequences**: there exist infinitely many distinct subtraction game digraphs
on `ℕ` induced by infinite positive subtraction sets with eventually periodic outcome sequence and
bounded aperiodic Sprague–Grundy sequence. -/
theorem corollary_part_two_bounded_digraph :
    {G : Digraph ℕ | ∃ S : Set ℕ, (∀ s ∈ S, 0 < s) ∧ S.Infinite ∧
      G = subtractionDigraph S ∧
      Function.IsEventuallyPeriodicSeq (subtractionOutcome S) ∧
      (∃ B : ℕ, ∀ u : ℕ, subtractionSG S u ≤ B) ∧
      ¬ Function.IsEventuallyPeriodicSeq (subtractionSG S)}.Infinite :=
  fun hfin ↦ corollary_part_two_bounded_digraph_uncountable hfin.countable

/-- **Uncountability of infinite subtraction game digraphs with periodic outcomes and aperiodic
Sprague–Grundy sequences**: the family of subtraction game digraphs on `ℕ` induced by infinite
positive subtraction sets with eventually periodic outcome sequence and aperiodic Sprague–Grundy
sequence is uncountable. -/
theorem corollary_part_two_digraph_uncountable :
    ¬ {G : Digraph ℕ | ∃ S : Set ℕ, (∀ s ∈ S, 0 < s) ∧ S.Infinite ∧
      G = subtractionDigraph S ∧
      Function.IsEventuallyPeriodicSeq (subtractionOutcome S) ∧
      ¬ Function.IsEventuallyPeriodicSeq (subtractionSG S)}.Countable := by
  refine mt (Set.Countable.mono ?_) corollary_part_two_bounded_digraph_uncountable
  rintro _ ⟨S, hpos, hinf, rfl, hout, -, hap⟩
  exact ⟨S, hpos, hinf, rfl, hout, hap⟩

/-- **Infinitely many infinite subtraction game digraphs with periodic outcomes and aperiodic
Sprague–Grundy sequences**: there exist infinitely many distinct subtraction game digraphs on `ℕ`
induced by infinite positive subtraction sets whose outcome sequence is eventually periodic while
their Sprague–Grundy sequence is not eventually periodic. -/
theorem corollary_part_two_digraph :
    {G : Digraph ℕ | ∃ S : Set ℕ, (∀ s ∈ S, 0 < s) ∧ S.Infinite ∧
      G = subtractionDigraph S ∧
      Function.IsEventuallyPeriodicSeq (subtractionOutcome S) ∧
      ¬ Function.IsEventuallyPeriodicSeq (subtractionSG S)}.Infinite :=
  fun hfin ↦ corollary_part_two_digraph_uncountable hfin.countable

end CorollaryPartTwo

end Papers.arxiv_2608_17654
