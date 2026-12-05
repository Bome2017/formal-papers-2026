module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rong Chen, "Proofs of two conjectures of
   Berkovich and Dhar on hook lengths", arXiv:2609.26324, https://arxiv.org/abs/2609.26324.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Young.HookMultiplicity

import Mathlib.Data.Nat.Bitwise

/-!
# Bounded Odd and Distinct Partitions, Glaisher's Bijection, and Hook-Length-Two Cells

Partition-theoretic and Young-diagram foundations for Rong Chen, *Proofs of two conjectures of
Berkovich and Dhar on hook lengths* (`arXiv:2609.26324v1`), formalized under standard Lean axioms:
bounded odd and distinct partition finsets (`boundedOdds`, `boundedDistincts`), hook-length-two
multiplicity counts $a_2(L, m, n)$ and $b_2(L, m, n)$ (`oddHookTwoCount`, `distinctHookTwoCount`),
horizontal/vertical hook-length-two cell structure and marked cells $H_s(\rho), V_1(\rho)$
(`bottomHorizHookCell`, `secondBottomVertHookCell`), marked pair finsets $\mathcal{O}, \mathcal{D}$
(`oddHookTwoPairs`, `distinctHookTwoPairs`), the explicit Glaisher bijection (`glaisherEquiv`), and
concrete non-vacuity evaluations at $L = 2, n = 6$.

## Main declarations

- `Nat.Partition.adjoinParts`, `Nat.Partition.adjoinPartsOfEq`, `Nat.Partition.boundedOdds`,
  `Nat.Partition.boundedDistincts`, `Nat.Partition.boundedOdds_ceil_half_eq_filter_le`.
- `Nat.Partition.oddHookTwoCount`, `Nat.Partition.distinctHookTwoCount`,
  `Nat.Partition.finsum_choose_two_mul_oddHookTwoCount`,
  `Nat.Partition.sum_range_choose_two_mul_oddHookTwoCount_eq`,
  `Nat.Partition.finsum_choose_two_mul_distinctHookTwoCount`,
  `Nat.Partition.sum_range_choose_two_mul_distinctHookTwoCount_eq`.
- `Nat.Partition.mem_hookCells_two_iff_of_mem_distincts`,
  `Nat.Partition.hookCount_two_of_mem_boundedOdds`, `Nat.Partition.bottomHorizHookCell`,
  `Nat.Partition.secondBottomVertHookCell`.
- `Nat.Partition.oddHookTwoPairs`, `Nat.Partition.distinctHookTwoPairs`,
  `Nat.Partition.card_oddHookTwoPairs`, `Nat.Partition.card_distinctHookTwoPairs`,
  `Nat.Partition.distinctHookTwoPairs_eq_empty_of_lt_six`.
- `Nat.Partition.glaisherToOdds`, `Nat.Partition.glaisherToDistincts`,
  `Nat.Partition.glaisherEquiv`, `Nat.Partition.glaisherEquiv_mem_boundedOdds`.
- `Nat.Partition.distinctHookTwoCount_four_two_six`,
  `Nat.Partition.finsum_choose_two_mul_distinctHookTwoCount_four_six`,
  `Nat.Partition.finsum_choose_two_mul_oddHookTwoCount_two_six`.

## Source correspondence

Source file: `d-b_conj.tex` (`arXiv:2609.26324v1`):

- Section 1: `boundedOdds`, `boundedDistincts`, `boundedOdds_ceil_half_eq_filter_le`,
  `oddHookTwoCount`, `distinctHookTwoCount`, `distinctHookTwoCount_le_two_mul`.
- Section 2, Proof of : `adjoinParts`, `adjoinPartsOfEq`, `glaisherToOdds`,
  `glaisherToDistincts`, `glaisherEquiv`, `glaisherToOdds_mem_boundedOdds`,
  `glaisherEquiv_mem_boundedOdds`.
- Section 2, Proof of : `oddHookTwoPairs`, `distinctHookTwoPairs`,
  `card_oddHookTwoPairs`, `card_distinctHookTwoPairs`, `oddHookTwoPairs_one_left`,
  `distinctHookTwoPairs_two_left`, `distinctHookTwoPairs_eq_empty_of_lt_six`,
  `mem_hookCells_two_iff_of_mem_distincts`, `bottomHorizHookCell`, `secondBottomVertHookCell`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Finset

namespace Nat.Partition

/-! ### Section 1: Multiset-Adjoining Helpers and Bounded Odd/Distinct Partition Finsets -/

private theorem mem_odds_iff {n : ℕ} {p : n.Partition} :
    p ∈ odds n ↔ ∀ x ∈ p.parts, Odd x := by simp [odds, restricted, Nat.not_even_iff_odd]

private theorem mem_distincts_iff {n : ℕ} {p : n.Partition} :
    p ∈ distincts n ↔ p.parts.Nodup := by simp [distincts]

/-- Adjoin a multiset `s` of positive integers to `p : m.Partition` to obtain a partition of
`m + s.sum` with parts `p.parts + s`. -/
def adjoinParts {m : ℕ} (p : m.Partition) (s : Multiset ℕ) (hs : ∀ x ∈ s, 0 < x) :
    (m + s.sum).Partition :=
  ⟨p.parts + s, fun hx ↦ (Multiset.mem_add.mp hx).elim p.parts_pos (hs _),
    by rw [Multiset.sum_add, p.parts_sum]⟩

@[simp, grind =] theorem adjoinParts_parts {m : ℕ} (p : m.Partition) (s : Multiset ℕ)
    (hs : ∀ x ∈ s, 0 < x) : (p.adjoinParts s hs).parts = p.parts + s := by rfl

/-- Adjoin a multiset `s` of positive integers to `p : m.Partition` along `m + s.sum = n`,
producing a partition of `n` with parts `p.parts + s`. -/
def adjoinPartsOfEq {m n : ℕ} (p : m.Partition) (s : Multiset ℕ) (hs : ∀ x ∈ s, 0 < x)
    (hn : m + s.sum = n) : n.Partition :=
  ⟨p.parts + s, fun hx ↦ (Multiset.mem_add.mp hx).elim p.parts_pos (hs _),
    by rw [Multiset.sum_add, p.parts_sum, hn]⟩

@[simp, grind =] theorem adjoinPartsOfEq_parts {m n : ℕ} (p : m.Partition) (s : Multiset ℕ)
    (hs : ∀ x ∈ s, 0 < x) (hn : m + s.sum = n) :
    (p.adjoinPartsOfEq s hs hn).parts = p.parts + s := by rfl

/-- Cancelling an adjoined multiset `s` recovers equality of the base parts. -/
theorem parts_eq_of_adjoinPartsOfEq_eq {m₁ m₂ n : ℕ} {p₁ : m₁.Partition} {p₂ : m₂.Partition}
    {s : Multiset ℕ} {hs₁ hs₂ : ∀ x ∈ s, 0 < x} {hn₁ : m₁ + s.sum = n} {hn₂ : m₂ + s.sum = n}
    (h : p₁.adjoinPartsOfEq s hs₁ hn₁ = p₂.adjoinPartsOfEq s hs₂ hn₂) : p₁.parts = p₂.parts := by
  have hparts : p₁.parts + s = p₂.parts + s := by simpa using congrArg Partition.parts h
  exact add_right_cancel hparts

/-- `adjoinPartsOfEq` is injective in the base partition for any fixed adjoined multiset `s`. -/
theorem eq_of_adjoinPartsOfEq_eq {m n : ℕ} {p₁ p₂ : m.Partition} {s : Multiset ℕ}
    {hs₁ hs₂ : ∀ x ∈ s, 0 < x} {hn₁ hn₂ : m + s.sum = n}
    (h : p₁.adjoinPartsOfEq s hs₁ hn₁ = p₂.adjoinPartsOfEq s hs₂ hn₂) : p₁ = p₂ :=
  Nat.Partition.ext (parts_eq_of_adjoinPartsOfEq_eq h)

/-- The finset of partitions of `n` into odd parts at most `2 * L - 1`. -/
def boundedOdds (L n : ℕ) : Finset n.Partition :=
  (odds n).filter fun p ↦ ∀ x ∈ p.parts, x ≤ 2 * L - 1

theorem boundedOdds_def (L n : ℕ) :
    boundedOdds L n = (odds n).filter fun p ↦ ∀ x ∈ p.parts, x ≤ 2 * L - 1 := by rfl

@[simp, grind =] theorem mem_boundedOdds {L n : ℕ} {p : n.Partition} :
    p ∈ boundedOdds L n ↔ p ∈ odds n ∧ ∀ x ∈ p.parts, x ≤ 2 * L - 1 := by simp [boundedOdds_def]

theorem mem_boundedOdds_iff_odd_and_le {L n : ℕ} {p : n.Partition} :
    p ∈ boundedOdds L n ↔ ∀ x ∈ p.parts, Odd x ∧ x ≤ 2 * L - 1 := by
  rw [mem_boundedOdds, mem_odds_iff]
  exact ⟨fun h x hx ↦ ⟨h.1 x hx, h.2 x hx⟩, fun h ↦ ⟨fun x hx ↦ (h x hx).1, fun x hx ↦ (h x hx).2⟩⟩

theorem mem_boundedOdds_iff_largestPart_le {L n : ℕ} {p : n.Partition} :
    p ∈ boundedOdds L n ↔ p ∈ odds n ∧ p.largestPart ≤ 2 * L - 1 := by
  rw [mem_boundedOdds]; refine and_congr_right fun _ ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact ⟨fun h ↦ h _ (largestPart_mem_parts hn p),
      fun h _ hx ↦ (le_largestPart_of_mem hx).trans h⟩

theorem mem_boundedOdds_iff_lt_two_mul {L n : ℕ} {p : n.Partition} :
    p ∈ boundedOdds L n ↔ p ∈ odds n ∧ ∀ x ∈ p.parts, x < 2 * L := by
  rw [mem_boundedOdds]; refine and_congr_right fun _ ↦ forall₂_congr fun x hx ↦ ?_
  have := p.parts_pos hx; omega

theorem boundedOdds_mono {L₁ L₂ : ℕ} (hL : L₁ ≤ L₂) (n : ℕ) :
    boundedOdds L₁ n ⊆ boundedOdds L₂ n := fun _ hp ↦
  mem_boundedOdds.mpr ⟨(mem_boundedOdds.mp hp).1,
    fun x hx ↦ ((mem_boundedOdds.mp hp).2 x hx).trans (by omega)⟩

@[simp, grind =] theorem boundedOdds_zero_right (L : ℕ) : boundedOdds L 0 = {default} := by
  ext p; rw [mem_boundedOdds, Finset.mem_singleton, Subsingleton.elim p default]
  simp [mem_odds_iff]

/-- Adjoining odd parts at most `2 * L - 1` to `p ∈ boundedOdds L' m` (`L' ≤ L`) lands in
`boundedOdds L n`. -/
theorem adjoinPartsOfEq_mem_boundedOdds {L' L m n : ℕ} (hL : L' ≤ L) {p : m.Partition}
    (hp : p ∈ boundedOdds L' m) {s : Multiset ℕ} (hs : ∀ x ∈ s, 0 < x)
    (hodd : ∀ x ∈ s, Odd x ∧ x ≤ 2 * L - 1) (hn : m + s.sum = n) :
    p.adjoinPartsOfEq s hs hn ∈ boundedOdds L n := by
  have hp' := mem_boundedOdds_iff_odd_and_le.mp (boundedOdds_mono hL m hp)
  exact mem_boundedOdds_iff_odd_and_le.mpr fun x hx ↦
    (Multiset.mem_add.mp hx).elim (hp' x) (hodd x)

/-- The finset of partitions of `n` into distinct parts at most `L`. -/
def boundedDistincts (L n : ℕ) : Finset n.Partition :=
  (distincts n).filter fun p ↦ ∀ x ∈ p.parts, x ≤ L

theorem boundedDistincts_def (L n : ℕ) :
    boundedDistincts L n = (distincts n).filter fun p ↦ ∀ x ∈ p.parts, x ≤ L := by rfl

@[simp, grind =] theorem mem_boundedDistincts {L n : ℕ} {p : n.Partition} :
    p ∈ boundedDistincts L n ↔ p ∈ distincts n ∧ ∀ x ∈ p.parts, x ≤ L := by
  simp [boundedDistincts_def]

theorem mem_boundedDistincts_iff_nodup_and_le {L n : ℕ} {p : n.Partition} :
    p ∈ boundedDistincts L n ↔ p.parts.Nodup ∧ ∀ x ∈ p.parts, x ≤ L := by
  rw [mem_boundedDistincts, mem_distincts_iff]

theorem mem_boundedDistincts_iff_largestPart_le {L n : ℕ} {p : n.Partition} :
    p ∈ boundedDistincts L n ↔ p ∈ distincts n ∧ p.largestPart ≤ L := by
  rw [mem_boundedDistincts]; refine and_congr_right fun _ ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact ⟨fun h ↦ h _ (largestPart_mem_parts hn p),
      fun h _ hx ↦ (le_largestPart_of_mem hx).trans h⟩

theorem boundedDistincts_mono {L₁ L₂ : ℕ} (hL : L₁ ≤ L₂) (n : ℕ) :
    boundedDistincts L₁ n ⊆ boundedDistincts L₂ n := fun _ hp ↦
  mem_boundedDistincts.mpr ⟨(mem_boundedDistincts.mp hp).1,
    fun x hx ↦ ((mem_boundedDistincts.mp hp).2 x hx).trans hL⟩

@[simp, grind =] theorem boundedDistincts_zero_right (L : ℕ) :
    boundedDistincts L 0 = {default} := by
  ext p; rw [mem_boundedDistincts, Finset.mem_singleton, Subsingleton.elim p default]
  simp [mem_distincts_iff]

/-- Adjoining distinct parts at most `L` disjoint from `p.parts` to `p ∈ boundedDistincts L' m`
(`L' ≤ L`) lands in `boundedDistincts L n`. -/
theorem adjoinPartsOfEq_mem_boundedDistincts {L' L m n : ℕ} (hL : L' ≤ L) {p : m.Partition}
    (hp : p ∈ boundedDistincts L' m) {s : Multiset ℕ} (hs : ∀ x ∈ s, 0 < x) (hnodup : s.Nodup)
    (hdisj : ∀ x ∈ s, x ∉ p.parts) (hle : ∀ x ∈ s, x ≤ L) (hn : m + s.sum = n) :
    p.adjoinPartsOfEq s hs hn ∈ boundedDistincts L n := by
  obtain ⟨hp_nd, hp_le⟩ := mem_boundedDistincts_iff_nodup_and_le.mp (boundedDistincts_mono hL m hp)
  rw [mem_boundedDistincts_iff_nodup_and_le, adjoinPartsOfEq_parts, Multiset.nodup_add]
  exact ⟨⟨hp_nd, hnodup, Multiset.disjoint_left.mpr fun {x} hxp hxs ↦ hdisj x hxs hxp⟩,
    fun x hx ↦ (Multiset.mem_add.mp hx).elim (hp_le x) (hle x)⟩

/-- Replacing `L` by `⌈L / 2⌉ = (L + 1) / 2` in `boundedOdds` imposes the exact common upper bound
`x ≤ L` on every odd part `x`. -/
theorem boundedOdds_ceil_half_eq_filter_le (L n : ℕ) :
    boundedOdds ((L + 1) / 2) n = (odds n).filter fun p ↦ ∀ x ∈ p.parts, x ≤ L := by
  ext p; simp only [mem_boundedOdds, Finset.mem_filter]
  refine and_congr_right fun hp ↦ forall₂_congr fun x hx ↦ ?_
  obtain ⟨k, rfl⟩ := mem_odds_iff.mp hp x hx; omega

/-! ### Section 2: Hook-Length-Two Counts `a₂(L, m, n)` and `b₂(L, m, n)` -/

/-- The number $a_2(L, m, n)$ of partitions in `boundedOdds L n` with `m` hooks of length two. -/
def oddHookTwoCount (L m n : ℕ) : ℕ := #{p ∈ boundedOdds L n | p.hookCount 2 = m}

theorem oddHookTwoCount_def (L m n : ℕ) :
    oddHookTwoCount L m n = #{p ∈ boundedOdds L n | p.hookCount 2 = m} := by rfl

/-- The number $b_2(L, m, n)$ of partitions in `boundedDistincts L n` with `m` hooks of length two.
-/
def distinctHookTwoCount (L m n : ℕ) : ℕ := #{p ∈ boundedDistincts L n | p.hookCount 2 = m}

theorem distinctHookTwoCount_def (L m n : ℕ) :
    distinctHookTwoCount L m n = #{p ∈ boundedDistincts L n | p.hookCount 2 = m} := by rfl

/-- For every partition `p` of `n` and every `t : ℕ`, `p.hookCount t ≤ n`. -/
theorem hookCount_le {n : ℕ} (p : n.Partition) (t : ℕ) : p.hookCount t ≤ n := by
  rw [hookCount_def, YoungDiagram.hookCount_def, YoungDiagram.hookCells_def]
  exact (Finset.card_filter_le _ _).trans_eq (YoungDiagram.card_ofPartition p)

/-- `oddHookTwoCount L m n` vanishes whenever `n < m`. -/
theorem oddHookTwoCount_eq_zero_of_gt {L m n : ℕ} (h : n < m) : oddHookTwoCount L m n = 0 := by
  rw [oddHookTwoCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp; have := hookCount_le p 2; have := (Finset.mem_filter.mp hp).2; omega

/-- `distinctHookTwoCount L m n` vanishes whenever `n < m`. -/
theorem distinctHookTwoCount_eq_zero_of_gt {L m n : ℕ} (h : n < m) :
    distinctHookTwoCount L m n = 0 := by
  rw [distinctHookTwoCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp; have := hookCount_le p 2; have := (Finset.mem_filter.mp hp).2; omega

theorem oddHookTwoCount_mono {L₁ L₂ : ℕ} (hL : L₁ ≤ L₂) (m n : ℕ) :
    oddHookTwoCount L₁ m n ≤ oddHookTwoCount L₂ m n :=
  Finset.card_le_card (Finset.filter_subset_filter _ (boundedOdds_mono hL n))

theorem distinctHookTwoCount_mono {L₁ L₂ : ℕ} (hL : L₁ ≤ L₂) (m n : ℕ) :
    distinctHookTwoCount L₁ m n ≤ distinctHookTwoCount L₂ m n :=
  Finset.card_le_card (Finset.filter_subset_filter _ (boundedDistincts_mono hL n))

/-- Doubling the distinct-part bound increases or preserves $b_2$:
$b_2(L, m, n) \le b_2(2L, m, n)$. -/
theorem distinctHookTwoCount_le_two_mul (L m n : ℕ) :
    distinctHookTwoCount L m n ≤ distinctHookTwoCount (2 * L) m n :=
  distinctHookTwoCount_mono (by omega) m n

private theorem finsum_eq_sum_range_of_eq_zero_of_gt {f : ℕ → ℕ} (n : ℕ)
    (hf : ∀ m, n < m → f m = 0) : (∑ᶠ m : ℕ, f m) = ∑ m ∈ Finset.range (n + 1), f m := by
  refine finsum_eq_sum_of_support_subset _ fun m hm ↦ ?_
  rw [Finset.mem_coe, Finset.mem_range]; by_contra! hle; exact hm (hf m (by omega))

private theorem sum_range_choose_two_mul_card_filter {n : ℕ} (S : Finset n.Partition) :
    (∑ m ∈ Finset.range (n + 1), m.choose 2 * #{p ∈ S | p.hookCount 2 = m}) =
      ∑ p ∈ S, (p.hookCount 2).choose 2 := by
  have hmaps : ∀ p ∈ S, p.hookCount 2 ∈ Finset.range (n + 1) := fun p _ ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (hookCount_le p 2))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hconst : ∑ p ∈ {p ∈ S | p.hookCount 2 = m}, (p.hookCount 2).choose 2 =
      ∑ _p ∈ {p ∈ S | p.hookCount 2 = m}, m.choose 2 :=
    Finset.sum_congr rfl fun _ hp ↦ by rw [(Finset.mem_filter.mp hp).2]
  rw [hconst, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Truncation of $\sum_{m \ge 0} \binom{m}{2} a_2(L, m, n)$ to `Finset.range (n + 1)`. -/
theorem finsum_choose_two_mul_oddHookTwoCount (L n : ℕ) :
    (∑ᶠ m : ℕ, m.choose 2 * oddHookTwoCount L m n) =
      ∑ m ∈ Finset.range (n + 1), m.choose 2 * oddHookTwoCount L m n :=
  finsum_eq_sum_range_of_eq_zero_of_gt n fun _ hm ↦ by
    rw [oddHookTwoCount_eq_zero_of_gt hm, mul_zero]

/-- Fiberwise identity equating $\sum_{m=0}^{n} \binom{m}{2} a_2(L, m, n)$ with
$\sum_{p \in \mathrm{boundedOdds}(L, n)} \binom{\mathrm{hookCount}_2(p)}{2}$. -/
theorem sum_range_choose_two_mul_oddHookTwoCount_eq (L n : ℕ) :
    (∑ m ∈ Finset.range (n + 1), m.choose 2 * oddHookTwoCount L m n) =
      ∑ p ∈ boundedOdds L n, (p.hookCount 2).choose 2 :=
  sum_range_choose_two_mul_card_filter (boundedOdds L n)

/-- Truncation of $\sum_{m \ge 0} \binom{m}{2} b_2(L, m, n)$ to `Finset.range (n + 1)`. -/
theorem finsum_choose_two_mul_distinctHookTwoCount (L n : ℕ) :
    (∑ᶠ m : ℕ, m.choose 2 * distinctHookTwoCount L m n) =
      ∑ m ∈ Finset.range (n + 1), m.choose 2 * distinctHookTwoCount L m n :=
  finsum_eq_sum_range_of_eq_zero_of_gt n fun _ hm ↦ by
    rw [distinctHookTwoCount_eq_zero_of_gt hm, mul_zero]

/-- Fiberwise identity equating $\sum_{m=0}^{n} \binom{m}{2} b_2(L, m, n)$ with
$\sum_{p \in \mathrm{boundedDistincts}(L, n)} \binom{\mathrm{hookCount}_2(p)}{2}$. -/
theorem sum_range_choose_two_mul_distinctHookTwoCount_eq (L n : ℕ) :
    (∑ m ∈ Finset.range (n + 1), m.choose 2 * distinctHookTwoCount L m n) =
      ∑ p ∈ boundedDistincts L n, (p.hookCount 2).choose 2 :=
  sum_range_choose_two_mul_card_filter (boundedDistincts L n)

/-! ### Section 3: Hook-Length-Two Cell Structure in Distinct and Odd Partitions -/

/-- In `p ∈ distincts n`, the row lengths of `YoungDiagram.ofPartition p` are strictly decreasing
across all non-empty rows `i < j < (YoungDiagram.ofPartition p).colLen 0`. -/
theorem rowLen_lt_rowLen_of_mem_distincts {n : ℕ} {p : n.Partition} (hp : p ∈ distincts n)
    {i j : ℕ} (hij : i < j) (hj : j < (YoungDiagram.ofPartition p).colLen 0) :
    (YoungDiagram.ofPartition p).rowLen j < (YoungDiagram.ofPartition p).rowLen i := by
  have hlen : (p.parts.sort (· ≥ ·)).length = (YoungDiagram.ofPartition p).colLen 0 := by
    rw [YoungDiagram.colLen_zero_ofPartition, Multiset.length_sort]
  have hi' : i < (p.parts.sort (· ≥ ·)).length := hlen ▸ hij.trans hj
  have hj' : j < (p.parts.sort (· ≥ ·)).length := hlen ▸ hj
  have hge :=
    (List.pairwise_iff_getElem.mp (Multiset.pairwise_sort p.parts (· ≥ ·))) i j hi' hj' hij
  have hnodup : (p.parts.sort (· ≥ ·)).Nodup :=
    Multiset.coe_nodup.mp ((Multiset.sort_eq p.parts (· ≥ ·)).symm ▸ mem_distincts_iff.mp hp)
  have hne : (p.parts.sort (· ≥ ·))[i] ≠ (p.parts.sort (· ≥ ·))[j] := fun heq ↦
    hij.ne ((hnodup.getElem_inj_iff (hi := hi') (hj := hj')).mp heq)
  rw [YoungDiagram.rowLen_ofPartition, YoungDiagram.rowLen_ofPartition,
    List.getD_eq_getElem _ _ hj', List.getD_eq_getElem _ _ hi']; omega

/-- For `p ∈ distincts n`, every non-empty row `i` is strictly longer than row `i + 1`. -/
theorem rowLen_succ_lt_of_mem_distincts {n : ℕ} {p : n.Partition} (hp : p ∈ distincts n)
    {i : ℕ} (hi : i < (YoungDiagram.ofPartition p).colLen 0) :
    (YoungDiagram.ofPartition p).rowLen (i + 1) < (YoungDiagram.ofPartition p).rowLen i := by
  by_cases hi1 : i + 1 < (YoungDiagram.ofPartition p).colLen 0
  · exact rowLen_lt_rowLen_of_mem_distincts hp (Nat.lt_succ_self i) hi1
  · rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (not_lt.mp hi1)]
    exact YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hi)

/-- Every cell of hook length `2` in a partition with distinct parts has leg length `0`. -/
theorem legLength_eq_zero_of_mem_hookCells_two_of_mem_distincts {n : ℕ} {p : n.Partition}
    (hp : p ∈ distincts n) {c : ℕ × ℕ} (hc : c ∈ (YoungDiagram.ofPartition p).hookCells 2) :
    (YoungDiagram.ofPartition p).legLength c = 0 := by
  obtain ⟨hmem, hhook⟩ := YoungDiagram.mem_hookCells.mp hc
  by_contra hleg_ne; rw [YoungDiagram.hookLength_def] at hhook
  have hleg_eq : (YoungDiagram.ofPartition p).legLength c = 1 := by omega
  have harm_eq : (YoungDiagram.ofPartition p).armLength c = 0 := by omega
  have := YoungDiagram.mem_iff_lt_rowLen.mp hmem; have := YoungDiagram.mem_iff_lt_colLen.mp hmem
  rw [YoungDiagram.armLength_def] at harm_eq; rw [YoungDiagram.legLength_def] at hleg_eq
  have := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr
    (by omega : c.1 + 1 < (YoungDiagram.ofPartition p).colLen c.2))
  have := rowLen_succ_lt_of_mem_distincts hp (YoungDiagram.lt_colLen_zero_of_mem hmem); omega

/-- Every cell of hook length `2` in a partition with distinct parts has arm length `1`. -/
theorem armLength_eq_one_of_mem_hookCells_two_of_mem_distincts {n : ℕ} {p : n.Partition}
    (hp : p ∈ distincts n) {c : ℕ × ℕ} (hc : c ∈ (YoungDiagram.ofPartition p).hookCells 2) :
    (YoungDiagram.ofPartition p).armLength c = 1 := by
  have := legLength_eq_zero_of_mem_hookCells_two_of_mem_distincts hp hc
  have hhook := (YoungDiagram.mem_hookCells.mp hc).2
  rw [YoungDiagram.hookLength_def] at hhook; omega

/-- Every cell `c` of hook length `2` in a distinct partition satisfies `c.2 + 2 = rowLen c.1`. -/
theorem snd_add_two_eq_rowLen_of_mem_hookCells_two_of_mem_distincts {n : ℕ} {p : n.Partition}
    (hp : p ∈ distincts n) {c : ℕ × ℕ} (hc : c ∈ (YoungDiagram.ofPartition p).hookCells 2) :
    c.2 + 2 = (YoungDiagram.ofPartition p).rowLen c.1 := by
  have harm := armLength_eq_one_of_mem_hookCells_two_of_mem_distincts hp hc
  have := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_hookCells.mp hc).1
  rw [YoungDiagram.armLength_def] at harm; omega

/-- Every cell `c` of hook length `2` in a distinct partition witnesses
`2 ≤ rowLen c.1 - rowLen (c.1 + 1)`. -/
theorem two_le_rowLen_sub_of_mem_hookCells_two_of_mem_distincts {n : ℕ} {p : n.Partition}
    (hp : p ∈ distincts n) {c : ℕ × ℕ} (hc : c ∈ (YoungDiagram.ofPartition p).hookCells 2) :
    2 ≤ (YoungDiagram.ofPartition p).rowLen c.1 -
      (YoungDiagram.ofPartition p).rowLen (c.1 + 1) := by
  have := snd_add_two_eq_rowLen_of_mem_hookCells_two_of_mem_distincts hp hc
  have hleg := legLength_eq_zero_of_mem_hookCells_two_of_mem_distincts hp hc
  have := YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_hookCells.mp hc).1
  rw [YoungDiagram.legLength_def] at hleg
  have hnot_down : (c.1 + 1, c.2) ∉ YoungDiagram.ofPartition p := fun h ↦ by
    have := YoungDiagram.mem_iff_lt_colLen.mp h; omega
  have := not_lt.mp (mt YoungDiagram.mem_iff_lt_rowLen.mpr hnot_down); omega

/-- For any partition `p` and row `i` with `2 ≤ rowLen i - rowLen (i + 1)`, `(i, rowLen i - 2)`
has hook length `2`. -/
theorem mem_hookCells_two_of_two_le_rowLen_sub {n : ℕ} (p : n.Partition) {i : ℕ}
    (hgap : 2 ≤ (YoungDiagram.ofPartition p).rowLen i -
      (YoungDiagram.ofPartition p).rowLen (i + 1)) :
    (i, (YoungDiagram.ofPartition p).rowLen i - 2) ∈
      (YoungDiagram.ofPartition p).hookCells 2 := by
  have hmem : (i, (YoungDiagram.ofPartition p).rowLen i - 2) ∈ YoungDiagram.ofPartition p :=
    YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
  have := YoungDiagram.mem_iff_lt_colLen.mp hmem
  have hnot : (i + 1, (YoungDiagram.ofPartition p).rowLen i - 2) ∉ YoungDiagram.ofPartition p :=
    fun h ↦ by have := YoungDiagram.mem_iff_lt_rowLen.mp h; omega
  have := not_lt.mp (mt YoungDiagram.mem_iff_lt_colLen.mpr hnot)
  rw [YoungDiagram.mem_hookCells, YoungDiagram.hookLength_def, YoungDiagram.armLength_def,
    YoungDiagram.legLength_def]
  exact ⟨hmem, by dsimp only; omega⟩

/-- Exact characterization of cells of hook length `2` in a partition with distinct parts. -/
theorem mem_hookCells_two_iff_of_mem_distincts {n : ℕ} {p : n.Partition} (hp : p ∈ distincts n)
    {c : ℕ × ℕ} :
    c ∈ (YoungDiagram.ofPartition p).hookCells 2 ↔
      2 ≤ (YoungDiagram.ofPartition p).rowLen c.1 -
        (YoungDiagram.ofPartition p).rowLen (c.1 + 1) ∧
        c.2 = (YoungDiagram.ofPartition p).rowLen c.1 - 2 := by
  refine ⟨fun hc ↦ ⟨two_le_rowLen_sub_of_mem_hookCells_two_of_mem_distincts hp hc, ?_⟩, ?_⟩
  · have := snd_add_two_eq_rowLen_of_mem_hookCells_two_of_mem_distincts hp hc; omega
  · rintro ⟨hgap, hsnd⟩; obtain ⟨i, j⟩ := c; dsimp only at hgap hsnd; subst hsnd
    exact mem_hookCells_two_of_two_le_rowLen_sub p hgap

/-- Part-multiplicity formula for `p.hookCount 2` on `p ∈ boundedOdds L n`. -/
theorem hookCount_two_of_mem_boundedOdds {L n : ℕ} {p : n.Partition} (hp : p ∈ boundedOdds L n) :
    p.hookCount 2 =
      #{i ∈ Finset.Icc 2 L | 1 ≤ p.parts.count (2 * i - 1)} +
        #{i ∈ Finset.Icc 1 L | 2 ≤ p.parts.count (2 * i - 1)} := by
  have hrow0 : (YoungDiagram.ofPartition p).rowLen 0 ≤ 2 * L := by
    rw [← largestPart_eq_rowLen_zero]; have := (mem_boundedOdds_iff_largestPart_le.mp hp).2; omega
  obtain ⟨hodd, hbound⟩ := mem_boundedOdds.mp hp
  rw [hookCount_def, YoungDiagram.hookCount_two_eq_card_filter _ hrow0]
  simp only [YoungDiagram.rowMult_ofPartition]
  have hcnt_even : ∀ k, Even k → p.parts.count k = 0 := fun k hk ↦
    Multiset.count_eq_zero.mpr fun hm ↦ (Nat.not_even_iff_odd.mpr (mem_odds_iff.mp hodd k hm)) hk
  refine congrArg₂ (· + ·)
    (Finset.card_bij (fun m _ ↦ (m + 3) / 2) ?_ ?_ ?_)
    (Finset.card_bij (fun m _ ↦ (m + 2) / 2) ?_ ?_ ?_)
  · intro m hm; rw [Finset.mem_filter, Finset.mem_range] at hm
    have hmem2 : m + 2 ∈ p.parts := Multiset.count_pos.mp (by omega)
    obtain ⟨k, hk⟩ := mem_odds_iff.mp hodd (m + 2) hmem2; have := hbound (m + 2) hmem2
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      (show 2 * ((m + 3) / 2) - 1 = m + 2 by omega).symm ▸ hm.2.1⟩
  · intro m₁ hm₁ m₂ hm₂ heq; rw [Finset.mem_filter] at hm₁ hm₂
    obtain ⟨k₁, hk₁⟩ := mem_odds_iff.mp hodd (m₁ + 2) (Multiset.count_pos.mp (by omega))
    obtain ⟨k₂, hk₂⟩ := mem_odds_iff.mp hodd (m₂ + 2) (Multiset.count_pos.mp (by omega)); omega
  · intro i hi; rw [Finset.mem_filter, Finset.mem_Icc] at hi
    exact ⟨2 * i - 3, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      (show 2 * i - 3 + 2 = 2 * i - 1 by omega).symm ▸ hi.2, hcnt_even _ ⟨i - 1, by omega⟩⟩,
      by omega⟩
  · intro m hm; rw [Finset.mem_filter, Finset.mem_range] at hm
    have hmem1 : m + 1 ∈ p.parts := Multiset.count_pos.mp (by omega)
    obtain ⟨k, hk⟩ := mem_odds_iff.mp hodd (m + 1) hmem1; have := hbound (m + 1) hmem1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      (show 2 * ((m + 2) / 2) - 1 = m + 1 by omega).symm ▸ hm.2⟩
  · intro m₁ hm₁ m₂ hm₂ heq; rw [Finset.mem_filter] at hm₁ hm₂
    obtain ⟨k₁, hk₁⟩ := mem_odds_iff.mp hodd (m₁ + 1) (Multiset.count_pos.mp (by omega))
    obtain ⟨k₂, hk₂⟩ := mem_odds_iff.mp hodd (m₂ + 1) (Multiset.count_pos.mp (by omega)); omega
  · intro i hi; rw [Finset.mem_filter, Finset.mem_Icc] at hi
    exact ⟨2 * i - 2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      (show 2 * i - 2 + 1 = 2 * i - 1 by omega).symm ▸ hi.2⟩, by omega⟩

private theorem rowLen_eq_of_colLen_bounds (μ : YoungDiagram) {i s : ℕ} (hs : 0 < s)
    (hlo : i < μ.colLen (s - 1)) (hhi : μ.colLen s ≤ i) : μ.rowLen i = s := by
  have := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hlo)
  have hnot : (i, s) ∉ μ := fun h ↦ (not_lt.mpr hhi) (YoungDiagram.mem_iff_lt_colLen.mp h)
  have := not_lt.mp (mt YoungDiagram.mem_iff_lt_rowLen.mpr hnot); omega

private theorem colLen_sub_one_pos_of_mem_parts {n : ℕ} {ρ : n.Partition} {s : ℕ}
    (hs : s ∈ ρ.parts) : 0 < (YoungDiagram.ofPartition ρ).colLen (s - 1) := by
  have := ρ.parts_pos hs; rw [YoungDiagram.colLen_ofPartition, Multiset.card_pos_iff_exists_mem]
  exact ⟨s, Multiset.mem_filter.mpr ⟨hs, by omega⟩⟩

/-- The penultimate cell $H_s(\rho)$ in the bottommost row of length `s` of a partition `ρ`. -/
def bottomHorizHookCell {n : ℕ} (ρ : n.Partition) (s : ℕ) : ℕ × ℕ :=
  ((YoungDiagram.ofPartition ρ).colLen (s - 1) - 1, s - 2)

theorem bottomHorizHookCell_def {n : ℕ} (ρ : n.Partition) (s : ℕ) :
    bottomHorizHookCell ρ s = ((YoungDiagram.ofPartition ρ).colLen (s - 1) - 1, s - 2) := by rfl

/-- Whenever `s ∈ ρ.parts`, the row containing `bottomHorizHookCell ρ s` has length `s`. -/
theorem rowLen_bottomHorizHookCell {n : ℕ} {ρ : n.Partition} {s : ℕ} (hs : s ∈ ρ.parts) :
    (YoungDiagram.ofPartition ρ).rowLen (bottomHorizHookCell ρ s).1 = s := by
  have hs_pos := ρ.parts_pos hs; have hcol_pos := colLen_sub_one_pos_of_mem_parts hs
  have hdrop : (YoungDiagram.ofPartition ρ).colLen (s - 1) -
      (YoungDiagram.ofPartition ρ).colLen s = ρ.parts.count s := by
    simpa [Nat.sub_add_cancel hs_pos] using
      (YoungDiagram.ofPartition ρ).colLen_sub_colLen_add_eq_sum_rowMult (s - 1) 1
  have := Multiset.count_pos.mpr hs
  rw [bottomHorizHookCell_def]
  exact rowLen_eq_of_colLen_bounds _ hs_pos (by dsimp only; omega) (by dsimp only; omega)

/-- Whenever `2 ≤ s` and `s ∈ ρ.parts`, `bottomHorizHookCell ρ s` has arm length `1`. -/
theorem armLength_bottomHorizHookCell {n : ℕ} {ρ : n.Partition} {s : ℕ}
    (hs2 : 2 ≤ s) (hs : s ∈ ρ.parts) :
    (YoungDiagram.ofPartition ρ).armLength (bottomHorizHookCell ρ s) = 1 := by
  rw [YoungDiagram.armLength_def, rowLen_bottomHorizHookCell hs, bottomHorizHookCell_def]
  dsimp only; omega

/-- In `ρ ∈ odds n`, for `3 ≤ s` and `s ∈ ρ.parts`, `bottomHorizHookCell ρ s` has leg length `0`.
-/
theorem legLength_bottomHorizHookCell {n : ℕ} {ρ : n.Partition} (hρ : ρ ∈ odds n) {s : ℕ}
    (hs3 : 3 ≤ s) (hs : s ∈ ρ.parts) :
    (YoungDiagram.ofPartition ρ).legLength (bottomHorizHookCell ρ s) = 0 := by
  obtain ⟨k, hk⟩ := mem_odds_iff.mp hρ s hs
  have hcnt0 : ρ.parts.count (s - 1) = 0 := Multiset.count_eq_zero.mpr fun hm ↦
    (Nat.not_even_iff_odd.mpr (mem_odds_iff.mp hρ (s - 1) hm)) ⟨k, by omega⟩
  have hdrop : (YoungDiagram.ofPartition ρ).colLen (s - 2) -
      (YoungDiagram.ofPartition ρ).colLen (s - 1) = 0 := by
    simpa [show s - 2 + 1 = s - 1 by omega, hcnt0] using
      (YoungDiagram.ofPartition ρ).colLen_sub_colLen_add_eq_sum_rowMult (s - 2) 1
  have := (YoungDiagram.ofPartition ρ).colLen_anti (s - 2) (s - 1) (by omega)
  have := colLen_sub_one_pos_of_mem_parts hs
  rw [YoungDiagram.legLength_def, bottomHorizHookCell_def]; dsimp only; omega

/-- In `ρ ∈ odds n`, for `3 ≤ s` and `s ∈ ρ.parts`, `bottomHorizHookCell ρ s` is in `hookCells 2`.
-/
theorem bottomHorizHookCell_mem_hookCells_two {n : ℕ} {ρ : n.Partition} (hρ : ρ ∈ odds n) {s : ℕ}
    (hs3 : 3 ≤ s) (hs : s ∈ ρ.parts) :
    bottomHorizHookCell ρ s ∈ (YoungDiagram.ofPartition ρ).hookCells 2 := by
  have hrow := rowLen_bottomHorizHookCell hs
  rw [YoungDiagram.mem_hookCells]; refine ⟨?_, ?_⟩
  · rw [bottomHorizHookCell_def] at hrow ⊢
    exact YoungDiagram.mem_iff_lt_rowLen.mpr (by dsimp only at hrow ⊢; omega)
  · rw [YoungDiagram.hookLength_def, armLength_bottomHorizHookCell (by omega) hs,
      legLength_bottomHorizHookCell hρ hs3 hs]

/-- The cell $V_1(\rho)$ in the second-bottommost row of length `1` of a partition `ρ`. -/
def secondBottomVertHookCell {n : ℕ} (ρ : n.Partition) : ℕ × ℕ :=
  ((YoungDiagram.ofPartition ρ).colLen 0 - 2, 0)

theorem secondBottomVertHookCell_def {n : ℕ} (ρ : n.Partition) :
    secondBottomVertHookCell ρ = ((YoungDiagram.ofPartition ρ).colLen 0 - 2, 0) := by rfl

/-- Whenever `2 ≤ ρ.parts.count 1`, the row containing `secondBottomVertHookCell ρ` has length `1`.
-/
theorem rowLen_secondBottomVertHookCell {n : ℕ} {ρ : n.Partition} (h1 : 2 ≤ ρ.parts.count 1) :
    (YoungDiagram.ofPartition ρ).rowLen (secondBottomVertHookCell ρ).1 = 1 := by
  have hdrop : (YoungDiagram.ofPartition ρ).colLen 0 -
      (YoungDiagram.ofPartition ρ).colLen 1 = ρ.parts.count 1 := by
    simpa using (YoungDiagram.ofPartition ρ).colLen_sub_colLen_add_eq_sum_rowMult 0 1
  rw [secondBottomVertHookCell_def]
  exact rowLen_eq_of_colLen_bounds _ Nat.one_pos
    (by simp only [Nat.sub_self]; omega) (by dsimp only; omega)

/-- Whenever `2 ≤ ρ.parts.count 1`, `secondBottomVertHookCell ρ` has arm length `0`. -/
theorem armLength_secondBottomVertHookCell {n : ℕ} {ρ : n.Partition} (h1 : 2 ≤ ρ.parts.count 1) :
    (YoungDiagram.ofPartition ρ).armLength (secondBottomVertHookCell ρ) = 0 := by
  rw [YoungDiagram.armLength_def, rowLen_secondBottomVertHookCell h1, secondBottomVertHookCell_def]
  rfl

/-- Whenever `2 ≤ ρ.parts.count 1`, `secondBottomVertHookCell ρ` has leg length `1`. -/
theorem legLength_secondBottomVertHookCell {n : ℕ} {ρ : n.Partition} (h1 : 2 ≤ ρ.parts.count 1) :
    (YoungDiagram.ofPartition ρ).legLength (secondBottomVertHookCell ρ) = 1 := by
  have hdrop : (YoungDiagram.ofPartition ρ).colLen 0 -
      (YoungDiagram.ofPartition ρ).colLen 1 = ρ.parts.count 1 := by
    simpa using (YoungDiagram.ofPartition ρ).colLen_sub_colLen_add_eq_sum_rowMult 0 1
  rw [YoungDiagram.legLength_def, secondBottomVertHookCell_def]; dsimp only; omega

/-- Whenever `2 ≤ ρ.parts.count 1`, `secondBottomVertHookCell ρ` belongs to `hookCells 2`. -/
theorem secondBottomVertHookCell_mem_hookCells_two {n : ℕ} {ρ : n.Partition}
    (h1 : 2 ≤ ρ.parts.count 1) :
    secondBottomVertHookCell ρ ∈ (YoungDiagram.ofPartition ρ).hookCells 2 := by
  have hrow := rowLen_secondBottomVertHookCell h1
  rw [YoungDiagram.mem_hookCells]; refine ⟨?_, ?_⟩
  · rw [secondBottomVertHookCell_def] at hrow ⊢
    exact YoungDiagram.mem_iff_lt_rowLen.mpr (by dsimp only at hrow ⊢; omega)
  · rw [YoungDiagram.hookLength_def, armLength_secondBottomVertHookCell h1,
      legLength_secondBottomVertHookCell h1]

/-! ### Section 4: Marked Hook-Length-Two Pair Finsets `𝒪` and `𝒟` -/

/-- The finset $\mathcal{O}$ of pairs `(p, S)` with `p ∈ boundedOdds L n` and `S` a two-element
subset of `(YoungDiagram.ofPartition p).hookCells 2`. -/
def oddHookTwoPairs (L n : ℕ) : Finset (n.Partition × Finset (ℕ × ℕ)) :=
  (boundedOdds L n).biUnion fun p ↦
    (((YoungDiagram.ofPartition p).hookCells 2).powersetCard 2).image (p, ·)

theorem oddHookTwoPairs_def (L n : ℕ) :
    oddHookTwoPairs L n = (boundedOdds L n).biUnion fun p ↦
      (((YoungDiagram.ofPartition p).hookCells 2).powersetCard 2).image (p, ·) := by rfl

/-- The finset $\mathcal{D}$ of pairs `(p, S)` with `p ∈ boundedDistincts L n` and `S` a
two-element subset of `(YoungDiagram.ofPartition p).hookCells 2`. -/
def distinctHookTwoPairs (L n : ℕ) : Finset (n.Partition × Finset (ℕ × ℕ)) :=
  (boundedDistincts L n).biUnion fun p ↦
    (((YoungDiagram.ofPartition p).hookCells 2).powersetCard 2).image (p, ·)

theorem distinctHookTwoPairs_def (L n : ℕ) :
    distinctHookTwoPairs L n = (boundedDistincts L n).biUnion fun p ↦
      (((YoungDiagram.ofPartition p).hookCells 2).powersetCard 2).image (p, ·) := by rfl

@[simp, grind =] theorem mem_oddHookTwoPairs {L n : ℕ} {x : n.Partition × Finset (ℕ × ℕ)} :
    x ∈ oddHookTwoPairs L n ↔ x.1 ∈ boundedOdds L n ∧
      x.2 ∈ ((YoungDiagram.ofPartition x.1).hookCells 2).powersetCard 2 := by
  obtain ⟨p, S⟩ := x; simp [oddHookTwoPairs_def]

@[simp, grind =] theorem mem_distinctHookTwoPairs {L n : ℕ} {x : n.Partition × Finset (ℕ × ℕ)} :
    x ∈ distinctHookTwoPairs L n ↔ x.1 ∈ boundedDistincts L n ∧
      x.2 ∈ ((YoungDiagram.ofPartition x.1).hookCells 2).powersetCard 2 := by
  obtain ⟨p, S⟩ := x; simp [distinctHookTwoPairs_def]

private theorem card_biUnion_powersetCard_two {n : ℕ} (B : Finset n.Partition) :
    #(B.biUnion fun p ↦ (((YoungDiagram.ofPartition p).hookCells 2).powersetCard 2).image (p, ·)) =
      ∑ p ∈ B, (p.hookCount 2).choose 2 := by
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2,
      Finset.card_powersetCard, ← YoungDiagram.hookCount_def, ← hookCount_def]
  · intro p₁ _ p₂ _ hne; refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    rcases Finset.mem_image.mp hx₁ with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨_, _, heq⟩; exact hne (Prod.mk.inj heq).1.symm

/-- `#(oddHookTwoPairs L n)` as a sum over `boundedOdds L n`. -/
theorem card_oddHookTwoPairs_eq_sum_boundedOdds (L n : ℕ) :
    #(oddHookTwoPairs L n) = ∑ p ∈ boundedOdds L n, (p.hookCount 2).choose 2 :=
  card_biUnion_powersetCard_two (boundedOdds L n)

/-- `#(oddHookTwoPairs L n)` equals $\sum_{m \ge 0} \binom{m}{2} a_2(L, m, n)$. -/
theorem card_oddHookTwoPairs (L n : ℕ) :
    #(oddHookTwoPairs L n) = ∑ᶠ m : ℕ, m.choose 2 * oddHookTwoCount L m n := by
  rw [card_oddHookTwoPairs_eq_sum_boundedOdds,
    ← sum_range_choose_two_mul_oddHookTwoCount_eq, ← finsum_choose_two_mul_oddHookTwoCount]

/-- `#(distinctHookTwoPairs L n)` as a sum over `boundedDistincts L n`. -/
theorem card_distinctHookTwoPairs_eq_sum_boundedDistincts (L n : ℕ) :
    #(distinctHookTwoPairs L n) = ∑ p ∈ boundedDistincts L n, (p.hookCount 2).choose 2 :=
  card_biUnion_powersetCard_two (boundedDistincts L n)

/-- `#(distinctHookTwoPairs L n)` equals $\sum_{m \ge 0} \binom{m}{2} b_2(L, m, n)$. -/
theorem card_distinctHookTwoPairs (L n : ℕ) :
    #(distinctHookTwoPairs L n) = ∑ᶠ m : ℕ, m.choose 2 * distinctHookTwoCount L m n := by
  rw [card_distinctHookTwoPairs_eq_sum_boundedDistincts,
    ← sum_range_choose_two_mul_distinctHookTwoCount_eq,
    ← finsum_choose_two_mul_distinctHookTwoCount]

theorem oddHookTwoPairs_mono {L₁ L₂ : ℕ} (hL : L₁ ≤ L₂) (n : ℕ) :
    oddHookTwoPairs L₁ n ⊆ oddHookTwoPairs L₂ n := fun _ hx ↦
  mem_oddHookTwoPairs.mpr ⟨boundedOdds_mono hL n (mem_oddHookTwoPairs.mp hx).1,
    (mem_oddHookTwoPairs.mp hx).2⟩

theorem distinctHookTwoPairs_mono {L₁ L₂ : ℕ} (hL : L₁ ≤ L₂) (n : ℕ) :
    distinctHookTwoPairs L₁ n ⊆ distinctHookTwoPairs L₂ n := fun _ hx ↦
  mem_distinctHookTwoPairs.mpr ⟨boundedDistincts_mono hL n (mem_distinctHookTwoPairs.mp hx).1,
    (mem_distinctHookTwoPairs.mp hx).2⟩

/-- For $L = 1$, no odd partition of `n` into parts at most `1` has two hooks of length `2`. -/
@[simp, grind =] theorem oddHookTwoPairs_one_left (n : ℕ) : oddHookTwoPairs 1 n = ∅ := by
  rw [← Finset.card_eq_zero, card_oddHookTwoPairs_eq_sum_boundedOdds, Finset.sum_eq_zero]
  intro p hp; have := hookCount_two_of_mem_boundedOdds hp
  have : #{i ∈ Finset.Icc 2 1 | 1 ≤ p.parts.count (2 * i - 1)} = 0 := by simp
  have : #{i ∈ Finset.Icc 1 1 | 2 ≤ p.parts.count (2 * i - 1)} ≤ 1 :=
    (Finset.card_filter_le _ _).trans (by simp)
  exact Nat.choose_eq_zero_of_lt (by omega)

@[simp, grind =] theorem oddHookTwoPairs_zero_left (n : ℕ) : oddHookTwoPairs 0 n = ∅ :=
  Finset.subset_empty.mp ((oddHookTwoPairs_mono (Nat.zero_le 1) n).trans_eq
    (oddHookTwoPairs_one_left n))

/-- No partition of `n < 6` into distinct parts has two cells of hook length `2`. -/
theorem distinctHookTwoPairs_eq_empty_of_lt_six (L : ℕ) {n : ℕ} (hn : n < 6) :
    distinctHookTwoPairs L n = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; rintro ⟨p, S⟩ hmem
  simp only [mem_distinctHookTwoPairs, Finset.mem_powersetCard] at hmem
  obtain ⟨hp, hS_sub, hS_card⟩ := hmem; have hp_dist := (mem_boundedDistincts.mp hp).1
  obtain ⟨c₁, hc₁, c₂, hc₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  obtain ⟨hgap₁, hsnd₁⟩ := (mem_hookCells_two_iff_of_mem_distincts hp_dist).mp (hS_sub hc₁)
  obtain ⟨hgap₂, hsnd₂⟩ := (mem_hookCells_two_iff_of_mem_distincts hp_dist).mp (hS_sub hc₂)
  have hrow_ne : c₁.1 ≠ c₂.1 := fun hfst ↦ hne (Prod.ext hfst (by rw [hsnd₁, hsnd₂, hfst]))
  suffices h6 : ∀ i j : ℕ, i < j →
      2 ≤ (YoungDiagram.ofPartition p).rowLen i - (YoungDiagram.ofPartition p).rowLen (i + 1) →
      2 ≤ (YoungDiagram.ofPartition p).rowLen j - (YoungDiagram.ofPartition p).rowLen (j + 1) →
      6 ≤ n by
    rcases lt_or_gt_of_ne hrow_ne with hij | hji
    · exact (not_le.mpr hn) (h6 c₁.1 c₂.1 hij hgap₁ hgap₂)
    · exact (not_le.mpr hn) (h6 c₂.1 c₁.1 hji hgap₂ hgap₁)
  intro i j hij hgi hgj
  have hj_col : j < (YoungDiagram.ofPartition p).colLen 0 :=
    YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega))
  have := (YoungDiagram.ofPartition p).rowLen_anti (i + 1) j (by omega)
  have hpair : ({i, j} : Finset ℕ) ⊆ Finset.range ((YoungDiagram.ofPartition p).colLen 0) := by
    intro k hk; rcases Finset.mem_insert.mp hk with rfl | hkj
    · exact Finset.mem_range.mpr (hij.trans hj_col)
    · exact Finset.mem_singleton.mp hkj ▸ Finset.mem_range.mpr hj_col
  have hsum_le : (YoungDiagram.ofPartition p).rowLen i +
      (YoungDiagram.ofPartition p).rowLen j ≤ n :=
    calc (YoungDiagram.ofPartition p).rowLen i + (YoungDiagram.ofPartition p).rowLen j
        = ∑ k ∈ ({i, j} : Finset ℕ), (YoungDiagram.ofPartition p).rowLen k :=
          (Finset.sum_pair hij.ne).symm
      _ ≤ ∑ k ∈ Finset.range ((YoungDiagram.ofPartition p).colLen 0),
          (YoungDiagram.ofPartition p).rowLen k := Finset.sum_le_sum_of_subset hpair
      _ = (YoungDiagram.ofPartition p).card :=
          ((YoungDiagram.ofPartition p).card_eq_sum_range_rowLen le_rfl).symm
      _ = n := YoungDiagram.card_ofPartition p
  omega

/-- For $L = 2$, no partition of `n` into distinct parts at most `2` has two hooks of length `2`. -/
@[simp, grind =] theorem distinctHookTwoPairs_two_left (n : ℕ) : distinctHookTwoPairs 2 n = ∅ := by
  rcases lt_or_ge n 6 with hn | hn
  · exact distinctHookTwoPairs_eq_empty_of_lt_six 2 hn
  · rw [Finset.eq_empty_iff_forall_notMem]; rintro ⟨p, S⟩ hmem
    obtain ⟨hp_nodup, hp_le⟩ :=
      mem_boundedDistincts_iff_nodup_and_le.mp (mem_distinctHookTwoPairs.mp hmem).1
    have hsub : p.parts.toFinset ⊆ {1, 2} := fun x hx ↦ by
      have hxm := Multiset.mem_toFinset.mp hx; have := p.parts_pos hxm; have := hp_le x hxm
      rw [Finset.mem_insert, Finset.mem_singleton]; omega
    have hsum : n ≤ 3 :=
      calc n = p.parts.sum := p.parts_sum.symm
        _ = ∑ x ∈ p.parts.toFinset, p.parts.count x • x := Finset.sum_multiset_count p.parts
        _ ≤ ∑ x ∈ p.parts.toFinset, x := Finset.sum_le_sum fun x _ ↦ by
          have hc : p.parts.count x ≤ 1 := Multiset.nodup_iff_count_le_one.mp hp_nodup x
          simp only [smul_eq_mul]; rcases eq_or_ne (p.parts.count x) 0 with h0 | _
          · simp [h0]
          · simp [show p.parts.count x = 1 by omega]
        _ ≤ ∑ x ∈ ({1, 2} : Finset ℕ), x := Finset.sum_le_sum_of_subset hsub
        _ = 3 := by decide
    omega

@[simp, grind =] theorem distinctHookTwoPairs_one_left (n : ℕ) : distinctHookTwoPairs 1 n = ∅ :=
  Finset.subset_empty.mp ((distinctHookTwoPairs_mono (by omega : 1 ≤ 2) n).trans_eq
    (distinctHookTwoPairs_two_left n))

@[simp, grind =] theorem distinctHookTwoPairs_zero_left (n : ℕ) : distinctHookTwoPairs 0 n = ∅ :=
  Finset.subset_empty.mp ((distinctHookTwoPairs_mono (Nat.zero_le 2) n).trans_eq
    (distinctHookTwoPairs_two_left n))

/-! ### Section 5: Explicit Combinatorial Glaisher Bijection `g` -/

private def binaryExponents (c : ℕ) : Finset ℕ :=
  (Finset.range c).filter fun k ↦ c.testBit k = true

private def shiftDownFinset (S : Finset ℕ) : Finset ℕ := (S.erase 0).image (· - 1)

private theorem sum_two_pow_decomp (S : Finset ℕ) :
    ∑ k ∈ S, 2 ^ k = (if 0 ∈ S then 1 else 0) + 2 * ∑ j ∈ shiftDownFinset S, 2 ^ j := by
  have hsplit : ∑ k ∈ S, 2 ^ k = (if 0 ∈ S then 1 else 0) + ∑ k ∈ S.erase 0, 2 ^ k := by
    by_cases h0 : 0 ∈ S
    · simp only [h0, ↓reduceIte]; exact (Finset.add_sum_erase S (fun k ↦ 2 ^ k) h0).symm
    · simp [h0]
  rw [hsplit, shiftDownFinset, Finset.sum_image, Finset.mul_sum]
  · congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have : k ≠ 0 := (Finset.mem_erase.mp hk).1
    conv_lhs => rw [show k = k - 1 + 1 by omega, pow_succ']
  · intro k₁ hk₁ k₂ hk₂ heq
    have := (Finset.mem_erase.mp hk₁).1; have := (Finset.mem_erase.mp hk₂).1
    dsimp only at heq; omega

private theorem shiftDown_binaryExponents (c : ℕ) :
    shiftDownFinset (binaryExponents c) = binaryExponents (c / 2) := by
  ext j; simp only [shiftDownFinset, binaryExponents, Finset.mem_image, Finset.mem_erase,
    Finset.mem_filter, Finset.mem_range]
  refine ⟨?_, fun ⟨hj, hbit⟩ ↦
    ⟨j + 1, ⟨Nat.succ_ne_zero j, by omega, by rwa [Nat.testBit_succ]⟩, rfl⟩⟩
  rintro ⟨k, ⟨hk0, _, hbit⟩, rfl⟩; rw [show k = (k - 1) + 1 by omega, Nat.testBit_succ] at hbit
  have : ¬ c / 2 < 2 ^ (k - 1) := fun h ↦
    Bool.false_ne_true ((Nat.testBit_eq_false_of_lt h).symm.trans hbit)
  have := (k - 1).lt_two_pow_self; exact ⟨by omega, hbit⟩

private theorem zero_mem_binaryExponents_iff (c : ℕ) : 0 ∈ binaryExponents c ↔ c % 2 = 1 := by
  simp only [binaryExponents, Finset.mem_filter, Finset.mem_range, Nat.testBit_zero,
    decide_eq_true_eq]; omega

private theorem sum_two_pow_binaryExponents (c : ℕ) : ∑ k ∈ binaryExponents c, 2 ^ k = c := by
  induction c using Nat.strong_induction_on with
  | ind c ih =>
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · simp [binaryExponents]
    · rw [sum_two_pow_decomp, shiftDown_binaryExponents, ih (c / 2) (Nat.div_lt_self hc (by omega))]
      by_cases h0 : 0 ∈ binaryExponents c
      · have := (zero_mem_binaryExponents_iff c).mp h0; simp only [h0, ↓reduceIte]; omega
      · have := mt (zero_mem_binaryExponents_iff c).mpr h0; simp only [h0, ↓reduceIte]; omega

private theorem binaryExponents_sum_two_pow (S : Finset ℕ) :
    binaryExponents (∑ k ∈ S, 2 ^ k) = S := by
  suffices hgen : ∀ N : ℕ, ∀ A : Finset ℕ, ∑ k ∈ A, 2 ^ k = N → binaryExponents N = A from
    hgen _ S rfl
  intro N; induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro A hA; rcases Nat.eq_zero_or_pos N with rfl | hN
    · rw [Finset.sum_eq_zero_iff] at hA
      rw [Finset.eq_empty_iff_forall_notMem.mpr fun k hk ↦ (Nat.two_pow_pos k).ne' (hA k hk)]
      simp [binaryExponents]
    · rw [sum_two_pow_decomp] at hA
      have h0iff : 0 ∈ binaryExponents N ↔ 0 ∈ A := by
        rw [zero_mem_binaryExponents_iff]
        by_cases ha : 0 ∈ A <;> simp only [ha, ↓reduceIte] at hA <;>
          simp only [ha, iff_true, iff_false] <;> omega
      have hdiv : ∑ j ∈ shiftDownFinset A, 2 ^ j = N / 2 := by
        by_cases ha : 0 ∈ A <;> simp only [ha, ↓reduceIte] at hA <;> omega
      have hshift : shiftDownFinset (binaryExponents N) = shiftDownFinset A := by
        rw [shiftDown_binaryExponents]; exact ih (N / 2) (Nat.div_lt_self hN (by omega)) _ hdiv
      ext k; rcases k with _ | k
      · exact h0iff
      · have hmem : ∀ X : Finset ℕ, k + 1 ∈ X ↔ k ∈ shiftDownFinset X := fun X ↦ by
          simp only [shiftDownFinset, Finset.mem_image, Finset.mem_erase]
          exact ⟨fun h ↦ ⟨k + 1, ⟨Nat.succ_ne_zero k, h⟩, rfl⟩,
            fun ⟨m, ⟨_, hm⟩, _⟩ ↦ (show m = k + 1 by omega) ▸ hm⟩
        rw [hmem, hmem, hshift]

private theorem ordProj_two_mul_odd (k : ℕ) {u : ℕ} (hu : Odd u) :
    ordProj[2] (2 ^ k * u) = 2 ^ k := by
  have hu0 : u ≠ 0 := by obtain ⟨m, rfl⟩ := hu; omega
  have hfact_u : u.factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by rwa [← even_iff_two_dvd, Nat.not_even_iff_odd])
  rw [Nat.ordProj_mul 2 (pow_ne_zero k two_ne_zero) hu0]
  simp [Nat.factorization_pow, Nat.prime_two.factorization_self, hfact_u]

private theorem ordCompl_two_mul_odd (k : ℕ) {u : ℕ} (hu : Odd u) :
    ordCompl[2] (2 ^ k * u) = u := by
  rw [ordProj_two_mul_odd k hu, Nat.mul_div_right _ (Nat.two_pow_pos k)]

private def glaisherToOddsParts (s : Multiset ℕ) : Multiset ℕ :=
  s.bind fun x ↦ Multiset.replicate (ordProj[2] x) (ordCompl[2] x)

private def glaisherToDistinctsFinset (s : Multiset ℕ) : Finset ℕ :=
  s.toFinset.biUnion fun u ↦ (binaryExponents (s.count u)).image fun k ↦ 2 ^ k * u

private theorem sum_glaisherToOddsParts (s : Multiset ℕ) :
    (glaisherToOddsParts s).sum = s.sum := by
  rw [glaisherToOddsParts, Multiset.sum_bind]; congr 1
  exact (Multiset.map_congr rfl fun x _ ↦ by
    rw [Multiset.sum_replicate, smul_eq_mul, Nat.ordProj_mul_ordCompl_eq_self]; rfl).trans
    (Multiset.map_id s)

private theorem odd_and_pos_of_mem_glaisherToOddsParts {s : Multiset ℕ} (hs : ∀ x ∈ s, 0 < x)
    {y : ℕ} (hy : y ∈ glaisherToOddsParts s) : 0 < y ∧ Odd y := by
  rcases Multiset.mem_bind.mp hy with ⟨x, hxs, hyr⟩
  have hx0 : x ≠ 0 := (hs x hxs).ne'; rw [(Multiset.mem_replicate.mp hyr).2]
  refine ⟨Nat.ordCompl_pos 2 hx0, ?_⟩
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd]; exact Nat.not_dvd_ordCompl Nat.prime_two hx0

private theorem pairwiseDisjoint_glaisherToDistincts {s : Multiset ℕ} (hodd : ∀ u ∈ s, Odd u) :
    Set.PairwiseDisjoint (↑s.toFinset : Set ℕ)
      (fun u ↦ (binaryExponents (s.count u)).image fun k ↦ 2 ^ k * u) := by
  intro u₁ hu₁ u₂ hu₂ hne; rw [Finset.mem_coe, Multiset.mem_toFinset] at hu₁ hu₂
  refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
  rcases Finset.mem_image.mp hx₁ with ⟨k₁, _, rfl⟩
  rcases Finset.mem_image.mp hx₂ with ⟨k₂, _, heq⟩
  have hcompl := congrArg (ordCompl[2] ·) heq
  rw [ordCompl_two_mul_odd k₁ (hodd u₁ hu₁), ordCompl_two_mul_odd k₂ (hodd u₂ hu₂)] at hcompl
  exact hne hcompl.symm

private theorem two_pow_mul_injective {u : ℕ} (hu : 0 < u) :
    Function.Injective (fun k : ℕ ↦ 2 ^ k * u) := fun _ _ heq ↦
  (Nat.pow_right_injective (by omega : 2 ≤ 2)) (Nat.eq_of_mul_eq_mul_right hu heq)

/-- **Glaisher's forward map $g$** on partitions of `n`, replacing each part $x = 2^s u$ ($u$ odd)
by $2^s$ copies of $u$. Restricted to `distincts n`, this is Glaisher's bijection onto `odds n`. -/
def glaisherToOdds {n : ℕ} (p : n.Partition) : n.Partition :=
  ⟨glaisherToOddsParts p.parts,
    fun hy ↦ (odd_and_pos_of_mem_glaisherToOddsParts (fun _ ↦ p.parts_pos) hy).1,
    by rw [sum_glaisherToOddsParts, p.parts_sum]⟩

theorem glaisherToOdds_parts {n : ℕ} (p : n.Partition) :
    (glaisherToOdds p).parts =
      p.parts.bind fun x ↦ Multiset.replicate (ordProj[2] x) (ordCompl[2] x) := by rfl

/-- `glaisherToOdds` produces an odd partition of `n`. -/
theorem glaisherToOdds_mem_odds {n : ℕ} (p : n.Partition) :
    glaisherToOdds p ∈ odds n :=
  mem_odds_iff.mpr fun _ hy ↦
    (odd_and_pos_of_mem_glaisherToOddsParts (fun _ ↦ p.parts_pos) hy).2

/-- **Glaisher's inverse map $g^{-1}$** from odd partitions of `n` to distinct partitions of `n`,
expanding the multiplicity of each odd part $u$ in binary into distinct parts $2^k u$. -/
def glaisherToDistincts {n : ℕ} (p : n.Partition) (hp : p ∈ odds n) : n.Partition where
  parts := (glaisherToDistinctsFinset p.parts).val
  parts_pos hx := by
    rw [← Finset.mem_def, glaisherToDistinctsFinset, Finset.mem_biUnion] at hx
    rcases hx with ⟨u, hu, hxu⟩; rcases Finset.mem_image.mp hxu with ⟨k, _, rfl⟩
    exact Nat.mul_pos (Nat.two_pow_pos k) (p.parts_pos (Multiset.mem_toFinset.mp hu))
  parts_sum := by
    rw [← Multiset.map_id (glaisherToDistinctsFinset p.parts).val, ← Finset.sum_eq_multiset_sum]
    simp only [id_eq]; rw [glaisherToDistinctsFinset,
      Finset.sum_biUnion (pairwiseDisjoint_glaisherToDistincts (mem_odds_iff.mp hp))]
    have hinner : ∑ u ∈ p.parts.toFinset,
          ∑ x ∈ (binaryExponents (p.parts.count u)).image (fun k ↦ 2 ^ k * u), x =
        ∑ u ∈ p.parts.toFinset, p.parts.count u • u :=
      Finset.sum_congr rfl fun u hu ↦ by
        rw [Finset.sum_image fun _ _ _ _ h ↦
            two_pow_mul_injective (p.parts_pos (Multiset.mem_toFinset.mp hu)) h,
          ← Finset.sum_mul, sum_two_pow_binaryExponents, smul_eq_mul]
    rw [hinner, ← Finset.sum_multiset_count, p.parts_sum]

/-- `glaisherToDistincts` produces a partition of `n` into distinct parts. -/
theorem glaisherToDistincts_mem_distincts {n : ℕ} (p : n.Partition) (hp : p ∈ odds n) :
    glaisherToDistincts p hp ∈ distincts n :=
  mem_distincts_iff.mpr (glaisherToDistinctsFinset p.parts).nodup

private theorem count_glaisherToOddsParts_of_nodup {n : ℕ} {p : n.Partition}
    (hp : p ∈ distincts n) {u : ℕ} (hu : Odd u) :
    (glaisherToOddsParts p.parts).count u =
      ∑ k ∈ (Finset.range (n + 1)).filter (fun k ↦ 2 ^ k * u ∈ p.parts), 2 ^ k := by
  have hval : p.parts = p.parts.toFinset.val := by
    simp [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr (mem_distincts_iff.mp hp)]
  rw [glaisherToOddsParts, Multiset.count_bind]; conv_lhs => rw [hval]
  rw [← Finset.sum_eq_multiset_sum]; simp only [Multiset.count_replicate]
  rw [Finset.sum_ite]; simp only [Finset.sum_const_zero, add_zero]
  refine Finset.sum_bij (fun x _ ↦ x.factorization 2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro x hx; rw [Finset.mem_filter, Multiset.mem_toFinset] at hx
    have hx_pos := p.parts_pos hx.1; have := p.le_of_mem_parts hx.1
    have hx_eq : 2 ^ (x.factorization 2) * u = x := by
      rw [← hx.2, Nat.ordProj_mul_ordCompl_eq_self]
    have := (x.factorization 2).lt_two_pow_self; have := Nat.ordProj_le 2 hx_pos.ne'
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hx_eq.symm ▸ hx.1⟩
  · intro x₁ hx₁ x₂ hx₂ heq; rw [Finset.mem_filter] at hx₁ hx₂
    calc x₁ = ordProj[2] x₁ * ordCompl[2] x₁ := (Nat.ordProj_mul_ordCompl_eq_self x₁ 2).symm
      _ = 2 ^ (x₁.factorization 2) * u := by rw [hx₁.2]
      _ = 2 ^ (x₂.factorization 2) * u := by rw [heq]
      _ = ordProj[2] x₂ * ordCompl[2] x₂ := by rw [hx₂.2]
      _ = x₂ := Nat.ordProj_mul_ordCompl_eq_self x₂ 2
  · intro k hk; rw [Finset.mem_filter] at hk
    exact ⟨2 ^ k * u,
      Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hk.2, ordCompl_two_mul_odd k hu⟩,
      (Nat.pow_right_injective (by omega : 2 ≤ 2)) (ordProj_two_mul_odd k hu)⟩

@[simp]
theorem glaisherToDistincts_glaisherToOdds {n : ℕ} (p : n.Partition) (hp : p ∈ distincts n) :
    glaisherToDistincts (glaisherToOdds p) (glaisherToOdds_mem_odds p) = p := by
  let q := glaisherToOdds p
  have hnodup_lhs := (glaisherToDistinctsFinset q.parts).nodup
  refine Nat.Partition.ext
    ((Multiset.Nodup.ext hnodup_lhs (mem_distincts_iff.mp hp)).mpr fun x ↦ ?_)
  change x ∈ glaisherToDistinctsFinset q.parts ↔ x ∈ p.parts
  rcases Nat.eq_zero_or_pos x with rfl | hx_pos
  · exact ⟨fun h0 ↦ False.elim ((Nat.lt_irrefl 0)
        ((glaisherToDistincts q (glaisherToOdds_mem_odds p)).parts_pos h0)),
      fun h0 ↦ False.elim ((Nat.lt_irrefl 0) (p.parts_pos h0))⟩
  · let k := x.factorization 2; let u := ordCompl[2] x
    have hu_odd : Odd u := by
      rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
      exact Nat.not_dvd_ordCompl Nat.prime_two hx_pos.ne'
    have hu_pos := Nat.ordCompl_pos 2 hx_pos.ne'
    have hx_eq : 2 ^ k * u = x := Nat.ordProj_mul_ordCompl_eq_self x 2
    have hexp : binaryExponents (q.parts.count u) =
        (Finset.range (n + 1)).filter fun j ↦ 2 ^ j * u ∈ p.parts := by
      change binaryExponents ((glaisherToOddsParts p.parts).count u) = _
      rw [count_glaisherToOddsParts_of_nodup hp hu_odd, binaryExponents_sum_two_pow]
    rw [glaisherToDistinctsFinset, Finset.mem_biUnion]; constructor
    · rintro ⟨u', hu', hxu'⟩; rcases Finset.mem_image.mp hxu' with ⟨k', hk', heq⟩
      have hu'_odd := mem_odds_iff.mp (glaisherToOdds_mem_odds p) u'
        (Multiset.mem_toFinset.mp hu')
      have hu_eq : u' = u := by
        have := congrArg (ordCompl[2] ·) heq; rwa [ordCompl_two_mul_odd k' hu'_odd] at this
      subst hu_eq; have hk_eq := two_pow_mul_injective hu_pos (heq.trans hx_eq.symm)
      subst hk_eq; rw [hexp, Finset.mem_filter] at hk'; exact hx_eq ▸ hk'.2
    · intro hxp; have := p.le_of_mem_parts hxp; have := k.lt_two_pow_self
      have : 2 ^ k ≤ x := Nat.ordProj_le 2 hx_pos.ne'
      have hk_mem : k ∈ binaryExponents (q.parts.count u) := by
        rw [hexp, Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, hx_eq.symm ▸ hxp⟩
      have hu_cnt_pos : 0 < q.parts.count u := by
        by_contra h0; rw [show q.parts.count u = 0 by omega] at hk_mem
        simp [binaryExponents] at hk_mem
      exact ⟨u, Multiset.mem_toFinset.mpr (Multiset.count_pos.mp hu_cnt_pos),
        Finset.mem_image.mpr ⟨k, hk_mem, hx_eq⟩⟩

@[simp] theorem glaisherToOdds_glaisherToDistincts {n : ℕ} (p : n.Partition) (hp : p ∈ odds n) :
    glaisherToOdds (glaisherToDistincts p hp) = p := by
  refine Nat.Partition.ext (Multiset.ext.mpr fun v ↦ ?_)
  change (glaisherToOddsParts (glaisherToDistinctsFinset p.parts).val).count v = p.parts.count v
  rw [glaisherToOddsParts, Multiset.count_bind, ← Finset.sum_eq_multiset_sum,
    glaisherToDistinctsFinset,
    Finset.sum_biUnion (pairwiseDisjoint_glaisherToDistincts (mem_odds_iff.mp hp))]
  have hinner : ∑ u ∈ p.parts.toFinset,
        ∑ x ∈ (binaryExponents (p.parts.count u)).image (fun k ↦ 2 ^ k * u),
          (Multiset.replicate (ordProj[2] x) (ordCompl[2] x)).count v =
      ∑ u ∈ p.parts.toFinset, if u = v then p.parts.count u else 0 :=
    Finset.sum_congr rfl fun u hu ↦ by
      have hu_mem := Multiset.mem_toFinset.mp hu; have hu_odd := mem_odds_iff.mp hp u hu_mem
      rw [Finset.sum_image fun _ _ _ _ h ↦ two_pow_mul_injective (p.parts_pos hu_mem) h]
      have hterm : ∑ k ∈ binaryExponents (p.parts.count u),
            (Multiset.replicate (ordProj[2] (2 ^ k * u)) (ordCompl[2] (2 ^ k * u))).count v =
          ∑ k ∈ binaryExponents (p.parts.count u), if u = v then 2 ^ k else 0 :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [ordProj_two_mul_odd k hu_odd, Nat.mul_div_right _ (Nat.two_pow_pos k),
            Multiset.count_replicate]
      rw [hterm]; split_ifs with huv
      · exact sum_two_pow_binaryExponents (p.parts.count u)
      · simp
  rw [hinner]; by_cases hv : v ∈ p.parts.toFinset
  · simp [hv]
  · rw [Finset.sum_eq_zero]
    · exact (Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hv)).symm
    · intro u hu; have hne : u ≠ v := fun huv ↦ hv (huv ▸ hu); simp [hne]

/-- **Glaisher's bijection** bundled as an equivalence between distinct and odd partitions of `n`.
-/
def glaisherEquiv (n : ℕ) :
    {p : n.Partition // p ∈ distincts n} ≃ {p : n.Partition // p ∈ odds n} where
  toFun p := ⟨glaisherToOdds p.1, glaisherToOdds_mem_odds p.1⟩
  invFun p := ⟨glaisherToDistincts p.1 p.2, glaisherToDistincts_mem_distincts p.1 p.2⟩
  left_inv p := Subtype.ext (glaisherToDistincts_glaisherToOdds p.1 p.2)
  right_inv p := Subtype.ext (glaisherToOdds_glaisherToDistincts p.1 p.2)

@[simp, grind =] theorem glaisherEquiv_apply (n : ℕ) (p : {p : n.Partition // p ∈ distincts n}) :
    (glaisherEquiv n p : n.Partition) = glaisherToOdds p.1 := by rfl

@[simp, grind =] theorem glaisherEquiv_symm_apply (n : ℕ) (p : {p : n.Partition // p ∈ odds n}) :
    ((glaisherEquiv n).symm p : n.Partition) = glaisherToDistincts p.1 p.2 := by rfl

/-- `glaisherToOdds` is injective on `distincts n`. -/
theorem glaisherToOdds_injective {n : ℕ} {p₁ p₂ : n.Partition}
    (hp₁ : p₁ ∈ distincts n) (hp₂ : p₂ ∈ distincts n)
    (h : glaisherToOdds p₁ = glaisherToOdds p₂) : p₁ = p₂ :=
  congrArg Subtype.val
    ((glaisherEquiv n).injective (a₁ := ⟨p₁, hp₁⟩) (a₂ := ⟨p₂, hp₂⟩) (Subtype.ext h))

/-- Equality of parts of `glaisherToOdds` images implies equality of parts of the original distinct
partitions. -/
theorem glaisherToOdds_parts_injective {n₁ n₂ : ℕ} {p₁ : n₁.Partition} {p₂ : n₂.Partition}
    (hp₁ : p₁ ∈ distincts n₁) (hp₂ : p₂ ∈ distincts n₂)
    (h : (glaisherToOdds p₁).parts = (glaisherToOdds p₂).parts) : p₁.parts = p₂.parts := by
  have hn : n₁ = n₂ := by
    rw [← (glaisherToOdds p₁).parts_sum, ← (glaisherToOdds p₂).parts_sum, h]
  subst hn; exact congrArg Partition.parts (glaisherToOdds_injective hp₁ hp₂ (Nat.Partition.ext h))

/-- `glaisherToDistincts` is injective on `odds n`. -/
theorem glaisherToDistincts_injective {n : ℕ} {p₁ p₂ : n.Partition}
    (hp₁ : p₁ ∈ odds n) (hp₂ : p₂ ∈ odds n)
    (h : glaisherToDistincts p₁ hp₁ = glaisherToDistincts p₂ hp₂) : p₁ = p₂ :=
  congrArg Subtype.val
    ((glaisherEquiv n).symm.injective (a₁ := ⟨p₁, hp₁⟩) (a₂ := ⟨p₂, hp₂⟩) (Subtype.ext h))

/-- **Bounded-part image theorem for Glaisher's bijection**: if `p` has parts at most `2 * M`,
then `glaisherToOdds p ∈ boundedOdds M n`. -/
theorem glaisherToOdds_mem_boundedOdds {M n : ℕ} {p : n.Partition}
    (hp : ∀ x ∈ p.parts, x ≤ 2 * M) :
    glaisherToOdds p ∈ boundedOdds M n := by
  rw [mem_boundedOdds_iff_lt_two_mul]
  refine ⟨glaisherToOdds_mem_odds p, fun y hy ↦ ?_⟩
  have hy_odd := (odd_and_pos_of_mem_glaisherToOddsParts (fun _ ↦ p.parts_pos) hy).2
  rcases Multiset.mem_bind.mp hy with ⟨x, hxp, hyr⟩
  rw [(Multiset.mem_replicate.mp hyr).2] at hy_odd ⊢
  have := (Nat.ordCompl_le x 2).trans (hp x hxp)
  have : ordCompl[2] x ≠ 2 * M := fun heq ↦ (Nat.not_even_iff_odd.mpr hy_odd) ⟨M, by omega⟩
  omega

/-- Bundled `glaisherEquiv` form of `glaisherToOdds_mem_boundedOdds`. -/
theorem glaisherEquiv_mem_boundedOdds {M n : ℕ} {p : n.Partition}
    (hp : p ∈ boundedDistincts (2 * M) n) :
    (glaisherEquiv n ⟨p, (mem_boundedDistincts.mp hp).1⟩).1 ∈ boundedOdds M n :=
  glaisherToOdds_mem_boundedOdds (mem_boundedDistincts.mp hp).2

/-! ### Section 6: Concrete Non-Vacuity Benchmark at `L = 2, n = 6` -/

private def partFourTwo : (6 : ℕ).Partition := ⟨([4, 2] : List ℕ), by simp, by decide⟩
private def partThreeTwoOne : (6 : ℕ).Partition := ⟨([3, 2, 1] : List ℕ), by simp, by decide⟩
private def partThreeThree : (6 : ℕ).Partition := ⟨([3, 3] : List ℕ), by simp, by decide⟩
private def partThreeOnes : (6 : ℕ).Partition := ⟨([3, 1, 1, 1] : List ℕ), by simp, by decide⟩

private theorem eq_of_sort_parts_eq {n : ℕ} {p q : n.Partition}
    (h : (p.parts.sort (· ≥ ·) : Multiset ℕ) = q.parts) : p = q :=
  Nat.Partition.ext (by rw [← Multiset.sort_eq p.parts (· ≥ ·), h])

private theorem boundedDistincts_four_six_eq :
    boundedDistincts 4 6 = {partFourTwo, partThreeTwoOne} := by
  ext p; simp only [mem_boundedDistincts_iff_nodup_and_le, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨hnodup, hle⟩ ↦ ?_, ?_⟩
  · have hs := Multiset.pairwise_sort p.parts (· ≥ ·); have hsum := sum_sort_parts p
    have hp_pos : ∀ x ∈ p.parts.sort (· ≥ ·), 0 < x := fun _ hx ↦
      p.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp hx)
    have hp_le : ∀ x ∈ p.parts.sort (· ≥ ·), x ≤ 4 := fun x hx ↦
      hle x ((Multiset.mem_sort (· ≥ ·)).mp hx)
    have hnd := Multiset.coe_nodup.mp ((Multiset.sort_eq p.parts (· ≥ ·)).symm ▸ hnodup)
    suffices h : p.parts.sort (· ≥ ·) = [4, 2] ∨ p.parts.sort (· ≥ ·) = [3, 2, 1] from
      h.imp (fun h1 ↦ eq_of_sort_parts_eq (by rw [h1]; rfl))
        (fun h2 ↦ eq_of_sort_parts_eq (by rw [h2]; rfl))
    generalize p.parts.sort (· ≥ ·) = w at hs hp_pos hp_le hnd hsum
    rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, t⟩⟩⟩⟩⟩ <;> simp_all <;> omega
  · rintro (rfl | rfl)
    · exact ⟨Multiset.coe_nodup.mpr (by decide), by change ∀ x ∈ ([4, 2] : List ℕ), _; decide⟩
    · exact ⟨Multiset.coe_nodup.mpr (by decide), by change ∀ x ∈ ([3, 2, 1] : List ℕ), _; decide⟩

private theorem boundedOdds_two_six_eq :
    boundedOdds 2 6 = {partThreeThree, partThreeOnes, TauCeti.Nat.Partition.ones 6} := by
  ext p; simp only [mem_boundedOdds_iff_odd_and_le, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun hp ↦ ?_, ?_⟩
  · have hs := Multiset.pairwise_sort p.parts (· ≥ ·); have hsum := sum_sort_parts p
    have h13 : ∀ x ∈ p.parts.sort (· ≥ ·), x = 1 ∨ x = 3 := fun x hx ↦ by
      obtain ⟨⟨k, rfl⟩, hle⟩ := hp x ((Multiset.mem_sort (· ≥ ·)).mp hx); omega
    suffices h : p.parts.sort (· ≥ ·) = [3, 3] ∨ p.parts.sort (· ≥ ·) = [3, 1, 1, 1] ∨
        p.parts.sort (· ≥ ·) = [1, 1, 1, 1, 1, 1] by
      rcases h with h1 | h2 | h3
      · exact Or.inl (eq_of_sort_parts_eq (by rw [h1]; rfl))
      · exact Or.inr (Or.inl (eq_of_sort_parts_eq (by rw [h2]; rfl)))
      · exact Or.inr (Or.inr (eq_of_sort_parts_eq (by
          rw [h3, TauCeti.Nat.Partition.ones_parts]; rfl)))
    generalize p.parts.sort (· ≥ ·) = w at hs h13 hsum
    rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, t⟩⟩⟩⟩⟩⟩⟩ <;>
      simp_all <;> omega
  · rintro (rfl | rfl | rfl)
    · change ∀ x ∈ ([3, 3] : List ℕ), Odd x ∧ x ≤ 2 * 2 - 1; decide
    · change ∀ x ∈ ([3, 1, 1, 1] : List ℕ), Odd x ∧ x ≤ 2 * 2 - 1; decide
    · intro x hx; rw [TauCeti.Nat.Partition.ones_parts, Multiset.mem_replicate] at hx
      rcases hx with ⟨_, rfl⟩; exact ⟨⟨0, by omega⟩, by omega⟩

private theorem hookCount_two_eq_of_parts (p : (6 : ℕ).Partition) (l : List ℕ) (hl : p.parts = l) :
    p.hookCount 2 =
      ((Finset.range 6).filter fun m ↦ 1 ≤ l.count (m + 2) ∧ l.count (m + 1) = 0).card +
        ((Finset.range 6).filter fun m ↦ 2 ≤ l.count (m + 1)).card := by
  rw [hookCount_two_eq_card_filter p le_rfl, hl]; simp only [Multiset.coe_count]

private theorem hookCount_two_partFourTwo : partFourTwo.hookCount 2 = 2 := by
  rw [hookCount_two_eq_of_parts partFourTwo [4, 2] rfl]; decide

private theorem hookCount_two_partThreeTwoOne : partThreeTwoOne.hookCount 2 = 0 := by
  rw [hookCount_two_eq_of_parts partThreeTwoOne [3, 2, 1] rfl]; decide

private theorem ne_of_parts_count_ne {n : ℕ} {p q : n.Partition} (k : ℕ)
    (h : p.parts.count k ≠ q.parts.count k) : p ≠ q :=
  fun heq ↦ h (congrArg (fun r ↦ r.parts.count k) heq)

/-- Concrete benchmark evaluation $b_2(4, 2, 6) = 1$. -/
theorem distinctHookTwoCount_four_two_six : distinctHookTwoCount 4 2 6 = 1 := by
  rw [distinctHookTwoCount_def, boundedDistincts_four_six_eq, Finset.filter_insert,
    Finset.filter_singleton]
  simp [hookCount_two_partFourTwo, hookCount_two_partThreeTwoOne]

/-- Concrete benchmark evaluation $\sum_{m \ge 0} \binom{m}{2} b_2(4, m, 6) = 1$. -/
theorem finsum_choose_two_mul_distinctHookTwoCount_four_six :
    (∑ᶠ m : ℕ, m.choose 2 * distinctHookTwoCount 4 m 6) = 1 := by
  have hne : partFourTwo ≠ partThreeTwoOne := ne_of_parts_count_ne 4 (by
    change ([4, 2] : List ℕ).count 4 ≠ ([3, 2, 1] : List ℕ).count 4; decide)
  rw [finsum_choose_two_mul_distinctHookTwoCount,
    sum_range_choose_two_mul_distinctHookTwoCount_eq, boundedDistincts_four_six_eq,
    Finset.sum_pair hne, hookCount_two_partFourTwo, hookCount_two_partThreeTwoOne]; decide

/-- Concrete benchmark evaluation $\sum_{m \ge 0} \binom{m}{2} a_2(2, m, 6) = 2$. -/
theorem finsum_choose_two_mul_oddHookTwoCount_two_six :
    (∑ᶠ m : ℕ, m.choose 2 * oddHookTwoCount 2 m 6) = 2 := by
  have hc1 : partThreeThree.hookCount 2 = 2 := by
    rw [hookCount_two_eq_of_parts partThreeThree [3, 3] rfl]; decide
  have hc2 : partThreeOnes.hookCount 2 = 2 := by
    rw [hookCount_two_eq_of_parts partThreeOnes [3, 1, 1, 1] rfl]; decide
  have hc3 : (TauCeti.Nat.Partition.ones 6).hookCount 2 = 1 := by
    rw [hookCount_two_eq_of_parts _ [1, 1, 1, 1, 1, 1]
      (by rw [TauCeti.Nat.Partition.ones_parts]; rfl)]; decide
  have hne12 : partThreeThree ≠ partThreeOnes := ne_of_parts_count_ne 3 (by
    change ([3, 3] : List ℕ).count 3 ≠ ([3, 1, 1, 1] : List ℕ).count 3; decide)
  have hne13 : partThreeThree ≠ TauCeti.Nat.Partition.ones 6 := ne_of_parts_count_ne 3 (by
    rw [TauCeti.Nat.Partition.ones_parts]
    change ([3, 3] : List ℕ).count 3 ≠ (Multiset.replicate 6 1).count 3; decide)
  have hne23 : partThreeOnes ≠ TauCeti.Nat.Partition.ones 6 := ne_of_parts_count_ne 3 (by
    rw [TauCeti.Nat.Partition.ones_parts]
    change ([3, 1, 1, 1] : List ℕ).count 3 ≠ (Multiset.replicate 6 1).count 3; decide)
  have hnot1 : partThreeThree ∉ ({partThreeOnes, TauCeti.Nat.Partition.ones 6} : Finset _) := by
    simp [hne12, hne13]
  rw [finsum_choose_two_mul_oddHookTwoCount, sum_range_choose_two_mul_oddHookTwoCount_eq,
    boundedOdds_two_six_eq, Finset.sum_insert hnot1, Finset.sum_pair hne23, hc1, hc2, hc3]; decide

end Nat.Partition
