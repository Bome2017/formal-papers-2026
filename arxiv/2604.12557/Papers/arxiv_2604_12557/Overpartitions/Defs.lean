module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Subhash Chand Bhoria, Pramod Eyyunni, Subhrangsu Santra, "On the number of missing integers in
partitions", arXiv:2604.12557, https://arxiv.org/abs/2604.12557. Original paper copyright (c)
2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Overpartition.Basic
public import Papers.arxiv_2604_12557.Partitions.Defs

import TauCeti.Combinatorics.Enumerative.Partition.Small

/-!
# Missing Integers in Overpartitions

Combinatorial definitions and counting theorems on `Nat.Partition.overpartitions n` for missing
integers `\ge j`, gap-free overpartitions, single-missing overpartitions, parity counts
`\overline{\mathcal{M}}_e(n)` and `\overline{\mathcal{M}}_o(n)`, conjugation bijections
equating gap-free / single-missing overpartitions with distinct / single-twice-distinct
overpartitions, the parity remark for `\overline{\mathcal{M}}_e(n) - \overline{\mathcal{M}}_o(n)`,
concrete small-`n` examples, and the overpartition parity-bias conjecture.

## Main declarations

- `Papers.arxiv_2604_12557.missingOverpartitionCount`,
  `Papers.arxiv_2604_12557.missingOneOverpartitionCount`,
  `Papers.arxiv_2604_12557.gapFreeOverpartitionCount`,
  `Papers.arxiv_2604_12557.evenMissingOverpartitionCount`,
  `Papers.arxiv_2604_12557.oddMissingOverpartitionCount`: counting functions `\overline{P}_j(n,
  m)`,
  `\overline{P}(n, m)`, `\overline{\mathcal{P}}^*(n)`, `\overline{\mathcal{M}}_e(n)`,
  `\overline{\mathcal{M}}_o(n)` on `overpartitions n` and their `2 ^ p.numDistinctParts` fiberwise
  decompositions.
- `Papers.arxiv_2604_12557.distinctOverpartitions`,
  `Papers.arxiv_2604_12557.distinctOverpartitionCount`,
  `Papers.arxiv_2604_12557.gapFreeOverpartitionCount_eq_distinctOverpartitionCount`: gap-free
  overpartitions
  and equinumerosity with overpartitions into distinct parts.
- `Papers.arxiv_2604_12557.singleTwiceDistinctOverpartitions`,
  `Papers.arxiv_2604_12557.singleTwiceDistinctOverpartitionCount`,
  `missingOneOverpartitionCount_one_eq_singleTwiceDistinctOverpartitionCount`: single-missing
  overpartitions and equinumerosity with overpartitions in which one part repeats twice and all
  other parts occur once.
- `Papers.arxiv_2604_12557.even_evenMissingOverpartitionCount_sub_oddMissingOverpartitionCount`:
  parity of
  `\overline{\mathcal{M}}_e(n) - \overline{\mathcal{M}}_o(n)` for `n ≥ 1`.
- `Papers.arxiv_2604_12557.overpartitionParityBiasConjecture`,
  `Papers.arxiv_2604_12557.not_oddMissingOverpartition_lt_evenMissingOverpartition_four`: open
  bias conjecture
  for `n > 27` and threshold sharpness witness at `n = 4`.

## Source correspondence

Corresponds to Section 3 of `Missing_integers_BES.tex`
(`arXiv:2604.12557`):

- Section 3 intro & `n = 3` example: `missingOverpartitionCount`, `missingOneOverpartitionCount`,
  `gapFreeOverpartitionCount`, `missingOneOverpartitionCount_three`.
- Corollary 3.3 (combinatorial & `n = 5` example): `distinctOverpartitions`,
  `distinctOverpartitionCount`, `gapFreeOverpartitionCount_eq_distinctOverpartitionCount`,
  `gapFreeOverpartitionCount_five`.
- Corollary 3.4 (`\label{overponemissing}`, combinatorial & `n = 4` example):
  `singleTwiceDistinctOverpartitions`, `singleTwiceDistinctOverpartitionCount`,
  `missingOneOverpartitionCount_one_eq_singleTwiceDistinctOverpartitionCount`,
  `missingOneOverpartitionCount_four_one`.
- Conjecture 3.6 (`\overline{\mathcal{M}}_e(n) > \overline{\mathcal{M}}_o(n)` for `n > 27`) and
  line 483 parity remark: `evenMissingOverpartitionCount`, `oddMissingOverpartitionCount`,
  `even_evenMissingOverpartitionCount_sub_oddMissingOverpartitionCount`,
  `overpartitionParityBiasConjecture`,
  `not_oddMissingOverpartition_lt_evenMissingOverpartition_four`.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2604_12557

open Nat.Partition

/-! ### Private Overpartition Fiber and Small-`n` Helpers -/

private theorem sum_powerset_overpartitions_filter (n : ℕ) (P : Nat.Partition n → Prop)
    [DecidablePred P] :
    #{x ∈ overpartitions n | P x.1} = ∑ p ∈ Finset.univ.filter P, 2 ^ p.numDistinctParts := by
  have hrew :
      (overpartitions n).filter (fun x ↦ P x.1) =
        ((Finset.univ.filter P).sigma fun p ↦ p.parts.toFinset.powerset).map
          ⟨fun x ↦ (x.1, x.2), fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; rfl⟩ := by
    ext ⟨p, S⟩
    simp only [Finset.mem_filter, mem_overpartitions, isOverpartition_iff, Finset.mem_map,
      Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_powerset]
    constructor
    · rintro ⟨hS, hP⟩
      exact ⟨⟨p, S⟩, ⟨hP, hS⟩, rfl⟩
    · rintro ⟨⟨p', S'⟩, ⟨hP, hS⟩, heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨hS, hP⟩
  rw [hrew, Finset.card_map, Finset.card_sigma]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.card_powerset, numDistinctParts_def]

private def ofList (n : ℕ) (l : List ℕ) (hl : ∀ a ∈ l, 0 < a) (hs : l.sum = n) :
    Nat.Partition n where
  parts := l
  parts_pos ha := hl _ (Multiset.mem_coe.mp ha)
  parts_sum := (Multiset.sum_coe l).trans hs

private theorem sort_coe_of_pairwise {l : List ℕ} (h : l.Pairwise (· ≥ ·)) :
    (l : Multiset ℕ).sort (· ≥ ·) = l :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ by omega)
    (Multiset.pairwise_sort _ _) h (Multiset.coe_eq_coe.mp (Multiset.sort_eq (l : Multiset ℕ) _))

private theorem sort_parts_three (p : Nat.Partition 3) :
    p.parts.sort (· ≥ ·) = [3] ∨ p.parts.sort (· ≥ ·) = [2, 1] ∨
      p.parts.sort (· ≥ ·) = [1, 1, 1] := by
  have hs := Multiset.pairwise_sort p.parts (· ≥ ·)
  have hp : ∀ x ∈ p.parts.sort (· ≥ ·), 0 < x := fun _ hx ↦ p.parts_pos (by simpa using hx)
  have hsum : (p.parts.sort (· ≥ ·)).sum = 3 := by
    rw [← Multiset.sum_coe, Multiset.sort_eq, p.parts_sum]
  generalize p.parts.sort (· ≥ ·) = w at hs hp hsum ⊢
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩
  all_goals simp_all
  all_goals omega

private theorem image_sort_parts_three :
    (Finset.univ : Finset (Nat.Partition 3)).image (fun p ↦ p.parts.sort (· ≥ ·)) =
      {[3], [2, 1], [1, 1, 1]} := by
  ext w
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨p, rfl⟩; exact sort_parts_three p
  · rintro (rfl | rfl | rfl) <;>
      exact ⟨ofList 3 _ (by decide) rfl, sort_coe_of_pairwise (by decide)⟩

private theorem image_sort_parts_four :
    (Finset.univ : Finset (Nat.Partition 4)).image (fun p ↦ p.parts.sort (· ≥ ·)) =
      {[4], [3, 1], [2, 2], [2, 1, 1], [1, 1, 1, 1]} := by
  ext w
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨p, rfl⟩; exact sort_parts_four p
  · rintro (rfl | rfl | rfl | rfl | rfl) <;>
      exact ⟨ofList 4 _ (by decide) rfl, sort_coe_of_pairwise (by decide)⟩

private theorem image_sort_parts_five :
    (Finset.univ : Finset (Nat.Partition 5)).image (fun p ↦ p.parts.sort (· ≥ ·)) =
      {[5], [4, 1], [3, 2], [3, 1, 1], [2, 2, 1], [2, 1, 1, 1], [1, 1, 1, 1, 1]} := by
  ext w
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨p, rfl⟩; exact sort_parts_five p
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      exact ⟨ofList 5 _ (by decide) rfl, sort_coe_of_pairwise (by decide)⟩

private theorem numDistinctParts_eq_toFinset_card_sort {n : ℕ} (p : Nat.Partition n) :
    p.numDistinctParts = (p.parts.sort (· ≥ ·)).toFinset.card := by
  rw [numDistinctParts_def]
  congr 1
  ext a
  simp [Multiset.mem_sort]

private theorem missingCount_one_eq_sort_filter {n : ℕ} (p : Nat.Partition n) :
    missingCount p 1 =
      (#(Finset.Ico 1 ((p.parts.sort (· ≥ ·)).foldr max 0) |>.filter
        (· ∉ p.parts.sort (· ≥ ·)))) := by
  have hmax : p.largestPart = (p.parts.sort (· ≥ ·)).foldr max 0 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [largestPart_zero]
    · have hmem : p.largestPart ∈ p.parts.sort (· ≥ ·) := by
        simpa [Multiset.mem_sort] using largestPart_mem_parts hn p
      have hle : ∀ a ∈ p.parts.sort (· ≥ ·), a ≤ p.largestPart := fun a ha ↦
        le_largestPart_of_mem (by simpa [Multiset.mem_sort] using ha)
      have hfold : ∀ (l : List ℕ), (∀ a ∈ l, a ≤ p.largestPart) →
          l.foldr max 0 ≤ p.largestPart := fun l hl ↦ by
        induction l with
        | nil => simp
        | cons x xs ih =>
          simp only [List.foldr_cons, max_le_iff]
          exact ⟨hl x List.mem_cons_self, ih fun a ha ↦ hl a (List.mem_cons_of_mem x ha)⟩
      have hge : ∀ (l : List ℕ), p.largestPart ∈ l → p.largestPart ≤ l.foldr max 0 := fun l hl ↦ by
        induction l with
        | nil => simp at hl
        | cons x xs ih =>
          simp only [List.foldr_cons]
          rcases List.mem_cons.mp hl with rfl | hxs
          · exact le_max_left _ _
          · exact (ih hxs).trans (le_max_right _ _)
      exact le_antisymm (hge _ hmem) (hfold _ hle)
  rw [missingCount_def, missingIntegers_def, max_self, hmax]
  congr 1
  ext x
  simp [Multiset.mem_sort]

private theorem sum_filter_two_pow_eq_image_sort {n : ℕ}
    (P : Nat.Partition n → Prop) [DecidablePred P] (Q : List ℕ → Bool)
    (hPQ : ∀ p : Nat.Partition n, P p ↔ Q (p.parts.sort (· ≥ ·)) = true) :
    (∑ p ∈ Finset.univ.filter P, 2 ^ p.numDistinctParts) =
      ∑ w ∈ (Finset.univ : Finset (Nat.Partition n)).image (fun p ↦ p.parts.sort (· ≥ ·)),
        if Q w then 2 ^ w.toFinset.card else 0 := by
  rw [Finset.sum_filter]
  have hcongr : (∑ p : Nat.Partition n, if P p then 2 ^ p.numDistinctParts else 0) =
      ∑ p : Nat.Partition n,
        if Q (p.parts.sort (· ≥ ·)) then 2 ^ (p.parts.sort (· ≥ ·)).toFinset.card else 0 := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [numDistinctParts_eq_toFinset_card_sort p]
    by_cases h : P p
    · rw [ite_eq_left h, ite_eq_left ((hPQ p).mp h)]
    · have hq : Q (p.parts.sort (· ≥ ·)) ≠ true := fun ht ↦ h ((hPQ p).mpr ht)
      rw [ite_eq_right h, ite_eq_right (by simpa using hq)]
  rw [hcongr, Finset.sum_image (fun _ _ _ _ h ↦ sort_parts_injective h)]

/-! ### Overpartition Missing-Integer Counts -/

/-- The number `\overline{P}_j(n, m)` of overpartitions of `n` having exactly `m` missing integers
`≥ j` strictly below the largest part. -/
def missingOverpartitionCount (j n m : ℕ) : ℕ :=
  #{x ∈ overpartitions n | missingCount x.1 j = m}

/-- Definitional unfolding of `Papers.arxiv_2604_12557.missingOverpartitionCount`. -/
theorem missingOverpartitionCount_def (j n m : ℕ) :
    missingOverpartitionCount j n m = #{x ∈ overpartitions n | missingCount x.1 j = m} := rfl

@[simp]
theorem missingOverpartitionCount_zero_zero (j : ℕ) : missingOverpartitionCount j 0 0 = 1 := by
  rw [missingOverpartitionCount_def]
  have hf : (overpartitions 0).filter (fun x ↦ missingCount x.1 j = 0) = {(default, ∅)} := by
    ext ⟨p, S⟩
    simp only [Finset.mem_filter, mem_overpartitions, isOverpartition_iff,
      partition_zero_parts, Multiset.toFinset_zero, Finset.subset_empty, Finset.mem_singleton,
      Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, _⟩
      exact ⟨Subsingleton.elim p default, rfl⟩
    · rintro ⟨rfl, rfl⟩
      simp
  rw [hf, Finset.card_singleton]

@[simp]
theorem missingOverpartitionCount_zero_succ (j m : ℕ) :
    missingOverpartitionCount j 0 (m + 1) = 0 := by
  rw [missingOverpartitionCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro ⟨p, S⟩ h
  simp only [Finset.mem_filter, missingCount_zero_sum] at h
  omega

/-- Fiberwise decomposition `\overline{P}_j(n, m) = \sum_{p \in \mathcal{P}(n),
\mathrm{missing}_j(p) = m} 2^{\nu(p)}`. -/
theorem missingOverpartitionCount_eq_sum_two_pow (j n m : ℕ) :
    missingOverpartitionCount j n m =
      ∑ p ∈ Finset.univ.filter (fun p : Nat.Partition n ↦ missingCount p j = m),
        2 ^ p.numDistinctParts :=
  sum_powerset_overpartitions_filter n fun p ↦ missingCount p j = m

/-- The number `\overline{P}(n, m) = \overline{P}_1(n, m)` of overpartitions of `n` having
exactly `m` missing integers. -/
def missingOneOverpartitionCount (n m : ℕ) : ℕ :=
  missingOverpartitionCount 1 n m

/-- Definitional unfolding of `Papers.arxiv_2604_12557.missingOneOverpartitionCount`. -/
theorem missingOneOverpartitionCount_def (n m : ℕ) :
    missingOneOverpartitionCount n m = missingOverpartitionCount 1 n m := rfl

@[simp]
theorem missingOneOverpartitionCount_zero_zero : missingOneOverpartitionCount 0 0 = 1 :=
  missingOverpartitionCount_zero_zero 1

@[simp]
theorem missingOneOverpartitionCount_zero_succ (m : ℕ) :
    missingOneOverpartitionCount 0 (m + 1) = 0 :=
  missingOverpartitionCount_zero_succ 1 m

theorem missingOneOverpartitionCount_eq_sum_two_pow (n m : ℕ) :
    missingOneOverpartitionCount n m =
      ∑ p ∈ Finset.univ.filter (fun p : Nat.Partition n ↦ missingCount p 1 = m),
        2 ^ p.numDistinctParts :=
  missingOverpartitionCount_eq_sum_two_pow 1 n m

theorem missingOneOverpartitionCount_eq_zero_of_le {n m : ℕ} (hn : 0 < n) (hnm : n ≤ m) :
    missingOneOverpartitionCount n m = 0 := by
  rw [missingOneOverpartitionCount_def, missingOverpartitionCount_def, Finset.card_eq_zero,
    Finset.eq_empty_iff_forall_notMem]
  intro ⟨p, _⟩ hp
  have hlt := missingCount_le_pred hn p
  simp only [Finset.mem_filter] at hp
  omega

/-- The number `\overline{\mathcal{P}}^*(n) = \overline{P}(n, 0)` of gap-free overpartitions of
`n`. -/
def gapFreeOverpartitionCount (n : ℕ) : ℕ :=
  missingOneOverpartitionCount n 0

/-- Definitional unfolding of `Papers.arxiv_2604_12557.gapFreeOverpartitionCount`. -/
theorem gapFreeOverpartitionCount_def (n : ℕ) :
    gapFreeOverpartitionCount n = missingOneOverpartitionCount n 0 := rfl

@[simp]
theorem gapFreeOverpartitionCount_zero : gapFreeOverpartitionCount 0 = 1 :=
  missingOneOverpartitionCount_zero_zero

theorem gapFreeOverpartitionCount_eq_sum_two_pow (n : ℕ) :
    gapFreeOverpartitionCount n =
      ∑ p ∈ Finset.univ.filter (fun p : Nat.Partition n ↦ missingCount p 1 = 0),
        2 ^ p.numDistinctParts :=
  missingOneOverpartitionCount_eq_sum_two_pow n 0

/-! ### Parity Counts `\overline{\mathcal{M}}_e(n)` and `\overline{\mathcal{M}}_o(n)` -/

/-- The number `\overline{\mathcal{M}}_e(n)` of overpartitions of `n` with an even number of
missing integers. -/
def evenMissingOverpartitionCount (n : ℕ) : ℕ :=
  #{x ∈ overpartitions n | Even (missingCount x.1 1)}

/-- Definitional unfolding of `Papers.arxiv_2604_12557.evenMissingOverpartitionCount`. -/
theorem evenMissingOverpartitionCount_def (n : ℕ) :
    evenMissingOverpartitionCount n = #{x ∈ overpartitions n | Even (missingCount x.1 1)} := rfl

/-- The number `\overline{\mathcal{M}}_o(n)` of overpartitions of `n` with an odd number of missing
integers. -/
def oddMissingOverpartitionCount (n : ℕ) : ℕ :=
  #{x ∈ overpartitions n | Odd (missingCount x.1 1)}

/-- Definitional unfolding of `Papers.arxiv_2604_12557.oddMissingOverpartitionCount`. -/
theorem oddMissingOverpartitionCount_def (n : ℕ) :
    oddMissingOverpartitionCount n = #{x ∈ overpartitions n | Odd (missingCount x.1 1)} := rfl

@[simp]
theorem evenMissingOverpartitionCount_zero : evenMissingOverpartitionCount 0 = 1 := by
  rw [evenMissingOverpartitionCount_def]
  have hf : (overpartitions 0).filter (fun x ↦ Even (missingCount x.1 1)) = {(default, ∅)} := by
    ext ⟨p, S⟩
    simp only [Finset.mem_filter, mem_overpartitions, isOverpartition_iff,
      partition_zero_parts, Multiset.toFinset_zero, Finset.subset_empty, Finset.mem_singleton,
      Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, _⟩
      exact ⟨Subsingleton.elim p default, rfl⟩
    · rintro ⟨rfl, rfl⟩
      simp
  rw [hf, Finset.card_singleton]

@[simp]
theorem oddMissingOverpartitionCount_zero : oddMissingOverpartitionCount 0 = 0 := by
  rw [oddMissingOverpartitionCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro ⟨p, _⟩ h
  simp only [Finset.mem_filter, missingCount_zero_sum] at h
  exact absurd h.2 (by decide)

theorem evenMissingOverpartitionCount_eq_sum_two_pow (n : ℕ) :
    evenMissingOverpartitionCount n =
      ∑ p ∈ Finset.univ.filter (fun p : Nat.Partition n ↦ Even (missingCount p 1)),
        2 ^ p.numDistinctParts :=
  sum_powerset_overpartitions_filter n fun p ↦ Even (missingCount p 1)

theorem oddMissingOverpartitionCount_eq_sum_two_pow (n : ℕ) :
    oddMissingOverpartitionCount n =
      ∑ p ∈ Finset.univ.filter (fun p : Nat.Partition n ↦ Odd (missingCount p 1)),
        2 ^ p.numDistinctParts :=
  sum_powerset_overpartitions_filter n fun p ↦ Odd (missingCount p 1)

theorem evenMissingOverpartitionCount_add_oddMissingOverpartitionCount (n : ℕ) :
    evenMissingOverpartitionCount n + oddMissingOverpartitionCount n = overpartitionCount n := by
  rw [evenMissingOverpartitionCount_def, oddMissingOverpartitionCount_def, overpartitionCount_def]
  simp_rw [Nat.not_even_iff_odd.symm]
  exact Finset.card_filter_add_card_filter_not (s := overpartitions n)
    (fun x : Nat.Partition n × Finset ℕ ↦ Even (missingCount x.1 1))

theorem evenMissingOverpartitionCount_eq_sum_range (n : ℕ) :
    evenMissingOverpartitionCount n =
      ∑ k ∈ Finset.range ((n - 1) / 2 + 1), missingOneOverpartitionCount n (2 * k) := by
  rw [evenMissingOverpartitionCount_def]
  simp_rw [missingOneOverpartitionCount_def, missingOverpartitionCount_def]
  have hbound : ∀ x ∈ overpartitions n, Even (missingCount x.1 1) →
      missingCount x.1 1 / 2 ∈ Finset.range ((n - 1) / 2 + 1) := by
    intro x _ _
    rw [Finset.mem_range]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hle := missingCount_le_pred hn x.1
      omega
  have hfib :
      #{x ∈ overpartitions n | Even (missingCount x.1 1)} =
        ∑ k ∈ Finset.range ((n - 1) / 2 + 1),
          (#{x ∈ overpartitions n | Even (missingCount x.1 1) ∧
            missingCount x.1 1 / 2 = k}) := by
    rw [Finset.card_eq_sum_card_fiberwise
      (fun x hx ↦ hbound x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    ext x
    simp only [Finset.mem_filter]
    tauto
  rw [hfib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  ext x
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hx, ⟨r, hr⟩, hdiv⟩
    exact ⟨hx, by omega⟩
  · rintro ⟨hx, heq⟩
    exact ⟨hx, ⟨k, by omega⟩, by omega⟩

theorem oddMissingOverpartitionCount_eq_sum_Icc (n : ℕ) :
    oddMissingOverpartitionCount n =
      ∑ k ∈ Finset.Icc 1 (n / 2), missingOneOverpartitionCount n (2 * k - 1) := by
  rw [oddMissingOverpartitionCount_def]
  simp_rw [missingOneOverpartitionCount_def, missingOverpartitionCount_def]
  have hbound : ∀ x ∈ overpartitions n, Odd (missingCount x.1 1) →
      (missingCount x.1 1 + 1) / 2 ∈ Finset.Icc 1 (n / 2) := by
    intro x _ hx
    rw [Finset.mem_Icc]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [missingCount_zero_sum] at hx
      exact absurd hx (by decide)
    · have hle := missingCount_le_pred hn x.1
      obtain ⟨r, hr⟩ := hx
      omega
  have hfib :
      #{x ∈ overpartitions n | Odd (missingCount x.1 1)} =
        ∑ k ∈ Finset.Icc 1 (n / 2),
          (#{x ∈ overpartitions n | Odd (missingCount x.1 1) ∧
            (missingCount x.1 1 + 1) / 2 = k}) := by
    rw [Finset.card_eq_sum_card_fiberwise
      (fun x hx ↦ hbound x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    ext x
    simp only [Finset.mem_filter]
    tauto
  rw [hfib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  congr 1
  ext x
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hx, ⟨r, hr⟩, hdiv⟩
    exact ⟨hx, by omega⟩
  · rintro ⟨hx, heq⟩
    exact ⟨hx, ⟨k - 1, by omega⟩, by omega⟩

/-- Parity remark (Section 3): for every positive integer `n`, `\overline{\mathcal{M}}_e(n) -
\overline{\mathcal{M}}_o(n)` is always even because `\overline{p}(n) =
\overline{\mathcal{M}}_e(n) + \overline{\mathcal{M}}_o(n)` is always even. -/
theorem even_evenMissingOverpartitionCount_sub_oddMissingOverpartitionCount {n : ℕ}
    (hn : 0 < n) :
    Even ((evenMissingOverpartitionCount n : ℤ) - oddMissingOverpartitionCount n) := by
  obtain ⟨k, hk⟩ := even_overpartitionCount_of_pos hn
  have hadd :
      (evenMissingOverpartitionCount n : ℤ) + oddMissingOverpartitionCount n =
        overpartitionCount n := by
    exact_mod_cast evenMissingOverpartitionCount_add_oddMissingOverpartitionCount n
  refine ⟨(k : ℤ) - oddMissingOverpartitionCount n, ?_⟩
  have hk' : (overpartitionCount n : ℤ) = (k : ℤ) + (k : ℤ) := by exact_mod_cast hk
  linarith

/-! ### Combinatorial Bijections for Gap-Free and Single-Missing Overpartitions -/

/-- The finset of overpartitions of `n` into distinct parts (each part size occurs at most once,
either overlined or non-overlined). -/
def distinctOverpartitions (n : ℕ) : Finset (Nat.Partition n × Finset ℕ) :=
  (overpartitions n).filter fun x ↦ x.1 ∈ distincts n

theorem distinctOverpartitions_def (n : ℕ) :
    distinctOverpartitions n = (overpartitions n).filter fun x ↦ x.1 ∈ distincts n := rfl

@[simp, grind =]
theorem mem_distinctOverpartitions {n : ℕ} {x : Nat.Partition n × Finset ℕ} :
    x ∈ distinctOverpartitions n ↔ x ∈ overpartitions n ∧ x.1 ∈ distincts n := by
  simp [distinctOverpartitions_def]

/-- The number of overpartitions of `n` into distinct parts. -/
def distinctOverpartitionCount (n : ℕ) : ℕ :=
  (distinctOverpartitions n).card

theorem distinctOverpartitionCount_def (n : ℕ) :
    distinctOverpartitionCount n = (distinctOverpartitions n).card := rfl

theorem distinctOverpartitionCount_eq_sum_two_pow (n : ℕ) :
    distinctOverpartitionCount n = ∑ p ∈ distincts n, 2 ^ p.numDistinctParts := by
  rw [distinctOverpartitionCount_def, distinctOverpartitions_def,
    sum_powerset_overpartitions_filter n (fun p ↦ p ∈ distincts n)]
  congr 1
  ext p
  simp

/-- **Corollary 3.3 (combinatorial)**: The number `\overline{\mathcal{P}}^*(n)` of gap-free
overpartitions of `n` equals the number of overpartitions of `n` into distinct parts. -/
theorem gapFreeOverpartitionCount_eq_distinctOverpartitionCount (n : ℕ) :
    gapFreeOverpartitionCount n = distinctOverpartitionCount n := by
  rw [gapFreeOverpartitionCount_eq_sum_two_pow, distinctOverpartitionCount_eq_sum_two_pow]
  refine Finset.sum_bij (fun p _ ↦ p.conjugate) ?_ ?_ ?_ ?_
  · intro p hp
    exact missingCount_one_eq_zero_iff_conjugate_mem_distincts.mp (Finset.mem_filter.mp hp).2
  · intro p₁ _ p₂ _ h
    simpa using congrArg conjugate h
  · intro q hq
    refine ⟨q.conjugate, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, conjugate_conjugate q⟩
    exact missingCount_one_eq_zero_iff_conjugate_mem_distincts.mpr
      (by simpa [conjugate_conjugate] using hq)
  · intro p _
    rw [numDistinctParts_conjugate]

/-- The finset of overpartitions of `n` in which one integer occurs twice and every other integer
occurs at most once (either overlined or non-overlined). -/
def singleTwiceDistinctOverpartitions (n : ℕ) : Finset (Nat.Partition n × Finset ℕ) :=
  (overpartitions n).filter fun x ↦ IsSingleTwiceDistinct x.1

theorem singleTwiceDistinctOverpartitions_def (n : ℕ) :
    singleTwiceDistinctOverpartitions n =
      (overpartitions n).filter fun x ↦ IsSingleTwiceDistinct x.1 := rfl

@[simp, grind =]
theorem mem_singleTwiceDistinctOverpartitions {n : ℕ} {x : Nat.Partition n × Finset ℕ} :
    x ∈ singleTwiceDistinctOverpartitions n ↔
      x ∈ overpartitions n ∧ IsSingleTwiceDistinct x.1 := by
  simp [singleTwiceDistinctOverpartitions_def]

/-- The number of overpartitions of `n` in which one integer repeats twice and all other parts
occur once. -/
def singleTwiceDistinctOverpartitionCount (n : ℕ) : ℕ :=
  (singleTwiceDistinctOverpartitions n).card

theorem singleTwiceDistinctOverpartitionCount_def (n : ℕ) :
    singleTwiceDistinctOverpartitionCount n = (singleTwiceDistinctOverpartitions n).card := rfl

theorem singleTwiceDistinctOverpartitionCount_eq_sum_two_pow (n : ℕ) :
    singleTwiceDistinctOverpartitionCount n =
      ∑ p ∈ singleTwiceDistinct n, 2 ^ p.numDistinctParts := by
  rw [singleTwiceDistinctOverpartitionCount_def, singleTwiceDistinctOverpartitions_def,
    sum_powerset_overpartitions_filter, singleTwiceDistinct_def]

/-- **Corollary 3.4 (combinatorial)**: The number `\overline{P}(n, 1)` of overpartitions of `n`
with one missing integer equals the number of overpartitions of `n` in which one integer occurs
twice and every other integer occurs at most once. -/
theorem missingOneOverpartitionCount_one_eq_singleTwiceDistinctOverpartitionCount (n : ℕ) :
    missingOneOverpartitionCount n 1 = singleTwiceDistinctOverpartitionCount n := by
  rw [missingOneOverpartitionCount_eq_sum_two_pow,
    singleTwiceDistinctOverpartitionCount_eq_sum_two_pow, singleTwiceDistinct_def]
  refine Finset.sum_bij (fun p _ ↦ p.conjugate) ?_ ?_ ?_ ?_
  · intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      missingCount_one_eq_one_iff_conjugate_isSingleTwiceDistinct.mp (Finset.mem_filter.mp hp).2⟩
  · intro p₁ _ p₂ _ h
    simpa using congrArg conjugate h
  · intro q hq
    refine ⟨q.conjugate, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, conjugate_conjugate q⟩
    rw [missingCount_one_eq_one_iff_conjugate_isSingleTwiceDistinct, conjugate_conjugate]
    exact (Finset.mem_filter.mp hq).2
  · intro p _
    rw [numDistinctParts_conjugate]

/-! ### Concrete Paper Examples and Conjecture 3.6 -/

/-- Paper example (Section 3 intro): for `n = 3`, `\overline{P}(3, 2) = 2` (from `3` and
`\overline{3}`), `\overline{P}(3, 0) = 6`, and `\overline{p}(3) = 8`. -/
theorem missingOneOverpartitionCount_three :
    missingOneOverpartitionCount 3 2 = 2 ∧ missingOneOverpartitionCount 3 0 = 6 ∧
      overpartitionCount 3 = 8 := by
  have h2 : missingOneOverpartitionCount 3 2 = 2 := by
    rw [missingOneOverpartitionCount_eq_sum_two_pow]
    rw [sum_filter_two_pow_eq_image_sort _
      (fun w ↦ decide (#(Finset.Ico 1 (w.foldr max 0) |>.filter (· ∉ w)) = 2))
      (fun p ↦ by rw [missingCount_one_eq_sort_filter p]; simp), image_sort_parts_three]
    decide
  have h0 : missingOneOverpartitionCount 3 0 = 6 := by
    rw [missingOneOverpartitionCount_eq_sum_two_pow]
    rw [sum_filter_two_pow_eq_image_sort _
      (fun w ↦ decide (#(Finset.Ico 1 (w.foldr max 0) |>.filter (· ∉ w)) = 0))
      (fun p ↦ by rw [missingCount_one_eq_sort_filter p]; simp), image_sort_parts_three]
    decide
  exact ⟨h2, h0, overpartitionCount_three⟩

/-- Paper example (Corollary 3.3): for `n = 5`, `\overline{\mathcal{P}}^*(5) = 10`, equinumerous
with the `10` overpartitions of `5` into distinct parts. -/
theorem gapFreeOverpartitionCount_five :
    gapFreeOverpartitionCount 5 = 10 ∧ distinctOverpartitionCount 5 = 10 := by
  have h1 : gapFreeOverpartitionCount 5 = 10 := by
    rw [gapFreeOverpartitionCount_eq_sum_two_pow]
    rw [sum_filter_two_pow_eq_image_sort _
      (fun w ↦ decide (#(Finset.Ico 1 (w.foldr max 0) |>.filter (· ∉ w)) = 0))
      (fun p ↦ by rw [missingCount_one_eq_sort_filter p]; simp), image_sort_parts_five]
    decide
  exact ⟨h1, (gapFreeOverpartitionCount_eq_distinctOverpartitionCount 5).symm.trans h1⟩

/-- Paper example (Corollary 3.4): for `n = 4`, `\overline{P}(4, 1) = 6`, equinumerous with the
`6` overpartitions of `4` where one integer occurs twice and all others at most once. -/
theorem missingOneOverpartitionCount_four_one :
    missingOneOverpartitionCount 4 1 = 6 ∧ singleTwiceDistinctOverpartitionCount 4 = 6 := by
  have h1 : missingOneOverpartitionCount 4 1 = 6 := by
    rw [missingOneOverpartitionCount_eq_sum_two_pow]
    rw [sum_filter_two_pow_eq_image_sort _
      (fun w ↦ decide (#(Finset.Ico 1 (w.foldr max 0) |>.filter (· ∉ w)) = 1))
      (fun p ↦ by rw [missingCount_one_eq_sort_filter p]; simp), image_sort_parts_four]
    decide
  exact ⟨h1,
    (missingOneOverpartitionCount_one_eq_singleTwiceDistinctOverpartitionCount 4).symm.trans h1⟩

/-- **Conjecture 3.6** (`overpartitionParityBiasConjecture`): For every integer `n > 27`, the
number of overpartitions of `n` with an even number of missing integers exceeds the number with an
odd number of missing integers: `\overline{\mathcal{M}}_o(n) < \overline{\mathcal{M}}_e(n)`. -/
def overpartitionParityBiasConjecture : Prop :=
  ∀ n : ℕ, 27 < n → oddMissingOverpartitionCount n < evenMissingOverpartitionCount n

theorem overpartitionParityBiasConjecture_def :
    overpartitionParityBiasConjecture ↔
      ∀ n : ℕ, 27 < n → oddMissingOverpartitionCount n < evenMissingOverpartitionCount n :=
  Iff.rfl

/-- Threshold sharpness witness for `overpartitionParityBiasConjecture`: at `n = 4`,
`\overline{\mathcal{M}}_e(4) = 6 < 8 = \overline{\mathcal{M}}_o(4)`, so the lower threshold
`27 < n` cannot be weakened to all `n ≥ 1`. -/
theorem not_oddMissingOverpartition_lt_evenMissingOverpartition_four :
    ¬ (oddMissingOverpartitionCount 4 < evenMissingOverpartitionCount 4) := by
  have he : evenMissingOverpartitionCount 4 = 6 := by
    rw [evenMissingOverpartitionCount_eq_sum_two_pow]
    rw [sum_filter_two_pow_eq_image_sort _
      (fun w ↦ decide (Even (#(Finset.Ico 1 (w.foldr max 0) |>.filter (· ∉ w)))))
      (fun p ↦ by rw [missingCount_one_eq_sort_filter p]; simp), image_sort_parts_four]
    decide
  have ho : oddMissingOverpartitionCount 4 = 8 := by
    rw [oddMissingOverpartitionCount_eq_sum_two_pow]
    rw [sum_filter_two_pow_eq_image_sort _
      (fun w ↦ decide (Odd (#(Finset.Ico 1 (w.foldr max 0) |>.filter (· ∉ w)))))
      (fun p ↦ by rw [missingCount_one_eq_sort_filter p]; simp), image_sort_parts_four]
    decide
  omega

end Papers.arxiv_2604_12557
