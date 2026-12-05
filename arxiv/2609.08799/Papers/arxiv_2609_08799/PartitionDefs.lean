module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geoffrey D. Dietz, Timothy B. Flowers, and
   Shannon R. Lockard, "A study of m-ary partitions whose conjugates are q-ary",
   J. Algebra Comb. Discrete Appl. 13(3) (2026), 385-407 (DOI: 10.13069/jacodesmath.v13i3.393),
   arXiv:2609.08799, https://arxiv.org/abs/2609.08799. Original paper copyright © 2026
   The Author(s) (published by iPeak Academy Ltd.), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import TauCeti.Combinatorics.Enumerative.Partition.Basic
public import TauCeti.Combinatorics.Enumerative.Partition.Conjugate

import Mathlib.Data.Nat.Log

/-!
# `m`-ary and Conjugate `(m, q)`-ary Partition Predicates

This file establishes the foundational definitions and structural properties of `m`-ary partitions
and conjugate `(m, q)`-ary partitions on `Nat.Partition`, following Section 1 of Dietz, Flowers,
and Lockard (2026), *A study of m-ary partitions whose conjugates are q-ary* (`arXiv:2609.08799`).

An `m`-ary partition of a natural number `n` is a `Nat.Partition n` whose parts are all powers of
`m`. A partition is conjugate `(m, q)`-ary if it is `m`-ary and its conjugate
`Nat.Partition.conjugate` is `q`-ary.

## Main declarations

- `Papers.arxiv_2609_08799.IsMAry`: predicate that every part of a partition is a power of `m`.
- `Papers.arxiv_2609_08799.IsConjMAry`: predicate that a partition is `m`-ary and its conjugate
  is `q`-ary.
- `Papers.arxiv_2609_08799.powMultiplicity`: multiplicity `a_i` of the part `m ^ i` in a
  partition.
- `Papers.arxiv_2609_08799.partialPowSum`: partial multiplicity sum
  `∑ i ∈ Finset.Icc r k, a_i`.
- `Papers.arxiv_2609_08799.maxPowExp`: largest exponent `k` such that `m ^ k` occurs as a part.
- `Papers.arxiv_2609_08799.isConjMAry_iff_partialPowSum`: characterization of conjugate
  `(m, q)`-ary partitions via partial multiplicity sums being powers of `q`.
- `Papers.arxiv_2609_08799.ofPowMults`: constructor of an `m`-ary partition from a multiplicity
  sequence.
- `Papers.arxiv_2609_08799.count_conjugate_parts_eq`: count of a part in `p.conjugate` via
  Young diagram column lengths.

## Source correspondence

- Definition 1.1: `Papers.arxiv_2609_08799.IsMAry`,
  `Papers.arxiv_2609_08799.powMultiplicity`, `Papers.arxiv_2609_08799.IsConjMAry`
  (for `q = m`).
- Definition 1.2: `Papers.arxiv_2609_08799.IsConjMAry`.
- Proposition 1.3: `Papers.arxiv_2609_08799.isConjMAry_iff_partialPowSum`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_08799

section MAry

/-- A partition `p` of `n` is **`m`-ary** if every part of `p` is a power `m ^ i` of `m`. -/
def IsMAry (m : ℕ) {n : ℕ} (p : Nat.Partition n) : Prop :=
  ∀ x ∈ p.parts, ∃ i : ℕ, x = m ^ i

/-- Definitional characterization of `IsMAry`. -/
@[simp]
theorem isMAry_iff {m n : ℕ} {p : Nat.Partition n} :
    IsMAry m p ↔ ∀ x ∈ p.parts, ∃ i : ℕ, x = m ^ i := by
  rfl

/-- The indiscrete partition `(m ^ k)` of `m ^ k` is `m`-ary. -/
theorem isMAry_indiscrete_pow (m k : ℕ) : IsMAry m (Nat.Partition.indiscrete (m ^ k)) := by
  intro x hx
  rcases eq_or_ne (m ^ k) 0 with h0 | hne
  · rw [h0] at hx
    simp at hx
  · rw [Nat.Partition.indiscrete_parts hne, Multiset.mem_singleton] at hx
    exact ⟨k, hx⟩

/-- The finest partition `(1ⁿ)` of `n` into `1`s is `m`-ary for every `m`. -/
theorem isMAry_ones (m n : ℕ) : IsMAry m (TauCeti.Nat.Partition.ones n) := by
  intro x hx
  rw [TauCeti.Nat.Partition.ones_parts, Multiset.mem_replicate] at hx
  exact ⟨0, by rw [hx.2, pow_zero]⟩

/-- The unique partition of `1` is `m`-ary for every `m`. -/
theorem isMAry_of_one (m : ℕ) (p : Nat.Partition 1) : IsMAry m p := by
  intro x hx
  rw [Nat.Partition.partition_one_parts, Multiset.mem_singleton] at hx
  exact ⟨0, by rw [hx, pow_zero]⟩

/-- A partition `p` is **conjugate `(m, q)`-ary** if `p` is `m`-ary and its conjugate `p.conjugate`
is `q`-ary. -/
def IsConjMAry (m q : ℕ) {n : ℕ} (p : Nat.Partition n) : Prop :=
  IsMAry m p ∧ IsMAry q p.conjugate

/-- Definitional characterization of `IsConjMAry`. -/
theorem isConjMAry_def {m q n : ℕ} {p : Nat.Partition n} :
    IsConjMAry m q p ↔ IsMAry m p ∧ IsMAry q p.conjugate := by
  rfl

/-- Conjugation swaps the bases of a conjugate `(m, q)`-ary partition. -/
theorem isConjMAry_symm {m q n : ℕ} {p : Nat.Partition n} :
    IsConjMAry m q p ↔ IsConjMAry q m p.conjugate := by
  simp only [isConjMAry_def, Nat.Partition.conjugate_conjugate, and_comm]

/-- A conjugate `(m, q)`-ary partition is `m`-ary. -/
theorem IsConjMAry.isMAry {m q n : ℕ} {p : Nat.Partition n} (h : IsConjMAry m q p) :
    IsMAry m p :=
  h.1

/-- The conjugate of a conjugate `(m, q)`-ary partition is `q`-ary. -/
theorem IsConjMAry.conjugate_isMAry {m q n : ℕ} {p : Nat.Partition n} (h : IsConjMAry m q p) :
    IsMAry q p.conjugate :=
  h.2

/-- The unique partition of `1` is conjugate `(m, q)`-ary for all `m` and `q`. -/
theorem isConjMAry_of_one (m q : ℕ) (p : Nat.Partition 1) : IsConjMAry m q p :=
  ⟨isMAry_of_one m p, isMAry_of_one q p.conjugate⟩

end MAry

section Multiplicities

/-- The **multiplicity** of `m ^ i` in a partition `p`: the number of times `m ^ i` appears as a
part of `p`. -/
def powMultiplicity (m : ℕ) {n : ℕ} (p : Nat.Partition n) (i : ℕ) : ℕ :=
  p.parts.count (m ^ i)

/-- Definitional equation for `powMultiplicity`. -/
theorem powMultiplicity_def (m : ℕ) {n : ℕ} (p : Nat.Partition n) (i : ℕ) :
    powMultiplicity m p i = p.parts.count (m ^ i) := by
  rfl

/-- The multiplicity of `m ^ i` is positive if and only if `m ^ i` is a part of `p`. -/
theorem powMultiplicity_pos_iff {m n : ℕ} {p : Nat.Partition n} {i : ℕ} :
    0 < powMultiplicity m p i ↔ m ^ i ∈ p.parts := by
  rw [powMultiplicity_def, Multiset.count_pos]

/-- The multiplicity of `m ^ i` is zero if and only if `m ^ i` is not a part of `p`. -/
theorem powMultiplicity_eq_zero_iff {m n : ℕ} {p : Nat.Partition n} {i : ℕ} :
    powMultiplicity m p i = 0 ↔ m ^ i ∉ p.parts := by
  rw [powMultiplicity_def, Multiset.count_eq_zero]

/-- The **partial multiplicity sum** `∑ i ∈ Finset.Icc r k, powMultiplicity m p i`. -/
def partialPowSum (m : ℕ) {n : ℕ} (p : Nat.Partition n) (k r : ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc r k, powMultiplicity m p i

/-- Definitional equation for `partialPowSum`. -/
theorem partialPowSum_def (m : ℕ) {n : ℕ} (p : Nat.Partition n) (k r : ℕ) :
    partialPowSum m p k r = ∑ i ∈ Finset.Icc r k, powMultiplicity m p i := by
  rfl

/-- The partial multiplicity sum splits off its lowest term `r` when `r ≤ k`. -/
theorem partialPowSum_eq_add_succ {m n : ℕ} (p : Nat.Partition n) {k r : ℕ} (hr : r ≤ k) :
    partialPowSum m p k r = powMultiplicity m p r + partialPowSum m p k (r + 1) := by
  rw [partialPowSum_def, partialPowSum_def]
  have hIcc : Finset.Icc r k = insert r (Finset.Icc (r + 1) k) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotMem : r ∉ Finset.Icc (r + 1) k := by
    simp only [Finset.mem_Icc]
    omega
  rw [hIcc, Finset.sum_insert hnotMem]

/-- The largest exponent `k` such that `m ^ k` appears as a part of `p`, or `0` if no part of `p`
is a power of `m` with exponent at most `n` (totalized default). When `2 ≤ m`, `0 < n`, and
`IsMAry m p`, this is the genuine maximum exponent occurring in `p`. -/
def maxPowExp (m : ℕ) {n : ℕ} (p : Nat.Partition n) : ℕ :=
  ((Finset.range (n + 1)).filter fun i ↦ m ^ i ∈ p.parts).sup id

private lemma mem_maxPowExp_filter {m n : ℕ} {p : Nat.Partition n} (hm : 2 ≤ m)
    {i : ℕ} (hi : m ^ i ∈ p.parts) :
    i ∈ (Finset.range (n + 1)).filter (fun j ↦ m ^ j ∈ p.parts) := by
  rw [Finset.mem_filter, Finset.mem_range]
  refine ⟨?_, hi⟩
  have h1 : i < m ^ i := Nat.lt_pow_self (by omega : 1 < m)
  have h2 : m ^ i ≤ n := Nat.Partition.le_of_mem_parts hi
  omega

/-- For an `m`-ary partition `p` of `n > 0` with `2 ≤ m`, `m ^ maxPowExp m p` is a part of `p`. -/
theorem pow_maxPowExp_mem {m n : ℕ} {p : Nat.Partition n} (hm : 2 ≤ m) (hn : 0 < n)
    (hp : IsMAry m p) : m ^ maxPowExp m p ∈ p.parts := by
  set S := (Finset.range (n + 1)).filter fun i ↦ m ^ i ∈ p.parts
  have hne_parts : p.parts ≠ 0 := by
    intro h0
    have hsum := p.parts_sum
    rw [h0, Multiset.sum_zero] at hsum
    omega
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne_parts
  obtain ⟨i, rfl⟩ := hp x hx
  have hS : S.Nonempty := ⟨i, mem_maxPowExp_filter hm hx⟩
  obtain ⟨k, hkS, hkeq⟩ := Finset.exists_mem_eq_sup S hS id
  change m ^ S.sup id ∈ p.parts
  rw [hkeq]
  exact (Finset.mem_filter.mp hkS).2

/-- For an `m`-ary partition `p` of `n > 0` with `2 ≤ m`, the top multiplicity
`powMultiplicity m p (maxPowExp m p)` is positive. -/
theorem powMultiplicity_maxPowExp_pos {m n : ℕ} {p : Nat.Partition n} (hm : 2 ≤ m) (hn : 0 < n)
    (hp : IsMAry m p) : 0 < powMultiplicity m p (maxPowExp m p) :=
  powMultiplicity_pos_iff.mpr (pow_maxPowExp_mem hm hn hp)

/-- Every exponent `i` with `m ^ i ∈ p.parts` is at most `maxPowExp m p` when `2 ≤ m`. -/
theorem le_maxPowExp_of_pow_mem {m n : ℕ} {p : Nat.Partition n} (hm : 2 ≤ m) {i : ℕ}
    (hi : m ^ i ∈ p.parts) : i ≤ maxPowExp m p :=
  Finset.le_sup (f := id) (mem_maxPowExp_filter hm hi)

/-- Every exponent strictly above `maxPowExp m p` has multiplicity zero when `2 ≤ m`. -/
theorem powMultiplicity_eq_zero_of_gt_maxPowExp {m n : ℕ} {p : Nat.Partition n} (hm : 2 ≤ m)
    {i : ℕ} (hi : maxPowExp m p < i) : powMultiplicity m p i = 0 := by
  rw [powMultiplicity_eq_zero_iff]
  intro hmem
  exact hi.not_ge (le_maxPowExp_of_pow_mem hm hmem)

/-- Characterization of `maxPowExp m p = k` for an `m`-ary partition of `n > 0` with `2 ≤ m`. -/
theorem maxPowExp_eq_iff {m n : ℕ} {p : Nat.Partition n} (hm : 2 ≤ m) (hn : 0 < n)
    (hp : IsMAry m p) {k : ℕ} :
    maxPowExp m p = k ↔ m ^ k ∈ p.parts ∧ ∀ i, m ^ i ∈ p.parts → i ≤ k := by
  constructor
  · rintro rfl
    exact ⟨pow_maxPowExp_mem hm hn hp, fun _ hi ↦ le_maxPowExp_of_pow_mem hm hi⟩
  · rintro ⟨hk, hmax⟩
    exact le_antisymm (hmax _ (pow_maxPowExp_mem hm hn hp)) (le_maxPowExp_of_pow_mem hm hk)

private lemma pow_injOn_nat {m : ℕ} (hm : 2 ≤ m) : Function.Injective (fun i : ℕ ↦ m ^ i) := by
  intro i j h
  have h1 : 1 < m := by omega
  exact le_antisymm
    ((Nat.pow_le_pow_iff_right h1).mp h.le)
    ((Nat.pow_le_pow_iff_right h1).mp h.ge)

/-- For an `m`-ary partition `p` of `n` with `2 ≤ m`, summing `powMultiplicity m p i * m ^ i`
over `i ≤ maxPowExp m p` recovers `n`. -/
theorem sum_powMultiplicity_mul_pow {m n : ℕ} {p : Nat.Partition n} (hm : 2 ≤ m)
    (hp : IsMAry m p) :
    ∑ i ∈ Finset.range (maxPowExp m p + 1), powMultiplicity m p i * m ^ i = n := by
  have hsub : p.parts.toFinset ⊆ (Finset.range (maxPowExp m p + 1)).image (fun i ↦ m ^ i) := by
    intro x hx
    rw [Multiset.mem_toFinset] at hx
    obtain ⟨i, rfl⟩ := hp x hx
    exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr
      (Nat.lt_succ_of_le (le_maxPowExp_of_pow_mem hm hx)), rfl⟩
  calc
    ∑ i ∈ Finset.range (maxPowExp m p + 1), powMultiplicity m p i * m ^ i
        = ∑ x ∈ (Finset.range (maxPowExp m p + 1)).image (fun i ↦ m ^ i),
            p.parts.count x * x := by
          rw [Finset.sum_image (fun a _ b _ h ↦ pow_injOn_nat hm h)]
          rfl
    _ = ∑ x ∈ p.parts.toFinset, p.parts.count x * x := by
          symm
          apply Finset.sum_subset hsub
          intro x _ hx
          rw [Multiset.mem_toFinset] at hx
          simp [Multiset.count_eq_zero.mpr hx]
    _ = p.parts.sum := (Finset.sum_multiset_count p.parts).symm
    _ = n := p.parts_sum

/-- For an `m`-ary partition `p` of `n` with `2 ≤ m`, summing `powMultiplicity m p i` over
`i ≤ maxPowExp m p` equals the total number of parts `p.parts.card`. -/
theorem sum_powMultiplicity_eq_card {m n : ℕ} {p : Nat.Partition n} (hm : 2 ≤ m)
    (hp : IsMAry m p) :
    ∑ i ∈ Finset.range (maxPowExp m p + 1), powMultiplicity m p i = p.parts.card := by
  have hsub : p.parts.toFinset ⊆ (Finset.range (maxPowExp m p + 1)).image (fun i ↦ m ^ i) := by
    intro x hx
    rw [Multiset.mem_toFinset] at hx
    obtain ⟨i, rfl⟩ := hp x hx
    exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr
      (Nat.lt_succ_of_le (le_maxPowExp_of_pow_mem hm hx)), rfl⟩
  calc
    ∑ i ∈ Finset.range (maxPowExp m p + 1), powMultiplicity m p i
        = ∑ x ∈ (Finset.range (maxPowExp m p + 1)).image (fun i ↦ m ^ i),
            p.parts.count x := by
          rw [Finset.sum_image (fun a _ b _ h ↦ pow_injOn_nat hm h)]
          rfl
    _ = ∑ x ∈ p.parts.toFinset, p.parts.count x := by
          symm
          apply Finset.sum_subset hsub
          intro x _ hx
          rw [Multiset.mem_toFinset] at hx
          simp [Multiset.count_eq_zero.mpr hx]
    _ = p.parts.card := Multiset.toFinset_sum_count_eq p.parts

/-- For an `m`-ary partition `p` with `2 ≤ m`, the number of parts of `p` strictly exceeding `j`
equals the partial sum of multiplicities over exponents `i ≤ maxPowExp m p` with `j < m ^ i`. -/
private lemma card_filter_gt_eq_sum_powMultiplicity {m n : ℕ} {p : Nat.Partition n}
    (hm : 2 ≤ m) (hp : IsMAry m p) (j : ℕ) :
    (p.parts.filter (j < ·)).card =
      ∑ i ∈ (Finset.range (maxPowExp m p + 1)).filter (fun i ↦ j < m ^ i),
        powMultiplicity m p i := by
  set F := p.parts.filter (j < ·)
  have hsub : F.toFinset ⊆
      ((Finset.range (maxPowExp m p + 1)).filter (fun i ↦ j < m ^ i)).image (fun i ↦ m ^ i) := by
    intro x hx
    rw [Multiset.mem_toFinset, Multiset.mem_filter] at hx
    obtain ⟨hx_mem, hx_gt⟩ := hx
    obtain ⟨i, rfl⟩ := hp x hx_mem
    exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (le_maxPowExp_of_pow_mem hm hx_mem)), hx_gt⟩, rfl⟩
  calc
    F.card = ∑ x ∈ F.toFinset, F.count x := (Multiset.toFinset_sum_count_eq F).symm
    _ = ∑ x ∈ ((Finset.range (maxPowExp m p + 1)).filter (fun i ↦ j < m ^ i)).image
          (fun i ↦ m ^ i), F.count x := by
          apply Finset.sum_subset hsub
          intro x _ hx
          rw [Multiset.mem_toFinset] at hx
          exact Multiset.count_eq_zero.mpr hx
    _ = ∑ i ∈ (Finset.range (maxPowExp m p + 1)).filter (fun i ↦ j < m ^ i),
          F.count (m ^ i) := by
          rw [Finset.sum_image (fun a _ b _ h ↦ pow_injOn_nat hm h)]
    _ = ∑ i ∈ (Finset.range (maxPowExp m p + 1)).filter (fun i ↦ j < m ^ i),
          powMultiplicity m p i := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Finset.mem_filter] at hi
          rw [powMultiplicity_def, Multiset.count_filter_of_pos hi.2]

/-- Column `0` of the Young diagram of an `m`-ary partition `p` (with `2 ≤ m`) has length equal to
the full multiplicity sum `partialPowSum m p (maxPowExp m p) 0`. -/
theorem colLen_ofPartition_zero_of_isMAry {m n : ℕ} {p : Nat.Partition n} (hm : 2 ≤ m)
    (hp : IsMAry m p) :
    (YoungDiagram.ofPartition p).colLen 0 = partialPowSum m p (maxPowExp m p) 0 := by
  rw [YoungDiagram.colLen_zero_ofPartition, ← sum_powMultiplicity_eq_card hm hp, partialPowSum_def]
  congr 1
  ext i
  simp [Finset.mem_Icc, Finset.mem_range, Nat.lt_succ_iff]

/-- For an `m`-ary partition `p` with `2 ≤ m`, any column index `j` satisfying
`m ^ (r - 1) ≤ j < m ^ r` (with `1 ≤ r`) has column length equal to the partial sum
`partialPowSum m p (maxPowExp m p) r`. -/
theorem colLen_ofPartition_of_isMAry_between {m n : ℕ} {p : Nat.Partition n} (hm : 2 ≤ m)
    (hp : IsMAry m p) {r j : ℕ} (hr1 : 1 ≤ r) (hj1 : m ^ (r - 1) ≤ j) (hj2 : j < m ^ r) :
    (YoungDiagram.ofPartition p).colLen j = partialPowSum m p (maxPowExp m p) r := by
  rw [YoungDiagram.colLen_ofPartition, card_filter_gt_eq_sum_powMultiplicity hm hp j,
    partialPowSum_def]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, Nat.lt_succ_iff]
  constructor
  · rintro ⟨hik, hij⟩
    refine ⟨?_, hik⟩
    by_contra hlt
    have hir : i ≤ r - 1 := by omega
    have hpow : m ^ i ≤ m ^ (r - 1) := Nat.pow_le_pow_right (by omega : 0 < m) hir
    omega
  · rintro ⟨hri, hik⟩
    exact ⟨hik, lt_of_lt_of_le hj2 (Nat.pow_le_pow_right (by omega : 0 < m) hri)⟩

/-- Every column index `j ≥ m ^ maxPowExp m p` of the Young diagram of an `m`-ary partition `p`
with `2 ≤ m` is empty. -/
theorem colLen_ofPartition_of_isMAry_ge {m n : ℕ} {p : Nat.Partition n} (hm : 2 ≤ m)
    (hp : IsMAry m p) {j : ℕ} (hj : m ^ maxPowExp m p ≤ j) :
    (YoungDiagram.ofPartition p).colLen j = 0 := by
  rw [YoungDiagram.colLen_ofPartition, card_filter_gt_eq_sum_powMultiplicity hm hp j]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff] at hi
  have hpow : m ^ i ≤ m ^ maxPowExp m p := Nat.pow_le_pow_right (by omega : 0 < m) hi.1
  omega

/-- The parts of the conjugate partition `p.conjugate` are precisely the positive column lengths
`(YoungDiagram.ofPartition p).colLen j`. -/
theorem mem_conjugate_parts_iff_exists_colLen {n : ℕ} {p : Nat.Partition n} {x : ℕ} :
    x ∈ p.conjugate.parts ↔ 0 < x ∧ ∃ j : ℕ, (YoungDiagram.ofPartition p).colLen j = x := by
  rw [Nat.Partition.conjugate_parts, Multiset.mem_coe, YoungDiagram.rowLens, List.mem_map]
  simp only [List.mem_range, YoungDiagram.colLen_transpose, YoungDiagram.rowLen_transpose]
  constructor
  · rintro ⟨j, hj, rfl⟩
    refine ⟨?_, j, rfl⟩
    rw [← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen]
    exact hj
  · rintro ⟨hxpos, j, rfl⟩
    refine ⟨j, ?_, rfl⟩
    rw [← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_colLen]
    exact hxpos

/-- **Partial-sum characterization of conjugate `(m, q)`-ary partitions**: an `m`-ary partition `p`
of `n > 0` (with `2 ≤ m`) is conjugate `(m, q)`-ary if and only if every partial multiplicity sum
`partialPowSum m p (maxPowExp m p) r` for `r ≤ maxPowExp m p` is a power of `q`. -/
theorem isConjMAry_iff_partialPowSum {m q n : ℕ} {p : Nat.Partition n}
    (hm : 2 ≤ m) (hn : 0 < n) (hp : IsMAry m p) :
    IsConjMAry m q p ↔
      ∀ r ≤ maxPowExp m p, ∃ t : ℕ, partialPowSum m p (maxPowExp m p) r = q ^ t := by
  set k := maxPowExp m p
  have htop : 0 < powMultiplicity m p k := powMultiplicity_maxPowExp_pos hm hn hp
  have hpartial_pos : ∀ r ≤ k, 0 < partialPowSum m p k r := by
    intro r hr
    rw [partialPowSum_def]
    exact lt_of_lt_of_le htop
      (Finset.single_le_sum (f := fun i ↦ powMultiplicity m p i)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Icc.mpr ⟨hr, le_rfl⟩))
  constructor
  · intro hconj r hr
    have hq : IsMAry q p.conjugate := hconj.conjugate_isMAry
    rcases eq_or_ne r 0 with rfl | hr0
    · have hmem : partialPowSum m p k 0 ∈ p.conjugate.parts := by
        rw [mem_conjugate_parts_iff_exists_colLen]
        exact ⟨hpartial_pos 0 hr, 0, colLen_ofPartition_zero_of_isMAry hm hp⟩
      exact hq _ hmem
    · have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr0
      have hpow_lt : m ^ (r - 1) < m ^ r :=
        Nat.pow_lt_pow_right (by omega : 1 < m) (by omega : r - 1 < r)
      have hmem : partialPowSum m p k r ∈ p.conjugate.parts := by
        rw [mem_conjugate_parts_iff_exists_colLen]
        exact ⟨hpartial_pos r hr, m ^ (r - 1),
          colLen_ofPartition_of_isMAry_between hm hp hr1 le_rfl hpow_lt⟩
      exact hq _ hmem
  · intro hsum
    refine isConjMAry_def.mpr ⟨hp, fun x hx ↦ ?_⟩
    obtain ⟨hxpos, j, rfl⟩ := mem_conjugate_parts_iff_exists_colLen.mp hx
    by_cases hj0 : j = 0
    · subst hj0
      rw [colLen_ofPartition_zero_of_isMAry hm hp]
      exact hsum 0 (Nat.zero_le k)
    · have hj_lt : j < m ^ k := by
        by_contra hge
        have hcol0 := colLen_ofPartition_of_isMAry_ge hm hp (Nat.le_of_not_lt hge)
        omega
      set r := Nat.log m j + 1
      have hr1 : 1 ≤ r := Nat.succ_pos _
      have hj1 : m ^ (r - 1) ≤ j := by
        simpa [r] using Nat.pow_log_le_self m hj0
      have hj2 : j < m ^ r := Nat.lt_pow_succ_log_self (by omega : 1 < m) j
      have hrk : r ≤ k := by
        by_contra hgt
        have hpow : m ^ k ≤ m ^ (r - 1) := Nat.pow_le_pow_right (by omega : 0 < m) (by omega)
        omega
      rw [colLen_ofPartition_of_isMAry_between hm hp hr1 hj1 hj2]
      exact hsum r hrk

end Multiplicities

section OfPowMults

private lemma mem_finset_sum_multiset {ι α : Type*} (s : Finset ι) (f : ι → Multiset α) {x : α} :
    x ∈ ∑ i ∈ s, f i ↔ ∃ i ∈ s, x ∈ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    simp [Finset.sum_insert has, ih]

/-- Construct an `m`-ary partition of `∑ i ∈ Finset.range (k + 1), a i * m ^ i` from a base
`m ≥ 1`, an upper exponent `k`, and a multiplicity function `a : ℕ → ℕ`. -/
def ofPowMults {m : ℕ} (hm : 1 ≤ m) (k : ℕ) (a : ℕ → ℕ) :
    Nat.Partition (∑ i ∈ Finset.range (k + 1), a i * m ^ i) where
  parts := ∑ i ∈ Finset.range (k + 1), Multiset.replicate (a i) (m ^ i)
  parts_pos := by
    intro x hx
    rw [mem_finset_sum_multiset] at hx
    obtain ⟨i, _, hi⟩ := hx
    rw [Multiset.eq_of_mem_replicate hi]
    exact Nat.pow_pos (by omega : 0 < m)
  parts_sum := by
    rw [Multiset.sum_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Multiset.sum_replicate]

/-- The multiset of parts of `ofPowMults`. -/
theorem ofPowMults_parts {m : ℕ} (hm : 1 ≤ m) (k : ℕ) (a : ℕ → ℕ) :
    (ofPowMults hm k a).parts =
      ∑ i ∈ Finset.range (k + 1), Multiset.replicate (a i) (m ^ i) := by
  rfl

/-- Every partition built by `ofPowMults` is `m`-ary. -/
theorem isMAry_ofPowMults {m : ℕ} (hm : 1 ≤ m) (k : ℕ) (a : ℕ → ℕ) :
    IsMAry m (ofPowMults hm k a) := by
  intro x hx
  rw [ofPowMults_parts, mem_finset_sum_multiset] at hx
  obtain ⟨i, _, hi⟩ := hx
  exact ⟨i, Multiset.eq_of_mem_replicate hi⟩

/-- For `2 ≤ m`, the multiplicity of `m ^ i` in `ofPowMults hm k a` is `a i` if `i ≤ k` and `0`
otherwise. -/
theorem powMultiplicity_ofPowMults {m : ℕ} (hm : 2 ≤ m) (k : ℕ) (a : ℕ → ℕ) (i : ℕ) :
    powMultiplicity m (ofPowMults (by omega : 1 ≤ m) k a) i = if i ≤ k then a i else 0 := by
  rw [powMultiplicity_def, ofPowMults_parts]
  have hcount :
      (∑ j ∈ Finset.range (k + 1), Multiset.replicate (a j) (m ^ j)).count (m ^ i) =
        ∑ j ∈ Finset.range (k + 1), (Multiset.replicate (a j) (m ^ j)).count (m ^ i) := by
    classical
    induction (Finset.range (k + 1)) using Finset.induction_on with
    | empty => simp
    | insert j s hjs ih =>
      rw [Finset.sum_insert hjs, Finset.sum_insert hjs, Multiset.count_add, ih]
  rw [hcount]
  have hterm : ∀ j ∈ Finset.range (k + 1),
      (Multiset.replicate (a j) (m ^ j)).count (m ^ i) = if j = i then a j else 0 := by
    intro j _
    rw [Multiset.count_replicate]
    by_cases hji : j = i
    · subst hji; simp
    · have hne : m ^ j ≠ m ^ i := fun h ↦ hji (pow_injOn_nat hm h)
      simp [hji, hne]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp [Finset.mem_range, Nat.lt_succ_iff]

/-- The total number of parts of `ofPowMults hm k a` is `∑ i ∈ Finset.range (k + 1), a i`. -/
theorem card_parts_ofPowMults {m : ℕ} (hm : 1 ≤ m) (k : ℕ) (a : ℕ → ℕ) :
    (ofPowMults hm k a).parts.card = ∑ i ∈ Finset.range (k + 1), a i := by
  rw [ofPowMults_parts]
  classical
  induction (Finset.range (k + 1)) using Finset.induction_on with
  | empty => simp
  | insert j s hjs ih =>
    rw [Finset.sum_insert hjs, Finset.sum_insert hjs, Multiset.card_add,
      Multiset.card_replicate, ih]

private lemma sum_mul_pow_pos {m : ℕ} (hm : 1 ≤ m) {k : ℕ} {a : ℕ → ℕ} (hak : 0 < a k) :
    0 < ∑ i ∈ Finset.range (k + 1), a i * m ^ i := by
  have hk_mem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
  have hterm_pos : 0 < a k * m ^ k := Nat.mul_pos hak (Nat.pow_pos (by omega : 0 < m))
  exact lt_of_lt_of_le hterm_pos
    (Finset.single_le_sum (f := fun i ↦ a i * m ^ i) (fun _ _ ↦ Nat.zero_le _) hk_mem)

/-- For `2 ≤ m` and `0 < a k`, the largest exponent appearing in `ofPowMults hm k a` is `k`. -/
theorem maxPowExp_ofPowMults {m : ℕ} (hm : 2 ≤ m) (k : ℕ) (a : ℕ → ℕ) (hak : 0 < a k) :
    maxPowExp m (ofPowMults (by omega : 1 ≤ m) k a) = k := by
  have hpos : 0 < ∑ i ∈ Finset.range (k + 1), a i * m ^ i := sum_mul_pow_pos (by omega) hak
  rw [maxPowExp_eq_iff hm hpos (isMAry_ofPowMults _ k a)]
  constructor
  · rw [← powMultiplicity_pos_iff, powMultiplicity_ofPowMults hm k a k]
    simpa using hak
  · intro i hi
    rw [← powMultiplicity_pos_iff, powMultiplicity_ofPowMults hm k a i] at hi
    by_contra hgt
    simp [hgt] at hi

/-- For `2 ≤ m`, the partial multiplicity sum of `ofPowMults hm k a` over `Finset.Icc r k` is
`∑ i ∈ Finset.Icc r k, a i`. -/
theorem partialPowSum_ofPowMults {m : ℕ} (hm : 2 ≤ m) (k : ℕ) (a : ℕ → ℕ) (r : ℕ) :
    partialPowSum m (ofPowMults (by omega : 1 ≤ m) k a) k r = ∑ i ∈ Finset.Icc r k, a i := by
  rw [partialPowSum_def]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [powMultiplicity_ofPowMults hm k a i]
  simp [(Finset.mem_Icc.mp hi).2]

/-- For `2 ≤ m` and `0 < a k`, `ofPowMults hm k a` is conjugate `(m, q)`-ary if and only if every
partial sum `∑ i ∈ Finset.Icc r k, a i` (`r ≤ k`) is a power of `q`. -/
theorem isConjMAry_ofPowMults_iff {m q : ℕ} (hm : 2 ≤ m) (k : ℕ) (a : ℕ → ℕ) (hak : 0 < a k) :
    IsConjMAry m q (ofPowMults (by omega : 1 ≤ m) k a) ↔
      ∀ r ≤ k, ∃ t : ℕ, ∑ i ∈ Finset.Icc r k, a i = q ^ t := by
  have hpos : 0 < ∑ i ∈ Finset.range (k + 1), a i * m ^ i := sum_mul_pow_pos (by omega) hak
  rw [isConjMAry_iff_partialPowSum hm hpos (isMAry_ofPowMults _ k a),
    maxPowExp_ofPowMults hm k a hak]
  simp only [partialPowSum_ofPowMults hm k a]

end OfPowMults

section ConjugateCounts

/-- The count of `x` in `p.conjugate.parts` equals the number of columns `j < m ^ maxPowExp m p`
of length `x` for an `m`-ary partition `p` with `2 ≤ m`. -/
theorem count_conjugate_parts_eq {m n : ℕ} {p : Nat.Partition n} (hm : 2 ≤ m)
    (hp : IsMAry m p) {x : ℕ} (hx : 0 < x) :
    p.conjugate.parts.count x =
      ((Finset.range (m ^ maxPowExp m p)).filter
        (fun j ↦ (YoungDiagram.ofPartition p).colLen j = x)).card := by
  have hsum :
      (p.conjugate.parts.map fun y ↦ if y = x then 1 else 0).sum =
        ∑ j ∈ Finset.range (m ^ maxPowExp m p),
          if (p.parts.filter (j < ·)).card = x then 1 else 0 := by
    apply Nat.Partition.sum_map_conjugate_parts p (fun y ↦ if y = x then 1 else 0)
    · simp [hx.ne]
    · intro y hy
      obtain ⟨i, rfl⟩ := hp y hy
      exact Nat.pow_le_pow_right (by omega : 0 < m) (le_maxPowExp_of_pow_mem hm hy)
  have hlhs : (p.conjugate.parts.map fun y ↦ if y = x then 1 else 0).sum =
      p.conjugate.parts.count x := by
    induction p.conjugate.parts using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.count_cons]
      by_cases hax : a = x
      · subst hax; simp [add_comm]
      · simp [hax, Ne.symm hax]
  rw [← hlhs, hsum, Finset.card_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [YoungDiagram.colLen_ofPartition]

end ConjugateCounts

end Papers.arxiv_2609_08799
