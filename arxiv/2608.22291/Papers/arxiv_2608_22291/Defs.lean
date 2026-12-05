module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Andrews, Manosij Ghosh Dastidar,
   "The Partition Pairing Theorems I", arXiv:2608.22291, https://arxiv.org/abs/2608.22291.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Int.Parity
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.RingTheory.PowerSeries.Basic
public import PaperLib.Combinatorics.Enumerative.PartitionStats
public import PaperLib.Combinatorics.Young.SelfConjugate

import Mathlib.Algebra.BigOperators.Fin

/-!
# Partition Pairing Statistics, Decompositions, and Finite Generating Functions

This module formalizes the foundational statistics, bijective pairing decomposition, and finite
generating functions for integer partitions used in the study of partition pairing theorems.

Given an integer partition `p : Nat.Partition n`, equal parts are paired as far as possible:
each part `a` leaves `p.parts.count a / 2` pairs and either zero or one unpaired copy according to
the parity of its multiplicity.

## Main declarations

- `unpairedFinset`, `pairedParts`, `pairedPartition`, `unpairedPartition`, `pairingDecompEquiv`:
  maximal pairing decomposition of `Nat.Partition n` into a paired partition `π : Nat.Partition m`
  with `2 * m ≤ n` and a distinct unpaired partition `δ : Nat.Partition (n - 2 * m)`.
- `pairingR`: largest part occurring at least twice (`0` when all parts are distinct), identified
  with `(pairedPartition p).largestPart`.
- `unpairedPartsList`, `altSumList`, `pairingS`: decreasing list of unpaired parts and its
  alternating sum `u₁ - u₂ + u₃ - ⋯`, including an exact `ℤ` alternating-sum formula and a
  max-insertion recurrence lemma.
- `pairingIndex`, `pairSpan`, `residualSpan`, `pairingWidth`, `pairingCountN`: pairing index
  `T(λ) = r(λ) + s(λ)`, pair span, residual span, pairing width `W(λ)`, and `N_{a,b}(n)`.
- `evenPartCount`, `oddPartCount`, `unpairedMod4Count1`, `unpairedMod4Count3`,
  `unpairedMod4Diff`, `pairingRank`, `evenPairingRankCount`, `oddPairingRankCount`,
  `selfConjugateCount`: auxiliary part-parity, modulo-4 unpaired, and pairing-rank statistics.
- `finitePairingGF`, `finitePairingGFSeries`: finite bivariate generating functions for partitions
  with parts at most `N` weighted by `y ^ pairingR p * z ^ pairingS p`.
- Benchmark and non-vacuity checks on `(4, 3, 1)`, `(2, 2)`, `(1, 1, 1)`, and `(3, 1)`.

## Source correspondence

Formalizes the definitions and basic properties from `main.tex`
(Introduction, Section "The partition pairing theorem", and Section "Pairing-rank parity and
self-conjugate partitions").

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Finset PowerSeries

namespace Papers.arxiv_2608_22291

/-! ### Maximal Pairing Decomposition -/

/-- The finite set of parts of `p : Nat.Partition n` occurring with odd multiplicity. -/
def unpairedFinset {n : ℕ} (p : Nat.Partition n) : Finset ℕ :=
  p.parts.toFinset.filter fun a ↦ Odd (p.parts.count a)

/-- Definitional unfolding of `unpairedFinset`. -/
theorem unpairedFinset_def {n : ℕ} (p : Nat.Partition n) :
    unpairedFinset p = p.parts.toFinset.filter fun a ↦ Odd (p.parts.count a) := rfl

/-- Membership in `unpairedFinset p` is equivalent to having odd multiplicity in `p.parts`. -/
@[simp, grind =]
theorem mem_unpairedFinset_iff {n : ℕ} {p : Nat.Partition n} {a : ℕ} :
    a ∈ unpairedFinset p ↔ Odd (p.parts.count a) := by
  rw [unpairedFinset_def, Finset.mem_filter, Multiset.mem_toFinset]
  refine ⟨And.right, fun h ↦ ⟨Multiset.count_pos.mp ?_, h⟩⟩
  by_contra! h0; rw [Nat.le_zero.mp h0] at h; exact Nat.not_odd_zero h

/-- Every element of `unpairedFinset p` is a part of `p`. -/
theorem mem_parts_of_mem_unpairedFinset {n : ℕ} {p : Nat.Partition n} {a : ℕ}
    (ha : a ∈ unpairedFinset p) : a ∈ p.parts :=
  Multiset.mem_toFinset.mp (Finset.mem_filter.mp ha).1

/-- Every element of `unpairedFinset p` is strictly positive. -/
theorem pos_of_mem_unpairedFinset {n : ℕ} {p : Nat.Partition n} {a : ℕ}
    (ha : a ∈ unpairedFinset p) : 0 < a := p.parts_pos (mem_parts_of_mem_unpairedFinset ha)

/-- The unique partition of `0` has no unpaired parts. -/
@[simp] theorem unpairedFinset_zero (p : Nat.Partition 0) : unpairedFinset p = ∅ := by ext a; simp

/-- For a partition with distinct parts, `unpairedFinset p` equals `p.parts.toFinset`. -/
theorem unpairedFinset_distincts {n : ℕ} {p : Nat.Partition n}
    (hp : p ∈ Nat.Partition.distincts n) : unpairedFinset p = p.parts.toFinset := by
  rw [Nat.Partition.distincts, Finset.mem_filter] at hp
  ext a; rw [mem_unpairedFinset_iff, Multiset.mem_toFinset]
  refine ⟨fun h ↦ Multiset.count_pos.mp (by by_contra! h0; rw [Nat.le_zero.mp h0] at h; simp at h),
    fun ha ↦ ?_⟩
  have := Multiset.nodup_iff_count_le_one.mp hp.2 a
  have := Multiset.count_pos.mpr ha
  have heq : p.parts.count a = 1 := by omega
  simp [heq]

/-- Characterization of `unpairedFinset p` via part multiplicities modulo `2`. -/
theorem unpairedFinset_of_parts_count_mod_two {n : ℕ} (p : Nat.Partition n) :
    unpairedFinset p = p.parts.toFinset.filter fun a ↦ p.parts.count a % 2 = 1 := by
  ext a; rw [mem_unpairedFinset_iff, Finset.mem_filter, Multiset.mem_toFinset, Nat.odd_iff]
  exact ⟨fun h ↦ ⟨Multiset.count_pos.mp (by omega), h⟩, And.right⟩

/-- Modulo-`2` multiplicity of any part in terms of `unpairedFinset`. -/
theorem parts_count_mod_two_eq_ite {n : ℕ} (p : Nat.Partition n) (a : ℕ) :
    p.parts.count a % 2 = if a ∈ unpairedFinset p then 1 else 0 := by
  split_ifs with h
  · exact Nat.odd_iff.mp (mem_unpairedFinset_iff.mp h)
  · exact Nat.not_odd_iff.mp (mt mem_unpairedFinset_iff.mpr h)

/-- The multiset of paired parts of `p : Nat.Partition n` (`p.parts.count a / 2` copies of `a`). -/
def pairedParts {n : ℕ} (p : Nat.Partition n) : Multiset ℕ :=
  p.parts.toFinset.sum fun a ↦ Multiset.replicate (p.parts.count a / 2) a

/-- Definitional unfolding of `pairedParts`. -/
theorem pairedParts_def {n : ℕ} (p : Nat.Partition n) :
    pairedParts p = p.parts.toFinset.sum fun a ↦ Multiset.replicate (p.parts.count a / 2) a := rfl

/-- Multiplicity of `a` in `pairedParts p` is `p.parts.count a / 2`. -/
@[simp, grind =]
theorem count_pairedParts {n : ℕ} (p : Nat.Partition n) (a : ℕ) :
    (pairedParts p).count a = p.parts.count a / 2 := by
  rw [pairedParts_def]
  have hmap : (p.parts.toFinset.sum fun x ↦ Multiset.replicate (p.parts.count x / 2) x).count a =
      ∑ x ∈ p.parts.toFinset, (Multiset.replicate (p.parts.count x / 2) x).count a :=
    map_sum (Multiset.countAddMonoidHom a) _ _
  rw [hmap]; simp_rw [Multiset.count_replicate]
  by_cases ha : a ∈ p.parts.toFinset
  · rw [Finset.sum_eq_single a]
    · simp
    · intro x _ hxa; simp [hxa]
    · intro hnot; exact False.elim (hnot ha)
  · rw [Finset.sum_eq_zero]
    · rw [Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr ha)]; simp
    · intro x hx; have hne : x ≠ a := fun h ↦ ha (h ▸ hx); simp [hne]

/-- Membership in `pairedParts p` is equivalent to occurring at least twice in `p.parts`. -/
@[simp, grind =]
theorem mem_pairedParts_iff {n : ℕ} {p : Nat.Partition n} {a : ℕ} :
    a ∈ pairedParts p ↔ 2 ≤ p.parts.count a := by
  rw [← Multiset.count_pos, count_pairedParts]; omega

/-- Every element of `pairedParts p` is a part of `p`. -/
theorem mem_parts_of_mem_pairedParts {n : ℕ} {p : Nat.Partition n} {a : ℕ}
    (ha : a ∈ pairedParts p) : a ∈ p.parts :=
  Multiset.count_pos.mp (by rw [mem_pairedParts_iff] at ha; omega)

/-- Every element of `pairedParts p` is strictly positive. -/
theorem pos_of_mem_pairedParts {n : ℕ} {p : Nat.Partition n} {a : ℕ}
    (ha : a ∈ pairedParts p) : 0 < a := p.parts_pos (mem_parts_of_mem_pairedParts ha)

/-- The unique partition of `0` has no paired parts. -/
@[simp] theorem pairedParts_zero (p : Nat.Partition 0) : pairedParts p = 0 := by ext a; simp

/-- A partition with distinct parts has empty `pairedParts`. -/
theorem pairedParts_distincts {n : ℕ} {p : Nat.Partition n}
    (hp : p ∈ Nat.Partition.distincts n) : pairedParts p = 0 := by
  rw [Nat.Partition.distincts, Finset.mem_filter] at hp
  ext a; rw [count_pairedParts, Multiset.count_zero]
  have := Multiset.nodup_iff_count_le_one.mp hp.2 a; omega

/-- Part multiplicities decompose as `2 * (pairedParts p).count a` plus the `unpairedFinset`
indicator. -/
theorem parts_eq_two_pairedParts_add_unpaired {n : ℕ} (p : Nat.Partition n) (a : ℕ) :
    p.parts.count a = 2 * (pairedParts p).count a + if a ∈ unpairedFinset p then 1 else 0 := by
  rw [count_pairedParts, ← parts_count_mod_two_eq_ite]; omega

/-- Multiset decomposition `p.parts = 2 • pairedParts p + (unpairedFinset p).val`. -/
theorem parts_eq_two_nsmul_pairedParts_add_unpaired {n : ℕ} (p : Nat.Partition n) :
    p.parts = 2 • pairedParts p + (unpairedFinset p).val := by
  ext a; rw [Multiset.count_add, Multiset.count_nsmul, parts_eq_two_pairedParts_add_unpaired]
  congr 1; split_ifs with ha
  · exact (Multiset.count_eq_one_of_mem (unpairedFinset p).nodup ha).symm
  · exact (Multiset.count_eq_zero.mpr ha).symm

/-- Size decomposition: `2 * (pairedParts p).sum + ∑ u ∈ unpairedFinset p, u = n`. -/
theorem two_mul_pairedParts_sum_add_unpaired_sum {n : ℕ} (p : Nat.Partition n) :
    2 * (pairedParts p).sum + ∑ u ∈ unpairedFinset p, u = n := by
  have hsum := congrArg Multiset.sum (parts_eq_two_nsmul_pairedParts_add_unpaired p)
  rw [p.parts_sum, Multiset.sum_add, Multiset.sum_nsmul, smul_eq_mul] at hsum
  rw [Finset.sum_eq_multiset_sum, Multiset.map_id']; exact hsum.symm

/-- Twice the sum of the paired parts is at most `n`. -/
theorem two_mul_pairedParts_sum_le {n : ℕ} (p : Nat.Partition n) :
    2 * (pairedParts p).sum ≤ n := by have := two_mul_pairedParts_sum_add_unpaired_sum p; omega

/-- The sum of the paired parts is at most `n`. -/
theorem pairedParts_sum_le {n : ℕ} (p : Nat.Partition n) : (pairedParts p).sum ≤ n := by
  have := two_mul_pairedParts_sum_le p; omega

/-- The partition formed by the paired parts `pairedParts p`. -/
def pairedPartition {n : ℕ} (p : Nat.Partition n) : Nat.Partition (pairedParts p).sum where
  parts := pairedParts p
  parts_pos := pos_of_mem_pairedParts
  parts_sum := rfl

/-- Definitional unfolding of `pairedPartition`. -/
theorem pairedPartition_def {n : ℕ} (p : Nat.Partition n) :
    pairedPartition p =
      { parts := pairedParts p, parts_pos := pos_of_mem_pairedParts, parts_sum := rfl } := rfl

/-- Alias viewing `pairedParts p` as a partition of its sum. -/
abbrev pairedParts_toPartition {n : ℕ} (p : Nat.Partition n) : Nat.Partition (pairedParts p).sum :=
  pairedPartition p

/-- The underlying multiset of parts of `pairedPartition p` is `pairedParts p`. -/
@[simp, grind =] theorem pairedPartition_parts {n : ℕ} (p : Nat.Partition n) :
    (pairedPartition p).parts = pairedParts p := rfl

/-- The distinct-part partition formed by `unpairedFinset p`. -/
def unpairedPartition {n : ℕ} (p : Nat.Partition n) :
    Nat.Partition (∑ u ∈ unpairedFinset p, u) where
  parts := (unpairedFinset p).val
  parts_pos ha := pos_of_mem_unpairedFinset (Finset.mem_def.mpr ha)
  parts_sum := by rw [Finset.sum_eq_multiset_sum, Multiset.map_id']

/-- Definitional unfolding of `unpairedPartition`. -/
theorem unpairedPartition_def {n : ℕ} (p : Nat.Partition n) :
    unpairedPartition p =
      { parts := (unpairedFinset p).val
        parts_pos := fun ha ↦ pos_of_mem_unpairedFinset (Finset.mem_def.mpr ha)
        parts_sum := by rw [Finset.sum_eq_multiset_sum, Multiset.map_id'] } := rfl

/-- Alias viewing `unpairedFinset p` as a partition of its sum. -/
abbrev unpaired_toPartition {n : ℕ} (p : Nat.Partition n) :
    Nat.Partition (∑ u ∈ unpairedFinset p, u) := unpairedPartition p

/-- The underlying multiset of parts of `unpairedPartition p` is `(unpairedFinset p).val`. -/
@[simp, grind =] theorem unpairedPartition_parts {n : ℕ} (p : Nat.Partition n) :
    (unpairedPartition p).parts = (unpairedFinset p).val := rfl

/-- `unpairedPartition p` belongs to `Nat.Partition.distincts`. -/
theorem unpairedPartition_mem_distincts {n : ℕ} (p : Nat.Partition n) :
    unpairedPartition p ∈ Nat.Partition.distincts (∑ u ∈ unpairedFinset p, u) := by
  rw [Nat.Partition.distincts, Finset.mem_filter]
  exact ⟨Finset.mem_univ _, (unpairedFinset p).nodup⟩

private theorem pairingDecomp_sigma_ext {n m₁ m₂ : ℕ}
    (hm₁ : 2 * m₁ ≤ n) (hm₂ : 2 * m₂ ≤ n) (heq : m₁ = m₂)
    (π₁ : Nat.Partition m₁) (π₂ : Nat.Partition m₂)
    (δ₁ : {d : Nat.Partition (n - 2 * m₁) // d ∈ Nat.Partition.distincts (n - 2 * m₁)})
    (δ₂ : {d : Nat.Partition (n - 2 * m₂) // d ∈ Nat.Partition.distincts (n - 2 * m₂)})
    (hπ : π₁.parts = π₂.parts) (hδ : δ₁.1.parts = δ₂.1.parts) :
    (⟨⟨m₁, hm₁⟩, π₁, δ₁⟩ :
        Σ m : {m : ℕ // 2 * m ≤ n},
          Nat.Partition m ×
            {δ : Nat.Partition (n - 2 * m) // δ ∈ Nat.Partition.distincts (n - 2 * m)}) =
      ⟨⟨m₂, hm₂⟩, π₂, δ₂⟩ := by
  subst heq; congr 1; exact Prod.ext (Nat.Partition.ext hπ) (Subtype.ext (Nat.Partition.ext hδ))

/-- Bijective maximal-pairing decomposition of `Nat.Partition n` into `(m, π, δ)` where `2 * m ≤ n`,
`π : Nat.Partition m` is the paired partition, and `δ : Nat.Partition (n - 2 * m)` is a
distinct-part partition representing the unpaired parts. -/
def pairingDecompEquiv (n : ℕ) :
    Nat.Partition n ≃
      Σ m : {m : ℕ // 2 * m ≤ n},
        Nat.Partition m ×
          {δ : Nat.Partition (n - 2 * m) // δ ∈ Nat.Partition.distincts (n - 2 * m)} where
  toFun p :=
    let m := (pairedParts p).sum
    let δ : Nat.Partition (n - 2 * m) :=
      { parts := (unpairedFinset p).val
        parts_pos := fun ha ↦ pos_of_mem_unpairedFinset (Finset.mem_def.mpr ha)
        parts_sum := by
          have hs := two_mul_pairedParts_sum_add_unpaired_sum p
          rw [Finset.sum_eq_multiset_sum, Multiset.map_id'] at hs; omega }
    ⟨⟨m, two_mul_pairedParts_sum_le p⟩, pairedPartition p,
      ⟨δ, by rw [Nat.Partition.distincts, Finset.mem_filter]; exact ⟨Finset.mem_univ _,
        (unpairedFinset p).nodup⟩⟩⟩
  invFun x :=
    { parts := 2 • x.2.1.parts + x.2.2.1.parts
      parts_pos := fun ha ↦ by
        rcases Multiset.mem_add.mp ha with hπ | hδ
        · rw [two_nsmul] at hπ; rcases Multiset.mem_add.mp hπ with h | h <;> exact x.2.1.parts_pos h
        · exact x.2.2.1.parts_pos hδ
      parts_sum := by
        rw [Multiset.sum_add, Multiset.sum_nsmul, smul_eq_mul, x.2.1.parts_sum, x.2.2.1.parts_sum]
        have := x.1.2; omega }
  left_inv p := Nat.Partition.ext (parts_eq_two_nsmul_pairedParts_add_unpaired p).symm
  right_inv x := by
    rcases x with ⟨⟨m, hm⟩, π, ⟨δ, hδ⟩⟩
    have hδnodup : δ.parts.Nodup := (Finset.mem_filter.mp hδ).2
    let q : Nat.Partition n :=
      { parts := 2 • π.parts + δ.parts
        parts_pos := fun ha ↦ by
          rcases Multiset.mem_add.mp ha with hπ | hδ'
          · rw [two_nsmul] at hπ; rcases Multiset.mem_add.mp hπ with h | h <;> exact π.parts_pos h
          · exact δ.parts_pos hδ'
        parts_sum := by
          have hπs : π.parts.sum = m := π.parts_sum
          have hδs : δ.parts.sum = n - 2 * m := δ.parts_sum
          rw [Multiset.sum_add, Multiset.sum_nsmul, smul_eq_mul, hπs, hδs]; omega }
    have hcount (a : ℕ) : q.parts.count a = 2 * π.parts.count a + δ.parts.count a := by
      change (2 • π.parts + δ.parts).count a = _; rw [Multiset.count_add, Multiset.count_nsmul]
    have hpaired : pairedParts q = π.parts := by
      ext a; rw [count_pairedParts, hcount]; have := Multiset.nodup_iff_count_le_one.mp hδnodup a
      omega
    have hunpaired : (unpairedFinset q).val = δ.parts := by
      ext a
      have hite : (unpairedFinset q).val.count a = if a ∈ unpairedFinset q then 1 else 0 := by
        by_cases ha : a ∈ unpairedFinset q
        · simp [ha, Multiset.count_eq_one_of_mem (unpairedFinset q).nodup]
        · simp [ha]
      rw [hite, ← parts_count_mod_two_eq_ite, hcount]
      have := Multiset.nodup_iff_count_le_one.mp hδnodup a; omega
    exact pairingDecomp_sigma_ext (two_mul_pairedParts_sum_le q) hm
      (by rw [hpaired, π.parts_sum]) (pairedPartition q) π _ ⟨δ, hδ⟩ hpaired hunpaired

/-- The paired-sum component of `pairingDecompEquiv n p` equals `(pairedParts p).sum`. -/
@[simp, grind =] theorem pairingDecompEquiv_fst_val {n : ℕ} (p : Nat.Partition n) :
    (pairingDecompEquiv n p).1.1 = (pairedParts p).sum := rfl

/-- The paired partition component of `pairingDecompEquiv n p` has parts `pairedParts p`. -/
@[simp, grind =] theorem pairingDecompEquiv_paired_parts {n : ℕ} (p : Nat.Partition n) :
    (pairingDecompEquiv n p).2.1.parts = pairedParts p := rfl

/-- The distinct unpaired component of `pairingDecompEquiv n p` has parts
`(unpairedFinset p).val`. -/
@[simp, grind =] theorem pairingDecompEquiv_unpaired_parts {n : ℕ} (p : Nat.Partition n) :
    (pairingDecompEquiv n p).2.2.1.parts = (unpairedFinset p).val := rfl

/-- The parts multiset of `(pairingDecompEquiv n).symm x` is `2 • x.2.1.parts + x.2.2.1.parts`. -/
@[simp, grind =] theorem pairingDecompEquiv_symm_parts {n : ℕ}
    (x : Σ m : {m : ℕ // 2 * m ≤ n},
      Nat.Partition m ×
        {δ : Nat.Partition (n - 2 * m) // δ ∈ Nat.Partition.distincts (n - 2 * m)}) :
    ((pairingDecompEquiv n).symm x).parts = 2 • x.2.1.parts + x.2.2.1.parts := rfl

/-- Part multiplicities of `(pairingDecompEquiv n).symm x`. -/
@[grind =] theorem count_pairingDecompEquiv_symm_parts {n : ℕ}
    (x : Σ m : {m : ℕ // 2 * m ≤ n},
      Nat.Partition m ×
        {δ : Nat.Partition (n - 2 * m) // δ ∈ Nat.Partition.distincts (n - 2 * m)})
    (a : ℕ) :
    ((pairingDecompEquiv n).symm x).parts.count a =
      2 * x.2.1.parts.count a + x.2.2.1.parts.count a := by
  rw [pairingDecompEquiv_symm_parts, Multiset.count_add, Multiset.count_nsmul]

/-- `pairedParts` of `(pairingDecompEquiv n).symm x` recovers `x.2.1.parts`. -/
@[simp] theorem pairedParts_pairingDecompEquiv_symm {n : ℕ}
    (x : Σ m : {m : ℕ // 2 * m ≤ n},
      Nat.Partition m ×
        {δ : Nat.Partition (n - 2 * m) // δ ∈ Nat.Partition.distincts (n - 2 * m)}) :
    pairedParts ((pairingDecompEquiv n).symm x) = x.2.1.parts := by
  have hnodup : x.2.2.1.parts.Nodup := (Finset.mem_filter.mp x.2.2.2).2
  ext a; rw [count_pairedParts, count_pairingDecompEquiv_symm_parts]
  have := Multiset.nodup_iff_count_le_one.mp hnodup a; omega

/-- `unpairedFinset` of `(pairingDecompEquiv n).symm x` recovers `x.2.2.1.parts.toFinset`. -/
@[simp] theorem unpairedFinset_pairingDecompEquiv_symm {n : ℕ}
    (x : Σ m : {m : ℕ // 2 * m ≤ n},
      Nat.Partition m ×
        {δ : Nat.Partition (n - 2 * m) // δ ∈ Nat.Partition.distincts (n - 2 * m)}) :
    unpairedFinset ((pairingDecompEquiv n).symm x) = x.2.2.1.parts.toFinset := by
  have hnodup : x.2.2.1.parts.Nodup := (Finset.mem_filter.mp x.2.2.2).2
  ext a; rw [mem_unpairedFinset_iff, count_pairingDecompEquiv_symm_parts, Multiset.mem_toFinset,
    ← Multiset.count_pos, Nat.odd_iff]
  have := Multiset.nodup_iff_count_le_one.mp hnodup a; omega

/-- Membership in `Nat.Partition.restricted n P` under `pairingDecompEquiv.symm`. -/
theorem pairingDecompEquiv_symm_mem_restricted_iff {n : ℕ} (P : ℕ → Prop) [DecidablePred P]
    (x : Σ m : {m : ℕ // 2 * m ≤ n},
      Nat.Partition m ×
        {δ : Nat.Partition (n - 2 * m) // δ ∈ Nat.Partition.distincts (n - 2 * m)}) :
    (pairingDecompEquiv n).symm x ∈ Nat.Partition.restricted n P ↔
      x.2.1 ∈ Nat.Partition.restricted x.1.1 P ∧
        x.2.2.1 ∈ Nat.Partition.restricted (n - 2 * x.1.1) P := by
  simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and,
    pairingDecompEquiv_symm_parts, Multiset.mem_add, two_nsmul]
  constructor
  · intro h; exact ⟨fun a ha ↦ h a (Or.inl (Or.inl ha)), fun a ha ↦ h a (Or.inr ha)⟩
  · rintro ⟨hπ, hδ⟩ a h; rcases h with (ha | ha) | ha <;> [exact hπ a ha; exact hπ a ha;
      exact hδ a ha]

/-- Membership in `Nat.Partition.distincts n` under `pairingDecompEquiv.symm`. -/
theorem pairingDecompEquiv_symm_mem_distincts_iff {n : ℕ}
    (x : Σ m : {m : ℕ // 2 * m ≤ n},
      Nat.Partition m ×
        {δ : Nat.Partition (n - 2 * m) // δ ∈ Nat.Partition.distincts (n - 2 * m)}) :
    (pairingDecompEquiv n).symm x ∈ Nat.Partition.distincts n ↔ x.1.1 = 0 := by
  rw [Nat.Partition.distincts, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, Multiset.nodup_iff_count_le_one,
    count_pairingDecompEquiv_symm_parts]
  have hnodup : x.2.2.1.parts.Nodup := (Finset.mem_filter.mp x.2.2.2).2
  constructor
  · intro h; by_contra hm0
    have hne : x.2.1.parts ≠ 0 := fun h0 ↦ by
      have := x.2.1.parts_sum; rw [h0, Multiset.sum_zero] at this; omega
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
    have := h a; have := Multiset.one_le_count_iff_mem.mpr ha; omega
  · intro hm0 a
    have hparts0 : x.2.1.parts = 0 := Multiset.eq_zero_of_forall_notMem fun b hb ↦ by
      have := x.2.1.parts_pos hb; have := Multiset.le_sum_of_mem hb
      rw [x.2.1.parts_sum, hm0] at this; omega
    rw [hparts0, Multiset.count_zero, mul_zero, zero_add]
    exact Multiset.nodup_iff_count_le_one.mp hnodup a

/-! ### Largest Repeated Part `r(λ)` -/

/-- Largest part of `p : Nat.Partition n` occurring at least twice (`0` if all parts distinct). -/
def pairingR {n : ℕ} (p : Nat.Partition n) : ℕ :=
  (p.parts.toFinset.filter fun a ↦ 2 ≤ p.parts.count a).max.getD 0

/-- Definitional unfolding of `pairingR`. -/
theorem pairingR_def {n : ℕ} (p : Nat.Partition n) :
    pairingR p = (p.parts.toFinset.filter fun a ↦ 2 ≤ p.parts.count a).max.getD 0 := rfl

/-- `pairingR p` equals the largest part of the paired partition `pairedPartition p`. -/
theorem pairingR_eq_largestPart_paired {n : ℕ} (p : Nat.Partition n) :
    pairingR p = (pairedPartition p).largestPart := by
  rw [pairingR_def, Nat.Partition.largestPart_def, pairedPartition_parts]
  congr 2; ext a
  rw [Finset.mem_filter, Multiset.mem_toFinset, Multiset.mem_toFinset, mem_pairedParts_iff]
  exact ⟨And.right, fun h ↦ ⟨Multiset.count_pos.mp (by omega), h⟩⟩

/-- The unique partition of `0` has `pairingR p = 0`. -/
@[simp] theorem pairingR_zero (p : Nat.Partition 0) : pairingR p = 0 := by
  rw [pairingR_eq_largestPart_paired, Nat.Partition.largestPart_eq_zero_iff]; simp

/-- `pairingR p = 0` if and only if `p` has distinct parts. -/
theorem pairingR_eq_zero_iff {n : ℕ} {p : Nat.Partition n} :
    pairingR p = 0 ↔ p ∈ Nat.Partition.distincts n := by
  rw [pairingR_eq_largestPart_paired, Nat.Partition.largestPart_eq_zero_iff,
    Nat.Partition.distincts, Finset.mem_filter, Multiset.nodup_iff_count_le_one]
  refine ⟨fun h ↦ ⟨Finset.mem_univ _, fun a ↦ ?_⟩, fun ⟨_, h⟩ ↦ ?_⟩
  · by_contra! hge
    have ha : a ∈ pairedParts p := mem_pairedParts_iff.mpr hge
    have := pos_of_mem_pairedParts ha; have := Multiset.le_sum_of_mem ha; omega
  · have hzero : pairedParts p = 0 := by
      ext a; rw [count_pairedParts, Multiset.count_zero]; have := h a; omega
    rw [hzero, Multiset.sum_zero]

/-- `0 < pairingR p` if and only if some part occurs at least twice in `p`. -/
theorem pairingR_pos_iff {n : ℕ} {p : Nat.Partition n} :
    0 < pairingR p ↔ ∃ a, 2 ≤ p.parts.count a := by
  rw [Nat.pos_iff_ne_zero, ne_eq, pairingR_eq_zero_iff, Nat.Partition.distincts,
    Finset.mem_filter, Multiset.nodup_iff_count_le_one]
  simp only [Finset.mem_univ, true_and]; push Not
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, ha⟩, fun ⟨a, ha⟩ ↦ ⟨a, by omega⟩⟩

/-- When `0 < pairingR p`, `pairingR p` occurs at least twice as a part of `p`. -/
theorem two_le_count_pairingR {n : ℕ} {p : Nat.Partition n} (h : 0 < pairingR p) :
    2 ≤ p.parts.count (pairingR p) := by
  rw [pairingR_eq_largestPart_paired] at h ⊢
  have hne : (pairedParts p).sum ≠ 0 := mt Nat.Partition.largestPart_eq_zero_iff.mpr h.ne'
  have hmem := Nat.Partition.largestPart_mem_parts (Nat.pos_of_ne_zero hne) (pairedPartition p)
  rwa [pairedPartition_parts, mem_pairedParts_iff] at hmem

/-- Every part occurring at least twice in `p` is at most `pairingR p`. -/
theorem le_pairingR_of_two_le_count {n : ℕ} {p : Nat.Partition n} {a : ℕ}
    (ha : 2 ≤ p.parts.count a) : a ≤ pairingR p := by
  rw [pairingR_eq_largestPart_paired]
  exact Nat.Partition.le_largestPart_of_mem
    (by rw [pairedPartition_parts, mem_pairedParts_iff]; exact ha)

/-- Characterization of `pairingR p = m` for positive `m`. -/
theorem pairingR_eq_iff {n m : ℕ} (hm : 0 < m) {p : Nat.Partition n} :
    pairingR p = m ↔ 2 ≤ p.parts.count m ∧ ∀ a, 2 ≤ p.parts.count a → a ≤ m := by
  rw [pairingR_eq_largestPart_paired, Nat.Partition.largestPart_eq_iff hm]
  simp only [pairedPartition_parts, mem_pairedParts_iff]

/-- Twice `pairingR p` is at most `n`. -/
theorem two_mul_pairingR_le {n : ℕ} (p : Nat.Partition n) : 2 * pairingR p ≤ n := by
  rcases Nat.eq_zero_or_pos (pairingR p) with h0 | hpos
  · simp [h0]
  · have := Multiset.le_sum_of_mem (mem_pairedParts_iff.mpr (two_le_count_pairingR hpos))
    have := two_mul_pairedParts_sum_le p; omega

/-- `pairingR p` is at most `n`. -/
theorem pairingR_le {n : ℕ} (p : Nat.Partition n) : pairingR p ≤ n := by
  have := two_mul_pairingR_le p; omega

/-- `pairingR` of `(pairingDecompEquiv n).symm x` equals `x.2.1.largestPart`. -/
@[simp] theorem pairingR_pairingDecompEquiv_symm {n : ℕ}
    (x : Σ m : {m : ℕ // 2 * m ≤ n},
      Nat.Partition m ×
        {δ : Nat.Partition (n - 2 * m) // δ ∈ Nat.Partition.distincts (n - 2 * m)}) :
    pairingR ((pairingDecompEquiv n).symm x) = x.2.1.largestPart := by
  rw [pairingR_eq_largestPart_paired, Nat.Partition.largestPart_def,
    Nat.Partition.largestPart_def, pairedPartition_parts, pairedParts_pairingDecompEquiv_symm]

/-- Under `pairingDecompEquiv`, `pairingR p` equals the largest part of the paired component. -/
theorem pairingR_eq_largestPart_decomp {n : ℕ} (p : Nat.Partition n) :
    pairingR p = (pairingDecompEquiv n p).2.1.largestPart := by
  conv_lhs => rw [← (pairingDecompEquiv n).symm_apply_apply p]
  exact pairingR_pairingDecompEquiv_symm _

/-- Adding one copy of a part `N` strictly larger than all parts of `p` preserves `pairingR`. -/
theorem pairingR_insert_largest_of_one {n m N : ℕ} {p : Nat.Partition n} {q : Nat.Partition m}
    (hq : q.parts = N ::ₘ p.parts) (hN : ∀ a ∈ p.parts, a < N) : pairingR q = pairingR p := by
  have hcN : p.parts.count N = 0 := Multiset.count_eq_zero.mpr fun h ↦ (hN N h).false
  have heq : (q.parts.toFinset.filter fun a ↦ 2 ≤ q.parts.count a) =
      (p.parts.toFinset.filter fun a ↦ 2 ≤ p.parts.count a) := by
    ext a; simp only [Finset.mem_filter, Multiset.mem_toFinset, hq, Multiset.mem_cons]
    by_cases ha : a = N
    · subst ha; rw [Multiset.count_cons_self, hcN]; simp
    · rw [Multiset.count_cons_of_ne ha]
      exact ⟨fun ⟨h, c⟩ ↦ ⟨h.resolve_left ha, c⟩, fun ⟨h, c⟩ ↦ ⟨Or.inr h, c⟩⟩
  rw [pairingR_def, pairingR_def, heq]

/-- Adding `k ≥ 2` copies of a positive part `N` strictly larger than all parts of `p` sets
`pairingR q = N`. -/
theorem pairingR_insert_largest_of_two_le {n m k N : ℕ} {p : Nat.Partition n}
    {q : Nat.Partition m} (hk : 2 ≤ k) (hNpos : 0 < N)
    (hq : q.parts = Multiset.replicate k N + p.parts) (hN : ∀ a ∈ p.parts, a < N) :
    pairingR q = N := by
  rw [pairingR_eq_iff hNpos]
  have hcN : p.parts.count N = 0 := Multiset.count_eq_zero.mpr fun h ↦ (hN N h).false
  refine ⟨?_, fun a ha ↦ ?_⟩
  · rw [hq, Multiset.count_add, Multiset.count_replicate, ite_eq_left rfl, hcN]; omega
  · rw [hq, Multiset.count_add, Multiset.count_replicate] at ha
    by_cases haN : N = a
    · exact haN.symm.le
    · rw [ite_eq_right haN, zero_add] at ha; exact (hN a (Multiset.count_pos.mp (by omega))).le

/-! ### Unpaired Parts List and Alternating Sum `s(λ)` -/

/-- The unpaired parts of `p : Nat.Partition n` arranged in strictly decreasing order. -/
def unpairedPartsList {n : ℕ} (p : Nat.Partition n) : List ℕ :=
  (unpairedFinset p).sort (· ≥ ·)

/-- Definitional unfolding of `unpairedPartsList`. -/
theorem unpairedPartsList_def {n : ℕ} (p : Nat.Partition n) :
    unpairedPartsList p = (unpairedFinset p).sort (· ≥ ·) := rfl

/-- `unpairedPartsList p` is strictly decreasing (`SortedGT`). -/
theorem sortedGT_unpairedPartsList {n : ℕ} (p : Nat.Partition n) :
    (unpairedPartsList p).SortedGT := (unpairedFinset p).sortedGT_sort

/-- `unpairedPartsList p` is pairwise strictly decreasing. -/
theorem pairwise_gt_unpairedPartsList {n : ℕ} (p : Nat.Partition n) :
    (unpairedPartsList p).Pairwise (· > ·) := (sortedGT_unpairedPartsList p).pairwise

/-- `unpairedPartsList p` is pairwise weakly decreasing. -/
theorem pairwise_ge_unpairedPartsList {n : ℕ} (p : Nat.Partition n) :
    (unpairedPartsList p).Pairwise (· ≥ ·) := (unpairedFinset p).pairwise_sort (· ≥ ·)

/-- Membership in `unpairedPartsList p` coincides with membership in `unpairedFinset p`. -/
@[simp, grind =] theorem mem_unpairedPartsList_iff {n : ℕ} {p : Nat.Partition n} {a : ℕ} :
    a ∈ unpairedPartsList p ↔ a ∈ unpairedFinset p := (unpairedFinset p).mem_sort (· ≥ ·)

/-- The unique partition of `0` has empty `unpairedPartsList`. -/
@[simp] theorem unpairedPartsList_zero (p : Nat.Partition 0) : unpairedPartsList p = [] := by
  simp [unpairedPartsList_def]

/-- `unpairedPartsList p = []` if and only if `unpairedFinset p = ∅`. -/
theorem unpairedPartsList_eq_nil_iff {n : ℕ} {p : Nat.Partition n} :
    unpairedPartsList p = [] ↔ unpairedFinset p = ∅ := by
  rw [← List.length_eq_zero_iff, unpairedPartsList_def, Finset.length_sort, Finset.card_eq_zero]

/-- Every element of `unpairedPartsList p` is strictly positive. -/
theorem pos_of_mem_unpairedPartsList {n : ℕ} {p : Nat.Partition n} {a : ℕ}
    (ha : a ∈ unpairedPartsList p) : 0 < a :=
  pos_of_mem_unpairedFinset (mem_unpairedPartsList_iff.mp ha)

/-- The head (with default `0`) of `unpairedPartsList p` equals `(unpairedFinset p).max.getD 0`. -/
theorem headD_unpairedPartsList {n : ℕ} (p : Nat.Partition n) :
    (unpairedPartsList p).headD 0 = (unpairedFinset p).max.getD 0 := by
  cases hlist : unpairedPartsList p with
  | nil => rw [unpairedPartsList_eq_nil_iff.mp hlist, Finset.max_empty]; rfl
  | cons a t =>
    have hne : (unpairedFinset p).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty, ne_eq, ← unpairedPartsList_eq_nil_iff, hlist]; simp
    have ha_mem : a ∈ unpairedFinset p := mem_unpairedPartsList_iff.mp (by simp [hlist])
    have hpw : (a :: t).Pairwise (· ≥ ·) := hlist ▸ pairwise_ge_unpairedPartsList p
    have ha_max : ∀ b ∈ unpairedFinset p, b ≤ a := fun b hb ↦ by
      rcases List.mem_cons.mp (hlist ▸ mem_unpairedPartsList_iff.mpr hb) with rfl | hbt
      · exact le_rfl
      · exact List.rel_of_pairwise_cons hpw hbt
    have hmax' : (unpairedFinset p).max' hne = a :=
      le_antisymm (Finset.max'_le _ _ _ ha_max) (Finset.le_max' _ _ ha_mem)
    rw [← Finset.coe_max' hne, hmax']; rfl

/-- When `unpairedFinset p` is nonempty, the head of `unpairedPartsList p` is its maximum. -/
theorem headD_unpairedPartsList_eq_max' {n : ℕ} {p : Nat.Partition n}
    (h : (unpairedFinset p).Nonempty) :
    (unpairedPartsList p).headD 0 = (unpairedFinset p).max' h := by
  rw [headD_unpairedPartsList, ← Finset.coe_max' h]; rfl

/-- Inserting `N` strictly larger than all elements of `unpairedFinset p` prepends `N` to
`unpairedPartsList p`. -/
theorem unpairedPartsList_eq_cons_of_insert {n m N : ℕ} {p : Nat.Partition n}
    {q : Nat.Partition m} (hN : ∀ u ∈ unpairedFinset p, u < N)
    (hq : unpairedFinset q = insert N (unpairedFinset p)) :
    unpairedPartsList q = N :: unpairedPartsList p := by
  rw [unpairedPartsList_def, hq,
    Finset.sort_insert (· ≥ ·) (fun b hb ↦ (hN b hb).le) fun hm ↦ (hN N hm).false]; rfl

/-- Alternating sum of a list of natural numbers: `altSumList [] = 0` and
`altSumList (a :: l) = a - altSumList l`. -/
def altSumList : List ℕ → ℕ
  | [] => 0
  | a :: l => a - altSumList l

/-- Definitional unfolding of `altSumList`. -/
theorem altSumList_def (l : List ℕ) :
    altSumList l = match l with | [] => 0 | a :: t => a - altSumList t := by cases l <;> rfl

/-- Base case of `altSumList`. -/
@[simp, grind =] theorem altSumList_nil : altSumList [] = 0 := rfl

/-- Recursive case of `altSumList`. -/
@[simp, grind =] theorem altSumList_cons (a : ℕ) (l : List ℕ) :
    altSumList (a :: l) = a - altSumList l := rfl

/-- `altSumList l` is bounded above by the head (with default `0`) of `l`. -/
theorem altSumList_le_headD (l : List ℕ) : altSumList l ≤ l.headD 0 := by cases l <;> simp

/-- If every element of `l` is at most `a`, then `altSumList l ≤ a`. -/
theorem altSumList_le_of_forall_le {a : ℕ} {l : List ℕ} (hle : ∀ x ∈ l, x ≤ a) :
    altSumList l ≤ a := by
  cases l with
  | nil => simp
  | cons b t => exact (altSumList_le_headD (b :: t)).trans (hle b (by simp))

/-- Under `∀ x ∈ l, x ≤ a`, natural subtraction in `altSumList (a :: l)` matches integer
subtraction `(a : ℤ) - (altSumList l : ℤ)`. -/
theorem altSumList_cons_of_forall_lt {a : ℕ} {l : List ℕ} (hle : ∀ x ∈ l, x ≤ a) :
    (altSumList (a :: l) : ℤ) = (a : ℤ) - (altSumList l : ℤ) := by
  rw [altSumList_cons, Nat.cast_sub (altSumList_le_of_forall_le hle)]

/-- A nonempty strictly decreasing list of positive integers has strictly positive `altSumList`. -/
theorem altSumList_pos_of_ne_nil {l : List ℕ} (hne : l ≠ [])
    (hpos : ∀ x ∈ l, 0 < x) (hgt : l.Pairwise (· > ·)) : 0 < altSumList l := by
  cases l with
  | nil => exact False.elim (hne rfl)
  | cons a t =>
    cases t with
    | nil => rw [altSumList_cons, altSumList_nil, Nat.sub_zero]; exact hpos a (by simp)
    | cons b s =>
      have := List.rel_of_pairwise_cons hgt (by simp : b ∈ b :: s)
      have hle : altSumList (b :: s) ≤ b := altSumList_le_headD (b :: s)
      rw [altSumList_cons]; omega

/-- For a strictly decreasing list of positive integers, `altSumList l = 0` iff `l = []`. -/
theorem altSumList_eq_zero_iff {l : List ℕ} (hpos : ∀ x ∈ l, 0 < x) (hgt : l.Pairwise (· > ·)) :
    altSumList l = 0 ↔ l = [] :=
  ⟨fun h ↦ by by_contra hne; exact (altSumList_pos_of_ne_nil hne hpos hgt).ne' h,
   fun h ↦ h ▸ altSumList_nil⟩

/-- For any weakly decreasing list `l : List ℕ`, `(altSumList l : ℤ)` equals the signed sum
`∑ i : Fin l.length, (-1 : ℤ) ^ i.1 * l[i]`. -/
theorem intCast_altSumList_eq_sum {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) :
    (altSumList l : ℤ) = ∑ i : Fin l.length, (-1 : ℤ) ^ i.1 * (l[i] : ℤ) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have hcons := List.pairwise_cons.mp hl
    rw [altSumList_cons_of_forall_lt hcons.1, ih hcons.2]
    simp only [List.length_cons, Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_mul,
      Fin.getElem_fin, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
    have hneg : ∑ i : Fin t.length, (-1 : ℤ) ^ (i.1 + 1) * (t[i.1] : ℤ) =
        -∑ i : Fin t.length, (-1 : ℤ) ^ i.1 * (t[i.1] : ℤ) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_succ']; ring
    rw [hneg]; ring

/-- `altSumList l` is at most `l.sum`. -/
theorem altSumList_le_sum (l : List ℕ) : altSumList l ≤ l.sum := by
  induction l with | nil => simp | cons a t ih => rw [altSumList_cons, List.sum_cons]; omega

/-- Parity of `altSumList l` agrees with parity of `l.sum` for weakly decreasing `l`. -/
theorem even_altSumList_iff_even_sum {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) :
    Even (altSumList l) ↔ Even l.sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have hcons := List.pairwise_cons.mp hl
    rw [altSumList_cons, List.sum_cons, Nat.even_sub (altSumList_le_of_forall_le hcons.1),
      Nat.even_add, ih hcons.2]

/-- The alternating sum `s(λ)` of the decreasing unpaired parts of `p : Nat.Partition n`. -/
def pairingS {n : ℕ} (p : Nat.Partition n) : ℕ := altSumList (unpairedPartsList p)

/-- Definitional unfolding of `pairingS`. -/
theorem pairingS_def {n : ℕ} (p : Nat.Partition n) :
    pairingS p = altSumList (unpairedPartsList p) := rfl

/-- The unique partition of `0` has `pairingS p = 0`. -/
@[simp] theorem pairingS_zero (p : Nat.Partition 0) : pairingS p = 0 := by simp [pairingS_def]

/-- `pairingS p = 0` if and only if `unpairedFinset p = ∅`. -/
theorem pairingS_eq_zero_iff {n : ℕ} {p : Nat.Partition n} :
    pairingS p = 0 ↔ unpairedFinset p = ∅ := by
  rw [pairingS_def, altSumList_eq_zero_iff (fun _ hx ↦ pos_of_mem_unpairedPartsList hx)
    (pairwise_gt_unpairedPartsList p), unpairedPartsList_eq_nil_iff]

/-- `0 < pairingS p` if and only if `unpairedFinset p` is nonempty. -/
theorem pairingS_pos_iff {n : ℕ} {p : Nat.Partition n} :
    0 < pairingS p ↔ (unpairedFinset p).Nonempty := by
  rw [Nat.pos_iff_ne_zero, ne_eq, pairingS_eq_zero_iff, Finset.nonempty_iff_ne_empty]

/-- When `unpairedFinset p` is nonempty, `pairingS p` is at most the largest unpaired part. -/
theorem pairingS_le_max_unpaired {n : ℕ} {p : Nat.Partition n} (h : (unpairedFinset p).Nonempty) :
    pairingS p ≤ (unpairedFinset p).max' h := by
  rw [pairingS_def, ← headD_unpairedPartsList_eq_max' h]; exact altSumList_le_headD _

/-- `pairingS p` is at most `(unpairedFinset p).max.getD 0`. -/
theorem pairingS_le_max_getD_unpaired {n : ℕ} (p : Nat.Partition n) :
    pairingS p ≤ (unpairedFinset p).max.getD 0 := by
  rw [pairingS_def, ← headD_unpairedPartsList]; exact altSumList_le_headD _

/-- `pairingS p` is at most the sum of the unpaired parts of `p`. -/
theorem pairingS_le_sum_unpaired {n : ℕ} (p : Nat.Partition n) :
    pairingS p ≤ ∑ u ∈ unpairedFinset p, u := by
  rw [pairingS_def]
  have hsum : (unpairedPartsList p).sum = ∑ u ∈ unpairedFinset p, u := by
    rw [← Multiset.sum_coe, unpairedPartsList_def, Finset.sort_eq,
      Finset.sum_eq_multiset_sum, Multiset.map_id']
  rw [← hsum]; exact altSumList_le_sum _

/-- `pairingS p` is at most `n`. -/
theorem pairingS_le {n : ℕ} (p : Nat.Partition n) : pairingS p ≤ n := by
  have := pairingS_le_sum_unpaired p; have := two_mul_pairedParts_sum_add_unpaired_sum p; omega

/-- Signed alternating-sum formula for `(pairingS p : ℤ)`. -/
theorem intCast_pairingS_eq_sum {n : ℕ} (p : Nat.Partition n) :
    (pairingS p : ℤ) =
      ∑ i : Fin (unpairedPartsList p).length, (-1 : ℤ) ^ i.1 * ((unpairedPartsList p)[i] : ℤ) :=
  intCast_altSumList_eq_sum (pairwise_ge_unpairedPartsList p)

/-- If `unpairedFinset q = insert N (unpairedFinset p)` with `N` strictly larger than all elements
of `unpairedFinset p`, then `pairingS q = N - pairingS p`. -/
theorem pairingS_eq_sub_of_unpairedFinset_insert {n m N : ℕ} {p : Nat.Partition n}
    {q : Nat.Partition m} (hN : ∀ u ∈ unpairedFinset p, u < N)
    (hq : unpairedFinset q = insert N (unpairedFinset p)) : pairingS q = N - pairingS p := by
  rw [pairingS_def, pairingS_def, unpairedPartsList_eq_cons_of_insert hN hq, altSumList_cons]

/-- Adding one copy of a part `N` strictly larger than all elements of `unpairedFinset p`
changes `pairingS` from `s` to `N - s`. -/
theorem pairingS_insert_largest {n m N : ℕ} {p : Nat.Partition n} {q : Nat.Partition m}
    (hq : q.parts = N ::ₘ p.parts) (hN : ∀ u ∈ unpairedFinset p, u < N) :
    pairingS q = N - pairingS p := by
  have hins : unpairedFinset q = insert N (unpairedFinset p) := by
    ext a; rw [Finset.mem_insert, mem_unpairedFinset_iff, mem_unpairedFinset_iff, hq]
    by_cases ha : a = N
    · subst ha
      have hnot : ¬ Odd (p.parts.count a) := fun h ↦ (hN a (mem_unpairedFinset_iff.mpr h)).false
      rw [Multiset.count_cons_self, Nat.odd_add_one]; simp [hnot]
    · rw [Multiset.count_cons_of_ne ha]; simp [ha]
  exact pairingS_eq_sub_of_unpairedFinset_insert hN hins

/-- Adding an even number of copies of a part `N` not in `p` preserves `pairingS`. -/
theorem pairingS_insert_even_copies {n m k N : ℕ} {p : Nat.Partition n} {q : Nat.Partition m}
    (hq : q.parts = Multiset.replicate (2 * k) N + p.parts) (hN : N ∉ p.parts) :
    pairingS q = pairingS p := by
  have heq : unpairedFinset q = unpairedFinset p := by
    ext a; rw [mem_unpairedFinset_iff, mem_unpairedFinset_iff, hq, Multiset.count_add,
      Multiset.count_replicate]
    split_ifs with h
    · subst h; simp [hN, Nat.odd_iff]
    · simp
  rw [pairingS_def, pairingS_def, unpairedPartsList_def, unpairedPartsList_def, heq]

/-- Adding an odd number of copies of `N` strictly larger than all parts of `p` changes `pairingS`
from `s` to `N - s`. -/
theorem pairingS_insert_odd_copies {n m k N : ℕ} {p : Nat.Partition n} {q : Nat.Partition m}
    (hq : q.parts = Multiset.replicate (2 * k + 1) N + p.parts) (hN : ∀ a ∈ p.parts, a < N) :
    pairingS q = N - pairingS p := by
  have hNp : N ∉ p.parts := fun h ↦ (hN N h).false
  have hNu : ∀ u ∈ unpairedFinset p, u < N := fun u hu ↦
    hN u (mem_parts_of_mem_unpairedFinset hu)
  have hins : unpairedFinset q = insert N (unpairedFinset p) := by
    ext a; rw [Finset.mem_insert, mem_unpairedFinset_iff, mem_unpairedFinset_iff, hq,
      Multiset.count_add, Multiset.count_replicate]
    split_ifs with h
    · subst h; simp [hNp, Nat.odd_iff]
    · simp [Ne.symm h]
  exact pairingS_eq_sub_of_unpairedFinset_insert hNu hins

/-- `pairingS` of `(pairingDecompEquiv n).symm x` equals `pairingS x.2.2.1`. -/
@[simp] theorem pairingS_pairingDecompEquiv_symm {n : ℕ}
    (x : Σ m : {m : ℕ // 2 * m ≤ n},
      Nat.Partition m ×
        {δ : Nat.Partition (n - 2 * m) // δ ∈ Nat.Partition.distincts (n - 2 * m)}) :
    pairingS ((pairingDecompEquiv n).symm x) = pairingS x.2.2.1 := by
  have heq : unpairedFinset ((pairingDecompEquiv n).symm x) = unpairedFinset x.2.2.1 := by
    rw [unpairedFinset_pairingDecompEquiv_symm, unpairedFinset_distincts x.2.2.2]
  rw [pairingS_def, pairingS_def, unpairedPartsList_def, unpairedPartsList_def, heq]

/-- Under `pairingDecompEquiv`, `pairingS p` equals `pairingS (pairingDecompEquiv n p).2.2.1`. -/
theorem pairingS_eq_decomp {n : ℕ} (p : Nat.Partition n) :
    pairingS p = pairingS (pairingDecompEquiv n p).2.2.1 := by
  conv_lhs => rw [← (pairingDecompEquiv n).symm_apply_apply p]
  exact pairingS_pairingDecompEquiv_symm _

/-! ### Pairing Index, Pairing Width, Rank, and Auxiliary Counts -/

/-- The pairing index `T(λ) = r(λ) + s(λ)` of `p : Nat.Partition n`. -/
def pairingIndex {n : ℕ} (p : Nat.Partition n) : ℕ := pairingR p + pairingS p

/-- Definitional unfolding of `pairingIndex`. -/
theorem pairingIndex_def {n : ℕ} (p : Nat.Partition n) :
    pairingIndex p = pairingR p + pairingS p := rfl

/-- The unique partition of `0` has `pairingIndex p = 0`. -/
@[simp] theorem pairingIndex_zero (p : Nat.Partition 0) : pairingIndex p = 0 := by
  simp [pairingIndex_def]

/-- `pairingIndex p = 0` if and only if `n = 0`. -/
theorem pairingIndex_eq_zero_iff {n : ℕ} {p : Nat.Partition n} : pairingIndex p = 0 ↔ n = 0 := by
  rw [pairingIndex_def, Nat.add_eq_zero_iff, pairingR_eq_zero_iff, pairingS_eq_zero_iff]
  constructor
  · rintro ⟨hR, hS⟩
    rw [Nat.Partition.distincts, Finset.mem_filter, Multiset.nodup_iff_count_le_one] at hR
    have hparts0 : p.parts = 0 := by
      ext a
      have hcnt := congrArg (Multiset.count a) (parts_eq_two_nsmul_pairedParts_add_unpaired p)
      rw [hS, Finset.empty_val, Multiset.count_add, Multiset.count_nsmul, Multiset.count_zero,
        add_zero] at hcnt
      have := hR.2 a; have : p.parts.count a = 0 := by omega
      simp [this]
    rw [← p.parts_sum, hparts0, Multiset.sum_zero]
  · rintro rfl
    exact ⟨by rw [Nat.Partition.distincts, Finset.mem_filter]; exact ⟨Finset.mem_univ _, by simp⟩,
      by simp⟩

/-- Every partition of a positive integer `n` has positive pairing index. -/
theorem pairingIndex_pos {n : ℕ} (hn : 0 < n) (p : Nat.Partition n) : 0 < pairingIndex p :=
  Nat.pos_of_ne_zero (mt pairingIndex_eq_zero_iff.mp hn.ne')

/-- `pairingIndex p` is at most `n`. -/
theorem pairingIndex_le {n : ℕ} (p : Nat.Partition n) : pairingIndex p ≤ n := by
  have hR : pairingR p ≤ (pairedParts p).sum := by
    rcases Nat.eq_zero_or_pos (pairingR p) with h0 | hpos
    · omega
    · exact Multiset.le_sum_of_mem (mem_pairedParts_iff.mpr (two_le_count_pairingR hpos))
  have := pairingS_le_sum_unpaired p; have := two_mul_pairedParts_sum_add_unpaired_sum p
  rw [pairingIndex_def]; omega

/-- Under `pairingDecompEquiv`, `pairingIndex` equals `x.2.1.largestPart + pairingS x.2.2.1`. -/
@[simp] theorem pairingIndex_pairingDecompEquiv_symm {n : ℕ}
    (x : Σ m : {m : ℕ // 2 * m ≤ n},
      Nat.Partition m ×
        {δ : Nat.Partition (n - 2 * m) // δ ∈ Nat.Partition.distincts (n - 2 * m)}) :
    pairingIndex ((pairingDecompEquiv n).symm x) = x.2.1.largestPart + pairingS x.2.2.1 := by
  rw [pairingIndex_def, pairingR_pairingDecompEquiv_symm, pairingS_pairingDecompEquiv_symm]

/-- The pair span of `p : Nat.Partition n`: `2 * (pairedParts p).card`. -/
def pairSpan {n : ℕ} (p : Nat.Partition n) : ℕ := 2 * (pairedParts p).card

/-- Definitional unfolding of `pairSpan`. -/
theorem pairSpan_def {n : ℕ} (p : Nat.Partition n) : pairSpan p = 2 * (pairedParts p).card := rfl

/-- Sum formula for `pairSpan p` over distinct parts of `p`. -/
theorem pairSpan_eq_sum {n : ℕ} (p : Nat.Partition n) :
    pairSpan p = ∑ a ∈ p.parts.toFinset, 2 * (p.parts.count a / 2) := by
  rw [pairSpan_def, pairedParts_def]
  induction p.parts.toFinset using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Multiset.card_add, mul_add, ih, Multiset.card_replicate,
      Finset.sum_insert ha]

/-- The unique partition of `0` has `pairSpan p = 0`. -/
@[simp] theorem pairSpan_zero (p : Nat.Partition 0) : pairSpan p = 0 := by simp [pairSpan_def]

/-- `pairSpan p` is always even. -/
theorem even_pairSpan {n : ℕ} (p : Nat.Partition n) : Even (pairSpan p) :=
  ⟨(pairedParts p).card, by rw [pairSpan_def, two_mul]⟩

/-- `pairSpan p + (unpairedFinset p).card = p.parts.card`. -/
theorem pairSpan_add_card_unpairedFinset {n : ℕ} (p : Nat.Partition n) :
    pairSpan p + (unpairedFinset p).card = p.parts.card := by
  have h := congrArg Multiset.card (parts_eq_two_nsmul_pairedParts_add_unpaired p)
  rw [Multiset.card_add, Multiset.card_nsmul] at h; rw [pairSpan_def]; exact h.symm

/-- `pairSpan p` is at most `n`. -/
theorem pairSpan_le {n : ℕ} (p : Nat.Partition n) : pairSpan p ≤ n := by
  have := (pairedParts p).card_nsmul_le_sum (a := 1) fun _ hx ↦ pos_of_mem_pairedParts hx
  have := two_mul_pairedParts_sum_le p; rw [pairSpan_def]; simp_all; omega

/-- Under `pairingDecompEquiv`, `pairSpan` equals `2 * x.2.1.parts.card`. -/
@[simp] theorem pairSpan_pairingDecompEquiv_symm {n : ℕ}
    (x : Σ m : {m : ℕ // 2 * m ≤ n},
      Nat.Partition m ×
        {δ : Nat.Partition (n - 2 * m) // δ ∈ Nat.Partition.distincts (n - 2 * m)}) :
    pairSpan ((pairingDecompEquiv n).symm x) = 2 * x.2.1.parts.card := by
  rw [pairSpan_def, pairedParts_pairingDecompEquiv_symm]

/-- The residual span of `p : Nat.Partition n`: `2 * (u₁ - s(λ)) + 1` when `p` has a nonempty
unpaired part set with maximum `u₁`, and `0` otherwise. -/
def residualSpan {n : ℕ} (p : Nat.Partition n) : ℕ :=
  if h : (unpairedFinset p).Nonempty then 2 * ((unpairedFinset p).max' h - pairingS p) + 1 else 0

/-- Definitional unfolding of `residualSpan`. -/
theorem residualSpan_def {n : ℕ} (p : Nat.Partition n) :
    residualSpan p =
      if h : (unpairedFinset p).Nonempty then
        2 * ((unpairedFinset p).max' h - pairingS p) + 1
      else 0 := rfl

/-- Evaluation of `residualSpan p` when `unpairedFinset p` is nonempty. -/
theorem residualSpan_of_nonempty {n : ℕ} {p : Nat.Partition n} (h : (unpairedFinset p).Nonempty) :
    residualSpan p = 2 * ((unpairedFinset p).max' h - pairingS p) + 1 := dite_eq_left h

/-- Evaluation of `residualSpan p` when `unpairedFinset p = ∅`. -/
theorem residualSpan_of_empty {n : ℕ} {p : Nat.Partition n} (h : unpairedFinset p = ∅) :
    residualSpan p = 0 := by
  rw [residualSpan_def, dite_eq_right]; exact fun hne ↦ hne.ne_empty h

/-- The unique partition of `0` has `residualSpan p = 0`. -/
@[simp] theorem residualSpan_zero (p : Nat.Partition 0) : residualSpan p = 0 :=
  residualSpan_of_empty (unpairedFinset_zero p)

/-- When `unpairedPartsList p = u :: t`, `residualSpan p = 2 * altSumList t + 1`. -/
theorem residualSpan_eq_two_mul_altSum_tail {n : ℕ} {p : Nat.Partition n} {u : ℕ}
    {t : List ℕ} (hl : unpairedPartsList p = u :: t) :
    residualSpan p = 2 * altSumList t + 1 := by
  have hne : (unpairedFinset p).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, ne_eq, ← unpairedPartsList_eq_nil_iff, hl]; simp
  have hmax : (unpairedFinset p).max' hne = u := by
    rw [← headD_unpairedPartsList_eq_max' hne, hl]; rfl
  have hs : pairingS p = u - altSumList t := by rw [pairingS_def, hl, altSumList_cons]
  have hle : altSumList t ≤ u :=
    altSumList_le_of_forall_le (List.pairwise_cons.mp (hl ▸ pairwise_ge_unpairedPartsList p)).1
  rw [residualSpan_of_nonempty hne, hmax, hs]; omega

/-- For `0 < B`, `residualSpan p ≤ B` holds iff `max' - pairingS p ≤ (B - 1) / 2` whenever
`unpairedFinset p` is nonempty. -/
theorem residualSpan_le_iff {n B : ℕ} (hB : 0 < B) (p : Nat.Partition n) :
    residualSpan p ≤ B ↔
      ∀ h : (unpairedFinset p).Nonempty, (unpairedFinset p).max' h - pairingS p ≤ (B - 1) / 2 := by
  by_cases hne : (unpairedFinset p).Nonempty
  · rw [residualSpan_of_nonempty hne]
    exact ⟨fun hle _ ↦ by omega, fun h ↦ by have := h hne; omega⟩
  · rw [residualSpan_of_empty (Finset.not_nonempty_iff_eq_empty.mp hne)]
    exact iff_of_true (Nat.zero_le _) fun h ↦ False.elim (hne h)

/-- `residualSpan p ≤ 0` holds iff `unpairedFinset p = ∅`. -/
theorem residualSpan_le_zero_iff {n : ℕ} (p : Nat.Partition n) :
    residualSpan p ≤ 0 ↔ unpairedFinset p = ∅ := by
  by_cases hne : (unpairedFinset p).Nonempty
  · rw [residualSpan_of_nonempty hne]; simp [hne.ne_empty]
  · have he := Finset.not_nonempty_iff_eq_empty.mp hne; simp [residualSpan_of_empty he, he]

/-- `residualSpan p` is at most `n`. -/
theorem residualSpan_le {n : ℕ} (p : Nat.Partition n) : residualSpan p ≤ n := by
  cases hl : unpairedPartsList p with
  | nil => rw [residualSpan_of_empty (unpairedPartsList_eq_nil_iff.mp hl)]; exact Nat.zero_le _
  | cons u t =>
    rw [residualSpan_eq_two_mul_altSum_tail hl]
    have hsum : (u :: t).sum = ∑ a ∈ unpairedFinset p, a := by
      rw [← hl, ← Multiset.sum_coe, unpairedPartsList_def, Finset.sort_eq,
        Finset.sum_eq_multiset_sum, Multiset.map_id']
    have htot := two_mul_pairedParts_sum_add_unpaired_sum p
    cases t with
    | nil =>
      have hupos : 0 < u := pos_of_mem_unpairedPartsList (by rw [hl]; simp)
      rw [List.sum_singleton] at hsum; simp; omega
    | cons v s =>
      have := List.rel_of_pairwise_cons (hl ▸ pairwise_gt_unpairedPartsList p)
        (by simp : v ∈ v :: s)
      have halt : altSumList (v :: s) ≤ v := altSumList_le_headD (v :: s)
      rw [List.sum_cons, List.sum_cons] at hsum; omega

/-- Under `pairingDecompEquiv`, `residualSpan` equals `residualSpan x.2.2.1`. -/
@[simp] theorem residualSpan_pairingDecompEquiv_symm {n : ℕ}
    (x : Σ m : {m : ℕ // 2 * m ≤ n},
      Nat.Partition m ×
        {δ : Nat.Partition (n - 2 * m) // δ ∈ Nat.Partition.distincts (n - 2 * m)}) :
    residualSpan ((pairingDecompEquiv n).symm x) = residualSpan x.2.2.1 := by
  have heq : unpairedFinset ((pairingDecompEquiv n).symm x) = unpairedFinset x.2.2.1 := by
    rw [unpairedFinset_pairingDecompEquiv_symm, unpairedFinset_distincts x.2.2.2]
  rw [residualSpan_def, residualSpan_def]; simp_rw [heq, pairingS_pairingDecompEquiv_symm]

/-- The pairing width `W(λ)` of `p : Nat.Partition n`: `max (pairSpan p) (residualSpan p)`. -/
def pairingWidth {n : ℕ} (p : Nat.Partition n) : ℕ := max (pairSpan p) (residualSpan p)

/-- Definitional unfolding of `pairingWidth`. -/
theorem pairingWidth_def {n : ℕ} (p : Nat.Partition n) :
    pairingWidth p = max (pairSpan p) (residualSpan p) := rfl

/-- The unique partition of `0` has `pairingWidth p = 0`. -/
@[simp] theorem pairingWidth_zero (p : Nat.Partition 0) : pairingWidth p = 0 := by
  simp [pairingWidth_def]

/-- `pairingWidth p = 0` if and only if `n = 0`. -/
theorem pairingWidth_eq_zero_iff {n : ℕ} {p : Nat.Partition n} : pairingWidth p = 0 ↔ n = 0 := by
  have hmax : max (pairSpan p) (residualSpan p) = 0 ↔ pairSpan p = 0 ∧ residualSpan p = 0 := by
    omega
  rw [pairingWidth_def, hmax, pairSpan_def, Nat.mul_eq_zero, or_iff_right (by decide),
    Multiset.card_eq_zero, ← Nat.le_zero, residualSpan_le_zero_iff]
  constructor
  · rintro ⟨hP, hU⟩
    have htot := two_mul_pairedParts_sum_add_unpaired_sum p
    rw [hP, hU, Multiset.sum_zero, Finset.sum_empty] at htot; exact htot.symm
  · rintro rfl; exact ⟨by simp, by simp⟩

/-- `pairSpan p ≤ pairingWidth p`. -/
theorem pairSpan_le_pairingWidth {n : ℕ} (p : Nat.Partition n) : pairSpan p ≤ pairingWidth p :=
  le_max_left _ _

/-- `residualSpan p ≤ pairingWidth p`. -/
theorem residualSpan_le_pairingWidth {n : ℕ} (p : Nat.Partition n) :
    residualSpan p ≤ pairingWidth p := le_max_right _ _

/-- For `0 < B`, `pairingWidth p ≤ B` decomposes into independent bounds on paired length and
residual unpaired span. -/
theorem pairingWidth_le_iff {n B : ℕ} (hB : 0 < B) (p : Nat.Partition n) :
    pairingWidth p ≤ B ↔
      (pairedParts p).card ≤ B / 2 ∧
        ∀ h : (unpairedFinset p).Nonempty,
          (unpairedFinset p).max' h - pairingS p ≤ (B - 1) / 2 := by
  rw [pairingWidth_def, max_le_iff, pairSpan_def, residualSpan_le_iff hB]
  have hdiv : 2 * (pairedParts p).card ≤ B ↔ (pairedParts p).card ≤ B / 2 := by omega
  rw [hdiv]

/-- `pairingWidth p` is at most `n`. -/
theorem pairingWidth_le {n : ℕ} (p : Nat.Partition n) : pairingWidth p ≤ n :=
  max_le (pairSpan_le p) (residualSpan_le p)

/-- Under `pairingDecompEquiv`, `pairingWidth` equals
`max (2 * x.2.1.parts.card) (residualSpan x.2.2.1)`. -/
@[simp] theorem pairingWidth_pairingDecompEquiv_symm {n : ℕ}
    (x : Σ m : {m : ℕ // 2 * m ≤ n},
      Nat.Partition m ×
        {δ : Nat.Partition (n - 2 * m) // δ ∈ Nat.Partition.distincts (n - 2 * m)}) :
    pairingWidth ((pairingDecompEquiv n).symm x) =
      max (2 * x.2.1.parts.card) (residualSpan x.2.2.1) := by
  rw [pairingWidth_def, pairSpan_pairingDecompEquiv_symm, residualSpan_pairingDecompEquiv_symm]

/-- The number `N_{a,b}(n)` of partitions of `n` having pairing index `a` and pairing width `b`. -/
def pairingCountN (a b n : ℕ) : ℕ :=
  #{p : Nat.Partition n | pairingIndex p = a ∧ pairingWidth p = b}

/-- Definitional unfolding of `pairingCountN`. -/
theorem pairingCountN_def (a b n : ℕ) :
    pairingCountN a b n = #{p : Nat.Partition n | pairingIndex p = a ∧ pairingWidth p = b} := rfl

/-- `pairingCountN 0 b n` is `1` when `n = 0 ∧ b = 0`, and `0` otherwise. -/
theorem pairingCountN_zero_left (b n : ℕ) :
    pairingCountN 0 b n = if n = 0 ∧ b = 0 then 1 else 0 := by
  rw [pairingCountN_def]
  by_cases hn : n = 0
  · subst hn; by_cases hb : b = 0 <;> simp [hb, eq_comm]
  · simp only [hn, false_and, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ h; exact hn (pairingIndex_eq_zero_iff.mp h.1)

/-- `pairingCountN a 0 n` is `1` when `n = 0 ∧ a = 0`, and `0` otherwise. -/
theorem pairingCountN_zero_right (a n : ℕ) :
    pairingCountN a 0 n = if n = 0 ∧ a = 0 then 1 else 0 := by
  rw [pairingCountN_def]
  by_cases hn : n = 0
  · subst hn; by_cases ha : a = 0 <;> simp [ha, eq_comm]
  · simp only [hn, false_and, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ h; exact hn (pairingWidth_eq_zero_iff.mp h.2)

/-- `pairingCountN a b 0` is `1` when `a = 0 ∧ b = 0`, and `0` otherwise. -/
theorem pairingCountN_zero_n (a b : ℕ) :
    pairingCountN a b 0 = if a = 0 ∧ b = 0 then 1 else 0 := by
  rw [pairingCountN_def]; split_ifs with h
  · simp [h.1, h.2]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ hp; simp only [pairingIndex_zero, pairingWidth_zero] at hp
    exact h ⟨hp.1.symm, hp.2.symm⟩

/-- `pairingCountN a b n = 0` whenever `n < a`. -/
theorem pairingCountN_eq_zero_of_lt_index {a b n : ℕ} (h : n < a) : pairingCountN a b n = 0 := by
  rw [pairingCountN_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ hp; have := pairingIndex_le p; omega

/-- `pairingCountN a b n = 0` whenever `n < b`. -/
theorem pairingCountN_eq_zero_of_lt_width {a b n : ℕ} (h : n < b) : pairingCountN a b n = 0 := by
  rw [pairingCountN_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ hp; have := pairingWidth_le p; omega

/-- The number `e(μ)` of even parts of a partition `μ`, counted with multiplicity. -/
def evenPartCount {n : ℕ} (p : Nat.Partition n) : ℕ := (p.parts.filter Even).card

/-- Definitional unfolding of `evenPartCount`. -/
theorem evenPartCount_def {n : ℕ} (p : Nat.Partition n) :
    evenPartCount p = (p.parts.filter Even).card := rfl

/-- The unique partition of `0` has `evenPartCount p = 0`. -/
@[simp] theorem evenPartCount_zero (p : Nat.Partition 0) : evenPartCount p = 0 := by
  simp [evenPartCount_def]

/-- The number `o(μ)` of odd parts of a partition `μ`, counted with multiplicity. -/
def oddPartCount {n : ℕ} (p : Nat.Partition n) : ℕ := (p.parts.filter Odd).card

/-- Definitional unfolding of `oddPartCount`. -/
theorem oddPartCount_def {n : ℕ} (p : Nat.Partition n) :
    oddPartCount p = (p.parts.filter Odd).card := rfl

/-- The unique partition of `0` has `oddPartCount p = 0`. -/
@[simp] theorem oddPartCount_zero (p : Nat.Partition 0) : oddPartCount p = 0 := by
  simp [oddPartCount_def]

/-- Total parts split into even and odd parts. -/
theorem evenPartCount_add_oddPartCount {n : ℕ} (p : Nat.Partition n) :
    evenPartCount p + oddPartCount p = p.parts.card := by
  rw [evenPartCount_def, oddPartCount_def]
  have hflt : p.parts.filter Odd = p.parts.filter fun a ↦ ¬ Even a :=
    Multiset.filter_congr fun a _ ↦ by simp [Nat.not_even_iff_odd]
  rw [hflt, ← Multiset.card_add, Multiset.filter_add_not]

/-- The number `c₁(λ)` of unpaired parts of `p : Nat.Partition n` congruent to `1` modulo `4`. -/
def unpairedMod4Count1 {n : ℕ} (p : Nat.Partition n) : ℕ := #{u ∈ unpairedFinset p | u % 4 = 1}

/-- Definitional unfolding of `unpairedMod4Count1`. -/
theorem unpairedMod4Count1_def {n : ℕ} (p : Nat.Partition n) :
    unpairedMod4Count1 p = #{u ∈ unpairedFinset p | u % 4 = 1} := rfl

/-- The unique partition of `0` has `unpairedMod4Count1 p = 0`. -/
@[simp] theorem unpairedMod4Count1_zero (p : Nat.Partition 0) : unpairedMod4Count1 p = 0 := by
  simp [unpairedMod4Count1_def]

/-- The number `c₃(λ)` of unpaired parts of `p : Nat.Partition n` congruent to `3` modulo `4`. -/
def unpairedMod4Count3 {n : ℕ} (p : Nat.Partition n) : ℕ := #{u ∈ unpairedFinset p | u % 4 = 3}

/-- Definitional unfolding of `unpairedMod4Count3`. -/
theorem unpairedMod4Count3_def {n : ℕ} (p : Nat.Partition n) :
    unpairedMod4Count3 p = #{u ∈ unpairedFinset p | u % 4 = 3} := rfl

/-- The unique partition of `0` has `unpairedMod4Count3 p = 0`. -/
@[simp] theorem unpairedMod4Count3_zero (p : Nat.Partition 0) : unpairedMod4Count3 p = 0 := by
  simp [unpairedMod4Count3_def]

/-- The unpaired modulo-4 excess `δ(λ) = c₁(λ) - c₃(λ)` of `p : Nat.Partition n`. -/
def unpairedMod4Diff {n : ℕ} (p : Nat.Partition n) : ℤ :=
  (unpairedMod4Count1 p : ℤ) - (unpairedMod4Count3 p : ℤ)

/-- Definitional unfolding of `unpairedMod4Diff`. -/
theorem unpairedMod4Diff_def {n : ℕ} (p : Nat.Partition n) :
    unpairedMod4Diff p = (unpairedMod4Count1 p : ℤ) - (unpairedMod4Count3 p : ℤ) := rfl

/-- The unique partition of `0` has `unpairedMod4Diff p = 0`. -/
@[simp] theorem unpairedMod4Diff_zero (p : Nat.Partition 0) : unpairedMod4Diff p = 0 := by
  simp [unpairedMod4Diff_def]

/-- Sum expression for `unpairedMod4Diff p` over `unpairedFinset p`. -/
theorem unpairedMod4Diff_eq_sum {n : ℕ} (p : Nat.Partition n) :
    unpairedMod4Diff p =
      ∑ u ∈ unpairedFinset p,
        if u % 4 = 1 then (1 : ℤ) else if u % 4 = 3 then -1 else 0 := by
  rw [unpairedMod4Diff_def, unpairedMod4Count1_def, unpairedMod4Count3_def, Finset.card_filter,
    Finset.card_filter, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun u _ ↦ by split_ifs <;> omega

/-- The pairing rank `ρ(λ) = r(λ) - s(λ)` of `p : Nat.Partition n`. -/
def pairingRank {n : ℕ} (p : Nat.Partition n) : ℤ := (pairingR p : ℤ) - (pairingS p : ℤ)

/-- Definitional unfolding of `pairingRank`. -/
theorem pairingRank_def {n : ℕ} (p : Nat.Partition n) :
    pairingRank p = (pairingR p : ℤ) - (pairingS p : ℤ) := rfl

/-- The unique partition of `0` has `pairingRank p = 0`. -/
@[simp] theorem pairingRank_zero (p : Nat.Partition 0) : pairingRank p = 0 := by
  simp [pairingRank_def]

/-- `pairingRank p` is even if and only if `pairingIndex p` is even. -/
theorem even_pairingRank_iff_even_pairingIndex {n : ℕ} (p : Nat.Partition n) :
    Even (pairingRank p) ↔ Even (pairingIndex p) := by
  rw [pairingRank_def, pairingIndex_def, Int.even_sub, Int.even_natCast, Int.even_natCast,
    Nat.even_add]

/-- `pairingRank p` is odd if and only if `pairingIndex p` is odd. -/
theorem odd_pairingRank_iff_odd_pairingIndex {n : ℕ} (p : Nat.Partition n) :
    Odd (pairingRank p) ↔ Odd (pairingIndex p) := by
  rw [← Int.not_even_iff_odd, ← Nat.not_even_iff_odd, even_pairingRank_iff_even_pairingIndex]

/-- `(-1 : ℤ) ^ pairingIndex p` equals `if Even (pairingRank p) then 1 else -1`. -/
theorem neg_one_pow_pairingIndex_eq_ite {n : ℕ} (p : Nat.Partition n) :
    (-1 : ℤ) ^ pairingIndex p = if Even (pairingRank p) then 1 else -1 := by
  rw [neg_one_pow_eq_ite]; simp only [even_pairingRank_iff_even_pairingIndex]

/-- The number `E(n)` of partitions of `n` having even pairing rank. -/
def evenPairingRankCount (n : ℕ) : ℕ := #{p : Nat.Partition n | Even (pairingRank p)}

/-- Definitional unfolding of `evenPairingRankCount`. -/
theorem evenPairingRankCount_def (n : ℕ) :
    evenPairingRankCount n = #{p : Nat.Partition n | Even (pairingRank p)} := rfl

/-- `evenPairingRankCount 0 = 1`. -/
@[simp] theorem evenPairingRankCount_zero : evenPairingRankCount 0 = 1 := by
  simp [evenPairingRankCount_def]

/-- The number `O(n)` of partitions of `n` having odd pairing rank. -/
def oddPairingRankCount (n : ℕ) : ℕ := #{p : Nat.Partition n | Odd (pairingRank p)}

/-- Definitional unfolding of `oddPairingRankCount`. -/
theorem oddPairingRankCount_def (n : ℕ) :
    oddPairingRankCount n = #{p : Nat.Partition n | Odd (pairingRank p)} := rfl

/-- `oddPairingRankCount 0 = 0`. -/
@[simp] theorem oddPairingRankCount_zero : oddPairingRankCount 0 = 0 := by
  simp [oddPairingRankCount_def]

/-- Total partition count `p(n)` splits as `E(n) + O(n)`. -/
theorem evenPairingRankCount_add_oddPairingRankCount (n : ℕ) :
    evenPairingRankCount n + oddPairingRankCount n = Fintype.card (Nat.Partition n) := by
  rw [evenPairingRankCount_def, oddPairingRankCount_def, ← Finset.card_union_of_disjoint
    (Finset.disjoint_left.mpr fun p h1 h2 ↦
      (Int.not_even_iff_odd.mpr (Finset.mem_filter.mp h2).2) (Finset.mem_filter.mp h1).2)]
  have hunion : (Finset.univ.filter fun p : Nat.Partition n ↦ Even (pairingRank p)) ∪
      (Finset.univ.filter fun p : Nat.Partition n ↦ Odd (pairingRank p)) = Finset.univ := by
    ext p; simp [Int.even_or_odd]
  rw [hunion, Finset.card_univ]

/-- Signed difference `E(n) - O(n)` expressed as `∑ p : Nat.Partition n, (-1) ^ pairingIndex p`. -/
theorem evenPairingRankCount_sub_oddPairingRankCount_eq_sum (n : ℕ) :
    (evenPairingRankCount n : ℤ) - (oddPairingRankCount n : ℤ) =
      ∑ p : Nat.Partition n, (-1 : ℤ) ^ pairingIndex p := by
  rw [evenPairingRankCount_def, oddPairingRankCount_def, Finset.card_filter, Finset.card_filter,
    Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [neg_one_pow_pairingIndex_eq_ite]
  by_cases hp : Even (pairingRank p)
  · simp [hp, Int.not_odd_iff_even.mpr hp]
  · simp [hp, Int.not_even_iff_odd.mp hp]

/-- The number `\mathrm{sc}(n)` of self-conjugate partitions of `n`. -/
def selfConjugateCount (n : ℕ) : ℕ := #{p : Nat.Partition n | p.IsSelfConjugate}

/-- Definitional unfolding of `selfConjugateCount`. -/
theorem selfConjugateCount_def (n : ℕ) :
    selfConjugateCount n = #{p : Nat.Partition n | p.IsSelfConjugate} := rfl

/-- `selfConjugateCount 0 = 1`. -/
@[simp] theorem selfConjugateCount_zero : selfConjugateCount 0 = 1 := by
  rw [selfConjugateCount_def]
  have h : (Finset.univ.filter fun p : Nat.Partition 0 ↦ p.IsSelfConjugate) = Finset.univ := by
    ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact Nat.Partition.isSelfConjugate_zero p
  rw [h, Finset.card_univ, Fintype.card_unique]

/-- `selfConjugateCount 1 = 1`. -/
@[simp] theorem selfConjugateCount_one : selfConjugateCount 1 = 1 := by
  rw [selfConjugateCount_def]
  have h : (Finset.univ.filter fun p : Nat.Partition 1 ↦ p.IsSelfConjugate) = Finset.univ := by
    ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact Nat.Partition.isSelfConjugate_one p
  rw [h, Finset.card_univ, Fintype.card_unique]

/-! ### Finite Pairing Generating Functions -/

/-- The finite bivariate pairing generating function
`P_N(y, z, q) = ∑_{λ : λ₁ ≤ N} y ^ r(λ) * z ^ s(λ) * q ^ |λ|` in `R⟦X⟧`. -/
noncomputable def finitePairingGF {R : Type*} [CommRing R] (N : ℕ) (y z : R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ ∑ p ∈ Nat.Partition.restricted n (· ≤ N), y ^ pairingR p * z ^ pairingS p

/-- Definitional unfolding of `finitePairingGF`. -/
theorem finitePairingGF_def {R : Type*} [CommRing R] (N : ℕ) (y z : R) :
    finitePairingGF N y z = PowerSeries.mk fun n ↦
      ∑ p ∈ Nat.Partition.restricted n (· ≤ N), y ^ pairingR p * z ^ pairingS p := rfl

/-- Coefficient extraction for `finitePairingGF`. -/
@[simp, grind =] theorem coeff_finitePairingGF {R : Type*} [CommRing R] (N : ℕ) (y z : R)
    (n : ℕ) : (finitePairingGF N y z).coeff n =
      ∑ p ∈ Nat.Partition.restricted n (· ≤ N), y ^ pairingR p * z ^ pairingS p :=
  PowerSeries.coeff_mk n _

private theorem restricted_succ_le_zero (m : ℕ) :
    Nat.Partition.restricted (m + 1) (· ≤ 0) = ∅ := by
  rw [Nat.Partition.restricted, Finset.filter_eq_empty_iff]; intro p _ hle
  have hne : p.parts ≠ 0 := fun h0 ↦ by
    have := p.parts_sum; rw [h0, Multiset.sum_zero] at this; omega
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
  have := p.parts_pos ha; have := hle a ha; omega

/-- At `N = 0`, only the empty partition of `0` contributes, so `finitePairingGF 0 y z = 1`. -/
@[simp] theorem finitePairingGF_zero {R : Type*} [CommRing R] (y z : R) :
    finitePairingGF 0 y z = 1 := by
  ext n; rw [coeff_finitePairingGF, PowerSeries.coeff_one]
  cases n with
  | zero =>
    have h0 : Nat.Partition.restricted 0 (· ≤ 0) = Finset.univ := by
      ext p; simp [Nat.Partition.restricted]
    rw [ite_eq_left rfl, h0, Finset.univ_unique, Finset.sum_singleton]; simp
  | succ m =>
    rw [ite_eq_right (Nat.succ_ne_zero m), restricted_succ_le_zero m, Finset.sum_empty]

/-- Constant coefficient of `finitePairingGF N y z` is `1`. -/
@[simp] theorem constantCoeff_finitePairingGF {R : Type*} [CommRing R] (N : ℕ) (y z : R) :
    (finitePairingGF N y z).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_finitePairingGF]
  have h0 : Nat.Partition.restricted 0 (· ≤ N) = Finset.univ := by
    ext p; simp [Nat.Partition.restricted]
  rw [h0, Finset.univ_unique, Finset.sum_singleton]; simp

/-- Ring homomorphisms commute coefficientwise with `finitePairingGF`. -/
@[simp] theorem map_finitePairingGF {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (N : ℕ) (y z : R) :
    PowerSeries.map φ (finitePairingGF N y z) = finitePairingGF N (φ y) (φ z) := by
  ext n; simp [map_sum]

/-- Series-weighted variant of `finitePairingGF` taking `y z : R⟦X⟧`. -/
noncomputable def finitePairingGFSeries {R : Type*} [CommRing R] (N : ℕ) (y z : R⟦X⟧) :
    R⟦X⟧ :=
  PowerSeries.mk fun k ↦ ∑ n ∈ Finset.range (k + 1), PowerSeries.coeff (k - n)
    (∑ p ∈ Nat.Partition.restricted n (· ≤ N), y ^ pairingR p * z ^ pairingS p)

/-- Definitional unfolding of `finitePairingGFSeries`. -/
theorem finitePairingGFSeries_def {R : Type*} [CommRing R] (N : ℕ) (y z : R⟦X⟧) :
    finitePairingGFSeries N y z = PowerSeries.mk fun k ↦ ∑ n ∈ Finset.range (k + 1),
      PowerSeries.coeff (k - n)
        (∑ p ∈ Nat.Partition.restricted n (· ≤ N), y ^ pairingR p * z ^ pairingS p) := rfl

/-- Coefficient extraction for `finitePairingGFSeries`. -/
@[simp, grind =] theorem coeff_finitePairingGFSeries {R : Type*} [CommRing R] (N : ℕ)
    (y z : R⟦X⟧) (k : ℕ) : (finitePairingGFSeries N y z).coeff k =
      ∑ n ∈ Finset.range (k + 1), PowerSeries.coeff (k - n)
        (∑ p ∈ Nat.Partition.restricted n (· ≤ N), y ^ pairingR p * z ^ pairingS p) :=
  PowerSeries.coeff_mk k _

/-- Evaluating `finitePairingGFSeries` at constant series `C y` and `C z` recovers
`finitePairingGF N y z`. -/
@[simp] theorem finitePairingGFSeries_C_C {R : Type*} [CommRing R] (N : ℕ) (y z : R) :
    finitePairingGFSeries N (PowerSeries.C y) (PowerSeries.C z) = finitePairingGF N y z := by
  ext k; rw [coeff_finitePairingGFSeries, coeff_finitePairingGF, Finset.sum_eq_single k]
  · simp only [Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff, map_sum, map_mul, map_pow,
      PowerSeries.constantCoeff_C]
  · intro n hn _
    have hne : k - n ≠ 0 := by rw [Finset.mem_range] at hn; omega
    simp_rw [← map_pow, ← map_mul, ← map_sum, PowerSeries.coeff_C_of_ne_zero hne]
  · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_self k)))

/-- At `N = 0`, `finitePairingGFSeries 0 y z = 1` for arbitrary `y z : R⟦X⟧`. -/
@[simp] theorem finitePairingGFSeries_zero {R : Type*} [CommRing R] (y z : R⟦X⟧) :
    finitePairingGFSeries 0 y z = 1 := by
  ext k; rw [coeff_finitePairingGFSeries, PowerSeries.coeff_one]
  have h0 : Nat.Partition.restricted 0 (· ≤ 0) = Finset.univ := by
    ext p; simp [Nat.Partition.restricted]
  cases k with
  | zero =>
    rw [ite_eq_left rfl, Finset.range_one, Finset.sum_singleton, h0, Finset.univ_unique,
      Finset.sum_singleton]; simp
  | succ m =>
    rw [ite_eq_right (Nat.succ_ne_zero m), Finset.sum_eq_zero]
    intro n _
    cases n with
    | zero => rw [h0, Finset.univ_unique, Finset.sum_singleton]; simp [PowerSeries.coeff_one]
    | succ r => rw [restricted_succ_le_zero r, Finset.sum_empty, map_zero]

/-- Constant coefficient of `finitePairingGFSeries N y z` is `1`. -/
@[simp] theorem constantCoeff_finitePairingGFSeries {R : Type*} [CommRing R] (N : ℕ)
    (y z : R⟦X⟧) : (finitePairingGFSeries N y z).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_finitePairingGFSeries]
  have h0 : Nat.Partition.restricted 0 (· ≤ N) = Finset.univ := by
    ext p; simp [Nat.Partition.restricted]
  rw [Finset.range_one, Finset.sum_singleton, h0, Finset.univ_unique, Finset.sum_singleton]; simp

/-! ### Benchmark Examples and Non-Vacuity Witnesses -/

/-- The partition `(4, 3, 1)` of `8`. -/
def partition431 : Nat.Partition 8 := ⟨{4, 3, 1}, by simp, by simp⟩
/-- Definitional unfolding of `partition431`. -/
theorem partition431_def : partition431 = ⟨{4, 3, 1}, by simp, by simp⟩ := rfl
/-- The parts multiset of `partition431`. -/
@[simp] theorem partition431_parts : partition431.parts = {4, 3, 1} := rfl

/-- The partition `(2, 2)` of `4`. -/
def partition22 : Nat.Partition 4 := ⟨{2, 2}, by simp, by simp⟩
/-- Definitional unfolding of `partition22`. -/
theorem partition22_def : partition22 = ⟨{2, 2}, by simp, by simp⟩ := rfl
/-- The parts multiset of `partition22`. -/
@[simp] theorem partition22_parts : partition22.parts = {2, 2} := rfl

/-- The partition `(1, 1, 1)` of `3`. -/
def partition111 : Nat.Partition 3 := ⟨{1, 1, 1}, by simp, by simp⟩
/-- Definitional unfolding of `partition111`. -/
theorem partition111_def : partition111 = ⟨{1, 1, 1}, by simp, by simp⟩ := rfl
/-- The parts multiset of `partition111`. -/
@[simp] theorem partition111_parts : partition111.parts = {1, 1, 1} := rfl

/-- The partition `(3, 1)` of `4`. -/
def partition31 : Nat.Partition 4 := ⟨{3, 1}, by simp, by simp⟩
/-- Definitional unfolding of `partition31`. -/
theorem partition31_def : partition31 = ⟨{3, 1}, by simp, by simp⟩ := rfl
/-- The parts multiset of `partition31`. -/
@[simp] theorem partition31_parts : partition31.parts = {3, 1} := rfl

/-- Exact values of all pairing statistics on `partition431 = (4, 3, 1)`. -/
theorem partition431_stats :
    unpairedFinset partition431 = {4, 3, 1} ∧ pairedParts partition431 = 0 ∧
      unpairedPartsList partition431 = [4, 3, 1] ∧ pairingR partition431 = 0 ∧
      pairingS partition431 = 2 ∧ pairingIndex partition431 = 2 ∧
      pairSpan partition431 = 0 ∧ residualSpan partition431 = 5 ∧
      pairingWidth partition431 = 5 ∧ pairingRank partition431 = -2 ∧
      unpairedMod4Diff partition431 = 0 := by
  have hunp : unpairedFinset partition431 = {4, 3, 1} := by
    ext a; rw [mem_unpairedFinset_iff, partition431_parts]
    simp only [Finset.mem_insert, Finset.mem_singleton, Multiset.insert_eq_cons,
      Multiset.count_cons, Multiset.count_singleton]; split_ifs <;> simp_all
  have hpaired : pairedParts partition431 = 0 := by
    ext a; rw [count_pairedParts, Multiset.count_zero, partition431_parts]
    simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
    split_ifs <;> omega
  have hlist : unpairedPartsList partition431 = [4, 3, 1] := by
    rw [unpairedPartsList_def, hunp,
      ← (by decide : ([4, 3, 1] : List ℕ).toFinset = ({4, 3, 1} : Finset ℕ))]
    exact (List.toFinset_sort (· ≥ ·) (by decide : ([4, 3, 1] : List ℕ).Nodup)).mpr (by decide)
  have hR : pairingR partition431 = 0 := by
    rw [pairingR_eq_zero_iff, Nat.Partition.distincts, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by simp [Multiset.insert_eq_cons]⟩
  have hS : pairingS partition431 = 2 := by rw [pairingS_def, hlist]; decide
  have hrs : residualSpan partition431 = 5 := by
    rw [residualSpan_eq_two_mul_altSum_tail hlist]; decide
  refine ⟨hunp, hpaired, hlist, hR, hS, by rw [pairingIndex_def, hR, hS],
    by rw [pairSpan_def, hpaired]; decide, hrs,
    by rw [pairingWidth_def, pairSpan_def, hpaired, hrs]; decide,
    by rw [pairingRank_def, hR, hS]; norm_num, by rw [unpairedMod4Diff_eq_sum, hunp]; decide⟩

/-- Exact values of pairing statistics on `(2, 2)`, `(1, 1, 1)`, and `(3, 1)`. -/
theorem small_partition_benchmarks :
    (pairingR partition22 = 2 ∧ pairingS partition22 = 0 ∧ pairingIndex partition22 = 2 ∧
      pairSpan partition22 = 2 ∧ residualSpan partition22 = 0 ∧
      pairingWidth partition22 = 2 ∧ pairingRank partition22 = 2) ∧
    (pairingR partition111 = 1 ∧ pairingS partition111 = 1 ∧ pairingIndex partition111 = 2 ∧
      pairSpan partition111 = 2 ∧ residualSpan partition111 = 1 ∧
      pairingWidth partition111 = 2 ∧ pairingRank partition111 = 0) ∧
    (pairingR partition31 = 0 ∧ pairingS partition31 = 2 ∧ pairingRank partition31 = -2) := by
  have hunp22 : unpairedFinset partition22 = ∅ := by
    ext a; rw [mem_unpairedFinset_iff, partition22_parts]
    simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
    split_ifs <;> simp_all
  have hpaired22 : pairedParts partition22 = {2} := by
    ext a; rw [count_pairedParts, partition22_parts]
    simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
    split_ifs <;> simp_all
  have hR22 : pairingR partition22 = 2 := by
    rw [pairingR_eq_iff (by omega), partition22_parts]
    refine ⟨by simp [Multiset.insert_eq_cons], fun a ha ↦ ?_⟩
    simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton] at ha
    split_ifs at ha <;> omega
  have hS22 : pairingS partition22 = 0 := pairingS_eq_zero_iff.mpr hunp22
  have hunp111 : unpairedFinset partition111 = {1} := by
    ext a; rw [mem_unpairedFinset_iff, partition111_parts]
    rcases eq_or_ne a 1 with rfl | h1
    · simp only [Finset.mem_singleton, iff_true, Multiset.insert_eq_cons,
        Multiset.count_cons_self, Multiset.count_singleton]; decide
    · simp [Multiset.insert_eq_cons, h1]
  have hpaired111 : pairedParts partition111 = {1} := by
    ext a; rw [count_pairedParts, partition111_parts]
    simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
    split_ifs <;> simp_all
  have hR111 : pairingR partition111 = 1 := by
    rw [pairingR_eq_iff (by omega), partition111_parts]
    refine ⟨by simp [Multiset.insert_eq_cons], fun a ha ↦ ?_⟩
    simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton] at ha
    split_ifs at ha <;> omega
  have hlist111 : unpairedPartsList partition111 = [1] := by
    rw [unpairedPartsList_def, hunp111, Finset.sort_singleton]
  have hS111 : pairingS partition111 = 1 := by rw [pairingS_def, hlist111]; decide
  have hrs111 : residualSpan partition111 = 1 := by
    rw [residualSpan_eq_two_mul_altSum_tail hlist111]; decide
  have hunp31 : unpairedFinset partition31 = {3, 1} := by
    ext a; rw [mem_unpairedFinset_iff, partition31_parts]
    simp only [Finset.mem_insert, Finset.mem_singleton, Multiset.insert_eq_cons,
      Multiset.count_cons, Multiset.count_singleton]; split_ifs <;> simp_all
  have hlist31 : unpairedPartsList partition31 = [3, 1] := by
    rw [unpairedPartsList_def, hunp31,
      ← (by decide : ([3, 1] : List ℕ).toFinset = ({3, 1} : Finset ℕ))]
    exact (List.toFinset_sort (· ≥ ·) (by decide : ([3, 1] : List ℕ).Nodup)).mpr (by decide)
  have hR31 : pairingR partition31 = 0 := by
    rw [pairingR_eq_zero_iff, Nat.Partition.distincts, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by simp [Multiset.insert_eq_cons]⟩
  have hS31 : pairingS partition31 = 2 := by rw [pairingS_def, hlist31]; decide
  refine ⟨⟨hR22, hS22, by rw [pairingIndex_def, hR22, hS22],
      by rw [pairSpan_def, hpaired22]; decide, residualSpan_of_empty hunp22,
      by rw [pairingWidth_def, pairSpan_def, hpaired22, residualSpan_of_empty hunp22]; decide,
      by rw [pairingRank_def, hR22, hS22]; norm_num⟩,
    ⟨hR111, hS111, by rw [pairingIndex_def, hR111, hS111],
      by rw [pairSpan_def, hpaired111]; decide, hrs111,
      by rw [pairingWidth_def, pairSpan_def, hpaired111, hrs111]; decide,
      by rw [pairingRank_def, hR111, hS111]; norm_num⟩,
    ⟨hR31, hS31, by rw [pairingRank_def, hR31, hS31]; norm_num⟩⟩

end Papers.arxiv_2608_22291
