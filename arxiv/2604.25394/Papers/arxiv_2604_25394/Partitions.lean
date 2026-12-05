module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sittinon Jirattikansakul, Teeradej
   Kittipassorn, Kraiwich Kongsiri, Nitipon Moonwichit, Kirati Sriamorn, "Congruences via
   Partitions with Exactly Two Part Sizes", arXiv:2604.25394, https://arxiv.org/abs/2604.25394.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import Mathlib.Data.Sym.Sym2
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Divisors
public import TauCeti.Combinatorics.Young.Partitions

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Partitions with Two Part Sizes, Rectangles, and the MacMahon–Andrews Formula

This module formalizes the background definitions and introductory identities from
`partsat_2.tex` (`arXiv:2604.25394`):
- `Papers.arxiv_2604_25394.nu`: the count $\nu_k(N)$ of integer partitions of $N$ in which
  exactly $k$ distinct part sizes appear, together with the examples $\nu_2(4) = 2$ and
  $\nu_3(4) = 0$.
- Explicit characterizations of partitions with one part size and with two part sizes.
- `Papers.arxiv_2604_25394.two_mul_nu_two_add_sigma_one`: the MacMahon–Andrews formula
  $\nu_2(N) = \frac{1}{2}\bigl(\sum_{k=1}^{N-1} \sigma_0(k)\sigma_0(N-k) - \sigma_1(N) +
  \sigma_0(N)\bigr)$.
- `Papers.arxiv_2604_25394.Rectangle`: positive $m \times n$ grid rectangles, transposition,
  area, squareness, Young-diagram realization `Rectangle.toYoungDiagram`, and the gluing bijection
  between pairs of rectangles with distinct widths and partitions with two part sizes.

## Source correspondence

- `partsat_2.tex`, Section 1 (Introduction): `nu`, `nu_four_two`, `nu_four_three`,
  `two_mul_nu_two_add_sigma_one`, `two_mul_nu_two_eq_int`.
- `partsat_2.tex`, Section 2 (Background): `onePartSize_iff`, `twoPartSizes_iff`, `Rectangle`,
  `Rectangle.transpose`, `Rectangle.area`, `Rectangle.isSquare`, `Rectangle.toYoungDiagram`,
  `Rectangle.toPartition`, `Rectangle.glueYoungDiagram`, `Rectangle.gluePairInjective`,
  `twoPartPartitions_equiv_distinctCols_sym2`, plus Young-diagram witnesses `young12` and `young19`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ArithmeticFunction.sigma
open ArithmeticFunction Finset

namespace Papers.arxiv_2604_25394

/-! ### Partitions with exactly `k` part sizes -/

/-- Number of partitions of `N` in which exactly `k` distinct part sizes appear (`\nu_k(N)`). -/
noncomputable def nu (k N : ℕ) : ℕ :=
  (Finset.univ.filter fun p : Nat.Partition N ↦ p.parts.toFinset.card = k).card

/-- Definitional unfolding of `nu`. -/
theorem nu_def (k N : ℕ) :
    nu k N = (Finset.univ.filter fun p : Nat.Partition N ↦ p.parts.toFinset.card = k).card :=
  rfl

/-- At `N = 0`, the unique partition has `0` part sizes, so `nu k 0 = 0` for `k ≠ 0`. -/
theorem nu_zero_of_ne_zero {k : ℕ} (hk : k ≠ 0) : nu k 0 = 0 := by
  rw [nu_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.Partition.partition_zero_parts,
    Multiset.toFinset_zero, Finset.card_empty] at hp
  exact hk hp.symm

/-- A partition `p : Nat.Partition N` has `1` distinct part size if and only if it consists of
`k ≥ 1` copies of a single part `n₁ ≥ 1` with `k * n₁ = N`. -/
theorem onePartSize_iff {N : ℕ} (p : Nat.Partition N) :
    p.parts.toFinset.card = 1 ↔
      ∃ n₁ k : ℕ, 1 ≤ n₁ ∧ 1 ≤ k ∧ k * n₁ = N ∧ p.parts = Multiset.replicate k n₁ := by
  constructor
  · intro hcard
    obtain ⟨n₁, hn₁⟩ := Finset.card_eq_one.mp hcard
    have hmem : n₁ ∈ p.parts := Multiset.mem_toFinset.mp (by rw [hn₁]; simp)
    have hn₁_pos : 1 ≤ n₁ := p.parts_pos hmem
    have hconst : ∀ x ∈ p.parts, x = n₁ := fun x hx ↦ by
      have : x ∈ p.parts.toFinset := Multiset.mem_toFinset.mpr hx
      rw [hn₁, Finset.mem_singleton] at this
      exact this
    have hrep : p.parts = Multiset.replicate p.parts.card n₁ :=
      Multiset.eq_replicate_card.mpr hconst
    have hk : 1 ≤ p.parts.card :=
      Multiset.card_pos.mpr fun h0 ↦ by simp [h0] at hmem
    have hsum : p.parts.card * n₁ = N := by
      have hs := p.parts_sum
      rw [hrep, Multiset.sum_replicate, smul_eq_mul] at hs
      exact hs
    exact ⟨n₁, p.parts.card, hn₁_pos, hk, hsum, hrep⟩
  · rintro ⟨n₁, k, hn₁, hk, _, hrep⟩
    rw [hrep, Multiset.toFinset_replicate, ite_eq_right (by omega), Finset.card_singleton]

private lemma parts_eq_two_replicate {N : ℕ} (p : Nat.Partition N) (x y : ℕ) (hxy : x ≠ y)
    (hset : p.parts.toFinset = {x, y}) :
    p.parts = Multiset.replicate (p.parts.count x) x +
      Multiset.replicate (p.parts.count y) y := by
  ext z
  rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
  by_cases hzx : z = x
  · subst hzx
    rw [ite_eq_left rfl, ite_eq_right hxy.symm, add_zero]
  · by_cases hzy : z = y
    · subst hzy
      rw [ite_eq_right hxy, ite_eq_left rfl, zero_add]
    · have hz_not : z ∉ p.parts := fun hz ↦ by
        have : z ∈ p.parts.toFinset := Multiset.mem_toFinset.mpr hz
        rw [hset, Finset.mem_insert, Finset.mem_singleton] at this
        exact this.elim hzx hzy
      rw [ite_eq_right (Ne.symm hzx), ite_eq_right (Ne.symm hzy), add_zero,
        Multiset.count_eq_zero.mpr hz_not]

/-- A partition `p : Nat.Partition N` has `2` distinct part sizes if and only if its parts are
`k₁ ≥ 1` copies of `n₁` and `k₂ ≥ 1` copies of `n₂` with `1 ≤ n₂ < n₁` and
`k₁ * n₁ + k₂ * n₂ = N`. -/
theorem twoPartSizes_iff {N : ℕ} (p : Nat.Partition N) :
    p.parts.toFinset.card = 2 ↔
      ∃ n₁ n₂ k₁ k₂ : ℕ, 1 ≤ n₂ ∧ n₂ < n₁ ∧ 1 ≤ k₁ ∧ 1 ≤ k₂ ∧
        k₁ * n₁ + k₂ * n₂ = N ∧
        p.parts = Multiset.replicate k₁ n₁ + Multiset.replicate k₂ n₂ := by
  constructor
  · intro hcard
    obtain ⟨a, b, hab, hset⟩ := Finset.card_eq_two.mp hcard
    have ha_mem : a ∈ p.parts := Multiset.mem_toFinset.mp (by rw [hset]; simp)
    have hb_mem : b ∈ p.parts := Multiset.mem_toFinset.mp (by rw [hset]; simp)
    have ha_pos : 1 ≤ a := p.parts_pos ha_mem
    have hb_pos : 1 ≤ b := p.parts_pos hb_mem
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · refine ⟨b, a, p.parts.count b, p.parts.count a, ha_pos, hlt,
        Multiset.count_pos.mpr hb_mem, Multiset.count_pos.mpr ha_mem, ?_, ?_⟩
      · have hrep := parts_eq_two_replicate p b a (Ne.symm hab) (by rw [hset, Finset.pair_comm])
        have hs := p.parts_sum
        rw [hrep, Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_replicate,
          smul_eq_mul, smul_eq_mul] at hs
        exact hs
      · exact parts_eq_two_replicate p b a (Ne.symm hab) (by rw [hset, Finset.pair_comm])
    · refine ⟨a, b, p.parts.count a, p.parts.count b, hb_pos, hgt,
        Multiset.count_pos.mpr ha_mem, Multiset.count_pos.mpr hb_mem, ?_, ?_⟩
      · have hrep := parts_eq_two_replicate p a b hab hset
        have hs := p.parts_sum
        rw [hrep, Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_replicate,
          smul_eq_mul, smul_eq_mul] at hs
        exact hs
      · exact parts_eq_two_replicate p a b hab hset
  · rintro ⟨n₁, n₂, k₁, k₂, _, hlt, hk₁, hk₂, _, hrep⟩
    rw [hrep, Multiset.toFinset_add, Multiset.toFinset_replicate, Multiset.toFinset_replicate,
      ite_eq_right (by omega), ite_eq_right (by omega), Finset.union_singleton,
      Finset.card_pair (by omega)]

/-- $\nu_2(4) = 2$, realized by the partitions $(3, 1)$ and $(2, 1, 1)$. -/
theorem nu_four_two : nu 2 4 = 2 := by
  let p₁ : Nat.Partition 4 := Nat.Partition.ofSums 4 {3, 1} rfl
  let p₂ : Nat.Partition 4 := Nat.Partition.ofSums 4 {2, 1, 1} rfl
  have hp₁_parts : p₁.parts = {3, 1} := by
    simp [p₁, Multiset.filter_eq_self]
  have hp₂_parts : p₂.parts = {2, 1, 1} := by
    simp [p₂, Multiset.filter_eq_self]
  have hne : p₁ ≠ p₂ := fun h ↦ by
    have hc := congrArg (fun p : Nat.Partition 4 ↦ p.parts.count 3) h
    simp [hp₁_parts, hp₂_parts] at hc
  have hset : (Finset.univ.filter fun p : Nat.Partition 4 ↦ p.parts.toFinset.card = 2) =
      {p₁, p₂} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hcard
      obtain ⟨n₁, n₂, k₁, k₂, hn₂, hlt, hk₁, hk₂, hsum, hrep⟩ := (twoPartSizes_iff p).mp hcard
      have hk₂n₂ : 1 ≤ k₂ * n₂ := Nat.mul_pos hk₂ hn₂
      have hk₁n₁_le : k₁ * n₁ ≤ 3 := by omega
      have hn₁_le : n₁ ≤ 3 :=
        (Nat.le_mul_of_pos_left n₁ hk₁).trans hk₁n₁_le
      have hn₁_ge : 2 ≤ n₁ := by omega
      rcases (by omega : n₁ = 2 ∨ n₁ = 3) with rfl | rfl
      · have hn₂_eq : n₂ = 1 := by omega
        subst hn₂_eq
        have hk₁_eq : k₁ = 1 := by nlinarith
        subst hk₁_eq
        have hk₂_eq : k₂ = 2 := by omega
        subst hk₂_eq
        right
        ext1
        rw [hrep, hp₂_parts]
        rfl
      · have hk₁_eq : k₁ = 1 := by nlinarith
        subst hk₁_eq
        have hk₂n₂_eq : k₂ * n₂ = 1 := by omega
        have hk₂_eq : k₂ = 1 := by nlinarith
        subst hk₂_eq
        have hn₂_eq : n₂ = 1 := by omega
        subst hn₂_eq
        left
        ext1
        rw [hrep, hp₁_parts]
        rfl
    · rintro (rfl | rfl)
      · rw [hp₁_parts]
        simp [Multiset.toFinset_cons]
      · rw [hp₂_parts]
        simp [Multiset.toFinset_cons]
  rw [nu_def, hset, Finset.card_pair hne]

/-- $\nu_3(4) = 0$, as no partition of $4$ has three distinct part sizes. -/
theorem nu_four_three : nu 3 4 = 0 := by
  rw [nu_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
  have hle : p.parts.toFinset.sum id ≤ p.parts.sum := by
    obtain ⟨u, hu⟩ := Multiset.le_iff_exists_add.mp (Multiset.dedup_le p.parts)
    calc p.parts.toFinset.sum id = p.parts.dedup.sum := by
          rw [Finset.sum_eq_multiset_sum, Multiset.map_id]
          rfl
      _ ≤ p.parts.dedup.sum + u.sum := Nat.le_add_right _ _
      _ = p.parts.sum := by rw [← Multiset.sum_add, ← hu]
  have hge : 6 ≤ p.parts.toFinset.sum id := by
    obtain ⟨s, hs, hscard⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ p.parts.toFinset.card)
    have hs_pos : ∀ x ∈ s, 1 ≤ x := fun x hx ↦
      p.parts_pos (Multiset.mem_toFinset.mp (hs hx))
    have hsum_s : 6 ≤ s.sum id := by
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hscard
      have ha := hs_pos a (by simp)
      have hb := hs_pos b (by simp)
      have hc := hs_pos c (by simp)
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, hab, hac, hbc,
        or_self, not_false_eq_true, Finset.sum_singleton, id_eq]
      omega
    exact hsum_s.trans (Finset.sum_le_sum_of_subset hs)
  have hsum4 : p.parts.sum = 4 := p.parts_sum
  omega

/-! ### MacMahon–Andrews formula for `nu 2 N` -/

section MacMahonAndrews

private noncomputable def twoPartFinset (N : ℕ) : Finset (Nat.Partition N) :=
  Finset.univ.filter fun p : Nat.Partition N ↦ p.parts.toFinset.card = 2

private lemma twoPartFinset_card (N : ℕ) : (twoPartFinset N).card = nu 2 N := rfl

private def divTriples (N : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.Ico 1 N ×ˢ Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter
    fun t ↦ t.2.1 ∣ t.1 ∧ t.2.2 ∣ (N - t.1)

private lemma divTriples_card (N : ℕ) :
    (divTriples N).card = ∑ k ∈ Finset.Ico 1 N, σ 0 k * σ 0 (N - k) := by
  have hsplit : (divTriples N).card =
      ∑ k ∈ Finset.Ico 1 N,
        ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter
          fun p : ℕ × ℕ ↦ p.1 ∣ k ∧ p.2 ∣ (N - k)).card := by
    rw [divTriples, Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.card_filter]
  rw [hsplit]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Ico] at hk
  have hk0 : k ≠ 0 := by omega
  have hnk0 : N - k ≠ 0 := by omega
  have hsub1 : (Finset.Icc 1 N).filter (· ∣ k) = k.divisors := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    refine ⟨fun ⟨_, ha⟩ ↦ ⟨ha, hk0⟩, fun ⟨ha, _⟩ ↦ ⟨⟨?_, ?_⟩, ha⟩⟩
    · exact Nat.pos_of_dvd_of_pos ha hk.1
    · exact (Nat.le_of_dvd hk.1 ha).trans hk.2.le
  have hsub2 : (Finset.Icc 1 N).filter (· ∣ (N - k)) = (N - k).divisors := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    refine ⟨fun ⟨_, hb⟩ ↦ ⟨hb, hnk0⟩, fun ⟨hb, _⟩ ↦ ⟨⟨?_, ?_⟩, hb⟩⟩
    · exact Nat.pos_of_dvd_of_pos hb (by omega)
    · exact (Nat.le_of_dvd (by omega) hb).trans (by omega)
  have hprod : (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter
      (fun p : ℕ × ℕ ↦ p.1 ∣ k ∧ p.2 ∣ (N - k)) =
      (Finset.Icc 1 N).filter (· ∣ k) ×ˢ (Finset.Icc 1 N).filter (· ∣ (N - k)) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    tauto
  rw [hprod, Finset.card_product, hsub1, hsub2,
    ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply]

private lemma card_divTriples_eq_filter (N : ℕ) :
    (divTriples N).card =
      ((divTriples N).filter fun t ↦ t.2.2 < t.2.1).card +
      ((divTriples N).filter fun t ↦ t.2.1 < t.2.2).card +
      ((divTriples N).filter fun t ↦ t.2.1 = t.2.2).card := by
  have h1 : (divTriples N).card =
      ((divTriples N).filter fun t ↦ t.2.2 < t.2.1).card +
      ((divTriples N).filter fun t ↦ ¬ t.2.2 < t.2.1).card :=
    (Finset.card_filter_add_card_filter_not (s := divTriples N) (p := fun t ↦ t.2.2 < t.2.1)).symm
  have h2 : ((divTriples N).filter fun t ↦ ¬ t.2.2 < t.2.1).card =
      ((divTriples N).filter fun t ↦ t.2.1 < t.2.2).card +
      ((divTriples N).filter fun t ↦ t.2.1 = t.2.2).card := by
    have hsplit := (Finset.card_filter_add_card_filter_not
      (s := (divTriples N).filter fun t ↦ ¬ t.2.2 < t.2.1) (p := fun t ↦ t.2.1 < t.2.2)).symm
    rw [Finset.filter_filter, Finset.filter_filter] at hsplit
    have ha : ((divTriples N).filter fun t ↦ ¬ t.2.2 < t.2.1 ∧ t.2.1 < t.2.2) =
        (divTriples N).filter fun t ↦ t.2.1 < t.2.2 := by
      ext t
      simp only [Finset.mem_filter, and_congr_right_iff]
      intro _
      omega
    have hb : ((divTriples N).filter fun t ↦ ¬ t.2.2 < t.2.1 ∧ ¬ t.2.1 < t.2.2) =
        (divTriples N).filter fun t ↦ t.2.1 = t.2.2 := by
      ext t
      simp only [Finset.mem_filter, and_congr_right_iff]
      intro _
      omega
    rw [ha, hb] at hsplit
    exact hsplit
  omega

private lemma card_divTriples_lt_eq_gt (N : ℕ) :
    ((divTriples N).filter fun t ↦ t.2.1 < t.2.2).card =
      ((divTriples N).filter fun t ↦ t.2.2 < t.2.1).card := by
  refine Finset.card_bij (fun t _ ↦ (N - t.1, t.2.2, t.2.1)) ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_filter, divTriples, Finset.mem_product, Finset.mem_Ico,
      Finset.mem_Icc] at ht ⊢
    refine ⟨⟨⟨⟨by omega, by omega⟩, ht.1.1.2.2, ht.1.1.2.1⟩, ht.1.2.2, ?_⟩, ht.2⟩
    rw [Nat.sub_sub_self ht.1.1.1.2.le]
    exact ht.1.2.1
  · intro t₁ ht₁ t₂ ht₂ hEq
    simp only [Finset.mem_filter, divTriples, Finset.mem_product, Finset.mem_Ico] at ht₁ ht₂
    have h1 := congrArg Prod.fst hEq
    have h2 := congrArg (fun x : ℕ × ℕ × ℕ ↦ x.2.1) hEq
    have h3 := congrArg (fun x : ℕ × ℕ × ℕ ↦ x.2.2) hEq
    dsimp at h1 h2 h3
    exact Prod.ext (by omega) (Prod.ext h3 h2)
  · intro s hs
    simp only [Finset.mem_filter, divTriples, Finset.mem_product, Finset.mem_Ico,
      Finset.mem_Icc] at hs
    refine ⟨(N - s.1, s.2.2, s.2.1), ?_, ?_⟩
    · simp only [Finset.mem_filter, divTriples, Finset.mem_product, Finset.mem_Ico,
        Finset.mem_Icc]
      refine ⟨⟨⟨⟨by omega, by omega⟩, hs.1.1.2.2, hs.1.1.2.1⟩, hs.1.2.2, ?_⟩, hs.2⟩
      rw [Nat.sub_sub_self hs.1.1.1.2.le]
      exact hs.1.2.1
    · simp [Nat.sub_sub_self hs.1.1.1.2.le]

private lemma card_divTriples_gt_eq_nu (N : ℕ) :
    ((divTriples N).filter fun t ↦ t.2.2 < t.2.1).card = nu 2 N := by
  rw [← twoPartFinset_card]
  have hfilt (t : ℕ × ℕ × ℕ) (ha : 1 ≤ t.2.1) (hb : 1 ≤ t.2.2) :
      (Multiset.replicate (t.1 / t.2.1) t.2.1 +
        Multiset.replicate ((N - t.1) / t.2.2) t.2.2).filter (· ≠ 0) =
        Multiset.replicate (t.1 / t.2.1) t.2.1 +
          Multiset.replicate ((N - t.1) / t.2.2) t.2.2 := by
    rw [Multiset.filter_eq_self]
    intro x hx
    rcases Multiset.mem_add.mp hx with hx | hx <;>
      rw [Multiset.mem_replicate.mp hx |>.2] <;> omega
  refine Finset.card_bij (fun t ht ↦ by
    have hmem : t ∈ (divTriples N).filter fun t ↦ t.2.2 < t.2.1 := ht
    simp only [Finset.mem_filter, divTriples, Finset.mem_product, Finset.mem_Ico,
      Finset.mem_Icc] at hmem
    have hsum : (Multiset.replicate (t.1 / t.2.1) t.2.1 +
        Multiset.replicate ((N - t.1) / t.2.2) t.2.2).sum = N := by
      rw [Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_replicate,
        smul_eq_mul, smul_eq_mul, Nat.div_mul_cancel hmem.1.2.1, Nat.div_mul_cancel hmem.1.2.2]
      omega
    exact Nat.Partition.ofSums N
      (Multiset.replicate (t.1 / t.2.1) t.2.1 + Multiset.replicate ((N - t.1) / t.2.2) t.2.2)
      hsum) ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_filter, divTriples, Finset.mem_product, Finset.mem_Ico,
      Finset.mem_Icc] at ht
    simp only [twoPartFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    have ha_pos : 0 < t.2.1 := ht.1.1.2.1.1
    have hb_pos : 0 < t.2.2 := ht.1.1.2.2.1
    have hka : 0 < t.1 / t.2.1 := Nat.div_pos (Nat.le_of_dvd ht.1.1.1.1 ht.1.2.1) ha_pos
    have hkb : 0 < (N - t.1) / t.2.2 :=
      Nat.div_pos (Nat.le_of_dvd (by omega) ht.1.2.2) hb_pos
    rw [Nat.Partition.ofSums_parts, hfilt t ha_pos hb_pos, Multiset.toFinset_add,
      Multiset.toFinset_replicate, Multiset.toFinset_replicate,
      ite_eq_right hka.ne', ite_eq_right hkb.ne', Finset.union_singleton,
      Finset.card_pair ht.2.ne]
  · intro t₁ ht₁ t₂ ht₂ hEq
    simp only [Finset.mem_filter, divTriples, Finset.mem_product, Finset.mem_Ico,
      Finset.mem_Icc] at ht₁ ht₂
    have hp := congrArg Nat.Partition.parts hEq
    dsimp only at hp
    rw [Nat.Partition.ofSums_parts, Nat.Partition.ofSums_parts,
      hfilt t₁ ht₁.1.1.2.1.1 ht₁.1.1.2.2.1, hfilt t₂ ht₂.1.1.2.1.1 ht₂.1.1.2.2.1] at hp
    have hset : ({t₁.2.2, t₁.2.1} : Finset ℕ) = {t₂.2.2, t₂.2.1} := by
      have hts := congrArg Multiset.toFinset hp
      have hka₁ : 0 < t₁.1 / t₁.2.1 :=
        Nat.div_pos (Nat.le_of_dvd ht₁.1.1.1.1 ht₁.1.2.1) ht₁.1.1.2.1.1
      have hkb₁ : 0 < (N - t₁.1) / t₁.2.2 :=
        Nat.div_pos (Nat.le_of_dvd (by omega) ht₁.1.2.2) ht₁.1.1.2.2.1
      have hka₂ : 0 < t₂.1 / t₂.2.1 :=
        Nat.div_pos (Nat.le_of_dvd ht₂.1.1.1.1 ht₂.1.2.1) ht₂.1.1.2.1.1
      have hkb₂ : 0 < (N - t₂.1) / t₂.2.2 :=
        Nat.div_pos (Nat.le_of_dvd (by omega) ht₂.1.2.2) ht₂.1.1.2.2.1
      simpa [Multiset.toFinset_add, Multiset.toFinset_replicate, hka₁.ne', hkb₁.ne',
        hka₂.ne', hkb₂.ne', Finset.union_singleton] using hts
    have hmax : max t₁.2.2 t₁.2.1 = max t₂.2.2 t₂.2.1 := by
      have hm1 : ({t₁.2.2, t₁.2.1} : Finset ℕ).max' (by simp) = max t₁.2.2 t₁.2.1 := by
        simp [Finset.max'_insert]
      have hm2 : ({t₂.2.2, t₂.2.1} : Finset ℕ).max' (by simp) = max t₂.2.2 t₂.2.1 := by
        simp [Finset.max'_insert]
      rw [← hm1, ← hm2]
      congr 1
    have ha_eq : t₁.2.1 = t₂.2.1 := by
      rw [max_eq_right ht₁.2.le, max_eq_right ht₂.2.le] at hmax
      exact hmax
    have hb_eq : t₁.2.2 = t₂.2.2 := by
      have hmin : min t₁.2.2 t₁.2.1 = min t₂.2.2 t₂.2.1 := by
        have hm1 : ({t₁.2.2, t₁.2.1} : Finset ℕ).min' (by simp) = min t₁.2.2 t₁.2.1 := by
          simp [Finset.min'_insert]
        have hm2 : ({t₂.2.2, t₂.2.1} : Finset ℕ).min' (by simp) = min t₂.2.2 t₂.2.1 := by
          simp [Finset.min'_insert]
        rw [← hm1, ← hm2]
        congr 1
      rw [min_eq_left ht₁.2.le, min_eq_left ht₂.2.le] at hmin
      exact hmin
    have hcount := congrArg (Multiset.count t₁.2.1) hp
    rw [Multiset.count_add, Multiset.count_replicate_self, Multiset.count_replicate,
      ite_eq_right ht₁.2.ne, add_zero, Multiset.count_add, Multiset.count_replicate,
      ite_eq_left ha_eq.symm, Multiset.count_replicate, ite_eq_right (ha_eq.symm ▸ ht₂.2.ne),
      add_zero] at hcount
    have hk_eq : t₁.1 = t₂.1 := by
      calc t₁.1 = (t₁.1 / t₁.2.1) * t₁.2.1 := (Nat.div_mul_cancel ht₁.1.2.1).symm
        _ = (t₂.1 / t₂.2.1) * t₂.2.1 := by rw [hcount, ha_eq]
        _ = t₂.1 := Nat.div_mul_cancel ht₂.1.2.1
    exact Prod.ext hk_eq (Prod.ext ha_eq hb_eq)
  · intro p hp
    simp only [twoPartFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨n₁, n₂, k₁, k₂, hn₂, hlt, hk₁, hk₂, hsum, hrep⟩ := (twoPartSizes_iff p).mp hp
    refine ⟨(k₁ * n₁, n₁, n₂), ?_, ?_⟩
    · simp only [Finset.mem_filter, divTriples, Finset.mem_product, Finset.mem_Ico,
        Finset.mem_Icc]
      have h1 : 1 ≤ k₁ * n₁ := by nlinarith
      have h2 : k₁ * n₁ < N := by nlinarith
      have h3 : n₁ ≤ N := by nlinarith
      have h4 : n₂ ≤ N := by nlinarith
      have hsub : N - k₁ * n₁ = k₂ * n₂ := by omega
      refine ⟨⟨⟨⟨h1, h2⟩, ⟨by omega, h3⟩, ⟨hn₂, h4⟩⟩,
        dvd_mul_left n₁ k₁, hsub ▸ dvd_mul_left n₂ k₂⟩, hlt⟩
    · ext1
      simp only [Nat.Partition.ofSums_parts, Nat.mul_div_cancel _ (by omega : 0 < n₁)]
      have hsub : (N - k₁ * n₁) / n₂ = k₂ := by
        rw [show N - k₁ * n₁ = k₂ * n₂ by omega, Nat.mul_div_cancel _ (by omega : 0 < n₂)]
      rw [hsub, Multiset.filter_eq_self.mpr, ← hrep]
      intro x hx
      rcases Multiset.mem_add.mp hx with hx | hx <;>
        rw [Multiset.mem_replicate.mp hx |>.2] <;> omega

private lemma card_divTriples_eq_eq_sigma (N : ℕ) (hN : 1 ≤ N) :
    ((divTriples N).filter fun t ↦ t.2.1 = t.2.2).card + σ 0 N = σ 1 N := by
  let S := (divTriples N).filter fun t ↦ t.2.1 = t.2.2
  have hmaps : ∀ t ∈ S, t.2.1 ∈ N.divisors := by
    intro t ht
    simp only [S, Finset.mem_filter, divTriples, Finset.mem_product, Finset.mem_Ico,
      Finset.mem_Icc] at ht
    rcases ht with ⟨⟨⟨⟨_, htN⟩, _, _⟩, hdvd1, hdvd2⟩, heq⟩
    rw [Nat.mem_divisors]
    refine ⟨?_, by omega⟩
    have hsum : t.1 + (N - t.1) = N := Nat.add_sub_of_le htN.le
    rw [← hsum]
    exact Nat.dvd_add hdvd1 (heq ▸ hdvd2)
  have hfib : S.card = ∑ a ∈ N.divisors, (S.filter fun t ↦ t.2.1 = a).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  have hpart : ∀ a ∈ N.divisors, (S.filter fun t ↦ t.2.1 = a).card = N / a - 1 := by
    intro a ha
    rw [Nat.mem_divisors] at ha
    have ha_pos : 0 < a := Nat.pos_of_dvd_of_pos ha.1 (by omega)
    have ha_le : a ≤ N := Nat.le_of_dvd (by omega) ha.1
    rw [← Nat.card_Ico 1 (N / a)]
    refine (Finset.card_bij (fun j _ ↦ (j * a, a, a)) ?_ ?_ ?_).symm
    · intro j hj
      rw [Finset.mem_Ico] at hj
      have hj_mul : j * a < N := by
        calc j * a < (N / a) * a := Nat.mul_lt_mul_of_pos_right hj.2 ha_pos
          _ = N := Nat.div_mul_cancel ha.1
      have hsub : N - j * a = (N / a - j) * a := by
        rw [Nat.mul_sub_right_distrib, Nat.div_mul_cancel ha.1]
      simp only [S, Finset.mem_filter, divTriples, Finset.mem_product, Finset.mem_Ico,
        Finset.mem_Icc, and_true]
      exact ⟨⟨⟨Nat.mul_pos hj.1 ha_pos, hj_mul⟩, ⟨ha_pos, ha_le⟩, ⟨ha_pos, ha_le⟩⟩,
        dvd_mul_left a j, hsub ▸ dvd_mul_left a (N / a - j)⟩
    · intro j₁ _ j₂ _ hEq
      have h1 : j₁ * a = j₂ * a := congrArg Prod.fst hEq
      exact Nat.eq_of_mul_eq_mul_right ha_pos h1
    · intro t ht
      simp only [S, Finset.mem_filter, divTriples, Finset.mem_product, Finset.mem_Ico,
        Finset.mem_Icc] at ht
      rcases ht with ⟨⟨⟨⟨⟨ht1, _⟩, _, _⟩, hdvd1, _⟩, heq2⟩, heqa⟩
      have ht1_dvd : a ∣ t.1 := heqa ▸ hdvd1
      have ht_eq : (t.1 / a) * a = t.1 := Nat.div_mul_cancel ht1_dvd
      refine ⟨t.1 / a, Finset.mem_Ico.mpr ⟨?_, ?_⟩, ?_⟩
      · exact Nat.div_pos (Nat.le_of_dvd ht1 ht1_dvd) ha_pos
      · by_contra! hle
        have : N ≤ (t.1 / a) * a := by
          calc N = (N / a) * a := (Nat.div_mul_cancel ha.1).symm
            _ ≤ (t.1 / a) * a := Nat.mul_le_mul_right a hle
        omega
      · exact Prod.ext ht_eq (Prod.ext heqa.symm (heq2.symm.trans heqa).symm)
  have hsum_card : S.card = ∑ a ∈ N.divisors, (N / a - 1) := by
    rw [hfib]
    exact Finset.sum_congr rfl hpart
  rw [show ((divTriples N).filter fun t ↦ t.2.1 = t.2.2) = S from rfl, hsum_card,
    ArithmeticFunction.sigma_zero_apply, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
  have hcongr : ∑ a ∈ N.divisors, (N / a - 1 + 1) = ∑ a ∈ N.divisors, (N / a) := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ha_pos : 1 ≤ N / a := Nat.div_pos (Nat.divisor_le ha) (Nat.pos_of_mem_divisors ha)
    omega
  rw [hcongr]
  simp [ArithmeticFunction.sigma_eq_sum_div]

end MacMahonAndrews

/-- The MacMahon–Andrews identity in natural numbers:
$2 \nu_2(N) + \sigma_1(N) = \sum_{k=1}^{N-1} \sigma_0(k)\sigma_0(N-k) + \sigma_0(N)$. -/
theorem two_mul_nu_two_add_sigma_one (N : ℕ) :
    2 * nu 2 N + σ 1 N = (∑ k ∈ Finset.Ico 1 N, σ 0 k * σ 0 (N - k)) + σ 0 N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [nu_zero_of_ne_zero (by omega : (2 : ℕ) ≠ 0)]
  · have hcard := divTriples_card N
    have hfilt := card_divTriples_eq_filter N
    have hlt := card_divTriples_lt_eq_gt N
    have hgt := card_divTriples_gt_eq_nu N
    have heq := card_divTriples_eq_eq_sigma N hN
    omega

/-- The MacMahon–Andrews identity in integers:
$2 \nu_2(N) = \sum_{k=1}^{N-1} \sigma_0(k)\sigma_0(N-k) - \sigma_1(N) + \sigma_0(N)$. -/
theorem two_mul_nu_two_eq_int (N : ℕ) :
    2 * (nu 2 N : ℤ) =
      (∑ k ∈ Finset.Ico 1 N, (σ 0 k : ℤ) * σ 0 (N - k)) - σ 1 N + σ 0 N := by
  have h := congrArg (Nat.cast (R := ℤ)) (two_mul_nu_two_add_sigma_one N)
  push_cast at h
  linarith

/-! ### Rectangles, Young diagrams, and vertical gluing -/

/-- A rectangular grid with `rows ≥ 1` rows and `cols ≥ 1` columns. -/
@[ext]
structure Rectangle where
  /-- Number of rows (`≥ 1`). -/
  rows : ℕ
  /-- Number of columns (`≥ 1`). -/
  cols : ℕ
  /-- Positivity of the number of rows. -/
  rows_pos : 0 < rows
  /-- Positivity of the number of columns. -/
  cols_pos : 0 < cols
deriving DecidableEq

namespace Rectangle

/-- The transpose `X^T` of an `m × n` rectangle `X`, having `n` rows and `m` columns. -/
def transpose (X : Rectangle) : Rectangle :=
  ⟨X.cols, X.rows, X.cols_pos, X.rows_pos⟩

/-- Definitional unfolding of `Rectangle.transpose`. -/
theorem transpose_def (X : Rectangle) :
    X.transpose = ⟨X.cols, X.rows, X.cols_pos, X.rows_pos⟩ :=
  rfl

@[simp]
theorem transpose_rows (X : Rectangle) : X.transpose.rows = X.cols :=
  rfl

@[simp]
theorem transpose_cols (X : Rectangle) : X.transpose.cols = X.rows :=
  rfl

/-- Transposition of rectangles is an involution. -/
@[simp, grind =]
theorem transpose_transpose (X : Rectangle) : X.transpose.transpose = X :=
  rfl

/-- Transposition of rectangles is injective. -/
theorem transpose_injective : Function.Injective Rectangle.transpose :=
  fun _ _ h ↦ by simpa using congrArg Rectangle.transpose h

/-- Transposes are equal if and only if the rectangles are equal. -/
@[simp]
theorem transpose_inj {X Y : Rectangle} : X.transpose = Y.transpose ↔ X = Y :=
  transpose_injective.eq_iff

/-- The number of cells in a rectangle (`rows * cols`). -/
def area (X : Rectangle) : ℕ :=
  X.rows * X.cols

/-- Definitional unfolding of `Rectangle.area`. -/
theorem area_def (X : Rectangle) : X.area = X.rows * X.cols :=
  rfl

/-- Every rectangle has positive area. -/
theorem area_pos (X : Rectangle) : 0 < X.area :=
  Nat.mul_pos X.rows_pos X.cols_pos

/-- Transposition preserves the area of a rectangle. -/
@[simp, grind =]
theorem area_transpose (X : Rectangle) : X.transpose.area = X.area :=
  mul_comm X.cols X.rows

/-- Predicate expressing that a rectangle is a square (`rows = cols`). -/
def isSquare (X : Rectangle) : Prop :=
  X.rows = X.cols

/-- Definitional unfolding of `Rectangle.isSquare`. -/
theorem isSquare_def (X : Rectangle) : X.isSquare ↔ X.rows = X.cols :=
  Iff.rfl

/-- A rectangle is a square if and only if its row count equals its column count. -/
@[simp, grind =]
theorem isSquare_iff (X : Rectangle) : X.isSquare ↔ X.rows = X.cols :=
  Iff.rfl

/-- Decidability of `Rectangle.isSquare`. -/
instance instDecidablePredIsSquare : DecidablePred Rectangle.isSquare :=
  fun X ↦ inferInstanceAs (Decidable (X.rows = X.cols))

/-- A rectangle is a square if and only if it equals its own transpose. -/
theorem isSquare_iff_transpose_eq (X : Rectangle) : X.isSquare ↔ X.transpose = X := by
  rw [isSquare_iff, Rectangle.ext_iff]
  simp [eq_comm]

/-- A rectangle's transpose is a square if and only if the rectangle is a square. -/
theorem isSquare_transpose_iff (X : Rectangle) : X.transpose.isSquare ↔ X.isSquare := by
  simp [eq_comm]

/-- The area of a square equals the square of its side length. -/
theorem area_eq_sq_of_isSquare {X : Rectangle} (hX : X.isSquare) : X.area = X.rows ^ 2 := by
  rw [area_def, (isSquare_iff X).mp hX, sq]

/-- The rectangular `YoungDiagram` associated to `X`, consisting of `X.rows` rows of length
`X.cols`. -/
def toYoungDiagram (X : Rectangle) : YoungDiagram :=
  YoungDiagram.ofRowLens (List.replicate X.rows X.cols)
    ((List.pairwise_replicate (R := (· ≥ ·))).mpr (Or.inr le_rfl)).sortedGE

/-- The list of row lengths of `X.toYoungDiagram` is `List.replicate X.rows X.cols`. -/
@[simp]
theorem toYoungDiagram_rowLens (X : Rectangle) :
    X.toYoungDiagram.rowLens = List.replicate X.rows X.cols := by
  rw [toYoungDiagram]
  exact YoungDiagram.rowLens_ofRowLens_eq_self fun _ hx ↦
    (List.mem_replicate.mp hx).2 ▸ X.cols_pos

/-- Membership characterization for the Young diagram of a rectangle. -/
@[simp, grind =]
theorem mem_toYoungDiagram (X : Rectangle) {i j : ℕ} :
    (i, j) ∈ X.toYoungDiagram ↔ i < X.rows ∧ j < X.cols := by
  simp only [toYoungDiagram, YoungDiagram.mem_ofRowLens, List.length_replicate,
    List.getElem_replicate, exists_prop]

/-- Length of the `i`-th row of `X.toYoungDiagram`. -/
@[simp]
theorem toYoungDiagram_rowLen (X : Rectangle) (i : ℕ) :
    X.toYoungDiagram.rowLen i = if i < X.rows then X.cols else 0 := by
  by_cases hi : i < X.rows
  · rw [ite_eq_left hi, toYoungDiagram]
    have hlen : i < (List.replicate X.rows X.cols).length := by
      rw [List.length_replicate]
      exact hi
    simpa using YoungDiagram.rowLen_ofRowLens ⟨i, hlen⟩
  · rw [ite_eq_right hi]
    by_contra h0
    have hmem : (i, 0) ∈ X.toYoungDiagram :=
      YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero h0)
    exact hi (mem_toYoungDiagram X |>.mp hmem).1

/-- The Young diagram of the transpose equals the transpose of the Young diagram. -/
@[simp]
theorem toYoungDiagram_transpose (X : Rectangle) :
    X.transpose.toYoungDiagram = X.toYoungDiagram.transpose := by
  ext ⟨i, j⟩
  simp only [YoungDiagram.mem_cells, YoungDiagram.mem_transpose, Prod.swap_prod_mk,
    mem_toYoungDiagram, transpose_rows, transpose_cols, and_comm]

/-- Length of the `j`-th column of `X.toYoungDiagram`. -/
@[simp]
theorem toYoungDiagram_colLen (X : Rectangle) (j : ℕ) :
    X.toYoungDiagram.colLen j = if j < X.cols then X.rows else 0 := by
  rw [← YoungDiagram.rowLen_transpose, ← toYoungDiagram_transpose, toYoungDiagram_rowLen,
    transpose_rows, transpose_cols]

/-- The cardinality of `X.toYoungDiagram` equals `X.area`. -/
@[simp]
theorem toYoungDiagram_card (X : Rectangle) : X.toYoungDiagram.card = X.area := by
  rw [← YoungDiagram.sum_rowLens_eq_card, toYoungDiagram_rowLens, List.sum_replicate,
    smul_eq_mul, area_def]

/-- `Rectangle.toYoungDiagram` is injective. -/
theorem toYoungDiagram_injective : Function.Injective Rectangle.toYoungDiagram := by
  intro X Y h
  have hl : X.toYoungDiagram.rowLens = Y.toYoungDiagram.rowLens :=
    congrArg YoungDiagram.rowLens h
  rw [toYoungDiagram_rowLens, toYoungDiagram_rowLens] at hl
  have hrows : X.rows = Y.rows := by
    simpa using congrArg List.length hl
  have hcols : X.cols = Y.cols := by
    have hmem : X.cols ∈ List.replicate Y.rows Y.cols := by
      rw [← hl]
      exact List.mem_replicate.mpr ⟨X.rows_pos.ne', rfl⟩
    exact (List.mem_replicate.mp hmem).2
  exact Rectangle.ext hrows hcols

/-- The rectangular partition of `X.area` associated to `X`. -/
def toPartition (X : Rectangle) : Nat.Partition X.area :=
  X.toYoungDiagram.toPartition X.toYoungDiagram_card

/-- The parts of `X.toPartition` are `X.rows` copies of `X.cols`. -/
@[simp, grind =]
theorem toPartition_parts (X : Rectangle) :
    X.toPartition.parts = Multiset.replicate X.rows X.cols := by
  rw [toPartition, YoungDiagram.toPartition_parts, toYoungDiagram_rowLens, Multiset.coe_replicate]

/-- A rectangular partition has exactly one distinct part size. -/
theorem toPartition_parts_card_eq_one (X : Rectangle) :
    X.toPartition.parts.toFinset.card = 1 := by
  rw [toPartition_parts, Multiset.toFinset_replicate, ite_eq_right X.rows_pos.ne',
    Finset.card_singleton]

/-! ### Vertical gluing of two rectangles -/

private lemma replicate_append_sortedGE {a b : Rectangle} (h : b.cols ≤ a.cols) :
    (List.replicate a.rows a.cols ++ List.replicate b.rows b.cols).SortedGE := by
  refine (List.pairwise_append.mpr ⟨(List.pairwise_replicate (R := (· ≥ ·))).mpr (Or.inr le_rfl),
    (List.pairwise_replicate (R := (· ≥ ·))).mpr (Or.inr le_rfl), ?_⟩).sortedGE
  intro x hx y hy
  rw [(List.mem_replicate.mp hx).2, (List.mem_replicate.mp hy).2]
  exact h

/-- Vertical gluing of two rectangles `X` and `Y`, placing the rectangle with more columns on
top (and preserving the diagram when `X.cols = Y.cols`). -/
def glueYoungDiagram (X Y : Rectangle) : YoungDiagram :=
  if h : Y.cols ≤ X.cols then
    YoungDiagram.ofRowLens (List.replicate X.rows X.cols ++ List.replicate Y.rows Y.cols)
      (by exact replicate_append_sortedGE h)
  else
    YoungDiagram.ofRowLens (List.replicate Y.rows Y.cols ++ List.replicate X.rows X.cols)
      (by exact replicate_append_sortedGE (Nat.le_of_not_ge h))

/-- Row lengths of `glueYoungDiagram X Y`. -/
theorem glueYoungDiagram_rowLens (X Y : Rectangle) :
    (glueYoungDiagram X Y).rowLens =
      if Y.cols ≤ X.cols then
        List.replicate X.rows X.cols ++ List.replicate Y.rows Y.cols
      else
        List.replicate Y.rows Y.cols ++ List.replicate X.rows X.cols := by
  by_cases h : Y.cols ≤ X.cols
  · rw [glueYoungDiagram, dite_eq_left h, ite_eq_left h]
    refine YoungDiagram.rowLens_ofRowLens_eq_self fun z hz ↦ ?_
    rcases List.mem_append.mp hz with hz | hz
    · exact (List.mem_replicate.mp hz).2 ▸ X.cols_pos
    · exact (List.mem_replicate.mp hz).2 ▸ Y.cols_pos
  · rw [glueYoungDiagram, dite_eq_right h, ite_eq_right h]
    refine YoungDiagram.rowLens_ofRowLens_eq_self fun z hz ↦ ?_
    rcases List.mem_append.mp hz with hz | hz
    · exact (List.mem_replicate.mp hz).2 ▸ Y.cols_pos
    · exact (List.mem_replicate.mp hz).2 ▸ X.cols_pos

/-- Row lengths of `glueYoungDiagram X Y` when `Y.cols ≤ X.cols`. -/
theorem glueYoungDiagram_rowLens_of_le {X Y : Rectangle} (h : Y.cols ≤ X.cols) :
    (glueYoungDiagram X Y).rowLens =
      List.replicate X.rows X.cols ++ List.replicate Y.rows Y.cols := by
  rw [glueYoungDiagram_rowLens, ite_eq_left h]

/-- Row lengths of `glueYoungDiagram X Y` when `X.cols < Y.cols`. -/
theorem glueYoungDiagram_rowLens_of_lt {X Y : Rectangle} (h : X.cols < Y.cols) :
    (glueYoungDiagram X Y).rowLens =
      List.replicate Y.rows Y.cols ++ List.replicate X.rows X.cols := by
  rw [glueYoungDiagram_rowLens, ite_eq_right (Nat.not_le_of_gt h)]

/-- Vertical gluing of two rectangles is commutative. -/
theorem glueYoungDiagram_comm (X Y : Rectangle) :
    glueYoungDiagram X Y = glueYoungDiagram Y X := by
  apply YoungDiagram.equivListRowLens.injective
  ext1
  change (glueYoungDiagram X Y).rowLens = (glueYoungDiagram Y X).rowLens
  rw [glueYoungDiagram_rowLens, glueYoungDiagram_rowLens]
  rcases lt_trichotomy X.cols Y.cols with hlt | heq | hgt
  · rw [ite_eq_right (Nat.not_le_of_gt hlt), ite_eq_left hlt.le]
  · rw [ite_eq_left heq.ge, ite_eq_left heq.le, heq, ← List.replicate_add,
      ← List.replicate_add, add_comm]
  · rw [ite_eq_left hgt.le, ite_eq_right (Nat.not_le_of_gt hgt)]

/-- The number of cells in `glueYoungDiagram X Y` is `X.area + Y.area`. -/
@[simp]
theorem glueYoungDiagram_card (X Y : Rectangle) :
    (glueYoungDiagram X Y).card = X.area + Y.area := by
  rw [← YoungDiagram.sum_rowLens_eq_card, glueYoungDiagram_rowLens]
  split_ifs
  · simp [List.sum_replicate, area_def]
  · simp [List.sum_replicate, area_def, add_comm]

/-- When `X` and `Y` have different column counts, the partition corresponding to
`glueYoungDiagram X Y` has exactly two distinct part sizes. -/
theorem glueYoungDiagram_parts_card_eq_two {X Y : Rectangle} (h : X.cols ≠ Y.cols) :
    ((glueYoungDiagram X Y).toPartition (glueYoungDiagram_card X Y)).parts.toFinset.card = 2 := by
  rw [YoungDiagram.toPartition_parts, glueYoungDiagram_rowLens]
  split_ifs
  · rw [← Multiset.coe_add, Multiset.coe_replicate, Multiset.coe_replicate,
      Multiset.toFinset_add, Multiset.toFinset_replicate, Multiset.toFinset_replicate,
      ite_eq_right X.rows_pos.ne', ite_eq_right Y.rows_pos.ne', Finset.union_singleton,
      Finset.card_pair h.symm]
  · rw [← Multiset.coe_add, Multiset.coe_replicate, Multiset.coe_replicate,
      Multiset.toFinset_add, Multiset.toFinset_replicate, Multiset.toFinset_replicate,
      ite_eq_right Y.rows_pos.ne', ite_eq_right X.rows_pos.ne', Finset.union_singleton,
      Finset.card_pair h]

/-- When `X` and `Y` have equal column counts, the partition corresponding to
`glueYoungDiagram X Y` has one distinct part size. -/
theorem glueYoungDiagram_parts_card_eq_one {X Y : Rectangle} (h : X.cols = Y.cols) :
    ((glueYoungDiagram X Y).toPartition (glueYoungDiagram_card X Y)).parts.toFinset.card = 1 := by
  rw [YoungDiagram.toPartition_parts, glueYoungDiagram_rowLens_of_le h.ge, h,
    ← List.replicate_add, Multiset.coe_replicate, Multiset.toFinset_replicate,
    ite_eq_right (Nat.add_pos_left X.rows_pos Y.rows).ne', Finset.card_singleton]

private lemma gluePairInjective_of_lt {X₁ Y₁ X₂ Y₂ : Rectangle}
    (h₁ : Y₁.cols < X₁.cols) (h₂ : Y₂.cols < X₂.cols)
    (heq : glueYoungDiagram X₁ Y₁ = glueYoungDiagram X₂ Y₂) :
    X₁ = X₂ ∧ Y₁ = Y₂ := by
  have hrl : (glueYoungDiagram X₁ Y₁).rowLens = (glueYoungDiagram X₂ Y₂).rowLens :=
    congrArg YoungDiagram.rowLens heq
  rw [glueYoungDiagram_rowLens_of_le h₁.le, glueYoungDiagram_rowLens_of_le h₂.le] at hrl
  have hfin : ({Y₁.cols, X₁.cols} : Finset ℕ) = {Y₂.cols, X₂.cols} := by
    have hts := congrArg (fun l : List ℕ ↦ (l : Multiset ℕ).toFinset) hrl
    simpa [← Multiset.coe_add, Multiset.coe_replicate, Multiset.toFinset_add,
      Multiset.toFinset_replicate, X₁.rows_pos.ne', Y₁.rows_pos.ne',
      X₂.rows_pos.ne', Y₂.rows_pos.ne', Finset.union_singleton] using hts
  have hcolsX : X₁.cols = X₂.cols := by
    have hm1 : ({Y₁.cols, X₁.cols} : Finset ℕ).max' (by simp) = max Y₁.cols X₁.cols := by
      simp [Finset.max'_insert]
    have hm2 : ({Y₂.cols, X₂.cols} : Finset ℕ).max' (by simp) = max Y₂.cols X₂.cols := by
      simp [Finset.max'_insert]
    have hmax : max Y₁.cols X₁.cols = max Y₂.cols X₂.cols := by
      rw [← hm1, ← hm2]
      congr 1
    rwa [max_eq_right h₁.le, max_eq_right h₂.le] at hmax
  have hcolsY : Y₁.cols = Y₂.cols := by
    have hm1 : ({Y₁.cols, X₁.cols} : Finset ℕ).min' (by simp) = min Y₁.cols X₁.cols := by
      simp [Finset.min'_insert]
    have hm2 : ({Y₂.cols, X₂.cols} : Finset ℕ).min' (by simp) = min Y₂.cols X₂.cols := by
      simp [Finset.min'_insert]
    have hmin : min Y₁.cols X₁.cols = min Y₂.cols X₂.cols := by
      rw [← hm1, ← hm2]
      congr 1
    rwa [min_eq_left h₁.le, min_eq_left h₂.le] at hmin
  have hcnt := congrArg (List.count X₁.cols) hrl
  simp only [List.count_append, List.count_replicate, beq_iff_eq, ← hcolsX, ↓reduceIte] at hcnt
  rw [ite_eq_right h₁.ne, ite_eq_right (hcolsX.symm ▸ h₂.ne), add_zero, add_zero] at hcnt
  have hlen := congrArg List.length hrl
  simp only [List.length_append, List.length_replicate] at hlen
  have hrowsY : Y₁.rows = Y₂.rows := by omega
  exact ⟨Rectangle.ext hcnt hcolsX, Rectangle.ext hrowsY hcolsY⟩

/-- Vertical gluing is injective on unordered pairs of rectangles with distinct widths. -/
theorem gluePairInjective {X₁ Y₁ X₂ Y₂ : Rectangle}
    (h₁ : X₁.cols ≠ Y₁.cols) (h₂ : X₂.cols ≠ Y₂.cols)
    (heq : glueYoungDiagram X₁ Y₁ = glueYoungDiagram X₂ Y₂) :
    s(X₁, Y₁) = s(X₂, Y₂) := by
  rcases lt_or_gt_of_ne h₁ with hlt₁ | hgt₁ <;> rcases lt_or_gt_of_ne h₂ with hlt₂ | hgt₂
  · rw [glueYoungDiagram_comm X₁ Y₁, glueYoungDiagram_comm X₂ Y₂] at heq
    obtain ⟨rfl, rfl⟩ := gluePairInjective_of_lt hlt₁ hlt₂ heq
    rfl
  · rw [glueYoungDiagram_comm X₁ Y₁] at heq
    obtain ⟨rfl, rfl⟩ := gluePairInjective_of_lt hlt₁ hgt₂ heq
    exact Sym2.eq_swap
  · rw [glueYoungDiagram_comm X₂ Y₂] at heq
    obtain ⟨rfl, rfl⟩ := gluePairInjective_of_lt hgt₁ hlt₂ heq
    exact Sym2.eq_swap
  · obtain ⟨rfl, rfl⟩ := gluePairInjective_of_lt hgt₁ hgt₂ heq
    rfl

/-- Symmetric gluing map `Sym2 Rectangle → YoungDiagram`. -/
def glueSym2 : Sym2 Rectangle → YoungDiagram :=
  Sym2.lift ⟨glueYoungDiagram, glueYoungDiagram_comm⟩

@[simp]
theorem glueSym2_mk (X Y : Rectangle) : glueSym2 s(X, Y) = glueYoungDiagram X Y :=
  rfl

end Rectangle

/-! ### Young-diagram witnesses -/

/-- Young diagram for the partition `(3, 3, 3, 3)` of `12`. -/
def young12 : YoungDiagram :=
  (Rectangle.mk 4 3 (by omega) (by omega)).toYoungDiagram

/-- `young12` has `12` cells. -/
theorem young12_card : young12.card = 12 := by
  rw [young12, Rectangle.toYoungDiagram_card, Rectangle.area_def]
  norm_num

/-- The partition associated to `young12` is `(3, 3, 3, 3)`. -/
theorem young12_parts : (young12.toPartition young12_card).parts = {3, 3, 3, 3} := by
  rw [YoungDiagram.toPartition_parts, young12, Rectangle.toYoungDiagram_rowLens]
  rfl

/-- Young diagram for the partition `(5, 5, 5, 2, 2)` of `19`. -/
def young19 : YoungDiagram :=
  Rectangle.glueYoungDiagram ⟨3, 5, by omega, by omega⟩ ⟨2, 2, by omega, by omega⟩

/-- `young19` has `19` cells. -/
theorem young19_card : young19.card = 19 := by
  rw [young19, Rectangle.glueYoungDiagram_card, Rectangle.area_def, Rectangle.area_def]
  norm_num

/-- The partition associated to `young19` is `(5, 5, 5, 2, 2)`. -/
theorem young19_parts : (young19.toPartition young19_card).parts = {5, 5, 5, 2, 2} := by
  rw [YoungDiagram.toPartition_parts, young19,
    Rectangle.glueYoungDiagram_rowLens_of_le (by omega : 2 ≤ 5)]
  rfl

/-! ### Equivalence between two-part-size partitions and distinct-width rectangle pairs -/

/-- The glued Young diagram of a pair in the `distinctCols` domain has `N` cells. -/
theorem glueSym2_card_eq {N : ℕ} {s : Sym2 Rectangle}
    (hs : Sym2.lift ⟨fun X Y ↦ X.cols ≠ Y.cols ∧ X.area + Y.area = N,
      by intro a b; simp [ne_comm, add_comm]⟩ s) :
    (Rectangle.glueSym2 s).card = N := by
  induction s using Sym2.ind with
  | _ X Y =>
    rw [Rectangle.glueSym2_mk, Rectangle.glueYoungDiagram_card]
    exact hs.2

/-- The partition of a glued pair of distinct-width rectangles has two distinct part sizes. -/
theorem glueSym2_parts_card_eq_two {N : ℕ} {s : Sym2 Rectangle}
    (hs : Sym2.lift ⟨fun X Y ↦ X.cols ≠ Y.cols ∧ X.area + Y.area = N,
      by intro a b; simp [ne_comm, add_comm]⟩ s) :
    ((Rectangle.glueSym2 s).toPartition (glueSym2_card_eq hs)).parts.toFinset.card = 2 := by
  induction s using Sym2.ind with
  | _ X Y =>
    exact Rectangle.glueYoungDiagram_parts_card_eq_two hs.1

private lemma max'_gt_min'_of_card_two {S : Finset ℕ} (hcard : S.card = 2) :
    S.min' (Finset.card_pos.mp (Nat.lt_of_lt_of_eq (Nat.succ_pos 1) hcard.symm)) <
      S.max' (Finset.card_pos.mp (Nat.lt_of_lt_of_eq (Nat.succ_pos 1) hcard.symm)) := by
  have hne : S.Nonempty :=
    Finset.card_pos.mp (Nat.lt_of_lt_of_eq (Nat.succ_pos 1) hcard.symm)
  by_contra! hle
  have hsub : S ⊆ {S.max' hne} := fun x hx ↦ by
    have hx_le : x ≤ S.max' hne := Finset.le_max' S x hx
    have hx_ge : S.min' hne ≤ x := Finset.min'_le S x hx
    rw [Finset.mem_singleton]
    omega
  have := Finset.card_le_card hsub
  simp [hcard] at this

private lemma toFinset_eq_pair_of_card_two {S : Finset ℕ} (hcard : S.card = 2) :
    S = {S.max' (Finset.card_pos.mp (Nat.lt_of_lt_of_eq (Nat.succ_pos 1) hcard.symm)),
      S.min' (Finset.card_pos.mp (Nat.lt_of_lt_of_eq (Nat.succ_pos 1) hcard.symm))} := by
  have hne : S.Nonempty :=
    Finset.card_pos.mp (Nat.lt_of_lt_of_eq (Nat.succ_pos 1) hcard.symm)
  have hlt : S.min' hne < S.max' hne := max'_gt_min'_of_card_two hcard
  refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.max'_mem S hne
    · exact Finset.min'_mem S hne
  · rw [Finset.card_pair hlt.ne', hcard]

/-- Equivalence between partitions of `N` with exactly two part sizes and unordered pairs of
rectangles with distinct column counts whose areas sum to `N`. -/
def twoPartPartitions_equiv_distinctCols_sym2 (N : ℕ) :
    {p : Nat.Partition N // p.parts.toFinset.card = 2} ≃
      {s : Sym2 Rectangle //
        Sym2.lift ⟨fun X Y ↦ X.cols ≠ Y.cols ∧ X.area + Y.area = N,
          by intro a b; simp [ne_comm, add_comm]⟩ s} where
  toFun p :=
    let hne : p.1.parts.toFinset.Nonempty :=
      Finset.card_pos.mp (Nat.lt_of_lt_of_eq (Nat.succ_pos 1) p.2.symm)
    let n₁ := p.1.parts.toFinset.max' hne
    let n₂ := p.1.parts.toFinset.min' hne
    let hn₁_mem : n₁ ∈ p.1.parts := Multiset.mem_toFinset.mp (Finset.max'_mem _ hne)
    let hn₂_mem : n₂ ∈ p.1.parts := Multiset.mem_toFinset.mp (Finset.min'_mem _ hne)
    let X₁ : Rectangle :=
      ⟨p.1.parts.count n₁, n₁, Multiset.count_pos.mpr hn₁_mem, p.1.parts_pos hn₁_mem⟩
    let X₂ : Rectangle :=
      ⟨p.1.parts.count n₂, n₂, Multiset.count_pos.mpr hn₂_mem, p.1.parts_pos hn₂_mem⟩
    ⟨s(X₁, X₂), by
      have hlt : n₂ < n₁ := max'_gt_min'_of_card_two p.2
      have hset : p.1.parts.toFinset = {n₁, n₂} := toFinset_eq_pair_of_card_two p.2
      have hrep := parts_eq_two_replicate p.1 n₁ n₂ hlt.ne' hset
      have hsum : X₁.area + X₂.area = N := by
        have hs := p.1.parts_sum
        rw [hrep, Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_replicate,
          smul_eq_mul, smul_eq_mul] at hs
        exact hs
      exact ⟨hlt.ne', hsum⟩⟩
  invFun s :=
    ⟨(Rectangle.glueSym2 s.1).toPartition (glueSym2_card_eq s.2),
      glueSym2_parts_card_eq_two s.2⟩
  left_inv p := by
    ext1
    apply Nat.Partition.ext
    dsimp only
    rw [YoungDiagram.toPartition_parts, Rectangle.glueSym2_mk]
    have hne : p.1.parts.toFinset.Nonempty :=
      Finset.card_pos.mp (Nat.lt_of_lt_of_eq (Nat.succ_pos 1) p.2.symm)
    have hlt : p.1.parts.toFinset.min' hne < p.1.parts.toFinset.max' hne :=
      max'_gt_min'_of_card_two p.2
    rw [Rectangle.glueYoungDiagram_rowLens_of_le hlt.le, ← Multiset.coe_add,
      Multiset.coe_replicate, Multiset.coe_replicate]
    exact (parts_eq_two_replicate p.1 _ _ hlt.ne' (toFinset_eq_pair_of_card_two p.2)).symm
  right_inv s := by
    rcases s with ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ X Y =>
      ext1
      dsimp only
      let p : {p : Nat.Partition N // p.parts.toFinset.card = 2} :=
        ⟨(Rectangle.glueSym2 s(X, Y)).toPartition (glueSym2_card_eq hs),
          glueSym2_parts_card_eq_two hs⟩
      let hne : p.1.parts.toFinset.Nonempty :=
        Finset.card_pos.mp (Nat.lt_of_lt_of_eq (Nat.succ_pos 1) p.2.symm)
      let n₁ := p.1.parts.toFinset.max' hne
      let n₂ := p.1.parts.toFinset.min' hne
      let hn₁_mem : n₁ ∈ p.1.parts := Multiset.mem_toFinset.mp (Finset.max'_mem _ hne)
      let hn₂_mem : n₂ ∈ p.1.parts := Multiset.mem_toFinset.mp (Finset.min'_mem _ hne)
      let X₁ : Rectangle :=
        ⟨p.1.parts.count n₁, n₁, Multiset.count_pos.mpr hn₁_mem, p.1.parts_pos hn₁_mem⟩
      let X₂ : Rectangle :=
        ⟨p.1.parts.count n₂, n₂, Multiset.count_pos.mpr hn₂_mem, p.1.parts_pos hn₂_mem⟩
      have hlt : n₂ < n₁ := max'_gt_min'_of_card_two p.2
      have hrep := parts_eq_two_replicate p.1 n₁ n₂ hlt.ne' (toFinset_eq_pair_of_card_two p.2)
      have hglue_eq : Rectangle.glueYoungDiagram X₁ X₂ = Rectangle.glueYoungDiagram X Y := by
        have hp_parts :
            ((Rectangle.glueYoungDiagram X₁ X₂).toPartition
              (Rectangle.glueYoungDiagram_card X₁ X₂)).parts = p.1.parts := by
          rw [YoungDiagram.toPartition_parts,
            Rectangle.glueYoungDiagram_rowLens_of_le hlt.le, ← Multiset.coe_add,
            Multiset.coe_replicate, Multiset.coe_replicate]
          exact hrep.symm
        have hsum : X₁.area + X₂.area = N := by
          have hps := p.1.parts_sum
          rw [hrep, Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_replicate,
            smul_eq_mul, smul_eq_mul] at hps
          exact hps
        have hpeq : (Rectangle.glueYoungDiagram X₁ X₂).toPartition
            (by rw [Rectangle.glueYoungDiagram_card, hsum]) = p.1 :=
          Nat.Partition.ext hp_parts
        have hdiag := congrArg YoungDiagram.ofPartition hpeq
        rw [YoungDiagram.ofPartition_toPartition, YoungDiagram.ofPartition_toPartition,
          Rectangle.glueSym2_mk] at hdiag
        exact hdiag
      exact Rectangle.gluePairInjective hlt.ne' hs.1 hglue_eq

@[simp]
theorem twoPartPartitions_equiv_distinctCols_sym2_apply_coe (N : ℕ)
    (p : {p : Nat.Partition N // p.parts.toFinset.card = 2}) :
    (twoPartPartitions_equiv_distinctCols_sym2 N p).1 =
      s(⟨p.1.parts.count (p.1.parts.toFinset.max'
            (Finset.card_pos.mp (Nat.lt_of_lt_of_eq (Nat.succ_pos 1) p.2.symm))),
          p.1.parts.toFinset.max'
            (Finset.card_pos.mp (Nat.lt_of_lt_of_eq (Nat.succ_pos 1) p.2.symm)),
          Multiset.count_pos.mpr (Multiset.mem_toFinset.mp (Finset.max'_mem _
            (Finset.card_pos.mp (Nat.lt_of_lt_of_eq (Nat.succ_pos 1) p.2.symm)))),
          p.1.parts_pos (Multiset.mem_toFinset.mp (Finset.max'_mem _
            (Finset.card_pos.mp (Nat.lt_of_lt_of_eq (Nat.succ_pos 1) p.2.symm))))⟩,
        ⟨p.1.parts.count (p.1.parts.toFinset.min'
            (Finset.card_pos.mp (Nat.lt_of_lt_of_eq (Nat.succ_pos 1) p.2.symm))),
          p.1.parts.toFinset.min'
            (Finset.card_pos.mp (Nat.lt_of_lt_of_eq (Nat.succ_pos 1) p.2.symm)),
          Multiset.count_pos.mpr (Multiset.mem_toFinset.mp (Finset.min'_mem _
            (Finset.card_pos.mp (Nat.lt_of_lt_of_eq (Nat.succ_pos 1) p.2.symm)))),
          p.1.parts_pos (Multiset.mem_toFinset.mp (Finset.min'_mem _
            (Finset.card_pos.mp (Nat.lt_of_lt_of_eq (Nat.succ_pos 1) p.2.symm))))⟩) :=
  rfl

@[simp]
theorem twoPartPartitions_equiv_distinctCols_sym2_symm_apply_coe (N : ℕ)
    (s : {s : Sym2 Rectangle //
      Sym2.lift ⟨fun X Y ↦ X.cols ≠ Y.cols ∧ X.area + Y.area = N,
        by intro a b; simp [ne_comm, add_comm]⟩ s}) :
    ((twoPartPartitions_equiv_distinctCols_sym2 N).symm s).1 =
      (Rectangle.glueSym2 s.1).toPartition (glueSym2_card_eq s.2) :=
  rfl

/-- Applying `(twoPartPartitions_equiv_distinctCols_sym2 N).symm` to an unordered pair
`s(X, Y)` returns the partition of `Rectangle.glueYoungDiagram X Y`. -/
theorem twoPartPartitions_equiv_distinctCols_sym2_symm_apply_mk (N : ℕ)
    (X Y : Rectangle) (h : X.cols ≠ Y.cols ∧ X.area + Y.area = N) :
    ((twoPartPartitions_equiv_distinctCols_sym2 N).symm ⟨s(X, Y), h⟩).1 =
      (Rectangle.glueYoungDiagram X Y).toPartition
        (by rw [Rectangle.glueYoungDiagram_card]; exact h.2) :=
  rfl

/-- Applying `twoPartPartitions_equiv_distinctCols_sym2 N` to a partition built from rectangles
`X` and `Y` returns `s(X, Y)`. -/
theorem twoPartPartitions_equiv_distinctCols_sym2_apply_eq_mk {N : ℕ}
    (p : {p : Nat.Partition N // p.parts.toFinset.card = 2}) {X Y : Rectangle}
    (hparts : p.1.parts = Multiset.replicate X.rows X.cols + Multiset.replicate Y.rows Y.cols) :
    (twoPartPartitions_equiv_distinctCols_sym2 N p).1 = s(X, Y) := by
  have hcols : X.cols ≠ Y.cols := by
    intro heq
    have hcard := p.2
    rw [hparts, heq, ← Multiset.replicate_add, Multiset.toFinset_replicate,
      ite_eq_right (Nat.add_pos_left X.rows_pos Y.rows).ne', Finset.card_singleton] at hcard
    omega
  have harea : X.area + Y.area = N := by
    have hsum := p.1.parts_sum
    rw [hparts, Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_replicate,
      smul_eq_mul, smul_eq_mul] at hsum
    exact hsum
  have hs : ((twoPartPartitions_equiv_distinctCols_sym2 N).symm ⟨s(X, Y), ⟨hcols, harea⟩⟩) = p := by
    ext1
    apply Nat.Partition.ext
    rw [twoPartPartitions_equiv_distinctCols_sym2_symm_apply_mk, YoungDiagram.toPartition_parts,
      Rectangle.glueYoungDiagram_rowLens]
    split_ifs
    · rw [← Multiset.coe_add, Multiset.coe_replicate, Multiset.coe_replicate, hparts]
    · rw [← Multiset.coe_add, Multiset.coe_replicate, Multiset.coe_replicate, hparts, add_comm]
  exact congrArg Subtype.val ((Equiv.eq_symm_apply _).mp hs.symm)

end Papers.arxiv_2604_25394
