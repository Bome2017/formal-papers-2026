module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debattam Das, Krishnendu Gongopadhyay,
   Khushi Mishra, "Combinatorial Structure of Inert and Ambiguous Classes in Modular Group",
   arXiv:2602.19176 (v1), https://arxiv.org/abs/2602.19176. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Papers.arxiv_2602_19176.HyperbolicRoots
public import Papers.arxiv_2602_19176.InertDivisors

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Set.Card

/-!
# Exact Enumeration of Inert and Primitive Inert Conjugacy Classes

Same-`2`-power divisor family `W'^m_t`, pure anti-periodic sequence sets
`T_{2t, m} \ ⋃_{k ∈ W'^m_t \ {m}} T_{2t, k}`, `(2 * m)`-to-`1` cyclic-shift orbit bijection onto
inert conjugacy classes, exact counting formulas for `|ℐ_{4t}|` (Theorem 2.9) and `|ℐ^p_{4t}|`
(Corollary 2.10), the `t = 3` worked example, and bounds for asymptotic enumeration from Section 2
of `arXiv:2602.19176v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_19176.sameTwoPowDivisors`,
  `Papers.arxiv_2602_19176.mem_sameTwoPowDivisors_iff_odd_div`,
  `Papers.arxiv_2602_19176.sameTwoPowDivisors_two_pow`: same-`2`-power divisor family `W'^m_t`.
* `Papers.arxiv_2602_19176.pureAntiPeriodicSeqs`,
  `Papers.arxiv_2602_19176.mem_pureAntiPeriodicSeqs_iff`,
  `Papers.arxiv_2602_19176.card_pureAntiPeriodicSeqs`: pure anti-periodic sequences with
  minimal period `2 * m` and disjoint partition of `T_{2t}`.
* `Papers.arxiv_2602_19176.deltaShift_eq_deltaShift_iff`,
  `Papers.arxiv_2602_19176.inertClassesAt`,
  `Papers.arxiv_2602_19176.pureAntiPeriodicSeqsEquiv`: cyclic-shift periodicity and the
  `(2 * m)`-fold orbit bijection.
* `Papers.arxiv_2602_19176.thm_2_9_card_inertClassesExact`,
  `Papers.arxiv_2602_19176.thm_2_9_card_inertClassesExact_real`,
  `Papers.arxiv_2602_19176.cor_2_10_card_primInertClassesExact`,
  `Papers.arxiv_2602_19176.cor_2_10_two_pow`,
  `Papers.arxiv_2602_19176.example_t3_inert`: Theorem 2.9, Corollary 2.10, and `t = 3` example.
* `Papers.arxiv_2602_19176.card_inertClassesExact_le_sum_divisors`,
  `Papers.arxiv_2602_19176.card_inertClassesExact_ge_real`,
  `Papers.arxiv_2602_19176.card_primInertClassesExact_le_real`,
  `Papers.arxiv_2602_19176.card_primInertClassesExact_ge_real`: asymptotic bounds.

## Source correspondence

* `main.tex` (`arXiv:2602.19176v1`, Section 2, lines 597–702,
  731–738, 776–779): Theorem 2.9 (`\label{2.9}`), Corollary 2.10 (`\label{2.10}`), Example
  `t = 3`, and cardinality bounds.
-/

public section

namespace Papers.arxiv_2602_19176

open scoped MatrixGroups

/-! ### Finite-set cardinality utilities -/

private lemma natCard_eq_toFinset_card {α : Type*} {s : Set α} (hs : s.Finite) :
    Nat.card s = hs.toFinset.card := by
  classical
  have : Fintype s := hs.fintype
  rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
  congr 1; ext x; simp

private lemma natCard_sdiff_add_natCard {α : Type*} {A B : Set α} (hBA : B ⊆ A)
    (hA : A.Finite) : Nat.card ↥(A \ B) + Nat.card ↥B = Nat.card ↥A := by
  classical
  have hB : B.Finite := hA.subset hBA
  have hD : (A \ B).Finite := hA.sdiff
  rw [natCard_eq_toFinset_card hD, natCard_eq_toFinset_card hB, natCard_eq_toFinset_card hA]
  have hunion : hD.toFinset ∪ hB.toFinset = hA.toFinset := by
    ext x; simp only [Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_sdiff]
    exact ⟨fun h ↦ h.elim And.left (fun hb ↦ hBA hb), fun ha ↦ by tauto⟩
  have hdisj : Disjoint hD.toFinset hB.toFinset := Finset.disjoint_left.mpr fun x h1 h2 ↦ by
    rw [Set.Finite.mem_toFinset] at h1 h2; exact h1.2 h2
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

private lemma natCard_biUnion_finset {α ι : Type*} (s : Finset ι) (f : ι → Set α)
    (hdisj : Set.PairwiseDisjoint (↑s : Set ι) f) (hfin : ∀ i ∈ s, (f i).Finite) :
    Nat.card ↥(⋃ i ∈ s, f i) = ∑ i ∈ s, Nat.card ↥(f i) := by
  classical
  have hU : (⋃ i ∈ s, f i).Finite := s.finite_toSet.biUnion hfin
  have hEq : hU.toFinset = s.attach.biUnion fun i ↦ (hfin i.1 i.2).toFinset := by
    ext x; simp [Set.mem_iUnion]
  rw [natCard_eq_toFinset_card hU, hEq, Finset.card_biUnion, ← Finset.sum_attach s]
  · exact Finset.sum_congr rfl fun i _ ↦ (natCard_eq_toFinset_card (hfin i.1 i.2)).symm
  · refine fun i _ j _ hne ↦ Finset.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
    rw [Set.Finite.mem_toFinset] at hx1 hx2
    exact Set.disjoint_left.mp (hdisj i.2 j.2 (fun h ↦ hne (Subtype.ext h))) hx1 hx2

private lemma natCard_biUnion_finset_le {α ι : Type*} (s : Finset ι) (f : ι → Set α)
    (hfin : ∀ i ∈ s, (f i).Finite) :
    Nat.card ↥(⋃ i ∈ s, f i) ≤ ∑ i ∈ s, Nat.card ↥(f i) := by
  classical
  have hU : (⋃ i ∈ s, f i).Finite := s.finite_toSet.biUnion hfin
  have hEq : hU.toFinset = s.attach.biUnion fun i ↦ (hfin i.1 i.2).toFinset := by
    ext x; simp [Set.mem_iUnion]
  rw [natCard_eq_toFinset_card hU, hEq]
  refine Finset.card_biUnion_le.trans ?_
  rw [← Finset.sum_attach s (fun i ↦ Nat.card ↥(f i))]
  exact Finset.sum_le_sum fun i _ ↦ (natCard_eq_toFinset_card (hfin i.1 i.2)).ge

/-! ### Same-`2`-power divisor family `W'^m_t` and pure anti-periodic sets -/

/-- The family `W'^m_t` of divisors `k ∣ m` sharing the exact `2`-adic valuation of `m`. -/
def sameTwoPowDivisors (m : ℕ) : Finset ℕ :=
  m.divisors.filter fun k ↦ k.factorization 2 = m.factorization 2

/-- Definitional unfolding of `sameTwoPowDivisors`. -/
theorem sameTwoPowDivisors_def (m : ℕ) :
    sameTwoPowDivisors m =
      m.divisors.filter fun k ↦ k.factorization 2 = m.factorization 2 := by rfl

/-- Membership in `sameTwoPowDivisors m`. -/
@[simp, grind =]
theorem mem_sameTwoPowDivisors_iff {m k : ℕ} :
    k ∈ sameTwoPowDivisors m ↔ k ∣ m ∧ m ≠ 0 ∧ k.factorization 2 = m.factorization 2 := by
  rw [sameTwoPowDivisors_def, Finset.mem_filter, Nat.mem_divisors]; tauto

/-- Membership in `sameTwoPowDivisors m` when `1 ≤ m`. -/
theorem mem_sameTwoPowDivisors_iff_of_pos {m k : ℕ} (hm : 1 ≤ m) :
    k ∈ sameTwoPowDivisors m ↔ k ∣ m ∧ k.factorization 2 = m.factorization 2 := by
  simp [show m ≠ 0 by omega]

/-- Characterization of `sameTwoPowDivisors m` (`1 ≤ m`) via odd quotient `Odd (m / k)`. -/
theorem mem_sameTwoPowDivisors_iff_odd_div {m k : ℕ} (hm : 1 ≤ m) :
    k ∈ sameTwoPowDivisors m ↔ k ∣ m ∧ Odd (m / k) := by
  rw [mem_sameTwoPowDivisors_iff_of_pos hm]
  have hmul : ∀ {k : ℕ}, k ∣ m →
      2 ^ k.factorization 2 * (oddPart k * (m / k)) = 2 ^ m.factorization 2 * oddPart m :=
    fun {k} hk ↦ by
      calc 2 ^ k.factorization 2 * (oddPart k * (m / k))
          = (2 ^ k.factorization 2 * oddPart k) * (m / k) := by ring
        _ = k * (m / k) := by rw [two_pow_mul_oddPart]
        _ = m := Nat.mul_div_cancel' hk
        _ = 2 ^ m.factorization 2 * oddPart m := (two_pow_mul_oddPart m).symm
  refine ⟨fun ⟨hk, hfac⟩ ↦ ⟨hk, ?_⟩, fun ⟨hk, hodd⟩ ↦ ⟨hk, ?_⟩⟩
  · have h := hmul hk; rw [hfac] at h
    have hodd_eq := Nat.eq_of_mul_eq_mul_left (pow_pos (by decide) _) h
    exact ((dvd_oddPart_iff hm).mp ⟨oddPart k, by rw [← hodd_eq, mul_comm]⟩).2
  · exact (two_pow_mul_odd_eq_iff
      ((odd_oddPart (Nat.pos_of_dvd_of_pos hk hm)).mul hodd) (odd_oddPart hm)).mp (hmul hk) |>.1

/-- For `1 ≤ m`, `m ∈ sameTwoPowDivisors m`. -/
theorem self_mem_sameTwoPowDivisors {m : ℕ} (hm : 1 ≤ m) : m ∈ sameTwoPowDivisors m :=
  (mem_sameTwoPowDivisors_iff_of_pos hm).mpr ⟨dvd_rfl, rfl⟩

/-- `sameTwoPowDivisors m` is a subset of `m.divisors`. -/
theorem sameTwoPowDivisors_subset_divisors (m : ℕ) : sameTwoPowDivisors m ⊆ m.divisors :=
  fun _ hk ↦ (Finset.mem_filter.mp (sameTwoPowDivisors_def m ▸ hk)).1

/-- `(sameTwoPowDivisors m).erase m` is a subset of `m.properDivisors`. -/
theorem erase_sameTwoPowDivisors_subset_properDivisors (m : ℕ) :
    (sameTwoPowDivisors m).erase m ⊆ m.properDivisors := by
  intro k hk
  rcases mem_sameTwoPowDivisors_iff.mp (Finset.mem_erase.mp hk).2 with ⟨hk_dvd, hm0, _⟩
  exact Nat.mem_properDivisors.mpr ⟨hk_dvd,
    lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hk_dvd) (Finset.mem_erase.mp hk).1⟩

/-- For any power of two `2 ^ l`, `sameTwoPowDivisors (2 ^ l) = {2 ^ l}`. -/
@[simp]
theorem sameTwoPowDivisors_two_pow (l : ℕ) : sameTwoPowDivisors (2 ^ l) = {2 ^ l} := by
  ext k
  rw [Finset.mem_singleton, mem_sameTwoPowDivisors_iff_of_pos (Nat.one_le_pow l 2 (by decide))]
  refine ⟨fun ⟨hk, hfac⟩ ↦ ?_, fun h ↦ h ▸ ⟨dvd_rfl, rfl⟩⟩
  obtain ⟨i, _, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hk
  have h1 : (2 ^ i).factorization 2 = i := by
    rw [Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
  have h2 : (2 ^ l).factorization 2 = l := by
    rw [Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
  rw [show i = l by omega]

/-- For any power of two `2 ^ l`, `(sameTwoPowDivisors (2 ^ l)).erase (2 ^ l) = ∅`. -/
theorem erase_sameTwoPowDivisors_two_pow (l : ℕ) :
    (sameTwoPowDivisors (2 ^ l)).erase (2 ^ l) = ∅ := by simp

/-- The pure `m`-anti-periodic subset `T_{2t, m} \ ⋃_{k ∈ W'^m_t \ {m}} T_{2t, k}`. -/
def pureAntiPeriodicSeqs (t m : ℕ) : Set (ZMod (2 * t) → ℤ) :=
  antiPeriodicSeqs t m \ ⋃ k ∈ (sameTwoPowDivisors m).erase m, antiPeriodicSeqs t k

/-- Definitional unfolding of `pureAntiPeriodicSeqs`. -/
theorem pureAntiPeriodicSeqs_def (t m : ℕ) :
    pureAntiPeriodicSeqs t m = antiPeriodicSeqs t m \
      ⋃ k ∈ (sameTwoPowDivisors m).erase m, antiPeriodicSeqs t k := by rfl

/-- Cyclic shifts preserve `pureAntiPeriodicSeqs t m`. -/
@[grind =]
theorem mem_pureAntiPeriodicSeqs_deltaShift_iff {t m : ℕ} (k : ℤ) {α : ZMod (2 * t) → ℤ} :
    deltaShift k α ∈ pureAntiPeriodicSeqs t m ↔ α ∈ pureAntiPeriodicSeqs t m := by
  simp only [pureAntiPeriodicSeqs_def, Set.mem_sdiff, Set.mem_iUnion, exists_prop,
    mem_antiPeriodicSeqs_deltaShift_iff]

/-- Every sequence in `pureAntiPeriodicSeqs t m` belongs to `antiPeriodicSeqs t m`. -/
theorem pureAntiPeriodicSeqs_subset_antiPeriodicSeqs (t m : ℕ) :
    pureAntiPeriodicSeqs t m ⊆ antiPeriodicSeqs t m := fun _ h ↦ h.1

/-- For `1 ≤ t` and `m ∣ t`, `α ∈ pureAntiPeriodicSeqs t m` if and only if
`α ∈ antiPeriodicSeqs t m` and `minPeriod α = 2 * m`. -/
theorem mem_pureAntiPeriodicSeqs_iff {t m : ℕ} (ht : 1 ≤ t) (hm : m ∣ t)
    {α : ZMod (2 * t) → ℤ} :
    α ∈ pureAntiPeriodicSeqs t m ↔ α ∈ antiPeriodicSeqs t m ∧ minPeriod α = 2 * m := by
  have hm_pos : 1 ≤ m := Nat.pos_of_dvd_of_pos hm ht
  have h2t : 1 ≤ 2 * t := by omega
  rw [pureAntiPeriodicSeqs_def, Set.mem_sdiff, Set.mem_iUnion₂]
  refine ⟨fun ⟨hαm, hnot⟩ ↦ ⟨hαm, ?_⟩, fun ⟨hαm, hmin⟩ ↦ ⟨hαm, ?_⟩⟩
  · obtain ⟨m₀, _, hm₀_dvd, hodd, hmin, hαm₀⟩ :=
      minPeriod_dvd_and_odd_quot_of_mem_antiPeriodicSeqs ht hm hαm
    by_cases heq : m₀ = m
    · rw [hmin, heq]
    · exact absurd ⟨m₀, Finset.mem_erase.mpr ⟨heq,
        (mem_sameTwoPowDivisors_iff_odd_div hm_pos).mpr ⟨hm₀_dvd, hodd⟩⟩, hαm₀⟩ hnot
  · rintro ⟨k, hk_mem, hαk⟩
    rcases Finset.mem_erase.mp hk_mem with ⟨hk_ne, hk_same⟩
    rcases (mem_sameTwoPowDivisors_iff_of_pos hm_pos).mp hk_same with ⟨hk_dvd, _⟩
    have hk_pos : 1 ≤ k := Nat.pos_of_dvd_of_pos hk_dvd hm_pos
    have hdvd : minPeriod α ∣ 2 * k :=
      (minPeriod_dvd_iff h2t (by omega) (Nat.mul_dvd_mul_left 2 (hk_dvd.trans hm))).mpr
        (isPeriodicSeq_two_mul_of_mem_antiPeriodicSeqs hαk)
    rw [hmin] at hdvd
    exact hk_ne (le_antisymm (Nat.le_of_dvd hm_pos hk_dvd)
      (Nat.le_of_dvd hk_pos (Nat.dvd_of_mul_dvd_mul_left (by decide) hdvd)))

/-- For `1 ≤ t`, the pure sets `pureAntiPeriodicSeqs t m` are pairwise disjoint over
`m ∈ t.divisors`. -/
theorem pairwiseDisjoint_pureAntiPeriodicSeqs {t : ℕ} (ht : 1 ≤ t) :
    Set.PairwiseDisjoint (↑t.divisors : Set ℕ) (fun m ↦ pureAntiPeriodicSeqs t m) := by
  intro m₁ hm₁ m₂ hm₂ hne
  rw [Finset.mem_coe, Nat.mem_divisors] at hm₁ hm₂
  exact Set.disjoint_left.mpr fun α h1 h2 ↦ by
    have h1' := ((mem_pureAntiPeriodicSeqs_iff ht hm₁.1).mp h1).2
    have h2' := ((mem_pureAntiPeriodicSeqs_iff ht hm₂.1).mp h2).2
    omega

/-- For `1 ≤ t`, `inertSeqSet t` is the union of `pureAntiPeriodicSeqs t m` over
`m ∈ t.divisors`. -/
theorem inertSeqSet_eq_biUnion_pureAntiPeriodicSeqs {t : ℕ} (ht : 1 ≤ t) :
    inertSeqSet t = ⋃ m ∈ t.divisors, pureAntiPeriodicSeqs t m := by
  ext α
  rw [mem_inertSeqSet_iff_dvd ht, Set.mem_iUnion₂]
  refine ⟨fun ⟨m, hm, hαm⟩ ↦ ?_, fun ⟨m, hm, hαm⟩ ↦ ⟨m, Nat.dvd_of_mem_divisors hm, hαm.1⟩⟩
  obtain ⟨m₀, _, hm₀_dvd, _, hmin, hαm₀⟩ :=
    minPeriod_dvd_and_odd_quot_of_mem_antiPeriodicSeqs ht hm hαm
  exact ⟨m₀, Nat.mem_divisors.mpr ⟨hm₀_dvd.trans hm, by omega⟩,
    (mem_pureAntiPeriodicSeqs_iff ht (hm₀_dvd.trans hm)).mpr ⟨hαm₀, hmin⟩⟩

/-- For `1 ≤ m`,
`⋃ k ∈ (sameTwoPowDivisors m).erase m, antiPeriodicSeqs t k ⊆ antiPeriodicSeqs t m`. -/
theorem biUnion_erase_sameTwoPowDivisors_subset {t m : ℕ} (hm : 1 ≤ m) :
    (⋃ k ∈ (sameTwoPowDivisors m).erase m, antiPeriodicSeqs t k) ⊆ antiPeriodicSeqs t m := by
  rintro α hα
  obtain ⟨k, hk, hαk⟩ := Set.mem_iUnion₂.mp hα
  rcases (mem_sameTwoPowDivisors_iff_odd_div hm).mp (Finset.mem_erase.mp hk).2 with ⟨hk_dvd, hodd⟩
  exact antiPeriodicSeqs_subset_of_dvd_odd hk_dvd hodd hαk

/-- For `1 ≤ m`, `antiPeriodicSeqs t m \ pureAntiPeriodicSeqs t m` equals the union of
`antiPeriodicSeqs t k` over `k ∈ (sameTwoPowDivisors m).erase m`. -/
theorem antiPeriodicSeqs_sdiff_pure_eq {t m : ℕ} (hm : 1 ≤ m) :
    antiPeriodicSeqs t m \ pureAntiPeriodicSeqs t m =
      ⋃ k ∈ (sameTwoPowDivisors m).erase m, antiPeriodicSeqs t k := by
  rw [pureAntiPeriodicSeqs_def, Set.sdiff_sdiff_right_self]
  exact Set.inter_eq_right.mpr (biUnion_erase_sameTwoPowDivisors_subset hm)

/-- For `1 ≤ t` and `m ∣ t`, `antiPeriodicSeqs t m` is finite. -/
theorem finite_antiPeriodicSeqs {t m : ℕ} (ht : 1 ≤ t) (hm : m ∣ t) :
    (antiPeriodicSeqs t m).Finite := by
  have hne : Nat.card (antiPeriodicSeqs t m) ≠ 0 := by
    rw [card_antiPeriodicSeqs ht hm]; positivity
  exact Set.finite_coe_iff.mp (Nat.finite_of_card_ne_zero hne)

/-- Additive cardinality decomposition for `pureAntiPeriodicSeqs t m` (`1 ≤ t`, `m ∣ t`). -/
theorem card_pure_add_biUnion_eq {t m : ℕ} (ht : 1 ≤ t) (hm : m ∣ t) :
    Nat.card (pureAntiPeriodicSeqs t m) +
        Nat.card ↥(⋃ k ∈ (sameTwoPowDivisors m).erase m, antiPeriodicSeqs t k) =
      Nat.card (antiPeriodicSeqs t m) := by
  rw [pureAntiPeriodicSeqs_def]
  exact natCard_sdiff_add_natCard
    (biUnion_erase_sameTwoPowDivisors_subset (Nat.pos_of_dvd_of_pos hm ht))
    (finite_antiPeriodicSeqs ht hm)

/-- Exact cardinality of `pureAntiPeriodicSeqs t m` (`1 ≤ t`, `m ∣ t`). -/
theorem card_pureAntiPeriodicSeqs {t m : ℕ} (ht : 1 ≤ t) (hm : m ∣ t) :
    Nat.card (pureAntiPeriodicSeqs t m) =
      Nat.card (antiPeriodicSeqs t m) -
        Nat.card ↥(⋃ k ∈ (sameTwoPowDivisors m).erase m, antiPeriodicSeqs t k) := by
  have hsum := card_pure_add_biUnion_eq ht hm; omega

/-! ### Cyclic-shift orbit bijection and `(2 * m)`-fold fiber counting -/

private lemma minPeriod_dvd_nat_iff {N : ℕ} (hN : 1 ≤ N) {α : ZMod N → ℤ} (m : ℕ) :
    minPeriod α ∣ m ↔ IsPeriodicSeq m α := by
  refine ⟨fun ⟨q, hq⟩ ↦ isPeriodicSeq_iff.mpr fun i ↦ ?_, fun hper ↦ ?_⟩
  · subst hq; simpa [mul_comm] using (isPeriodicSeq_minPeriod hN α).add_int_mul q i
  · set g := Nat.gcd m N
    have hg_per : IsPeriodicSeq g α := isPeriodicSeq_iff.mpr fun i ↦ by
      have hz : (g : ℤ) = m * m.gcdA N + N * m.gcdB N := Nat.gcd_eq_gcd_ab m N
      have hcast : (g : ZMod N) = m.gcdA N * (m : ZMod N) := by
        simpa [ZMod.natCast_self, mul_comm] using congr_arg (Int.cast : ℤ → ZMod N) hz
      rw [hcast, hper.add_int_mul]
    exact Nat.dvd_trans ((minPeriod_dvd_iff hN (Nat.gcd_pos_of_pos_right m hN)
      (Nat.gcd_dvd_right m N)).mpr hg_per) (Nat.gcd_dvd_left m N)

private lemma deltaShift_eq_self_iff {N : ℕ} (hN : 1 ≤ N) {α : ZMod N → ℤ} (k : ℤ) :
    deltaShift k α = α ↔ (minPeriod α : ℤ) ∣ k := by
  refine ⟨fun heq ↦ ?_, fun ⟨b, hb⟩ ↦ ?_⟩
  · set m := k.natAbs
    have hper : IsPeriodicSeq m α := isPeriodicSeq_iff.mpr fun i ↦ by
      rcases Int.natAbs_eq k with hk | hk
      · have hi := congr_fun heq (i + m); rw [deltaShift_apply, hk] at hi
        simpa [m] using hi.symm
      · have hi := congr_fun heq i; rw [deltaShift_apply, hk] at hi
        simpa [m, sub_eq_add_neg] using hi
    exact Int.natCast_dvd.mpr ((minPeriod_dvd_nat_iff hN m).mpr hper)
  · subst hb; ext i
    simpa [deltaShift_apply, sub_eq_add_neg, neg_mul, mul_comm] using
      (isPeriodicSeq_minPeriod hN α).add_int_mul (-b) i

/-- Two cyclic shifts `deltaShift k₁ α` and `deltaShift k₂ α` on `ZMod N → ℤ` (`1 ≤ N`) agree
if and only if `(minPeriod α : ℤ) ∣ k₁ - k₂`. -/
theorem deltaShift_eq_deltaShift_iff {N : ℕ} (hN : 1 ≤ N) {α : ZMod N → ℤ} (k₁ k₂ : ℤ) :
    deltaShift k₁ α = deltaShift k₂ α ↔ (minPeriod α : ℤ) ∣ k₁ - k₂ := by
  rw [← deltaShift_eq_self_iff hN (k₁ - k₂)]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc deltaShift (k₁ - k₂) α
        = deltaShift (-k₂) (deltaShift k₁ α) := by rw [← deltaShift_add]; congr 1; ring
      _ = α := by rw [h, ← deltaShift_add, neg_add_cancel, deltaShift_zero]
  · calc deltaShift k₁ α
        = deltaShift k₂ (deltaShift (k₁ - k₂) α) := by rw [← deltaShift_add]; congr 1; ring
      _ = deltaShift k₂ α := by rw [h]

private lemma fin_eq_of_dvd_sub {d : ℕ} {r₁ r₂ : Fin d}
    (hdvd : (d : ℤ) ∣ (r₁.1 : ℤ) - (r₂.1 : ℤ)) : r₁ = r₂ := by
  have hn_dvd : d ∣ ((r₁.1 : ℤ) - (r₂.1 : ℤ)).natAbs := Int.ofNat_dvd_left.mp hdvd
  have hn0 : ((r₁.1 : ℤ) - (r₂.1 : ℤ)).natAbs = 0 :=
    Nat.eq_zero_of_dvd_of_lt hn_dvd (by have := r₁.2; have := r₂.2; omega)
  ext; omega

/-- The `minPeriod α` shifts `r ↦ deltaShift (r.1 : ℤ) α` over `Fin (minPeriod α)` are
pairwise distinct (`1 ≤ N`). -/
theorem deltaShift_injOn_fin_minPeriod {N : ℕ} (hN : 1 ≤ N) (α : ZMod N → ℤ) :
    Function.Injective fun r : Fin (minPeriod α) ↦ deltaShift (r.1 : ℤ) α :=
  fun _ _ heq ↦ fin_eq_of_dvd_sub ((deltaShift_eq_deltaShift_iff hN _ _).mp heq)

/-- Every shift `deltaShift k α` (`k : ℤ`) equals `deltaShift (r.1 : ℤ) α` for some
`r : Fin (minPeriod α)` (`1 ≤ N`). -/
theorem exists_fin_minPeriod_deltaShift_eq {N : ℕ} (hN : 1 ≤ N) (α : ZMod N → ℤ) (k : ℤ) :
    ∃ r : Fin (minPeriod α), deltaShift (r.1 : ℤ) α = deltaShift k α := by
  have hd_pos : 0 < (minPeriod α : ℤ) := Int.natCast_pos.mpr (minPeriod_pos hN α)
  have hnonneg : 0 ≤ k % (minPeriod α : ℤ) := Int.emod_nonneg k (ne_of_gt hd_pos)
  have hlt : k % (minPeriod α : ℤ) < (minPeriod α : ℤ) := Int.emod_lt_of_pos k hd_pos
  set rNat : ℕ := (k % (minPeriod α : ℤ)).toNat
  have hr_cast : (rNat : ℤ) = k % (minPeriod α : ℤ) := Int.toNat_of_nonneg hnonneg
  refine ⟨⟨rNat, by omega⟩, ?_⟩
  rw [deltaShift_eq_deltaShift_iff hN]
  refine ⟨-(k / (minPeriod α : ℤ)), ?_⟩
  change (rNat : ℤ) - k = (minPeriod α : ℤ) * -(k / (minPeriod α : ℤ))
  rw [hr_cast, Int.emod_def]; ring

/-- Inert conjugacy classes in `PSL(2, ℤ)` represented by pure `m`-anti-periodic sequences of
length `2 * t`. -/
def inertClassesAt (t m : ℕ) : Set (ConjClasses PSL(2, ℤ)) :=
  {c | ∃ α ∈ pureAntiPeriodicSeqs t m, c = ConjClasses.mk (abWord (2 * t) α)}

/-- Membership in `inertClassesAt t m`. -/
@[simp, grind =]
theorem mem_inertClassesAt_iff {t m : ℕ} {c : ConjClasses PSL(2, ℤ)} :
    c ∈ inertClassesAt t m ↔
      ∃ α ∈ pureAntiPeriodicSeqs t m, c = ConjClasses.mk (abWord (2 * t) α) := by rfl

/-- For `1 ≤ t`, `inertClassesAt t m` is pairwise disjoint over `m ∈ t.divisors`. -/
theorem pairwiseDisjoint_inertClassesAt {t : ℕ} (ht : 1 ≤ t) :
    Set.PairwiseDisjoint (↑t.divisors : Set ℕ) (inertClassesAt t) := by
  intro m₁ hm₁ m₂ hm₂ hne
  rw [Finset.mem_coe, Nat.mem_divisors] at hm₁ hm₂
  refine Set.disjoint_left.mpr ?_
  rintro c ⟨α₁, hα₁, rfl⟩ ⟨α₂, hα₂, hmk⟩
  have hconj : IsConj (abWord (2 * t) α₁) (abWord (2 * t) α₂) :=
    ConjClasses.mk_eq_mk_iff_isConj.mp hmk
  obtain ⟨k, rfl⟩ := (isConj_abWord_iff (by omega : 1 ≤ 2 * t)
    (antiPeriodicSeqs_subset_signSeqs t m₁ hα₁.1)
    (antiPeriodicSeqs_subset_signSeqs t m₂ hα₂.1)).mp hconj
  have hmin1 := ((mem_pureAntiPeriodicSeqs_iff ht hm₁.1).mp hα₁).2
  have hmin2 := ((mem_pureAntiPeriodicSeqs_iff ht hm₂.1).mp hα₂).2
  rw [minPeriod_deltaShift] at hmin2
  omega

/-- For `1 ≤ t`, `inertClassesExact (4 * t)` is the disjoint union of `inertClassesAt t m` over
`m ∈ t.divisors`. -/
theorem inertClassesExact_eq_biUnion_inertClassesAt {t : ℕ} (ht : 1 ≤ t) :
    inertClassesExact (4 * t) = ⋃ m ∈ t.divisors, inertClassesAt t m := by
  ext c
  rw [mem_inertClassesExact_four_mul_iff ht, inertSeqSet_eq_biUnion_pureAntiPeriodicSeqs ht]
  simp only [Set.mem_iUnion, exists_prop, mem_inertClassesAt_iff]
  exact ⟨fun ⟨α, ⟨m, hm, hαm⟩, hceq⟩ ↦ ⟨m, hm, α, hαm, hceq⟩,
    fun ⟨m, hm, α, hαm, hceq⟩ ↦ ⟨α, ⟨m, hm, hαm⟩, hceq⟩⟩

/-- For `1 ≤ t` and `m ∣ t`, `inertClassesAt t m` is finite. -/
theorem finite_inertClassesAt {t m : ℕ} (ht : 1 ≤ t) (hm : m ∣ t) :
    (inertClassesAt t m).Finite := by
  refine (finite_inertClassesExact (4 * t)).subset fun c hc ↦ ?_
  rw [inertClassesExact_eq_biUnion_inertClassesAt ht]
  exact Set.mem_biUnion (Nat.mem_divisors.mpr ⟨hm, by omega⟩) hc

/-- For `1 ≤ t`, `inertClassesAt t t` equals the primitive inert classes
`primInertClassesExact (4 * t)`. -/
theorem inertClassesAt_self_eq_primInertClassesExact {t : ℕ} (ht : 1 ≤ t) :
    inertClassesAt t t = primInertClassesExact (4 * t) := by
  have h2t : 1 ≤ 2 * t := by omega
  ext c
  simp only [mem_inertClassesAt_iff, mem_primInertClassesExact_iff]
  constructor
  · rintro ⟨α, hα, rfl⟩
    have hc_exact : ConjClasses.mk (abWord (2 * t) α) ∈ inertClassesExact (4 * t) :=
      mk_abWord_mem_inertClassesExact_of_mem_inertSeqSet ht
        ((mem_inertSeqSet_iff_dvd ht).mpr ⟨t, dvd_rfl, hα.1⟩)
    have hhyp : IsHyperbolicPSL (abWord (2 * t) α) :=
      (isHyperbolicClass_mk _).mp
        (mem_inertClasses_iff.mp (mem_inertClassesExact_iff.mp hc_exact).1).1
    have hmin : minPeriod α = 2 * t := ((mem_pureAntiPeriodicSeqs_iff ht dvd_rfl).mp hα).2
    have hα_sign := antiPeriodicSeqs_subset_signSeqs t t hα.1
    exact ⟨hc_exact, (isPrimitiveHyperbolicClass_mk _).mpr
      ((isPrimitiveHyperbolic_abWord_iff h2t hα_sign).mpr
        ⟨(isHyperbolicPSL_abWord_iff h2t hα_sign).mp hhyp, hmin⟩)⟩
  · rintro ⟨hc_exact, hprim⟩
    obtain ⟨α, hα_inert, rfl⟩ := (mem_inertClassesExact_four_mul_iff ht).mp hc_exact
    obtain ⟨m, hm_dvd, hαm⟩ := (mem_inertSeqSet_iff_dvd ht).mp hα_inert
    obtain rfl : m = t := cor_2_2_primitive_inert_eq ht hm_dvd hαm hprim
    have hmin : minPeriod α = 2 * m :=
      ((isPrimitiveHyperbolic_abWord_iff h2t (antiPeriodicSeqs_subset_signSeqs m m hαm)).mp
        ((isPrimitiveHyperbolicClass_mk _).mp hprim)).2
    exact ⟨α, (mem_pureAntiPeriodicSeqs_iff ht dvd_rfl).mpr ⟨hαm, hmin⟩, rfl⟩

/-- Canonical `(2 * m)`-to-`1` equivalence
`pureAntiPeriodicSeqs t m ≃ inertClassesAt t m × Fin (2 * m)` for `1 ≤ t` and `m ∣ t`. -/
noncomputable def pureAntiPeriodicSeqsEquiv {t m : ℕ} (ht : 1 ≤ t) (hm : m ∣ t) :
    pureAntiPeriodicSeqs t m ≃ inertClassesAt t m × Fin (2 * m) := by
  have h2t : 1 ≤ 2 * t := by omega
  let rep : inertClassesAt t m → (ZMod (2 * t) → ℤ) := fun c ↦ Classical.choose c.2
  have rep_mem : ∀ c, rep c ∈ pureAntiPeriodicSeqs t m := fun c ↦ (Classical.choose_spec c.2).1
  have rep_mk : ∀ c, c.1 = ConjClasses.mk (abWord (2 * t) (rep c)) :=
    fun c ↦ (Classical.choose_spec c.2).2
  have rep_min : ∀ c, minPeriod (rep c) = 2 * m :=
    fun c ↦ ((mem_pureAntiPeriodicSeqs_iff ht hm).mp (rep_mem c)).2
  let g : inertClassesAt t m × Fin (2 * m) → pureAntiPeriodicSeqs t m := fun ⟨c, r⟩ ↦
    ⟨deltaShift (r.1 : ℤ) (rep c),
      (mem_pureAntiPeriodicSeqs_deltaShift_iff (r.1 : ℤ)).mpr (rep_mem c)⟩
  have hbij : Function.Bijective g := by
    refine ⟨fun ⟨c₁, r₁⟩ ⟨c₂, r₂⟩ heq ↦ ?_, fun ⟨α, hα⟩ ↦ ?_⟩
    · have hseq : deltaShift (r₁.1 : ℤ) (rep c₁) = deltaShift (r₂.1 : ℤ) (rep c₂) :=
        congr_arg Subtype.val heq
      have hmk : ∀ (c : inertClassesAt t m) (r : Fin (2 * m)),
          ConjClasses.mk (abWord (2 * t) (rep c)) =
            ConjClasses.mk (abWord (2 * t) (deltaShift (r.1 : ℤ) (rep c))) := fun c r ↦
        ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_abWord_deltaShift (2 * t) (r.1 : ℤ) (rep c))
      have hc_eq : c₁ = c₂ := by ext1; rw [rep_mk c₁, rep_mk c₂, hmk c₁ r₁, hmk c₂ r₂, hseq]
      subst hc_eq
      have hdvd := (deltaShift_eq_deltaShift_iff h2t (r₁.1 : ℤ) (r₂.1 : ℤ)).mp hseq
      rw [rep_min c₁] at hdvd; rw [fin_eq_of_dvd_sub hdvd]
    · let c : inertClassesAt t m := ⟨ConjClasses.mk (abWord (2 * t) α), ⟨α, hα, rfl⟩⟩
      obtain ⟨k, hk⟩ := (isConj_abWord_iff h2t
        (antiPeriodicSeqs_subset_signSeqs t m (rep_mem c).1)
        (antiPeriodicSeqs_subset_signSeqs t m hα.1)).mp
        (ConjClasses.mk_eq_mk_iff_isConj.mp (rep_mk c).symm)
      obtain ⟨r, hr⟩ := exists_fin_minPeriod_deltaShift_eq h2t (rep c) k
      refine ⟨(c, ⟨r.1, by rw [← rep_min c]; exact r.2⟩), Subtype.ext ?_⟩
      change deltaShift (r.1 : ℤ) (rep c) = α; rw [hr, ← hk]
  exact (Equiv.ofBijective g hbij).symm

/-- `(2 * m) * Nat.card (inertClassesAt t m) = Nat.card (pureAntiPeriodicSeqs t m)` for
`1 ≤ t` and `m ∣ t`. -/
theorem two_mul_mul_card_inertClassesAt {t m : ℕ} (ht : 1 ≤ t) (hm : m ∣ t) :
    (2 * m) * Nat.card (inertClassesAt t m) = Nat.card (pureAntiPeriodicSeqs t m) := by
  rw [Nat.card_congr (pureAntiPeriodicSeqsEquiv ht hm), Nat.card_prod, Nat.card_fin, mul_comm]

/-- Exact divisibility `2 * m ∣ |T_{2t, m}| - |⋃_{k ∈ W'^m_t \ {m}} T_{2t, k}|` (`1 ≤ t`,
`m ∣ t`). -/
theorem two_mul_dvd_card_pureAntiPeriodicSeqs {t m : ℕ} (ht : 1 ≤ t) (hm : m ∣ t) :
    2 * m ∣ Nat.card (antiPeriodicSeqs t m) -
        Nat.card ↥(⋃ k ∈ (sameTwoPowDivisors m).erase m, antiPeriodicSeqs t k) := by
  rw [← card_pureAntiPeriodicSeqs ht hm, ← two_mul_mul_card_inertClassesAt ht hm]
  exact dvd_mul_right _ _

/-- Exact cardinality of `inertClassesAt t m` (`1 ≤ t`, `m ∣ t`). -/
theorem card_inertClassesAt {t m : ℕ} (ht : 1 ≤ t) (hm : m ∣ t) :
    Nat.card (inertClassesAt t m) =
      (Nat.card (antiPeriodicSeqs t m) -
        Nat.card ↥(⋃ k ∈ (sameTwoPowDivisors m).erase m, antiPeriodicSeqs t k)) / (2 * m) := by
  have hm_pos : 1 ≤ m := Nat.pos_of_dvd_of_pos hm ht
  rw [← card_pureAntiPeriodicSeqs ht hm, ← two_mul_mul_card_inertClassesAt ht hm,
    Nat.mul_div_cancel_left _ (by omega)]

/-- Real-valued exact cardinality of `inertClassesAt t m` (`1 ≤ t`, `m ∣ t`). -/
theorem card_inertClassesAt_real {t m : ℕ} (ht : 1 ≤ t) (hm : m ∣ t) :
    (Nat.card (inertClassesAt t m) : ℝ) =
      ((Nat.card (antiPeriodicSeqs t m) : ℝ) -
        (Nat.card ↥(⋃ k ∈ (sameTwoPowDivisors m).erase m, antiPeriodicSeqs t k) : ℝ)) /
        (2 * (m : ℝ)) := by
  have hm_pos : 1 ≤ m := Nat.pos_of_dvd_of_pos hm ht
  have hadd := card_pure_add_biUnion_eq ht hm
  rw [← two_mul_mul_card_inertClassesAt ht hm] at hadd
  have hreal : (2 * (m : ℝ)) * (Nat.card (inertClassesAt t m) : ℝ) +
      (Nat.card ↥(⋃ k ∈ (sameTwoPowDivisors m).erase m, antiPeriodicSeqs t k) : ℝ) =
      (Nat.card (antiPeriodicSeqs t m) : ℝ) := by exact_mod_cast hadd
  rw [eq_div_iff (by positivity : (2 * (m : ℝ)) ≠ 0)]; linarith

/-- **Theorem 2.9** (`\label{2.9}`, `main.tex` lines 607–611): for all `1 ≤ t`,
`|ℐ_{4t}| = ∑_{m ∣ t} (|T_{2t, m}| - |⋃_{k ∈ W'^m_t \ {m}} T_{2t, k}|) / (2m)`. -/
theorem thm_2_9_card_inertClassesExact {t : ℕ} (ht : 1 ≤ t) :
    Nat.card (inertClassesExact (4 * t)) =
      ∑ m ∈ t.divisors,
        (Nat.card (antiPeriodicSeqs t m) -
          Nat.card ↥(⋃ k ∈ (sameTwoPowDivisors m).erase m, antiPeriodicSeqs t k)) / (2 * m) := by
  rw [inertClassesExact_eq_biUnion_inertClassesAt ht,
    natCard_biUnion_finset _ _ (pairwiseDisjoint_inertClassesAt ht)
      (fun m hm ↦ finite_inertClassesAt ht (Nat.dvd_of_mem_divisors hm))]
  exact Finset.sum_congr rfl fun m hm ↦ card_inertClassesAt ht (Nat.dvd_of_mem_divisors hm)

/-- Real-valued version of Theorem 2.9 (`1 ≤ t`) without integer-division truncation. -/
theorem thm_2_9_card_inertClassesExact_real {t : ℕ} (ht : 1 ≤ t) :
    (Nat.card (inertClassesExact (4 * t)) : ℝ) =
      ∑ m ∈ t.divisors,
        ((Nat.card (antiPeriodicSeqs t m) : ℝ) -
          (Nat.card ↥(⋃ k ∈ (sameTwoPowDivisors m).erase m, antiPeriodicSeqs t k) : ℝ)) /
          (2 * (m : ℝ)) := by
  rw [inertClassesExact_eq_biUnion_inertClassesAt ht,
    natCard_biUnion_finset _ _ (pairwiseDisjoint_inertClassesAt ht)
      (fun m hm ↦ finite_inertClassesAt ht (Nat.dvd_of_mem_divisors hm)), Nat.cast_sum]
  exact Finset.sum_congr rfl fun m hm ↦ card_inertClassesAt_real ht (Nat.dvd_of_mem_divisors hm)

/-! ### Corollary 2.10: primitive inert classes -/

/-- **Corollary 2.10(1)** (`\label{2.10}`, `main.tex` lines 648–650): for all `1 ≤ t`,
`|ℐ^p_{4t}| = (|T_{2t, t}| - |⋃_{k ∈ W'^t_t \ {t}} T_{2t, k}|) / (2t)`. -/
theorem cor_2_10_card_primInertClassesExact {t : ℕ} (ht : 1 ≤ t) :
    Nat.card (primInertClassesExact (4 * t)) =
      (Nat.card (antiPeriodicSeqs t t) -
        Nat.card ↥(⋃ k ∈ (sameTwoPowDivisors t).erase t, antiPeriodicSeqs t k)) / (2 * t) := by
  rw [← inertClassesAt_self_eq_primInertClassesExact ht]
  exact card_inertClassesAt ht dvd_rfl

/-- Real-valued form of Corollary 2.10(1) (`1 ≤ t`) without integer-division truncation. -/
theorem cor_2_10_card_primInertClassesExact_real {t : ℕ} (ht : 1 ≤ t) :
    (Nat.card (primInertClassesExact (4 * t)) : ℝ) =
      ((Nat.card (antiPeriodicSeqs t t) : ℝ) -
        (Nat.card ↥(⋃ k ∈ (sameTwoPowDivisors t).erase t, antiPeriodicSeqs t k) : ℝ)) /
        (2 * (t : ℝ)) := by
  rw [← inertClassesAt_self_eq_primInertClassesExact ht]
  exact card_inertClassesAt_real ht dvd_rfl

/-- **Corollary 2.10(2)** (`\label{2.10}`, `main.tex` line 651): for `t = 2 ^ l`,
`|ℐ^p_{4 · 2^l}| = 2^{2^l} / (2 · 2^l)`. -/
theorem cor_2_10_two_pow (l : ℕ) :
    Nat.card (primInertClassesExact (4 * 2 ^ l)) = 2 ^ (2 ^ l) / (2 * 2 ^ l) := by
  have ht : 1 ≤ 2 ^ l := Nat.one_le_pow l 2 (by decide)
  rw [cor_2_10_card_primInertClassesExact ht, card_antiPeriodicSeqs ht dvd_rfl,
    erase_sameTwoPowDivisors_two_pow]; simp

/-- Real-valued form of Corollary 2.10(2) for `t = 2 ^ l` (`main.tex` line 651). -/
theorem cor_2_10_two_pow_real (l : ℕ) :
    (Nat.card (primInertClassesExact (4 * 2 ^ l)) : ℝ) =
      (2 ^ (2 ^ l) : ℝ) / (2 * (2 ^ l : ℝ)) := by
  have ht : 1 ≤ 2 ^ l := Nat.one_le_pow l 2 (by decide)
  rw [cor_2_10_card_primInertClassesExact_real ht, card_antiPeriodicSeqs ht dvd_rfl,
    erase_sameTwoPowDivisors_two_pow]; simp

/-! ### Worked example `t = 3` (`main.tex` lines 654–702) -/

/-- Worked verification of the `t = 3` example (`main.tex` lines 654–702). -/
theorem example_t3_inert :
    let α_alt : ZMod 6 → ℤ := fun i ↦ (-1 : ℤ) ^ i.val
    let α_prim : ZMod 6 → ℤ := fun i ↦ if i.val < 3 then 1 else -1
    (3 : ℕ).divisors = {1, 3} ∧
      sameTwoPowDivisors 3 = {1, 3} ∧
      antiPeriodicSeqs 3 1 ⊆ antiPeriodicSeqs 3 3 ∧
      Nat.card (antiPeriodicSeqs 3 3) = 8 ∧
      Nat.card (antiPeriodicSeqs 3 1) = 2 ∧
      Nat.card (inertSeqSet 3) = 8 ∧
      Nat.card (inertWordSet 3) = 8 ∧
      Nat.card (inertClassesExact 12) = 2 ∧
      Nat.card (primInertClassesExact 12) = 1 ∧
      Nat.card (nonPrimInertClassesExact 12) = 1 ∧
      α_alt ∈ antiPeriodicSeqs 3 1 ∧
      α_prim ∈ pureAntiPeriodicSeqs 3 3 ∧
      ConjClasses.mk (abWord 6 α_alt) ∈ nonPrimInertClassesExact 12 ∧
      ConjClasses.mk (abWord 6 α_prim) ∈ primInertClassesExact 12 ∧
      ConjClasses.mk (abWord 6 α_alt) ≠ ConjClasses.mk (abWord 6 α_prim) := by
  intro α_alt α_prim
  have hdiv3 : (3 : ℕ).divisors = {1, 3} := by decide
  have hsame3 : sameTwoPowDivisors 3 = {1, 3} := by
    ext k; rw [mem_sameTwoPowDivisors_iff_odd_div (m := 3) (by decide), Finset.mem_insert,
      Finset.mem_singleton]
    exact ⟨fun ⟨hk, _⟩ ↦ (Nat.dvd_prime Nat.prime_three).mp hk, by rintro (rfl | rfl) <;> decide⟩
  have hsub : antiPeriodicSeqs 3 1 ⊆ antiPeriodicSeqs 3 3 :=
    antiPeriodicSeqs_subset_of_dvd_odd (one_dvd 3) (by decide)
  have hcard33 : Nat.card (antiPeriodicSeqs 3 3) = 8 := by
    simpa using card_antiPeriodicSeqs (t := 3) (m := 3) (by decide) dvd_rfl
  have hcard31 : Nat.card (antiPeriodicSeqs 3 1) = 2 := by
    simpa using card_antiPeriodicSeqs (t := 3) (m := 1) (by decide) (one_dvd 3)
  have hcard_seq : Nat.card (inertSeqSet 3) = 8 := by
    rw [thm_2_7_card_inertSeqSet (by decide)]
    have hfac : (3 : ℕ).factorization 2 = 0 := by
      rw [Nat.factorization_eq_zero_iff]; right; left; decide
    have hodd : oddPart 3 = 3 := by
      have h := two_pow_mul_oddPart 3; rw [hfac, pow_zero, one_mul] at h; exact h
    rw [hfac, hodd]; norm_num
  have hcard_word : Nat.card (inertWordSet 3) = 8 := by
    rw [Nat.card_congr (inertWordEquivSeq (t := 3) (by decide)), hcard_seq]
  have herase3 : (sameTwoPowDivisors 3).erase 3 = {1} := by rw [hsame3]; decide
  have herase1 : (sameTwoPowDivisors 1).erase 1 = ∅ := by
    simpa using erase_sameTwoPowDivisors_two_pow 0
  have hu3 : (⋃ k ∈ ({1} : Finset ℕ), antiPeriodicSeqs 3 k) = antiPeriodicSeqs 3 1 := by
    ext x; simp
  have hcard_prim : Nat.card (primInertClassesExact 12) = 1 := by
    have h := cor_2_10_card_primInertClassesExact (t := 3) (by decide)
    rwa [show 4 * 3 = 12 by decide, herase3, hu3, hcard33, hcard31] at h
  have hcard_inert : Nat.card (inertClassesExact 12) = 2 := by
    have h := thm_2_9_card_inertClassesExact (t := 3) (by decide)
    rw [show 4 * 3 = 12 by decide, hdiv3, Finset.sum_pair (by decide : (1 : ℕ) ≠ 3),
      herase1, herase3, hu3, hcard33, hcard31] at h
    simpa using h
  have hcard_nonprim : Nat.card (nonPrimInertClassesExact 12) = 1 := by
    have h := card_nonPrimInertClassesExact (t := 3) (by decide)
    have hp3 : (3 : ℕ).properDivisors = {1} := by decide
    have hp1 : Nat.card (primInertClassesExact 4) = 1 := by simpa using cor_2_10_two_pow 0
    rwa [show 4 * 3 = 12 by decide, hp3, Finset.sum_singleton, show 4 * 1 = 4 by decide, hp1] at h
  have halt_mem : α_alt ∈ antiPeriodicSeqs 3 1 := (mem_antiPeriodicSeqs_iff).mpr
    ⟨mem_signSeqs_iff.mpr fun i ↦ by fin_cases i <;> decide, fun i ↦ by fin_cases i <;> decide⟩
  have hprim_mem3 : α_prim ∈ antiPeriodicSeqs 3 3 := (mem_antiPeriodicSeqs_iff).mpr
    ⟨mem_signSeqs_iff.mpr fun i ↦ by fin_cases i <;> decide, fun i ↦ by fin_cases i <;> decide⟩
  have hprim_pure : α_prim ∈ pureAntiPeriodicSeqs 3 3 := by
    rw [pureAntiPeriodicSeqs_def, Set.mem_sdiff, Set.mem_iUnion₂]
    refine ⟨hprim_mem3, fun ⟨k, hk, hαk⟩ ↦ ?_⟩
    rw [herase3, Finset.mem_singleton] at hk; subst hk
    have h0 := (mem_antiPeriodicSeqs_iff.mp hαk).2 0; revert h0; decide
  have hc_prim : ConjClasses.mk (abWord 6 α_prim) ∈ primInertClassesExact 12 := by
    rw [show (12 : ℕ) = 4 * 3 by decide,
      ← inertClassesAt_self_eq_primInertClassesExact (by decide)]
    exact ⟨α_prim, hprim_pure, rfl⟩
  have hc_nonprim : ConjClasses.mk (abWord 6 α_alt) ∈ nonPrimInertClassesExact 12 := by
    refine mem_nonPrimInertClassesExact_iff.mpr ⟨?_, fun hprim ↦ ?_⟩
    · exact mk_abWord_mem_inertClassesExact_of_mem_inertSeqSet (by decide)
        (mem_inertSeqSet_iff_dvd (by decide) |>.mpr ⟨1, one_dvd 3, halt_mem⟩)
    · exact absurd (cor_2_2_primitive_inert_eq (t := 3) (m := 1)
        (by decide) (one_dvd 3) halt_mem hprim) (by decide)
  have hne : ConjClasses.mk (abWord 6 α_alt) ≠ ConjClasses.mk (abWord 6 α_prim) := fun heq ↦ by
    rw [heq] at hc_nonprim
    exact (mem_nonPrimInertClassesExact_iff.mp hc_nonprim).2
      (mem_primInertClassesExact_iff.mp hc_prim).2
  exact ⟨hdiv3, hsame3, hsub, hcard33, hcard31, hcard_seq, hcard_word, hcard_inert, hcard_prim,
    hcard_nonprim, halt_mem, hprim_pure, hc_nonprim, hc_prim, hne⟩

/-! ### Direct bounds needed for inert class asymptotics -/

/-- Exact-length primitive/non-primitive cardinality split for inert classes:
`|ℐ^p_k| + |ℐ^{np}_k| = |ℐ_k|`. -/
theorem card_prim_add_nonPrimInertClassesExact (k : ℕ) :
    Nat.card (primInertClassesExact k) + Nat.card (nonPrimInertClassesExact k) =
      Nat.card (inertClassesExact k) := by
  have hsdiff : inertClassesExact k \ primInertClassesExact k = nonPrimInertClassesExact k := by
    ext c
    simp only [Set.mem_sdiff, mem_primInertClassesExact_iff, mem_nonPrimInertClassesExact_iff]
    tauto
  have hadd := natCard_sdiff_add_natCard
    (fun _ h ↦ (mem_primInertClassesExact_iff.mp h).1 :
      primInertClassesExact k ⊆ inertClassesExact k)
    (finite_inertClassesExact k)
  rw [hsdiff] at hadd; omega

/-- For every `k`, `Nat.card (primInertClassesExact k) ≤ Nat.card (inertClassesExact k)`. -/
theorem card_primInertClassesExact_le_inertClassesExact (k : ℕ) :
    Nat.card (primInertClassesExact k) ≤ Nat.card (inertClassesExact k) := by
  have h := card_prim_add_nonPrimInertClassesExact k; omega

/-- Upper bound `|ℐ^p_{4t}| ≤ 2^t / (2t)` for all `1 ≤ t`. -/
theorem card_primInertClassesExact_le_real {t : ℕ} (ht : 1 ≤ t) :
    (Nat.card (primInertClassesExact (4 * t)) : ℝ) ≤ (2 : ℝ) ^ t / (2 * (t : ℝ)) := by
  rw [cor_2_10_card_primInertClassesExact_real ht, card_antiPeriodicSeqs ht dvd_rfl]
  push_cast
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  linarith [show (0 : ℝ) ≤
    (Nat.card ↥(⋃ k ∈ (sameTwoPowDivisors t).erase t, antiPeriodicSeqs t k) : ℝ) by positivity]

/-- Upper bound `|ℐ_{4t}| ≤ ∑_{m ∣ t} 2^m / (2m)` for all `1 ≤ t` (`main.tex` line 732). -/
theorem card_inertClassesExact_le_sum_divisors {t : ℕ} (ht : 1 ≤ t) :
    (Nat.card (inertClassesExact (4 * t)) : ℝ) ≤
      ∑ m ∈ t.divisors, (2 : ℝ) ^ m / (2 * (m : ℝ)) := by
  rw [thm_2_9_card_inertClassesExact_real ht]
  refine Finset.sum_le_sum fun m hm ↦ ?_
  have hm_pos : 1 ≤ m := Nat.pos_of_mem_divisors hm
  rw [card_antiPeriodicSeqs ht (Nat.dvd_of_mem_divisors hm)]
  push_cast
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  linarith [show (0 : ℝ) ≤
    (Nat.card ↥(⋃ k ∈ (sameTwoPowDivisors m).erase m, antiPeriodicSeqs t k) : ℝ) by positivity]

/-- Lower bound `(2^t - ∑_{k ∈ t.properDivisors} 2^k) / (2t) ≤ |ℐ^p_{4t}|` for all `1 ≤ t`. -/
theorem card_primInertClassesExact_ge_real {t : ℕ} (ht : 1 ≤ t) :
    (2 ^ t - ∑ k ∈ t.properDivisors, 2 ^ k : ℝ) / (2 * t) ≤
      (Nat.card (primInertClassesExact (4 * t)) : ℝ) := by
  rw [cor_2_10_card_primInertClassesExact_real ht, card_antiPeriodicSeqs ht dvd_rfl]
  have hk_dvd : ∀ k ∈ (sameTwoPowDivisors t).erase t, k ∣ t := fun k hk ↦
    Nat.dvd_of_mem_divisors (Nat.properDivisors_subset_divisors
      (erase_sameTwoPowDivisors_subset_properDivisors t hk))
  have hle_nat : Nat.card ↥(⋃ k ∈ (sameTwoPowDivisors t).erase t, antiPeriodicSeqs t k) ≤
      ∑ k ∈ t.properDivisors, 2 ^ k := by
    refine (natCard_biUnion_finset_le _ _ fun k hk ↦
      finite_antiPeriodicSeqs ht (hk_dvd k hk)).trans ?_
    calc ∑ k ∈ (sameTwoPowDivisors t).erase t, Nat.card (antiPeriodicSeqs t k)
        = ∑ k ∈ (sameTwoPowDivisors t).erase t, 2 ^ k :=
          Finset.sum_congr rfl fun k hk ↦ card_antiPeriodicSeqs ht (hk_dvd k hk)
      _ ≤ ∑ k ∈ t.properDivisors, 2 ^ k :=
          Finset.sum_le_sum_of_subset (erase_sameTwoPowDivisors_subset_properDivisors t)
  have hle_real : (Nat.card ↥(⋃ k ∈ (sameTwoPowDivisors t).erase t, antiPeriodicSeqs t k) : ℝ) ≤
      ∑ k ∈ t.properDivisors, (2 : ℝ) ^ k := by exact_mod_cast hle_nat
  push_cast
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- Lower bound `(2^t - ∑_{k ∈ t.properDivisors} 2^k) / (2t) ≤ |ℐ_{4t}|` for all `1 ≤ t`
(`main.tex` line 734). -/
theorem card_inertClassesExact_ge_real {t : ℕ} (ht : 1 ≤ t) :
    (2 ^ t - ∑ k ∈ t.properDivisors, 2 ^ k : ℝ) / (2 * t) ≤
      (Nat.card (inertClassesExact (4 * t)) : ℝ) :=
  (card_primInertClassesExact_ge_real ht).trans
    (by exact_mod_cast card_primInertClassesExact_le_inertClassesExact (4 * t))

end Papers.arxiv_2602_19176
