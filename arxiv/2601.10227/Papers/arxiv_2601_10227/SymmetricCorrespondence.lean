module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Campioni, "Unrefinable Partitions
   into Distinct Parts and Numerical Semigroups", arXiv:2601.10227v1,
   https://arxiv.org/abs/2601.10227. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_10227.SemigroupCorrespondence
public import Papers.arxiv_2601_10227.MaximalPartitionFamilies
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Symmetric Numerical Semigroups and Maximum Missing Parts

This module formalizes the Frobenius-stratum comparison `#NS(k) < #U(k)` (with boundary errata at
`k = 1, 2`), the structural lemmas on `\bar{U}(λ_t)` (, ,
 and worked examples), and the bijection `\bar{U}(L) ≃ {S ∈ SNS | F(S) = L}` for
prime `L > 3` from Section 3 of Lorenzo Campioni, *Unrefinable Partitions into
Distinct Parts and Numerical Semigroups* (`arXiv:2601.10227v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2601_10227.numericalSemigroupsOfFrobenius`,
  `Papers.arxiv_2601_10227.ncard_numericalSemigroupsOfFrobenius_lt`,
  `Papers.arxiv_2601_10227.ncard_numericalSemigroupsOfFrobenius_lt_two_parts`,
  `Papers.arxiv_2601_10227.ncard_numericalSemigroupsOfFrobenius_two`,
  `Papers.arxiv_2601_10227.counterexample_ns_lt_u_one`,
  `Papers.arxiv_2601_10227.counterexample_ns_lt_u_two_ge_two`.
- `Papers.arxiv_2601_10227.mem_parts_iff_sub_mem_missingParts_of_isMaxMissing`,
  `Papers.arxiv_2601_10227.half_largestPart_notMem_parts_of_isMaxMissing`,
  `Papers.arxiv_2601_10227.exists_addSubmonoid_of_isMaxMissing_odd`,
  `Papers.arxiv_2601_10227.example685Partition₁`,
  `Papers.arxiv_2601_10227.example685Partition₂`.
- `Papers.arxiv_2601_10227.exists_addSubmonoid_of_isMaxMissing_odd_coprime_three`,
  `Papers.arxiv_2601_10227.exists_addSubmonoid_of_isMaxMissing_prime`,
  `Papers.arxiv_2601_10227.remarkThreePartition`,
  `Papers.arxiv_2601_10227.symmetricNumericalSemigroupsOfFrobenius`,
  `Papers.arxiv_2601_10227.maxMissingEquivSymmetricSemigroup`,
  `Papers.arxiv_2601_10227.ncard_maxMissingUnrefinableOfLargestPart_eq_symmetric`.

## Source correspondence

Specification file: `main.tex` (`arXiv:2601.10227v1`).

- `main.tex:646-655` (Lemma 7): `numericalSemigroupsOfFrobenius`,
  `ncard_numericalSemigroupsOfFrobenius_lt`, `ncard_numericalSemigroupsOfFrobenius_lt_two_parts`,
  `ncard_numericalSemigroupsOfFrobenius_two`, `counterexample_ns_lt_u_one`,
  `counterexample_ns_lt_u_two_ge_two`.
- `main.tex:659-687` (Lemmas 8–10, –, Example 11):
  `mem_parts_iff_sub_mem_missingParts_of_isMaxMissing`,
  `half_largestPart_notMem_parts_of_isMaxMissing`, `exists_addSubmonoid_of_isMaxMissing_odd`,
  `example685Partition₁`, `example685Partition₂`.
- `main.tex:689-714` (Corollaries 2–3 , Remark, Theorem 1 ):
  `exists_addSubmonoid_of_isMaxMissing_odd_coprime_three`,
  `exists_addSubmonoid_of_isMaxMissing_prime`, `remarkThreePartition`,
  `maxMissingEquivSymmetricSemigroup`, `ncard_maxMissingUnrefinableOfLargestPart_eq_symmetric`.

## Formalization Notes

- `main.tex:646-651`: `#NS(1) = 1 = #U(1)` (`counterexample_ns_lt_u_one`), and with `len(λ) ≥ 2`,
  `#NS(2) = 1 = #{λ ∈ U(2) | len(λ) ≥ 2}` (`counterexample_ns_lt_u_two_ge_two`).
-/

public section

namespace Papers.arxiv_2601_10227

section SharedHelpers

private lemma sigma_mk_distinct_eq_iff {N₁ N₂ : ℕ} {p₁ : N₁.Partition} {p₂ : N₂.Partition}
    (hp₁ : p₁ ∈ Nat.Partition.distincts N₁) (hp₂ : p₂ ∈ Nat.Partition.distincts N₂) :
    (⟨N₁, p₁⟩ : Σ N : ℕ, N.Partition) = ⟨N₂, p₂⟩ ↔ p₁.parts.toFinset = p₂.parts.toFinset := by
  refine ⟨congrArg (fun z : Σ N : ℕ, N.Partition ↦ z.2.parts.toFinset), fun h ↦ ?_⟩
  have hp₁' : p₁.parts.Nodup := by
    simpa [Nat.Partition.distincts, Multiset.nodup_iff_count_le_one] using hp₁
  have hp₂' : p₂.parts.Nodup := by
    simpa [Nat.Partition.distincts, Multiset.nodup_iff_count_le_one] using hp₂
  have hparts : p₁.parts = p₂.parts := by
    simpa [Multiset.dedup_eq_self.mpr hp₁', Multiset.dedup_eq_self.mpr hp₂'] using
      congrArg Finset.val h
  have hN : N₁ = N₂ := by rw [← p₁.parts_sum, ← p₂.parts_sum, hparts]
  subst hN; exact congrArg (Sigma.mk _) (Nat.Partition.ext hparts)

private lemma missingParts_distinctPartitionOfFinset_eq {S M : Finset ℕ} (L : ℕ)
    (hpos : ∀ x ∈ S, 0 < x) (hmax : S.max.getD 0 = L)
    (hM : ∀ x ∈ M, 1 ≤ x ∧ x ≤ L) (hcheck : ∀ x ≤ L, x ∈ M ↔ 1 ≤ x ∧ x ∉ S) :
    missingParts (distinctPartitionOfFinset S hpos) = M := by
  ext x
  rw [mem_missingParts_iff, largestPart_distinctPartitionOfFinset,
    mem_parts_distinctPartitionOfFinset, hmax]
  rcases le_or_gt x L with hle | hgt
  · rw [hcheck x hle]; exact ⟨fun ⟨⟨h1, _⟩, hn⟩ ↦ ⟨h1, hn⟩, fun ⟨h1, hn⟩ ↦ ⟨⟨h1, hle⟩, hn⟩⟩
  · exact ⟨fun ⟨⟨_, hle⟩, _⟩ ↦ by omega, fun hx ↦ by have := (hM x hx).2; omega⟩

private lemma isUnrefinable_distinctPartitionOfFinset {S M : Finset ℕ}
    (hpos : ∀ x ∈ S, 0 < x) (hmiss : missingParts (distinctPartitionOfFinset S hpos) = M)
    (hdec : ∀ a ∈ M, ∀ b ∈ M, a < b → a + b ∉ S) :
    IsUnrefinable (distinctPartitionOfFinset S hpos) := by
  refine isUnrefinable_iff_forall_pair_missingParts.mpr
    ⟨distinctPartitionOfFinset_mem_distincts _ _, fun a ha b hb hab ↦ ?_⟩
  rw [hmiss] at ha hb; rw [mem_parts_distinctPartitionOfFinset]; exact hdec a ha b hb hab

private lemma pos_weight_of_largestPart_pos {N : ℕ} {p : N.Partition} (hL : 0 < p.largestPart) :
    0 < N := by
  by_contra h0; obtain rfl : N = 0 := by omega
  rw [Nat.Partition.largestPart_zero] at hL; omega

end SharedHelpers

section CardinalityComparisonNSAndU

/-- Set `NS(k)` of numerical semigroups with Frobenius number `k`. -/
def numericalSemigroupsOfFrobenius (k : ℕ) : Set (AddSubmonoid ℕ) :=
  {S | S.IsNumericalSemigroup ∧ S.numericalFrobenius = (k : ℤ)}

theorem numericalSemigroupsOfFrobenius_def (k : ℕ) :
    numericalSemigroupsOfFrobenius k =
      {S | S.IsNumericalSemigroup ∧ S.numericalFrobenius = (k : ℤ)} := by rfl

@[simp]
theorem mem_numericalSemigroupsOfFrobenius_iff {k : ℕ} {S : AddSubmonoid ℕ} :
    S ∈ numericalSemigroupsOfFrobenius k ↔
      S.IsNumericalSemigroup ∧ S.numericalFrobenius = (k : ℤ) := by rfl

private noncomputable def semigroupToPartition (S : AddSubmonoid ℕ) : Σ N : ℕ, N.Partition := by
  classical
  exact if hS : S.IsNumericalSemigroup then numericalSemigroupPartition S hS
    else ⟨_, completePartition 0⟩

private lemma semigroupToPartition_of_isNumerical {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) :
    semigroupToPartition S = numericalSemigroupPartition S hS := by
  unfold semigroupToPartition; split_ifs; rfl

private lemma ne_top_of_mem_numericalSemigroupsOfFrobenius {k : ℕ} {S : AddSubmonoid ℕ}
    (hS : S ∈ numericalSemigroupsOfFrobenius k) : S ≠ ⊤ := by
  rintro rfl; have hF := (mem_numericalSemigroupsOfFrobenius_iff.mp hS).2
  rw [AddSubmonoid.numericalFrobenius_top] at hF; omega

private lemma mapsTo_semigroupToPartition (k : ℕ) :
    Set.MapsTo semigroupToPartition (numericalSemigroupsOfFrobenius k)
      (unrefinableOfLargestPart k) := by
  intro S hS; obtain ⟨hnum, hF⟩ := mem_numericalSemigroupsOfFrobenius_iff.mp hS
  rw [semigroupToPartition_of_isNumerical hnum, mem_unrefinableOfLargestPart_iff]
  have hlp := numericalFrobenius_eq_largestPart hnum
    (ne_top_of_mem_numericalSemigroupsOfFrobenius hS)
  exact ⟨numericalSemigroupPartition_isUnrefinable S hnum, by omega⟩

private lemma injOn_semigroupToPartition (k : ℕ) :
    Set.InjOn semigroupToPartition (numericalSemigroupsOfFrobenius k) := by
  intro S₁ h₁ S₂ h₂ heq
  obtain ⟨hnum₁, _⟩ := mem_numericalSemigroupsOfFrobenius_iff.mp h₁
  obtain ⟨hnum₂, _⟩ := mem_numericalSemigroupsOfFrobenius_iff.mp h₂
  rw [semigroupToPartition_of_isNumerical hnum₁, semigroupToPartition_of_isNumerical hnum₂] at heq
  exact numericalSemigroupPartition_injective hnum₁ hnum₂ heq

/-- For every `k : ℕ`, `NS(k)` is finite. -/
theorem finite_numericalSemigroupsOfFrobenius (k : ℕ) :
    (numericalSemigroupsOfFrobenius k).Finite :=
  ((finite_unrefinableOfLargestPart k).subset
    (mapsTo_semigroupToPartition k).image_subset).of_finite_image (injOn_semigroupToPartition k)

/-- Weak cardinality inequality `#NS(k) ≤ #U(k)` for every `k : ℕ`. -/
theorem ncard_numericalSemigroupsOfFrobenius_le (k : ℕ) :
    (numericalSemigroupsOfFrobenius k).ncard ≤ (unrefinableOfLargestPart k).ncard :=
  Set.ncard_le_ncard_of_injOn semigroupToPartition (mapsTo_semigroupToPartition k)
    (injOn_semigroupToPartition k) (finite_unrefinableOfLargestPart k)

private lemma two_le_card_parts_of_mem_numericalSemigroupsOfFrobenius {k : ℕ} (hk : 2 ≤ k)
    {S : AddSubmonoid ℕ} (hS : S ∈ numericalSemigroupsOfFrobenius k) :
    2 ≤ (semigroupToPartition S).2.parts.card := by
  obtain ⟨hnum, hF⟩ := mem_numericalSemigroupsOfFrobenius_iff.mp hS
  rw [semigroupToPartition_of_isNumerical hnum]
  have hk_not : k ∉ S := ((AddSubmonoid.numericalFrobenius_eq_natCast_iff S k).mp hF).1
  have h1_not : 1 ∉ S := fun h1 ↦ hk_not ((show k = k • 1 by simp) ▸ nsmul_mem h1 k)
  have hmem : ∀ x ∉ S, x ∈ (numericalSemigroupPartition S hnum).2.parts.toFinset := fun x hx ↦
    Multiset.mem_toFinset.mpr <| by_contra fun hxp ↦ hx <| by
      change x ∈ (S : Set ℕ)
      rw [← partitionNumericalSet_numericalSemigroupPartition S hnum, mem_partitionNumericalSet_iff]
      exact hxp
  have hcard : 1 < (numericalSemigroupPartition S hnum).2.parts.toFinset.card :=
    Finset.one_lt_card.mpr ⟨1, hmem 1 h1_not, k, hmem k hk_not, by omega⟩
  rwa [← card_toFinset_parts_of_mem_distincts (numericalSemigroupPartition_mem_distincts S hnum)]

private def tailOneMissingPartition (k : ℕ) (_hk : 2 ≤ k) :
    (∑ x ∈ Finset.Icc 2 k, x).Partition :=
  distinctPartitionOfFinset (Finset.Icc 2 k) fun _ hx ↦
    lt_of_lt_of_le (by decide : 0 < 2) (Finset.mem_Icc.mp hx).1

private lemma largestPart_tailOneMissingPartition {k : ℕ} (hk : 2 ≤ k) :
    (tailOneMissingPartition k hk).largestPart = k := by
  rw [Nat.Partition.largestPart_eq_iff (by omega), tailOneMissingPartition]
  refine ⟨?_, fun a ha ↦ ?_⟩ <;> rw [mem_parts_distinctPartitionOfFinset, Finset.mem_Icc] at * <;>
    omega

private lemma tailOneMissingPartition_isUnrefinable {k : ℕ} (hk : 2 ≤ k) :
    IsUnrefinable (tailOneMissingPartition k hk) := by
  refine isUnrefinable_of_card_missingParts_le_one (distinctPartitionOfFinset_mem_distincts _ _) ?_
  have hmiss : missingParts (tailOneMissingPartition k hk) = {1} := by
    ext x
    rw [mem_missingParts_iff, largestPart_tailOneMissingPartition hk, tailOneMissingPartition,
      mem_parts_distinctPartitionOfFinset, Finset.mem_Icc, Finset.mem_singleton]
    omega
  rw [hmiss, Finset.card_singleton]

/-- Strict inequality `#NS(k) < #U(k)` for `3 ≤ k` even among partitions with at least two parts.
-/
theorem ncard_numericalSemigroupsOfFrobenius_lt_two_parts {k : ℕ} (hk : 3 ≤ k) :
    (numericalSemigroupsOfFrobenius k).ncard <
      ({x ∈ unrefinableOfLargestPart k | 2 ≤ x.2.parts.card}).ncard := by
  let U2 := {x ∈ unrefinableOfLargestPart k | 2 ≤ x.2.parts.card}
  have hU2_fin : U2.Finite := (finite_unrefinableOfLargestPart k).subset fun _ hx ↦ hx.1
  have hmaps : Set.MapsTo semigroupToPartition (numericalSemigroupsOfFrobenius k) U2 :=
    fun S hS ↦ ⟨mapsTo_semigroupToPartition k hS,
      two_le_card_parts_of_mem_numericalSemigroupsOfFrobenius (by omega) hS⟩
  have hnot : (⟨_, tailOneMissingPartition k (by omega)⟩ : Σ N : ℕ, N.Partition) ∉
      semigroupToPartition '' numericalSemigroupsOfFrobenius k := by
    rintro ⟨S, hS, heq⟩; obtain ⟨hnum, _⟩ := mem_numericalSemigroupsOfFrobenius_iff.mp hS
    rw [semigroupToPartition_of_isNumerical hnum] at heq
    have hset : partitionNumericalSet (numericalSemigroupPartition S hnum).2 =
        partitionNumericalSet (tailOneMissingPartition k (by omega)) :=
      congrArg (fun z : Σ N : ℕ, N.Partition ↦ partitionNumericalSet z.2) heq
    rw [partitionNumericalSet_numericalSemigroupPartition S hnum] at hset
    have hmem : ∀ y, y ∈ (S : Set ℕ) ↔ y ∉ Finset.Icc 2 k := fun y ↦ by
      rw [hset, mem_partitionNumericalSet_iff, tailOneMissingPartition,
        mem_parts_distinctPartitionOfFinset]
    exact (hmem (1 + 1)).mp (S.add_mem ((hmem 1).mpr (by simp)) ((hmem 1).mpr (by simp)))
      (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hsub : semigroupToPartition '' numericalSemigroupsOfFrobenius k ⊂ U2 := by
    refine ⟨hmaps.image_subset, fun hsup ↦ hnot (hsup ⟨?_, ?_⟩)⟩
    · rw [mem_unrefinableOfLargestPart_iff]
      exact ⟨tailOneMissingPartition_isUnrefinable (by omega),
        largestPart_tailOneMissingPartition (by omega)⟩
    · rw [tailOneMissingPartition, card_parts_distinctPartitionOfFinset, Nat.card_Icc]; omega
  rw [← (injOn_semigroupToPartition k).ncard_image]; exact Set.ncard_lt_ncard hsub hU2_fin

/-- Strict inequality `#NS(k) < #U(k)` for every `k ≥ 3`. -/
theorem ncard_numericalSemigroupsOfFrobenius_lt {k : ℕ} (hk : 3 ≤ k) :
    (numericalSemigroupsOfFrobenius k).ncard < (unrefinableOfLargestPart k).ncard :=
  lt_of_lt_of_le (ncard_numericalSemigroupsOfFrobenius_lt_two_parts hk)
    (Set.ncard_le_ncard (fun _ hx ↦ hx.1) (finite_unrefinableOfLargestPart k))

private lemma ns_one_eq :
    numericalSemigroupsOfFrobenius 1 = {AddSubmonoid.closure ({2, 3} : Set ℕ)} := by
  ext S; rw [mem_numericalSemigroupsOfFrobenius_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨_, hF⟩ ↦ ?_, fun h ↦ h ▸ ⟨AddSubmonoid.isNumericalSemigroup_closure_two_three,
    (AddSubmonoid.numericalFrobenius_eq_natCast_iff _ 1).mpr
      ⟨by simp [AddSubmonoid.mem_closure_two_three_iff], fun k hk ↦ by
        simp [AddSubmonoid.mem_closure_two_three_iff]; omega⟩⟩⟩
  obtain ⟨h1, htail⟩ := (AddSubmonoid.numericalFrobenius_eq_natCast_iff S 1).mp hF
  ext n; rw [AddSubmonoid.mem_closure_two_three_iff]
  rcases (by omega : n = 0 ∨ n = 1 ∨ 2 ≤ n) with rfl | rfl | h2
  · simp [S.zero_mem]
  · simp [h1]
  · simp [h2, htail n (by omega)]

private lemma ns_two_eq :
    numericalSemigroupsOfFrobenius 2 = {AddSubmonoid.closure ({3, 4, 5} : Set ℕ)} := by
  ext S; rw [mem_numericalSemigroupsOfFrobenius_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨_, hF⟩ ↦ ?_, fun h ↦ h ▸ ⟨AddSubmonoid.isNumericalSemigroup_closure_three_four_five,
    (AddSubmonoid.numericalFrobenius_eq_natCast_iff _ 2).mpr
      ⟨by simp [AddSubmonoid.mem_closure_three_four_five_iff], fun k hk ↦ by
        simp [AddSubmonoid.mem_closure_three_four_five_iff]; omega⟩⟩⟩
  obtain ⟨h2, htail⟩ := (AddSubmonoid.numericalFrobenius_eq_natCast_iff S 2).mp hF
  have h1 : 1 ∉ S := fun h ↦ h2 (S.add_mem h h)
  ext n; rw [AddSubmonoid.mem_closure_three_four_five_iff]
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ 3 ≤ n) with rfl | rfl | rfl | h3
  · simp [S.zero_mem]
  · simp [h1]
  · simp [h2]
  · simp [h3, htail n (by omega)]

private lemma unrefinableOfLargestPart_one_eq :
    unrefinableOfLargestPart 1 = {⟨_, completePartition 1⟩} := by
  ext ⟨N, p⟩; rw [mem_unrefinableOfLargestPart_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hp, hlp⟩ ↦ ?_, fun h ↦ by
    cases h; exact ⟨completePartition_isUnrefinable 1, largestPart_completePartition 1⟩⟩
  dsimp only at hp hlp
  have hp_dist := (isUnrefinable_iff.mp hp).1
  have h1 : 1 ∈ p.parts.toFinset := Multiset.mem_toFinset.mpr
    (hlp ▸ Nat.Partition.largestPart_mem_parts
      (pos_weight_of_largestPart_pos (by rw [hlp]; decide)) p)
  have hparts : p.parts.toFinset = {1} := by
    ext y; rw [Multiset.mem_toFinset, Finset.mem_singleton]
    refine ⟨fun hy ↦ ?_, fun hy ↦ hy ▸ Multiset.mem_toFinset.mp h1⟩
    have := p.parts_pos hy; have := (Nat.Partition.le_largestPart_of_mem hy).trans_eq hlp; omega
  refine (sigma_mk_distinct_eq_iff hp_dist (completePartition_mem_distincts 1)).mpr ?_
  rw [hparts, toFinset_parts_completePartition]; decide

private lemma unrefinableOfLargestPart_two_eq :
    unrefinableOfLargestPart 2 =
      {⟨_, tailOneMissingPartition 2 le_rfl⟩, ⟨_, completePartition 2⟩} := by
  ext ⟨N, p⟩
  rw [mem_unrefinableOfLargestPart_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hp, hlp⟩ ↦ ?_, fun h ↦ ?_⟩
  · dsimp only at hp hlp
    have hp_dist := (isUnrefinable_iff.mp hp).1
    have h2 : 2 ∈ p.parts.toFinset := Multiset.mem_toFinset.mpr
      (hlp ▸ Nat.Partition.largestPart_mem_parts
        (pos_weight_of_largestPart_pos (by rw [hlp]; decide)) p)
    have hsub : p.parts.toFinset ⊆ {1, 2} := fun y hy ↦ by
      rw [Multiset.mem_toFinset] at hy
      have := p.parts_pos hy; have := (Nat.Partition.le_largestPart_of_mem hy).trans_eq hlp
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    by_cases h1 : 1 ∈ p.parts.toFinset
    · right
      refine (sigma_mk_distinct_eq_iff hp_dist (completePartition_mem_distincts 2)).mpr ?_
      rw [toFinset_parts_completePartition]
      exact Finset.Subset.antisymm (hsub.trans (by decide)) fun y hy ↦ by
        rcases (by decide : ∀ z ∈ Finset.Icc 1 2, z = 1 ∨ z = 2) y hy with rfl | rfl <;>
          assumption
    · left
      refine (sigma_mk_distinct_eq_iff hp_dist (distinctPartitionOfFinset_mem_distincts _ _)).mpr ?_
      rw [toFinset_parts_distinctPartitionOfFinset]
      exact Finset.Subset.antisymm (fun y hy ↦ by
        have := hsub hy; simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl
        · exact absurd hy h1
        · decide) (fun y hy ↦ (by decide : ∀ z ∈ Finset.Icc 2 2, z = 2) y hy ▸ h2)
  · rcases h with h | h <;> cases h
    · exact ⟨tailOneMissingPartition_isUnrefinable le_rfl,
        largestPart_tailOneMissingPartition le_rfl⟩
    · exact ⟨completePartition_isUnrefinable 2, largestPart_completePartition 2⟩

/-- At `k = 2` on `Nat.Partition` (including the 1-part partition `(2)`), `#NS(2) = 1 < 2 = #U(2)`.
-/
theorem ncard_numericalSemigroupsOfFrobenius_two :
    (numericalSemigroupsOfFrobenius 2).ncard = 1 ∧ (unrefinableOfLargestPart 2).ncard = 2 ∧
      (numericalSemigroupsOfFrobenius 2).ncard < (unrefinableOfLargestPart 2).ncard := by
  have hne : (⟨_, tailOneMissingPartition 2 le_rfl⟩ : Σ N : ℕ, N.Partition) ≠
      ⟨_, completePartition 2⟩ := by
    intro heq; have hfst := congrArg Sigma.fst heq; dsimp only at hfst
    have h1 : (∑ x ∈ Finset.Icc 2 2, x) = 2 := by decide
    have h2 : triangularNumber 2 = 3 := by simp [triangularNumber_succ]
    omega
  have h1 : (numericalSemigroupsOfFrobenius 2).ncard = 1 := by rw [ns_two_eq, Set.ncard_singleton]
  have h2 : (unrefinableOfLargestPart 2).ncard = 2 := by
    rw [unrefinableOfLargestPart_two_eq, Set.ncard_pair hne]
  exact ⟨h1, h2, by omega⟩

/-- Boundary case at `k = 1`: `#NS(1) = 1 = #U(1)` (and `U(1)` has no partition with at least two
parts), refuting `#NS(1) < #U(1)`. -/
theorem counterexample_ns_lt_u_one :
    numericalSemigroupsOfFrobenius 1 = {AddSubmonoid.closure ({2, 3} : Set ℕ)} ∧
      unrefinableOfLargestPart 1 = {⟨_, completePartition 1⟩} ∧
      (numericalSemigroupsOfFrobenius 1).ncard = 1 ∧ (unrefinableOfLargestPart 1).ncard = 1 ∧
      ¬ (numericalSemigroupsOfFrobenius 1).ncard < (unrefinableOfLargestPart 1).ncard ∧
      {x ∈ unrefinableOfLargestPart 1 | 2 ≤ x.2.parts.card} = ∅ ∧
      ({x ∈ unrefinableOfLargestPart 1 | 2 ≤ x.2.parts.card}).ncard = 0 := by
  have hU2_eq : {x ∈ unrefinableOfLargestPart 1 | 2 ≤ x.2.parts.card} = ∅ := by
    ext x; simp only [Set.mem_sep_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hx; rw [unrefinableOfLargestPart_one_eq, Set.mem_singleton_iff] at hx; rw [hx]; dsimp only
    have hc := card_toFinset_parts_of_mem_distincts (completePartition_mem_distincts 1)
    rw [toFinset_parts_completePartition, Nat.card_Icc] at hc; omega
  have hnc1 : (numericalSemigroupsOfFrobenius 1).ncard = 1 := by rw [ns_one_eq, Set.ncard_singleton]
  have hnc2 : (unrefinableOfLargestPart 1).ncard = 1 := by
    rw [unrefinableOfLargestPart_one_eq, Set.ncard_singleton]
  exact ⟨ns_one_eq, unrefinableOfLargestPart_one_eq, hnc1, hnc2, by omega, hU2_eq, by
    rw [hU2_eq, Set.ncard_empty]⟩

/-- Boundary case at `k = 2` for partitions with at least two parts:
`{x ∈ U(2) | 2 ≤ x.2.parts.card} = {⟨3, completePartition 2⟩}` has cardinality `1 = #NS(2)`. -/
theorem counterexample_ns_lt_u_two_ge_two :
    {x ∈ unrefinableOfLargestPart 2 | 2 ≤ x.2.parts.card} = {⟨_, completePartition 2⟩} ∧
      triangularNumber 2 = 3 ∧
      ({x ∈ unrefinableOfLargestPart 2 | 2 ≤ x.2.parts.card}).ncard = 1 ∧
      (numericalSemigroupsOfFrobenius 2).ncard = 1 ∧
      ¬ (numericalSemigroupsOfFrobenius 2).ncard <
          ({x ∈ unrefinableOfLargestPart 2 | 2 ≤ x.2.parts.card}).ncard := by
  have hc_tail : (tailOneMissingPartition 2 le_rfl).parts.card = 1 := by
    rw [tailOneMissingPartition, card_parts_distinctPartitionOfFinset]; decide
  have hc_comp : (completePartition 2).parts.card = 2 := by
    have hc := card_toFinset_parts_of_mem_distincts (completePartition_mem_distincts 2)
    rw [toFinset_parts_completePartition, Nat.card_Icc] at hc; omega
  have hU2_eq : {x ∈ unrefinableOfLargestPart 2 | 2 ≤ x.2.parts.card} =
      {⟨_, completePartition 2⟩} := by
    ext x; rw [Set.mem_sep_iff, unrefinableOfLargestPart_two_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    exact ⟨fun ⟨hx, hcard⟩ ↦ hx.resolve_left (fun h ↦ by subst h; dsimp only at hcard; omega),
      fun h ↦ ⟨Or.inr h, by subst h; dsimp only; omega⟩⟩
  have hnc_u2 : ({x ∈ unrefinableOfLargestPart 2 | 2 ≤ x.2.parts.card}).ncard = 1 := by
    rw [hU2_eq, Set.ncard_singleton]
  exact ⟨hU2_eq, by simp [triangularNumber_succ], hnc_u2,
    ncard_numericalSemigroupsOfFrobenius_two.1,
    by rw [hnc_u2, ncard_numericalSemigroupsOfFrobenius_two.1]; omega⟩

end CardinalityComparisonNSAndU

section MaxMissingStructure

private lemma card_missingParts_lt_half_of_fold_mem {N : ℕ} {p : N.Partition} (hp : IsUnrefinable p)
    {z : ℕ} (hz1 : 1 ≤ z) (hzL : z ≤ p.largestPart / 2) (hz_part : z ∈ p.parts)
    (hcomp : 2 * z ≠ p.largestPart → p.largestPart - z ∈ p.parts) :
    (missingParts p).card < p.largestPart / 2 := by
  let L := p.largestPart
  let f : ℕ → ℕ := fun y ↦ if y ≤ L / 2 then y else L - y
  have hf_maps : Set.MapsTo f (missingParts p) ((Finset.Icc 1 (L / 2)).erase z) := by
    intro y hy; have hy' := mem_missingParts_iff.mp hy
    have hylt : y < L := lt_largestPart_of_mem_missingParts hy
    rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_Icc]
    refine ⟨?_, by dsimp only [f]; split_ifs <;> omega⟩
    dsimp only [f]; split_ifs with hyle
    · exact fun heq ↦ hy'.2 (heq ▸ hz_part)
    · exact fun heq ↦ hy'.2 ((show y = L - z by omega) ▸ hcomp (by omega))
  have hf_inj : Set.InjOn f (missingParts p) := by
    intro x hx y hy hxy
    have hxl := lt_largestPart_of_mem_missingParts hx
    have hyl := lt_largestPart_of_mem_missingParts hy
    dsimp only [f] at hxy; split_ifs at hxy with h1 h2 h2
    · exact hxy
    · exact absurd ((show y = L - x by omega) ▸ sub_mem_parts_of_mem_missingParts hp hx
        (by omega)) (mem_missingParts_iff.mp hy).2
    · exact absurd ((show x = L - y by omega) ▸ sub_mem_parts_of_mem_missingParts hp hy
        (by omega)) (mem_missingParts_iff.mp hx).2
    · omega
  have hle := Finset.card_le_card_of_injOn f hf_maps hf_inj
  have hcard_erase : ((Finset.Icc 1 (L / 2)).erase z).card + 1 = L / 2 := by
    rw [Finset.card_erase_add_one (Finset.mem_Icc.mpr ⟨hz1, hzL⟩), Nat.card_Icc]; omega
  omega

/-- Mirror characterization of missing parts: for `p ∈ \bar{U}` and `1 ≤ x < p.largestPart` with
`2 * x ≠ p.largestPart`, `x ∈ p.parts` if and only if `p.largestPart - x ∈ missingParts p`. -/
theorem mem_parts_iff_sub_mem_missingParts_of_isMaxMissing {N : ℕ} {p : N.Partition}
    (hp : IsMaxMissingUnrefinable p) {x : ℕ} (hx1 : 1 ≤ x) (hxL : x < p.largestPart)
    (hne : 2 * x ≠ p.largestPart) :
    x ∈ p.parts ↔ p.largestPart - x ∈ missingParts p := by
  obtain ⟨hunref, hcard⟩ := isMaxMissingUnrefinable_iff.mp hp
  refine ⟨fun hx_part ↦ by_contra fun hnot ↦ ?_, fun hsub ↦ ?_⟩
  · have hcomp_part : p.largestPart - x ∈ p.parts :=
      by_contra fun hnp ↦ hnot (mem_missingParts_iff.mpr ⟨⟨by omega, by omega⟩, hnp⟩)
    let z := min x (p.largestPart - x)
    have hz : z ∈ p.parts ∧ (2 * z ≠ p.largestPart → p.largestPart - z ∈ p.parts) := by
      rcases le_total x (p.largestPart - x) with hle | hle
      · simpa [z, min_eq_left hle] using ⟨hx_part, fun _ ↦ hcomp_part⟩
      · simpa [z, min_eq_right hle, show p.largestPart - (p.largestPart - x) = x by omega]
          using ⟨hcomp_part, fun _ ↦ hx_part⟩
    have hlt := card_missingParts_lt_half_of_fold_mem hunref (by omega) (by omega) hz.1 hz.2
    omega
  · have hmem := sub_mem_parts_of_mem_missingParts hunref hsub (by omega)
    rwa [show p.largestPart - (p.largestPart - x) = x by omega] at hmem

/-- Half-largest-part exclusion: for `p ∈ \bar{U}`, no part `x` satisfies
`2 * x = p.largestPart`. -/
theorem half_largestPart_notMem_parts_of_isMaxMissing {N : ℕ} {p : N.Partition}
    (hp : IsMaxMissingUnrefinable p) {x : ℕ} (hx : 2 * x = p.largestPart) :
    x ∉ p.parts := by
  intro hx_part; obtain ⟨hunref, hcard⟩ := isMaxMissingUnrefinable_iff.mp hp
  have hlt := card_missingParts_lt_half_of_fold_mem hunref (p.parts_pos hx_part) (by omega)
    hx_part (fun hne ↦ absurd hx hne)
  omega

/-- For `p ∈ \bar{U}` with even `p.largestPart`, `p.largestPart / 2 ∉ p.parts`. -/
theorem even_half_largestPart_notMem_parts_of_isMaxMissing {N : ℕ} {p : N.Partition}
    (hp : IsMaxMissingUnrefinable p) (heven : Even p.largestPart) :
    p.largestPart / 2 ∉ p.parts := by
  obtain ⟨k, hk⟩ := heven; exact half_largestPart_notMem_parts_of_isMaxMissing hp (by omega)

/-- Over `ℚ`, `(p.largestPart : ℚ) / 2` never equals a part of `p ∈ \bar{U}`. -/
theorem rat_half_largestPart_notMem_parts_of_isMaxMissing {N : ℕ} {p : N.Partition}
    (hp : IsMaxMissingUnrefinable p) :
    (p.largestPart : ℚ) / 2 ∉ (fun y : ℕ ↦ (y : ℚ)) '' {y | y ∈ p.parts} := by
  rintro ⟨y, hy, hyq⟩
  exact half_largestPart_notMem_parts_of_isMaxMissing hp
    (by exact_mod_cast (show (2 : ℚ) * y = p.largestPart by linarith)) hy

/-- If `p ∈ \bar{U}` has odd largest part `λ_t` and `λ_t ≠ 3 * μ` for every missing part `μ`,
then `partitionNumericalSet p` is the carrier of a numerical semigroup. -/
theorem exists_addSubmonoid_of_isMaxMissing_odd {N : ℕ} {p : N.Partition}
    (hp : IsMaxMissingUnrefinable p) (hodd : Odd p.largestPart)
    (h3 : ∀ μ ∈ missingParts p, p.largestPart ≠ 3 * μ) :
    ∃ S : AddSubmonoid ℕ, (S : Set ℕ) = partitionNumericalSet p ∧ S.IsNumericalSemigroup := by
  rw [exists_addSubmonoid_partitionNumericalSet_iff]
  intro a ha b hb; rw [mem_partitionNumericalSet_iff] at ha hb ⊢; intro hab
  have hunref := (isMaxMissingUnrefinable_iff.mp hp).1
  have hab_pos : 0 < a + b := p.parts_pos hab
  have hab_le := Nat.Partition.le_largestPart_of_mem hab
  rcases eq_or_ne a 0 with rfl | ha0; · rw [zero_add] at hab; exact hb hab
  rcases eq_or_ne b 0 with rfl | hb0; · rw [add_zero] at hab; exact ha hab
  have haM : a ∈ missingParts p := mem_missingParts_iff.mpr ⟨⟨by omega, by omega⟩, ha⟩
  have hbM : b ∈ missingParts p := mem_missingParts_iff.mpr ⟨⟨by omega, by omega⟩, hb⟩
  have hpair := (isUnrefinable_iff_forall_pair_missingParts.mp hunref).2
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact hpair a haM b hbM hlt hab
  · rcases hodd with ⟨k, hk⟩
    have hcompM : p.largestPart - (a + a) ∈ missingParts p :=
      (mem_parts_iff_sub_mem_missingParts_of_isMaxMissing hp hab_pos (by omega) (by omega)).mp hab
    have hne : p.largestPart - (a + a) ≠ a := fun heq ↦ h3 a haM (by omega)
    have hsum_not : a + (p.largestPart - (a + a)) ∉ p.parts := by
      rcases lt_or_gt_of_ne hne with hlt' | hgt'
      · rw [add_comm]; exact hpair _ hcompM a haM hlt'
      · exact hpair a haM _ hcompM hgt'
    rw [show a + (p.largestPart - (a + a)) = p.largestPart - a by omega] at hsum_not
    exact ha ((mem_parts_iff_sub_mem_missingParts_of_isMaxMissing hp (by omega)
      (lt_largestPart_of_mem_missingParts haM) (by omega)).mpr
        (mem_missingParts_iff.mpr ⟨⟨by omega, by omega⟩, hsum_not⟩))
  · rw [add_comm] at hab; exact hpair b hbM a haM hgt hab

/-- The unrefinable partition `(1, 2, 3, 4, 7, 9, 10, 15)` of `41`. -/
def example685Partition₁ : (∑ x ∈ ({1, 2, 3, 4, 7, 9, 10, 15} : Finset ℕ), x).Partition :=
  distinctPartitionOfFinset {1, 2, 3, 4, 7, 9, 10, 15} (by decide)

theorem example685Partition₁_def : example685Partition₁ =
    distinctPartitionOfFinset {1, 2, 3, 4, 7, 9, 10, 15} (by decide) := by rfl

@[simp]
theorem largestPart_example685Partition₁ : example685Partition₁.largestPart = 15 := by
  rw [example685Partition₁_def, largestPart_distinctPartitionOfFinset]; decide

@[simp]
theorem missingParts_example685Partition₁ :
    missingParts example685Partition₁ = {5, 6, 8, 11, 12, 13, 14} :=
  missingParts_distinctPartitionOfFinset_eq 15 (by decide) (by decide) (by decide) (by decide)

/-- `(1, 2, 3, 4, 7, 9, 10, 15)` lies in `\bar{U}(15)` yet `S_λ` is not a numerical semigroup. -/
theorem example685Partition₁_not_semigroup :
    IsMaxMissingUnrefinable example685Partition₁ ∧ example685Partition₁.largestPart = 15 ∧
      ¬ ∃ S : AddSubmonoid ℕ,
        (S : Set ℕ) = partitionNumericalSet example685Partition₁ ∧ S.IsNumericalSemigroup := by
  have hunref := isUnrefinable_distinctPartitionOfFinset _ missingParts_example685Partition₁
    (by decide : ∀ a ∈ ({5, 6, 8, 11, 12, 13, 14} : Finset ℕ),
      ∀ b ∈ ({5, 6, 8, 11, 12, 13, 14} : Finset ℕ),
        a < b → a + b ∉ ({1, 2, 3, 4, 7, 9, 10, 15} : Finset ℕ))
  refine ⟨isMaxMissingUnrefinable_iff.mpr ⟨hunref, by
      rw [missingParts_example685Partition₁, largestPart_example685Partition₁]; decide⟩,
    largestPart_example685Partition₁, ?_⟩
  rw [exists_addSubmonoid_partitionNumericalSet_iff]; intro hadd
  have h5 : 5 ∈ partitionNumericalSet example685Partition₁ := by
    rw [mem_partitionNumericalSet_iff, example685Partition₁_def,
      mem_parts_distinctPartitionOfFinset]; decide
  have h10 := hadd 5 h5 5 h5
  rw [mem_partitionNumericalSet_iff, example685Partition₁_def,
    mem_parts_distinctPartitionOfFinset] at h10
  exact h10 (by decide)

/-- The unrefinable partition `(1, 2, 3, 5, 7, 9, 11, 15)` of `45`. -/
def example685Partition₂ : (∑ x ∈ ({1, 2, 3, 5, 7, 9, 11, 15} : Finset ℕ), x).Partition :=
  distinctPartitionOfFinset {1, 2, 3, 5, 7, 9, 11, 15} (by decide)

theorem example685Partition₂_def : example685Partition₂ =
    distinctPartitionOfFinset {1, 2, 3, 5, 7, 9, 11, 15} (by decide) := by rfl

@[simp]
theorem largestPart_example685Partition₂ : example685Partition₂.largestPart = 15 := by
  rw [example685Partition₂_def, largestPart_distinctPartitionOfFinset]; decide

@[simp]
theorem missingParts_example685Partition₂ :
    missingParts example685Partition₂ = {4, 6, 8, 10, 12, 13, 14} :=
  missingParts_distinctPartitionOfFinset_eq 15 (by decide) (by decide) (by decide) (by decide)

/-- `(1, 2, 3, 5, 7, 9, 11, 15)` lies in `\bar{U}(15)` and `S_μ` is a numerical semigroup. -/
theorem example685Partition₂_semigroup :
    IsMaxMissingUnrefinable example685Partition₂ ∧ example685Partition₂.largestPart = 15 ∧
      ∃ S : AddSubmonoid ℕ,
        (S : Set ℕ) = partitionNumericalSet example685Partition₂ ∧ S.IsNumericalSemigroup := by
  have hunref := isUnrefinable_distinctPartitionOfFinset _ missingParts_example685Partition₂
    (by decide : ∀ a ∈ ({4, 6, 8, 10, 12, 13, 14} : Finset ℕ),
      ∀ b ∈ ({4, 6, 8, 10, 12, 13, 14} : Finset ℕ),
        a < b → a + b ∉ ({1, 2, 3, 5, 7, 9, 11, 15} : Finset ℕ))
  have hmax : IsMaxMissingUnrefinable example685Partition₂ := isMaxMissingUnrefinable_iff.mpr
    ⟨hunref, by rw [missingParts_example685Partition₂, largestPart_example685Partition₂]; decide⟩
  exact ⟨hmax, largestPart_example685Partition₂,
    exists_addSubmonoid_of_isMaxMissing_odd hmax (by rw [largestPart_example685Partition₂]; decide)
      (by rw [missingParts_example685Partition₂, largestPart_example685Partition₂]; decide)⟩

end MaxMissingStructure

section PrimeFrobeniusSymmetricCorrespondence

/-- If `p ∈ \bar{U}` has odd largest part coprime to `3`, then `partitionNumericalSet p` is the
carrier of a numerical semigroup. -/
theorem exists_addSubmonoid_of_isMaxMissing_odd_coprime_three {N : ℕ} {p : N.Partition}
    (hp : IsMaxMissingUnrefinable p) (hodd : Odd p.largestPart)
    (hcop : Nat.Coprime p.largestPart 3) :
    ∃ S : AddSubmonoid ℕ, (S : Set ℕ) = partitionNumericalSet p ∧ S.IsNumericalSemigroup :=
  exists_addSubmonoid_of_isMaxMissing_odd hp hodd fun μ _ heq ↦ by
    have : 3 ∣ 1 := hcop ▸ Nat.dvd_gcd ⟨μ, heq⟩ dvd_rfl; omega

/-- If `p ∈ \bar{U}` and `p.largestPart` is a prime greater than `3`, then
`partitionNumericalSet p` is the carrier of a numerical semigroup. -/
theorem exists_addSubmonoid_of_isMaxMissing_prime {N : ℕ} {p : N.Partition}
    (hp : IsMaxMissingUnrefinable p) (hprime : Nat.Prime p.largestPart)
    (hgt : 3 < p.largestPart) :
    ∃ S : AddSubmonoid ℕ, (S : Set ℕ) = partitionNumericalSet p ∧ S.IsNumericalSemigroup := by
  have hodd : Odd p.largestPart := Nat.not_even_iff_odd.mp fun ⟨k, hk⟩ ↦ by
    rcases hprime.eq_one_or_self_of_dvd 2 ⟨k, by omega⟩ with h | h <;> omega
  refine exists_addSubmonoid_of_isMaxMissing_odd hp hodd fun μ _ heq ↦ ?_
  rcases hprime.eq_one_or_self_of_dvd 3 ⟨μ, heq⟩ with h | h <;> omega

/-- The partition `(2, 3)` of `5`. -/
def remarkThreePartition : (∑ x ∈ ({2, 3} : Finset ℕ), x).Partition :=
  distinctPartitionOfFinset {2, 3} (by decide)

theorem remarkThreePartition_def :
    remarkThreePartition = distinctPartitionOfFinset {2, 3} (by decide) := by rfl

/-- Boundary case at prime `λ_t = 3`: `(2, 3) ∈ \bar{U}(3)` with `3` prime, yet `S_{(2,3)}` is not
a numerical semigroup (`1 ∈ S_{(2,3)}` and `2 ∉ S_{(2,3)}`). -/
theorem remarkThreePartition_not_semigroup :
    IsMaxMissingUnrefinable remarkThreePartition ∧ remarkThreePartition.largestPart = 3 ∧
      Nat.Prime remarkThreePartition.largestPart ∧ ¬ ∃ S : AddSubmonoid ℕ,
        (S : Set ℕ) = partitionNumericalSet remarkThreePartition ∧ S.IsNumericalSemigroup := by
  have hlp : remarkThreePartition.largestPart = 3 := by
    rw [remarkThreePartition_def, largestPart_distinctPartitionOfFinset]; decide
  have hmiss : missingParts remarkThreePartition = {1} :=
    missingParts_distinctPartitionOfFinset_eq 3 (by decide) (by decide) (by decide) (by decide)
  have hunref := isUnrefinable_of_card_missingParts_le_one
    (distinctPartitionOfFinset_mem_distincts {2, 3} (by decide))
    (by rw [← remarkThreePartition_def, hmiss]; decide)
  refine ⟨isMaxMissingUnrefinable_iff.mpr ⟨hunref, by rw [hmiss, hlp]; decide⟩,
    hlp, by rw [hlp]; exact Nat.prime_three, ?_⟩
  rw [exists_addSubmonoid_partitionNumericalSet_iff]; intro hadd
  have h1 : 1 ∈ partitionNumericalSet remarkThreePartition := by
    rw [mem_partitionNumericalSet_iff, remarkThreePartition_def,
      mem_parts_distinctPartitionOfFinset]; decide
  have h2 := hadd 1 h1 1 h1
  rw [mem_partitionNumericalSet_iff, remarkThreePartition_def,
    mem_parts_distinctPartitionOfFinset] at h2
  exact h2 (by decide)

/-- Set `{S ∈ SNS | F(S) = L}` of symmetric numerical semigroups with Frobenius number `L`. -/
def symmetricNumericalSemigroupsOfFrobenius (L : ℕ) : Set (AddSubmonoid ℕ) :=
  {S | S.IsNumericalSemigroup ∧ S.IsSymmetricNumerical ∧ S.numericalFrobenius = (L : ℤ)}

theorem symmetricNumericalSemigroupsOfFrobenius_def (L : ℕ) :
    symmetricNumericalSemigroupsOfFrobenius L =
      {S | S.IsNumericalSemigroup ∧ S.IsSymmetricNumerical ∧ S.numericalFrobenius = (L : ℤ)} := by
  rfl

@[simp]
theorem mem_symmetricNumericalSemigroupsOfFrobenius_iff {L : ℕ} {S : AddSubmonoid ℕ} :
    S ∈ symmetricNumericalSemigroupsOfFrobenius L ↔
      S.IsNumericalSemigroup ∧ S.IsSymmetricNumerical ∧ S.numericalFrobenius = (L : ℤ) := by rfl

/-- Every symmetric numerical semigroup `S` with positive Frobenius number `L` maps under
`numericalSemigroupPartition` into `\bar{U}(L)`. -/
theorem numericalSemigroupPartition_mem_maxMissing_of_isSymmetric {L : ℕ} (hL : 0 < L)
    {S : AddSubmonoid ℕ} (hS : S ∈ symmetricNumericalSemigroupsOfFrobenius L) :
    numericalSemigroupPartition S (mem_symmetricNumericalSemigroupsOfFrobenius_iff.mp hS).1 ∈
      maxMissingUnrefinableOfLargestPart L := by
  obtain ⟨hnum, hsym, hF⟩ := mem_symmetricNumericalSemigroupsOfFrobenius_iff.mp hS
  have hproper : S ≠ ⊤ := by rintro rfl; rw [AddSubmonoid.numericalFrobenius_top] at hF; omega
  have hlp : (numericalSemigroupPartition S hnum).2.largestPart = L := by
    have := numericalFrobenius_eq_largestPart hnum hproper; omega
  have h2g : 2 * S.numericalGenus = L + 1 := by
    have hq : (S.numericalGenus : ℚ) = ((L : ℚ) + 1) / 2 := by
      rw [(isSymmetricNumerical_iff_genus_eq hnum).mp hsym, hF]; push_cast; ring
    exact_mod_cast (show ((2 * S.numericalGenus : ℕ) : ℚ) = ((L + 1 : ℕ) : ℚ) by
      push_cast; linarith)
  obtain ⟨k, hk⟩ := (isSymmetricNumerical_iff_odd_and_gaps.mp hsym).2.1
  rw [hF] at hk; lift k to ℕ using (by omega)
  have hsum := card_missingParts_add_card_parts (numericalSemigroupPartition_mem_distincts S hnum)
  rw [hlp, ← numericalGenus_eq_card_parts S hnum] at hsum
  rw [mem_maxMissingUnrefinableOfLargestPart_iff, isMaxMissingUnrefinable_iff]
  refine ⟨⟨numericalSemigroupPartition_isUnrefinable S hnum, ?_⟩, hlp⟩
  rw [hlp]; omega

private lemma add_mem_partitionNumericalSet_of_isMaxMissing_prime {N L : ℕ} {p : N.Partition}
    (hp : IsMaxMissingUnrefinable p) (hL : p.largestPart = L) (hprime : Nat.Prime L)
    (hgt : 3 < L) {a b : ℕ} (ha : a ∈ partitionNumericalSet p)
    (hb : b ∈ partitionNumericalSet p) : a + b ∈ partitionNumericalSet p := by
  obtain ⟨S, hS_eq, _⟩ := exists_addSubmonoid_of_isMaxMissing_prime hp (hL ▸ hprime) (hL ▸ hgt)
  rw [← hS_eq] at ha hb ⊢; exact S.add_mem ha hb

private lemma symmetric_of_isMaxMissing_prime {N L : ℕ} {p : N.Partition}
    (hp : IsMaxMissingUnrefinable p) (hL : p.largestPart = L) (hprime : Nat.Prime L)
    (hgt : 3 < L) (S : AddSubmonoid ℕ) (hS_eq : (S : Set ℕ) = partitionNumericalSet p) :
    S ∈ symmetricNumericalSemigroupsOfFrobenius L := by
  have hnum : S.IsNumericalSemigroup := by
    rw [← isNumericalSet_coe_iff S, hS_eq]; exact isNumericalSet_partitionNumericalSet p
  obtain ⟨hunref, hmiss_lp⟩ := isMaxMissingUnrefinable_iff.mp hp
  have hp_dist := (isUnrefinable_iff.mp hunref).1
  have hL_not : L ∉ S := by
    change L ∉ (S : Set ℕ); rw [hS_eq, mem_partitionNumericalSet_iff, not_not, ← hL]
    exact Nat.Partition.largestPart_mem_parts
      (pos_weight_of_largestPart_pos (by omega : 0 < p.largestPart)) p
  have hF : S.numericalFrobenius = (L : ℤ) := by
    rw [AddSubmonoid.numericalFrobenius_eq_natCast_iff]
    refine ⟨hL_not, fun k hk ↦ ?_⟩
    change k ∈ (S : Set ℕ); rw [hS_eq, mem_partitionNumericalSet_iff]
    intro hmem; have := Nat.Partition.le_largestPart_of_mem hmem; omega
  have hodd : Odd L := Nat.not_even_iff_odd.mp fun ⟨k, hk⟩ ↦ by
    rcases hprime.eq_one_or_self_of_dvd 2 ⟨k, by omega⟩ with h | h <;> omega
  have hsum := card_missingParts_add_card_parts hp_dist
  have hgenus : S.numericalGenus = p.parts.card := by
    rw [← numericalSetGenus_coe S, hS_eq, numericalSetGenus_partitionNumericalSet hp_dist]
  obtain ⟨k, hk⟩ := hodd
  have h2g : 2 * S.numericalGenus = L + 1 := by omega
  have hsym : S.IsSymmetricNumerical := by
    rw [isSymmetricNumerical_iff_genus_eq hnum, hF]
    have hq : ((2 * S.numericalGenus : ℕ) : ℚ) = ((L + 1 : ℕ) : ℚ) := by rw [h2g]
    push_cast at hq ⊢; linarith
  exact ⟨hnum, hsym, hF⟩

private noncomputable def maxMissingToSemigroup {L : ℕ} (hprime : Nat.Prime L) (hgt : 3 < L)
    (x : maxMissingUnrefinableOfLargestPart L) : symmetricNumericalSemigroupsOfFrobenius L :=
  let hx := mem_maxMissingUnrefinableOfLargestPart_iff.mp x.2
  ⟨{ carrier := partitionNumericalSet x.1.2
     zero_mem' := zero_mem_partitionNumericalSet x.1.2
     add_mem' := fun ha hb ↦
       add_mem_partitionNumericalSet_of_isMaxMissing_prime hx.1 hx.2 hprime hgt ha hb },
    symmetric_of_isMaxMissing_prime hx.1 hx.2 hprime hgt _ rfl⟩

/-- Explicit bijection between `\bar{U}(L)` and symmetric numerical semigroups of Frobenius number
`L` for any prime `L > 3`. -/
noncomputable def maxMissingEquivSymmetricSemigroup {L : ℕ} (hprime : Nat.Prime L)
    (hgt : 3 < L) :
    maxMissingUnrefinableOfLargestPart L ≃ symmetricNumericalSemigroupsOfFrobenius L where
  toFun := maxMissingToSemigroup hprime hgt
  invFun S :=
    ⟨numericalSemigroupPartition S.1 (mem_symmetricNumericalSemigroupsOfFrobenius_iff.mp S.2).1,
      numericalSemigroupPartition_mem_maxMissing_of_isSymmetric (by omega) S.2⟩
  left_inv x := by
    ext1; let S := (maxMissingToSemigroup hprime hgt x).1
    have hS := (mem_symmetricNumericalSemigroupsOfFrobenius_iff.mp
      (maxMissingToSemigroup hprime hgt x).2).1
    refine (sigma_mk_distinct_eq_iff (numericalSemigroupPartition_mem_distincts S hS)
      (isUnrefinable_iff.mp (isMaxMissingUnrefinable_iff.mp
        (mem_maxMissingUnrefinableOfLargestPart_iff.mp x.2).1).1).1).mpr ?_
    ext n; rw [Multiset.mem_toFinset, Multiset.mem_toFinset]
    have hset : partitionNumericalSet (numericalSemigroupPartition S hS).2 =
        partitionNumericalSet x.1.2 := by
      rw [partitionNumericalSet_numericalSemigroupPartition S hS]; rfl
    have hn : n ∉ partitionNumericalSet (numericalSemigroupPartition S hS).2 ↔
        n ∉ partitionNumericalSet x.1.2 := by rw [hset]
    simpa only [mem_partitionNumericalSet_iff, not_not] using hn
  right_inv S := by
    ext n
    change n ∈ partitionNumericalSet (numericalSemigroupPartition S.1
      (mem_symmetricNumericalSemigroupsOfFrobenius_iff.mp S.2).1).2 ↔ n ∈ S.1
    rw [partitionNumericalSet_numericalSemigroupPartition S.1
      (mem_symmetricNumericalSemigroupsOfFrobenius_iff.mp S.2).1]; rfl

@[simp]
theorem coe_maxMissingEquivSymmetricSemigroup_apply {L : ℕ} (hprime : Nat.Prime L)
    (hgt : 3 < L) (x : maxMissingUnrefinableOfLargestPart L) :
    ((maxMissingEquivSymmetricSemigroup hprime hgt x : AddSubmonoid ℕ) : Set ℕ) =
      partitionNumericalSet x.1.2 := by rfl

@[simp]
theorem val_maxMissingEquivSymmetricSemigroup_symm_apply {L : ℕ} (hprime : Nat.Prime L)
    (hgt : 3 < L) (S : symmetricNumericalSemigroupsOfFrobenius L) :
    ((maxMissingEquivSymmetricSemigroup hprime hgt).symm S : Σ N : ℕ, N.Partition) =
      numericalSemigroupPartition S.1
        (mem_symmetricNumericalSemigroupsOfFrobenius_iff.mp S.2).1 := by rfl

/-- Cardinality equality: for every prime `L > 3`, `#\bar{U}(L) = #{S ∈ SNS | F(S) = L}`. -/
theorem ncard_maxMissingUnrefinableOfLargestPart_eq_symmetric {L : ℕ} (hprime : Nat.Prime L)
    (hgt : 3 < L) :
    (maxMissingUnrefinableOfLargestPart L).ncard =
      (symmetricNumericalSemigroupsOfFrobenius L).ncard :=
  Set.ncard_congr' (maxMissingEquivSymmetricSemigroup hprime hgt)

end PrimeFrobeniusSymmetricCorrespondence

end Papers.arxiv_2601_10227
