module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elsa Frankel, "Posets of Hyper $(b,t)$-ary
   Partitions are Distributive Lattices", arXiv:2609.19326, https://arxiv.org/abs/2609.19326.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Order.Grade
public import Mathlib.Order.KrullDimension

import Mathlib.Tactic.Ring

/-!
# Partition Refinement Posets and Grading of Hyper `(b, t)`-ary Partitions

This module formalizes the partition refinement order on `Nat.Partition n`, the non-lattice Hasse
diagram of `PartitionPoset 5`, the poset `HyperPartition b t n` of hyper `(b, t)`-ary partitions,
cumulative `b`-ary split coordinates, single-part refinement uniqueness at coverings, boundedness,
unique longest partitions, and `ℕ`- and `Fin`-gradings under standard Lean axioms.

## Main declarations

* `Refines`, `PartitionPoset`: partition refinement partial and bounded order (`refines_def`,
  `card_parts_lt_of_refines_of_ne`, `ofComposition_surjective`, `not_exists_isLUB_part41_part32`,
  `not_exists_lattice_partitionPoset_five`).
* `IsHyperPartition`, `HyperPartition`: hyper `(b, t)`-ary partitions (`isHyperPartition_def`,
  `isHyperPartition_iff`, `HyperPartition.toPartitionPosetEmbedding`,
  `subsingleton_hyperPartition_of_lt_two`, `subsingleton_hyperPartition_of_lt`,
  `isEmpty_hyperPartition_one_one_two`).
* `expCount`, `lowSum`, `splitCount`, `elementarySplit`, `ofSplitCount`: cumulative `b`-ary split
  coordinates, elementary splits, `le_iff_forall_splitCount_le`, `splitCount_injective`, and
  `covBy_iff_exists_elementarySplit`.
* `IsSinglePartRefinementAt`, `exists_two_singlePartRefinements_hyperbinary_four`,
  `exists_covBy_singlePartRefinementAt_iff`,
  `existsUnique_covBy_singlePartRefinementAt_or_not_exists`.
* `baseRepr`, `longestHyperPartition`, `rank`: bounded order (`HyperPartition.instBoundedOrder`),
  `card_parts_eq_mul_rank_add_baseRepr`, `covBy_iff_le_and_rank_eq_succ`,
  `HyperPartition.instGradeMinOrderNat`, `HyperPartition.instGradeBoundedOrderFin`,
  `krullDim_hyperPartition_lt_top`, and `existsUnique_longest_hyperPartition`.

## Source correspondence

* Section 2 & Section 3, Definitions 3.1–3.2 and Figure 2: `ofComposition_surjective`,
  `Refines`, `PartitionPoset`,
  `card_partitionPoset_five`, `not_exists_lattice_partitionPoset_five`, `HyperPartition`.
* Section 3, Lemmas 3.3–3.5: `IsSinglePartRefinementAt`,
  `existsUnique_covBy_singlePartRefinementAt_or_not_exists`, `existsUnique_longest_hyperPartition`,
  `rank`, `HyperPartition.instGradeBoundedOrderFin`, `krullDim_hyperPartition_lt_top`.

## Formalization Notes

* In Section 3, Lemma 3.3 of `arXiv:2609.19326`, the statement omits the covering condition when
  refining a single part $\lambda_i$ of $\lambda \in \mathcal{H}_{b,t}(n)$. Without it, a single
  part can admit distinct multi-step single-part refinements: at $(b, t, n) = (2, 2, 4)$, $\{4\}$
  refines at $4$ to both $\{2, 2\}$ and $\{2, 1, 1\}$
  (`exists_two_singlePartRefinements_hyperbinary_four`). Restricting to covering refinements
  $\lambda \lessdot \mu$ restores uniqueness
  (`existsUnique_covBy_singlePartRefinementAt_or_not_exists`).
-/

public section

set_option linter.style.longFile 1700

namespace Papers.arxiv_2609_19326

/-! ### Section 1: Partition Refinement Order and `PartitionPoset n` -/

/-- Partition refinement relation on integer partitions of `n`: `Refines μ lam` holds when the parts
of `μ` are obtained by grouping and summing submultisets whose multiset sum is `lam.parts`. -/
def Refines {n : ℕ} (μ lam : Nat.Partition n) : Prop :=
  ∃ P : Multiset (Multiset ℕ), P.map Multiset.sum = μ.parts ∧ P.sum = lam.parts

/-- Unfolding characterization of `Refines`. -/
theorem refines_def {n : ℕ} (μ lam : Nat.Partition n) :
    Refines μ lam ↔
      ∃ P : Multiset (Multiset ℕ), P.map Multiset.sum = μ.parts ∧ P.sum = lam.parts := by rfl

private lemma multiset_sum_singleton_map (m : Multiset ℕ) :
    (m.map (fun x : ℕ ↦ ({x} : Multiset ℕ))).sum = m := by
  induction m using Multiset.induction_on with | empty => simp | cons _ _ ih => simp [ih]

private lemma multiset_card_sum (P : Multiset (Multiset ℕ)) :
    P.sum.card = (P.map Multiset.card).sum := by
  induction P using Multiset.induction_on with | empty => simp | cons _ _ ih => simp [ih]

private lemma multiset_sum_sum (P : Multiset (Multiset ℕ)) :
    P.sum.sum = (P.map Multiset.sum).sum := by
  induction P using Multiset.induction_on with | empty => simp | cons _ _ ih => simp [ih]

private lemma multiset_mem_sum {P : Multiset (Multiset ℕ)} {x : ℕ} :
    x ∈ P.sum ↔ ∃ s ∈ P, x ∈ s := by
  induction P using Multiset.induction_on with
  | empty => simp
  | cons s P ih =>
    simp only [Multiset.sum_cons, Multiset.mem_add, Multiset.mem_cons, ih]
    exact ⟨fun | .inl hx => ⟨s, .inl rfl, hx⟩ | .inr ⟨t, ht, hx⟩ => ⟨t, .inr ht, hx⟩,
      fun | ⟨_, .inl rfl, hx⟩ => .inl hx | ⟨t, .inr ht, hx⟩ => .inr ⟨t, ht, hx⟩⟩

private lemma multiset_card_le_sum_card {P : Multiset (Multiset ℕ)}
    (hpos : ∀ s ∈ P, 1 ≤ s.card) : P.card ≤ (P.map Multiset.card).sum := by
  induction P using Multiset.induction_on with
  | empty => simp
  | cons s P ih =>
    simp only [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
    have := hpos s (Multiset.mem_cons_self s P)
    have := ih fun t ht ↦ hpos t (Multiset.mem_cons_of_mem ht); omega

private lemma multiset_forall_card_eq_one {P : Multiset (Multiset ℕ)}
    (hpos : ∀ s ∈ P, 1 ≤ s.card) (heq : (P.map Multiset.card).sum ≤ P.card) :
    ∀ s ∈ P, s.card = 1 := by
  induction P using Multiset.induction_on with
  | empty => simp
  | cons s P ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons] at heq
    have := hpos s (Multiset.mem_cons_self s P)
    have hP_pos : ∀ t ∈ P, 1 ≤ t.card := fun t ht ↦ hpos t (Multiset.mem_cons_of_mem ht)
    have := multiset_card_le_sum_card hP_pos
    intro t ht; rcases Multiset.mem_cons.mp ht with rfl | ht'; · omega
    exact ih hP_pos (by omega) t ht'

private lemma multiset_eq_map_singleton_sum {P : Multiset (Multiset ℕ)}
    (hone : ∀ s ∈ P, s.card = 1) :
    P = (P.map Multiset.sum).map (fun x : ℕ ↦ ({x} : Multiset ℕ)) := by
  induction P using Multiset.induction_on with
  | empty => simp
  | cons s P ih =>
    obtain ⟨x, rfl⟩ := Multiset.card_eq_one.mp (hone s (Multiset.mem_cons_self s P))
    simp only [Multiset.map_cons, Multiset.sum_singleton]
    exact congrArg (Multiset.cons {x}) (ih fun t ht ↦ hone t (Multiset.mem_cons_of_mem ht))

private lemma split_map_sum {s rest : Multiset ℕ} {Q : Multiset (Multiset ℕ)}
    (h : s + rest = Q.map Multiset.sum) :
    ∃ Q₁ Q₂ : Multiset (Multiset ℕ),
      Q = Q₁ + Q₂ ∧ Q₁.map Multiset.sum = s ∧ Q₂.map Multiset.sum = rest := by
  induction s using Multiset.induction_on generalizing Q with
  | empty => exact ⟨0, Q, by simp, by simp, by simpa using h.symm⟩
  | cons a s ih =>
    obtain ⟨q, hqQ, hqsum⟩ := Multiset.mem_map.mp (by rw [← h]; simp : a ∈ Q.map Multiset.sum)
    have hQeq : q ::ₘ Q.erase q = Q := Multiset.cons_erase hqQ
    have h' : s + rest = (Q.erase q).map Multiset.sum := by
      apply (Multiset.cons_inj_right a).mp
      calc a ::ₘ (s + rest) = a ::ₘ s + rest := (Multiset.cons_add a s rest).symm
        _ = Q.map Multiset.sum := h
        _ = (q ::ₘ Q.erase q).map Multiset.sum := by rw [hQeq]
        _ = a ::ₘ (Q.erase q).map Multiset.sum := by simp [hqsum]
    obtain ⟨Q₁, Q₂, hQerase, hQ₁, hQ₂⟩ := ih h'
    exact ⟨q ::ₘ Q₁, Q₂, by rw [← hQeq, hQerase, Multiset.cons_add], by simp [hqsum, hQ₁], hQ₂⟩

private lemma exists_multiset_lift {P Q : Multiset (Multiset ℕ)}
    (h : P.sum = Q.map Multiset.sum) :
    ∃ R : Multiset (Multiset ℕ), R.map Multiset.sum = P.map Multiset.sum ∧ R.sum = Q.sum := by
  induction P using Multiset.induction_on generalizing Q with
  | empty => obtain rfl : Q = 0 := by simpa using h.symm
             exact ⟨0, by simp, by simp⟩
  | cons s P ih =>
    obtain ⟨Q₁, Q₂, rfl, hQ₁, hQ₂⟩ := split_map_sum (by simpa using h)
    obtain ⟨R', hR'map, hR'sum⟩ := ih hQ₂.symm
    exact ⟨Q₁.sum ::ₘ R', by simp [multiset_sum_sum, hQ₁, hR'map], by simp [hR'sum]⟩

/-- Partition refinement is reflexive. -/
theorem refines_refl {n : ℕ} (lam : Nat.Partition n) : Refines lam lam :=
  ⟨lam.parts.map (fun x : ℕ ↦ ({x} : Multiset ℕ)), by simp, multiset_sum_singleton_map _⟩

/-- Partition refinement is transitive. -/
theorem refines_trans {n : ℕ} {ν μ lam : Nat.Partition n}
    (h₁ : Refines ν μ) (h₂ : Refines μ lam) : Refines ν lam := by
  rcases h₁ with ⟨P, hPmap, hPsum⟩; rcases h₂ with ⟨Q, hQmap, hQsum⟩
  obtain ⟨R, hRmap, hRsum⟩ := exists_multiset_lift (hPsum.trans hQmap.symm)
  exact ⟨R, hRmap.trans hPmap, hRsum.trans hQsum⟩

private lemma pos_card_of_map_sum {n : ℕ} {μ : Nat.Partition n} {P : Multiset (Multiset ℕ)}
    (hPmap : P.map Multiset.sum = μ.parts) : ∀ s ∈ P, 1 ≤ s.card := fun s hs ↦ by
  have hpos : 0 < s.sum := μ.parts_pos (hPmap ▸ Multiset.mem_map_of_mem Multiset.sum hs)
  exact Multiset.card_pos.mpr fun h0 ↦ by simp [h0] at hpos

/-- If `Refines μ lam`, then `μ` has at most as many parts as `lam`. -/
theorem card_parts_le_of_refines {n : ℕ} {μ lam : Nat.Partition n} (h : Refines μ lam) :
    μ.parts.card ≤ lam.parts.card := by
  rcases h with ⟨P, hPmap, hPsum⟩
  calc μ.parts.card = P.card := by rw [← hPmap, Multiset.card_map]
    _ ≤ (P.map Multiset.card).sum := multiset_card_le_sum_card (pos_card_of_map_sum hPmap)
    _ = lam.parts.card := by rw [← multiset_card_sum, hPsum]

/-- Two refinement-comparable partitions of `n` with the same number of parts are equal. -/
theorem eq_of_refines_of_card_parts_eq {n : ℕ} {μ lam : Nat.Partition n}
    (h : Refines μ lam) (hcard : μ.parts.card = lam.parts.card) : μ = lam := by
  rcases h with ⟨P, hPmap, hPsum⟩
  have hle : (P.map Multiset.card).sum ≤ P.card := by
    have : P.card = μ.parts.card := by rw [← hPmap, Multiset.card_map]
    have : (P.map Multiset.card).sum = lam.parts.card := by rw [← multiset_card_sum, hPsum]
    omega
  have hPeq := multiset_eq_map_singleton_sum
    (multiset_forall_card_eq_one (pos_card_of_map_sum hPmap) hle)
  refine Nat.Partition.ext ?_
  calc μ.parts = (μ.parts.map (fun x : ℕ ↦ ({x} : Multiset ℕ))).sum :=
      (multiset_sum_singleton_map μ.parts).symm
    _ = P.sum := by rw [← hPmap, ← hPeq]
    _ = lam.parts := hPsum

/-- Strict partition refinement strictly increases the number of parts. -/
theorem card_parts_lt_of_refines_of_ne {n : ℕ} {μ lam : Nat.Partition n}
    (h : Refines μ lam) (hne : μ ≠ lam) : μ.parts.card < lam.parts.card :=
  lt_of_le_of_ne (card_parts_le_of_refines h) fun heq ↦ hne (eq_of_refines_of_card_parts_eq h heq)

/-- Partition refinement is antisymmetric. -/
theorem refines_antisymm {n : ℕ} {μ lam : Nat.Partition n}
    (h₁ : Refines μ lam) (h₂ : Refines lam μ) : μ = lam :=
  eq_of_refines_of_card_parts_eq h₁ (le_antisymm (card_parts_le_of_refines h₁)
    (card_parts_le_of_refines h₂))

/-- Wrapper equipping integer partitions of `n` with the partition refinement partial order. -/
@[ext]
structure PartitionPoset (n : ℕ) where
  /-- The underlying integer partition of `n`. -/
  toPartition : Nat.Partition n
deriving DecidableEq

/-- Finite type structure on `PartitionPoset n` transported from `Nat.Partition n`. -/
instance instFintypePartitionPoset (n : ℕ) : Fintype (PartitionPoset n) :=
  Fintype.ofEquiv (Nat.Partition n)
    ⟨fun p ↦ ⟨p⟩, PartitionPoset.toPartition, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Forgetting block order surjects compositions of `n` onto `PartitionPoset n`. -/
theorem ofComposition_surjective (n : ℕ) :
    Function.Surjective (fun c : Composition n ↦
      (⟨Nat.Partition.ofComposition n c⟩ : PartitionPoset n)) := fun ⟨p⟩ ↦ by
  obtain ⟨c, rfl⟩ := Nat.Partition.ofComposition_surj p; exact ⟨c, rfl⟩

/-- Partial order on `PartitionPoset n` given by partition refinement (`Refines`). -/
instance instPartialOrderPartitionPoset {n : ℕ} : PartialOrder (PartitionPoset n) where
  le μ lam := Refines μ.toPartition lam.toPartition
  le_refl x := refines_refl x.toPartition
  le_trans _ _ _ h₁ h₂ := refines_trans h₁ h₂
  le_antisymm _ _ h₁ h₂ := PartitionPoset.ext (refines_antisymm h₁ h₂)

@[simp, grind =]
theorem PartitionPoset.le_iff_refines {n : ℕ} {μ lam : PartitionPoset n} :
    μ ≤ lam ↔ Refines μ.toPartition lam.toPartition := by rfl

/-- Classical decidability of `Refines`. -/
noncomputable instance instDecidableRefines {n : ℕ} (μ lam : Nat.Partition n) :
    Decidable (Refines μ lam) := Classical.propDecidable _

/-- Decidability of `≤` on `PartitionPoset n`. -/
noncomputable instance PartitionPoset.instDecidableLE (n : ℕ) : DecidableLE (PartitionPoset n) :=
  fun μ lam ↦ instDecidableRefines μ.toPartition lam.toPartition

/-- Decidability of `<` on `PartitionPoset n`. -/
noncomputable instance PartitionPoset.instDecidableLT (n : ℕ) : DecidableLT (PartitionPoset n) :=
  decidableLTOfDecidableLE

private lemma multiset_sum_replicate_one (m : Multiset ℕ) :
    (m.map (fun x : ℕ ↦ Multiset.replicate x 1)).sum = Multiset.replicate m.sum 1 := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons _ _ ih => simp [ih, Multiset.replicate_add]

/-- Bounded order on `PartitionPoset n` with `⊥` the indiscrete partition `{n}` (or `∅` at `n = 0`)
and `⊤` the all-ones partition `{1, ..., 1}`. -/
instance PartitionPoset.instBoundedOrder (n : ℕ) : BoundedOrder (PartitionPoset n) where
  bot := ⟨Nat.Partition.indiscrete n⟩
  bot_le lam := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨0, by simp, by simp⟩
    · exact ⟨{lam.toPartition.parts},
        by simp [Nat.Partition.indiscrete_parts hn.ne', lam.toPartition.parts_sum], by simp⟩
  top := ⟨TauCeti.Nat.Partition.ones n⟩
  le_top lam := by
    exact ⟨lam.toPartition.parts.map (fun x : ℕ ↦ Multiset.replicate x 1), by simp,
      by simp [multiset_sum_replicate_one, lam.toPartition.parts_sum]⟩

@[simp, grind =]
theorem PartitionPoset.bot_toPartition (n : ℕ) :
    (⊥ : PartitionPoset n).toPartition = Nat.Partition.indiscrete n := by rfl

@[simp, grind =]
theorem PartitionPoset.top_toPartition (n : ℕ) :
    (⊤ : PartitionPoset n).toPartition = TauCeti.Nat.Partition.ones n := by rfl

/-- If `μ ≤ lam` in `PartitionPoset n` and `lam` has exactly one more part than `μ`, then `lam`
covers `μ`. -/
theorem PartitionPoset.covBy_of_le_of_card_parts_eq_succ {n : ℕ} {μ lam : PartitionPoset n}
    (hle : μ ≤ lam) (hcard : lam.toPartition.parts.card = μ.toPartition.parts.card + 1) :
    μ ⋖ lam := by
  refine ⟨lt_of_le_of_ne hle fun heq ↦ by rw [heq] at hcard; omega, fun z hμz hzlam ↦ ?_⟩
  have h1 := card_parts_lt_of_refines_of_ne hμz.le (fun h ↦ hμz.ne (PartitionPoset.ext h))
  have h2 := card_parts_lt_of_refines_of_ne hzlam.le (fun h ↦ hzlam.ne (PartitionPoset.ext h))
  omega

/-! ### Figure 2: The Poset `PartitionPoset 5` and Failure of the Lattice Property -/

/-- The indiscrete partition `{5}` in `PartitionPoset 5`. -/
def part5 : PartitionPoset 5 := ⟨⟨{5}, by simp, rfl⟩⟩
/-- The partition `{4, 1}` in `PartitionPoset 5`. -/
def part41 : PartitionPoset 5 := ⟨⟨{4, 1}, by simp, rfl⟩⟩
/-- The partition `{3, 2}` in `PartitionPoset 5`. -/
def part32 : PartitionPoset 5 := ⟨⟨{3, 2}, by simp, rfl⟩⟩
/-- The partition `{3, 1, 1}` in `PartitionPoset 5`. -/
def part311 : PartitionPoset 5 := ⟨⟨{3, 1, 1}, by simp, rfl⟩⟩
/-- The partition `{2, 2, 1}` in `PartitionPoset 5`. -/
def part221 : PartitionPoset 5 := ⟨⟨{2, 2, 1}, by simp, rfl⟩⟩
/-- The partition `{2, 1, 1, 1}` in `PartitionPoset 5`. -/
def part2111 : PartitionPoset 5 := ⟨⟨{2, 1, 1, 1}, by simp, rfl⟩⟩
/-- The all-ones partition `{1, 1, 1, 1, 1}` in `PartitionPoset 5`. -/
def part11111 : PartitionPoset 5 := ⟨⟨{1, 1, 1, 1, 1}, by simp, rfl⟩⟩

@[simp] theorem part5_parts : part5.toPartition.parts = {5} := by rfl
@[simp] theorem part41_parts : part41.toPartition.parts = {4, 1} := by rfl
@[simp] theorem part32_parts : part32.toPartition.parts = {3, 2} := by rfl
@[simp] theorem part311_parts : part311.toPartition.parts = {3, 1, 1} := by rfl
@[simp] theorem part221_parts : part221.toPartition.parts = {2, 2, 1} := by rfl
@[simp] theorem part2111_parts : part2111.toPartition.parts = {2, 1, 1, 1} := by rfl
@[simp] theorem part11111_parts : part11111.toPartition.parts = {1, 1, 1, 1, 1} := by rfl

private lemma list_length_le_sum {l : List ℕ} (hpos : ∀ x ∈ l, 0 < x) : l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha : 1 ≤ a := hpos a (by simp)
    have hl : l.length ≤ l.sum := ih fun x hx ↦ hpos x (by simp [hx])
    simp only [List.length_cons, List.sum_cons]
    omega

private lemma sort_parts_five (p : Nat.Partition 5) :
    p.parts.sort (· ≥ ·) = [5] ∨ p.parts.sort (· ≥ ·) = [4, 1] ∨
      p.parts.sort (· ≥ ·) = [3, 2] ∨ p.parts.sort (· ≥ ·) = [3, 1, 1] ∨
      p.parts.sort (· ≥ ·) = [2, 2, 1] ∨ p.parts.sort (· ≥ ·) = [2, 1, 1, 1] ∨
      p.parts.sort (· ≥ ·) = [1, 1, 1, 1, 1] := by
  set l := p.parts.sort (· ≥ ·)
  have hpw : l.Pairwise (· ≥ ·) := Multiset.pairwise_sort p.parts (· ≥ ·)
  have hsum : l.sum = 5 := by
    rw [← Multiset.sum_coe, Multiset.sort_eq]
    exact p.parts_sum
  have hpos : ∀ x ∈ l, 0 < x := fun x hx ↦
    p.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp hx)
  have hlen : l.length ≤ 5 := hsum ▸ list_length_le_sum hpos
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, rest⟩⟩⟩⟩⟩⟩
  · simp at hsum
  · simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
    exact .inl (by simp [hsum])
  · simp [List.pairwise_cons] at hsum hpw hpos
    rcases (by omega : a = 4 ∧ b = 1 ∨ a = 3 ∧ b = 2) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · simp [List.pairwise_cons] at hsum hpw hpos
    rcases (by omega : a = 3 ∧ b = 1 ∧ c = 1 ∨ a = 2 ∧ b = 2 ∧ c = 1) with
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp
  · simp [List.pairwise_cons] at hsum hpw hpos
    obtain ⟨rfl, rfl, rfl, rfl⟩ : a = 2 ∧ b = 1 ∧ c = 1 ∧ d = 1 := by omega
    simp
  · simp [List.pairwise_cons] at hsum hpw hpos
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ : a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1 ∧ e = 1 := by omega
    simp
  · simp only [List.length_cons] at hlen; omega

/-- Exhaustive enumeration of the seven elements of `PartitionPoset 5`. -/
theorem eq_parts_five (x : PartitionPoset 5) :
    x = part5 ∨ x = part41 ∨ x = part32 ∨ x = part311 ∨
      x = part221 ∨ x = part2111 ∨ x = part11111 := by
  have hmk : ∀ {m : Multiset ℕ} {p : PartitionPoset 5},
      x.toPartition.parts.sort (· ≥ ·) = m → p.toPartition.parts = m → x = p := fun hm hp ↦
    PartitionPoset.ext (Nat.Partition.ext ((Multiset.sort_eq _ _).symm.trans (hm.trans hp.symm)))
  rcases sort_parts_five x.toPartition with h | h | h | h | h | h | h
  exacts [.inl (hmk (congrArg _ h) rfl), .inr (.inl (hmk (congrArg _ h) rfl)),
    .inr (.inr (.inl (hmk (congrArg _ h) rfl))),
    .inr (.inr (.inr (.inl (hmk (congrArg _ h) rfl)))),
    .inr (.inr (.inr (.inr (.inl (hmk (congrArg _ h) rfl))))),
    .inr (.inr (.inr (.inr (.inr (.inl (hmk (congrArg _ h) rfl)))))),
    .inr (.inr (.inr (.inr (.inr (.inr (hmk (congrArg _ h) rfl))))))]

/-- The refinement poset `PartitionPoset 5` has exactly `7` elements. -/
theorem card_partitionPoset_five : Fintype.card (PartitionPoset 5) = 7 := by
  let l : List (PartitionPoset 5) :=
    [part5, part41, part32, part311, part221, part2111, part11111]
  have hnodup : l.Nodup := by decide
  have huniv : (Finset.univ : Finset (PartitionPoset 5)) = l.toFinset := by
    ext x; simp [l, eq_parts_five x]
  rw [Fintype.card, huniv, List.card_toFinset, hnodup.dedup]; rfl

/-- Covering relation `{5} ⋖ {4, 1}` in `PartitionPoset 5`. -/
theorem part5_covBy_part41 : part5 ⋖ part41 :=
  PartitionPoset.covBy_of_le_of_card_parts_eq_succ ⟨{{4, 1}}, rfl, by simp⟩ (by decide)
/-- Covering relation `{5} ⋖ {3, 2}` in `PartitionPoset 5`. -/
theorem part5_covBy_part32 : part5 ⋖ part32 :=
  PartitionPoset.covBy_of_le_of_card_parts_eq_succ ⟨{{3, 2}}, rfl, by simp⟩ (by decide)
/-- Covering relation `{4, 1} ⋖ {3, 1, 1}` in `PartitionPoset 5`. -/
theorem part41_covBy_part311 : part41 ⋖ part311 :=
  PartitionPoset.covBy_of_le_of_card_parts_eq_succ ⟨{{3, 1}, {1}}, rfl, by decide⟩ (by decide)
/-- Covering relation `{4, 1} ⋖ {2, 2, 1}` in `PartitionPoset 5`. -/
theorem part41_covBy_part221 : part41 ⋖ part221 :=
  PartitionPoset.covBy_of_le_of_card_parts_eq_succ ⟨{{2, 2}, {1}}, rfl, by decide⟩ (by decide)
/-- Covering relation `{3, 2} ⋖ {3, 1, 1}` in `PartitionPoset 5`. -/
theorem part32_covBy_part311 : part32 ⋖ part311 :=
  PartitionPoset.covBy_of_le_of_card_parts_eq_succ ⟨{{3}, {1, 1}}, rfl, by decide⟩ (by decide)
/-- Covering relation `{3, 2} ⋖ {2, 2, 1}` in `PartitionPoset 5`. -/
theorem part32_covBy_part221 : part32 ⋖ part221 :=
  PartitionPoset.covBy_of_le_of_card_parts_eq_succ ⟨{{2, 1}, {2}}, rfl, by decide⟩ (by decide)
/-- Covering relation `{3, 1, 1} ⋖ {2, 1, 1, 1}` in `PartitionPoset 5`. -/
theorem part311_covBy_part2111 : part311 ⋖ part2111 :=
  PartitionPoset.covBy_of_le_of_card_parts_eq_succ ⟨{{2, 1}, {1}, {1}}, rfl, by decide⟩ (by decide)
/-- Covering relation `{2, 2, 1} ⋖ {2, 1, 1, 1}` in `PartitionPoset 5`. -/
theorem part221_covBy_part2111 : part221 ⋖ part2111 :=
  PartitionPoset.covBy_of_le_of_card_parts_eq_succ ⟨{{2}, {1, 1}, {1}}, rfl, by decide⟩ (by decide)
/-- Covering relation `{2, 1, 1, 1} ⋖ {1, 1, 1, 1, 1}` in `PartitionPoset 5`. -/
theorem part2111_covBy_part11111 : part2111 ⋖ part11111 :=
  PartitionPoset.covBy_of_le_of_card_parts_eq_succ
    ⟨{{1, 1}, {1}, {1}, {1}}, rfl, by decide⟩ (by decide)

/-- The pair `{4, 1}` and `{3, 2}` has no least upper bound in `PartitionPoset 5`. -/
theorem not_exists_isLUB_part41_part32 : ¬ ∃ u : PartitionPoset 5, IsLUB {part41, part32} u := by
  rintro ⟨u, hu⟩
  have h41u : part41 ≤ u := hu.1 (by simp)
  have h32u : part32 ≤ u := hu.1 (by simp)
  have hu311 : u ≤ part311 := hu.2 fun x hx ↦ by
    rcases Set.mem_insert_iff.mp hx with rfl | hx'; · exact part41_covBy_part311.le
    rw [Set.mem_singleton_iff.mp hx']; exact part32_covBy_part311.le
  have hu221 : u ≤ part221 := hu.2 fun x hx ↦ by
    rcases Set.mem_insert_iff.mp hx with rfl | hx'; · exact part41_covBy_part221.le
    rw [Set.mem_singleton_iff.mp hx']; exact part32_covBy_part221.le
  have hcard_ge : 3 ≤ u.toPartition.parts.card := by
    have hne : part41 ≠ u ∨ part32 ≠ u := by
      by_contra h; push Not at h; exact (by decide : part41 ≠ part32) (h.1.trans h.2.symm)
    rcases hne with hne | hne
    · have hlt := card_parts_lt_of_refines_of_ne h41u (fun e ↦ hne (PartitionPoset.ext e))
      simp only [part41_parts, Multiset.insert_eq_cons, Multiset.card_cons,
        Multiset.card_singleton] at hlt; omega
    · have hlt := card_parts_lt_of_refines_of_ne h32u (fun e ↦ hne (PartitionPoset.ext e))
      simp only [part32_parts, Multiset.insert_eq_cons, Multiset.card_cons,
        Multiset.card_singleton] at hlt; omega
  have hcard_eq : u.toPartition.parts.card = 3 :=
    le_antisymm (card_parts_le_of_refines hu311) hcard_ge
  exact (by decide : part311 ≠ part221)
    ((PartitionPoset.ext (eq_of_refines_of_card_parts_eq hu311 hcard_eq)).symm.trans
      (PartitionPoset.ext (eq_of_refines_of_card_parts_eq hu221 hcard_eq)))

/-- The refinement poset `PartitionPoset 5` does not admit a lattice structure compatible with its
refinement partial order. -/
theorem not_exists_lattice_partitionPoset_five :
    ¬ ∃ L : Lattice (PartitionPoset 5), L.toPartialOrder = instPartialOrderPartitionPoset := by
  rintro ⟨L, hL⟩
  apply not_exists_isLUB_part41_part32
  have hle_eq : ∀ a b : PartitionPoset 5, @LE.le _ L.toLE a b ↔ a ≤ b := fun a b ↦ by
    have h1 := congrArg (fun P : PartialOrder (PartitionPoset 5) ↦ P.toPreorder.toLE) hL
    change @LE.le _ L.toPreorder.toLE a b ↔ _; rw [h1]
  refine ⟨@SemilatticeSup.sup _ L.toSemilatticeSup part41 part32, fun x hx ↦ ?_, fun w hw ↦ ?_⟩
  · rcases Set.mem_insert_iff.mp hx with rfl | hx'
    · exact (hle_eq _ _).mp (@le_sup_left _ L.toSemilatticeSup part41 part32)
    · rw [Set.mem_singleton_iff.mp hx']
      exact (hle_eq _ _).mp (@le_sup_right _ L.toSemilatticeSup part41 part32)
  · exact (hle_eq _ _).mp (@sup_le _ L.toSemilatticeSup part41 part32 w
      ((hle_eq _ _).mpr (hw (by simp))) ((hle_eq _ _).mpr (hw (by simp))))

/-! ### Section 2: Hyper `(b, t)`-ary Partitions (`HyperPartition b t n`) -/

/-- Predicate characterizing hyper `(b, t)`-ary partitions of `n`: every part is a power of `b` and
every part has multiplicity at most `t`. -/
def IsHyperPartition (b t : ℕ) {n : ℕ} (lam : Nat.Partition n) : Prop :=
  (∀ p ∈ lam.parts, ∃ k : ℕ, p = b ^ k) ∧ ∀ p ∈ lam.parts, lam.parts.count p ≤ t

/-- Unfolding characterization of `IsHyperPartition`. -/
theorem isHyperPartition_def (b t : ℕ) {n : ℕ} (lam : Nat.Partition n) :
    IsHyperPartition b t lam =
      ((∀ p ∈ lam.parts, ∃ k : ℕ, p = b ^ k) ∧ ∀ p ∈ lam.parts, lam.parts.count p ≤ t) := by rfl

@[simp, grind =]
theorem isHyperPartition_iff {b t n : ℕ} {lam : Nat.Partition n} :
    IsHyperPartition b t lam ↔
      (∀ p ∈ lam.parts, ∃ k : ℕ, p = b ^ k) ∧ ∀ p ∈ lam.parts, lam.parts.count p ≤ t := by rfl

private lemma exists_pow_iff_bounded (b : ℕ) {p : ℕ} (hp : 0 < p) :
    (∃ k : ℕ, p = b ^ k) ↔
      (b < 2 ∧ p = 1) ∨ (2 ≤ b ∧ ∃ k ∈ Finset.range p, p = b ^ k) := by
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun h ↦ ?_⟩
  · subst hk
    by_cases hb : b < 2
    · refine .inl ⟨hb, ?_⟩
      rcases k with _ | k; · simp
      rcases b with _ | _ | b <;> simp_all
    · push Not at hb
      exact .inr ⟨hb, k, Finset.mem_range.mpr
        (lt_of_lt_of_le (Nat.lt_pow_self (by decide)) (Nat.pow_le_pow_left hb k)), rfl⟩
  · rcases h with ⟨_, rfl⟩ | ⟨_, k, _, hk⟩; exacts [⟨0, by simp⟩, ⟨k, hk⟩]

/-- Computable decidability of `IsHyperPartition b t`. -/
instance instDecidablePredIsHyperPartition (b t n : ℕ) :
    DecidablePred (IsHyperPartition b t (n := n)) := fun lam ↦ by
  rw [isHyperPartition_def]
  have hdec : Decidable (∀ p ∈ lam.parts, ∃ k : ℕ, p = b ^ k) :=
    decidable_of_iff
      (∀ p ∈ lam.parts.toFinset,
        (b < 2 ∧ p = 1) ∨ (2 ≤ b ∧ ∃ k ∈ Finset.range p, p = b ^ k)) <| by
      exact ⟨fun h p hp ↦ (exists_pow_iff_bounded b (lam.parts_pos hp)).mpr
        (h p (Multiset.mem_toFinset.mpr hp)),
       fun h p hp ↦ (exists_pow_iff_bounded b
        (lam.parts_pos (Multiset.mem_toFinset.mp hp))).mp (h p (Multiset.mem_toFinset.mp hp))⟩
  exact @instDecidableAnd _ _ hdec inferInstance

/-- Poset carrier of hyper `(b, t)`-ary partitions of `n`, where every part is a power of `b` and
has multiplicity at most `t`. -/
@[ext]
structure HyperPartition (b t n : ℕ) where
  /-- The underlying integer partition of `n`. -/
  toPartition : Nat.Partition n
  /-- Every part is a power of `b`. -/
  parts_mem_powers : ∀ p ∈ toPartition.parts, ∃ k : ℕ, p = b ^ k
  /-- Every part has multiplicity at most `t`. -/
  count_parts_le : ∀ p ∈ toPartition.parts, toPartition.parts.count p ≤ t
deriving DecidableEq

namespace HyperPartition

/-- Unconditional multiplicity bound on all natural numbers `p` in a `HyperPartition b t n`. -/
theorem count_parts_le_all {b t n : ℕ} (lam : HyperPartition b t n) (p : ℕ) :
    lam.toPartition.parts.count p ≤ t :=
  if hp : p ∈ lam.toPartition.parts then lam.count_parts_le p hp
  else by simp [Multiset.count_eq_zero_of_notMem hp]

/-- Computable finite type instance on `HyperPartition b t n`. -/
instance instFintype (b t n : ℕ) : Fintype (HyperPartition b t n) :=
  Fintype.ofEquiv {lam : Nat.Partition n // IsHyperPartition b t lam}
    ⟨fun x ↦ ⟨x.1, (isHyperPartition_iff.mp x.2).1, (isHyperPartition_iff.mp x.2).2⟩,
      fun lam ↦ ⟨lam.toPartition, isHyperPartition_iff.mpr ⟨lam.parts_mem_powers,
        lam.count_parts_le⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Partial order on `HyperPartition b t n` induced by partition refinement (`Refines`). -/
instance instPartialOrder (b t n : ℕ) : PartialOrder (HyperPartition b t n) where
  le μ lam := Refines μ.toPartition lam.toPartition
  le_refl lam := refines_refl lam.toPartition
  le_trans _ _ _ h₁ h₂ := refines_trans h₁ h₂
  le_antisymm _ _ h₁ h₂ := HyperPartition.ext (refines_antisymm h₁ h₂)

@[simp, grind =]
theorem le_iff_refines {b t n : ℕ} {μ lam : HyperPartition b t n} :
    μ ≤ lam ↔ Refines μ.toPartition lam.toPartition := by rfl

/-- Decidability of `≤` on `HyperPartition b t n`. -/
noncomputable instance instDecidableLE (b t n : ℕ) : DecidableLE (HyperPartition b t n) :=
  fun μ lam ↦ instDecidableRefines μ.toPartition lam.toPartition

/-- Decidability of `<` on `HyperPartition b t n`. -/
noncomputable instance instDecidableLT (b t n : ℕ) : DecidableLT (HyperPartition b t n) :=
  decidableLTOfDecidableLE

/-- Canonical order embedding from `HyperPartition b t n` into `PartitionPoset n`. -/
def toPartitionPosetEmbedding (b t n : ℕ) : HyperPartition b t n ↪o PartitionPoset n where
  toFun lam := ⟨lam.toPartition⟩
  inj' _ _ h := HyperPartition.ext (congrArg PartitionPoset.toPartition h)
  map_rel_iff' := by rfl

@[simp, grind =]
theorem toPartitionPosetEmbedding_apply {b t n : ℕ} (lam : HyperPartition b t n) :
    toPartitionPosetEmbedding b t n lam = ⟨lam.toPartition⟩ := by rfl

end HyperPartition

private lemma parts_eq_replicate_one_of_lt_two {b t n : ℕ} (hb : b < 2)
    (ν : HyperPartition b t n) : ν.toPartition.parts = Multiset.replicate n 1 := by
  have hrep : ν.toPartition.parts = Multiset.replicate ν.toPartition.parts.card 1 :=
    Multiset.eq_replicate_card.mpr fun p hp ↦ by
      obtain ⟨_ | k, rfl⟩ := ν.parts_mem_powers p hp; · simp
      have hpos := ν.toPartition.parts_pos hp
      rcases b with _ | _ | b; · simp at hpos
      · simp
      · omega
  have hcard : ν.toPartition.parts.card = n := by
    simpa [ν.toPartition.parts_sum] using (congrArg Multiset.sum hrep).symm
  rw [hrep, hcard]

/-- For `b < 2`, every positive power of `b` equals `1`, so `HyperPartition b t n` has at most one
element. -/
theorem subsingleton_hyperPartition_of_lt_two {b t n : ℕ} (hb : b < 2) :
    Subsingleton (HyperPartition b t n) :=
  ⟨fun lam μ ↦ HyperPartition.ext (Nat.Partition.ext
    ((parts_eq_replicate_one_of_lt_two hb lam).trans
      (parts_eq_replicate_one_of_lt_two hb μ).symm))⟩

/-- At `(b, t, n) = (1, 1, 2)`, no hyper `(1, 1)`-ary partition of `2` exists, showing `2 ≤ b` is
required for uniform nonemptiness when `b ≤ t`. -/
theorem isEmpty_hyperPartition_one_one_two : IsEmpty (HyperPartition 1 1 2) :=
  ⟨fun lam ↦ by
    have hc := lam.count_parts_le_all 1
    rw [parts_eq_replicate_one_of_lt_two (by decide) lam] at hc
    simp at hc⟩

/-! ### Section 3: Cumulative `b`-ary Split Coordinates and Elementary Splits -/

private lemma lt_pow_succ_of_two_le {b : ℕ} (hb : 2 ≤ b) (n : ℕ) : n < b ^ (n + 1) :=
  lt_of_lt_of_le (lt_trans (Nat.lt_succ_self n) (Nat.lt_pow_self (by decide)))
    (Nat.pow_le_pow_left hb (n + 1))

private lemma pow_pos_of_two_le {b : ℕ} (hb : 2 ≤ b) (k : ℕ) : 0 < b ^ k :=
  Nat.pow_pos (by omega)

private lemma mod_pow_succ_eq {b : ℕ} (hb : 2 ≤ b) (n k : ℕ) :
    n % b ^ (k + 1) = n % b ^ k + (n / b ^ k % b) * b ^ k := by
  have hlt : n % b ^ k + (n / b ^ k % b) * b ^ k < b ^ (k + 1) := by
    have hr : n % b ^ k < b ^ k := Nat.mod_lt n (pow_pos_of_two_le hb k)
    have hd : n / b ^ k % b + 1 ≤ b := Nat.succ_le_of_lt (Nat.mod_lt _ (by omega))
    calc
      n % b ^ k + (n / b ^ k % b) * b ^ k < (n / b ^ k % b + 1) * b ^ k := by
        have : (n / b ^ k % b + 1) * b ^ k = b ^ k + (n / b ^ k % b) * b ^ k := by ring
        omega
      _ ≤ b * b ^ k := Nat.mul_le_mul_right (b ^ k) hd
      _ = b ^ (k + 1) := by ring
  have hdecomp : n = b ^ (k + 1) * (n / b ^ k / b) + (n % b ^ k + (n / b ^ k % b) * b ^ k) := by
    calc
      n = b ^ k * (n / b ^ k) + n % b ^ k := (Nat.div_add_mod n (b ^ k)).symm
      _ = b ^ k * (b * (n / b ^ k / b) + n / b ^ k % b) + n % b ^ k := by
        rw [Nat.div_add_mod (n / b ^ k) b]
      _ = b ^ (k + 1) * (n / b ^ k / b) + (n % b ^ k + (n / b ^ k % b) * b ^ k) := by ring
  conv_lhs => rw [hdecomp]
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

/-- Multiplicity of `b ^ k` in a hyper `(b, t)`-ary partition `lam`. -/
def expCount (b : ℕ) {t n : ℕ} (lam : HyperPartition b t n) (k : ℕ) : ℕ :=
  lam.toPartition.parts.count (b ^ k)

/-- Unfolding characterization of `expCount`. -/
theorem expCount_def (b : ℕ) {t n : ℕ} (lam : HyperPartition b t n) (k : ℕ) :
    expCount b lam k = lam.toPartition.parts.count (b ^ k) := by rfl

/-- Every exponent multiplicity in `lam` is at most `t`. -/
theorem expCount_le_t {b t n : ℕ} (lam : HyperPartition b t n) (k : ℕ) :
    expCount b lam k ≤ t := lam.count_parts_le_all (b ^ k)

/-- If `n < b ^ k`, then `b ^ k` has multiplicity `0` in `lam`. -/
theorem expCount_eq_zero_of_lt_pow {b t n : ℕ} (lam : HyperPartition b t n) {k : ℕ}
    (hk : n < b ^ k) : expCount b lam k = 0 :=
  Multiset.count_eq_zero.mpr fun hm ↦ absurd (Nat.Partition.le_of_mem_parts hm) (not_le_of_gt hk)

/-- Two hyper `(b, t)`-ary partitions with identical exponent counts are equal. -/
theorem eq_of_forall_expCount_eq {b t n : ℕ} {lam μ : HyperPartition b t n}
    (h : ∀ k : ℕ, expCount b lam k = expCount b μ k) : lam = μ := by
  ext1; ext1; rw [Multiset.ext]; intro p
  by_cases hp : ∃ k : ℕ, p = b ^ k
  · obtain ⟨k, rfl⟩ := hp; exact h k
  · rw [Multiset.count_eq_zero_of_notMem (fun hm ↦ hp (lam.parts_mem_powers p hm)),
      Multiset.count_eq_zero_of_notMem (fun hm ↦ hp (μ.parts_mem_powers p hm))]

private lemma toFinset_parts_subset_image_pow {b t n : ℕ} (hb : 2 ≤ b)
    (lam : HyperPartition b t n) {M : ℕ} (hM : n < b ^ M) :
    lam.toPartition.parts.toFinset ⊆ (Finset.range M).image (b ^ ·) := fun p hp ↦ by
  have hp_mem := Multiset.mem_toFinset.mp hp
  obtain ⟨k, rfl⟩ := lam.parts_mem_powers p hp_mem
  exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr
    ((Nat.pow_lt_pow_iff_right hb).mp (lt_of_le_of_lt (Nat.Partition.le_of_mem_parts hp_mem) hM)),
    rfl⟩

/-- Weighted sum of `expCount b lam k * b ^ k` over `k < M` equals `n` whenever `n < b ^ M`. -/
theorem sum_expCount_mul_pow_eq {b t n : ℕ} (hb : 2 ≤ b) (lam : HyperPartition b t n)
    {M : ℕ} (hM : n < b ^ M) :
    ∑ k ∈ Finset.range M, expCount b lam k * b ^ k = n := by
  change ∑ k ∈ Finset.range M, lam.toPartition.parts.count (b ^ k) * b ^ k = n
  rw [← Finset.sum_image (f := fun p ↦ lam.toPartition.parts.count p * p)
      (Nat.pow_right_injective hb).injOn,
    ← Finset.sum_subset (toFinset_parts_subset_image_pow hb lam hM)]
  · conv_rhs => rw [← lam.toPartition.parts_sum, Finset.sum_multiset_count]
    simp
  · intro x _ hx; rw [Multiset.mem_toFinset] at hx; simp [Multiset.count_eq_zero_of_notMem hx]

/-- Sum of `expCount b lam k` over `k < M` equals the number of parts of `lam` when `n < b ^ M`. -/
theorem sum_expCount_eq_card_parts {b t n : ℕ} (hb : 2 ≤ b) (lam : HyperPartition b t n)
    {M : ℕ} (hM : n < b ^ M) :
    ∑ k ∈ Finset.range M, expCount b lam k = lam.toPartition.parts.card := by
  change ∑ k ∈ Finset.range M, lam.toPartition.parts.count (b ^ k) = lam.toPartition.parts.card
  rw [← Finset.sum_image (f := fun p ↦ lam.toPartition.parts.count p)
      (Nat.pow_right_injective hb).injOn,
    ← Finset.sum_subset (toFinset_parts_subset_image_pow hb lam hM)]
  · exact Multiset.toFinset_sum_count_eq lam.toPartition.parts
  · intro x _ hx; rw [Multiset.mem_toFinset] at hx; exact Multiset.count_eq_zero_of_notMem hx

/-- Partial sum of parts strictly below `b ^ r` in `lam`. -/
def lowSum (b : ℕ) {t n : ℕ} (lam : HyperPartition b t n) (r : ℕ) : ℕ :=
  ∑ k ∈ Finset.range r, expCount b lam k * b ^ k

/-- Unfolding characterization of `lowSum`. -/
theorem lowSum_def (b : ℕ) {t n : ℕ} (lam : HyperPartition b t n) (r : ℕ) :
    lowSum b lam r = ∑ k ∈ Finset.range r, expCount b lam k * b ^ k := by rfl

@[simp, grind =]
theorem lowSum_zero (b : ℕ) {t n : ℕ} (lam : HyperPartition b t n) : lowSum b lam 0 = 0 := by rfl

theorem lowSum_succ (b : ℕ) {t n : ℕ} (lam : HyperPartition b t n) (r : ℕ) :
    lowSum b lam (r + 1) = lowSum b lam r + expCount b lam r * b ^ r :=
  Finset.sum_range_succ _ r

private lemma lowSum_add_high_eq {b t n : ℕ} (hb : 2 ≤ b) (lam : HyperPartition b t n) (r : ℕ) :
    ∃ q : ℕ, lowSum b lam r + b ^ r * q = n := by
  have hsum := sum_expCount_mul_pow_eq hb lam (M := max r (n + 1))
    (lt_of_lt_of_le (lt_pow_succ_of_two_le hb n)
      (Nat.pow_le_pow_right (by omega) (le_max_right r (n + 1))))
  rw [← Nat.add_sub_of_le (le_max_left r (n + 1)), Finset.sum_range_add] at hsum
  refine ⟨∑ j ∈ Finset.range (max r (n + 1) - r), expCount b lam (r + j) * b ^ j, ?_⟩
  conv_rhs => rw [← hsum]
  rw [lowSum_def, Finset.mul_sum]
  exact congrArg (lowSum b lam r + ·) (Finset.sum_congr rfl fun j _ ↦ by rw [pow_add]; ring)

theorem lowSum_le_n {b t n : ℕ} (hb : 2 ≤ b) (lam : HyperPartition b t n) (r : ℕ) :
    lowSum b lam r ≤ n := by obtain ⟨q, hq⟩ := lowSum_add_high_eq hb lam r; omega

theorem lowSum_mod_pow {b t n : ℕ} (hb : 2 ≤ b) (lam : HyperPartition b t n) (r : ℕ) :
    lowSum b lam r % b ^ r = n % b ^ r := by
  obtain ⟨q, hq⟩ := lowSum_add_high_eq hb lam r
  conv_rhs => rw [← hq]
  exact (Nat.add_mul_mod_self_left _ _ _).symm

private lemma sum_digits_lt_pow {b : ℕ} (c : ℕ → ℕ) (r : ℕ)
    (hc : ∀ k < r, c k < b) : ∑ k ∈ Finset.range r, c k * b ^ k < b ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ]
    have h1 := ih fun k hk ↦ hc k (by omega)
    have h2 : c r + 1 ≤ b := Nat.succ_le_of_lt (hc r (Nat.lt_succ_self r))
    calc
      ∑ k ∈ Finset.range r, c k * b ^ k + c r * b ^ r < (c r + 1) * b ^ r := by
        have : (c r + 1) * b ^ r = b ^ r + c r * b ^ r := by ring
        omega
      _ ≤ b * b ^ r := Nat.mul_le_mul_right (b ^ r) h2
      _ = b ^ (r + 1) := by ring

/-- When `2 ≤ b` and `t < b`, multiplicities are strictly below `b`, so `HyperPartition b t n` has
at most one element (unique base-`b` expansion). -/
theorem subsingleton_hyperPartition_of_lt {b t n : ℕ} (hb : 2 ≤ b) (ht : t < b) :
    Subsingleton (HyperPartition b t n) := by
  refine ⟨fun lam μ ↦ eq_of_forall_expCount_eq fun k ↦ ?_⟩
  have hlow_eq : ∀ ν : HyperPartition b t n, ∀ r : ℕ, lowSum b ν r = n % b ^ r := fun ν r ↦ by
    have hlt : lowSum b ν r < b ^ r := sum_digits_lt_pow (expCount b ν) r fun j _ ↦
      lt_of_le_of_lt (expCount_le_t ν j) ht
    rw [← lowSum_mod_pow hb ν r, Nat.mod_eq_of_lt hlt]
  have h1 : lowSum b lam (k + 1) = lowSum b μ (k + 1) := by rw [hlow_eq, hlow_eq]
  rw [lowSum_succ, lowSum_succ, hlow_eq lam k, hlow_eq μ k] at h1
  exact Nat.eq_of_mul_eq_mul_right (pow_pos_of_two_le hb k) (by omega)

/-- Cumulative number of `b`-ary splits across threshold `b ^ r` relative to the base-`b`
representation of `n`. -/
def splitCount (b : ℕ) {t n : ℕ} (lam : HyperPartition b t n) (r : ℕ) : ℕ :=
  if r = 0 then 0 else (lowSum b lam r - n % (b ^ r)) / (b ^ r)

/-- Unfolding characterization of `splitCount`. -/
theorem splitCount_def (b : ℕ) {t n : ℕ} (lam : HyperPartition b t n) (r : ℕ) :
    splitCount b lam r = if r = 0 then 0 else (lowSum b lam r - n % (b ^ r)) / (b ^ r) := by rfl

@[simp, grind =]
theorem splitCount_zero (b : ℕ) {t n : ℕ} (lam : HyperPartition b t n) :
    splitCount b lam 0 = 0 := by rfl

theorem splitCount_eq_lowSum_div {b t n : ℕ} (hb : 2 ≤ b) (lam : HyperPartition b t n)
    {r : ℕ} (hr : r ≠ 0) : splitCount b lam r = lowSum b lam r / b ^ r := by
  simp only [splitCount_def, hr, ↓reduceIte, ← lowSum_mod_pow hb lam r]
  have hdiv : lowSum b lam r - lowSum b lam r % b ^ r = b ^ r * (lowSum b lam r / b ^ r) := by
    have h := (Nat.div_add_mod (lowSum b lam r) (b ^ r)).symm; omega
  rw [hdiv, Nat.mul_div_right _ (pow_pos_of_two_le hb r)]

/-- Exact relation between `lowSum b lam r` and `splitCount b lam r` for all `r : ℕ`. -/
theorem lowSum_eq_mod_add_splitCount_mul {b t n : ℕ} (hb : 2 ≤ b) (lam : HyperPartition b t n)
    (r : ℕ) : lowSum b lam r = n % (b ^ r) + splitCount b lam r * b ^ r := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp [Nat.mod_one]
  · rw [splitCount_eq_lowSum_div hb lam hr, ← lowSum_mod_pow hb lam r]
    have h := (Nat.div_add_mod (lowSum b lam r) (b ^ r)).symm
    have hcomm := Nat.mul_comm (b ^ r) (lowSum b lam r / b ^ r)
    omega

/-- For `n < b ^ r` (in particular for `r > n`), `splitCount b lam r = 0`. -/
theorem splitCount_eq_zero_of_lt_pow {b t n : ℕ} (hb : 2 ≤ b) (lam : HyperPartition b t n)
    {r : ℕ} (hr : n < b ^ r) : splitCount b lam r = 0 := by
  rcases eq_or_ne r 0 with rfl | hr0; · simp
  rw [splitCount_eq_lowSum_div hb lam hr0]
  exact Nat.div_eq_zero_iff.mpr (.inr (lt_of_le_of_lt (lowSum_le_n hb lam r) hr))

theorem splitCount_eq_zero_of_gt {b t n : ℕ} (hb : 2 ≤ b) (lam : HyperPartition b t n)
    {r : ℕ} (hr : n < r) : splitCount b lam r = 0 :=
  splitCount_eq_zero_of_lt_pow hb lam <|
    lt_of_lt_of_le (lt_pow_succ_of_two_le hb n) (Nat.pow_le_pow_right (by omega) hr)

/-- Fundamental recurrence linking part multiplicities, base-`b` digits of `n`, and cumulative
split counts `splitCount`. -/
theorem expCount_add_splitCount_eq {b t n : ℕ} (hb : 2 ≤ b) (lam : HyperPartition b t n)
    (k : ℕ) :
    expCount b lam k + splitCount b lam k = n / b ^ k % b + b * splitCount b lam (k + 1) := by
  have hsucc := lowSum_succ b lam k
  rw [lowSum_eq_mod_add_splitCount_mul hb lam (k + 1),
    lowSum_eq_mod_add_splitCount_mul hb lam k, mod_pow_succ_eq hb n k] at hsucc
  refine Nat.eq_of_mul_eq_mul_right (pow_pos_of_two_le hb k) ?_
  have hpow : splitCount b lam (k + 1) * b ^ (k + 1) = b * splitCount b lam (k + 1) * b ^ k := by
    ring
  have hd1 : (expCount b lam k + splitCount b lam k) * b ^ k =
      expCount b lam k * b ^ k + splitCount b lam k * b ^ k := by ring
  have hd2 : (n / b ^ k % b + b * splitCount b lam (k + 1)) * b ^ k =
      n / b ^ k % b * b ^ k + b * splitCount b lam (k + 1) * b ^ k := by ring
  rw [hpow] at hsucc; omega

/-- Two hyper `(b, t)`-ary partitions with identical `splitCount` functions are equal. -/
theorem splitCount_injective {b t n : ℕ} (hb : 2 ≤ b) :
    Function.Injective (splitCount b (t := t) (n := n)) := fun lam μ h ↦
  eq_of_forall_expCount_eq fun k ↦ by
    have h1 := expCount_add_splitCount_eq hb lam k
    have h2 := expCount_add_splitCount_eq hb μ k
    rw [congrFun h k, congrFun h (k + 1)] at h1; omega

/-- Elementary `b`-ary split of a part `b ^ k` (`1 ≤ k`) into `b` copies of `b ^ (k - 1)`. -/
def elementarySplit {b t n : ℕ} (hb : 2 ≤ b) {lam : HyperPartition b t n} {k : ℕ}
    (hk : 1 ≤ k) (hk_mem : 1 ≤ expCount b lam k) (hk_mult : expCount b lam (k - 1) + b ≤ t) :
    HyperPartition b t n where
  toPartition :=
    { parts := lam.toPartition.parts.erase (b ^ k) + Multiset.replicate b (b ^ (k - 1))
      parts_pos := fun {p} hp ↦ by
        rcases Multiset.mem_add.mp hp with hp1 | hp2
        · exact lam.toPartition.parts_pos (Multiset.mem_of_mem_erase hp1)
        · rw [Multiset.eq_of_mem_replicate hp2]; exact pow_pos_of_two_le hb (k - 1)
      parts_sum := by
        have herase : b ^ k + (lam.toPartition.parts.erase (b ^ k)).sum = n := by
          simpa [lam.toPartition.parts_sum] using
            congrArg Multiset.sum (Multiset.cons_erase (Multiset.count_pos.mp hk_mem))
        have hpow : b * b ^ (k - 1) = b ^ k := by rcases k with _ | k'; · omega
                                                  simp [pow_succ']
        simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, hpow]; omega }
  parts_mem_powers := fun p hp ↦ by
    rcases Multiset.mem_add.mp hp with hp1 | hp2
    · exact lam.parts_mem_powers p (Multiset.mem_of_mem_erase hp1)
    · exact ⟨k - 1, Multiset.eq_of_mem_replicate hp2⟩
  count_parts_le := fun p _ ↦ by
    simp only [Multiset.count_add]
    by_cases hp_eq : p = b ^ (k - 1)
    · subst hp_eq
      rw [Multiset.count_erase_of_ne (fun e ↦ by have := Nat.pow_right_injective hb e; omega),
        Multiset.count_replicate_self]
      exact hk_mult
    · simp only [Multiset.count_replicate, Ne.symm hp_eq, ↓reduceIte, add_zero]
      by_cases hpk : p = b ^ k
      · subst hpk; rw [Multiset.count_erase_self]; have := lam.count_parts_le_all (b ^ k); omega
      · rw [Multiset.count_erase_of_ne hpk]; exact lam.count_parts_le_all p

@[simp, grind =]
theorem elementarySplit_parts {b t n : ℕ} (hb : 2 ≤ b) {lam : HyperPartition b t n} {k : ℕ}
    (hk : 1 ≤ k) (hk_mem : 1 ≤ expCount b lam k) (hk_mult : expCount b lam (k - 1) + b ≤ t) :
    (elementarySplit hb hk hk_mem hk_mult).toPartition.parts =
      lam.toPartition.parts.erase (b ^ k) + Multiset.replicate b (b ^ (k - 1)) := by rfl

/-- An elementary split refines `lam`. -/
theorem le_elementarySplit {b t n : ℕ} (hb : 2 ≤ b) {lam : HyperPartition b t n} {k : ℕ}
    (hk : 1 ≤ k) (hk_mem : 1 ≤ expCount b lam k) (hk_mult : expCount b lam (k - 1) + b ≤ t) :
    lam ≤ elementarySplit hb hk hk_mem hk_mult := by
  rw [HyperPartition.le_iff_refines]
  have hpow : b * b ^ (k - 1) = b ^ k := by rcases k with _ | k'; · omega
                                            simp [pow_succ']
  exact ⟨Multiset.replicate b (b ^ (k - 1)) ::ₘ
      (lam.toPartition.parts.erase (b ^ k)).map (fun x ↦ ({x} : Multiset ℕ)),
    by simp [hpow, Multiset.cons_erase (Multiset.count_pos.mp hk_mem)],
    by simp [multiset_sum_singleton_map (lam.toPartition.parts.erase (b ^ k)), add_comm]⟩

/-- Effect of `elementarySplit` on `splitCount`: increments at `k` and leaves all `r ≠ k`
unchanged. -/
theorem splitCount_elementarySplit {b t n : ℕ} (hb : 2 ≤ b) {lam : HyperPartition b t n} {k : ℕ}
    (hk : 1 ≤ k) (hk_mem : 1 ≤ expCount b lam k) (hk_mult : expCount b lam (k - 1) + b ≤ t)
    (r : ℕ) :
    splitCount b (elementarySplit hb hk hk_mem hk_mult) r =
      if r = k then splitCount b lam k + 1 else splitCount b lam r := by
  rcases k with _ | k'; · omega
  let μ := elementarySplit hb hk hk_mem hk_mult
  have hinj := Nat.pow_right_injective hb
  have hexp : ∀ j : ℕ, expCount b μ j =
      if j = k' + 1 then expCount b lam (k' + 1) - 1
      else if j = k' then expCount b lam k' + b else expCount b lam j := fun j ↦ by
    simp only [μ, expCount_def, elementarySplit_parts, Nat.add_sub_cancel, Multiset.count_add,
      Multiset.count_replicate]
    by_cases hjk : j = k' + 1
    · subst hjk; simp [show b ^ k' ≠ b ^ (k' + 1) from fun e ↦ by have := hinj e; omega]
    · rw [Multiset.count_erase_of_ne (fun e ↦ hjk (hinj e))]
      by_cases hjk1 : j = k'
      · subst hjk1; simp
      · simp [hjk, hjk1, show b ^ k' ≠ b ^ j from fun e ↦ hjk1 (hinj e).symm]
  have hlow : ∀ m : ℕ, lowSum b μ m =
      if m = k' + 1 then lowSum b lam (k' + 1) + b ^ (k' + 1) else lowSum b lam m := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [lowSum_succ, ih, hexp m]
      by_cases hm1 : m = k'
      · subst hm1; simp only [show m ≠ m + 1 by omega, ↓reduceIte, lowSum_succ]; ring
      · by_cases hm2 : m = k' + 1
        · subst hm2; simp only [↓reduceIte, show k' + 1 + 1 ≠ k' + 1 by omega]
          rw [lowSum_succ b lam (k' + 1)]
          calc
            lowSum b lam (k' + 1) + b ^ (k' + 1) + (expCount b lam (k' + 1) - 1) * b ^ (k' + 1)
                = lowSum b lam (k' + 1) + (expCount b lam (k' + 1) - 1 + 1) * b ^ (k' + 1) := by
                  ring
            _ = lowSum b lam (k' + 1) + expCount b lam (k' + 1) * b ^ (k' + 1) := by
                  rw [Nat.sub_add_cancel hk_mem]
        · simp only [hm1, hm2, show m + 1 ≠ k' + 1 by omega, ↓reduceIte, lowSum_succ]
  have hlow_r := hlow r
  have h1 := lowSum_eq_mod_add_splitCount_mul hb μ r
  have h2 := lowSum_eq_mod_add_splitCount_mul hb lam r
  change splitCount b μ r = _
  split_ifs at hlow_r ⊢ with hrk
  · have hmul : splitCount b μ r * b ^ r = (splitCount b lam r + 1) * b ^ r := by
      rw [hrk] at hlow_r h1 h2 ⊢
      have : (splitCount b lam (k' + 1) + 1) * b ^ (k' + 1) =
          splitCount b lam (k' + 1) * b ^ (k' + 1) + b ^ (k' + 1) := by ring
      omega
    rw [← hrk]; exact Nat.eq_of_mul_eq_mul_right (pow_pos_of_two_le hb r) hmul
  · exact Nat.eq_of_mul_eq_mul_right (pow_pos_of_two_le hb r) (by omega)

private lemma filter_lt_pow_sum_eq_lowSum {b t n : ℕ} (hb : 2 ≤ b)
    (lam : HyperPartition b t n) (r : ℕ) :
    (lam.toPartition.parts.filter (· < b ^ r)).sum = lowSum b lam r := by
  have hsub : (lam.toPartition.parts.filter (· < b ^ r)).toFinset ⊆
      (Finset.range r).image (b ^ ·) := fun p hp ↦ by
    rw [Multiset.mem_toFinset, Multiset.mem_filter] at hp
    obtain ⟨k, rfl⟩ := lam.parts_mem_powers p hp.1
    exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr ((Nat.pow_lt_pow_iff_right hb).mp hp.2),
      rfl⟩
  rw [Finset.sum_multiset_count (lam.toPartition.parts.filter (· < b ^ r))]
  simp only [smul_eq_mul]
  rw [Finset.sum_subset hsub, Finset.sum_image (f := fun p ↦
    (lam.toPartition.parts.filter (· < b ^ r)).count p * p)
    (Nat.pow_right_injective hb).injOn, lowSum_def]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Multiset.count_filter_of_pos (p := (· < b ^ r))
      ((Nat.pow_lt_pow_iff_right hb).mpr (Finset.mem_range.mp hk)), expCount_def]
  · intro x _ hx; rw [Multiset.mem_toFinset] at hx; simp [Multiset.count_eq_zero_of_notMem hx]

/-- Refinement monotonicity of `splitCount`. -/
theorem splitCount_le_of_le {b t n : ℕ} (hb : 2 ≤ b) {μ lam : HyperPartition b t n}
    (hle : μ ≤ lam) (r : ℕ) : splitCount b μ r ≤ splitCount b lam r := by
  rcases eq_or_ne r 0 with rfl | hr0; · simp
  rw [splitCount_eq_lowSum_div hb μ hr0, splitCount_eq_lowSum_div hb lam hr0]
  apply Nat.div_le_div_right
  rcases HyperPartition.le_iff_refines.mp hle with ⟨P, hPmap, hPsum⟩
  let Plow := P.filter (fun s : Multiset ℕ ↦ s.sum < b ^ r)
  have hmap_low : Plow.map Multiset.sum = μ.toPartition.parts.filter (· < b ^ r) := by
    rw [← hPmap, Multiset.filter_map]; rfl
  have hle_P : Plow ≤ P := Multiset.filter_le (fun s : Multiset ℕ ↦ s.sum < b ^ r) P
  have hsum_le : Plow.sum ≤ lam.toPartition.parts.filter (· < b ^ r) :=
    Multiset.le_filter.mpr ⟨by
      rw [← hPsum]; obtain ⟨Q, hQ⟩ := Multiset.le_iff_exists_add.mp hle_P
      rw [hQ, Multiset.sum_add]; exact Multiset.le_add_right _ _,
      fun x hx ↦ by
        obtain ⟨s, hs, hxs⟩ := multiset_mem_sum.mp hx
        exact lt_of_le_of_lt (Multiset.le_sum_of_mem hxs) (Multiset.mem_filter.mp hs).2⟩
  obtain ⟨R, hR⟩ := Multiset.le_iff_exists_add.mp hsum_le
  rw [← filter_lt_pow_sum_eq_lowSum hb μ r, ← filter_lt_pow_sum_eq_lowSum hb lam r,
    ← hmap_low, ← multiset_sum_sum, hR, Multiset.sum_add]
  exact Nat.le_add_right _ _

/-- Step lemma: if `splitCount b μ ≤ splitCount b lam` pointwise and strictly at some index, then
an elementary `b`-ary split is applicable to `μ` at an index where `splitCount b μ k <
splitCount b lam k`. -/
theorem exists_elementarySplit_step {b t n : ℕ} (hb : 2 ≤ b) (ht : b ≤ t)
    {μ lam : HyperPartition b t n} (hle : ∀ r, splitCount b μ r ≤ splitCount b lam r)
    (hlt : ∃ r, splitCount b μ r < splitCount b lam r) :
    ∃ k : ℕ, 1 ≤ k ∧ splitCount b μ k < splitCount b lam k ∧
      1 ≤ expCount b μ k ∧ expCount b μ (k - 1) + b ≤ t := by
  classical
  let r₀ := Nat.find hlt
  have hr₀_lt : splitCount b μ r₀ < splitCount b lam r₀ := Nat.find_spec hlt
  have hr₀_pos : 1 ≤ r₀ := by
    by_contra h0; rw [show r₀ = 0 by omega] at hr₀_lt; simp at hr₀_lt
  have hr₀_prev : splitCount b μ (r₀ - 1) = splitCount b lam (r₀ - 1) := by
    have := Nat.find_min hlt (m := r₀ - 1) (by omega); have := hle (r₀ - 1); omega
  have hdiff_rec : ∀ i : ℕ,
      expCount b lam i + (splitCount b lam i - splitCount b μ i) =
        expCount b μ i + b * (splitCount b lam (i + 1) - splitCount b μ (i + 1)) := fun i ↦ by
    have h1 := expCount_add_splitCount_eq hb lam i
    have h2 := expCount_add_splitCount_eq hb μ i
    have hi := hle i
    have hmul : b * (splitCount b lam (i + 1) - splitCount b μ (i + 1)) +
        b * splitCount b μ (i + 1) = b * splitCount b lam (i + 1) := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (hle (i + 1))]
    omega
  have hu_prop : ∀ d : ℕ, (∀ m < d, expCount b μ (r₀ + m) = 0) →
      0 < splitCount b lam (r₀ + d) - splitCount b μ (r₀ + d) := by
    intro d; induction d with
    | zero => intro _; simp; omega
    | succ d ih =>
      intro hz
      have hprev := ih fun m hm ↦ hz m (by omega)
      have hrec := hdiff_rec (r₀ + d)
      rw [hz d (Nat.lt_succ_self d), zero_add] at hrec
      have hpos : 0 < b * (splitCount b lam (r₀ + d + 1) - splitCount b μ (r₀ + d + 1)) := by omega
      exact Nat.pos_of_mul_pos_left hpos
  by_cases hexp0 : 1 ≤ expCount b μ r₀
  · refine ⟨r₀, hr₀_pos, hr₀_lt, hexp0, ?_⟩
    have hrec := hdiff_rec (r₀ - 1)
    rw [show r₀ - 1 + 1 = r₀ by omega, hr₀_prev, Nat.sub_self, add_zero] at hrec
    have := expCount_le_t lam (r₀ - 1)
    have : b ≤ b * (splitCount b lam r₀ - splitCount b μ r₀) := by
      simpa using Nat.mul_le_mul_left b (show 1 ≤ splitCount b lam r₀ - splitCount b μ r₀ by omega)
    omega
  · have hexp0_eq : expCount b μ r₀ = 0 := by omega
    have hexists_pos : ∃ j : ℕ, r₀ < j ∧ 1 ≤ expCount b μ j := by
      by_contra hno; push Not at hno
      have hgt := hu_prop (n + 1) fun m _ ↦ by
        rcases eq_or_ne m 0 with rfl | _; · simpa using hexp0_eq
        have := hno (r₀ + m) (by omega); omega
      rw [splitCount_eq_zero_of_gt hb lam (by omega),
        splitCount_eq_zero_of_gt hb μ (by omega)] at hgt; omega
    let k := Nat.find hexists_pos
    obtain ⟨hr₀_k, hk_exp⟩ := Nat.find_spec hexists_pos
    have hz_below : ∀ m < k - r₀, expCount b μ (r₀ + m) = 0 := fun m hm ↦ by
      rcases eq_or_ne m 0 with rfl | _; · simpa using hexp0_eq
      have hmin := Nat.find_min hexists_pos (m := r₀ + m) (by omega)
      push Not at hmin; have := hmin (by omega); omega
    have hk_pos : 0 < splitCount b lam k - splitCount b μ k := by
      simpa [show r₀ + (k - r₀) = k by omega] using hu_prop (k - r₀) hz_below
    have hk1_zero : expCount b μ (k - 1) = 0 := by
      simpa [show r₀ + (k - 1 - r₀) = k - 1 by omega] using hz_below (k - 1 - r₀) (by omega)
    exact ⟨k, by omega, by omega, hk_exp, by omega⟩

private lemma le_of_forall_splitCount_le_aux {b t n : ℕ} (hb : 2 ≤ b) (ht : b ≤ t) :
    ∀ D : ℕ, ∀ {μ lam : HyperPartition b t n},
      (∀ r, splitCount b μ r ≤ splitCount b lam r) →
      ∑ r ∈ Finset.range (n + 1), (splitCount b lam r - splitCount b μ r) = D → μ ≤ lam
  | 0, μ, lam, hle, hsum => by
    suffices splitCount b μ = splitCount b lam by rw [splitCount_injective hb this]
    ext r
    by_cases hr : r ≤ n
    · have := (Finset.sum_eq_zero_iff.mp hsum) r (Finset.mem_range.mpr (by omega))
      have := hle r; omega
    · rw [splitCount_eq_zero_of_gt hb μ (by omega), splitCount_eq_zero_of_gt hb lam (by omega)]
  | D + 1, μ, lam, hle, hsum => by
    have hlt : ∃ r, splitCount b μ r < splitCount b lam r := by
      by_contra hno; push Not at hno
      have : ∑ r ∈ Finset.range (n + 1), (splitCount b lam r - splitCount b μ r) = 0 :=
        Finset.sum_eq_zero fun r _ ↦ by have := hno r; omega
      omega
    obtain ⟨k, hk1, hk_lt, hk_mem, hk_mult⟩ := exists_elementarySplit_step hb ht hle hlt
    let μ' := elementarySplit hb hk1 hk_mem hk_mult
    have hle' : ∀ r, splitCount b μ' r ≤ splitCount b lam r := fun r ↦ by
      rw [splitCount_elementarySplit hb hk1 hk_mem hk_mult r]
      split_ifs with hrk; · subst hrk; omega
      exact hle r
    have hkn : k ≤ n := by
      by_contra hgt; rw [splitCount_eq_zero_of_gt hb lam (by omega)] at hk_lt; omega
    have hsum' : ∑ r ∈ Finset.range (n + 1), (splitCount b lam r - splitCount b μ' r) = D := by
      have hk_range : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
      have h1 := Finset.add_sum_erase _ (fun r ↦ splitCount b lam r - splitCount b μ r) hk_range
      have h2 := Finset.add_sum_erase _ (fun r ↦ splitCount b lam r - splitCount b μ' r) hk_range
      have herase : ∑ r ∈ (Finset.range (n + 1)).erase k,
          (splitCount b lam r - splitCount b μ' r) =
          ∑ r ∈ (Finset.range (n + 1)).erase k, (splitCount b lam r - splitCount b μ r) :=
        Finset.sum_congr rfl fun r hr ↦ by
          simp [μ', splitCount_elementarySplit hb hk1 hk_mem hk_mult r, (Finset.mem_erase.mp hr).1]
      have hk_val : splitCount b μ' k = splitCount b μ k + 1 := by
        simp [μ', splitCount_elementarySplit hb hk1 hk_mem hk_mult k]
      omega
    exact le_trans (le_elementarySplit hb hk1 hk_mem hk_mult)
      (le_of_forall_splitCount_le_aux hb ht D hle' hsum')

/-- For `2 ≤ b` and `b ≤ t`, refinement `μ ≤ lam` in `HyperPartition b t n` is equivalent to
pointwise dominance of `splitCount`. -/
theorem le_iff_forall_splitCount_le {b t n : ℕ} (hb : 2 ≤ b) (ht : b ≤ t)
    {μ lam : HyperPartition b t n} :
    μ ≤ lam ↔ ∀ r : ℕ, splitCount b μ r ≤ splitCount b lam r :=
  ⟨fun h r ↦ splitCount_le_of_le hb h r, fun h ↦ le_of_forall_splitCount_le_aux hb ht _ h rfl⟩

/-- Characterization of covering relations `lam ⋖ μ` in `HyperPartition b t n` via elementary
`b`-ary splits (`2 ≤ b`, `b ≤ t`). -/
theorem covBy_iff_exists_elementarySplit {b t n : ℕ} (hb : 2 ≤ b) (ht : b ≤ t)
    {lam μ : HyperPartition b t n} :
    lam ⋖ μ ↔
      ∃ (k : ℕ) (hk : 1 ≤ k) (hk_mem : 1 ≤ expCount b lam k)
        (hk_mult : expCount b lam (k - 1) + b ≤ t),
        μ = elementarySplit hb hk hk_mem hk_mult := by
  constructor
  · intro hcov
    have hle := (le_iff_forall_splitCount_le hb ht).mp hcov.le
    have hlt : ∃ r, splitCount b lam r < splitCount b μ r := by
      by_contra hno; push Not at hno
      exact hcov.ne (splitCount_injective hb (funext fun r ↦ le_antisymm (hle r) (hno r)))
    obtain ⟨k, hk1, hk_lt, hk_mem, hk_mult⟩ := exists_elementarySplit_step hb ht hle hlt
    let ν := elementarySplit hb hk1 hk_mem hk_mult
    have hlam_lt_ν : lam < ν := lt_of_le_of_ne (le_elementarySplit hb hk1 hk_mem hk_mult) fun e ↦ by
      have hsc := congrArg (fun x ↦ splitCount b x k) e
      simp only [ν, splitCount_elementarySplit hb hk1 hk_mem hk_mult k, ↓reduceIte] at hsc; omega
    have hν_le_μ : ν ≤ μ := (le_iff_forall_splitCount_le hb ht).mpr fun r ↦ by
      rw [splitCount_elementarySplit hb hk1 hk_mem hk_mult r]
      split_ifs with hrk; · subst hrk; omega
      exact hle r
    exact ⟨k, hk1, hk_mem, hk_mult,
      (by by_contra hne; exact hcov.2 hlam_lt_ν (lt_of_le_of_ne hν_le_μ hne) : ν = μ).symm⟩
  · rintro ⟨k, hk1, hk_mem, hk_mult, rfl⟩
    refine ⟨lt_of_le_of_ne (le_elementarySplit hb hk1 hk_mem hk_mult) fun e ↦ by
      have hsc := congrArg (fun x ↦ splitCount b x k) e
      simp only [splitCount_elementarySplit hb hk1 hk_mem hk_mult k, ↓reduceIte] at hsc; omega,
      fun z hlamz hzμ ↦ ?_⟩
    have hle1 := (le_iff_forall_splitCount_le hb ht).mp hlamz.le
    have hle2 := (le_iff_forall_splitCount_le hb ht).mp hzμ.le
    have heq_other : ∀ r ≠ k, splitCount b z r = splitCount b lam r := fun r hrk ↦ by
      have h2 := hle2 r
      simp only [splitCount_elementarySplit hb hk1 hk_mem hk_mult r, hrk, ↓reduceIte] at h2
      exact le_antisymm h2 (hle1 r)
    have hk2 := hle2 k
    simp only [splitCount_elementarySplit hb hk1 hk_mem hk_mult k, ↓reduceIte] at hk2
    have hk1' := hle1 k
    rcases (show splitCount b z k = splitCount b lam k ∨
        splitCount b z k = splitCount b lam k + 1 by omega) with hzk | hzk
    · exact hlamz.ne (splitCount_injective hb (funext fun r ↦
        if hrk : r = k then hrk ▸ hzk.symm else (heq_other r hrk).symm))
    · refine hzμ.ne (splitCount_injective hb (funext fun r ↦ ?_))
      rw [splitCount_elementarySplit hb hk1 hk_mem hk_mult r]
      by_cases hrk : r = k; · subst hrk; simp [hzk]
      · simp [hrk, heq_other r hrk]

private lemma ofSplitCount_sum_partial {b n : ℕ} (hb : 2 ≤ b) (u : ℕ → ℕ) (hu0 : u 0 = 0)
    (hlo : ∀ k ≤ n, u k ≤ n / b ^ k % b + b * u (k + 1)) {r : ℕ} (hr : r ≤ n + 1) :
    ∑ k ∈ Finset.range r, (n / b ^ k % b + b * u (k + 1) - u k) * b ^ k =
      n % b ^ r + u r * b ^ r := by
  induction r with
  | zero => simp [hu0, Nat.mod_one]
  | succ r ih =>
    rw [Finset.sum_range_succ, ih (by omega), mod_pow_succ_eq hb n r]
    have hadd : u r * b ^ r + (n / b ^ r % b + b * u (r + 1) - u r) * b ^ r =
        (n / b ^ r % b) * b ^ r + u (r + 1) * b ^ (r + 1) := by
      calc
        u r * b ^ r + (n / b ^ r % b + b * u (r + 1) - u r) * b ^ r
            = (n / b ^ r % b + b * u (r + 1) - u r + u r) * b ^ r := by
              rw [Nat.add_comm, ← Nat.add_mul]
        _ = (n / b ^ r % b + b * u (r + 1)) * b ^ r := by rw [Nat.sub_add_cancel (hlo r (by omega))]
        _ = (n / b ^ r % b) * b ^ r + u (r + 1) * b ^ (r + 1) := by ring
    omega

private lemma mem_sum_replicate_pow {b n : ℕ} (c : ℕ → ℕ) {p : ℕ}
    (hp : p ∈ ∑ k ∈ Finset.range (n + 1), Multiset.replicate (c k) (b ^ k)) :
    ∃ k ∈ Finset.range (n + 1), p = b ^ k := by
  by_contra hno; push Not at hno
  have hc0 : (∑ k ∈ Finset.range (n + 1), Multiset.replicate (c k) (b ^ k)).count p = 0 := by
    rw [Multiset.count_sum']
    exact Finset.sum_eq_zero fun k hk ↦
      Multiset.count_eq_zero_of_notMem fun hm ↦ hno k hk (Multiset.eq_of_mem_replicate hm)
  exact absurd (Multiset.count_pos.mpr hp) (by omega)

private lemma count_sum_replicate_pow {b n : ℕ} (hb : 2 ≤ b) (c : ℕ → ℕ) {k : ℕ}
    (hk : k ∈ Finset.range (n + 1)) :
    (∑ j ∈ Finset.range (n + 1), Multiset.replicate (c j) (b ^ j)).count (b ^ k) = c k := by
  rw [Multiset.count_sum', Finset.sum_eq_single k]
  · exact Multiset.count_replicate_self (b ^ k) (c k)
  · intro j _ hjk
    have hne : b ^ j ≠ b ^ k := fun e ↦ hjk (Nat.pow_right_injective hb e)
    simp [Multiset.count_replicate, hne]
  · exact fun hnot ↦ absurd hk hnot

/-- Reconstructs a `HyperPartition b t n` from any valid cumulative split-count sequence
`u : ℕ → ℕ`. -/
def ofSplitCount {b t n : ℕ} (hb : 2 ≤ b) (u : ℕ → ℕ)
    (hu0 : u 0 = 0) (hun : ∀ r : ℕ, n < r → u r = 0)
    (hlo : ∀ k ≤ n, u k ≤ n / b ^ k % b + b * u (k + 1))
    (hhi : ∀ k ≤ n, n / b ^ k % b + b * u (k + 1) ≤ t + u k) :
    HyperPartition b t n where
  toPartition :=
    { parts := ∑ k ∈ Finset.range (n + 1),
        Multiset.replicate (n / b ^ k % b + b * u (k + 1) - u k) (b ^ k)
      parts_pos := fun {p} hp ↦ by
        obtain ⟨k, _, rfl⟩ := mem_sum_replicate_pow _ hp; exact pow_pos_of_two_le hb k
      parts_sum := by
        simp only [Multiset.sum_sum, Multiset.sum_replicate, smul_eq_mul]
        rw [ofSplitCount_sum_partial hb u hu0 hlo le_rfl, hun (n + 1) (Nat.lt_succ_self n),
          zero_mul, add_zero, Nat.mod_eq_of_lt (lt_pow_succ_of_two_le hb n)] }
  parts_mem_powers := fun p hp ↦ by
    obtain ⟨k, _, rfl⟩ := mem_sum_replicate_pow _ hp; exact ⟨k, rfl⟩
  count_parts_le := fun p hp ↦ by
    obtain ⟨k, hk, rfl⟩ := mem_sum_replicate_pow _ hp
    rw [count_sum_replicate_pow hb _ hk]
    have := hhi k (by have := Finset.mem_range.mp hk; omega); omega

@[simp, grind =]
theorem ofSplitCount_parts {b t n : ℕ} (hb : 2 ≤ b) (u : ℕ → ℕ)
    (hu0 : u 0 = 0) (hun : ∀ r : ℕ, n < r → u r = 0)
    (hlo : ∀ k ≤ n, u k ≤ n / b ^ k % b + b * u (k + 1))
    (hhi : ∀ k ≤ n, n / b ^ k % b + b * u (k + 1) ≤ t + u k) :
    (ofSplitCount (t := t) hb u hu0 hun hlo hhi).toPartition.parts =
      ∑ k ∈ Finset.range (n + 1),
        Multiset.replicate (n / b ^ k % b + b * u (k + 1) - u k) (b ^ k) := by rfl

/-- The `splitCount` of `ofSplitCount hb u ...` recovers `u` exactly. -/
@[simp, grind =]
theorem splitCount_ofSplitCount {b t n : ℕ} (hb : 2 ≤ b) (u : ℕ → ℕ)
    (hu0 : u 0 = 0) (hun : ∀ r : ℕ, n < r → u r = 0)
    (hlo : ∀ k ≤ n, u k ≤ n / b ^ k % b + b * u (k + 1))
    (hhi : ∀ k ≤ n, n / b ^ k % b + b * u (k + 1) ≤ t + u k) :
    splitCount b (ofSplitCount (t := t) hb u hu0 hun hlo hhi) = u := by
  ext r
  by_cases hr : r ≤ n + 1
  · have hlow : lowSum b (ofSplitCount (t := t) hb u hu0 hun hlo hhi) r =
        n % b ^ r + u r * b ^ r := by
      rw [lowSum_def, ← ofSplitCount_sum_partial hb u hu0 hlo hr]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_range : k ∈ Finset.range (n + 1) :=
        Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega)
      rw [expCount_def, ofSplitCount_parts, count_sum_replicate_pow hb _ hk_range]
    have h2 := lowSum_eq_mod_add_splitCount_mul hb
      (ofSplitCount (t := t) hb u hu0 hun hlo hhi) r
    exact Nat.eq_of_mul_eq_mul_right (pow_pos_of_two_le hb r) (by omega)
  · rw [splitCount_eq_zero_of_gt hb _ (by omega), hun r (by omega)]

/-! ### Section 4: Single-Part Refinement Uniqueness and Erratum Counterexample -/

/-- `μ` is a strict single-part refinement of `lam` at part `p` if `p ∈ lam.toPartition.parts` and
`μ` is obtained by replacing one copy of `p` with at least two parts summing to `p`. -/
def IsSinglePartRefinementAt {b t n : ℕ} (lam μ : HyperPartition b t n) (p : ℕ) : Prop :=
  p ∈ lam.toPartition.parts ∧ ∃ S : Multiset ℕ, 2 ≤ S.card ∧ S.sum = p ∧
    μ.toPartition.parts = lam.toPartition.parts.erase p + S

/-- Unfolding characterization of `IsSinglePartRefinementAt`. -/
theorem isSinglePartRefinementAt_def {b t n : ℕ} (lam μ : HyperPartition b t n) (p : ℕ) :
    IsSinglePartRefinementAt lam μ p ↔
      p ∈ lam.toPartition.parts ∧ ∃ S : Multiset ℕ, 2 ≤ S.card ∧ S.sum = p ∧
        μ.toPartition.parts = lam.toPartition.parts.erase p + S := by rfl

/-- Without a covering restriction, a single part in `HyperPartition 2 2 4` can admit two distinct
single-part refinements (`{4}` refines at `4` to both `{2, 2}` and `{2, 1, 1}`). -/
theorem exists_two_singlePartRefinements_hyperbinary_four :
    ∃ (lam μ₁ μ₂ : HyperPartition 2 2 4), μ₁ ≠ μ₂ ∧
      IsSinglePartRefinementAt lam μ₁ 4 ∧ IsSinglePartRefinementAt lam μ₂ 4 := by
  let lam : HyperPartition 2 2 4 := ofSplitCount (by decide) (fun _ ↦ 0) rfl (fun _ _ ↦ rfl)
    (by decide) (by decide)
  let μ₁ : HyperPartition 2 2 4 := ofSplitCount (by decide) (fun r ↦ if r = 2 then 1 else 0)
    rfl (fun r hr ↦ by simp [show r ≠ 2 by omega]) (by decide) (by decide)
  let μ₂ : HyperPartition 2 2 4 := ofSplitCount (by decide)
    (fun r ↦ if r = 1 ∨ r = 2 then 1 else 0)
    rfl (fun r hr ↦ by simp [show r ≠ 1 by omega, show r ≠ 2 by omega]) (by decide) (by decide)
  refine ⟨lam, μ₁, μ₂, by decide,
    ⟨by decide, {2, 2}, by decide, rfl, by decide⟩,
    ⟨by decide, {2, 1, 1}, by decide, rfl, by decide⟩⟩

private lemma elementarySplit_index_eq_of_erase_add {b t n : ℕ} (hb : 2 ≤ b)
    {lam : HyperPartition b t n} {j k : ℕ} (hj1 : 1 ≤ j) (hj_mem : 1 ≤ expCount b lam j)
    (hj_mult : expCount b lam (j - 1) + b ≤ t) {S : Multiset ℕ}
    (hparts : (elementarySplit hb hj1 hj_mem hj_mult).toPartition.parts =
      lam.toPartition.parts.erase (b ^ k) + S) : j = k := by
  by_contra hne
  have hpj : b ^ k ≠ b ^ j := fun e ↦ hne (Nat.pow_right_injective hb e).symm
  have hc1 := congrArg (fun m : Multiset ℕ ↦ m.count (b ^ j)) hparts
  have hne_prev : b ^ (j - 1) ≠ b ^ j := fun e ↦ by have := Nat.pow_right_injective hb e; omega
  simp only [elementarySplit_parts, Multiset.count_add, Multiset.count_erase_self,
    Multiset.count_erase_of_ne hpj.symm, Multiset.count_replicate, hne_prev, ↓reduceIte,
    add_zero] at hc1
  change expCount b lam j - 1 = expCount b lam j + S.count (b ^ j) at hc1; omega

/-- Characterization of when a part `p ∈ lam.toPartition.parts` admits a covering single-part
refinement in `HyperPartition b t n` (`2 ≤ b`, `b ≤ t`). -/
theorem exists_covBy_singlePartRefinementAt_iff {b t n : ℕ} (hb : 2 ≤ b) (ht : b ≤ t)
    (lam : HyperPartition b t n) {p : ℕ} (hp : p ∈ lam.toPartition.parts) :
    (∃ μ : HyperPartition b t n, lam ⋖ μ ∧ IsSinglePartRefinementAt lam μ p) ↔
      ∃ k : ℕ, 1 ≤ k ∧ p = b ^ k ∧ expCount b lam (k - 1) + b ≤ t := by
  obtain ⟨k, rfl⟩ := lam.parts_mem_powers p hp
  have hk_mem : 1 ≤ expCount b lam k := Multiset.count_pos.mpr hp
  refine ⟨?_, ?_⟩
  · rintro ⟨μ, hcov, _, S, _, _, hμparts⟩
    obtain ⟨j, hj1, hj_mem, hj_mult, rfl⟩ := (covBy_iff_exists_elementarySplit hb ht).mp hcov
    obtain rfl := elementarySplit_index_eq_of_erase_add hb hj1 hj_mem hj_mult hμparts
    exact ⟨j, hj1, rfl, hj_mult⟩
  · rintro ⟨_, hk1, hpk, hk_mult⟩
    obtain rfl := Nat.pow_right_injective hb hpk
    refine ⟨elementarySplit hb hk1 hk_mem hk_mult,
      (covBy_iff_exists_elementarySplit hb ht).mpr ⟨k, hk1, hk_mem, hk_mult, rfl⟩,
      hp, Multiset.replicate b (b ^ (k - 1)), by simp; omega, ?_, rfl⟩
    rcases k with _ | _; · omega
    simp [pow_succ']

/-- For `2 ≤ b`, `b ≤ t`, and `p ∈ lam.toPartition.parts`, there is either a unique covering
single-part refinement of `lam` at `p`, or none at all. -/
theorem existsUnique_covBy_singlePartRefinementAt_or_not_exists {b t n : ℕ}
    (hb : 2 ≤ b) (ht : b ≤ t) (lam : HyperPartition b t n)
    {p : ℕ} (hp : p ∈ lam.toPartition.parts) :
    (∃! μ : HyperPartition b t n, lam ⋖ μ ∧ IsSinglePartRefinementAt lam μ p) ∨
      ¬ ∃ μ : HyperPartition b t n, lam ⋖ μ ∧ IsSinglePartRefinementAt lam μ p := by
  by_cases hex : ∃ μ : HyperPartition b t n, lam ⋖ μ ∧ IsSinglePartRefinementAt lam μ p
  · obtain ⟨k, hk1, rfl, hk_mult⟩ :=
      (exists_covBy_singlePartRefinementAt_iff hb ht lam hp).mp hex
    have hk_mem : 1 ≤ expCount b lam k := Multiset.count_pos.mpr hp
    refine .inl ⟨elementarySplit hb hk1 hk_mem hk_mult,
      ⟨(covBy_iff_exists_elementarySplit hb ht).mpr ⟨k, hk1, hk_mem, hk_mult, rfl⟩,
        hp, Multiset.replicate b (b ^ (k - 1)), by simp; omega,
        by rcases k with _ | _; · omega
           simp [pow_succ'], rfl⟩, fun μ ⟨hcov, _, S, _, _, hμparts⟩ ↦ ?_⟩
    obtain ⟨j, hj1, hj_mem, hj_mult, rfl⟩ := (covBy_iff_exists_elementarySplit hb ht).mp hcov
    obtain rfl := elementarySplit_index_eq_of_erase_add hb hj1 hj_mem hj_mult hμparts; rfl
  · exact .inr hex

/-! ### Section 5: Bounded Order, Unique Longest Partition, and Grading -/

/-- Minimum hyper `(b, t)`-ary partition of `n` (`2 ≤ b`, `b ≤ t`), given by the standard base-`b`
expansion of `n` (`splitCount = 0`). -/
def baseRepr {b t n : ℕ} (hb : 2 ≤ b) (ht : b ≤ t) : HyperPartition b t n :=
  ofSplitCount hb (fun _ ↦ 0) rfl (fun _ _ ↦ rfl) (fun _ _ ↦ Nat.zero_le _) fun k _ ↦ by
    have := Nat.mod_lt (n / b ^ k) (by omega : 0 < b); omega

@[simp, grind =]
theorem splitCount_baseRepr {b t n : ℕ} (hb : 2 ≤ b) (ht : b ≤ t) (r : ℕ) :
    splitCount b (baseRepr (n := n) hb ht) r = 0 :=
  congrFun (splitCount_ofSplitCount hb _ _ _ _ _) r

/-- Recursive upper-bound sequence of cumulative `b`-ary split counts for `HyperPartition b t n`. -/
def maxSplitSeq (b t n : ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => min ((t + maxSplitSeq b t n r - n / b ^ r % b) / b) (n / b ^ (r + 1))

private lemma maxSplitSeq_succ (b t n r : ℕ) : maxSplitSeq b t n (r + 1) =
    min ((t + maxSplitSeq b t n r - n / b ^ r % b) / b) (n / b ^ (r + 1)) := by rfl

private lemma maxSplitSeq_le_div {b t n : ℕ} : ∀ r : ℕ, r ≠ 0 → maxSplitSeq b t n r ≤ n / b ^ r
  | 0, hr => absurd rfl hr
  | _ + 1, _ => Nat.min_le_right _ _

private lemma maxSplitSeq_eq_zero_of_gt {b t n : ℕ} (hb : 2 ≤ b) {r : ℕ} (hr : n < r) :
    maxSplitSeq b t n r = 0 := by
  have hle := maxSplitSeq_le_div (b := b) (t := t) (n := n) r (by omega)
  rw [Nat.div_eq_zero_iff.mpr (.inr (lt_of_lt_of_le (lt_pow_succ_of_two_le hb n)
    (Nat.pow_le_pow_right (by omega) hr)))] at hle; omega

private lemma maxSplitSeq_lo {b t n : ℕ} (hb : 2 ≤ b) (ht : b ≤ t) :
    ∀ k : ℕ, maxSplitSeq b t n k ≤ n / b ^ k % b + b * maxSplitSeq b t n (k + 1)
  | 0 => Nat.zero_le _
  | k + 1 => by
    have hrem : n / b ^ (k + 1) % b < b := Nat.mod_lt _ (by omega)
    have h1 : maxSplitSeq b t n (k + 1) ≤
        n / b ^ (k + 1) % b + b * ((t + maxSplitSeq b t n (k + 1) - n / b ^ (k + 1) % b) / b) := by
      have := (Nat.div_add_mod (t + maxSplitSeq b t n (k + 1) - n / b ^ (k + 1) % b) b).symm
      have := Nat.mod_lt (t + maxSplitSeq b t n (k + 1) - n / b ^ (k + 1) % b) (by omega : 0 < b)
      omega
    have h2 : maxSplitSeq b t n (k + 1) ≤ n / b ^ (k + 1) % b + b * (n / b ^ (k + 2)) := by
      have := maxSplitSeq_le_div (b := b) (t := t) (n := n) (k + 1) (by omega)
      have hdiv := (Nat.div_add_mod (n / b ^ (k + 1)) b).symm
      have hpow : n / b ^ (k + 1) / b = n / b ^ (k + 2) := by
        rw [Nat.div_div_eq_div_mul, ← pow_succ]
      rw [hpow] at hdiv; omega
    rw [maxSplitSeq_succ b t n (k + 1)]
    rcases le_total ((t + maxSplitSeq b t n (k + 1) - n / b ^ (k + 1) % b) / b)
        (n / b ^ (k + 2)) with hmin | hmin
    · rw [min_eq_left hmin]; exact h1
    · rw [min_eq_right hmin]; exact h2

private lemma maxSplitSeq_hi {b t n : ℕ} (hb : 2 ≤ b) (ht : b ≤ t) (k : ℕ) :
    n / b ^ k % b + b * maxSplitSeq b t n (k + 1) ≤ t + maxSplitSeq b t n k := by
  have := Nat.mod_lt (n / b ^ k) (by omega : 0 < b)
  have := Nat.mul_le_mul_left b (Nat.min_le_left
    ((t + maxSplitSeq b t n k - n / b ^ k % b) / b) (n / b ^ (k + 1)))
  have := Nat.mul_div_le (t + maxSplitSeq b t n k - n / b ^ k % b) b
  change _ ≤ _ at *; simp only [maxSplitSeq] at *; omega

private lemma le_maxSplitSeq {b t n : ℕ} (hb : 2 ≤ b) (lam : HyperPartition b t n) :
    ∀ r : ℕ, splitCount b lam r ≤ maxSplitSeq b t n r
  | 0 => by simp [maxSplitSeq]
  | r + 1 => by
    have ih := le_maxSplitSeq hb lam r
    have := expCount_add_splitCount_eq hb lam r; have := expCount_le_t lam r
    refine le_min ((Nat.le_div_iff_mul_le (by omega)).mpr ?_) ?_
    · have := Nat.mul_comm (splitCount b lam (r + 1)) b; omega
    · rw [splitCount_eq_lowSum_div hb lam (by omega)]
      exact Nat.div_le_div_right (lowSum_le_n hb lam (r + 1))

/-- Maximum (longest) hyper `(b, t)`-ary partition of `n` (`2 ≤ b`, `b ≤ t`). -/
def longestHyperPartition {b t n : ℕ} (hb : 2 ≤ b) (ht : b ≤ t) : HyperPartition b t n :=
  ofSplitCount hb (maxSplitSeq b t n) rfl (fun _ hr ↦ maxSplitSeq_eq_zero_of_gt hb hr)
    (fun k _ ↦ maxSplitSeq_lo hb ht k) (fun k _ ↦ maxSplitSeq_hi hb ht k)

@[simp, grind =]
theorem splitCount_longestHyperPartition {b t n : ℕ} (hb : 2 ≤ b) (ht : b ≤ t) (r : ℕ) :
    splitCount b (longestHyperPartition (n := n) hb ht) r = maxSplitSeq b t n r :=
  congrFun (splitCount_ofSplitCount hb _ _ _ _ _) r

/-- `baseRepr hb ht` is the minimum element of `HyperPartition b t n`. -/
theorem baseRepr_le {b t n : ℕ} (hb : 2 ≤ b) (ht : b ≤ t) (lam : HyperPartition b t n) :
    baseRepr hb ht ≤ lam := (le_iff_forall_splitCount_le hb ht).mpr fun _ ↦ by simp

/-- `longestHyperPartition hb ht` is the maximum element of `HyperPartition b t n`. -/
theorem le_longestHyperPartition {b t n : ℕ} (hb : 2 ≤ b) (ht : b ≤ t)
    (lam : HyperPartition b t n) : lam ≤ longestHyperPartition hb ht :=
  (le_iff_forall_splitCount_le hb ht).mpr fun r ↦ by
    rw [splitCount_longestHyperPartition]; exact le_maxSplitSeq hb lam r

/-- Bounded order on `HyperPartition b t n` when `2 ≤ b` and `b ≤ t`. -/
instance HyperPartition.instBoundedOrder {b t n : ℕ} [Fact (2 ≤ b)] [Fact (b ≤ t)] :
    BoundedOrder (HyperPartition b t n) where
  bot := baseRepr Fact.out Fact.out
  bot_le := baseRepr_le Fact.out Fact.out
  top := longestHyperPartition Fact.out Fact.out
  le_top := le_longestHyperPartition Fact.out Fact.out

/-- Rank of a hyper `(b, t)`-ary partition `lam` (`0`-based): total number of elementary `b`-ary
splits from `baseRepr`. -/
def rank (b : ℕ) {t n : ℕ} (lam : HyperPartition b t n) : ℕ :=
  ∑ r ∈ Finset.range (n + 1), splitCount b lam r

/-- Unfolding characterization of `rank`. -/
theorem rank_def (b : ℕ) {t n : ℕ} (lam : HyperPartition b t n) :
    rank b lam = ∑ r ∈ Finset.range (n + 1), splitCount b lam r := by rfl

@[simp, grind =]
theorem rank_baseRepr {b t n : ℕ} (hb : 2 ≤ b) (ht : b ≤ t) :
    rank b (baseRepr (n := n) hb ht) = 0 := by simp [rank_def]

@[simp, grind =]
theorem rank_elementarySplit {b t n : ℕ} (hb : 2 ≤ b) {lam : HyperPartition b t n} {k : ℕ}
    (hk : 1 ≤ k) (hk_mem : 1 ≤ expCount b lam k) (hk_mult : expCount b lam (k - 1) + b ≤ t) :
    rank b (elementarySplit hb hk hk_mem hk_mult) = rank b lam + 1 := by
  have hkn : k ≤ n := by
    by_contra hgt
    have hnlt : n < b ^ k := lt_of_lt_of_le (lt_pow_succ_of_two_le hb n)
      (Nat.pow_le_pow_right (by omega) (by omega))
    have hz := expCount_eq_zero_of_lt_pow lam hnlt; omega
  have hk_range : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
  rw [rank_def, rank_def, ← Finset.add_sum_erase _ _ hk_range,
    ← Finset.add_sum_erase (Finset.range (n + 1)) (splitCount b lam) hk_range]
  have herase : ∑ r ∈ (Finset.range (n + 1)).erase k,
      splitCount b (elementarySplit hb hk hk_mem hk_mult) r =
      ∑ r ∈ (Finset.range (n + 1)).erase k, splitCount b lam r :=
    Finset.sum_congr rfl fun r hr ↦ by
      simp [splitCount_elementarySplit hb hk hk_mem hk_mult r, (Finset.mem_erase.mp hr).1]
  rw [herase]; simp only [splitCount_elementarySplit hb hk hk_mem hk_mult k, ↓reduceIte]; omega

/-- Exact part-count formula: `|lam| = (b - 1) * rank b lam + |baseRepr|`. -/
theorem card_parts_eq_mul_rank_add_baseRepr {b t n : ℕ} (hb : 2 ≤ b) (ht : b ≤ t)
    (lam : HyperPartition b t n) :
    lam.toPartition.parts.card =
      (b - 1) * rank b lam + (baseRepr (n := n) hb ht).toPartition.parts.card := by
  have hn : n < b ^ (n + 1) := lt_pow_succ_of_two_le hb n
  have hcard_lam := sum_expCount_eq_card_parts hb lam hn
  have hcard_bot := sum_expCount_eq_card_parts hb (baseRepr (n := n) hb ht) hn
  have hsum_rec : ∑ k ∈ Finset.range (n + 1), (expCount b lam k + splitCount b lam k) =
      ∑ k ∈ Finset.range (n + 1), (n / b ^ k % b + b * splitCount b lam (k + 1)) :=
    Finset.sum_congr rfl fun k _ ↦ expCount_add_splitCount_eq hb lam k
  have hsum_bot : ∑ k ∈ Finset.range (n + 1), expCount b (baseRepr (n := n) hb ht) k =
      ∑ k ∈ Finset.range (n + 1), (n / b ^ k % b) :=
    Finset.sum_congr rfl fun k _ ↦ by
      have h := expCount_add_splitCount_eq hb (baseRepr (n := n) hb ht) k
      simp only [splitCount_baseRepr, add_zero, mul_zero] at h; exact h
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_rec
  have hshift : ∑ k ∈ Finset.range (n + 1), splitCount b lam (k + 1) = rank b lam := by
    have h1 := Finset.sum_range_succ' (splitCount b lam) (n + 1)
    have h2 := Finset.sum_range_succ (splitCount b lam) (n + 1)
    rw [splitCount_zero, add_zero] at h1
    rw [splitCount_eq_zero_of_gt hb lam (Nat.lt_succ_self n), add_zero, ← rank_def] at h2; omega
  rw [hshift, ← rank_def, ← hsum_bot, hcard_lam, hcard_bot] at hsum_rec
  have hsub : (b - 1) * rank b lam + rank b lam = b * rank b lam := by
    calc (b - 1) * rank b lam + rank b lam = (b - 1 + 1) * rank b lam := by ring
      _ = b * rank b lam := by rw [Nat.sub_add_cancel (by omega)]
  omega

/-- Strict monotonicity of `rank` on `HyperPartition b t n` (`2 ≤ b`, `b ≤ t`). -/
theorem rank_strictMono {b t n : ℕ} (hb : 2 ≤ b) (ht : b ≤ t) :
    StrictMono (rank b (t := t) (n := n)) := fun μ lam hlt ↦ by
  have hle := (le_iff_forall_splitCount_le hb ht).mp hlt.le
  have hex : ∃ r ≤ n, splitCount b μ r < splitCount b lam r := by
    by_contra hno; push Not at hno
    refine hlt.ne (splitCount_injective hb (funext fun r ↦ ?_))
    by_cases hr : r ≤ n; · exact le_antisymm (hle r) (hno r hr)
    · rw [splitCount_eq_zero_of_gt hb μ (by omega), splitCount_eq_zero_of_gt hb lam (by omega)]
  obtain ⟨r₀, hr₀_le, hr₀_lt⟩ := hex
  exact Finset.sum_lt_sum (fun r _ ↦ hle r) ⟨r₀, Finset.mem_range.mpr (by omega), hr₀_lt⟩

/-- Covering characterization via `rank`: `μ ⋖ lam ↔ μ ≤ lam ∧ rank b lam = rank b μ + 1`. -/
theorem covBy_iff_le_and_rank_eq_succ {b t n : ℕ} (hb : 2 ≤ b) (ht : b ≤ t)
    {μ lam : HyperPartition b t n} :
    μ ⋖ lam ↔ μ ≤ lam ∧ rank b lam = rank b μ + 1 := by
  refine ⟨fun hcov ↦ ?_, fun ⟨hle, hrank⟩ ↦ ?_⟩
  · obtain ⟨k, hk1, hk_mem, hk_mult, rfl⟩ := (covBy_iff_exists_elementarySplit hb ht).mp hcov
    exact ⟨hcov.le, rank_elementarySplit hb hk1 hk_mem hk_mult⟩
  · refine ⟨lt_of_le_of_ne hle fun e ↦ by rw [e] at hrank; omega, fun z hμz hzlam ↦ ?_⟩
    have := rank_strictMono hb ht hμz; have := rank_strictMono hb ht hzlam; omega

/-- `ℕ`-grading on `HyperPartition b t n` (`2 ≤ b`, `b ≤ t`). -/
instance HyperPartition.instGradeOrderNat {b t n : ℕ} [Fact (2 ≤ b)] [Fact (b ≤ t)] :
    GradeOrder ℕ (HyperPartition b t n) where
  grade := rank b
  grade_strictMono := rank_strictMono Fact.out Fact.out
  covBy_grade _ _ h := Order.covBy_iff_add_one_eq.mpr
    ((covBy_iff_le_and_rank_eq_succ Fact.out Fact.out).mp h).2.symm

/-- `ℕ`-grading with minimum grade `0` on `HyperPartition b t n` (`2 ≤ b`, `b ≤ t`). -/
instance HyperPartition.instGradeMinOrderNat {b t n : ℕ} [Fact (2 ≤ b)] [Fact (b ≤ t)] :
    GradeMinOrder ℕ (HyperPartition b t n) where
  isMin_grade x hx := by
    have hbot : x = baseRepr Fact.out Fact.out := le_antisymm (hx bot_le) (baseRepr_le _ _ x)
    rw [isMin_iff_forall_not_lt]; intro a ha; change a < rank b x at ha
    rw [hbot, rank_baseRepr] at ha; exact Nat.not_lt_zero a ha

/-- Bounded `Fin`-grading on `HyperPartition b t n` (`2 ≤ b`, `b ≤ t`). -/
instance HyperPartition.instGradeBoundedOrderFin {b t n : ℕ} [Fact (2 ≤ b)] [Fact (b ≤ t)] :
    GradeBoundedOrder (Fin (rank b (longestHyperPartition (n := n)
      (Fact.out : 2 ≤ b) (Fact.out : b ≤ t)) + 1)) (HyperPartition b t n) where
  grade x := ⟨rank b x, Nat.lt_succ_of_le <|
    (rank_strictMono Fact.out Fact.out).monotone (le_longestHyperPartition Fact.out Fact.out x)⟩
  grade_strictMono _ _ hlt := Fin.mk_lt_mk.mpr (rank_strictMono Fact.out Fact.out hlt)
  covBy_grade x y h := by
    have hrank := ((covBy_iff_le_and_rank_eq_succ Fact.out Fact.out).mp h).2
    refine ⟨Fin.mk_lt_mk.mpr (by omega), fun z hxz hzy ↦ ?_⟩
    rw [Fin.lt_def] at hxz hzy; change rank b x < z.1 at hxz; change z.1 < rank b y at hzy; omega
  isMin_grade x hx := by
    have hbot : x = baseRepr Fact.out Fact.out := le_antisymm (hx bot_le) (baseRepr_le _ _ x)
    rw [isMin_iff_forall_not_lt]; intro a ha; rw [Fin.lt_def] at ha; change a.1 < rank b x at ha
    rw [hbot, rank_baseRepr] at ha; exact Nat.not_lt_zero a.1 ha
  isMax_grade x hx := by
    have htop : x = longestHyperPartition Fact.out Fact.out :=
      le_antisymm (le_longestHyperPartition _ _ x) (hx le_top)
    rw [isMax_iff_forall_not_lt]; intro a ha; rw [Fin.lt_def] at ha; change rank b x < a.1 at ha
    rw [htop] at ha; exact absurd a.2 (by omega)

/-- The order Krull dimension of `HyperPartition b t n` is finite for all `b, t, n : ℕ`. -/
theorem krullDim_hyperPartition_lt_top (b t n : ℕ) :
    Order.krullDim (HyperPartition b t n) < ⊤ := by
  refine lt_of_lt_of_le (b := ((Fintype.card (HyperPartition b t n) + 1 : ℕ) : WithBot ℕ∞))
    (Order.krullDim_lt_coe_iff.mpr fun l ↦ ?_) le_top
  have hcard := Fintype.card_le_of_injective l l.strictMono.injective
  simp only [Fintype.card_fin] at hcard; omega

/-- Unique longest hyper `(b, t)`-ary partition theorem: `longestHyperPartition hb ht`
simultaneously refines every element and strictly maximizes part count against every other element
(`2 ≤ b`, `b ≤ t`). -/
theorem existsUnique_longest_hyperPartition {b t n : ℕ} (hb : 2 ≤ b) (ht : b ≤ t) :
    ∃! μ : HyperPartition b t n,
      (∀ lam : HyperPartition b t n, lam ≤ μ) ∧
      (∀ lam : HyperPartition b t n, lam ≠ μ →
        lam.toPartition.parts.card < μ.toPartition.parts.card) :=
  ⟨longestHyperPartition hb ht, ⟨le_longestHyperPartition hb ht, fun lam hne ↦
    card_parts_lt_of_refines_of_ne (le_longestHyperPartition hb ht lam)
      fun heq ↦ hne (HyperPartition.ext heq)⟩,
    fun μ ⟨hmax, _⟩ ↦ le_antisymm (le_longestHyperPartition hb ht μ) (hmax _)⟩

end Papers.arxiv_2609_19326
