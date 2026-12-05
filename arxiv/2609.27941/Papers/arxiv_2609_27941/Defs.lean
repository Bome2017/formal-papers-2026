module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Simone Costa and Stefano Della Fiore, "A bandwidth refinement of the Erdős distinct subset
sums bound", arXiv:2609.27941, https://arxiv.org/abs/2609.27941. Original paper copyright (c)
2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Combinatorics.Additive.Dissociation
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Lattice.Nat

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max

/-!
# Definitions for the Erdős Distinct Subset Sums Problem and Harper Quantities

This module defines the basic objects of the paper *"A bandwidth refinement of the Erdős distinct
subset sums bound"* by Simone Costa and Stefano Della Fiore (`arXiv:2609.27941`):

* `DistinctSubsetSums.subsetSum`: subset sum $w(S) = \sum_{a \in S} a$ of a finite set of
  integers.
* `DistinctSubsetSums.HasDistinctSubsetSums`: positivity and pairwise distinctness of all $2^{|A|}$
  subset sums of $A \subset \mathbb{Z}_{>0}$, bridged to Mathlib's `AddDissociated`.
* `DistinctSubsetSums.erdosF`: the extremal function $f(n)$ giving the least largest element of an
  $n$-element positive integer set with pairwise distinct subset sums.
* `DistinctSubsetSums.harperSum`, `DistinctSubsetSums.centralBinomHalf`,
  `DistinctSubsetSums.catalanTailSum`: $H_n = \sum_{j=0}^{n-1} \binom{j}{\lfloor j/2 \rfloor}$,
  $K_n = \binom{n}{\lfloor n/2 \rfloor}$, and $\Gamma_r = \sum_{j=1}^{r-1} C_j$.
* `DistinctSubsetSums.powersOfTwoFinset`, `DistinctSubsetSums.erdosF_one`,
  `DistinctSubsetSums.erdosF_two`: non-vacuity witnesses and exact small values.

## Source correspondence (`arXiv:2609.27941`)

* Introduction: `DistinctSubsetSums.subsetSum`, `DistinctSubsetSums.HasDistinctSubsetSums`,
  `DistinctSubsetSums.erdosF`, `DistinctSubsetSums.centralBinomHalf`,
  `DistinctSubsetSums.harperSum`.
* Section 3: `DistinctSubsetSums.catalanTailSum`.

## Formalization Notes

None.
-/

@[expose] public section

namespace DistinctSubsetSums

open Finset

section SubsetSums

/-- Sum of the elements of a finite set of integers `S : Finset ℤ`. -/
def subsetSum (S : Finset ℤ) : ℤ :=
  ∑ a ∈ S, a

/-- Definitional unfolding of `DistinctSubsetSums.subsetSum`. -/
theorem subsetSum_def (S : Finset ℤ) : subsetSum S = ∑ a ∈ S, a := rfl

@[simp, grind =]
theorem subsetSum_empty : subsetSum ∅ = 0 := by
  simp [subsetSum_def]

@[simp, grind =]
theorem subsetSum_singleton (a : ℤ) : subsetSum {a} = a := by
  simp [subsetSum_def]

theorem subsetSum_insert {a : ℤ} {S : Finset ℤ} (ha : a ∉ S) :
    subsetSum (insert a S) = a + subsetSum S := by
  simp [subsetSum_def, Finset.sum_insert ha]

theorem subsetSum_pos_of_nonempty {S : Finset ℤ} (hpos : ∀ a ∈ S, 0 < a) (hne : S.Nonempty) :
    0 < subsetSum S := by
  rw [subsetSum_def]
  exact Finset.sum_pos hpos hne

/-- A finite set of integers `A : Finset ℤ` is positive and has pairwise distinct subset sums. -/
def HasDistinctSubsetSums (A : Finset ℤ) : Prop :=
  (∀ a ∈ A, 0 < a) ∧ Function.Injective (fun S : ↥(A.powerset) ↦ subsetSum S.1)

/-- Definitional unfolding of `DistinctSubsetSums.HasDistinctSubsetSums`. -/
theorem hasDistinctSubsetSums_def (A : Finset ℤ) :
    HasDistinctSubsetSums A ↔
      (∀ a ∈ A, 0 < a) ∧ Function.Injective (fun S : ↥(A.powerset) ↦ subsetSum S.1) :=
  Iff.rfl

/-- Bridge to Mathlib's `AddDissociated`: `A : Finset ℤ` has positive distinct subset sums if and
only if every element is positive and `(A : Set ℤ)` is additively dissociated. -/
theorem hasDistinctSubsetSums_iff_addDissociated (A : Finset ℤ) :
    HasDistinctSubsetSums A ↔ (∀ a ∈ A, 0 < a) ∧ AddDissociated (A : Set ℤ) := by
  rw [hasDistinctSubsetSums_def]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro hinj S hS T hT heq
    have hSp : S ∈ A.powerset := Finset.mem_powerset.mpr (Finset.coe_subset.mp hS)
    have hTp : T ∈ A.powerset := Finset.mem_powerset.mpr (Finset.coe_subset.mp hT)
    exact congrArg Subtype.val (hinj (a₁ := ⟨S, hSp⟩) (a₂ := ⟨T, hTp⟩) heq)
  · intro hadd ⟨S, hS⟩ ⟨T, hT⟩ heq
    have hSc : (S : Set ℤ) ⊆ A := Finset.coe_subset.mpr (Finset.mem_powerset.mp hS)
    have hTc : (T : Set ℤ) ⊆ A := Finset.coe_subset.mpr (Finset.mem_powerset.mp hT)
    exact Subtype.ext (hadd hSc hTc heq)

theorem HasDistinctSubsetSums.pos {A : Finset ℤ} (hA : HasDistinctSubsetSums A) {a : ℤ}
    (ha : a ∈ A) : 0 < a :=
  hA.1 a ha

theorem HasDistinctSubsetSums.addDissociated {A : Finset ℤ} (hA : HasDistinctSubsetSums A) :
    AddDissociated (A : Set ℤ) :=
  ((hasDistinctSubsetSums_iff_addDissociated A).mp hA).2

theorem HasDistinctSubsetSums.subset {A B : Finset ℤ} (hAB : A ⊆ B)
    (hB : HasDistinctSubsetSums B) : HasDistinctSubsetSums A := by
  rw [hasDistinctSubsetSums_iff_addDissociated] at hB ⊢
  exact ⟨fun a ha ↦ hB.1 a (hAB ha), hB.2.subset (Finset.coe_subset.mpr hAB)⟩

/-- Erdős's function `f(n)`: the minimum possible largest element of an `n`-element set of
positive integers with pairwise distinct subset sums. -/
noncomputable def erdosF (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ A : Finset ℤ,
    HasDistinctSubsetSums A ∧ A.card = n ∧ (m : ℤ) ∈ A ∧ ∀ b ∈ A, b ≤ (m : ℤ)}

/-- Definitional unfolding of `DistinctSubsetSums.erdosF`. -/
theorem erdosF_def (n : ℕ) :
    erdosF n = sInf {m : ℕ | ∃ A : Finset ℤ,
      HasDistinctSubsetSums A ∧ A.card = n ∧ (m : ℤ) ∈ A ∧ ∀ b ∈ A, b ≤ (m : ℤ)} :=
  rfl

/-- Canonical powers-of-two witness `{1, 2, ..., 2 ^ (n - 1)}`. -/
def powersOfTwoFinset (n : ℕ) : Finset ℤ :=
  (Finset.range n).image fun k ↦ (2 : ℤ) ^ k

/-- Definitional unfolding of `DistinctSubsetSums.powersOfTwoFinset`. -/
theorem powersOfTwoFinset_def (n : ℕ) :
    powersOfTwoFinset n = (Finset.range n).image fun k ↦ (2 : ℤ) ^ k := rfl

@[simp]
theorem card_powersOfTwoFinset (n : ℕ) : (powersOfTwoFinset n).card = n := by
  rw [powersOfTwoFinset_def, Finset.card_image_of_injective]
  · simp
  · intro i j hij
    have hlt : ∀ {a b : ℕ}, a < b → (2 : ℤ) ^ a < (2 : ℤ) ^ b := fun {a b} hab ↦
      pow_lt_pow_right₀ (by decide : (1 : ℤ) < 2) hab
    rcases lt_trichotomy i j with h | rfl | h
    · exact absurd hij (hlt h).ne
    · rfl
    · exact absurd hij (hlt h).ne'

private theorem sum_range_two_pow_int (m : ℕ) :
    ∑ k ∈ Finset.range m, (2 : ℤ) ^ k = (2 : ℤ) ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- Binary representations show `{1, 2, ..., 2 ^ (n - 1)}` has pairwise distinct subset sums. -/
theorem hasDistinctSubsetSums_powersOfTwoFinset (n : ℕ) :
    HasDistinctSubsetSums (powersOfTwoFinset n) := by
  rw [hasDistinctSubsetSums_iff_addDissociated]
  refine ⟨fun a ha ↦ ?_, ?_⟩
  · rw [powersOfTwoFinset_def, Finset.mem_image] at ha
    rcases ha with ⟨k, _, rfl⟩
    positivity
  · intro S hS T hT heq
    let f : ℕ → ℤ := fun k ↦ (2 : ℤ) ^ k
    have hf_inj : Function.Injective f := fun i j hij ↦ by
      have hlt : ∀ {a b : ℕ}, a < b → (2 : ℤ) ^ a < (2 : ℤ) ^ b := fun {a b} hab ↦
        pow_lt_pow_right₀ (by decide : (1 : ℤ) < 2) hab
      rcases lt_trichotomy i j with h | rfl | h
      · exact absurd hij (hlt h).ne
      · rfl
      · exact absurd hij (hlt h).ne'
    let I₁ : Finset ℕ := (Finset.range n).filter fun k ↦ f k ∈ S
    let I₂ : Finset ℕ := (Finset.range n).filter fun k ↦ f k ∈ T
    have hS_eq : S = I₁.image f := by
      ext x
      rw [Finset.mem_image]
      constructor
      · intro hxS
        have hxA : x ∈ powersOfTwoFinset n := hS hxS
        rw [powersOfTwoFinset_def, Finset.mem_image] at hxA
        rcases hxA with ⟨k, hk, rfl⟩
        exact ⟨k, Finset.mem_filter.mpr ⟨hk, hxS⟩, rfl⟩
      · rintro ⟨k, hk, rfl⟩
        exact (Finset.mem_filter.mp hk).2
    have hT_eq : T = I₂.image f := by
      ext x
      rw [Finset.mem_image]
      constructor
      · intro hxT
        have hxA : x ∈ powersOfTwoFinset n := hT hxT
        rw [powersOfTwoFinset_def, Finset.mem_image] at hxA
        rcases hxA with ⟨k, hk, rfl⟩
        exact ⟨k, Finset.mem_filter.mpr ⟨hk, hxT⟩, rfl⟩
      · rintro ⟨k, hk, rfl⟩
        exact (Finset.mem_filter.mp hk).2
    suffices hI : I₁ = I₂ by rw [hS_eq, hT_eq, hI]
    by_contra hne
    have hsum_eq : ∑ k ∈ I₁, f k = ∑ k ∈ I₂, f k := by
      have h1 : ∑ x ∈ I₁.image f, x = ∑ k ∈ I₁, f k :=
        Finset.sum_image (f := id) (fun _ _ _ _ h ↦ hf_inj h)
      have h2 : ∑ x ∈ I₂.image f, x = ∑ k ∈ I₂, f k :=
        Finset.sum_image (f := id) (fun _ _ _ _ h ↦ hf_inj h)
      rw [hS_eq, hT_eq] at heq
      dsimp only at heq
      linarith
    have hdiff_eq : ∑ k ∈ I₁ \ I₂, f k = ∑ k ∈ I₂ \ I₁, f k := by
      have h1 : ∑ k ∈ I₁, f k = (∑ k ∈ I₁ \ I₂, f k) + ∑ k ∈ I₁ ∩ I₂, f k := by
        rw [← Finset.sum_union (Finset.disjoint_sdiff_inter I₁ I₂), Finset.sdiff_union_inter]
      have h2 : ∑ k ∈ I₂, f k = (∑ k ∈ I₂ \ I₁, f k) + ∑ k ∈ I₁ ∩ I₂, f k := by
        rw [Finset.inter_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter I₂ I₁),
          Finset.sdiff_union_inter]
      linarith
    have hsymm_ne : (symmDiff I₁ I₂).Nonempty := by
      by_contra he
      rw [Finset.not_nonempty_iff_eq_empty] at he
      exact hne (symmDiff_eq_bot.mp he)
    let m : ℕ := (symmDiff I₁ I₂).max' hsymm_ne
    have hm_mem : m ∈ symmDiff I₁ I₂ := Finset.max'_mem _ hsymm_ne
    have hbound : ∀ {A B : Finset ℕ}, m ∈ A \ B → (∀ k ∈ B \ A, k < m) →
        ∑ k ∈ B \ A, f k < ∑ k ∈ A \ B, f k := by
      intro A B hmAB hlt
      have hsub : B \ A ⊆ Finset.range m := fun k hk ↦ Finset.mem_range.mpr (hlt k hk)
      have hle_sum : ∑ k ∈ B \ A, f k ≤ ∑ k ∈ Finset.range m, f k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by dsimp [f]; positivity
      have hrange : ∑ k ∈ Finset.range m, f k = f m - 1 := sum_range_two_pow_int m
      have hge_fm : f m ≤ ∑ k ∈ A \ B, f k :=
        Finset.single_le_sum (fun _ _ ↦ by dsimp [f]; positivity) hmAB
      linarith
    rcases Finset.mem_symmDiff.mp hm_mem with ⟨hm1, hm2⟩ | ⟨hm2, hm1⟩
    · have hlt : ∀ k ∈ I₂ \ I₁, k < m := fun k hk ↦ by
        rw [Finset.mem_sdiff] at hk
        have hk_symm : k ∈ symmDiff I₁ I₂ := Finset.mem_symmDiff.mpr (Or.inr hk)
        have hle := Finset.le_max' (symmDiff I₁ I₂) k hk_symm
        exact lt_of_le_of_ne hle (fun heq ↦ hk.2 (heq ▸ hm1))
      exact absurd hdiff_eq (hbound (Finset.mem_sdiff.mpr ⟨hm1, hm2⟩) hlt).ne'
    · have hlt : ∀ k ∈ I₁ \ I₂, k < m := fun k hk ↦ by
        rw [Finset.mem_sdiff] at hk
        have hk_symm : k ∈ symmDiff I₁ I₂ := Finset.mem_symmDiff.mpr (Or.inl hk)
        have hle := Finset.le_max' (symmDiff I₁ I₂) k hk_symm
        exact lt_of_le_of_ne hle (fun heq ↦ hk.2 (heq ▸ hm2))
      exact absurd hdiff_eq (hbound (Finset.mem_sdiff.mpr ⟨hm2, hm1⟩) hlt).ne

/-- Any `n`-element set `A` with distinct subset sums and maximum `m` gives `erdosF n ≤ m`. -/
theorem erdosF_le_of_hasDistinctSubsetSums {A : Finset ℤ} (hA : HasDistinctSubsetSums A)
    {m : ℕ} (hm : (m : ℤ) ∈ A) (hmax : ∀ b ∈ A, b ≤ (m : ℤ)) :
    erdosF A.card ≤ m := by
  rw [erdosF_def]
  exact Nat.sInf_le ⟨A, hA, rfl, hm, hmax⟩

/-- For every `n ≥ 1`, `erdosF n ≤ 2 ^ (n - 1)` via `powersOfTwoFinset n`. -/
theorem erdosF_le_two_pow_pred {n : ℕ} (hn : 1 ≤ n) : erdosF n ≤ 2 ^ (n - 1) := by
  have hA := hasDistinctSubsetSums_powersOfTwoFinset n
  have hcard : (powersOfTwoFinset n).card = n := card_powersOfTwoFinset n
  have hmem : ((2 ^ (n - 1) : ℕ) : ℤ) ∈ powersOfTwoFinset n := by
    rw [powersOfTwoFinset_def, Finset.mem_image]
    refine ⟨n - 1, Finset.mem_range.mpr (by omega), ?_⟩
    push_cast
    rfl
  have hmax : ∀ b ∈ powersOfTwoFinset n, b ≤ ((2 ^ (n - 1) : ℕ) : ℤ) := by
    intro b hb
    rw [powersOfTwoFinset_def, Finset.mem_image] at hb
    rcases hb with ⟨k, hk, rfl⟩
    have hkn : k ≤ n - 1 := by
      have := Finset.mem_range.mp hk
      omega
    exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) hkn
  simpa [hcard] using erdosF_le_of_hasDistinctSubsetSums hA hmem hmax

/-- Every `n ≥ 1` admits a concrete extremal set witnessing `erdosF n`. -/
theorem exists_witness_erdosF {n : ℕ} (hn : 1 ≤ n) :
    ∃ A : Finset ℤ,
      HasDistinctSubsetSums A ∧ A.card = n ∧ (erdosF n : ℤ) ∈ A ∧ ∀ b ∈ A, b ≤ (erdosF n : ℤ) := by
  rw [erdosF_def]
  refine Nat.sInf_mem (s := {m : ℕ | ∃ A : Finset ℤ,
    HasDistinctSubsetSums A ∧ A.card = n ∧ (m : ℤ) ∈ A ∧ ∀ b ∈ A, b ≤ (m : ℤ)}) ?_
  refine ⟨2 ^ (n - 1), powersOfTwoFinset n, hasDistinctSubsetSums_powersOfTwoFinset n,
    card_powersOfTwoFinset n, ?_, ?_⟩
  · rw [powersOfTwoFinset_def, Finset.mem_image]
    exact ⟨n - 1, Finset.mem_range.mpr (by omega), by push_cast; rfl⟩
  · intro b hb
    rw [powersOfTwoFinset_def, Finset.mem_image] at hb
    rcases hb with ⟨k, hk, rfl⟩
    have hkn : k ≤ n - 1 := by
      have := Finset.mem_range.mp hk
      omega
    exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) hkn

/-- Concrete witness check: `erdosF 1 = 1`. -/
@[simp]
theorem erdosF_one : erdosF 1 = 1 := by
  apply le_antisymm
  · simpa using erdosF_le_two_pow_pred (n := 1) le_rfl
  · obtain ⟨A, hA, hcard, hmem, _⟩ := exists_witness_erdosF (n := 1) le_rfl
    have hpos := hA.pos hmem
    omega

/-- Concrete witness check: `erdosF 2 = 2`. -/
@[simp]
theorem erdosF_two : erdosF 2 = 2 := by
  apply le_antisymm
  · simpa using erdosF_le_two_pow_pred (n := 2) (by decide)
  · obtain ⟨A, hA, hcard, _, hmax⟩ := exists_witness_erdosF (n := 2) (by decide)
    obtain ⟨a, haA, b, hbA, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
    have ha_pos := hA.pos haA
    have hb_pos := hA.pos hbA
    have ha_le := hmax a haA
    have hb_le := hmax b hbA
    omega

end SubsetSums

section CombinatorialQuantities

/-- Harper bandwidth sum $H_n := \sum_{j=0}^{n-1} \binom{j}{\lfloor j/2 \rfloor}$. -/
def harperSum (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range n, j.choose (j / 2)

/-- Definitional unfolding of `DistinctSubsetSums.harperSum`. -/
theorem harperSum_def (n : ℕ) :
    harperSum n = ∑ j ∈ Finset.range n, j.choose (j / 2) := rfl

@[simp, grind =]
theorem harperSum_zero : harperSum 0 = 0 := by
  simp [harperSum_def]

theorem harperSum_succ (n : ℕ) : harperSum (n + 1) = harperSum n + n.choose (n / 2) := by
  simp [harperSum_def, Finset.sum_range_succ]

@[simp]
theorem harperSum_one : harperSum 1 = 1 := by
  simp [harperSum_def]

@[simp]
theorem harperSum_two : harperSum 2 = 2 := by
  simp [harperSum_def, Finset.sum_range_succ]

@[simp]
theorem harperSum_three : harperSum 3 = 4 := by
  simp [harperSum_def, Finset.sum_range_succ]

@[simp]
theorem harperSum_four : harperSum 4 = 7 := by
  simp [harperSum_def, Finset.sum_range_succ]

/-- Central binomial quantity $K_n := \binom{n}{\lfloor n/2 \rfloor}$. -/
def centralBinomHalf (n : ℕ) : ℕ :=
  n.choose (n / 2)

/-- Definitional unfolding of `DistinctSubsetSums.centralBinomHalf`. -/
theorem centralBinomHalf_def (n : ℕ) : centralBinomHalf n = n.choose (n / 2) := rfl

@[simp]
theorem centralBinomHalf_two_mul (r : ℕ) : centralBinomHalf (2 * r) = (2 * r).choose r := by
  simp [centralBinomHalf_def]

@[simp]
theorem centralBinomHalf_two_mul_add_one (r : ℕ) :
    centralBinomHalf (2 * r + 1) = (2 * r + 1).choose r := by
  rw [centralBinomHalf_def]
  congr 1
  omega

theorem centralBinomHalf_pos (n : ℕ) : 0 < centralBinomHalf n := by
  rw [centralBinomHalf_def]
  exact Nat.choose_pos (Nat.div_le_self n 2)

/-- Finite Catalan tail sum $\Gamma_r := \sum_{j=1}^{r-1} C_j$ (with $\Gamma_1 = 0$). -/
def catalanTailSum (r : ℕ) : ℕ :=
  ∑ j ∈ Finset.Ico 1 r, catalan j

/-- Definitional unfolding of `DistinctSubsetSums.catalanTailSum`. -/
theorem catalanTailSum_def (r : ℕ) :
    catalanTailSum r = ∑ j ∈ Finset.Ico 1 r, catalan j := rfl

@[simp, grind =]
theorem catalanTailSum_zero : catalanTailSum 0 = 0 := by
  simp [catalanTailSum_def]

@[simp, grind =]
theorem catalanTailSum_one : catalanTailSum 1 = 0 := by
  simp [catalanTailSum_def]

@[simp]
theorem catalanTailSum_two : catalanTailSum 2 = 1 := by
  simp [catalanTailSum_def]

theorem catalanTailSum_succ {r : ℕ} (hr : 1 ≤ r) :
    catalanTailSum (r + 1) = catalanTailSum r + catalan r := by
  rw [catalanTailSum_def, catalanTailSum_def, Finset.sum_Ico_succ_top hr]

theorem catalanTailSum_pos {r : ℕ} (hr : 2 ≤ r) : 0 < catalanTailSum r := by
  rw [catalanTailSum_def]
  exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, hr⟩, by simp⟩

end CombinatorialQuantities

end DistinctSubsetSums
