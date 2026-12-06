module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aren Hasratyan, Miklós Ruszinkó, "New
   approaches to the Erdős Distinct Subset Sums Problem", arXiv:2610.32580 (v1),
   https://arxiv.org/abs/2610.32580v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Powerset

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Finite Sets and Sequences with Distinct Subset Sums

This module develops the foundational carriers, sorted prefix subset-sum enumeration, complement
symmetry, pigeonhole gap inequality, iterated floor step, and concrete benchmark witnesses for
finite sets and strictly increasing sequences of positive integers with distinct subset sums,
formalizing the setup and first gap lemma of Aren Hasratyan and Miklós Ruszinkó,
*New approaches to the Erdős Distinct Subset Sums Problem* (`arXiv:2610.32580v1`).

## Main declarations

- **Finite sets with distinct subset sums**:
  - `IsSumDistinct`, `isSumDistinct_def`, `isSumDistinct_iff`, `IsSumDistinct.subset`,
    `IsSumDistinct.pos_of_mem`, `IsSumDistinct.card_image_powerset_sum`.
  - `IsPosSumDistinct`, `isPosSumDistinct_def`, `isPosSumDistinct_iff`,
    `isPosSumDistinct_iff_isSumDistinct`, `IsPosSumDistinct.subset`,
    `IsPosSumDistinct.card_image_powerset_sum`.
  - `IsPosSumDistinct.isPosSumDistinctSeq_orderEmbOfFin`, `orderEmbOfFin_sub_one_eq_max'`,
    `IsPosSumDistinct.exists_isPosSumDistinctSeq`,
    `isPosSumDistinct_iff_exists_isPosSumDistinctSeq`.
- **Strictly increasing sequences with distinct subset sums**:
  - `IsPosSumDistinctSeq`, `isPosSumDistinctSeq_def`, `isPosSumDistinctSeq_iff`,
    `isPosSumDistinctSeq_iff_strictMono_and_injective`, `IsPosSumDistinctSeq.strictMono`,
    `IsPosSumDistinctSeq.pos`, `IsPosSumDistinctSeq.injective_sum`,
    `IsPosSumDistinctSeq.image_univ_isPosSumDistinct`, `IsPosSumDistinctSeq.card_image_univ`,
    `IsPosSumDistinctSeq.max'_image_univ`.
- **Prefix subset sums and sorted enumeration**:
  - `initSum`, `initSubsetSum`, `initSubsetSum_empty`, `initSubsetSum_univ`, `initSubsetSum_compl`,
    `initSubsetSum_le_initSum`, `IsPosSumDistinctSeq.injective_initSubsetSum`,
    `IsPosSumDistinctSeq.initSubsetSum_add_last_ne_initSubsetSum`.
  - `initSubsetSumFinset`, `IsPosSumDistinctSeq.card_initSubsetSumFinset`,
    `IsPosSumDistinctSeq.sortedInitSubsetSum`, `IsPosSumDistinctSeq.sortedInitSubsetSum_zero`,
    `IsPosSumDistinctSeq.sortedInitSubsetSum_last`,
    `IsPosSumDistinctSeq.image_univ_sortedInitSubsetSum`.
  - `IsPosSumDistinctSeq.sortedInitSubsetSumEquiv`,
    `IsPosSumDistinctSeq.initSubsetSum_sortedInitSubsetSumEquiv`,
    `IsPosSumDistinctSeq.sortedInitSubsetSum_symm_initSubsetSum`,
    `IsPosSumDistinctSeq.sortedInitSubsetSumEquiv_zero`,
    `IsPosSumDistinctSeq.sortedInitSubsetSumEquiv_last`,
    `IsPosSumDistinctSeq.sortedInitSubsetSum_add_rev`,
    `IsPosSumDistinctSeq.two_mul_initSubsetSum_ne_initSum`,
    `IsPosSumDistinctSeq.two_mul_sortedInitSubsetSum_ne_initSum`.
- **Pigeonhole gap inequality and iterated floor bound**:
  - `IsPosSumDistinctSeq.sortedInitSubsetSum_add_two_mul_last_le`,
    `IsPosSumDistinctSeq.two_mul_last_le_sortedInitSubsetSum_sub`,
    `IsPosSumDistinctSeq.two_mul_last_le_sortedInitSubsetSum_sub_one_indexed`.
  - `IsPosSumDistinctSeq.sortedInitSubsetSum_add_two_mul_last_mul_le`,
    `IsPosSumDistinctSeq.sortedInitSubsetSum_add_two_mul_last_mul_div_le`,
    `IsPosSumDistinctSeq.two_mul_last_mul_div_le_sortedInitSubsetSum_sub`.
- **Extension construction and concrete benchmarks**:
  - `IsPosSumDistinctSeq.snoc_of_gt_sum`, `twoPowSeq`, `isPosSumDistinctSeq_twoPowSeq`,
    `shiftedTwoPowSeq`, `isPosSumDistinctSeq_shiftedTwoPowSeq`.
  - `isPosSumDistinctSeq_singleton_one`, `isPosSumDistinctSeq_one_two`,
    `isPosSumDistinctSeq_two_three_four`, `conwayGuyFive`, `isPosSumDistinctSeq_conwayGuyFive`,
    `zero_add_conwayGuyFive_last_lt`, `conwayGuyFive_gap_equality_at_one`.

## Source correspondence

- `main-3.tex` (`arXiv:2610.32580v1`):
  - Section 1 & Section 2 setup (lines 72–76, 103–115): `IsSumDistinct`, `IsPosSumDistinct`,
    `IsPosSumDistinctSeq`, `initSum`, `initSubsetSum`, `initSubsetSumFinset`,
    `IsPosSumDistinctSeq.sortedInitSubsetSum`, `IsPosSumDistinctSeq.sortedInitSubsetSumEquiv`.
  - Section 2, Lemma 1 (lines 130–162):
    `IsPosSumDistinctSeq.sortedInitSubsetSum_add_two_mul_last_le`,
    `IsPosSumDistinctSeq.two_mul_last_le_sortedInitSubsetSum_sub`,
    `IsPosSumDistinctSeq.two_mul_last_le_sortedInitSubsetSum_sub_one_indexed`.
  - Section 2, Lemma 2 proof symmetry and midpoint exclusion (line 186):
    `IsPosSumDistinctSeq.sortedInitSubsetSum_add_rev`,
    `IsPosSumDistinctSeq.two_mul_initSubsetSum_ne_initSum`,
    `IsPosSumDistinctSeq.two_mul_sortedInitSubsetSum_ne_initSum`,
    `IsPosSumDistinctSeq.two_mul_sortedInitSubsetSum_lt_initSum_iff`.
  - Section 3, iterated floor lower bound from Lemma 1 (lines 403–407):
    `IsPosSumDistinctSeq.sortedInitSubsetSum_add_two_mul_last_mul_div_le`,
    `IsPosSumDistinctSeq.two_mul_last_mul_div_le_sortedInitSubsetSum_sub`.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2610_32580

/-! ### 1. Finite Sets of Natural Numbers with Distinct Subset Sums -/

section FinsetCarrier

open Finset

/-- A finite set `A : Finset ℕ` has distinct subset sums if `S ↦ ∑ x ∈ S, x` is injective on
`A.powerset`. -/
@[expose]
def IsSumDistinct (A : Finset ℕ) : Prop :=
  Set.InjOn (fun S : Finset ℕ ↦ ∑ x ∈ S, x) A.powerset

/-- Definitional equality for `IsSumDistinct`. -/
theorem isSumDistinct_def (A : Finset ℕ) :
    IsSumDistinct A = Set.InjOn (fun S : Finset ℕ ↦ ∑ x ∈ S, x) A.powerset := rfl

/-- Characterization of `IsSumDistinct` by pairwise equality of subsets with equal sums. -/
@[grind =]
theorem isSumDistinct_iff {A : Finset ℕ} :
    IsSumDistinct A ↔
      ∀ ⦃S : Finset ℕ⦄, S ⊆ A → ∀ ⦃T : Finset ℕ⦄, T ⊆ A → ∑ x ∈ S, x = ∑ x ∈ T, x → S = T := by
  simp only [IsSumDistinct, Set.InjOn, mem_coe, mem_powerset]

/-- Subset monotonicity of `IsSumDistinct`. -/
theorem IsSumDistinct.subset {A B : Finset ℕ} (hB : IsSumDistinct B) (hAB : A ⊆ B) :
    IsSumDistinct A :=
  hB.mono (coe_subset.mpr (powerset_mono.mpr hAB))

/-- Every element of a finite set of natural numbers with distinct subset sums is positive. -/
theorem IsSumDistinct.pos_of_mem {A : Finset ℕ} (hA : IsSumDistinct A) {x : ℕ} (hx : x ∈ A) :
    0 < x := by
  refine Nat.pos_of_ne_zero fun hx0 ↦ ?_
  have h0 : 0 ∈ A := hx0 ▸ hx
  have heq : (∅ : Finset ℕ) = {0} :=
    isSumDistinct_iff.mp hA (empty_subset A) (singleton_subset_iff.mpr h0) (by simp)
  exact singleton_ne_empty 0 heq.symm

/-- A finite set `A : Finset ℕ` with distinct subset sums realizes `2 ^ #A` distinct subset sums. -/
theorem IsSumDistinct.card_image_powerset_sum {A : Finset ℕ} (hA : IsSumDistinct A) :
    #(A.powerset.image fun S ↦ ∑ x ∈ S, x) = 2 ^ #A := by
  rw [card_image_of_injOn hA, card_powerset]

/-- A finite set `A : Finset ℕ` consists of positive integers with distinct subset sums if every
element of `A` is positive and `A` has distinct subset sums. -/
@[expose]
def IsPosSumDistinct (A : Finset ℕ) : Prop :=
  (∀ x ∈ A, 0 < x) ∧ IsSumDistinct A

/-- Definitional equality for `IsPosSumDistinct`. -/
theorem isPosSumDistinct_def (A : Finset ℕ) :
    IsPosSumDistinct A = ((∀ x ∈ A, 0 < x) ∧ IsSumDistinct A) := rfl

/-- Logical characterization of `IsPosSumDistinct`. -/
@[grind =]
theorem isPosSumDistinct_iff {A : Finset ℕ} :
    IsPosSumDistinct A ↔ (∀ x ∈ A, 0 < x) ∧ IsSumDistinct A := Iff.rfl

/-- Equivalence of `IsPosSumDistinct` and `IsSumDistinct` on `Finset ℕ`. -/
theorem isPosSumDistinct_iff_isSumDistinct {A : Finset ℕ} :
    IsPosSumDistinct A ↔ IsSumDistinct A :=
  ⟨And.right, fun hA ↦ ⟨fun _ hx ↦ hA.pos_of_mem hx, hA⟩⟩

/-- Every element of an `IsPosSumDistinct` set is positive. -/
theorem IsPosSumDistinct.pos_of_mem {A : Finset ℕ} (hA : IsPosSumDistinct A) {x : ℕ}
    (hx : x ∈ A) : 0 < x := hA.1 x hx

/-- Projection from `IsPosSumDistinct` to `IsSumDistinct`. -/
theorem IsPosSumDistinct.isSumDistinct {A : Finset ℕ} (hA : IsPosSumDistinct A) :
    IsSumDistinct A := hA.2

/-- Subset monotonicity of `IsPosSumDistinct`. -/
theorem IsPosSumDistinct.subset {A B : Finset ℕ} (hB : IsPosSumDistinct B) (hAB : A ⊆ B) :
    IsPosSumDistinct A :=
  ⟨fun x hx ↦ hB.1 x (hAB hx), hB.2.subset hAB⟩

/-- An `IsPosSumDistinct` set `A` realizes `2 ^ #A` distinct subset sums. -/
theorem IsPosSumDistinct.card_image_powerset_sum {A : Finset ℕ} (hA : IsPosSumDistinct A) :
    #(A.powerset.image fun S ↦ ∑ x ∈ S, x) = 2 ^ #A :=
  hA.2.card_image_powerset_sum

/-- For a nonempty finset `A` of cardinality `n` (`1 ≤ n`), `A.orderEmbOfFin` maps `n - 1` to
`A.max'`. -/
theorem orderEmbOfFin_sub_one_eq_max' {α : Type*} [LinearOrder α] {A : Finset α} {n : ℕ}
    (hn : #A = n) (hn1 : 1 ≤ n) (hne : A.Nonempty := card_pos.mp (by omega)) :
    A.orderEmbOfFin hn ⟨n - 1, by omega⟩ = A.max' hne :=
  A.orderEmbOfFin_last hn (by omega)

end FinsetCarrier

/-! ### 2. Strictly Increasing Sequences with Distinct Subset Sums -/

/-- A tuple `a : Fin n → ℕ` is a strictly increasing sequence of positive integers with distinct
subset sums if `a` is strictly monotone, all entries are positive, and `S ↦ ∑ i ∈ S, a i` is
injective on `Finset (Fin n)`. -/
@[expose]
def IsPosSumDistinctSeq {n : ℕ} (a : Fin n → ℕ) : Prop :=
  StrictMono a ∧ (∀ i, 0 < a i) ∧ Function.Injective (fun S : Finset (Fin n) ↦ ∑ i ∈ S, a i)

/-- Definitional equality for `IsPosSumDistinctSeq`. -/
theorem isPosSumDistinctSeq_def {n : ℕ} (a : Fin n → ℕ) :
    IsPosSumDistinctSeq a =
      (StrictMono a ∧ (∀ i, 0 < a i) ∧
        Function.Injective (fun S : Finset (Fin n) ↦ ∑ i ∈ S, a i)) := rfl

/-- Logical characterization of `IsPosSumDistinctSeq`. -/
@[grind =]
theorem isPosSumDistinctSeq_iff {n : ℕ} {a : Fin n → ℕ} :
    IsPosSumDistinctSeq a ↔
      StrictMono a ∧ (∀ i, 0 < a i) ∧
        Function.Injective (fun S : Finset (Fin n) ↦ ∑ i ∈ S, a i) := Iff.rfl

/-- Any empty tuple `a : Fin 0 → ℕ` satisfies `IsPosSumDistinctSeq`. -/
@[simp]
theorem isPosSumDistinctSeq_fin_zero (a : Fin 0 → ℕ) : IsPosSumDistinctSeq a :=
  ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, Function.injective_of_subsingleton _⟩

/-- Positivity of entries is automatic for a tuple `a : Fin n → ℕ` with injective subset sums. -/
theorem isPosSumDistinctSeq_iff_strictMono_and_injective {n : ℕ} {a : Fin n → ℕ} :
    IsPosSumDistinctSeq a ↔
      StrictMono a ∧ Function.Injective (fun S : Finset (Fin n) ↦ ∑ i ∈ S, a i) := by
  refine ⟨fun ha ↦ ⟨ha.1, ha.2.2⟩, fun ⟨hmono, hinj⟩ ↦ ⟨hmono, fun i ↦ ?_, hinj⟩⟩
  refine Nat.pos_of_ne_zero fun hi0 ↦ ?_
  exact Finset.singleton_ne_empty i (hinj (by simp [hi0]))

namespace IsPosSumDistinctSeq

/-- Strict monotonicity of an `IsPosSumDistinctSeq` tuple. -/
theorem strictMono {n : ℕ} {a : Fin n → ℕ} (ha : IsPosSumDistinctSeq a) : StrictMono a := ha.1

/-- Positivity of each entry of an `IsPosSumDistinctSeq` tuple. -/
theorem pos {n : ℕ} {a : Fin n → ℕ} (ha : IsPosSumDistinctSeq a) (i : Fin n) : 0 < a i := ha.2.1 i

/-- Injectivity of the subset-sum functional on `Finset (Fin n)`. -/
theorem injective_sum {n : ℕ} {a : Fin n → ℕ} (ha : IsPosSumDistinctSeq a) :
    Function.Injective (fun S : Finset (Fin n) ↦ ∑ i ∈ S, a i) := ha.2.2

/-- The image finset `Finset.univ.image a` of an `IsPosSumDistinctSeq` tuple satisfies
`IsPosSumDistinct`. -/
theorem image_univ_isPosSumDistinct {n : ℕ} {a : Fin n → ℕ} (ha : IsPosSumDistinctSeq a) :
    IsPosSumDistinct (Finset.univ.image a) := by
  refine ⟨fun x hx ↦ ?_, isSumDistinct_iff.mpr fun S hS T hT hsum ↦ ?_⟩
  · rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact ha.pos i
  · have hpre : ∀ U : Finset ℕ, U ⊆ Finset.univ.image a →
        (Finset.univ.filter fun i : Fin n ↦ a i ∈ U).image a = U := by
      intro U hU
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨i, hiU, hia⟩ ↦ hia ▸ hiU, fun hxU ↦ ?_⟩
      rcases Finset.mem_image.mp (hU hxU) with ⟨i, _, rfl⟩
      exact ⟨i, hxU, rfl⟩
    have hS_img := hpre S hS
    have hT_img := hpre T hT
    have hS_sum :
        ∑ x ∈ S, x = ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ a i ∈ S), a i := by
      conv_lhs => rw [← hS_img]
      exact Finset.sum_image fun _ _ _ _ h ↦ ha.strictMono.injective h
    have hT_sum :
        ∑ x ∈ T, x = ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ a i ∈ T), a i := by
      conv_lhs => rw [← hT_img]
      exact Finset.sum_image fun _ _ _ _ h ↦ ha.strictMono.injective h
    have hfilter_eq := ha.injective_sum (hS_sum.symm.trans (hsum.trans hT_sum))
    rw [← hS_img, ← hT_img, hfilter_eq]

/-- The image finset `Finset.univ.image a` of `a : Fin n → ℕ` has cardinality `n`. -/
@[simp]
theorem card_image_univ {n : ℕ} {a : Fin n → ℕ} (ha : IsPosSumDistinctSeq a) :
    #(Finset.univ.image a) = n := by
  rw [Finset.card_image_of_injective _ ha.strictMono.injective, Finset.card_univ, Fintype.card_fin]

/-- Pointwise evaluation of `(Finset.univ.image a).orderEmbOfFin` on `i : Fin n`. -/
@[simp]
theorem orderEmbOfFin_image_univ_apply {n : ℕ} {a : Fin n → ℕ} (ha : IsPosSumDistinctSeq a)
    (i : Fin n) : (Finset.univ.image a).orderEmbOfFin ha.card_image_univ i = a i :=
  congr_fun ((Finset.orderEmbOfFin_unique ha.card_image_univ
    (fun j ↦ Finset.mem_image_of_mem a (Finset.mem_univ j)) ha.strictMono).symm) i

/-- For `1 ≤ n`, the maximum element of `Finset.univ.image a` is `a ⟨n - 1, _⟩`. -/
theorem max'_image_univ {n : ℕ} {a : Fin n → ℕ} (ha : IsPosSumDistinctSeq a) (hn : 1 ≤ n)
    (hne : (Finset.univ.image a).Nonempty :=
      ⟨a ⟨0, by omega⟩, Finset.mem_image_of_mem a (Finset.mem_univ _)⟩) :
    (Finset.univ.image a).max' hne = a ⟨n - 1, by omega⟩ := by
  rw [← orderEmbOfFin_sub_one_eq_max' ha.card_image_univ hn hne,
    ha.orderEmbOfFin_image_univ_apply]

end IsPosSumDistinctSeq

section FinsetBridge

open Finset

/-- Sorting an `IsPosSumDistinct` set `A` of cardinality `n` via `A.orderEmbOfFin` yields an
`IsPosSumDistinctSeq` tuple. -/
theorem IsPosSumDistinct.isPosSumDistinctSeq_orderEmbOfFin {A : Finset ℕ}
    (hA : IsPosSumDistinct A) {n : ℕ} (hn : #A = n) :
    IsPosSumDistinctSeq (fun i : Fin n ↦ A.orderEmbOfFin hn i) := by
  let e := A.orderEmbOfFin hn
  refine ⟨e.strictMono, fun i ↦ hA.pos_of_mem (A.orderEmbOfFin_mem hn i), fun S T hsum ↦ ?_⟩
  have hsub : ∀ U : Finset (Fin n), U.image e ⊆ A := by
    intro U x hx
    rcases mem_image.mp hx with ⟨i, _, rfl⟩
    exact A.orderEmbOfFin_mem hn i
  have himg_sum : ∑ x ∈ S.image e, x = ∑ x ∈ T.image e, x := by
    rw [sum_image e.injective.injOn, sum_image e.injective.injOn]
    exact hsum
  exact image_injective e.injective
    (isSumDistinct_iff.mp hA.isSumDistinct (hsub S) (hsub T) himg_sum)

/-- Every nonempty `IsPosSumDistinct` set `A` of cardinality `n` (`1 ≤ n`) is the image of
a strictly increasing `IsPosSumDistinctSeq` tuple whose last entry equals `A.max'`. -/
theorem IsPosSumDistinct.exists_isPosSumDistinctSeq {A : Finset ℕ} (hA : IsPosSumDistinct A)
    {n : ℕ} (hn : #A = n) (hn1 : 1 ≤ n) :
    ∃ a : Fin n → ℕ, IsPosSumDistinctSeq a ∧ Finset.univ.image a = A ∧
      a ⟨n - 1, by omega⟩ = A.max' (card_pos.mp (by omega)) :=
  ⟨fun i ↦ A.orderEmbOfFin hn i, hA.isPosSumDistinctSeq_orderEmbOfFin hn,
    A.image_orderEmbOfFin_univ hn, orderEmbOfFin_sub_one_eq_max' hn hn1⟩

/-- Equivalence between `IsPosSumDistinct` on `A` and realizing `A` as the image of an
`IsPosSumDistinctSeq` tuple of length `#A`. -/
theorem isPosSumDistinct_iff_exists_isPosSumDistinctSeq {A : Finset ℕ} :
    IsPosSumDistinct A ↔
      ∃ a : Fin #A → ℕ, IsPosSumDistinctSeq a ∧ Finset.univ.image a = A := by
  refine ⟨fun hA ↦ ⟨fun i ↦ A.orderEmbOfFin rfl i, hA.isPosSumDistinctSeq_orderEmbOfFin rfl,
    A.image_orderEmbOfFin_univ rfl⟩, fun ⟨a, ha, hA_eq⟩ ↦ ?_⟩
  rw [← hA_eq]
  exact ha.image_univ_isPosSumDistinct

end FinsetBridge

/-! ### 3. Prefix Subset Sums, Sorted Enumeration, and Complement Symmetry -/

/-- Total sum $T = \sum_{j=0}^{n-2} a_j$ of the first $n - 1$ entries of `a : Fin n → ℕ`. -/
@[expose]
def initSum {n : ℕ} (a : Fin n → ℕ) : ℕ := ∑ j : Fin (n - 1), a ⟨j.1, by omega⟩

/-- Definitional equality for `initSum`. -/
theorem initSum_def {n : ℕ} (a : Fin n → ℕ) :
    initSum a = ∑ j : Fin (n - 1), a ⟨j.1, by omega⟩ := rfl

/-- Adding the last entry `a ⟨n - 1, _⟩` to `initSum a` yields the full sum of `a`. -/
theorem initSum_add_last {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ℕ) :
    initSum a + a ⟨n - 1, by omega⟩ = ∑ i : Fin n, a i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact (Fin.sum_univ_castSucc a).symm

/-- Prefix subset sum $\sum_{j \in S} a_j$ associated with `S : Finset (Fin (n - 1))` for
`a : Fin n → ℕ`. -/
@[expose]
def initSubsetSum {n : ℕ} (a : Fin n → ℕ) (S : Finset (Fin (n - 1))) : ℕ :=
  ∑ j ∈ S, a ⟨j.1, by omega⟩

/-- Definitional equality for `initSubsetSum`. -/
theorem initSubsetSum_def {n : ℕ} (a : Fin n → ℕ) (S : Finset (Fin (n - 1))) :
    initSubsetSum a S = ∑ j ∈ S, a ⟨j.1, by omega⟩ := rfl

/-- The empty prefix subset has sum `0`. -/
@[simp, grind =]
theorem initSubsetSum_empty {n : ℕ} (a : Fin n → ℕ) : initSubsetSum a ∅ = 0 := Finset.sum_empty

/-- A singleton prefix subset `{j}` has sum `a ⟨j.1, _⟩`. -/
@[simp, grind =]
theorem initSubsetSum_singleton {n : ℕ} (a : Fin n → ℕ) (j : Fin (n - 1)) :
    initSubsetSum a {j} = a ⟨j.1, by omega⟩ := Finset.sum_singleton _ _

/-- The full prefix subset `Finset.univ` has sum `initSum a`. -/
@[simp, grind =]
theorem initSubsetSum_univ {n : ℕ} (a : Fin n → ℕ) :
    initSubsetSum a Finset.univ = initSum a := rfl

/-- Inserting a fresh index `j ∉ S` adds `a ⟨j.1, _⟩` to `initSubsetSum a S`. -/
theorem initSubsetSum_insert {n : ℕ} (a : Fin n → ℕ) {j : Fin (n - 1)}
    {S : Finset (Fin (n - 1))} (hj : j ∉ S) :
    initSubsetSum a (insert j S) = a ⟨j.1, by omega⟩ + initSubsetSum a S := Finset.sum_insert hj

/-- Erasing `j ∈ S` and adding `a ⟨j.1, _⟩` recovers `initSubsetSum a S`. -/
theorem initSubsetSum_erase_add {n : ℕ} (a : Fin n → ℕ) {j : Fin (n - 1)}
    {S : Finset (Fin (n - 1))} (hj : j ∈ S) :
    initSubsetSum a (S.erase j) + a ⟨j.1, by omega⟩ = initSubsetSum a S :=
  Finset.sum_erase_add S (fun k : Fin (n - 1) ↦ a ⟨k.1, by omega⟩) hj

/-- Subset monotonicity of `initSubsetSum`. -/
theorem initSubsetSum_mono {n : ℕ} (a : Fin n → ℕ) {S T : Finset (Fin (n - 1))} (hST : S ⊆ T) :
    initSubsetSum a S ≤ initSubsetSum a T := Finset.sum_le_sum_of_subset hST

/-- Complement identity: `initSubsetSum a S + initSubsetSum a Sᶜ = initSum a`. -/
@[simp]
theorem initSubsetSum_compl {n : ℕ} (a : Fin n → ℕ) (S : Finset (Fin (n - 1))) :
    initSubsetSum a S + initSubsetSum a Sᶜ = initSum a := by
  classical
  simpa only [initSubsetSum_def, initSum_def] using
    Finset.sum_add_sum_compl S (fun j : Fin (n - 1) ↦ a ⟨j.1, by omega⟩)

/-- Every prefix subset sum is at most `initSum a`. -/
theorem initSubsetSum_le_initSum {n : ℕ} (a : Fin n → ℕ) (S : Finset (Fin (n - 1))) :
    initSubsetSum a S ≤ initSum a := by
  have h := initSubsetSum_compl a S; omega

/-- Subtracting `initSubsetSum a S` from `initSum a` yields `initSubsetSum a Sᶜ`. -/
theorem initSubsetSum_compl_eq_sub {n : ℕ} (a : Fin n → ℕ) (S : Finset (Fin (n - 1))) :
    initSubsetSum a Sᶜ = initSum a - initSubsetSum a S := by
  have h := initSubsetSum_compl a S; omega

/-- Finite set of all prefix subset sums of `a : Fin n → ℕ`. -/
@[expose]
def initSubsetSumFinset {n : ℕ} (a : Fin n → ℕ) : Finset ℕ :=
  Finset.univ.image (initSubsetSum a)

/-- Definitional equality for `initSubsetSumFinset`. -/
theorem initSubsetSumFinset_def {n : ℕ} (a : Fin n → ℕ) :
    initSubsetSumFinset a = Finset.univ.image (initSubsetSum a) := rfl

/-- Membership characterization for `initSubsetSumFinset`. -/
@[simp, grind =]
theorem mem_initSubsetSumFinset_iff {n : ℕ} {a : Fin n → ℕ} {t : ℕ} :
    t ∈ initSubsetSumFinset a ↔ ∃ S : Finset (Fin (n - 1)), initSubsetSum a S = t := by
  simp only [initSubsetSumFinset, Finset.mem_image, Finset.mem_univ, true_and]

/-- Every `initSubsetSum a S` belongs to `initSubsetSumFinset a`. -/
theorem initSubsetSum_mem_initSubsetSumFinset {n : ℕ} (a : Fin n → ℕ)
    (S : Finset (Fin (n - 1))) : initSubsetSum a S ∈ initSubsetSumFinset a :=
  mem_initSubsetSumFinset_iff.mpr ⟨S, rfl⟩

/-- Every element of `initSubsetSumFinset a` is bounded above by `initSum a`. -/
theorem le_initSum_of_mem_initSubsetSumFinset {n : ℕ} {a : Fin n → ℕ} {t : ℕ}
    (ht : t ∈ initSubsetSumFinset a) : t ≤ initSum a := by
  rcases mem_initSubsetSumFinset_iff.mp ht with ⟨S, rfl⟩
  exact initSubsetSum_le_initSum a S

namespace IsPosSumDistinctSeq

private def initIndexEmb (n : ℕ) : Fin (n - 1) ↪ Fin n where
  toFun j := ⟨j.1, by omega⟩
  inj' _ _ h := Fin.ext (Fin.mk.inj h)

private lemma sum_map_initIndexEmb {n : ℕ} (a : Fin n → ℕ) (S : Finset (Fin (n - 1))) :
    ∑ i ∈ S.map (initIndexEmb n), a i = initSubsetSum a S := by
  rw [Finset.sum_map]; rfl

/-- For `2 ≤ n`, the prefix total sum `initSum a` is strictly positive. -/
theorem initSum_pos {n : ℕ} {a : Fin n → ℕ} (ha : IsPosSumDistinctSeq a) (hn : 2 ≤ n) :
    0 < initSum a := by
  have hle : a ⟨0, by omega⟩ ≤ initSum a := by
    rw [← initSubsetSum_singleton a ⟨0, by omega⟩, ← initSubsetSum_univ a]
    exact initSubsetSum_mono a (Finset.singleton_subset_iff.mpr (Finset.mem_univ _))
  exact lt_of_lt_of_le (ha.pos ⟨0, by omega⟩) hle

/-- For `2 ≤ n`, every prefix index `j : Fin (n - 1)` satisfies `a ⟨j.1, _⟩ ≤ a ⟨n - 2, _⟩`. -/
theorem entry_le_second_last {n : ℕ} {a : Fin n → ℕ} (ha : IsPosSumDistinctSeq a) (hn : 2 ≤ n)
    (j : Fin (n - 1)) : a ⟨j.1, by omega⟩ ≤ a ⟨n - 2, by omega⟩ :=
  ha.strictMono.monotone (by simp only [Fin.le_def]; omega)

/-- For `2 ≤ n`, the second-largest entry is strictly less than the largest entry. -/
theorem second_last_lt_last {n : ℕ} {a : Fin n → ℕ} (ha : IsPosSumDistinctSeq a) (hn : 2 ≤ n) :
    a ⟨n - 2, by omega⟩ < a ⟨n - 1, by omega⟩ :=
  ha.strictMono (by simp only [Fin.lt_def]; omega)

/-- Injectivity of `initSubsetSum a` on `Finset (Fin (n - 1))` for all `n : ℕ`. -/
theorem injective_initSubsetSum {n : ℕ} {a : Fin n → ℕ} (ha : IsPosSumDistinctSeq a) :
    Function.Injective (initSubsetSum a) := by
  intro S T hST
  refine Finset.map_injective (initIndexEmb n) (ha.injective_sum ?_)
  dsimp only
  rw [sum_map_initIndexEmb, sum_map_initIndexEmb, hST]

/-- Adding the last entry `a ⟨n - 1, _⟩` to any prefix subset sum never equals another prefix
subset sum. -/
theorem initSubsetSum_add_last_ne_initSubsetSum {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℕ}
    (ha : IsPosSumDistinctSeq a) (S T : Finset (Fin (n - 1))) :
    initSubsetSum a S + a ⟨n - 1, by omega⟩ ≠ initSubsetSum a T := by
  classical
  intro heq
  let lastIdx : Fin n := ⟨n - 1, by omega⟩
  have hnotMem : ∀ U : Finset (Fin (n - 1)), lastIdx ∉ U.map (initIndexEmb n) := by
    intro U hU
    rcases Finset.mem_map.mp hU with ⟨j, _, hj⟩
    have hj_eq : j.1 = n - 1 := congr_arg Fin.val hj
    have hj_lt := j.2
    omega
  have hsum_eq :
      ∑ i ∈ insert lastIdx (S.map (initIndexEmb n)), a i = ∑ i ∈ T.map (initIndexEmb n), a i := by
    rw [Finset.sum_insert (hnotMem S), sum_map_initIndexEmb, sum_map_initIndexEmb, add_comm, heq]
  exact hnotMem T (ha.injective_sum hsum_eq ▸ Finset.mem_insert_self _ _)

/-- `initSubsetSumFinset a` has cardinality `2 ^ (n - 1)` when `ha : IsPosSumDistinctSeq a`. -/
@[simp]
theorem card_initSubsetSumFinset {n : ℕ} {a : Fin n → ℕ} (ha : IsPosSumDistinctSeq a) :
    #(initSubsetSumFinset a) = 2 ^ (n - 1) := by
  rw [initSubsetSumFinset_def, Finset.card_image_of_injective _ ha.injective_initSubsetSum,
    Finset.card_univ, Fintype.card_finset, Fintype.card_fin]

/-- Strictly increasing enumeration $0 = t_0 < t_1 < \cdots < t_{2^{n-1}-1} = T$ of the prefix
subset sums of `a`. -/
@[expose]
noncomputable def sortedInitSubsetSum {n : ℕ} {a : Fin n → ℕ}
    (ha : IsPosSumDistinctSeq a) : Fin (2 ^ (n - 1)) ↪o ℕ :=
  (initSubsetSumFinset a).orderEmbOfFin ha.card_initSubsetSumFinset

/-- Definitional equality for `IsPosSumDistinctSeq.sortedInitSubsetSum`. -/
theorem sortedInitSubsetSum_def {n : ℕ} {a : Fin n → ℕ} (ha : IsPosSumDistinctSeq a) :
    ha.sortedInitSubsetSum =
      (initSubsetSumFinset a).orderEmbOfFin ha.card_initSubsetSumFinset := rfl

/-- Strict monotonicity of `ha.sortedInitSubsetSum`. -/
theorem sortedInitSubsetSum_strictMono {n : ℕ} {a : Fin n → ℕ} (ha : IsPosSumDistinctSeq a) :
    StrictMono ha.sortedInitSubsetSum := ha.sortedInitSubsetSum.strictMono

/-- Monotonicity of `ha.sortedInitSubsetSum`. -/
theorem sortedInitSubsetSum_mono {n : ℕ} {a : Fin n → ℕ} (ha : IsPosSumDistinctSeq a) :
    Monotone ha.sortedInitSubsetSum := ha.sortedInitSubsetSum.monotone

/-- Injectivity of `ha.sortedInitSubsetSum`. -/
theorem sortedInitSubsetSum_injective {n : ℕ} {a : Fin n → ℕ} (ha : IsPosSumDistinctSeq a) :
    Function.Injective ha.sortedInitSubsetSum := ha.sortedInitSubsetSum.injective

/-- Every value `ha.sortedInitSubsetSum i` belongs to `initSubsetSumFinset a`. -/
theorem sortedInitSubsetSum_mem {n : ℕ} {a : Fin n → ℕ} (ha : IsPosSumDistinctSeq a)
    (i : Fin (2 ^ (n - 1))) : ha.sortedInitSubsetSum i ∈ initSubsetSumFinset a :=
  (initSubsetSumFinset a).orderEmbOfFin_mem ha.card_initSubsetSumFinset i

/-- Every value `ha.sortedInitSubsetSum i` is at most `initSum a`. -/
theorem sortedInitSubsetSum_le_initSum {n : ℕ} {a : Fin n → ℕ} (ha : IsPosSumDistinctSeq a)
    (i : Fin (2 ^ (n - 1))) : ha.sortedInitSubsetSum i ≤ initSum a :=
  le_initSum_of_mem_initSubsetSumFinset (ha.sortedInitSubsetSum_mem i)

/-- The initial prefix subset sum $t_0$ equals `0`. -/
@[simp]
theorem sortedInitSubsetSum_zero {n : ℕ} {a : Fin n → ℕ} (ha : IsPosSumDistinctSeq a) :
    ha.sortedInitSubsetSum 0 = 0 := by
  change ha.sortedInitSubsetSum ⟨0, Nat.two_pow_pos (n - 1)⟩ = 0
  rw [sortedInitSubsetSum_def,
    (initSubsetSumFinset a).orderEmbOfFin_zero ha.card_initSubsetSumFinset
      (Nat.two_pow_pos (n - 1))]
  exact le_antisymm
    (Finset.min'_le _ 0 (mem_initSubsetSumFinset_iff.mpr ⟨∅, initSubsetSum_empty a⟩))
    (Nat.zero_le _)

/-- The final prefix subset sum $t_{2^{n-1}-1}$ equals `initSum a`. -/
@[simp]
theorem sortedInitSubsetSum_last {n : ℕ} {a : Fin n → ℕ} (ha : IsPosSumDistinctSeq a) :
    ha.sortedInitSubsetSum
        ⟨2 ^ (n - 1) - 1, Nat.sub_lt (Nat.two_pow_pos (n - 1)) Nat.one_pos⟩ =
      initSum a := by
  rw [sortedInitSubsetSum_def,
    (initSubsetSumFinset a).orderEmbOfFin_last ha.card_initSubsetSumFinset
      (Nat.two_pow_pos (n - 1))]
  exact le_antisymm
    (Finset.max'_le _ _ _ fun _ ht ↦ le_initSum_of_mem_initSubsetSumFinset ht)
    (Finset.le_max' _ _ (mem_initSubsetSumFinset_iff.mpr ⟨Finset.univ, initSubsetSum_univ a⟩))

/-- The image of `Finset.univ` under `ha.sortedInitSubsetSum` is `initSubsetSumFinset a`. -/
@[simp]
theorem image_univ_sortedInitSubsetSum {n : ℕ} {a : Fin n → ℕ} (ha : IsPosSumDistinctSeq a) :
    Finset.univ.image ha.sortedInitSubsetSum = initSubsetSumFinset a :=
  (initSubsetSumFinset a).image_orderEmbOfFin_univ ha.card_initSubsetSumFinset

/-- Explicit bijection between sorted indices `Fin (2 ^ (n - 1))` and prefix subsets
`Finset (Fin (n - 1))` intertwining `ha.sortedInitSubsetSum` and `initSubsetSum a`. -/
@[expose]
noncomputable def sortedInitSubsetSumEquiv {n : ℕ} {a : Fin n → ℕ}
    (ha : IsPosSumDistinctSeq a) : Fin (2 ^ (n - 1)) ≃ Finset (Fin (n - 1)) :=
  ((initSubsetSumFinset a).orderIsoOfFin ha.card_initSubsetSumFinset).toEquiv.trans
    (Equiv.ofBijective
      (fun S ↦ (⟨initSubsetSum a S, initSubsetSum_mem_initSubsetSumFinset a S⟩ :
        ↥(initSubsetSumFinset a)))
      ⟨fun _ _ h ↦ ha.injective_initSubsetSum (Subtype.ext_iff.mp h),
        fun ⟨_, ht⟩ ↦ by
          rcases mem_initSubsetSumFinset_iff.mp ht with ⟨S, rfl⟩
          exact ⟨S, rfl⟩⟩).symm

/-- Evaluating `ha.sortedInitSubsetSum` at `ha.sortedInitSubsetSumEquiv.symm S` recovers
`initSubsetSum a S`. -/
@[simp, grind =]
theorem sortedInitSubsetSum_symm_initSubsetSum {n : ℕ} {a : Fin n → ℕ}
    (ha : IsPosSumDistinctSeq a) (S : Finset (Fin (n - 1))) :
    ha.sortedInitSubsetSum (ha.sortedInitSubsetSumEquiv.symm S) = initSubsetSum a S := by
  change ↑(((initSubsetSumFinset a).orderIsoOfFin ha.card_initSubsetSumFinset)
    (((initSubsetSumFinset a).orderIsoOfFin ha.card_initSubsetSumFinset).symm
      ⟨initSubsetSum a S, initSubsetSum_mem_initSubsetSumFinset a S⟩)) = initSubsetSum a S
  rw [OrderIso.apply_symm_apply]

/-- Evaluating `initSubsetSum a` at `ha.sortedInitSubsetSumEquiv i` yields
`ha.sortedInitSubsetSum i`. -/
@[simp, grind =]
theorem initSubsetSum_sortedInitSubsetSumEquiv {n : ℕ} {a : Fin n → ℕ}
    (ha : IsPosSumDistinctSeq a) (i : Fin (2 ^ (n - 1))) :
    initSubsetSum a (ha.sortedInitSubsetSumEquiv i) = ha.sortedInitSubsetSum i := by
  rw [← ha.sortedInitSubsetSum_symm_initSubsetSum (ha.sortedInitSubsetSumEquiv i),
    Equiv.symm_apply_apply]

/-- The initial sorted index `0` corresponds to the empty prefix subset `∅`. -/
@[simp]
theorem sortedInitSubsetSumEquiv_zero {n : ℕ} {a : Fin n → ℕ} (ha : IsPosSumDistinctSeq a) :
    ha.sortedInitSubsetSumEquiv 0 = ∅ := by
  apply ha.injective_initSubsetSum
  rw [ha.initSubsetSum_sortedInitSubsetSumEquiv, ha.sortedInitSubsetSum_zero, initSubsetSum_empty]

/-- The final sorted index `2 ^ (n - 1) - 1` corresponds to `Finset.univ`. -/
@[simp]
theorem sortedInitSubsetSumEquiv_last {n : ℕ} {a : Fin n → ℕ} (ha : IsPosSumDistinctSeq a) :
    ha.sortedInitSubsetSumEquiv
        ⟨2 ^ (n - 1) - 1, Nat.sub_lt (Nat.two_pow_pos (n - 1)) Nat.one_pos⟩ =
      Finset.univ := by
  apply ha.injective_initSubsetSum
  rw [ha.initSubsetSum_sortedInitSubsetSumEquiv, ha.sortedInitSubsetSum_last, initSubsetSum_univ]

/-- Reindexing any sum over `ha.sortedInitSubsetSum i` to a sum over `S : Finset (Fin (n - 1))`. -/
theorem sum_sortedInitSubsetSum_comp {M : Type*} [AddCommMonoid M] {n : ℕ} {a : Fin n → ℕ}
    (ha : IsPosSumDistinctSeq a) (g : ℕ → M) :
    ∑ i : Fin (2 ^ (n - 1)), g (ha.sortedInitSubsetSum i) =
      ∑ S : Finset (Fin (n - 1)), g (initSubsetSum a S) := by
  simpa only [ha.initSubsetSum_sortedInitSubsetSumEquiv] using
    Equiv.sum_comp ha.sortedInitSubsetSumEquiv (fun S ↦ g (initSubsetSum a S))

/-- Counting indices `i` where `p (ha.sortedInitSubsetSum i)` holds equals counting subsets `S`
where `p (initSubsetSum a S)` holds. -/
theorem card_filter_sortedInitSubsetSum {n : ℕ} {a : Fin n → ℕ}
    (ha : IsPosSumDistinctSeq a) (p : ℕ → Prop) [DecidablePred p] :
    #(Finset.univ.filter fun i : Fin (2 ^ (n - 1)) ↦ p (ha.sortedInitSubsetSum i)) =
      #(Finset.univ.filter fun S : Finset (Fin (n - 1)) ↦ p (initSubsetSum a S)) := by
  refine Finset.card_bij (fun i _ ↦ ha.sortedInitSubsetSumEquiv i) ?_
    (fun i₁ _hi₁ i₂ _hi₂ h ↦ ha.sortedInitSubsetSumEquiv.injective h) ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rwa [ha.initSubsetSum_sortedInitSubsetSumEquiv]
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    refine ⟨ha.sortedInitSubsetSumEquiv.symm S, ?_,
      ha.sortedInitSubsetSumEquiv.apply_symm_apply S⟩
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and,
      ha.sortedInitSubsetSum_symm_initSubsetSum] using hS

/-- Complement / reversal symmetry: pairing index `i` with `i.rev` sums to `initSum a`. -/
theorem sortedInitSubsetSum_add_rev {n : ℕ} {a : Fin n → ℕ} (ha : IsPosSumDistinctSeq a)
    (i : Fin (2 ^ (n - 1))) :
    ha.sortedInitSubsetSum i + ha.sortedInitSubsetSum i.rev = initSum a := by
  let f : Fin (2 ^ (n - 1)) → ℕ := fun j ↦ initSum a - ha.sortedInitSubsetSum j.rev
  have hf_mem : ∀ j, f j ∈ initSubsetSumFinset a := fun j ↦
    mem_initSubsetSumFinset_iff.mpr ⟨(ha.sortedInitSubsetSumEquiv j.rev)ᶜ, by
      rw [initSubsetSum_compl_eq_sub, ha.initSubsetSum_sortedInitSubsetSumEquiv]⟩
  have hf_mono : StrictMono f := by
    intro j₁ j₂ hj
    have hlt := ha.sortedInitSubsetSum_strictMono (Fin.rev_lt_rev.mpr hj)
    have hle := ha.sortedInitSubsetSum_le_initSum j₁.rev
    dsimp only [f]; omega
  have hi : f i = ha.sortedInitSubsetSum i :=
    congr_fun (Finset.orderEmbOfFin_unique ha.card_initSubsetSumFinset hf_mem hf_mono) i
  have hle := ha.sortedInitSubsetSum_le_initSum i.rev
  dsimp only [f] at hi; omega

/-- Reversing the sorted index corresponds to taking the complement subset in `Fin (n - 1)`. -/
@[simp]
theorem sortedInitSubsetSumEquiv_rev {n : ℕ} {a : Fin n → ℕ} (ha : IsPosSumDistinctSeq a)
    (i : Fin (2 ^ (n - 1))) :
    ha.sortedInitSubsetSumEquiv i.rev = (ha.sortedInitSubsetSumEquiv i)ᶜ := by
  apply ha.injective_initSubsetSum
  have hrev := ha.sortedInitSubsetSum_add_rev i
  have hcompl := initSubsetSum_compl a (ha.sortedInitSubsetSumEquiv i)
  rw [ha.initSubsetSum_sortedInitSubsetSumEquiv] at hcompl ⊢
  omega

/-- For `2 ≤ n`, no prefix subset sum equals half of `initSum a`. -/
theorem two_mul_initSubsetSum_ne_initSum {n : ℕ} (hn : 2 ≤ n) {a : Fin n → ℕ}
    (ha : IsPosSumDistinctSeq a) (S : Finset (Fin (n - 1))) :
    2 * initSubsetSum a S ≠ initSum a := by
  classical
  intro heq
  have hcompl := initSubsetSum_compl a S
  have hS_eq : S = Sᶜ := ha.injective_initSubsetSum (by omega)
  have hmem := Finset.ext_iff.mp hS_eq ⟨0, by omega⟩
  simp only [Finset.mem_compl] at hmem
  tauto

/-- For `2 ≤ n`, no sorted prefix subset sum `ha.sortedInitSubsetSum i` equals half of
`initSum a`. -/
theorem two_mul_sortedInitSubsetSum_ne_initSum {n : ℕ} (hn : 2 ≤ n) {a : Fin n → ℕ}
    (ha : IsPosSumDistinctSeq a) (i : Fin (2 ^ (n - 1))) :
    2 * ha.sortedInitSubsetSum i ≠ initSum a := by
  rw [← ha.initSubsetSum_sortedInitSubsetSumEquiv i]
  exact ha.two_mul_initSubsetSum_ne_initSum hn _

/-- For `2 ≤ n`, `2 * ha.sortedInitSubsetSum i < initSum a` holds iff `i.1 < 2 ^ (n - 2)`. -/
theorem two_mul_sortedInitSubsetSum_lt_initSum_iff {n : ℕ} (hn : 2 ≤ n) {a : Fin n → ℕ}
    (ha : IsPosSumDistinctSeq a) (i : Fin (2 ^ (n - 1))) :
    2 * ha.sortedInitSubsetSum i < initSum a ↔ i.1 < 2 ^ (n - 2) := by
  have hpow : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
    have hexp : n - 1 = (n - 2) + 1 := by omega
    rw [hexp, Nat.pow_succ, Nat.mul_comm]
  have hsym := ha.sortedInitSubsetSum_add_rev i
  have hne := ha.two_mul_sortedInitSubsetSum_ne_initSum hn i
  have hrev_val : (i.rev : ℕ) = 2 ^ (n - 1) - (i.1 + 1) := Fin.val_rev i
  refine ⟨fun hlt ↦ ?_, fun hi_lt ↦ ?_⟩
  · have hti_lt : ha.sortedInitSubsetSum i < ha.sortedInitSubsetSum i.rev := by omega
    have hi_val : i.1 < (i.rev : ℕ) :=
      lt_of_not_ge fun hge ↦ not_le_of_gt hti_lt (ha.sortedInitSubsetSum_mono hge)
    omega
  · have hi_rev : i < i.rev := by rw [Fin.lt_def, hrev_val]; omega
    have hti_lt := ha.sortedInitSubsetSum_strictMono hi_rev
    omega

/-! ### 4. Pigeonhole Gap Bound and Iterated Floor Inequality -/

/-- Zero-indexed additive form of the pigeonhole gap inequality: whenever
`i + a ⟨n - 1, _⟩ < 2 ^ (n - 1)`, advancing `a ⟨n - 1, _⟩` steps in `ha.sortedInitSubsetSum`
increases the prefix subset sum by at least `2 * a ⟨n - 1, _⟩`. -/
theorem sortedInitSubsetSum_add_two_mul_last_le {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℕ}
    (ha : IsPosSumDistinctSeq a) {i : ℕ}
    (hi : i + a ⟨n - 1, by omega⟩ < 2 ^ (n - 1)) :
    ha.sortedInitSubsetSum ⟨i, by omega⟩ + 2 * a ⟨n - 1, by omega⟩ ≤
      ha.sortedInitSubsetSum ⟨i + a ⟨n - 1, by omega⟩, hi⟩ := by
  set L : ℕ := a ⟨n - 1, by omega⟩
  have hL_pos : 0 < L := ha.pos ⟨n - 1, by omega⟩
  let g : Fin (L + 1) → Fin L := fun r ↦
    ⟨ha.sortedInitSubsetSum ⟨i + r.1, by omega⟩ % L, Nat.mod_lt _ hL_pos⟩
  have hcard : Fintype.card (Fin L) < Fintype.card (Fin (L + 1)) := by
    simp only [Fintype.card_fin]; omega
  obtain ⟨r₁, r₂, hr_ne, hmod_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt g hcard
  have hexists_lt :
      ∃ k l : Fin (L + 1), k < l ∧
        ha.sortedInitSubsetSum ⟨i + k.1, by omega⟩ % L =
          ha.sortedInitSubsetSum ⟨i + l.1, by omega⟩ % L := by
    rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
    · exact ⟨r₁, r₂, hlt, Fin.mk.inj hmod_eq⟩
    · exact False.elim (hr_ne rfl)
    · exact ⟨r₂, r₁, hgt, (Fin.mk.inj hmod_eq).symm⟩
  obtain ⟨k, l, hkl, hmod⟩ := hexists_lt
  have htk_lt_tl :
      ha.sortedInitSubsetSum ⟨i + k.1, by omega⟩ < ha.sortedInitSubsetSum ⟨i + l.1, by omega⟩ :=
    ha.sortedInitSubsetSum_strictMono (Fin.mk_lt_mk.mpr (by omega))
  set tk : ℕ := ha.sortedInitSubsetSum ⟨i + k.1, by omega⟩
  set tl : ℕ := ha.sortedInitSubsetSum ⟨i + l.1, by omega⟩
  have hdecompK : tk = L * (tk / L) + tk % L := (Nat.div_add_mod tk L).symm
  have hdecompL : tl = L * (tl / L) + tl % L := (Nat.div_add_mod tl L).symm
  have hdiv_lt : tk / L < tl / L := by
    by_contra hnot
    have hmul_le := Nat.mul_le_mul_left L (Nat.le_of_not_lt hnot)
    omega
  have htl_eq : tl = tk + L * (tl / L - tk / L) := by
    have hmul : L * (tk / L) + L * (tl / L - tk / L) = L * (tl / L) := by
      rw [← Nat.mul_add, Nat.add_sub_of_le (Nat.le_of_lt hdiv_lt)]
    omega
  have hm_ne_one : tl / L - tk / L ≠ 1 := by
    intro hm1
    have hstep : tk + L = tl := by rw [htl_eq, hm1, Nat.mul_one]
    dsimp only [tk, tl, L] at hstep
    rw [← ha.initSubsetSum_sortedInitSubsetSumEquiv ⟨i + k.1, by omega⟩,
      ← ha.initSubsetSum_sortedInitSubsetSumEquiv ⟨i + l.1, by omega⟩] at hstep
    exact ha.initSubsetSum_add_last_ne_initSubsetSum hn _ _ hstep
  have htwo_le : 2 * a ⟨n - 1, by omega⟩ ≤ L * (tl / L - tk / L) := by
    change 2 * L ≤ L * (tl / L - tk / L)
    rw [Nat.mul_comm 2 L]
    exact Nat.mul_le_mul_left L (by omega)
  have hmono_low : ha.sortedInitSubsetSum ⟨i, by omega⟩ ≤ tk :=
    ha.sortedInitSubsetSum_mono (Fin.mk_le_mk.mpr (by omega))
  have hmono_high : tl ≤ ha.sortedInitSubsetSum ⟨i + a ⟨n - 1, by omega⟩, hi⟩ :=
    ha.sortedInitSubsetSum_mono (Fin.mk_le_mk.mpr (by omega))
  omega

/-- Zero-indexed subtractive form of the pigeonhole gap inequality. -/
theorem two_mul_last_le_sortedInitSubsetSum_sub {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℕ}
    (ha : IsPosSumDistinctSeq a) {i : ℕ}
    (hi : i + a ⟨n - 1, by omega⟩ < 2 ^ (n - 1)) :
    2 * a ⟨n - 1, by omega⟩ ≤
      ha.sortedInitSubsetSum ⟨i + a ⟨n - 1, by omega⟩, hi⟩ -
        ha.sortedInitSubsetSum ⟨i, by omega⟩ := by
  have h := ha.sortedInitSubsetSum_add_two_mul_last_le hn hi; omega

/-- One-indexed subtractive form of the pigeonhole gap inequality: for `1 ≤ i` and
`i + a ⟨n - 1, _⟩ ≤ 2 ^ (n - 1)`, the difference between the `(i + a_n)`-th and `i`-th prefix
subset sums is at least `2 * a ⟨n - 1, _⟩`. -/
theorem two_mul_last_le_sortedInitSubsetSum_sub_one_indexed {n : ℕ} (hn : 1 ≤ n)
    {a : Fin n → ℕ} (ha : IsPosSumDistinctSeq a) {i : ℕ} (hi₁ : 1 ≤ i)
    (hi₂ : i + a ⟨n - 1, by omega⟩ ≤ 2 ^ (n - 1)) :
    2 * a ⟨n - 1, by omega⟩ ≤
      ha.sortedInitSubsetSum ⟨i + a ⟨n - 1, by omega⟩ - 1, by omega⟩ -
        ha.sortedInitSubsetSum ⟨i - 1, by omega⟩ := by
  have hstep := ha.two_mul_last_le_sortedInitSubsetSum_sub hn (i := i - 1) (by omega)
  have hidx :
      (⟨(i - 1) + a ⟨n - 1, by omega⟩, by omega⟩ : Fin (2 ^ (n - 1))) =
        ⟨i + a ⟨n - 1, by omega⟩ - 1, by omega⟩ := Fin.ext (by simp only; omega)
  rwa [hidx] at hstep

/-- Iterating the pigeonhole gap step `k` times increases `ha.sortedInitSubsetSum` by at least
`2 * a ⟨n - 1, _⟩ * k`. -/
theorem sortedInitSubsetSum_add_two_mul_last_mul_le {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℕ}
    (ha : IsPosSumDistinctSeq a) {j k : ℕ}
    (hk : j + k * a ⟨n - 1, by omega⟩ < 2 ^ (n - 1)) :
    ha.sortedInitSubsetSum ⟨j, by omega⟩ + 2 * a ⟨n - 1, by omega⟩ * k ≤
      ha.sortedInitSubsetSum ⟨j + k * a ⟨n - 1, by omega⟩, hk⟩ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : j + (k + 1) * a ⟨n - 1, by omega⟩ =
        (j + k * a ⟨n - 1, by omega⟩) + a ⟨n - 1, by omega⟩ := by rw [Nat.succ_mul, Nat.add_assoc]
    have hih := ih (by omega)
    have hstep :=
      ha.sortedInitSubsetSum_add_two_mul_last_le hn (i := j + k * a ⟨n - 1, by omega⟩) (by omega)
    have hidx :
        (⟨(j + k * a ⟨n - 1, by omega⟩) + a ⟨n - 1, by omega⟩, by omega⟩ : Fin (2 ^ (n - 1))) =
          ⟨j + (k + 1) * a ⟨n - 1, by omega⟩, hk⟩ := Fin.ext hsplit.symm
    rw [hidx] at hstep
    rw [Nat.mul_succ]
    omega

/-- Additive iterated floor bound between any ordered pair `j ≤ i` in `Fin (2 ^ (n - 1))`. -/
theorem sortedInitSubsetSum_add_two_mul_last_mul_div_le {n : ℕ} (hn : 1 ≤ n)
    {a : Fin n → ℕ} (ha : IsPosSumDistinctSeq a) {j i : Fin (2 ^ (n - 1))} (hji : j ≤ i) :
    ha.sortedInitSubsetSum j +
        2 * a ⟨n - 1, by omega⟩ * ((i.1 - j.1) / a ⟨n - 1, by omega⟩) ≤
      ha.sortedInitSubsetSum i := by
  let L : ℕ := a ⟨n - 1, by omega⟩
  let k : ℕ := (i.1 - j.1) / L
  have hk_mul_le : k * L ≤ i.1 - j.1 := Nat.div_mul_le_self (i.1 - j.1) L
  have hji_val : j.1 ≤ i.1 := hji
  have hk_bound : j.1 + k * L ≤ i.1 := by omega
  have hk_lt : j.1 + k * L < 2 ^ (n - 1) := lt_of_le_of_lt hk_bound i.2
  exact le_trans
    (ha.sortedInitSubsetSum_add_two_mul_last_mul_le hn (j := j.1) (k := k) hk_lt)
    (ha.sortedInitSubsetSum_mono (Fin.mk_le_mk.mpr hk_bound))

/-- Subtractive iterated floor bound between any ordered pair `j ≤ i` in `Fin (2 ^ (n - 1))`:
`2 * a_n * ((i - j) / a_n) ≤ t_i - t_j`. -/
theorem two_mul_last_mul_div_le_sortedInitSubsetSum_sub {n : ℕ} (hn : 1 ≤ n)
    {a : Fin n → ℕ} (ha : IsPosSumDistinctSeq a) {j i : Fin (2 ^ (n - 1))} (hji : j ≤ i) :
    2 * a ⟨n - 1, by omega⟩ * ((i.1 - j.1) / a ⟨n - 1, by omega⟩) ≤
      ha.sortedInitSubsetSum i - ha.sortedInitSubsetSum j := by
  have h := ha.sortedInitSubsetSum_add_two_mul_last_mul_div_le hn hji; omega

/-! ### 5. Extension Construction and Non-Vacuity Benchmarks -/

/-- Appending an integer `c` strictly exceeding the total sum `∑ i, b i` of a
`IsPosSumDistinctSeq` tuple `b` yields a `IsPosSumDistinctSeq` tuple `Fin.snoc b c`. -/
theorem snoc_of_gt_sum {m : ℕ} {b : Fin m → ℕ} (hb : IsPosSumDistinctSeq b) {c : ℕ}
    (hc : (∑ i : Fin m, b i) < c) :
    IsPosSumDistinctSeq (Fin.snoc b c) := by
  classical
  have hc_pos : 0 < c := Nat.zero_lt_of_lt hc
  have hle_sum : ∀ i : Fin m, b i ≤ ∑ k : Fin m, b k := fun i ↦
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    refine Fin.lastCases (fun hij ↦ absurd hij (not_lt_of_ge (Fin.le_last j))) (fun i' ↦ ?_) i
    refine Fin.lastCases (fun hij ↦ ?_) (fun j' hij' ↦ ?_) j
    · rw [Fin.snoc_castSucc, Fin.snoc_last]
      exact lt_of_le_of_lt (hle_sum i') hc
    · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact hb.strictMono (Fin.castSucc_lt_castSucc_iff.mp hij')
  · intro i
    refine Fin.lastCases (by simpa only [Fin.snoc_last] using hc_pos)
      (fun i' ↦ by simpa only [Fin.snoc_castSucc] using hb.pos i') i
  · intro S T hST
    dsimp only at hST
    let proj : Finset (Fin (m + 1)) → Finset (Fin m) := fun U ↦
      Finset.univ.filter fun i : Fin m ↦ i.castSucc ∈ U
    have hsplit : ∀ U : Finset (Fin (m + 1)),
        ∑ k ∈ U, Fin.snoc b c k =
          (if Fin.last m ∈ U then c else 0) + ∑ i ∈ proj U, b i := by
      intro U
      have hmap : (proj U).map Fin.castSuccEmb = U.erase (Fin.last m) := by
        ext k
        simp only [proj, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.castSuccEmb_apply, Finset.mem_erase]
        refine ⟨fun ⟨i, hiU, hik⟩ ↦ hik ▸ ⟨Fin.castSucc_ne_last i, hiU⟩, fun ⟨hk_ne, hkU⟩ ↦ ?_⟩
        revert hk_ne hkU
        refine Fin.lastCases (fun hk_ne _hlast ↦ False.elim (hk_ne rfl))
          (fun i _hne hiU ↦ ⟨i, hiU, rfl⟩) k
      have hsum_erase : ∑ k ∈ U.erase (Fin.last m), Fin.snoc b c k = ∑ i ∈ proj U, b i := by
        rw [← hmap, Finset.sum_map]
        simp only [Fin.castSuccEmb_apply, Fin.snoc_castSucc]
      split_ifs with hlast
      · rw [← Finset.add_sum_erase U (Fin.snoc b c) hlast, Fin.snoc_last, hsum_erase]
      · rw [Nat.zero_add, ← hsum_erase, Finset.erase_eq_of_notMem hlast]
    have hbound : ∀ U : Finset (Fin (m + 1)), ∑ i ∈ proj U, b i < c := fun U ↦
      lt_of_le_of_lt (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _) hc
    have hS_sum := hsplit S
    have hT_sum := hsplit T
    have hS_lt := hbound S
    have hT_lt := hbound T
    have hlast_iff : Fin.last m ∈ S ↔ Fin.last m ∈ T := by
      by_cases hS : Fin.last m ∈ S <;> by_cases hT : Fin.last m ∈ T
      · simp [hS, hT]
      · exfalso; simp only [hS, hT, ↓reduceIte, Nat.zero_add] at hS_sum hT_sum; omega
      · exfalso; simp only [hS, hT, ↓reduceIte, Nat.zero_add] at hS_sum hT_sum; omega
      · simp [hS, hT]
    have hproj_sum : ∑ i ∈ proj S, b i = ∑ i ∈ proj T, b i := by
      by_cases hS : Fin.last m ∈ S
      · have hT : Fin.last m ∈ T := hlast_iff.mp hS
        simp only [hS, hT, ↓reduceIte] at hS_sum hT_sum; omega
      · have hT : Fin.last m ∉ T := fun hT ↦ hS (hlast_iff.mpr hT)
        simp only [hS, hT, ↓reduceIte, Nat.zero_add] at hS_sum hT_sum; omega
    have hproj_eq : proj S = proj T := hb.injective_sum hproj_sum
    ext k
    refine Fin.lastCases hlast_iff (fun i ↦ ?_) k
    simpa only [proj, Finset.mem_filter, Finset.mem_univ, true_and] using
      Finset.ext_iff.mp hproj_eq i

end IsPosSumDistinctSeq

/-- Powers-of-two sequence $a_i = 2^i$ on `Fin n`. -/
@[expose]
def twoPowSeq (n : ℕ) : Fin n → ℕ := fun i ↦ 2 ^ i.1

/-- Definitional equality for `twoPowSeq`. -/
theorem twoPowSeq_def (n : ℕ) : twoPowSeq n = fun i ↦ 2 ^ i.1 := rfl

/-- Evaluation of `twoPowSeq n` at `i : Fin n`. -/
@[simp, grind =]
theorem twoPowSeq_apply (n : ℕ) (i : Fin n) : twoPowSeq n i = 2 ^ i.1 := rfl

/-- Geometric sum identity $\sum_{i=0}^{n-1} 2^i = 2^n - 1$ for `twoPowSeq`. -/
theorem sum_twoPowSeq (n : ℕ) : ∑ i : Fin n, twoPowSeq n i = 2 ^ n - 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hcast : (∑ i : Fin n, twoPowSeq (n + 1) i.castSucc) = ∑ i : Fin n, twoPowSeq n i := rfl
    have hlast : twoPowSeq (n + 1) (Fin.last n) = 2 ^ n := rfl
    have hpos : 1 ≤ 2 ^ n := Nat.two_pow_pos n
    rw [hcast, ih, hlast, Nat.pow_succ]; omega

/-- The powers-of-two sequence `twoPowSeq n` has distinct subset sums for every `n : ℕ`. -/
theorem isPosSumDistinctSeq_twoPowSeq (n : ℕ) : IsPosSumDistinctSeq (twoPowSeq n) := by
  induction n with
  | zero => exact isPosSumDistinctSeq_fin_zero _
  | succ n ih =>
    have hsnoc : twoPowSeq (n + 1) = Fin.snoc (twoPowSeq n) (2 ^ n) := by
      ext i; refine Fin.lastCases (by simp [twoPowSeq]) (fun j ↦ by simp [twoPowSeq]) i
    rw [hsnoc]
    refine ih.snoc_of_gt_sum ?_
    rw [sum_twoPowSeq]
    have hpos : 1 ≤ 2 ^ n := Nat.two_pow_pos n
    omega

/-- Shifted powers-of-two sequence $(1, 2, \ldots, 2^{n-2}, 2^n)$ on `Fin n` whose largest entry
exceeds $2^{n-1}$. -/
@[expose]
def shiftedTwoPowSeq (n : ℕ) : Fin n → ℕ :=
  fun i ↦ if i.1 + 1 < n then 2 ^ i.1 else 2 ^ n

/-- Definitional equality for `shiftedTwoPowSeq`. -/
theorem shiftedTwoPowSeq_def (n : ℕ) :
    shiftedTwoPowSeq n = fun i ↦ if i.1 + 1 < n then 2 ^ i.1 else 2 ^ n := rfl

/-- Evaluation of `shiftedTwoPowSeq n` at `i : Fin n`. -/
@[simp, grind =]
theorem shiftedTwoPowSeq_apply (n : ℕ) (i : Fin n) :
    shiftedTwoPowSeq n i = if i.1 + 1 < n then 2 ^ i.1 else 2 ^ n := rfl

/-- For `1 ≤ n`, `shiftedTwoPowSeq n` satisfies `IsPosSumDistinctSeq`. -/
theorem isPosSumDistinctSeq_shiftedTwoPowSeq {n : ℕ} (hn : 1 ≤ n) :
    IsPosSumDistinctSeq (shiftedTwoPowSeq n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hsnoc : shiftedTwoPowSeq (m + 1) = Fin.snoc (twoPowSeq m) (2 ^ (m + 1)) := by
    ext i
    refine Fin.lastCases (by simp [shiftedTwoPowSeq]) (fun j ↦ ?_) i
    have hj : j.1 + 1 < m + 1 := Nat.add_lt_add_right j.2 1
    simp [shiftedTwoPowSeq, twoPowSeq, hj]
  rw [hsnoc]
  refine (isPosSumDistinctSeq_twoPowSeq m).snoc_of_gt_sum ?_
  rw [sum_twoPowSeq, Nat.pow_succ]
  have hpos : 1 ≤ 2 ^ m := Nat.two_pow_pos m
  omega

private lemma isPosSumDistinctSeq_of_card_image {n : ℕ} {a : Fin n → ℕ}
    (hmono : StrictMono a) (hpos : ∀ i, 0 < a i)
    (hcard : #(Finset.univ.image fun S : Finset (Fin n) ↦ ∑ i ∈ S, a i) = 2 ^ n) :
    IsPosSumDistinctSeq a := by
  refine ⟨hmono, hpos, fun S T hST ↦ ?_⟩
  have hcard_eq :
      #(Finset.univ.image fun U : Finset (Fin n) ↦ ∑ i ∈ U, a i) =
        #(Finset.univ : Finset (Finset (Fin n))) := by
    rw [hcard, Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
  exact Finset.injOn_of_card_image_eq hcard_eq (Finset.mem_univ S) (Finset.mem_univ T) hST

/-- Concrete `n = 1` witness `![1]` for `IsPosSumDistinctSeq`. -/
theorem isPosSumDistinctSeq_singleton_one : IsPosSumDistinctSeq ![1] :=
  isPosSumDistinctSeq_of_card_image (by decide) (by decide) (by decide)

/-- Concrete `n = 2` witness `![1, 2]` for `IsPosSumDistinctSeq`. -/
theorem isPosSumDistinctSeq_one_two : IsPosSumDistinctSeq ![1, 2] :=
  isPosSumDistinctSeq_of_card_image (by decide) (by decide) (by decide)

/-- Concrete `n = 3` witness `![2, 3, 4]` for `IsPosSumDistinctSeq`. -/
theorem isPosSumDistinctSeq_two_three_four : IsPosSumDistinctSeq ![2, 3, 4] :=
  isPosSumDistinctSeq_of_card_image (by decide) (by decide) (by decide)

/-- The Conway–Guy `n = 5` sum-distinct sequence `(6, 9, 11, 12, 13)`. -/
@[expose]
def conwayGuyFive : Fin 5 → ℕ := ![6, 9, 11, 12, 13]

/-- Definitional equality for `conwayGuyFive`. -/
theorem conwayGuyFive_def : conwayGuyFive = ![6, 9, 11, 12, 13] := rfl

/-- The Conway–Guy sequence `![6, 9, 11, 12, 13]` satisfies `IsPosSumDistinctSeq`. -/
theorem isPosSumDistinctSeq_conwayGuyFive : IsPosSumDistinctSeq conwayGuyFive :=
  isPosSumDistinctSeq_of_card_image (by decide) (by decide) (by decide)

/-- Non-vacuity witness: on `conwayGuyFive`, `0 + conwayGuyFive 4 < 2 ^ (5 - 1)` (`13 < 16`),
so the pigeonhole gap hypothesis `i + a_n < 2 ^ (n - 1)` holds for `i = 0, 1, 2`. -/
theorem zero_add_conwayGuyFive_last_lt :
    0 + conwayGuyFive ⟨4, by omega⟩ < 2 ^ (5 - 1) := by decide

/-- Sharpness witness on `conwayGuyFive`: at `i = 1`, the gap `t_{14} - t_1 = 32 - 6 = 26`
achieves equality `2 * conwayGuyFive 4` in the pigeonhole gap bound. -/
theorem conwayGuyFive_gap_equality_at_one :
    isPosSumDistinctSeq_conwayGuyFive.sortedInitSubsetSum
        ⟨1 + conwayGuyFive ⟨4, by omega⟩, by decide⟩ -
      isPosSumDistinctSeq_conwayGuyFive.sortedInitSubsetSum ⟨1, by omega⟩ =
        2 * conwayGuyFive ⟨4, by omega⟩ := by
  have h01 : (0 : Fin (2 ^ (5 - 1))) < ⟨1, by omega⟩ := by decide
  have hge6 : ∀ S : Finset (Fin 4), initSubsetSum conwayGuyFive S ≠ 0 →
      6 ≤ initSubsetSum conwayGuyFive S := by decide
  have h6_mem : 6 ∈ initSubsetSumFinset conwayGuyFive :=
    mem_initSubsetSumFinset_iff.mpr ⟨{0}, by decide⟩
  have hinitSum : initSum conwayGuyFive = 38 := by decide
  have hrev_idx :
      (⟨1, by omega⟩ : Fin (2 ^ (5 - 1))).rev =
        ⟨1 + conwayGuyFive ⟨4, by omega⟩, by decide⟩ := by decide
  have htwo_last : 2 * conwayGuyFive ⟨4, by omega⟩ = 26 := by decide
  let ha := isPosSumDistinctSeq_conwayGuyFive
  have ht1_pos : 0 < ha.sortedInitSubsetSum ⟨1, by omega⟩ := by
    have hlt := ha.sortedInitSubsetSum_strictMono h01
    rwa [ha.sortedInitSubsetSum_zero] at hlt
  have ht1_ge6 : 6 ≤ ha.sortedInitSubsetSum ⟨1, by omega⟩ := by
    rw [← ha.initSubsetSum_sortedInitSubsetSumEquiv ⟨1, by omega⟩]
    refine hge6 _ ?_
    rw [ha.initSubsetSum_sortedInitSubsetSumEquiv ⟨1, by omega⟩]
    omega
  obtain ⟨k, hk⟩ := Finset.mem_image.mp (ha.image_univ_sortedInitSubsetSum.symm ▸ h6_mem)
  have hk_ne_zero : k ≠ 0 := by
    intro hk0; subst hk0; have h0 := ha.sortedInitSubsetSum_zero; omega
  have hk_ge_one : (⟨1, by omega⟩ : Fin (2 ^ (5 - 1))) ≤ k :=
    Fin.mk_le_mk.mpr (Nat.pos_of_ne_zero fun hk0 ↦ hk_ne_zero (Fin.ext hk0))
  have ht1_le6 : ha.sortedInitSubsetSum ⟨1, by omega⟩ ≤ 6 :=
    hk.2 ▸ ha.sortedInitSubsetSum_mono hk_ge_one
  have ht1_eq : ha.sortedInitSubsetSum ⟨1, by omega⟩ = 6 := by omega
  have hrev := ha.sortedInitSubsetSum_add_rev ⟨1, by omega⟩
  rw [hrev_idx, ht1_eq, hinitSum] at hrev
  omega

end Papers.arxiv_2610_32580
