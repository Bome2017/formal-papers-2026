module

/- Source paper attribution (adapted work):
   Adapted from: Zichao Dong, Minghui Ouyang, and Lan Wei, "Sharp bounds on k-wise
   generalizations of oddtowns and eventowns", arXiv:2606.11139 (2026-06-09),
   https://arxiv.org/abs/2606.11139. Copyright (c) 2026 Zichao Dong, Minghui Ouyang,
   and Lan Wei, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted
   from the source preprint; no endorsement by the original authors is implied.
-/

public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Papers.arxiv_2606_11139.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.QuotientGroup
import TauCeti.InformationTheory.Coding.EuclideanDual

/-!
# Classical Oddtown, Eventown, and All-Ones-Town Theorems

This module formalizes the classical binary set-family bounds and constructions used as the
level-`0` base cases in Dong, Ouyang, and Wei
(`odd_even_town.tex`):

1. **Binary indicator vectors (`indicatorZMod2`)**: embedding `Finset U` into the
   $\mathbb{F}_2$-word space `U → ZMod 2` with dot products computing intersection parities.
2. **Classical Oddtown Theorem (`card_le_of_isOddtown`, `townMax_one_zero`)**:
   Berlekamp's linear-independence bound `ℱ.card ≤ Fintype.card U` and `f_{(1, 0)}(n) = n`.
3. **Classical Eventown Theorem (`Papers.arxiv_2606_11139.card_le_two_pow_half_of_isEventown`,
   `evenPairFamily`, `townMax_zero_eq_two_pow_half`)**: Berlekamp--Graver
   self-orthogonal code bound via `Submodule.IsSelfOrthogonal.two_mul_finrank_le_card` and
   sharpness `f_{(0, ..., 0)}(n) = 2 ^ (n / 2)` for `k ≥ 2`.
4. **All-Ones-Town Theorem (`Papers.arxiv_2606_11139.card_le_two_pow_pred_half_of_isAllOnesTown`,
   `allOnesFamily`, `townMax_one_eq_two_pow_pred_half`)**: shifted self-orthogonal
   code bound `f_{(1, ..., 1)}(n) = 2 ^ ((n - 1) / 2)` for `k ≥ 2` and `n ≥ 1`.
5. **Exact `k = 1` characterizations (`evenSubsetsFin`, `oddSubsetsFin`,
   `townMax_fin_one_zero`, `townMax_fin_one_one`)**: for `k = 1` and `n ≥ 1`,
   `f_{(0)}(n) = f_{(1)}(n) = 2 ^ (n - 1)`.

## Main declarations

- `indicatorZMod2`, `indicatorZMod2_def`, `indicatorZMod2_apply`,
  `indicatorZMod2_injective`, `dotProduct_indicatorZMod2`,
  `Papers.arxiv_2606_11139.dotProduct_indicatorZMod2_self`.
- `card_le_of_isOddtown`, `IsAlphaTown.card_le_of_one_zero`,
  `Papers.arxiv_2606_11139.townMax_le_of_one_zero`, `Papers.arxiv_2606_11139.townMax_one_zero`.
- `card_le_two_pow_half_of_isEventown`, `evenPairFamily`,
  `evenPairFamily_def`, `mem_evenPairFamily`, `card_evenPairFamily`,
  `isAlphaTown_zero_evenPairFamily`, `townMax_zero_eq_two_pow_half`.
- `card_le_two_pow_pred_half_of_isAllOnesTown`, `allOnesFamily`,
  `allOnesFamily_def`, `allOnesFamily_zero`, `allOnesFamily_of_pos`,
  `card_allOnesFamily`, `isAlphaTown_one_allOnesFamily`,
  `Papers.arxiv_2606_11139.townMax_one_eq_two_pow_pred_half`.
- `evenSubsetsFin`, `evenSubsetsFin_def`, `mem_evenSubsetsFin`,
  `oddSubsetsFin`, `oddSubsetsFin_def`, `mem_oddSubsetsFin`,
  `Papers.arxiv_2606_11139.card_evenSubsetsFin`, `Papers.arxiv_2606_11139.card_oddSubsetsFin`,
  `isAlphaTown_zero_evenSubsetsFin`, `isAlphaTown_one_oddSubsetsFin`,
  `Papers.arxiv_2606_11139.townMax_fin_one_zero`, `Papers.arxiv_2606_11139.townMax_fin_one_one`.
- Sharpness witnesses: `Papers.arxiv_2606_11139.townMax_one_fin_two_zero`,
  `townMax_fin_one_zero_three`, `townMax_fin_two_zero_three`.

## Source correspondence

From `odd_even_town.tex`:

- Introduction (`lines 138, 164–167`): `card_le_of_isOddtown`, `townMax_one_zero`,
  `card_le_two_pow_half_of_isEventown`, `townMax_zero_eq_two_pow_half`.
- Level-`0` cases of Main Theorem (`\label{thm:main}`, `lines 234–244, 276`):
  `townMax_zero_eq_two_pow_half`, `card_le_two_pow_pred_half_of_isAllOnesTown`,
  `Papers.arxiv_2606_11139.townMax_one_eq_two_pow_pred_half`.
- All-ones family construction (`line 470`, `\mathcal{F}_1(m)`):
  `allOnesFamily`, `card_allOnesFamily`, `isAlphaTown_one_allOnesFamily`.
-/

@[expose] public section

namespace Papers.arxiv_2606_11139

/-! ### Private Helpers -/

private lemma isAlphaTown_card_singleton {U : Type*} [DecidableEq U] {k : ℕ}
    {α : Fin k → ZMod 2} {ℱ : Finset (Finset U)} (hℱ : IsAlphaTown α ℱ)
    (hk : 1 ≤ k) {A : Finset U} (hA : A ∈ ℱ) :
    (A.card : ZMod 2) = α ⟨0, hk⟩ := by
  have hs := hℱ ⟨0, hk⟩ {A} (Finset.singleton_nonempty A)
    (Finset.singleton_subset_iff.mpr hA) (Finset.card_singleton A)
  simpa using hs

private lemma isAlphaTown_pairwise_inter {U : Type*} [DecidableEq U] {k : ℕ}
    {α : Fin k → ZMod 2} {ℱ : Finset (Finset U)} (hℱ : IsAlphaTown α ℱ)
    (hk : 2 ≤ k) :
    (ℱ : Set (Finset U)).Pairwise fun A B ↦ ((A ∩ B).card : ZMod 2) = α ⟨1, hk⟩ := by
  intro A hA B hB hne
  have hs : ({A, B} : Finset (Finset U)).Nonempty := Finset.insert_nonempty A {B}
  have hsub : ({A, B} : Finset (Finset U)) ⊆ ℱ := by
    intro X hX
    simp only [Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with rfl | rfl <;> assumption
  have hcard : ({A, B} : Finset (Finset U)).card = (⟨1, hk⟩ : Fin k).1 + 1 :=
    Finset.card_pair hne
  have hinf := hℱ ⟨1, hk⟩ {A, B} hs hsub hcard
  have hinf_eq : ({A, B} : Finset (Finset U)).inf' hs id = A ∩ B := by
    rw [Finset.inf'_insert (Finset.singleton_nonempty B), Finset.inf'_singleton]
    rfl
  rwa [hinf_eq] at hinf

private lemma exists_subset_image_eq {α β : Type*} [DecidableEq β] (f : α → β)
    {s : Finset α} {t : Finset β} (ht : t ⊆ s.image f) :
    ∃ u ⊆ s, u.image f = t := by
  classical
  refine ⟨s.filter (fun a ↦ f a ∈ t), Finset.filter_subset _ _, ?_⟩
  ext b
  simp only [Finset.mem_image, Finset.mem_filter]
  refine ⟨fun ⟨a, ⟨_, hfa⟩, heq⟩ ↦ heq ▸ hfa, fun hb ↦ ?_⟩
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (ht hb)
  exact ⟨a, ⟨ha, hb⟩, rfl⟩

/-! ### Binary Indicator Vectors and Dot Products -/

section IndicatorZMod2

/-- Binary indicator vector of `A : Finset U` in `U → ZMod 2`. -/
def indicatorZMod2 {U : Type*} [DecidableEq U] (A : Finset U) : U → ZMod 2 :=
  fun x ↦ if x ∈ A then 1 else 0

/-- Definitional unfolding of `Finset.indicatorZMod2`. -/
theorem indicatorZMod2_def {U : Type*} [DecidableEq U] (A : Finset U) :
    indicatorZMod2 A = fun x ↦ if x ∈ A then 1 else 0 := rfl

/-- Coordinate evaluation of `Finset.indicatorZMod2`. -/
@[simp, grind =]
theorem indicatorZMod2_apply {U : Type*} [DecidableEq U] (A : Finset U) (x : U) :
    indicatorZMod2 A x = if x ∈ A then 1 else 0 := rfl

/-- `Finset.indicatorZMod2` is injective on `Finset U`. -/
theorem indicatorZMod2_injective {U : Type*} [DecidableEq U] :
    Function.Injective (indicatorZMod2 (U := U)) := by
  intro A B h
  ext x
  have hx := congr_fun h x
  simp only [indicatorZMod2_apply] at hx
  by_cases hA : x ∈ A <;> by_cases hB : x ∈ B
  · exact iff_of_true hA hB
  · simp [hA, hB] at hx
  · simp [hA, hB] at hx
  · exact iff_of_false hA hB

/-- The dot product of two binary indicator vectors over `ZMod 2` equals the intersection
cardinality modulo `2`. -/
theorem dotProduct_indicatorZMod2 {U : Type*} [Fintype U] [DecidableEq U] (A B : Finset U) :
    indicatorZMod2 A ⬝ᵥ indicatorZMod2 B = ((A ∩ B).card : ZMod 2) := by
  have hfilter : A ∩ B = Finset.univ.filter (fun x ↦ x ∈ A ∧ x ∈ B) := by
    ext x; simp
  rw [hfilter, Finset.card_filter, Nat.cast_sum, dotProduct]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hA : x ∈ A <;> by_cases hB : x ∈ B <;> simp [hA, hB]

/-- The self dot product of a binary indicator vector over `ZMod 2` equals the set cardinality
modulo `2`. -/
theorem dotProduct_indicatorZMod2_self {U : Type*} [Fintype U] [DecidableEq U] (A : Finset U) :
    indicatorZMod2 A ⬝ᵥ indicatorZMod2 A = (A.card : ZMod 2) := by
  rw [dotProduct_indicatorZMod2, Finset.inter_self]

end IndicatorZMod2

/-! ### Classical Oddtown Theorem -/

section Oddtown

/-- Classical Oddtown Theorem (Berlekamp 1969): if every member of `ℱ : Finset (Finset U)` has
odd cardinality and any two distinct members have even intersection, then
`ℱ.card ≤ Fintype.card U`. -/
theorem card_le_of_isOddtown {U : Type*} [Fintype U] [DecidableEq U] {ℱ : Finset (Finset U)}
    (hodd : ∀ A ∈ ℱ, (A.card : ZMod 2) = 1)
    (heven : (ℱ : Set (Finset U)).Pairwise fun A B ↦ ((A ∩ B).card : ZMod 2) = 0) :
    ℱ.card ≤ Fintype.card U := by
  let v : ℱ → U → ZMod 2 := fun A ↦ indicatorZMod2 A.1
  have hlin : LinearIndependent (ZMod 2) v := by
    refine TauCeti.linearIndependent_of_dotProduct_diagonal (w := v) (c := fun _ ↦ (1 : ZMod 2))
      (fun _ _ _ h ↦ by simpa using h) ?_ ?_
    · intro A
      dsimp only [v]
      rw [dotProduct_indicatorZMod2_self]
      exact hodd A.1 A.2
    · intro A B hne
      dsimp only [v]
      rw [dotProduct_indicatorZMod2]
      exact heven A.2 B.2 (Subtype.coe_ne_coe.mpr hne)
  calc
    ℱ.card = Fintype.card ℱ := (Fintype.card_coe ℱ).symm
    _ ≤ Module.finrank (ZMod 2) (U → ZMod 2) := hlin.fintype_card_le_finrank
    _ = Fintype.card U := Module.finrank_fintype_fun_eq_card (ZMod 2)

/-- Oddtown upper bound for any `α`-town with `k ≥ 2`, `α 0 = 1`, and `α 1 = 0`. -/
theorem IsAlphaTown.card_le_of_one_zero {U : Type*} [Fintype U] [DecidableEq U] {k : ℕ}
    {α : Fin k → ZMod 2} {ℱ : Finset (Finset U)} (hk : 2 ≤ k)
    (h0 : α ⟨0, by omega⟩ = 1) (h1 : α ⟨1, by omega⟩ = 0) (hℱ : IsAlphaTown α ℱ) :
    ℱ.card ≤ Fintype.card U := by
  refine card_le_of_isOddtown ?_ ?_
  · intro A hA
    rw [isAlphaTown_card_singleton hℱ (by omega) hA, h0]
  · intro A hA B hB hne
    rw [isAlphaTown_pairwise_inter hℱ hk hA hB hne, h1]

/-- Any `α`-town parameters with `k ≥ 2`, `α 0 = 1`, and `α 1 = 0` satisfy `townMax α n ≤ n`. -/
theorem townMax_le_of_one_zero {k : ℕ} {α : Fin k → ZMod 2} (hk : 2 ≤ k)
    (h0 : α ⟨0, by omega⟩ = 1) (h1 : α ⟨1, by omega⟩ = 0) (n : ℕ) :
    townMax α n ≤ n := by
  rw [townMax_le_iff]
  intro ℱ hℱ
  simpa using hℱ.card_le_of_one_zero hk h0 h1

/-- Classical Oddtown extremal formula: `townMax ![1, 0] n = n` for every `n : ℕ`. -/
theorem townMax_one_zero (n : ℕ) : townMax (![1, 0] : Fin 2 → ZMod 2) n = n := by
  refine le_antisymm (townMax_le_of_one_zero (by omega) rfl rfl n) ?_
  let ℱ : Finset (Finset (Fin n)) := Finset.univ.image (fun x : Fin n ↦ ({x} : Finset (Fin n)))
  have hcard : ℱ.card = n := by
    rw [Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ,
      Fintype.card_fin]
  have htown : IsAlphaTown (![1, 0] : Fin 2 → ZMod 2) ℱ := by
    rw [isAlphaTown_iff]
    intro i s hs hsSub hscard
    fin_cases i
    · obtain ⟨A, rfl⟩ := Finset.card_eq_one.mp hscard
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (hsSub (Finset.mem_singleton_self A))
      simp
    · obtain ⟨A, B, hne, rfl⟩ := Finset.card_eq_two.mp hscard
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (hsSub (Finset.mem_insert_self A {B}))
      obtain ⟨y, _, rfl⟩ :=
        Finset.mem_image.mp (hsSub (Finset.mem_insert_of_mem (Finset.mem_singleton_self B)))
      have hxy : x ≠ y := fun h ↦ hne (congrArg _ h)
      have hinf : ({({x} : Finset (Fin n)), {y}} : Finset (Finset (Fin n))).inf' hs id =
          {x} ∩ {y} := by
        rw [Finset.inf'_insert (Finset.singleton_nonempty ({y} : Finset (Fin n))),
          Finset.inf'_singleton]
        rfl
      rw [hinf, Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_singleton.mpr hxy)]
      simp
  simpa [hcard] using htown.card_le_townMax

end Oddtown

/-! ### Classical Eventown Theorem -/

section Eventown

/-- The canonical eventown family on `Fin n`: all unions of the disjoint pairs
`{2 * i, 2 * i + 1}` for `i < n / 2`. -/
def evenPairFamily (n : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Fin (n / 2))).powerset.image
    (fun I ↦ I.biUnion fun i ↦ {⟨2 * i.1, by omega⟩, ⟨2 * i.1 + 1, by omega⟩})

/-- Definitional unfolding of `Finset.evenPairFamily`. -/
theorem evenPairFamily_def (n : ℕ) :
    evenPairFamily n = (Finset.univ : Finset (Fin (n / 2))).powerset.image
      (fun I ↦ I.biUnion fun i ↦ {⟨2 * i.1, by omega⟩, ⟨2 * i.1 + 1, by omega⟩}) := rfl

/-- Membership characterization of `Finset.evenPairFamily`. -/
theorem mem_evenPairFamily (n : ℕ) (A : Finset (Fin n)) :
    A ∈ evenPairFamily n ↔ ∃ I : Finset (Fin (n / 2)),
      I.biUnion (fun i ↦ {⟨2 * i.1, by omega⟩, ⟨2 * i.1 + 1, by omega⟩}) = A := by
  simp [evenPairFamily]

private def pairSubset (n : ℕ) (I : Finset (Fin (n / 2))) : Finset (Fin n) :=
  I.biUnion (fun i ↦ {⟨2 * i.1, by omega⟩, ⟨2 * i.1 + 1, by omega⟩})

private lemma evenPairFamily_eq_image (n : ℕ) :
    evenPairFamily n = (Finset.univ : Finset (Fin (n / 2))).powerset.image (pairSubset n) :=
  rfl

private lemma mem_pairSubset_even {n : ℕ} (I : Finset (Fin (n / 2))) (i : Fin (n / 2)) :
    (⟨2 * i.1, by omega⟩ : Fin n) ∈ pairSubset n I ↔ i ∈ I := by
  simp only [pairSubset, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨j, hj, h⟩ ↦ ?_, fun hi ↦ ⟨i, hi, Or.inl rfl⟩⟩
  rcases h with h | h
  · have hij : i = j := Fin.ext (by
      have := congrArg Fin.val h
      dsimp only at this
      omega)
    exact hij ▸ hj
  · exfalso
    have := congrArg Fin.val h
    dsimp only at this
    omega

private lemma pairSubset_injective (n : ℕ) : Function.Injective (pairSubset n) := by
  intro I J h
  ext i
  rw [← mem_pairSubset_even I i, ← mem_pairSubset_even J i, h]

private lemma pairSubset_inter (n : ℕ) (I J : Finset (Fin (n / 2))) :
    pairSubset n I ∩ pairSubset n J = pairSubset n (I ∩ J) := by
  ext x
  simp only [pairSubset, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨⟨i, hi, hix⟩, ⟨j, hj, hjx⟩⟩
    have hij : i = j := Fin.ext (by
      rcases hix with rfl | rfl <;> rcases hjx with h | h <;>
        have := congrArg Fin.val h <;> dsimp only at this <;> omega)
    exact ⟨i, ⟨hi, hij ▸ hj⟩, hix⟩
  · rintro ⟨i, ⟨hi, hj⟩, hix⟩
    exact ⟨⟨i, hi, hix⟩, ⟨i, hj, hix⟩⟩

private lemma card_pairSubset (n : ℕ) (I : Finset (Fin (n / 2))) :
    (pairSubset n I).card = 2 * I.card := by
  rw [pairSubset, Finset.card_biUnion]
  · calc
      ∑ i ∈ I, ({⟨2 * i.1, by omega⟩, ⟨2 * i.1 + 1, by omega⟩} : Finset (Fin n)).card
        = ∑ _i ∈ I, 2 := Finset.sum_congr rfl fun i _ ↦ Finset.card_pair (by
          intro h
          have := congrArg Fin.val h
          dsimp only at this
          omega)
      _ = 2 * I.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  · intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hix hjx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hix hjx
    apply hij
    apply Fin.ext
    rcases hix with rfl | rfl <;> rcases hjx with h | h <;>
      have := congrArg Fin.val h <;> dsimp only at this <;> omega

/-- Classical Eventown Theorem (Berlekamp 1969, Graver 1975): if every member of `ℱ` has even
cardinality and any two distinct members have even intersection, then
`ℱ.card ≤ 2 ^ (Fintype.card U / 2)`. -/
theorem card_le_two_pow_half_of_isEventown {U : Type*} [Fintype U] [DecidableEq U]
    {ℱ : Finset (Finset U)}
    (hevenSelf : ∀ A ∈ ℱ, (A.card : ZMod 2) = 0)
    (hevenPair : (ℱ : Set (Finset U)).Pairwise fun A B ↦ ((A ∩ B).card : ZMod 2) = 0) :
    ℱ.card ≤ 2 ^ (Fintype.card U / 2) := by
  classical
  let S : Set (U → ZMod 2) := indicatorZMod2 '' (ℱ : Set (Finset U))
  let C : Submodule (ZMod 2) (U → ZMod 2) := Submodule.span (ZMod 2) S
  have hself : C.IsSelfOrthogonal := by
    rw [Submodule.isSelfOrthogonal_iff_le, Submodule.span_le]
    rintro x ⟨A, hA, rfl⟩
    dsimp only [C]
    rw [SetLike.mem_coe, Submodule.mem_euclideanDual_span]
    rintro y ⟨B, hB, rfl⟩
    rcases eq_or_ne A B with rfl | hne
    · rw [dotProduct_indicatorZMod2_self]
      exact hevenSelf A hA
    · rw [dotProduct_indicatorZMod2]
      exact hevenPair hB hA hne.symm
  have hdim : 2 * Module.finrank (ZMod 2) C ≤ Fintype.card U := by
    simpa using hself.two_mul_finrank_le_card
  have hinj : Function.Injective (fun A : ℱ ↦
      (⟨indicatorZMod2 A.1, Submodule.subset_span ⟨A.1, A.2, rfl⟩⟩ : C)) := by
    intro A B h
    exact Subtype.ext (indicatorZMod2_injective (congrArg Subtype.val h))
  calc
    ℱ.card = Fintype.card ℱ := (Fintype.card_coe ℱ).symm
    _ ≤ Fintype.card C := Fintype.card_le_of_injective _ hinj
    _ = Nat.card C := Fintype.card_eq_nat_card
    _ = Nat.card (ZMod 2) ^ Module.finrank (ZMod 2) C := Module.natCard_eq_pow_finrank
    _ = 2 ^ Module.finrank (ZMod 2) C := by rw [Nat.card_zmod]
    _ ≤ 2 ^ (Fintype.card U / 2) := Nat.pow_le_pow_right (by omega) (by omega)

/-- Cardinality of `Finset.evenPairFamily`: `(evenPairFamily n).card = 2 ^ (n / 2)`. -/
theorem card_evenPairFamily (n : ℕ) : (evenPairFamily n).card = 2 ^ (n / 2) := by
  rw [evenPairFamily_eq_image, Finset.card_image_of_injective _ (pairSubset_injective n),
    Finset.card_powerset, Finset.card_univ, Fintype.card_fin]

private lemma inf'_evenPairFamily {n : ℕ} {s : Finset (Finset (Fin n))} (hs : s.Nonempty)
    (hsSub : s ⊆ evenPairFamily n) :
    ∃ I : Finset (Fin (n / 2)), s.inf' hs id = pairSubset n I := by
  rw [evenPairFamily_eq_image] at hsSub
  induction hs using Finset.Nonempty.cons_induction with
  | singleton A =>
    obtain ⟨I, _, hIA⟩ := Finset.mem_image.mp (hsSub (Finset.mem_singleton_self A))
    exact ⟨I, by simp [hIA]⟩
  | cons A t hat ht ih =>
    have hA : A ∈ (Finset.univ : Finset (Fin (n / 2))).powerset.image (pairSubset n) :=
      hsSub (Finset.mem_cons_self A t)
    have htSub : t ⊆ (Finset.univ : Finset (Fin (n / 2))).powerset.image (pairSubset n) :=
      fun B hB ↦ hsSub (Finset.mem_cons_of_mem hB)
    obtain ⟨I, _, hIA⟩ := Finset.mem_image.mp hA
    obtain ⟨J, hJ⟩ := ih htSub
    refine ⟨I ∩ J, ?_⟩
    rw [Finset.inf'_cons ht, id_eq, hJ, ← hIA, pairSubset_inter]

/-- `evenPairFamily n` is an all-zero `α`-town of any length `k : ℕ`. -/
theorem isAlphaTown_zero_evenPairFamily (k n : ℕ) :
    IsAlphaTown (0 : Fin k → ZMod 2) (evenPairFamily n) := by
  rw [isAlphaTown_iff]
  intro i s hs hsSub _
  obtain ⟨I, hI⟩ := inf'_evenPairFamily hs hsSub
  rw [hI, card_pairSubset, Nat.cast_mul, ZMod.natCast_eq_zero_iff_even.mpr even_two, zero_mul]
  rfl

/-- Exact Eventown extremal formula: for `k ≥ 2` and any `n : ℕ`,
`townMax (0 : Fin k → ZMod 2) n = 2 ^ (n / 2)`. -/
theorem townMax_zero_eq_two_pow_half {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    townMax (0 : Fin k → ZMod 2) n = 2 ^ (n / 2) := by
  refine le_antisymm ?_ ?_
  · rw [townMax_le_iff]
    intro ℱ hℱ
    have hevenSelf : ∀ A ∈ ℱ, (A.card : ZMod 2) = 0 := fun A hA ↦
      isAlphaTown_card_singleton hℱ (by omega) hA
    have hevenPair : (ℱ : Set (Finset (Fin n))).Pairwise fun A B ↦
        ((A ∩ B).card : ZMod 2) = 0 :=
      isAlphaTown_pairwise_inter hℱ hk
    simpa using card_le_two_pow_half_of_isEventown hevenSelf hevenPair
  · simpa [card_evenPairFamily] using (isAlphaTown_zero_evenPairFamily k n).card_le_townMax

end Eventown

/-! ### All-Ones-Town Theorem -/

section AllOnesTown

/-- All-Ones-Town upper bound: if `1 ≤ Fintype.card U`, every member of `ℱ` has odd
cardinality, and any two distinct members have odd intersection, then
`ℱ.card ≤ 2 ^ ((Fintype.card U - 1) / 2)`. -/
theorem card_le_two_pow_pred_half_of_isAllOnesTown {U : Type*} [Fintype U] [DecidableEq U]
    {ℱ : Finset (Finset U)} (hU : 1 ≤ Fintype.card U)
    (hoddSelf : ∀ A ∈ ℱ, (A.card : ZMod 2) = 1)
    (hoddPair : (ℱ : Set (Finset U)).Pairwise fun A B ↦ ((A ∩ B).card : ZMod 2) = 1) :
    ℱ.card ≤ 2 ^ ((Fintype.card U - 1) / 2) := by
  classical
  rcases ℱ.eq_empty_or_nonempty with rfl | ⟨A₀, hA₀⟩
  · simp
  let v₀ : U → ZMod 2 := indicatorZMod2 A₀
  have hv₀_dot (A : Finset U) (hA : A ∈ ℱ) : indicatorZMod2 A ⬝ᵥ v₀ = 1 := by
    rcases eq_or_ne A A₀ with rfl | hne
    · rw [dotProduct_indicatorZMod2_self]
      exact hoddSelf A hA
    · rw [dotProduct_indicatorZMod2]
      exact hoddPair hA hA₀ hne
  have hv₀_self : v₀ ⬝ᵥ v₀ = 1 := hv₀_dot A₀ hA₀
  have hv₀_ne : v₀ ≠ 0 := fun h ↦ by
    have : v₀ ⬝ᵥ v₀ = 0 := by rw [h, zero_dotProduct]
    rw [hv₀_self] at this
    exact one_ne_zero this
  let S : Set (U → ZMod 2) := (fun A ↦ indicatorZMod2 A - v₀) '' (ℱ : Set (Finset U))
  let C : Submodule (ZMod 2) (U → ZMod 2) := Submodule.span (ZMod 2) S
  have hgen_dual (A B : Finset U) (hA : A ∈ ℱ) (hB : B ∈ ℱ) :
      (indicatorZMod2 A - v₀) ⬝ᵥ (indicatorZMod2 B - v₀) = 0 := by
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub]
    have hAB : indicatorZMod2 A ⬝ᵥ indicatorZMod2 B = 1 := by
      rcases eq_or_ne A B with rfl | hne
      · rw [dotProduct_indicatorZMod2_self]; exact hoddSelf A hA
      · rw [dotProduct_indicatorZMod2]; exact hoddPair hA hB hne
    have hBv₀ : v₀ ⬝ᵥ indicatorZMod2 B = 1 := by
      rw [dotProduct_comm]
      exact hv₀_dot B hB
    rw [hAB, hv₀_dot A hA, hBv₀, hv₀_self]
    decide
  have hC_dual : C ≤ C.euclideanDual := by
    rw [Submodule.span_le]
    rintro x ⟨A, hA, rfl⟩
    dsimp only [C]
    rw [SetLike.mem_coe, Submodule.mem_euclideanDual_span]
    rintro y ⟨B, hB, rfl⟩
    exact hgen_dual B A hB hA
  have hv₀_dual : v₀ ∈ C.euclideanDual := by
    dsimp only [C]
    rw [Submodule.mem_euclideanDual_span]
    rintro x ⟨A, hA, rfl⟩
    rw [sub_dotProduct, hv₀_dot A hA, hv₀_self, sub_self]
  have hsup_dual : C ⊔ (ZMod 2 ∙ v₀) ≤ C.euclideanDual :=
    sup_le hC_dual (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv₀_dual))
  have hv₀_not_mem : v₀ ∉ C := fun hvC ↦ by
    have h0 : v₀ ⬝ᵥ v₀ = 0 := Submodule.mem_euclideanDual.mp hv₀_dual v₀ hvC
    rw [hv₀_self] at h0
    exact one_ne_zero h0
  have hdisj : C ⊓ (ZMod 2 ∙ v₀) = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hxC, hxV⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxV
    by_cases hc : c = 0
    · simp [hc]
    · exfalso
      apply hv₀_not_mem
      have hsmul : c⁻¹ • (c • v₀) ∈ C := C.smul_mem c⁻¹ hxC
      simpa [hc] using hsmul
  have hfinrank_sup : Module.finrank (ZMod 2) ↥(C ⊔ (ZMod 2 ∙ v₀)) =
      Module.finrank (ZMod 2) C + 1 := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq C (ZMod 2 ∙ v₀)
    rw [hdisj, finrank_bot, add_zero, finrank_span_singleton hv₀_ne] at hsum
    exact hsum
  have hdim_dual : Module.finrank (ZMod 2) C + 1 ≤
      Module.finrank (ZMod 2) C.euclideanDual := by
    rw [← hfinrank_sup]
    exact Submodule.finrank_mono hsup_dual
  have hdim_tot : 2 * Module.finrank (ZMod 2) C + 1 ≤ Fintype.card U := by
    have hadd := Submodule.finrank_add_finrank_euclideanDual C
    omega
  have hdim_half : Module.finrank (ZMod 2) C ≤ (Fintype.card U - 1) / 2 := by
    rw [← Nat.sub_add_cancel hU] at hdim_tot
    have hle : 2 * Module.finrank (ZMod 2) C ≤ Fintype.card U - 1 :=
      Nat.le_of_add_le_add_right hdim_tot
    omega
  have hinj : Function.Injective (fun A : ℱ ↦
      (⟨indicatorZMod2 A.1 - v₀, Submodule.subset_span ⟨A.1, A.2, rfl⟩⟩ : C)) := by
    intro A B h
    have hsub : indicatorZMod2 A.1 - v₀ = indicatorZMod2 B.1 - v₀ := congrArg Subtype.val h
    exact Subtype.ext (indicatorZMod2_injective (sub_left_inj.mp hsub))
  calc
    ℱ.card = Fintype.card ℱ := (Fintype.card_coe ℱ).symm
    _ ≤ Fintype.card C := Fintype.card_le_of_injective _ hinj
    _ = Nat.card C := Fintype.card_eq_nat_card
    _ = Nat.card (ZMod 2) ^ Module.finrank (ZMod 2) C := Module.natCard_eq_pow_finrank
    _ = 2 ^ Module.finrank (ZMod 2) C := by rw [Nat.card_zmod]
    _ ≤ 2 ^ ((Fintype.card U - 1) / 2) := Nat.pow_le_pow_right (by omega) hdim_half

/-- The canonical all-ones-town family on `Fin n`: for `1 ≤ n`, obtained by inserting `n - 1`
into every member of `evenPairFamily (n - 1)`; empty for `n = 0`. -/
def allOnesFamily (n : ℕ) : Finset (Finset (Fin n)) :=
  if hn : 1 ≤ n then
    (evenPairFamily (n - 1)).image
      (fun A ↦ insert ⟨n - 1, by omega⟩ (A.map (Fin.castLEEmb (Nat.sub_le n 1))))
  else ∅

/-- Definitional unfolding of `Finset.allOnesFamily`. -/
theorem allOnesFamily_def (n : ℕ) :
    allOnesFamily n = if hn : 1 ≤ n then
      (evenPairFamily (n - 1)).image
        (fun A ↦ insert ⟨n - 1, by omega⟩ (A.map (Fin.castLEEmb (Nat.sub_le n 1))))
    else ∅ := rfl

/-- On `Fin 0`, `Finset.allOnesFamily 0 = ∅`. -/
@[simp]
theorem allOnesFamily_zero : allOnesFamily 0 = ∅ := by
  simp [allOnesFamily]

/-- Characterization of `Finset.allOnesFamily n` when `1 ≤ n`. -/
theorem allOnesFamily_of_pos {n : ℕ} (hn : 1 ≤ n) :
    allOnesFamily n = (evenPairFamily (n - 1)).image
      (fun A ↦ insert ⟨n - 1, by omega⟩ (A.map (Fin.castLEEmb (Nat.sub_le n 1)))) := by
  simp only [allOnesFamily, hn, ↓reduceDIte]

private def allOnesInsert {n : ℕ} (hn : 1 ≤ n) (A : Finset (Fin (n - 1))) : Finset (Fin n) :=
  insert ⟨n - 1, by omega⟩ (A.map (Fin.castLEEmb (Nat.sub_le n 1)))

private lemma allOnesFamily_eq_image {n : ℕ} (hn : 1 ≤ n) :
    allOnesFamily n = (evenPairFamily (n - 1)).image (allOnesInsert hn) := by
  rw [allOnesFamily_of_pos hn]
  rfl

private lemma last_not_mem_map {n : ℕ} (hn : 1 ≤ n) (A : Finset (Fin (n - 1))) :
    (⟨n - 1, by omega⟩ : Fin n) ∉ A.map (Fin.castLEEmb (Nat.sub_le n 1)) := by
  simp only [Finset.mem_map, Fin.castLEEmb_apply, not_exists, not_and]
  intro x _ hx
  have hval : x.1 = n - 1 := by simpa using congrArg Fin.val hx
  exact absurd hval (Nat.ne_of_lt x.2)

private lemma allOnesInsert_injective {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (allOnesInsert hn) := by
  intro A B h
  have herase := congrArg (fun S ↦ Finset.erase S ⟨n - 1, by omega⟩) h
  simp only [allOnesInsert, Finset.erase_insert (last_not_mem_map hn A),
    Finset.erase_insert (last_not_mem_map hn B)] at herase
  exact Finset.map_injective (Fin.castLEEmb (Nat.sub_le n 1)) herase

private lemma allOnesInsert_inf' {n : ℕ} (hn : 1 ≤ n) {t : Finset (Finset (Fin (n - 1)))}
    (ht : t.Nonempty) :
    (t.image (allOnesInsert hn)).inf' (ht.image _) id = allOnesInsert hn (t.inf' ht id) := by
  ext x
  simp only [Finset.mem_inf', Finset.mem_image, id_eq, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, allOnesInsert, Finset.mem_insert, Finset.mem_map,
    Fin.castLEEmb_apply]
  constructor
  · intro hx
    by_cases hlast : x = ⟨n - 1, by omega⟩
    · exact Or.inl hlast
    · right
      have hval : x.1 ≠ n - 1 := fun hv ↦ hlast (Fin.ext hv)
      have hx2 := x.2
      have hxlt : x.1 < n - 1 := by
        obtain ⟨A₀, hA₀⟩ := ht
        rcases hx A₀ hA₀ with rfl | ⟨y, _, hyx⟩
        · exact absurd rfl hlast
        · have hy : y.1 = x.1 := by simpa using congrArg Fin.val hyx
          have hy2 := y.2
          omega
      refine ⟨⟨x.1, hxlt⟩, fun A hA ↦ ?_, Fin.ext rfl⟩
      rcases hx A hA with h | ⟨y, hyA, hyx⟩
      · exact absurd h hlast
      · have hy : y.1 = x.1 := by simpa using congrArg Fin.val hyx
        exact (Fin.ext hy : y = ⟨x.1, hxlt⟩) ▸ hyA
  · rintro (rfl | ⟨y, hy, rfl⟩) A hA
    · exact Or.inl rfl
    · exact Or.inr ⟨y, hy A hA, rfl⟩

/-- Cardinality of `Finset.allOnesFamily`: for `1 ≤ n`,
`(allOnesFamily n).card = 2 ^ ((n - 1) / 2)`. -/
theorem card_allOnesFamily {n : ℕ} (hn : 1 ≤ n) :
    (allOnesFamily n).card = 2 ^ ((n - 1) / 2) := by
  rw [allOnesFamily_eq_image hn, Finset.card_image_of_injective _ (allOnesInsert_injective hn),
    card_evenPairFamily]

/-- For `1 ≤ n`, `allOnesFamily n` is an all-ones `α`-town of any length `k : ℕ`. -/
theorem isAlphaTown_one_allOnesFamily (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    IsAlphaTown (fun _ : Fin k ↦ (1 : ZMod 2)) (allOnesFamily n) := by
  rw [isAlphaTown_iff]
  intro i s hs hsSub hscard
  have hsSub' : s ⊆ (evenPairFamily (n - 1)).image (allOnesInsert hn) := by
    simpa [allOnesFamily_eq_image hn] using hsSub
  obtain ⟨t, htSub, rfl⟩ := exists_subset_image_eq (allOnesInsert hn) hsSub'
  have ht : t.Nonempty := by
    rcases Finset.image_nonempty.mp hs with ht
    exact ht
  have htcard : t.card = i.1 + 1 := by
    rwa [Finset.card_image_of_injective _ (allOnesInsert_injective hn)] at hscard
  rw [allOnesInsert_inf' hn ht]
  dsimp only [allOnesInsert]
  rw [Finset.card_insert_of_notMem (last_not_mem_map hn (t.inf' ht id)), Finset.card_map]
  have heven := isAlphaTown_zero_evenPairFamily k (n - 1) i t ht htSub htcard
  simp only [Pi.zero_apply] at heven
  rw [Nat.cast_add, heven, Nat.cast_one, zero_add]

/-- Exact All-Ones-Town extremal formula: for `k ≥ 2` and `n ≥ 1`,
`townMax (fun _ : Fin k ↦ (1 : ZMod 2)) n = 2 ^ ((n - 1) / 2)`. -/
theorem townMax_one_eq_two_pow_pred_half {k : ℕ} (hk : 2 ≤ k) {n : ℕ} (hn : 1 ≤ n) :
    townMax (fun _ : Fin k ↦ (1 : ZMod 2)) n = 2 ^ ((n - 1) / 2) := by
  refine le_antisymm ?_ ?_
  · rw [townMax_le_iff]
    intro ℱ hℱ
    have hoddSelf : ∀ A ∈ ℱ, (A.card : ZMod 2) = 1 := fun A hA ↦
      isAlphaTown_card_singleton hℱ (by omega) hA
    have hoddPair : (ℱ : Set (Finset (Fin n))).Pairwise fun A B ↦
        ((A ∩ B).card : ZMod 2) = 1 :=
      isAlphaTown_pairwise_inter hℱ hk
    simpa using card_le_two_pow_pred_half_of_isAllOnesTown (by simpa using hn) hoddSelf hoddPair
  · simpa [card_allOnesFamily hn] using (isAlphaTown_one_allOnesFamily k hn).card_le_townMax

end AllOnesTown

/-! ### Exact `k = 1` Characterizations -/

section FinOne

/-- The family of all even-cardinality subsets of `Fin n`. -/
def evenSubsetsFin (n : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Fin n)).powerset.filter fun A ↦ Even A.card

/-- Definitional unfolding of `Finset.evenSubsetsFin`. -/
theorem evenSubsetsFin_def (n : ℕ) :
    evenSubsetsFin n = (Finset.univ : Finset (Fin n)).powerset.filter fun A ↦ Even A.card := rfl

/-- Membership characterization of `Finset.evenSubsetsFin`. -/
@[simp, grind =]
theorem mem_evenSubsetsFin (n : ℕ) (A : Finset (Fin n)) :
    A ∈ evenSubsetsFin n ↔ Even A.card := by
  simp [evenSubsetsFin]

/-- The family of all odd-cardinality subsets of `Fin n`. -/
def oddSubsetsFin (n : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Fin n)).powerset.filter fun A ↦ Odd A.card

/-- Definitional unfolding of `Finset.oddSubsetsFin`. -/
theorem oddSubsetsFin_def (n : ℕ) :
    oddSubsetsFin n = (Finset.univ : Finset (Fin n)).powerset.filter fun A ↦ Odd A.card := rfl

/-- Membership characterization of `Finset.oddSubsetsFin`. -/
@[simp, grind =]
theorem mem_oddSubsetsFin (n : ℕ) (A : Finset (Fin n)) :
    A ∈ oddSubsetsFin n ↔ Odd A.card := by
  simp [oddSubsetsFin]

private def toggleCoord {n : ℕ} (x₀ : Fin n) (A : Finset (Fin n)) : Finset (Fin n) :=
  if x₀ ∈ A then A.erase x₀ else insert x₀ A

private lemma toggleCoord_involutive {n : ℕ} (x₀ : Fin n) (A : Finset (Fin n)) :
    toggleCoord x₀ (toggleCoord x₀ A) = A := by
  by_cases hx : x₀ ∈ A
  · simp [toggleCoord, hx]
  · simp [toggleCoord, hx]

private lemma card_toggleCoord {n : ℕ} (x₀ : Fin n) (A : Finset (Fin n)) :
    (Even (toggleCoord x₀ A).card ↔ Odd A.card) ∧
      (Odd (toggleCoord x₀ A).card ↔ Even A.card) := by
  have parity_flip {m k : ℕ} (h : m + 1 = k) : (Even m ↔ Odd k) ∧ (Odd m ↔ Even k) := by
    have he : Even m ↔ ¬ Even k := by rw [← h, Nat.even_add_one, not_not]
    have ho : Odd m ↔ ¬ Odd k := by simp only [← Nat.not_even_iff_odd, he, not_not]
    exact ⟨he.trans Nat.not_even_iff_odd, ho.trans Nat.not_odd_iff_even⟩
  by_cases hx : x₀ ∈ A
  · exact parity_flip (by
      simp only [toggleCoord, hx, ↓reduceIte]
      exact Finset.card_erase_add_one hx)
  · have h := parity_flip (by
        simp only [toggleCoord, hx, ↓reduceIte, Finset.card_insert_of_notMem hx] :
        A.card + 1 = (toggleCoord x₀ A).card)
    exact ⟨h.2.symm, h.1.symm⟩

private lemma card_evenSubsetsFin_eq_card_oddSubsetsFin {n : ℕ} (hn : 1 ≤ n) :
    (evenSubsetsFin n).card = (oddSubsetsFin n).card := by
  let x₀ : Fin n := ⟨0, hn⟩
  refine Finset.card_bij (fun A _ ↦ toggleCoord x₀ A) ?_ ?_ ?_
  · intro A hA
    rw [mem_evenSubsetsFin] at hA
    rw [mem_oddSubsetsFin]
    exact (card_toggleCoord x₀ A).2.mpr hA
  · intro A _ B _ hAB
    have h := congrArg (toggleCoord x₀) hAB
    simpa [toggleCoord_involutive] using h
  · intro B hB
    rw [mem_oddSubsetsFin] at hB
    refine ⟨toggleCoord x₀ B, ?_, toggleCoord_involutive x₀ B⟩
    rw [mem_evenSubsetsFin]
    exact (card_toggleCoord x₀ B).1.mpr hB

private lemma card_evenSubsetsFin_add_card_oddSubsetsFin (n : ℕ) :
    (evenSubsetsFin n).card + (oddSubsetsFin n).card = 2 ^ n := by
  have hdisj : Disjoint (evenSubsetsFin n) (oddSubsetsFin n) := by
    rw [Finset.disjoint_left]
    intro A hE hO
    rw [mem_evenSubsetsFin] at hE
    rw [mem_oddSubsetsFin] at hO
    exact Nat.not_odd_iff_even.mpr hE hO
  have hunion : evenSubsetsFin n ∪ oddSubsetsFin n = (Finset.univ : Finset (Fin n)).powerset := by
    ext A
    simp only [Finset.mem_union, mem_evenSubsetsFin, mem_oddSubsetsFin, Finset.mem_powerset,
      Finset.subset_univ, iff_true]
    exact Nat.even_or_odd A.card
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_powerset, Finset.card_univ,
    Fintype.card_fin]

/-- For `1 ≤ n`, there are `2 ^ (n - 1)` even-cardinality subsets of `Fin n`. -/
theorem card_evenSubsetsFin {n : ℕ} (hn : 1 ≤ n) : (evenSubsetsFin n).card = 2 ^ (n - 1) := by
  have h1 := card_evenSubsetsFin_eq_card_oddSubsetsFin hn
  have h2 := card_evenSubsetsFin_add_card_oddSubsetsFin n
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn]
    rw [pow_succ']
  omega

/-- For `1 ≤ n`, there are `2 ^ (n - 1)` odd-cardinality subsets of `Fin n`. -/
theorem card_oddSubsetsFin {n : ℕ} (hn : 1 ≤ n) : (oddSubsetsFin n).card = 2 ^ (n - 1) := by
  rw [← card_evenSubsetsFin_eq_card_oddSubsetsFin hn, card_evenSubsetsFin hn]

/-- `evenSubsetsFin n` is a `(0 : Fin 1 → ZMod 2)`-town. -/
theorem isAlphaTown_zero_evenSubsetsFin (n : ℕ) :
    IsAlphaTown (0 : Fin 1 → ZMod 2) (evenSubsetsFin n) := by
  rw [isAlphaTown_iff]
  intro i s _ hsSub hscard
  have hi : i = 0 := Fin.ext (by omega)
  subst hi
  obtain ⟨A, rfl⟩ := Finset.card_eq_one.mp hscard
  have hA : Even A.card := (mem_evenSubsetsFin n A).mp (hsSub (Finset.mem_singleton_self A))
  simpa [ZMod.natCast_eq_zero_iff_even] using hA

/-- `oddSubsetsFin n` is a `(fun _ : Fin 1 ↦ 1)`-town. -/
theorem isAlphaTown_one_oddSubsetsFin (n : ℕ) :
    IsAlphaTown (fun _ : Fin 1 ↦ 1) (oddSubsetsFin n) := by
  rw [isAlphaTown_iff]
  intro i s _ hsSub hscard
  have hi : i = 0 := Fin.ext (by omega)
  subst hi
  obtain ⟨A, rfl⟩ := Finset.card_eq_one.mp hscard
  have hA : Odd A.card := (mem_oddSubsetsFin n A).mp (hsSub (Finset.mem_singleton_self A))
  simpa [ZMod.natCast_eq_one_iff_odd] using hA

/-- For `1 ≤ n`, `townMax (0 : Fin 1 → ZMod 2) n = 2 ^ (n - 1)`. -/
theorem townMax_fin_one_zero {n : ℕ} (hn : 1 ≤ n) :
    townMax (0 : Fin 1 → ZMod 2) n = 2 ^ (n - 1) := by
  refine le_antisymm ?_ ?_
  · rw [townMax_le_iff]
    intro ℱ hℱ
    have hsub : ℱ ⊆ evenSubsetsFin n := fun A hA ↦ by
      rw [mem_evenSubsetsFin, ← ZMod.natCast_eq_zero_iff_even]
      simpa using isAlphaTown_card_singleton hℱ (by omega) hA
    exact (Finset.card_le_card hsub).trans (card_evenSubsetsFin hn).le
  · simpa [card_evenSubsetsFin hn] using (isAlphaTown_zero_evenSubsetsFin n).card_le_townMax

/-- For `1 ≤ n`, `townMax (fun _ : Fin 1 ↦ 1) n = 2 ^ (n - 1)`. -/
theorem townMax_fin_one_one {n : ℕ} (hn : 1 ≤ n) :
    townMax (fun _ : Fin 1 ↦ 1) n = 2 ^ (n - 1) := by
  refine le_antisymm ?_ ?_
  · rw [townMax_le_iff]
    intro ℱ hℱ
    have hsub : ℱ ⊆ oddSubsetsFin n := fun A hA ↦ by
      rw [mem_oddSubsetsFin, ← ZMod.natCast_eq_one_iff_odd]
      simpa using isAlphaTown_card_singleton hℱ (by omega) hA
    exact (Finset.card_le_card hsub).trans (card_oddSubsetsFin hn).le
  · simpa [card_oddSubsetsFin hn] using (isAlphaTown_one_oddSubsetsFin n).card_le_townMax

end FinOne

/-! ### Sharpness and Boundary Witnesses -/

section Witnesses

/-- Boundary witness for `1 ≤ n` in `Finset.townMax_one_eq_two_pow_pred_half`: on `Fin 0`, no
subset has odd cardinality, so `townMax (fun _ : Fin 2 ↦ (1 : ZMod 2)) 0 = 0 ≠ 1`. -/
theorem townMax_one_fin_two_zero :
    townMax (fun _ : Fin 2 ↦ (1 : ZMod 2)) 0 = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [townMax_le_iff]
  intro ℱ hℱ
  rcases ℱ.eq_empty_or_nonempty with rfl | ⟨A, hA⟩
  · simp
  · exfalso
    have hcard := isAlphaTown_card_singleton hℱ (by omega) hA
    have hA_empty : A = ∅ := Subsingleton.elim A ∅
    simp [hA_empty] at hcard

/-- Sharpness witness for `2 ≤ k` in `Finset.townMax_zero_eq_two_pow_half`: for `k = 1` and
`n = 3`, `townMax (0 : Fin 1 → ZMod 2) 3 = 4`. -/
theorem townMax_fin_one_zero_three :
    townMax (0 : Fin 1 → ZMod 2) 3 = 4 := by
  simpa using townMax_fin_one_zero (n := 3) (by omega)

/-- Sharpness witness for `2 ≤ k` in `Finset.townMax_zero_eq_two_pow_half`: for `k = 2` and
`n = 3`, `townMax (0 : Fin 2 → ZMod 2) 3 = 2`. -/
theorem townMax_fin_two_zero_three :
    townMax (0 : Fin 2 → ZMod 2) 3 = 2 := by
  simpa using townMax_zero_eq_two_pow_half (k := 2) (by omega) 3

end Witnesses

end Papers.arxiv_2606_11139
