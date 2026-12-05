module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hidefumi Ohsugi, "Quadratic Gröbner bases
   for cut ideals of cycles and ring graphs", arXiv:2609.11512,
   https://arxiv.org/abs/2609.11512. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_11512.WeightOrder

/-!
# Uniqueness of the cubic normal form

This module formalizes pairwise even-sorted triples of even subsets and proves that every cubic
fiber of the cycle cut map contains a unique pairwise even-sorted monomial, under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2609_11512.IsPairwiseEvenSorted`: predicate asserting that each pair among
  `{X, Y}`, `{X, Z}`, and `{Y, Z}` is even-sorted.
* `Papers.arxiv_2609_11512.exists_isPairwiseEvenSorted_of_fiber`: every cubic fiber contains at
  least one pairwise even-sorted triple, obtained by repeatedly replacing non-even-sorted pairs
  with their parity-adjusted sorted pairs.
* `Papers.arxiv_2609_11512.exists_perm_prefixCount_mono_of_isPairwiseEvenSorted`: every
  pairwise even-sorted triple can be ordered so that its prefix-count paths are pointwise
  decreasing.
* `Papers.arxiv_2609_11512.eq_of_isPairwiseEvenSorted_of_prefixCount_mono`: a prefix-count
  ordered pairwise even-sorted triple is uniquely determined by its cubic fiber.
* `Papers.arxiv_2609_11512.unique_isPairwiseEvenSorted_of_fiber`,
  `Papers.arxiv_2609_11512.existsUnique_pairwiseEvenSorted_cubic_monomial`: every cubic fiber
  contains a unique pairwise even-sorted monomial.

## Source correspondence

* `arXiv:2609.11512v1`, Section 4 (`thm:cubicunique`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_11512

open Finset Finsupp MvPolynomial

/-! ### Pairwise even-sorted triples -/

/-- A triple `(X, Y, Z)` of even subsets is *pairwise even-sorted* if each pair `{X, Y}`,
`{X, Z}`, and `{Y, Z}` is even-sorted. -/
def IsPairwiseEvenSorted {n : ℕ} (X Y Z : EvenSubset n) : Prop :=
  IsEvenSorted X Y ∧ IsEvenSorted X Z ∧ IsEvenSorted Y Z

@[simp]
theorem isPairwiseEvenSorted_iff {n : ℕ} (X Y Z : EvenSubset n) :
    IsPairwiseEvenSorted X Y Z ↔ IsEvenSorted X Y ∧ IsEvenSorted X Z ∧ IsEvenSorted Y Z :=
  Iff.rfl

/-- Every diagonal triple `(A, A, A)` is pairwise even-sorted. -/
theorem isPairwiseEvenSorted_self {n : ℕ} (A : EvenSubset n) :
    IsPairwiseEvenSorted A A A :=
  ⟨isEvenSorted_self A, isEvenSorted_self A, isEvenSorted_self A⟩

/-- Swapping the first two components preserves `IsPairwiseEvenSorted`. -/
theorem isPairwiseEvenSorted_swap_left {n : ℕ} {X Y Z : EvenSubset n}
    (h : IsPairwiseEvenSorted X Y Z) :
    IsPairwiseEvenSorted Y X Z :=
  ⟨isEvenSorted_symm h.1, h.2.2, h.2.1⟩

/-- Swapping the last two components preserves `IsPairwiseEvenSorted`. -/
theorem isPairwiseEvenSorted_swap_right {n : ℕ} {X Y Z : EvenSubset n}
    (h : IsPairwiseEvenSorted X Y Z) :
    IsPairwiseEvenSorted X Z Y :=
  ⟨h.2.1, h.1, isEvenSorted_symm h.2.2⟩

/-- Cyclic rotation `(X, Y, Z) ↦ (Y, Z, X)` preserves `IsPairwiseEvenSorted`. -/
theorem isPairwiseEvenSorted_rotate {n : ℕ} {X Y Z : EvenSubset n}
    (h : IsPairwiseEvenSorted X Y Z) :
    IsPairwiseEvenSorted Y Z X :=
  ⟨h.2.2, isEvenSorted_symm h.1, isEvenSorted_symm h.2.1⟩

/-! ### Existence of a pairwise even-sorted representative in every cubic fiber -/

/-- Every cubic fiber contains a pairwise even-sorted triple `(X, Y, Z)` whose total $H$-weight
does not exceed that of the initial triple `(A, B, C)`. -/
theorem exists_isPairwiseEvenSorted_of_fiber {n : ℕ} (A B C : EvenSubset n) :
    ∃ X Y Z : EvenSubset n,
      charVec X.1 + charVec Y.1 + charVec Z.1 = charVec A.1 + charVec B.1 + charVec C.1 ∧
      IsPairwiseEvenSorted X Y Z ∧
      subsetWeightH n X + subsetWeightH n Y + subsetWeightH n Z ≤
        subsetWeightH n A + subsetWeightH n B + subsetWeightH n C := by
  induction hW : subsetWeightH n A + subsetWeightH n B + subsetWeightH n C
      using Nat.strong_induction_on generalizing A B C with
  | ind W ih =>
    by_cases hAB : IsEvenSorted A B
    · by_cases hAC : IsEvenSorted A C
      · by_cases hBC : IsEvenSorted B C
        · exact ⟨A, B, C, rfl, ⟨hAB, hAC, hBC⟩, le_of_eq hW⟩
        · let B' := (evenSortPair B C).1
          let C' := (evenSortPair B C).2
          have hcharBC : charVec B'.1 + charVec C'.1 = charVec B.1 + charVec C.1 :=
            charVec_evenSortPair_add B C
          have hwtBC : subsetWeightH n B' + subsetWeightH n C' <
              subsetWeightH n B + subsetWeightH n C :=
            evenSort_unique_minimizer_H hBC
          have hW' : subsetWeightH n A + subsetWeightH n B' + subsetWeightH n C' < W := by
            omega
          obtain ⟨X, Y, Z, hfib, hsorted, hle⟩ := ih _ hW' A B' C' rfl
          refine ⟨X, Y, Z, ?_, hsorted, le_trans hle (by omega)⟩
          calc charVec X.1 + charVec Y.1 + charVec Z.1
              = charVec A.1 + charVec B'.1 + charVec C'.1 := hfib
            _ = charVec A.1 + (charVec B'.1 + charVec C'.1) := add_assoc _ _ _
            _ = charVec A.1 + (charVec B.1 + charVec C.1) := by rw [hcharBC]
            _ = charVec A.1 + charVec B.1 + charVec C.1 := (add_assoc _ _ _).symm
      · let A' := (evenSortPair A C).1
        let C' := (evenSortPair A C).2
        have hcharAC : charVec A'.1 + charVec C'.1 = charVec A.1 + charVec C.1 :=
          charVec_evenSortPair_add A C
        have hwtAC : subsetWeightH n A' + subsetWeightH n C' <
            subsetWeightH n A + subsetWeightH n C :=
          evenSort_unique_minimizer_H hAC
        have hW' : subsetWeightH n A' + subsetWeightH n B + subsetWeightH n C' < W := by
          omega
        obtain ⟨X, Y, Z, hfib, hsorted, hle⟩ := ih _ hW' A' B C' rfl
        refine ⟨X, Y, Z, ?_, hsorted, le_trans hle (by omega)⟩
        calc charVec X.1 + charVec Y.1 + charVec Z.1
            = charVec A'.1 + charVec B.1 + charVec C'.1 := hfib
          _ = charVec A'.1 + charVec C'.1 + charVec B.1 := add_right_comm _ _ _
          _ = charVec A.1 + charVec C.1 + charVec B.1 := by rw [hcharAC]
          _ = charVec A.1 + charVec B.1 + charVec C.1 := add_right_comm _ _ _
    · let A' := (evenSortPair A B).1
      let B' := (evenSortPair A B).2
      have hcharAB : charVec A'.1 + charVec B'.1 = charVec A.1 + charVec B.1 :=
        charVec_evenSortPair_add A B
      have hwtAB : subsetWeightH n A' + subsetWeightH n B' <
          subsetWeightH n A + subsetWeightH n B :=
        evenSort_unique_minimizer_H hAB
      have hW' : subsetWeightH n A' + subsetWeightH n B' + subsetWeightH n C < W := by
        omega
      obtain ⟨X, Y, Z, hfib, hsorted, hle⟩ := ih _ hW' A' B' C rfl
      refine ⟨X, Y, Z, ?_, hsorted, le_trans hle (by omega)⟩
      calc charVec X.1 + charVec Y.1 + charVec Z.1
          = charVec A'.1 + charVec B'.1 + charVec C.1 := hfib
        _ = charVec A.1 + charVec B.1 + charVec C.1 := by rw [hcharAB]

/-! ### Prefix-count ordering and shape of even-sorted pairs -/

private theorem prefixCount_comparable_of_isEvenSorted {n : ℕ} {U V : EvenSubset n}
    (h : IsEvenSorted U V) :
    (∀ k ≤ n, prefixCount V.1 k ≤ prefixCount U.1 k) ∨
      (∀ k ≤ n, prefixCount U.1 k ≤ prefixCount V.1 k) := by
  obtain ⟨U', V', hsym, hdom, _⟩ := exists_prefixCount_ge_of_isEvenSorted h
  rcases Sym2.eq_iff.mp hsym with ⟨hU, hV⟩ | ⟨hU, hV⟩
  · rw [hU, hV] at hdom
    exact Or.inl hdom
  · rw [hU, hV] at hdom
    exact Or.inr hdom

/-- Every pairwise even-sorted triple can be permuted so that its prefix-count paths are
pointwise decreasing (`F_k(A) ≥ F_k(B) ≥ F_k(C)` for all `k ≤ n`), while preserving
`IsPairwiseEvenSorted`, the characteristic-vector sum, and the cubic monomial. -/
theorem exists_perm_prefixCount_mono_of_isPairwiseEvenSorted {n : ℕ}
    {X Y Z : EvenSubset n} (hXYZ : IsPairwiseEvenSorted X Y Z) :
    ∃ A B C : EvenSubset n,
      IsPairwiseEvenSorted A B C ∧
      charVec A.1 + charVec B.1 + charVec C.1 = charVec X.1 + charVec Y.1 + charVec Z.1 ∧
      (∀ (K : Type*) [CommRing K],
        (MvPolynomial.X A : MvPolynomial (EvenSubset n) K) *
          MvPolynomial.X B * MvPolynomial.X C =
        MvPolynomial.X X * MvPolynomial.X Y * MvPolynomial.X Z) ∧
      (∀ k ≤ n, prefixCount B.1 k ≤ prefixCount A.1 k ∧
        prefixCount C.1 k ≤ prefixCount B.1 k) := by
  have hXY := prefixCount_comparable_of_isEvenSorted hXYZ.1
  have hXZ := prefixCount_comparable_of_isEvenSorted hXYZ.2.1
  have hYZ := prefixCount_comparable_of_isEvenSorted hXYZ.2.2
  rcases hXY with hXY | hYX <;>
    rcases hXZ with hXZ | hZX <;>
    rcases hYZ with hYZ | hZY
  · exact ⟨X, Y, Z, hXYZ, rfl, fun _ _ ↦ rfl, fun k hk ↦ ⟨hXY k hk, hYZ k hk⟩⟩
  · exact ⟨X, Z, Y, isPairwiseEvenSorted_swap_right hXYZ, by abel, fun _ _ ↦ by ring,
      fun k hk ↦ ⟨hXZ k hk, hZY k hk⟩⟩
  · exact ⟨Z, X, Y, isPairwiseEvenSorted_rotate (isPairwiseEvenSorted_rotate hXYZ),
      by abel, fun _ _ ↦ by ring, fun k hk ↦ ⟨hZX k hk, hXY k hk⟩⟩
  · exact ⟨Z, X, Y, isPairwiseEvenSorted_rotate (isPairwiseEvenSorted_rotate hXYZ),
      by abel, fun _ _ ↦ by ring, fun k hk ↦ ⟨hZX k hk, hXY k hk⟩⟩
  · exact ⟨Y, X, Z, isPairwiseEvenSorted_swap_left hXYZ, by abel, fun _ _ ↦ by ring,
      fun k hk ↦ ⟨hYX k hk, hXZ k hk⟩⟩
  · exact ⟨Y, X, Z, isPairwiseEvenSorted_swap_left hXYZ, by abel, fun _ _ ↦ by ring,
      fun k hk ↦ ⟨hYX k hk, hXZ k hk⟩⟩
  · exact ⟨Y, Z, X, isPairwiseEvenSorted_rotate hXYZ, by abel, fun _ _ ↦ by ring,
      fun k hk ↦ ⟨hYZ k hk, hZX k hk⟩⟩
  · exact ⟨Z, Y, X, isPairwiseEvenSorted_swap_left (isPairwiseEvenSorted_rotate hXYZ),
      by abel, fun _ _ ↦ by ring, fun k hk ↦ ⟨hZY k hk, hYX k hk⟩⟩

private theorem shape_of_isEvenSorted_of_dom {n : ℕ} {U V : EvenSubset n}
    (hUV : IsEvenSorted U V) (hdom : ∀ k ≤ n, prefixCount V.1 k ≤ prefixCount U.1 k) :
    (U.1.card = V.1.card ∧
      ∀ k ≤ n, prefixCount U.1 k - prefixCount V.1 k ∈ ({0, 1} : Set ℕ)) ∨
    (U.1.card = V.1.card + 2 ∧
      (∀ k ≤ n, prefixCount U.1 k - prefixCount V.1 k ∈ ({0, 1, 2} : Set ℕ)) ∧
      ∀ k l, k ≤ l → l ≤ n →
        prefixCount U.1 k - prefixCount V.1 k = 2 →
        prefixCount U.1 l - prefixCount V.1 l = 2) := by
  obtain ⟨U', V', hsym, hdom', hshape⟩ := exists_prefixCount_ge_of_isEvenSorted hUV
  rcases Sym2.eq_iff.mp hsym with ⟨hU, hV⟩ | ⟨hU, hV⟩
  · rw [hU, hV] at hshape
    exact hshape
  · rw [hU, hV] at hdom' hshape
    rcases hshape with ⟨hcard, _⟩ | ⟨hcard2, _, _⟩
    · refine Or.inl ⟨hcard.symm, fun k hk ↦ ?_⟩
      have h1 := hdom k hk
      have h2 := hdom' k hk
      have hsub : prefixCount U.1 k - prefixCount V.1 k = 0 := by omega
      simp [hsub]
    · have h1 := hdom n le_rfl
      have h2 := hdom' n le_rfl
      rw [prefixCount_self, prefixCount_self] at h1 h2
      omega

private theorem eq_of_forall_prefixCount_eq {n : ℕ} {U U' : EvenSubset n}
    (hpre : ∀ k ≤ n, prefixCount U.1 k = prefixCount U'.1 k) :
    U = U' := by
  apply Subtype.ext
  ext i
  have h1 := hpre i (le_of_lt i.isLt)
  have h2 := hpre ((i : ℕ) + 1) i.isLt
  rw [prefixCount_step, prefixCount_step, h1] at h2
  by_cases hi : i ∈ U.1 <;> by_cases hi' : i ∈ U'.1 <;> simp_all

/-! ### Fiber invariants and reverse state transitions -/

private noncomputable def fiberRowSum {n : ℕ} (X Y Z : EvenSubset n) (i : Fin n) : ℕ :=
  charVec X.1 i + charVec Y.1 i + charVec Z.1 i

private def fiberPrefixSum {n : ℕ} (X Y Z : EvenSubset n) (k : ℕ) : ℕ :=
  prefixCount X.1 k + prefixCount Y.1 k + prefixCount Z.1 k

private theorem fiberRowSum_eq_of_fiber {n : ℕ} {X Y Z X' Y' Z' : EvenSubset n}
    (hfiber : charVec X.1 + charVec Y.1 + charVec Z.1 =
      charVec X'.1 + charVec Y'.1 + charVec Z'.1) (i : Fin n) :
    fiberRowSum X Y Z i = fiberRowSum X' Y' Z' i := by
  simpa only [fiberRowSum, Finsupp.add_apply] using DFunLike.congr_fun hfiber i

private theorem fiberPrefixSum_eq_of_fiber {n : ℕ} {X Y Z X' Y' Z' : EvenSubset n}
    (hfiber : charVec X.1 + charVec Y.1 + charVec Z.1 =
      charVec X'.1 + charVec Y'.1 + charVec Z'.1) :
    ∀ k ≤ n, fiberPrefixSum X Y Z k = fiberPrefixSum X' Y' Z' k := by
  intro k hk
  induction k with
  | zero =>
    simp [fiberPrefixSum]
  | succ m ih =>
    let i : Fin n := ⟨m, hk⟩
    have hm : m ≤ n := Nat.le_of_succ_le hk
    have hstep1 : fiberPrefixSum X Y Z (m + 1) = fiberPrefixSum X Y Z m + fiberRowSum X Y Z i := by
      simp only [fiberPrefixSum, fiberRowSum, charVec_apply]
      have hx := prefixCount_step X.1 i
      have hy := prefixCount_step Y.1 i
      have hz := prefixCount_step Z.1 i
      change prefixCount X.1 (m + 1) = prefixCount X.1 m + if i ∈ X.1 then 1 else 0 at hx
      change prefixCount Y.1 (m + 1) = prefixCount Y.1 m + if i ∈ Y.1 then 1 else 0 at hy
      change prefixCount Z.1 (m + 1) = prefixCount Z.1 m + if i ∈ Z.1 then 1 else 0 at hz
      omega
    have hstep2 :
        fiberPrefixSum X' Y' Z' (m + 1) = fiberPrefixSum X' Y' Z' m + fiberRowSum X' Y' Z' i := by
      simp only [fiberPrefixSum, fiberRowSum, charVec_apply]
      have hx := prefixCount_step X'.1 i
      have hy := prefixCount_step Y'.1 i
      have hz := prefixCount_step Z'.1 i
      change prefixCount X'.1 (m + 1) = prefixCount X'.1 m + if i ∈ X'.1 then 1 else 0 at hx
      change prefixCount Y'.1 (m + 1) = prefixCount Y'.1 m + if i ∈ Y'.1 then 1 else 0 at hy
      change prefixCount Z'.1 (m + 1) = prefixCount Z'.1 m + if i ∈ Z'.1 then 1 else 0 at hz
      omega
    rw [hstep1, hstep2, ih hm, fiberRowSum_eq_of_fiber hfiber i]

private def ValidState2 (s : ℕ × ℕ) : Prop :=
  s = (0, 0) ∨ s = (1, 0) ∨ s = (0, 1) ∨ s = (1, 1) ∨ s = (2, 0)

private def ValidState3 (s : ℕ × ℕ) : Prop :=
  s = (0, 0) ∨ s = (1, 0) ∨ s = (0, 1) ∨ s = (1, 1) ∨ s = (0, 2)

private def revStep2 (s : ℕ × ℕ) (r : ℕ) : ℕ × ℕ :=
  match r with
  | 1 =>
    match s with
    | (0, 0) => (0, 1)
    | (1, 0) => (0, 0)
    | (0, 1) => (1, 0)
    | (1, 1) => (0, 1)
    | (2, 0) => (1, 0)
    | _ => s
  | 2 =>
    match s with
    | (0, 0) => (1, 0)
    | (1, 0) => (0, 1)
    | (0, 1) => (0, 0)
    | (1, 1) => (1, 0)
    | (2, 0) => (1, 1)
    | _ => s
  | _ => s

private def revStep3 (s : ℕ × ℕ) (r : ℕ) : ℕ × ℕ :=
  match r with
  | 1 =>
    match s with
    | (0, 0) => (0, 1)
    | (1, 0) => (0, 0)
    | (0, 1) => (1, 0)
    | (1, 1) => (0, 1)
    | (0, 2) => (1, 1)
    | _ => s
  | 2 =>
    match s with
    | (0, 0) => (1, 0)
    | (1, 0) => (0, 1)
    | (0, 1) => (0, 0)
    | (1, 1) => (1, 0)
    | (0, 2) => (0, 1)
    | _ => s
  | _ => s

private theorem case2_revStep_eq {a0 b0 a1 b1 x y z : ℕ}
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hs0 : ValidState2 (a0, b0)) (hs1 : ValidState2 (a1, b1))
    (hda : (a1 : ℤ) - (a0 : ℤ) = (x : ℤ) - (y : ℤ))
    (hdb : (b1 : ℤ) - (b0 : ℤ) = (y : ℤ) - (z : ℤ))
    (htermA : a0 = 2 → a1 = 2)
    (htermAC : a0 + b0 = 2 → a1 + b1 = 2) :
    (a0, b0) = revStep2 (a1, b1) (x + y + z) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hx with rfl | rfl <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hy with rfl | rfl <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hz with rfl | rfl <;>
    rcases hs0 with h0 | h0 | h0 | h0 | h0 <;>
    rcases hs1 with h1 | h1 | h1 | h1 | h1 <;>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h0 <;>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1 <;>
    simp only [revStep2, Nat.reduceAdd, Nat.cast_zero, Nat.cast_one] at hda hdb ⊢ <;>
    omega

private theorem case3_revStep_eq {a0 b0 a1 b1 x y z : ℕ}
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hs0 : ValidState3 (a0, b0)) (hs1 : ValidState3 (a1, b1))
    (hda : (a1 : ℤ) - (a0 : ℤ) = (x : ℤ) - (y : ℤ))
    (hdb : (b1 : ℤ) - (b0 : ℤ) = (y : ℤ) - (z : ℤ))
    (htermB : b0 = 2 → b1 = 2)
    (htermAC : a0 + b0 = 2 → a1 + b1 = 2) :
    (a0, b0) = revStep3 (a1, b1) (x + y + z) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hx with rfl | rfl <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hy with rfl | rfl <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hz with rfl | rfl <;>
    rcases hs0 with h0 | h0 | h0 | h0 | h0 <;>
    rcases hs1 with h1 | h1 | h1 | h1 | h1 <;>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h0 <;>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1 <;>
    simp only [revStep3, Nat.reduceAdd, Nat.cast_zero, Nat.cast_one] at hda hdb ⊢ <;>
    omega

/-! ### Uniqueness in each cubic fiber -/

private theorem case1_prefixCount_eq {n : ℕ} {X Y Z X' Y' Z' : EvenSubset n}
    (hmono : ∀ k ≤ n, prefixCount Y.1 k ≤ prefixCount X.1 k ∧
      prefixCount Z.1 k ≤ prefixCount Y.1 k)
    (hmono' : ∀ k ≤ n, prefixCount Y'.1 k ≤ prefixCount X'.1 k ∧
      prefixCount Z'.1 k ≤ prefixCount Y'.1 k)
    (hXZ : ∀ k ≤ n, prefixCount X.1 k - prefixCount Z.1 k ∈ ({0, 1} : Set ℕ))
    (hXZ' : ∀ k ≤ n, prefixCount X'.1 k - prefixCount Z'.1 k ∈ ({0, 1} : Set ℕ))
    (hT : ∀ k ≤ n, fiberPrefixSum X Y Z k = fiberPrefixSum X' Y' Z' k) :
    ∀ k ≤ n,
      prefixCount X.1 k = prefixCount X'.1 k ∧
      prefixCount Y.1 k = prefixCount Y'.1 k ∧
      prefixCount Z.1 k = prefixCount Z'.1 k := by
  intro k hk
  obtain ⟨hXY, hYZ⟩ := hmono k hk
  obtain ⟨hXY', hYZ'⟩ := hmono' k hk
  have h01 := hXZ k hk
  have h01' := hXZ' k hk
  have hTk := hT k hk
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, fiberPrefixSum] at h01 h01' hTk
  omega

private theorem case2_state_eq {n : ℕ} {X Y Z X' Y' Z' : EvenSubset n}
    (hmono : ∀ k ≤ n, prefixCount Y.1 k ≤ prefixCount X.1 k ∧
      prefixCount Z.1 k ≤ prefixCount Y.1 k)
    (hmono' : ∀ k ≤ n, prefixCount Y'.1 k ≤ prefixCount X'.1 k ∧
      prefixCount Z'.1 k ≤ prefixCount Y'.1 k)
    (hcardX : X.1.card = Y.1.card + 2) (hcardY : Y.1.card = Z.1.card)
    (hcardX' : X'.1.card = Y'.1.card + 2) (hcardY' : Y'.1.card = Z'.1.card)
    (hXY : ∀ k ≤ n, prefixCount X.1 k - prefixCount Y.1 k ∈ ({0, 1, 2} : Set ℕ))
    (hYZ : ∀ k ≤ n, prefixCount Y.1 k - prefixCount Z.1 k ∈ ({0, 1} : Set ℕ))
    (hXZ : ∀ k ≤ n, prefixCount X.1 k - prefixCount Z.1 k ∈ ({0, 1, 2} : Set ℕ))
    (htermXY : ∀ k l, k ≤ l → l ≤ n →
      prefixCount X.1 k - prefixCount Y.1 k = 2 →
      prefixCount X.1 l - prefixCount Y.1 l = 2)
    (htermXZ : ∀ k l, k ≤ l → l ≤ n →
      prefixCount X.1 k - prefixCount Z.1 k = 2 →
      prefixCount X.1 l - prefixCount Z.1 l = 2)
    (hXY' : ∀ k ≤ n, prefixCount X'.1 k - prefixCount Y'.1 k ∈ ({0, 1, 2} : Set ℕ))
    (hYZ' : ∀ k ≤ n, prefixCount Y'.1 k - prefixCount Z'.1 k ∈ ({0, 1} : Set ℕ))
    (hXZ' : ∀ k ≤ n, prefixCount X'.1 k - prefixCount Z'.1 k ∈ ({0, 1, 2} : Set ℕ))
    (htermXY' : ∀ k l, k ≤ l → l ≤ n →
      prefixCount X'.1 k - prefixCount Y'.1 k = 2 →
      prefixCount X'.1 l - prefixCount Y'.1 l = 2)
    (htermXZ' : ∀ k l, k ≤ l → l ≤ n →
      prefixCount X'.1 k - prefixCount Z'.1 k = 2 →
      prefixCount X'.1 l - prefixCount Z'.1 l = 2)
    (hfiber : charVec X.1 + charVec Y.1 + charVec Z.1 =
      charVec X'.1 + charVec Y'.1 + charVec Z'.1) :
    ∀ k ≤ n,
      (prefixCount X.1 k - prefixCount Y.1 k, prefixCount Y.1 k - prefixCount Z.1 k) =
      (prefixCount X'.1 k - prefixCount Y'.1 k, prefixCount Y'.1 k - prefixCount Z'.1 k) := by
  let st (U V W : EvenSubset n) (k : ℕ) : ℕ × ℕ :=
    (prefixCount U.1 k - prefixCount V.1 k, prefixCount V.1 k - prefixCount W.1 k)
  have hvalid (k : ℕ) (hk : k ≤ n) : ValidState2 (st X Y Z k) := by
    obtain ⟨h1, h2⟩ := hmono k hk
    have ha := hXY k hk
    have hb := hYZ k hk
    have hab := hXZ k hk
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb hab
    simp only [st, ValidState2, Prod.mk.injEq]
    omega
  have hvalid' (k : ℕ) (hk : k ≤ n) : ValidState2 (st X' Y' Z' k) := by
    obtain ⟨h1, h2⟩ := hmono' k hk
    have ha := hXY' k hk
    have hb := hYZ' k hk
    have hab := hXZ' k hk
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb hab
    simp only [st, ValidState2, Prod.mk.injEq]
    omega
  have hstep (i : Fin n) : st X Y Z i = revStep2 (st X Y Z (i + 1)) (fiberRowSum X Y Z i) := by
    obtain ⟨h1_0, h2_0⟩ := hmono i (le_of_lt i.isLt)
    obtain ⟨h1_1, h2_1⟩ := hmono ((i : ℕ) + 1) i.isLt
    have hx := prefixCount_step X.1 i
    have hy := prefixCount_step Y.1 i
    have hz := prefixCount_step Z.1 i
    have hta : prefixCount X.1 i - prefixCount Y.1 i = 2 →
        prefixCount X.1 ((i : ℕ) + 1) - prefixCount Y.1 ((i : ℕ) + 1) = 2 :=
      htermXY i ((i : ℕ) + 1) (Nat.le_succ _) i.isLt
    have htac : (prefixCount X.1 i - prefixCount Y.1 i) +
        (prefixCount Y.1 i - prefixCount Z.1 i) = 2 →
        (prefixCount X.1 ((i : ℕ) + 1) - prefixCount Y.1 ((i : ℕ) + 1)) +
        (prefixCount Y.1 ((i : ℕ) + 1) - prefixCount Z.1 ((i : ℕ) + 1)) = 2 := by
      intro h2
      have h2' : prefixCount X.1 i - prefixCount Z.1 i = 2 := by omega
      have h2'' := htermXZ i ((i : ℕ) + 1) (Nat.le_succ _) i.isLt h2'
      omega
    have heq := case2_revStep_eq
      (x := if i ∈ X.1 then 1 else 0) (y := if i ∈ Y.1 then 1 else 0)
      (z := if i ∈ Z.1 then 1 else 0)
      (by split_ifs <;> omega) (by split_ifs <;> omega) (by split_ifs <;> omega)
      (hvalid i (le_of_lt i.isLt)) (hvalid ((i : ℕ) + 1) i.isLt)
      (by omega) (by omega) hta htac
    simpa only [st, fiberRowSum, charVec_apply] using heq
  have hstep' (i : Fin n) :
      st X' Y' Z' i = revStep2 (st X' Y' Z' (i + 1)) (fiberRowSum X' Y' Z' i) := by
    obtain ⟨h1_0, h2_0⟩ := hmono' i (le_of_lt i.isLt)
    obtain ⟨h1_1, h2_1⟩ := hmono' ((i : ℕ) + 1) i.isLt
    have hx := prefixCount_step X'.1 i
    have hy := prefixCount_step Y'.1 i
    have hz := prefixCount_step Z'.1 i
    have hta : prefixCount X'.1 i - prefixCount Y'.1 i = 2 →
        prefixCount X'.1 ((i : ℕ) + 1) - prefixCount Y'.1 ((i : ℕ) + 1) = 2 :=
      htermXY' i ((i : ℕ) + 1) (Nat.le_succ _) i.isLt
    have htac : (prefixCount X'.1 i - prefixCount Y'.1 i) +
        (prefixCount Y'.1 i - prefixCount Z'.1 i) = 2 →
        (prefixCount X'.1 ((i : ℕ) + 1) - prefixCount Y'.1 ((i : ℕ) + 1)) +
        (prefixCount Y'.1 ((i : ℕ) + 1) - prefixCount Z'.1 ((i : ℕ) + 1)) = 2 := by
      intro h2
      have h2' : prefixCount X'.1 i - prefixCount Z'.1 i = 2 := by omega
      have h2'' := htermXZ' i ((i : ℕ) + 1) (Nat.le_succ _) i.isLt h2'
      omega
    have heq := case2_revStep_eq
      (x := if i ∈ X'.1 then 1 else 0) (y := if i ∈ Y'.1 then 1 else 0)
      (z := if i ∈ Z'.1 then 1 else 0)
      (by split_ifs <;> omega) (by split_ifs <;> omega) (by split_ifs <;> omega)
      (hvalid' i (le_of_lt i.isLt)) (hvalid' ((i : ℕ) + 1) i.isLt)
      (by omega) (by omega) hta htac
    simpa only [st, fiberRowSum, charVec_apply] using heq
  have hrev : ∀ m ≤ n, st X Y Z (n - m) = st X' Y' Z' (n - m) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [Nat.sub_zero, st, prefixCount_self, Prod.mk.injEq]
      omega
    | succ d ih =>
      intro hd
      let i : Fin n := ⟨n - (d + 1), by omega⟩
      have hi1 : (i : ℕ) + 1 = n - d := by dsimp [i]; omega
      have hih := ih (Nat.le_of_succ_le hd)
      change st X Y Z i = st X' Y' Z' i
      rw [hstep i, hstep' i, hi1, hih, fiberRowSum_eq_of_fiber hfiber i]
  intro k hk
  have h := hrev (n - k) (Nat.sub_le n k)
  have hnk : n - (n - k) = k := Nat.sub_sub_self hk
  simpa only [hnk] using h

private theorem case3_state_eq {n : ℕ} {X Y Z X' Y' Z' : EvenSubset n}
    (hmono : ∀ k ≤ n, prefixCount Y.1 k ≤ prefixCount X.1 k ∧
      prefixCount Z.1 k ≤ prefixCount Y.1 k)
    (hmono' : ∀ k ≤ n, prefixCount Y'.1 k ≤ prefixCount X'.1 k ∧
      prefixCount Z'.1 k ≤ prefixCount Y'.1 k)
    (hcardX : X.1.card = Y.1.card) (hcardY : Y.1.card = Z.1.card + 2)
    (hcardX' : X'.1.card = Y'.1.card) (hcardY' : Y'.1.card = Z'.1.card + 2)
    (hXY : ∀ k ≤ n, prefixCount X.1 k - prefixCount Y.1 k ∈ ({0, 1} : Set ℕ))
    (hYZ : ∀ k ≤ n, prefixCount Y.1 k - prefixCount Z.1 k ∈ ({0, 1, 2} : Set ℕ))
    (hXZ : ∀ k ≤ n, prefixCount X.1 k - prefixCount Z.1 k ∈ ({0, 1, 2} : Set ℕ))
    (htermYZ : ∀ k l, k ≤ l → l ≤ n →
      prefixCount Y.1 k - prefixCount Z.1 k = 2 →
      prefixCount Y.1 l - prefixCount Z.1 l = 2)
    (htermXZ : ∀ k l, k ≤ l → l ≤ n →
      prefixCount X.1 k - prefixCount Z.1 k = 2 →
      prefixCount X.1 l - prefixCount Z.1 l = 2)
    (hXY' : ∀ k ≤ n, prefixCount X'.1 k - prefixCount Y'.1 k ∈ ({0, 1} : Set ℕ))
    (hYZ' : ∀ k ≤ n, prefixCount Y'.1 k - prefixCount Z'.1 k ∈ ({0, 1, 2} : Set ℕ))
    (hXZ' : ∀ k ≤ n, prefixCount X'.1 k - prefixCount Z'.1 k ∈ ({0, 1, 2} : Set ℕ))
    (htermYZ' : ∀ k l, k ≤ l → l ≤ n →
      prefixCount Y'.1 k - prefixCount Z'.1 k = 2 →
      prefixCount Y'.1 l - prefixCount Z'.1 l = 2)
    (htermXZ' : ∀ k l, k ≤ l → l ≤ n →
      prefixCount X'.1 k - prefixCount Z'.1 k = 2 →
      prefixCount X'.1 l - prefixCount Z'.1 l = 2)
    (hfiber : charVec X.1 + charVec Y.1 + charVec Z.1 =
      charVec X'.1 + charVec Y'.1 + charVec Z'.1) :
    ∀ k ≤ n,
      (prefixCount X.1 k - prefixCount Y.1 k, prefixCount Y.1 k - prefixCount Z.1 k) =
      (prefixCount X'.1 k - prefixCount Y'.1 k, prefixCount Y'.1 k - prefixCount Z'.1 k) := by
  let st (U V W : EvenSubset n) (k : ℕ) : ℕ × ℕ :=
    (prefixCount U.1 k - prefixCount V.1 k, prefixCount V.1 k - prefixCount W.1 k)
  have hvalid (k : ℕ) (hk : k ≤ n) : ValidState3 (st X Y Z k) := by
    obtain ⟨h1, h2⟩ := hmono k hk
    have ha := hXY k hk
    have hb := hYZ k hk
    have hab := hXZ k hk
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb hab
    simp only [st, ValidState3, Prod.mk.injEq]
    omega
  have hvalid' (k : ℕ) (hk : k ≤ n) : ValidState3 (st X' Y' Z' k) := by
    obtain ⟨h1, h2⟩ := hmono' k hk
    have ha := hXY' k hk
    have hb := hYZ' k hk
    have hab := hXZ' k hk
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb hab
    simp only [st, ValidState3, Prod.mk.injEq]
    omega
  have hstep (i : Fin n) : st X Y Z i = revStep3 (st X Y Z (i + 1)) (fiberRowSum X Y Z i) := by
    obtain ⟨h1_0, h2_0⟩ := hmono i (le_of_lt i.isLt)
    obtain ⟨h1_1, h2_1⟩ := hmono ((i : ℕ) + 1) i.isLt
    have hx := prefixCount_step X.1 i
    have hy := prefixCount_step Y.1 i
    have hz := prefixCount_step Z.1 i
    have htb : prefixCount Y.1 i - prefixCount Z.1 i = 2 →
        prefixCount Y.1 ((i : ℕ) + 1) - prefixCount Z.1 ((i : ℕ) + 1) = 2 :=
      htermYZ i ((i : ℕ) + 1) (Nat.le_succ _) i.isLt
    have htac : (prefixCount X.1 i - prefixCount Y.1 i) +
        (prefixCount Y.1 i - prefixCount Z.1 i) = 2 →
        (prefixCount X.1 ((i : ℕ) + 1) - prefixCount Y.1 ((i : ℕ) + 1)) +
        (prefixCount Y.1 ((i : ℕ) + 1) - prefixCount Z.1 ((i : ℕ) + 1)) = 2 := by
      intro h2
      have h2' : prefixCount X.1 i - prefixCount Z.1 i = 2 := by omega
      have h2'' := htermXZ i ((i : ℕ) + 1) (Nat.le_succ _) i.isLt h2'
      omega
    have heq := case3_revStep_eq
      (x := if i ∈ X.1 then 1 else 0) (y := if i ∈ Y.1 then 1 else 0)
      (z := if i ∈ Z.1 then 1 else 0)
      (by split_ifs <;> omega) (by split_ifs <;> omega) (by split_ifs <;> omega)
      (hvalid i (le_of_lt i.isLt)) (hvalid ((i : ℕ) + 1) i.isLt)
      (by omega) (by omega) htb htac
    simpa only [st, fiberRowSum, charVec_apply] using heq
  have hstep' (i : Fin n) :
      st X' Y' Z' i = revStep3 (st X' Y' Z' (i + 1)) (fiberRowSum X' Y' Z' i) := by
    obtain ⟨h1_0, h2_0⟩ := hmono' i (le_of_lt i.isLt)
    obtain ⟨h1_1, h2_1⟩ := hmono' ((i : ℕ) + 1) i.isLt
    have hx := prefixCount_step X'.1 i
    have hy := prefixCount_step Y'.1 i
    have hz := prefixCount_step Z'.1 i
    have htb : prefixCount Y'.1 i - prefixCount Z'.1 i = 2 →
        prefixCount Y'.1 ((i : ℕ) + 1) - prefixCount Z'.1 ((i : ℕ) + 1) = 2 :=
      htermYZ' i ((i : ℕ) + 1) (Nat.le_succ _) i.isLt
    have htac : (prefixCount X'.1 i - prefixCount Y'.1 i) +
        (prefixCount Y'.1 i - prefixCount Z'.1 i) = 2 →
        (prefixCount X'.1 ((i : ℕ) + 1) - prefixCount Y'.1 ((i : ℕ) + 1)) +
        (prefixCount Y'.1 ((i : ℕ) + 1) - prefixCount Z'.1 ((i : ℕ) + 1)) = 2 := by
      intro h2
      have h2' : prefixCount X'.1 i - prefixCount Z'.1 i = 2 := by omega
      have h2'' := htermXZ' i ((i : ℕ) + 1) (Nat.le_succ _) i.isLt h2'
      omega
    have heq := case3_revStep_eq
      (x := if i ∈ X'.1 then 1 else 0) (y := if i ∈ Y'.1 then 1 else 0)
      (z := if i ∈ Z'.1 then 1 else 0)
      (by split_ifs <;> omega) (by split_ifs <;> omega) (by split_ifs <;> omega)
      (hvalid' i (le_of_lt i.isLt)) (hvalid' ((i : ℕ) + 1) i.isLt)
      (by omega) (by omega) htb htac
    simpa only [st, fiberRowSum, charVec_apply] using heq
  have hrev : ∀ m ≤ n, st X Y Z (n - m) = st X' Y' Z' (n - m) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [Nat.sub_zero, st, prefixCount_self, Prod.mk.injEq]
      omega
    | succ d ih =>
      intro hd
      let i : Fin n := ⟨n - (d + 1), by omega⟩
      have hi1 : (i : ℕ) + 1 = n - d := by dsimp [i]; omega
      have hih := ih (Nat.le_of_succ_le hd)
      change st X Y Z i = st X' Y' Z' i
      rw [hstep i, hstep' i, hi1, hih, fiberRowSum_eq_of_fiber hfiber i]
  intro k hk
  have h := hrev (n - k) (Nat.sub_le n k)
  have hnk : n - (n - k) = k := Nat.sub_sub_self hk
  simpa only [hnk] using h

private def TripleCase1 {n : ℕ} (X Y Z : EvenSubset n) : Prop :=
  X.1.card = Y.1.card ∧ Y.1.card = Z.1.card ∧
    ∀ k ≤ n, prefixCount X.1 k - prefixCount Z.1 k ∈ ({0, 1} : Set ℕ)

private def TripleCase2 {n : ℕ} (X Y Z : EvenSubset n) : Prop :=
  X.1.card = Y.1.card + 2 ∧ Y.1.card = Z.1.card ∧
    (∀ k ≤ n, prefixCount X.1 k - prefixCount Y.1 k ∈ ({0, 1, 2} : Set ℕ)) ∧
    (∀ k ≤ n, prefixCount Y.1 k - prefixCount Z.1 k ∈ ({0, 1} : Set ℕ)) ∧
    (∀ k ≤ n, prefixCount X.1 k - prefixCount Z.1 k ∈ ({0, 1, 2} : Set ℕ)) ∧
    (∀ k l, k ≤ l → l ≤ n →
      prefixCount X.1 k - prefixCount Y.1 k = 2 →
      prefixCount X.1 l - prefixCount Y.1 l = 2) ∧
    (∀ k l, k ≤ l → l ≤ n →
      prefixCount X.1 k - prefixCount Z.1 k = 2 →
      prefixCount X.1 l - prefixCount Z.1 l = 2)

private def TripleCase3 {n : ℕ} (X Y Z : EvenSubset n) : Prop :=
  X.1.card = Y.1.card ∧ Y.1.card = Z.1.card + 2 ∧
    (∀ k ≤ n, prefixCount X.1 k - prefixCount Y.1 k ∈ ({0, 1} : Set ℕ)) ∧
    (∀ k ≤ n, prefixCount Y.1 k - prefixCount Z.1 k ∈ ({0, 1, 2} : Set ℕ)) ∧
    (∀ k ≤ n, prefixCount X.1 k - prefixCount Z.1 k ∈ ({0, 1, 2} : Set ℕ)) ∧
    (∀ k l, k ≤ l → l ≤ n →
      prefixCount Y.1 k - prefixCount Z.1 k = 2 →
      prefixCount Y.1 l - prefixCount Z.1 l = 2) ∧
    (∀ k l, k ≤ l → l ≤ n →
      prefixCount X.1 k - prefixCount Z.1 k = 2 →
      prefixCount X.1 l - prefixCount Z.1 l = 2)

private theorem tripleCase_of_isPairwiseEvenSorted {n : ℕ} {X Y Z : EvenSubset n}
    (hXYZ : IsPairwiseEvenSorted X Y Z)
    (hmono : ∀ k ≤ n, prefixCount Y.1 k ≤ prefixCount X.1 k ∧
      prefixCount Z.1 k ≤ prefixCount Y.1 k) :
    TripleCase1 X Y Z ∨ TripleCase2 X Y Z ∨ TripleCase3 X Y Z := by
  have hshXY := shape_of_isEvenSorted_of_dom hXYZ.1 (fun k hk ↦ (hmono k hk).1)
  have hshYZ := shape_of_isEvenSorted_of_dom hXYZ.2.2 (fun k hk ↦ (hmono k hk).2)
  have hshXZ := shape_of_isEvenSorted_of_dom hXYZ.2.1
    (fun k hk ↦ le_trans (hmono k hk).2 (hmono k hk).1)
  rcases hshXY with ⟨hcXY, h01XY⟩ | ⟨hcXY2, h012XY, htXY⟩ <;>
    rcases hshYZ with ⟨hcYZ, h01YZ⟩ | ⟨hcYZ2, h012YZ, htYZ⟩ <;>
    rcases hshXZ with ⟨hcXZ, h01XZ⟩ | ⟨hcXZ2, h012XZ, htXZ⟩ <;>
    try omega
  · exact Or.inl ⟨hcXY, hcYZ, h01XZ⟩
  · exact Or.inr (Or.inr ⟨hcXY, hcYZ2, h01XY, h012YZ, h012XZ, htYZ, htXZ⟩)
  · exact Or.inr (Or.inl ⟨hcXY2, hcYZ, h012XY, h01YZ, h012XZ, htXY, htXZ⟩)

/-- If two pairwise even-sorted triples `(X, Y, Z)` and `(X', Y', Z')` are ordered by pointwise
dominance of `prefixCount` and lie in the same cubic fiber, then `X = X'`, `Y = Y'`, and
`Z = Z'`. -/
theorem eq_of_isPairwiseEvenSorted_of_prefixCount_mono {n : ℕ}
    {X Y Z X' Y' Z' : EvenSubset n}
    (hXYZ : IsPairwiseEvenSorted X Y Z) (hXYZ' : IsPairwiseEvenSorted X' Y' Z')
    (hmono : ∀ k ≤ n, prefixCount Y.1 k ≤ prefixCount X.1 k ∧
      prefixCount Z.1 k ≤ prefixCount Y.1 k)
    (hmono' : ∀ k ≤ n, prefixCount Y'.1 k ≤ prefixCount X'.1 k ∧
      prefixCount Z'.1 k ≤ prefixCount Y'.1 k)
    (hfiber : charVec X.1 + charVec Y.1 + charVec Z.1 =
      charVec X'.1 + charVec Y'.1 + charVec Z'.1) :
    X = X' ∧ Y = Y' ∧ Z = Z' := by
  have hT := fiberPrefixSum_eq_of_fiber hfiber
  have hcard_sum : X.1.card + Y.1.card + Z.1.card = X'.1.card + Y'.1.card + Z'.1.card := by
    have hn := hT n le_rfl
    simpa only [fiberPrefixSum, prefixCount_self] using hn
  have hcase := tripleCase_of_isPairwiseEvenSorted hXYZ hmono
  have hcase' := tripleCase_of_isPairwiseEvenSorted hXYZ' hmono'
  have hpre : ∀ k ≤ n,
      prefixCount X.1 k = prefixCount X'.1 k ∧
      prefixCount Y.1 k = prefixCount Y'.1 k ∧
      prefixCount Z.1 k = prefixCount Z'.1 k := by
    rcases hcase with ⟨hcXY, hcYZ, h01XZ⟩ |
      ⟨hcXY2, hcYZ, h012XY, h01YZ, h012XZ, htXY, htXZ⟩ |
      ⟨hcXY, hcYZ2, h01XY, h012YZ, h012XZ, htYZ, htXZ⟩ <;>
    rcases hcase' with ⟨hcXY', hcYZ', h01XZ'⟩ |
      ⟨hcXY2', hcYZ', h012XY', h01YZ', h012XZ', htXY', htXZ'⟩ |
      ⟨hcXY', hcYZ2', h01XY', h012YZ', h012XZ', htYZ', htXZ'⟩ <;>
    try omega
    · exact case1_prefixCount_eq hmono hmono' h01XZ h01XZ' hT
    · have hst := case2_state_eq hmono hmono' hcXY2 hcYZ hcXY2' hcYZ'
        h012XY h01YZ h012XZ htXY htXZ h012XY' h01YZ' h012XZ' htXY' htXZ' hfiber
      intro k hk
      obtain ⟨ha, hb⟩ := Prod.mk.inj (hst k hk)
      obtain ⟨h1, h2⟩ := hmono k hk
      obtain ⟨h1', h2'⟩ := hmono' k hk
      have hTk := hT k hk
      simp only [fiberPrefixSum] at hTk
      omega
    · have hst := case3_state_eq hmono hmono' hcXY hcYZ2 hcXY' hcYZ2'
        h01XY h012YZ h012XZ htYZ htXZ h01XY' h012YZ' h012XZ' htYZ' htXZ' hfiber
      intro k hk
      obtain ⟨ha, hb⟩ := Prod.mk.inj (hst k hk)
      obtain ⟨h1, h2⟩ := hmono k hk
      obtain ⟨h1', h2'⟩ := hmono' k hk
      have hTk := hT k hk
      simp only [fiberPrefixSum] at hTk
      omega
  exact ⟨eq_of_forall_prefixCount_eq fun k hk ↦ (hpre k hk).1,
    eq_of_forall_prefixCount_eq fun k hk ↦ (hpre k hk).2.1,
    eq_of_forall_prefixCount_eq fun k hk ↦ (hpre k hk).2.2⟩

/-- Any two pairwise even-sorted triples in the same cubic fiber determine the same cubic
monomial. -/
theorem unique_isPairwiseEvenSorted_of_fiber (K : Type*) [CommRing K] {n : ℕ}
    {X Y Z X' Y' Z' : EvenSubset n}
    (hXYZ : IsPairwiseEvenSorted X Y Z) (hXYZ' : IsPairwiseEvenSorted X' Y' Z')
    (hfiber : charVec X.1 + charVec Y.1 + charVec Z.1 =
      charVec X'.1 + charVec Y'.1 + charVec Z'.1) :
    (MvPolynomial.X X : MvPolynomial (EvenSubset n) K) *
      MvPolynomial.X Y * MvPolynomial.X Z =
    MvPolynomial.X X' * MvPolynomial.X Y' * MvPolynomial.X Z' := by
  obtain ⟨A, B, C, hABC, hfibA, hmonA, hmono⟩ :=
    exists_perm_prefixCount_mono_of_isPairwiseEvenSorted hXYZ
  obtain ⟨A', B', C', hABC', hfibA', hmonA', hmono'⟩ :=
    exists_perm_prefixCount_mono_of_isPairwiseEvenSorted hXYZ'
  have hfib_sorted : charVec A.1 + charVec B.1 + charVec C.1 =
      charVec A'.1 + charVec B'.1 + charVec C'.1 :=
    hfibA.trans (hfiber.trans hfibA'.symm)
  obtain ⟨rfl, rfl, rfl⟩ :=
    eq_of_isPairwiseEvenSorted_of_prefixCount_mono hABC hABC' hmono hmono' hfib_sorted
  rw [← hmonA K, ← hmonA' K]

/-- Every cubic fiber of the cycle cut map contains a unique pairwise even-sorted cubic
monomial. -/
theorem existsUnique_pairwiseEvenSorted_cubic_monomial (K : Type*) [CommRing K] {n : ℕ}
    (A B C : EvenSubset n) :
    ∃! m : MvPolynomial (EvenSubset n) K,
      ∃ X Y Z : EvenSubset n,
        m = MvPolynomial.X X * MvPolynomial.X Y * MvPolynomial.X Z ∧
        charVec X.1 + charVec Y.1 + charVec Z.1 =
          charVec A.1 + charVec B.1 + charVec C.1 ∧
        IsPairwiseEvenSorted X Y Z := by
  obtain ⟨X₀, Y₀, Z₀, hfib₀, hsort₀, _⟩ := exists_isPairwiseEvenSorted_of_fiber A B C
  refine ⟨MvPolynomial.X X₀ * MvPolynomial.X Y₀ * MvPolynomial.X Z₀,
    ⟨X₀, Y₀, Z₀, rfl, hfib₀, hsort₀⟩, ?_⟩
  rintro _ ⟨X, Y, Z, rfl, hfib, hsort⟩
  exact unique_isPairwiseEvenSorted_of_fiber K hsort hsort₀ (hfib.trans hfib₀.symm)

end Papers.arxiv_2609_11512

