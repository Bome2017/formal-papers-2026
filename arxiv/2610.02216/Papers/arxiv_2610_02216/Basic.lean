module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enkai Zhang, "Exact diameter compression
   for four-point sumset cardinalities", arXiv:2610.02216, https://arxiv.org/abs/2610.02216.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.IntegerSumset.Affine
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Order.Lattice.Nat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Basic Definitions and Compression Reduction for Four-Point Sumsets

This module establishes the foundational definitions, normalization lemmas, and universal
diameter compression framework for `h`-fold sumsets `h • A` of finite sets of integers `A ⊆ ℤ`
under standard Lean axioms.

## Main declarations

* `multisetCount`, `multisetCount_def`, `multisetCount_zero`, `multisetCount_one`,
  `multisetCount_two`, `multisetCount_three`, `multisetCount_strictMono`, `multisetCount_mono`:
  the four-element multiset count `M_j = Nat.choose (j + 3) 3` and its monotonicity.
* `multisetCountInt`, `multisetCountInt_def`, `multisetCountInt_ofNat`,
  `multisetCountInt_neg_one`: integer-indexed extension of `multisetCount` vanishing on negative
  integers.
* `maxRulerDiam`, `maxRulerDiam_def`: the `B_h`-ruler diameter `D_h^{max} = Nat.choose (h + 2) 2 +
  h % 2`.
* `rigidityDiam`, `rigidityDiam_def`: the defect-seventeen diameter `d_h = (h - 3) * (h - 1)`.
* `sumsetCardSpectrum`, `sumsetCardSpectrum_def`, `mem_sumsetCardSpectrum_iff`,
  `intervalSumsetCardSpectrum`, `intervalSumsetCardSpectrum_def`,
  `mem_intervalSumsetCardSpectrum_iff`, `intervalSumsetCardSpectrum_subset`,
  `intervalSumsetCardSpectrum_mono`: global and interval-bounded sumset cardinality spectra.
* `card_nsmul_le_multisetCount`, `exists_universalDiameter_witness`: upper bound
  `(h • A).card ≤ multisetCount h` for four-element sets and finiteness of the universal
  interval diameter.
* `universalDiameter`, `universalDiameter_def`, `universalDiameter_spec`,
  `universalDiameter_le_iff`, `lt_universalDiameter_of_notMem`: the universal diameter `\nu(h, k)`.
* `diam`, `diam_def`, `diffGcd`, `diffGcd_def`, `IsPrimitive`, `isPrimitive_def`,
  `isPrimitive_iff`, `normDiam`, `normDiam_def`, `defect`, `defect_def`, `minDefectDiam`,
  `minDefectDiam_def`, `minDefectDiam_le`, `le_minDefectDiam`: diameter, difference gcd,
  primitivity, normalized diameter, sumset defect, and minimum defect diameter `\eta_\delta(h)`.
* `fourSet`, `fourSet_def`, `fourVec`, `fourVec_def`, `fourSet_card`, `fourSet_isNormalized`,
  `fourSet_diffGcd_eq_one`, `fourSet_diam`, `fourSet_normDiam`, `fourSet_reflectAt`:
  canonical four-element sets `{0, a, b, D}` and their normalization and reflection identities.
* `exists_isNormalized_fourSet_of_isNormalized`, `exists_normalized_fourSet_eq_card_nsmul`,
  `normDiam_eq_of_isAffineEquiv`, `normDiam_eq_diam_of_isNormalized`,
  `replacement_le_universalDiameter`: affine invariance of normalized diameter, normalized
  representative reduction with `a + b ≤ D`, and the replacement criterion for `\nu(h, 4)`.

## Source correspondence

* `main.tex`: `\label{sec:intro}`,
  `\label{eq:ruler}`.
* `relations.tex`: `\label{sec:coverage}`, `\label{lem:replacement}`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Pointwise

namespace Finset
export PaperLib.Finset (Icc_add_Icc_int nsmul_Icc_int card_nsmul_Icc_int
  nsmul_Icc_int_zero_right card_add_ge_of_nonempty card_sum_fin_ge_of_nonempty
  reflectAt reflectAt_def mem_reflectAt card_reflectAt reflectAt_add
  reflectAt_nsmul reflectAt_reflectAt reflectAt_nonempty
  IsAffineEquiv isAffineEquiv_def isAffineEquiv_iff isAffineEquiv_equivalence
  isAffineEquiv_reflectAt card_eq_one_isAffineEquiv card_eq_two_isAffineEquiv
  Icc_not_isAffineEquiv_Icc_union_succ
  IsNormalized isNormalized_def isNormalized_iff
  isNormalized_of_min'_eq_zero_gcd_eq_one isNormalized_reflectAt_max'_iff
  exists_isNormalized_isAffineEquiv)
end Finset

namespace Papers.arxiv_2610_02216

/-! ### Multiset Counts and Benchmark Diameter Functions -/

section Counts

/-- Number of multisets of size `j` chosen from four elements: `M_j = Nat.choose (j + 3) 3`. -/
def multisetCount (j : ℕ) : ℕ :=
  Nat.choose (j + 3) 3

/-- Definitional unfolding of `multisetCount`. -/
theorem multisetCount_def (j : ℕ) : multisetCount j = Nat.choose (j + 3) 3 :=
  rfl

/-- Evaluation of `multisetCount` at `0`. -/
@[simp]
theorem multisetCount_zero : multisetCount 0 = 1 :=
  rfl

/-- Evaluation of `multisetCount` at `1`. -/
@[simp]
theorem multisetCount_one : multisetCount 1 = 4 :=
  rfl

/-- Evaluation of `multisetCount` at `2`. -/
@[simp]
theorem multisetCount_two : multisetCount 2 = 10 :=
  rfl

/-- Evaluation of `multisetCount` at `3`. -/
@[simp]
theorem multisetCount_three : multisetCount 3 = 20 :=
  rfl

/-- `multisetCount` is strictly increasing on `ℕ`. -/
theorem multisetCount_strictMono : StrictMono multisetCount := by
  refine strictMono_nat_of_lt_succ fun j ↦ ?_
  have hsucc : multisetCount (j + 1) = Nat.choose (j + 3) 2 + multisetCount j := by
    rw [multisetCount_def, multisetCount_def, Nat.add_right_comm j 1 3]
    exact Nat.choose_succ_succ (j + 3) 2
  have hpos : 0 < Nat.choose (j + 3) 2 := Nat.choose_pos (by omega)
  omega

/-- `multisetCount` is monotone on `ℕ`. -/
theorem multisetCount_mono : Monotone multisetCount :=
  multisetCount_strictMono.monotone

/-- Integer-indexed extension of `multisetCount`, returning `M_j` for `j ≥ 0` and `0` for
`j < 0`. -/
def multisetCountInt (j : ℤ) : ℕ :=
  if 0 ≤ j then multisetCount j.toNat else 0

/-- Definitional unfolding of `multisetCountInt`. -/
theorem multisetCountInt_def (j : ℤ) :
    multisetCountInt j = if 0 ≤ j then multisetCount j.toNat else 0 :=
  rfl

/-- On nonnegative integers `(n : ℤ)`, `multisetCountInt` agrees with `multisetCount n`. -/
@[simp]
theorem multisetCountInt_ofNat (n : ℕ) : multisetCountInt (n : ℤ) = multisetCount n := by
  simp [multisetCountInt_def]

/-- On negative integers, `multisetCountInt` vanishes. -/
@[simp]
theorem multisetCountInt_negSucc (n : ℕ) : multisetCountInt (Int.negSucc n) = 0 := by
  rw [multisetCountInt_def, ite_eq_right_iff]
  intro h
  omega

/-- Evaluation of `multisetCountInt` at `-1`. -/
@[simp]
theorem multisetCountInt_neg_one : multisetCountInt (-1 : ℤ) = 0 :=
  rfl

/-- Evaluation of `multisetCountInt` on any negative integer. -/
theorem multisetCountInt_of_neg {j : ℤ} (hj : j < 0) : multisetCountInt j = 0 := by
  rw [multisetCountInt_def, ite_eq_right_iff]
  intro h
  omega

/-- Evaluation of `multisetCountInt` on any nonnegative integer. -/
theorem multisetCountInt_of_nonneg {j : ℤ} (hj : 0 ≤ j) :
    multisetCountInt j = multisetCount j.toNat := by
  rw [multisetCountInt_def, ite_eq_left_iff]
  intro h
  exact False.elim (h hj)

/-- Least diameter of a four-mark `B_h`-ruler: `Nat.choose (h + 2) 2 + h % 2`. -/
def maxRulerDiam (h : ℕ) : ℕ :=
  Nat.choose (h + 2) 2 + h % 2

/-- Definitional unfolding of `maxRulerDiam`. -/
theorem maxRulerDiam_def (h : ℕ) : maxRulerDiam h = Nat.choose (h + 2) 2 + h % 2 :=
  rfl

/-- Minimum normalized diameter at defect seventeen for `h ≥ 9`: `(h - 3) * (h - 1)`. -/
def rigidityDiam (h : ℕ) : ℕ :=
  (h - 3) * (h - 1)

/-- Definitional unfolding of `rigidityDiam`. -/
theorem rigidityDiam_def (h : ℕ) : rigidityDiam h = (h - 3) * (h - 1) :=
  rfl

end Counts

/-! ### Sumset Cardinality Spectra and Universal Diameter -/

section Spectra

/-- Set of cardinalities `(h • A).card` attained by `k`-element subsets `A ⊆ ℤ`. -/
def sumsetCardSpectrum (h k : ℕ) : Set ℕ :=
  {n | ∃ A : Finset ℤ, A.card = k ∧ (h • A).card = n}

/-- Definitional unfolding of `sumsetCardSpectrum`. -/
theorem sumsetCardSpectrum_def (h k : ℕ) :
    sumsetCardSpectrum h k = {n | ∃ A : Finset ℤ, A.card = k ∧ (h • A).card = n} :=
  rfl

/-- Membership characterization for `sumsetCardSpectrum`. -/
@[simp]
theorem mem_sumsetCardSpectrum_iff {h k n : ℕ} :
    n ∈ sumsetCardSpectrum h k ↔ ∃ A : Finset ℤ, A.card = k ∧ (h • A).card = n :=
  Iff.rfl

/-- Set of cardinalities `(h • A).card` attained by `k`-element subsets `A ⊆ [0, D] ∩ ℤ`. -/
def intervalSumsetCardSpectrum (h k D : ℕ) : Set ℕ :=
  {n | ∃ A : Finset ℤ, A ⊆ Finset.Icc 0 (D : ℤ) ∧ A.card = k ∧ (h • A).card = n}

/-- Definitional unfolding of `intervalSumsetCardSpectrum`. -/
theorem intervalSumsetCardSpectrum_def (h k D : ℕ) :
    intervalSumsetCardSpectrum h k D =
      {n | ∃ A : Finset ℤ, A ⊆ Finset.Icc 0 (D : ℤ) ∧ A.card = k ∧ (h • A).card = n} :=
  rfl

/-- Membership characterization for `intervalSumsetCardSpectrum`. -/
@[simp]
theorem mem_intervalSumsetCardSpectrum_iff {h k D n : ℕ} :
    n ∈ intervalSumsetCardSpectrum h k D ↔
      ∃ A : Finset ℤ, A ⊆ Finset.Icc 0 (D : ℤ) ∧ A.card = k ∧ (h • A).card = n :=
  Iff.rfl

/-- Every interval-realized sumset cardinality belongs to the unrestricted spectrum. -/
theorem intervalSumsetCardSpectrum_subset (h k D : ℕ) :
    intervalSumsetCardSpectrum h k D ⊆ sumsetCardSpectrum h k := by
  rintro n ⟨A, _, hcard, hnsmul⟩
  exact ⟨A, hcard, hnsmul⟩

/-- `intervalSumsetCardSpectrum` is monotone in the interval bound `D`. -/
theorem intervalSumsetCardSpectrum_mono {h k D₁ D₂ : ℕ} (hD : D₁ ≤ D₂) :
    intervalSumsetCardSpectrum h k D₁ ⊆ intervalSumsetCardSpectrum h k D₂ := by
  rintro n ⟨A, hsub, hcard, hnsmul⟩
  exact ⟨A, hsub.trans (Finset.Icc_subset_Icc_right (Int.ofNat_le.mpr hD)), hcard, hnsmul⟩

private def simplex (h k : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun _ : Fin k ↦ Finset.range (h + 1)).filter (fun t ↦ ∑ i, t i = h)

private lemma mem_simplex {h k : ℕ} {t : Fin k → ℕ} :
    t ∈ simplex h k ↔ ∑ i, t i = h := by
  constructor
  · intro ht
    exact (Finset.mem_filter.mp ht).2
  · intro hsum
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ ?_, hsum⟩
    rw [Finset.mem_range, Nat.lt_succ_iff, ← hsum]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

private lemma nsmul_subset_image_simplex {A : Finset ℤ} {k : ℕ} (e : Fin k ≃ A) (h : ℕ) :
    h • A ⊆ (simplex h k).image (fun t ↦ ∑ i : Fin k, (t i : ℤ) * (e i : ℤ)) := by
  induction h with
  | zero =>
    intro z hz
    rw [zero_nsmul, Finset.mem_zero] at hz
    subst hz
    exact Finset.mem_image.mpr ⟨fun _ ↦ 0, mem_simplex.mpr (by simp), by simp⟩
  | succ h ih =>
    intro z hz
    rw [succ_nsmul] at hz
    obtain ⟨z₀, hz₀, a, ha, rfl⟩ := Finset.mem_add.mp hz
    obtain ⟨t₀, ht₀, rfl⟩ := Finset.mem_image.mp (ih hz₀)
    let i₀ : Fin k := e.symm ⟨a, ha⟩
    refine Finset.mem_image.mpr ⟨Function.update t₀ i₀ (t₀ i₀ + 1), mem_simplex.mpr ?_, ?_⟩
    · have hsum : ∑ i : Fin k, Function.update t₀ i₀ (t₀ i₀ + 1) i =
          ∑ i : Fin k, (t₀ i + if i = i₀ then 1 else 0) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Function.update_apply]
        split_ifs with hi <;> simp [hi]
      rw [hsum, Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left_iff.mpr
        (fun hnot ↦ False.elim (hnot (Finset.mem_univ i₀))), mem_simplex.mp ht₀]
    · have hsum : ∑ i : Fin k, ((Function.update t₀ i₀ (t₀ i₀ + 1) i : ℕ) : ℤ) * (e i : ℤ) =
          ∑ i : Fin k, ((t₀ i : ℤ) * (e i : ℤ) + if i = i₀ then (e i₀ : ℤ) else 0) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Function.update_apply]
        split_ifs with hi <;> simp [hi, add_mul]
      rw [hsum, Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left_iff.mpr
        (fun hnot ↦ False.elim (hnot (Finset.mem_univ i₀)))]
      simp [i₀]

private lemma card_simplex_one (h : ℕ) : (simplex h 1).card = 1 := by
  have hset : simplex h 1 = {fun _ : Fin 1 ↦ h} := by
    ext t
    simp only [mem_simplex, Finset.mem_singleton, Fin.sum_univ_one]
    constructor
    · intro ht
      ext i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      exact ht
    · rintro rfl
      rfl
  rw [hset, Finset.card_singleton]

private lemma card_simplex_add_two (h k : ℕ) :
    (simplex h (k + 2)).card = ∑ a ∈ Finset.range (h + 1), (simplex a (k + 1)).card := by
  rw [← Finset.card_sigma]
  symm
  refine Finset.card_bij (fun p _ ↦ Fin.snoc p.2 (h - p.1)) ?_ ?_ ?_
  · rintro ⟨a, t⟩ hp
    rw [Finset.mem_sigma, Finset.mem_range, Nat.lt_succ_iff, mem_simplex] at hp
    rw [mem_simplex, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    rw [hp.2, Nat.add_sub_of_le hp.1]
  · rintro ⟨a₁, t₁⟩ hp₁ ⟨a₂, t₂⟩ hp₂ hsnoc
    have ht : t₁ = t₂ := by
      ext i
      simpa using congrFun hsnoc i.castSucc
    subst ht
    rw [Finset.mem_sigma, Finset.mem_range, Nat.lt_succ_iff, mem_simplex] at hp₁ hp₂
    have ha : a₁ = a₂ := hp₁.2.symm.trans hp₂.2
    subst ha
    rfl
  · intro s hs
    rw [mem_simplex, Fin.sum_univ_castSucc] at hs
    refine ⟨⟨∑ i : Fin (k + 1), s i.castSucc, fun i ↦ s i.castSucc⟩,
      Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp; omega), mem_simplex.mpr rfl⟩, ?_⟩
    ext i
    cases i using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last]
      omega
    | cast j => simp

private lemma card_simplex_succ (h k : ℕ) :
    (simplex h (k + 1)).card = (h + k).choose k := by
  induction k generalizing h with
  | zero =>
    rw [card_simplex_one]
    simp
  | succ k ih =>
    rw [card_simplex_add_two]
    simp_rw [ih]
    exact Nat.sum_range_add_choose h k

private lemma card_simplex_le (h k : ℕ) : (simplex h k).card ≤ (h + k).choose k := by
  cases k with
  | zero =>
    calc (simplex h 0).card
        ≤ (Fintype.piFinset fun _ : Fin 0 ↦ Finset.range (h + 1)).card :=
          Finset.card_filter_le _ _
      _ = 1 := by simp
      _ = (h + 0).choose 0 := by simp
  | succ k =>
    rw [card_simplex_succ]
    have hle : (h + k).choose k ≤ (h + k + 1).choose (k + 1) := by
      rw [Nat.choose_succ_succ]
      omega
    simpa [Nat.add_assoc] using hle

private lemma card_nsmul_le_choose {A : Finset ℤ} {k : ℕ} (hA : A.card = k) (h : ℕ) :
    (h • A).card ≤ (h + k).choose k := by
  let e : Fin k ≃ A := (Fintype.equivFinOfCardEq (by simpa using hA)).symm
  calc (h • A).card
      ≤ ((simplex h k).image (fun t ↦ ∑ i : Fin k, (t i : ℤ) * (e i : ℤ))).card :=
        Finset.card_le_card (nsmul_subset_image_simplex e h)
    _ ≤ (simplex h k).card := Finset.card_image_le
    _ ≤ (h + k).choose k := card_simplex_le h k

/-- Every four-element integer set `A` satisfies `(h • A).card ≤ multisetCount h` for all `h`. -/
theorem card_nsmul_le_multisetCount {A : Finset ℤ} (hA : A.card = 4) (h : ℕ) :
    (h • A).card ≤ multisetCount h := by
  let e : Fin 4 ≃ A := (Fintype.equivFinOfCardEq (by simpa using hA)).symm
  calc (h • A).card
      ≤ ((simplex h 4).image (fun t ↦ ∑ i : Fin 4, (t i : ℤ) * (e i : ℤ))).card :=
        Finset.card_le_card (nsmul_subset_image_simplex e h)
    _ ≤ (simplex h 4).card := Finset.card_image_le
    _ = multisetCount h := by
      rw [card_simplex_succ h 3, multisetCount_def]

private lemma exists_interval_realization {h k n : ℕ} (hn : n ∈ sumsetCardSpectrum h k) :
    ∃ D : ℕ, n ∈ intervalSumsetCardSpectrum h k D := by
  obtain ⟨A, hcard, hnsmul⟩ := mem_sumsetCardSpectrum_iff.mp hn
  cases k with
  | zero =>
    have hAempty : A = ∅ := Finset.card_eq_zero.mp hcard
    subst hAempty
    refine ⟨0, mem_intervalSumsetCardSpectrum_iff.mpr ⟨∅, Finset.empty_subset _, hcard, hnsmul⟩⟩
  | succ m =>
    have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
    let a₀ : ℤ := A.min' hAne
    let a₁ : ℤ := A.max' hAne
    have ha₀₁ : a₀ ≤ a₁ := Finset.min'_le A a₁ (Finset.max'_mem A hAne)
    let B : Finset ℤ := A.image (fun x ↦ x - a₀)
    have hAB : Finset.IsAffineEquiv A B := by
      refine ⟨1, -a₀, one_ne_zero, ?_⟩
      ext q
      simp only [B, Finset.mem_image]
      constructor
      · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨x, hx, by push_cast; ring⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x - a₀, ⟨x, hx, rfl⟩, by push_cast; ring⟩
    let D : ℕ := (a₁ - a₀).toNat
    have hD_cast : (D : ℤ) = a₁ - a₀ := Int.toNat_of_nonneg (sub_nonneg.mpr ha₀₁)
    refine ⟨D, mem_intervalSumsetCardSpectrum_iff.mpr ⟨B, ?_, ?_, ?_⟩⟩
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      rw [Finset.mem_Icc, hD_cast]
      have hx₀ : a₀ ≤ x := Finset.min'_le A x hx
      have hx₁ : x ≤ a₁ := Finset.le_max' A x hx
      omega
    · rw [← hAB.card_eq, hcard]
    · rw [← hAB.card_nsmul_eq h, hnsmul]

/-- For every `h` and `k`, there exists `D : ℕ` such that every `k`-point `h`-fold sumset
cardinality is realized inside `[0, D] ∩ ℤ`. -/
theorem exists_universalDiameter_witness (h k : ℕ) :
    ∃ D : ℕ, sumsetCardSpectrum h k = intervalSumsetCardSpectrum h k D := by
  classical
  let N : ℕ := (h + k).choose k
  let S : Finset ℕ := (Finset.range (N + 1)).filter (fun n ↦ n ∈ sumsetCardSpectrum h k)
  let f : ℕ → ℕ := fun n ↦
    if hn : n ∈ sumsetCardSpectrum h k then Classical.choose (exists_interval_realization hn) else 0
  refine ⟨S.sup f, Set.Subset.antisymm ?_ (intervalSumsetCardSpectrum_subset h k (S.sup f))⟩
  intro n hn
  obtain ⟨A, hcard, hnsmul⟩ := mem_sumsetCardSpectrum_iff.mp hn
  have hn_le : n ≤ N := hnsmul ▸ card_nsmul_le_choose hcard h
  have hnS : n ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hn_le), hn⟩
  have hle : f n ≤ S.sup f := Finset.le_sup hnS
  have hspec :
      n ∈ intervalSumsetCardSpectrum h k (Classical.choose (exists_interval_realization hn)) :=
    Classical.choose_spec (exists_interval_realization hn)
  have hf_eq : f n = Classical.choose (exists_interval_realization hn) := by
    dsimp [f]
    split_ifs
    rfl
  rw [hf_eq] at hle
  exact intervalSumsetCardSpectrum_mono hle hspec

/-- Least interval diameter `D : ℕ` such that `[0, D] ∩ ℤ` realizes all `h`-fold sumset
cardinalities of `k`-element integer sets. -/
noncomputable def universalDiameter (h k : ℕ) : ℕ :=
  @Nat.find (fun D ↦ sumsetCardSpectrum h k = intervalSumsetCardSpectrum h k D)
    (Classical.decPred _) (exists_universalDiameter_witness h k)

/-- Definitional unfolding of `universalDiameter`. -/
theorem universalDiameter_def (h k : ℕ) :
    universalDiameter h k =
      @Nat.find (fun D ↦ sumsetCardSpectrum h k = intervalSumsetCardSpectrum h k D)
        (Classical.decPred _) (exists_universalDiameter_witness h k) :=
  rfl

/-- `universalDiameter h k` realizes the full `k`-point `h`-fold sumset cardinality spectrum. -/
theorem universalDiameter_spec (h k : ℕ) :
    sumsetCardSpectrum h k = intervalSumsetCardSpectrum h k (universalDiameter h k) :=
  @Nat.find_spec (fun D ↦ sumsetCardSpectrum h k = intervalSumsetCardSpectrum h k D)
    (Classical.decPred _) (exists_universalDiameter_witness h k)

/-- `universalDiameter h k ≤ D` if and only if `[0, D] ∩ ℤ` realizes the full spectrum. -/
theorem universalDiameter_le_iff {h k D : ℕ} :
    universalDiameter h k ≤ D ↔ sumsetCardSpectrum h k = intervalSumsetCardSpectrum h k D := by
  constructor
  · intro hle
    refine Set.Subset.antisymm ?_ (intervalSumsetCardSpectrum_subset h k D)
    rw [universalDiameter_spec h k]
    exact intervalSumsetCardSpectrum_mono hle
  · intro heq
    exact @Nat.find_min' (fun D' ↦ sumsetCardSpectrum h k = intervalSumsetCardSpectrum h k D')
      (Classical.decPred _) (exists_universalDiameter_witness h k) D heq

/-- If an attainable cardinality `n ∈ sumsetCardSpectrum h k` does not occur in `[0, D] ∩ ℤ`,
then `D < universalDiameter h k`. -/
theorem lt_universalDiameter_of_notMem {h k D n : ℕ}
    (hn : n ∈ sumsetCardSpectrum h k) (hnot : n ∉ intervalSumsetCardSpectrum h k D) :
    D < universalDiameter h k := by
  by_contra hle
  push Not at hle
  rw [universalDiameter_le_iff.mp hle] at hn
  exact hnot hn

end Spectra

/-! ### Diameter, Difference GCD, Normalized Diameter, and Defect -/

section Invariants

/-- Diameter `max A - min A` of a finite integer set `A`, returning `0` when `A` is empty. -/
def diam (A : Finset ℤ) : ℕ :=
  if hA : A.Nonempty then (A.max' hA - A.min' hA).toNat else 0

/-- Definitional unfolding of `diam`. -/
theorem diam_def (A : Finset ℤ) :
    diam A = if hA : A.Nonempty then (A.max' hA - A.min' hA).toNat else 0 :=
  rfl

/-- The diameter of the empty set is `0`. -/
@[simp]
theorem diam_empty : diam ∅ = 0 :=
  rfl

/-- Evaluation of `diam` on a nonempty finset `A`. -/
theorem diam_of_nonempty {A : Finset ℤ} (hA : A.Nonempty) :
    diam A = (A.max' hA - A.min' hA).toNat := by
  rw [diam_def]
  split_ifs
  rfl

private lemma diam_eq_natAbs_of_nonempty {A : Finset ℤ} (hA : A.Nonempty) :
    diam A = (A.max' hA - A.min' hA).natAbs := by
  rw [diam_of_nonempty hA]
  have hle : A.min' hA ≤ A.max' hA := Finset.min'_le A _ (Finset.max'_mem A hA)
  omega

/-- `0 < diam A` if and only if `2 ≤ A.card`. -/
theorem diam_pos_iff {A : Finset ℤ} : 0 < diam A ↔ 2 ≤ A.card := by
  constructor
  · intro hpos
    by_contra hlt
    push Not at hlt
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : A.card ≤ 1) with h0 | h1
    · rw [Finset.card_eq_zero.mp h0, diam_empty] at hpos
      omega
    · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
      have hne : ({x} : Finset ℤ).Nonempty := Finset.singleton_nonempty x
      rw [diam_of_nonempty hne] at hpos
      simp at hpos
  · intro hcard
    have hne : A.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
    have hx_le : x ≤ A.max' hne := Finset.le_max' A x hx
    have hy_le : y ≤ A.max' hne := Finset.le_max' A y hy
    have hx_ge : A.min' hne ≤ x := Finset.min'_le A x hx
    have hy_ge : A.min' hne ≤ y := Finset.min'_le A y hy
    rw [diam_of_nonempty hne]
    omega

/-- Greatest common divisor of all pairwise differences `x - y` (`x, y ∈ A`). -/
def diffGcd (A : Finset ℤ) : ℕ :=
  (A ×ˢ A).gcd (fun p ↦ (p.1 - p.2).natAbs)

/-- Definitional unfolding of `diffGcd`. -/
theorem diffGcd_def (A : Finset ℤ) :
    diffGcd A = (A ×ˢ A).gcd (fun p ↦ (p.1 - p.2).natAbs) :=
  rfl

/-- The difference gcd of the empty set is `0`. -/
@[simp]
theorem diffGcd_empty : diffGcd ∅ = 0 :=
  rfl

/-- `diffGcd A` divides `diam A` for every `A : Finset ℤ`. -/
theorem diffGcd_dvd_diam (A : Finset ℤ) : diffGcd A ∣ diam A := by
  by_cases hA : A.Nonempty
  · rw [diam_eq_natAbs_of_nonempty hA, diffGcd_def]
    exact Finset.gcd_dvd (b := (A.max' hA, A.min' hA))
      (Finset.mem_product.mpr ⟨Finset.max'_mem A hA, Finset.min'_mem A hA⟩)
  · rw [diam_def]
    split_ifs
    exact dvd_zero _

/-- `0 < diffGcd A` if and only if `2 ≤ A.card`. -/
theorem diffGcd_pos_iff {A : Finset ℤ} : 0 < diffGcd A ↔ 2 ≤ A.card := by
  rw [Nat.pos_iff_ne_zero, diffGcd_def, ne_eq, Finset.gcd_eq_zero_iff]
  push Not
  constructor
  · rintro ⟨⟨x, y⟩, hxy, hne⟩
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
    have hne' : x ≠ y := fun h ↦ hne (by simp [h])
    exact Finset.one_lt_card.mpr ⟨x, hx, y, hy, hne'⟩
  · intro hcard
    obtain ⟨x, hx, y, hy, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
    exact ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩,
      fun h ↦ hne (sub_eq_zero.mp (Int.natAbs_eq_zero.mp h))⟩

/-- Every normalized integer finset has difference gcd equal to `1`. -/
theorem diffGcd_eq_one_of_isNormalized {A : Finset ℤ} (hA : A.IsNormalized) : diffGcd A = 1 := by
  refine Nat.dvd_one.mp (hA.gcd_eq_one ▸ Finset.dvd_gcd fun x hx ↦ ?_)
  have hdvd : diffGcd A ∣ (x - 0).natAbs := by
    rw [diffGcd_def]
    exact Finset.gcd_dvd (b := (x, 0)) (Finset.mem_product.mpr ⟨hx, hA.zero_mem⟩)
  simpa using hdvd

/-- A finite integer set `A` is *primitive* if the gcd of all pairwise differences is `1`. -/
def IsPrimitive (A : Finset ℤ) : Prop :=
  diffGcd A = 1

/-- Definitional unfolding of `IsPrimitive`. -/
theorem isPrimitive_def (A : Finset ℤ) : IsPrimitive A = (diffGcd A = 1) :=
  rfl

/-- Logical characterization of `IsPrimitive`. -/
@[simp, grind =]
theorem isPrimitive_iff {A : Finset ℤ} : IsPrimitive A ↔ diffGcd A = 1 :=
  Iff.rfl

/-- Every normalized integer finset is primitive. -/
theorem isPrimitive_of_isNormalized {A : Finset ℤ} (hA : A.IsNormalized) : IsPrimitive A :=
  diffGcd_eq_one_of_isNormalized hA

/-- Normalized diameter `diam A / diffGcd A` of a finite integer set `A`. -/
def normDiam (A : Finset ℤ) : ℕ :=
  diam A / diffGcd A

/-- Definitional unfolding of `normDiam`. -/
theorem normDiam_def (A : Finset ℤ) : normDiam A = diam A / diffGcd A :=
  rfl

/-- The normalized diameter of the empty set is `0`. -/
@[simp]
theorem normDiam_empty : normDiam ∅ = 0 :=
  rfl

/-- For a primitive set `A`, `normDiam A = diam A`. -/
theorem normDiam_eq_diam_of_isPrimitive {A : Finset ℤ} (hA : IsPrimitive A) :
    normDiam A = diam A := by
  rw [normDiam_def, isPrimitive_iff.mp hA, Nat.div_one]

/-- For a normalized set `A`, `normDiam A = diam A`. -/
theorem normDiam_eq_diam_of_isNormalized {A : Finset ℤ} (hA : A.IsNormalized) :
    normDiam A = diam A :=
  normDiam_eq_diam_of_isPrimitive (isPrimitive_of_isNormalized hA)

/-- Sumset defect `multisetCount h - (h • A).card` of a finite integer set `A` at order `h`. -/
def defect (h : ℕ) (A : Finset ℤ) : ℕ :=
  multisetCount h - (h • A).card

/-- Definitional unfolding of `defect`. -/
theorem defect_def (h : ℕ) (A : Finset ℤ) : defect h A = multisetCount h - (h • A).card :=
  rfl

/-- For a four-element set `A`, `defect h A + (h • A).card = multisetCount h`. -/
theorem defect_add_card {A : Finset ℤ} (hA : A.card = 4) (h : ℕ) :
    defect h A + (h • A).card = multisetCount h :=
  Nat.sub_add_cancel (card_nsmul_le_multisetCount hA h)

/-- For a four-element set `A`, `(h • A).card = multisetCount h - defect h A`. -/
theorem card_nsmul_eq_sub_defect {A : Finset ℤ} (hA : A.card = 4) (h : ℕ) :
    (h • A).card = multisetCount h - defect h A := by
  have hsum := defect_add_card hA h
  omega

/-- For a four-element set `A`, `defect h A = 0` iff `(h • A).card = multisetCount h`. -/
theorem defect_eq_zero_iff {A : Finset ℤ} (hA : A.card = 4) (h : ℕ) :
    defect h A = 0 ↔ (h • A).card = multisetCount h := by
  have hle := card_nsmul_le_multisetCount hA h
  rw [defect_def]
  omega

/-- Characterization of `defect h A = δ` for a four-element set `A`. -/
theorem defect_eq_iff {A : Finset ℤ} (hA : A.card = 4) {h δ : ℕ}
    (hδ : δ ≤ multisetCount h) :
    defect h A = δ ↔ (h • A).card = multisetCount h - δ := by
  have hle := card_nsmul_le_multisetCount hA h
  rw [defect_def]
  omega

/-- Rational affine equivalence preserves `defect h` for every `h : ℕ`. -/
theorem defect_eq_of_isAffineEquiv {A B : Finset ℤ} (hAB : Finset.IsAffineEquiv A B) (h : ℕ) :
    defect h A = defect h B := by
  rw [defect_def, defect_def, hAB.card_nsmul_eq h]

/-- Minimum normalized diameter `\eta_\delta(h)` among four-element sets of defect `\delta`. -/
noncomputable def minDefectDiam (h δ : ℕ) : ℕ :=
  sInf {d : ℕ | ∃ A : Finset ℤ, A.card = 4 ∧ defect h A = δ ∧ normDiam A = d}

/-- Definitional unfolding of `minDefectDiam`. -/
theorem minDefectDiam_def (h δ : ℕ) :
    minDefectDiam h δ =
      sInf {d : ℕ | ∃ A : Finset ℤ, A.card = 4 ∧ defect h A = δ ∧ normDiam A = d} :=
  rfl

/-- Any four-element set `A` with `defect h A = δ` gives an upper bound `minDefectDiam h δ ≤
normDiam A`. -/
theorem minDefectDiam_le {h δ : ℕ} {A : Finset ℤ} (hA : A.card = 4) (hdef : defect h A = δ) :
    minDefectDiam h δ ≤ normDiam A :=
  Nat.sInf_le ⟨A, hA, hdef, rfl⟩

/-- If `δ` is an attainable defect at order `h` and every witnessing four-set has normalized
diameter at least `d`, then `d ≤ minDefectDiam h δ`. -/
theorem le_minDefectDiam {h δ d : ℕ}
    (hne : ∃ A : Finset ℤ, A.card = 4 ∧ defect h A = δ)
    (hle : ∀ A : Finset ℤ, A.card = 4 → defect h A = δ → d ≤ normDiam A) :
    d ≤ minDefectDiam h δ := by
  obtain ⟨A₀, hA₀, hdef₀⟩ := hne
  refine le_csInf ⟨normDiam A₀, A₀, hA₀, hdef₀, rfl⟩ ?_
  rintro d' ⟨A, hA, hdef, rfl⟩
  exact hle A hA hdef

/-- Whenever `δ` is an attainable defect at order `h`, `minDefectDiam h δ` is attained by some
four-element set `A`. -/
theorem exists_eq_minDefectDiam {h δ : ℕ} (hne : ∃ A : Finset ℤ, A.card = 4 ∧ defect h A = δ) :
    ∃ A : Finset ℤ, A.card = 4 ∧ defect h A = δ ∧ normDiam A = minDefectDiam h δ := by
  obtain ⟨A₀, hA₀, hdef₀⟩ := hne
  exact Nat.sInf_mem
    (s := {d : ℕ | ∃ A : Finset ℤ, A.card = 4 ∧ defect h A = δ ∧ normDiam A = d})
    ⟨normDiam A₀, A₀, hA₀, hdef₀, rfl⟩

/-- Characterization of `minDefectDiam h δ = d` when defect `δ` is attainable at order `h`. -/
theorem minDefectDiam_eq_iff {h δ d : ℕ} (hne : ∃ A : Finset ℤ, A.card = 4 ∧ defect h A = δ) :
    minDefectDiam h δ = d ↔
      (∃ A : Finset ℤ, A.card = 4 ∧ defect h A = δ ∧ normDiam A = d) ∧
      (∀ A : Finset ℤ, A.card = 4 → defect h A = δ → d ≤ normDiam A) := by
  constructor
  · rintro rfl
    exact ⟨exists_eq_minDefectDiam hne, fun A hA hdef ↦ minDefectDiam_le hA hdef⟩
  · rintro ⟨⟨A, hA, hdef, rfl⟩, hle⟩
    exact le_antisymm (minDefectDiam_le hA hdef) (le_minDefectDiam hne hle)

end Invariants

/-! ### Canonical Four-Point Sets and Affine Normalization -/

section FourPoint

/-- Canonical four-element integer set `{0, a, b, D}`. -/
def fourSet (a b D : ℕ) : Finset ℤ :=
  {0, (a : ℤ), (b : ℤ), (D : ℤ)}

/-- Definitional unfolding of `fourSet`. -/
theorem fourSet_def (a b D : ℕ) : fourSet a b D = {0, (a : ℤ), (b : ℤ), (D : ℤ)} :=
  rfl

/-- Membership characterization for `fourSet`. -/
@[simp]
theorem mem_fourSet {a b D : ℕ} {x : ℤ} :
    x ∈ fourSet a b D ↔ x = 0 ∨ x = a ∨ x = b ∨ x = D := by
  simp [fourSet_def]

/-- Ordered four-element vector `![0, a, b, D] : Fin 4 → ℤ`. -/
def fourVec (a b D : ℕ) : Fin 4 → ℤ :=
  ![0, (a : ℤ), (b : ℤ), (D : ℤ)]

/-- Definitional unfolding of `fourVec`. -/
theorem fourVec_def (a b D : ℕ) : fourVec a b D = ![0, (a : ℤ), (b : ℤ), (D : ℤ)] :=
  rfl

/-- Coordinate `0` of `fourVec a b D`. -/
@[simp]
theorem fourVec_zero (a b D : ℕ) : fourVec a b D 0 = 0 :=
  rfl

/-- Coordinate `1` of `fourVec a b D`. -/
@[simp]
theorem fourVec_one (a b D : ℕ) : fourVec a b D 1 = a :=
  rfl

/-- Coordinate `2` of `fourVec a b D`. -/
@[simp]
theorem fourVec_two (a b D : ℕ) : fourVec a b D 2 = b :=
  rfl

/-- Coordinate `3` of `fourVec a b D`. -/
@[simp]
theorem fourVec_three (a b D : ℕ) : fourVec a b D 3 = D :=
  rfl

/-- `fourSet a b D` is the image of `Fin 4` under `fourVec a b D`. -/
theorem fourSet_eq_image_fourVec (a b D : ℕ) :
    fourSet a b D = Finset.univ.image (fourVec a b D) := by
  ext x
  simp only [mem_fourSet, Finset.mem_image, Finset.mem_univ, true_and, fourVec_def]
  constructor
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
  · rintro ⟨i, rfl⟩
    match i with
    | ⟨0, _⟩ => left; rfl
    | ⟨1, _⟩ => right; left; rfl
    | ⟨2, _⟩ => right; right; left; rfl
    | ⟨3, _⟩ => right; right; right; rfl

/-- When `0 < a < b < D`, `fourSet a b D` has cardinality `4`. -/
theorem fourSet_card {a b D : ℕ} (ha : 0 < a) (hab : a < b) (hbD : b < D) :
    (fourSet a b D).card = 4 := by
  rw [fourSet_def]
  have h1 : (0 : ℤ) ∉ ({(a : ℤ), (b : ℤ), (D : ℤ)} : Finset ℤ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have h2 : (a : ℤ) ∉ ({(b : ℤ), (D : ℤ)} : Finset ℤ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have h3 : (b : ℤ) ∉ ({(D : ℤ)} : Finset ℤ) := by
    simp only [Finset.mem_singleton]
    omega
  rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
    Finset.card_insert_of_notMem h3, Finset.card_singleton]

/-- When `Nat.gcd (Nat.gcd a b) D = 1`, `fourSet a b D` is normalized. -/
theorem fourSet_isNormalized {a b D : ℕ} (hgcd : Nat.gcd (Nat.gcd a b) D = 1) :
    (fourSet a b D).IsNormalized := by
  refine ⟨by simp, ?_, ?_⟩
  · intro x hx
    rcases mem_fourSet.mp hx with rfl | rfl | rfl | rfl <;> omega
  · let g : ℕ := (fourSet a b D).gcd Int.natAbs
    have ha : g ∣ a := by
      simpa [g] using
        (Finset.gcd_dvd (s := fourSet a b D) (f := Int.natAbs) (by simp) : g ∣ (a : ℤ).natAbs)
    have hb : g ∣ b := by
      simpa [g] using
        (Finset.gcd_dvd (s := fourSet a b D) (f := Int.natAbs) (by simp) : g ∣ (b : ℤ).natAbs)
    have hD : g ∣ D := by
      simpa [g] using
        (Finset.gcd_dvd (s := fourSet a b D) (f := Int.natAbs) (by simp) : g ∣ (D : ℤ).natAbs)
    exact Nat.dvd_one.mp (hgcd ▸ Nat.dvd_gcd (Nat.dvd_gcd ha hb) hD)

/-- When `Nat.gcd (Nat.gcd a b) D = 1`, `diffGcd (fourSet a b D) = 1`. -/
theorem fourSet_diffGcd_eq_one {a b D : ℕ} (hgcd : Nat.gcd (Nat.gcd a b) D = 1) :
    diffGcd (fourSet a b D) = 1 :=
  diffGcd_eq_one_of_isNormalized (fourSet_isNormalized hgcd)

private lemma fourSet_nonempty (a b D : ℕ) : (fourSet a b D).Nonempty :=
  ⟨0, by simp⟩

/-- When `a ≤ D` and `b ≤ D`, `diam (fourSet a b D) = D`. -/
theorem fourSet_diam {a b D : ℕ} (haD : a ≤ D) (hbD : b ≤ D) :
    diam (fourSet a b D) = D := by
  have hne := fourSet_nonempty a b D
  have hmin : (fourSet a b D).min' hne = 0 := by
    refine le_antisymm (Finset.min'_le _ 0 (by simp)) (Finset.le_min' _ _ _ fun x hx ↦ ?_)
    rcases mem_fourSet.mp hx with rfl | rfl | rfl | rfl <;> omega
  have hmax : (fourSet a b D).max' hne = D := by
    refine le_antisymm (Finset.max'_le _ _ _ fun x hx ↦ ?_) (Finset.le_max' _ (D : ℤ) (by simp))
    rcases mem_fourSet.mp hx with rfl | rfl | rfl | rfl <;> omega
  rw [diam_of_nonempty hne, hmin, hmax, sub_zero, Int.toNat_natCast]

/-- When `a ≤ D`, `b ≤ D`, and `Nat.gcd (Nat.gcd a b) D = 1`, `normDiam (fourSet a b D) = D`. -/
theorem fourSet_normDiam {a b D : ℕ} (haD : a ≤ D) (hbD : b ≤ D)
    (hgcd : Nat.gcd (Nat.gcd a b) D = 1) : normDiam (fourSet a b D) = D := by
  rw [normDiam_eq_diam_of_isNormalized (fourSet_isNormalized hgcd), fourSet_diam haD hbD]

/-- Reflecting `fourSet a b D` at `D` produces `fourSet (D - b) (D - a) D`. -/
theorem fourSet_reflectAt {a b D : ℕ} (haD : a ≤ D) (hbD : b ≤ D) :
    (fourSet a b D).reflectAt (D : ℤ) = fourSet (D - b) (D - a) D := by
  ext x
  rw [Finset.mem_reflectAt, mem_fourSet, mem_fourSet]
  have hDa : ((D - a : ℕ) : ℤ) = (D : ℤ) - a := Int.ofNat_sub haD
  have hDb : ((D - b : ℕ) : ℤ) = (D : ℤ) - b := Int.ofNat_sub hbD
  omega

private lemma gcd_eq_one_of_fourSet_isNormalized {a b D : ℕ}
    (h : (fourSet a b D).IsNormalized) : Nat.gcd (Nat.gcd a b) D = 1 := by
  let d : ℕ := Nat.gcd (Nat.gcd a b) D
  have hdvd : d ∣ (fourSet a b D).gcd Int.natAbs := by
    refine Finset.dvd_gcd fun x hx ↦ ?_
    rcases mem_fourSet.mp hx with rfl | rfl | rfl | rfl
    · simp
    · simpa [d] using Nat.dvd_trans (Nat.gcd_dvd_left (Nat.gcd a b) D) (Nat.gcd_dvd_left a b)
    · simpa [d] using Nat.dvd_trans (Nat.gcd_dvd_left (Nat.gcd a b) D) (Nat.gcd_dvd_right a b)
    · simpa [d] using Nat.gcd_dvd_right (Nat.gcd a b) D
  rw [h.gcd_eq_one] at hdvd
  exact Nat.dvd_one.mp hdvd

/-- Every normalized four-element integer set has the form `fourSet a b D` with `0 < a < b < D`,
`Nat.gcd (Nat.gcd a b) D = 1`, and `D = diam A`. -/
theorem exists_isNormalized_fourSet_of_isNormalized {A : Finset ℤ}
    (hnorm : A.IsNormalized) (hcard : A.card = 4) :
    ∃ a b D : ℕ, 0 < a ∧ a < b ∧ b < D ∧ Nat.gcd (Nat.gcd a b) D = 1 ∧
      A = fourSet a b D ∧ D = diam A := by
  let e : Fin 4 ≃o A := A.orderIsoOfFin hcard
  have h0_mem : (0 : ℤ) ∈ A := hnorm.zero_mem
  obtain ⟨i₀, hi₀⟩ := e.surjective ⟨0, h0_mem⟩
  have he0_le : (e 0 : ℤ) ≤ 0 := by
    have hle : (e 0 : ℤ) ≤ (e i₀ : ℤ) := Subtype.coe_le_coe.mpr (e.monotone (Fin.zero_le i₀))
    simpa [hi₀] using hle
  have he0_ge : 0 ≤ (e 0 : ℤ) := hnorm.nonneg (e 0).2
  have he0 : (e 0 : ℤ) = 0 := le_antisymm he0_le he0_ge
  have h01 : (e 0 : ℤ) < (e 1 : ℤ) := Subtype.coe_lt_coe.mpr (e.strictMono (by decide))
  have h12 : (e 1 : ℤ) < (e 2 : ℤ) := Subtype.coe_lt_coe.mpr (e.strictMono (by decide))
  have h23 : (e 2 : ℤ) < (e 3 : ℤ) := Subtype.coe_lt_coe.mpr (e.strictMono (by decide))
  let a : ℕ := (e 1 : ℤ).toNat
  let b : ℕ := (e 2 : ℤ).toNat
  let D : ℕ := (e 3 : ℤ).toNat
  have ha_cast : (a : ℤ) = (e 1 : ℤ) := Int.toNat_of_nonneg (by omega)
  have hb_cast : (b : ℤ) = (e 2 : ℤ) := Int.toNat_of_nonneg (by omega)
  have hD_cast : (D : ℤ) = (e 3 : ℤ) := Int.toNat_of_nonneg (by omega)
  have hA_eq : A = fourSet a b D := by
    ext x
    rw [mem_fourSet]
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := e.surjective ⟨x, hx⟩
      have hxi : x = (e i : ℤ) := congrArg Subtype.val hi.symm
      match i with
      | ⟨0, _⟩ => left; exact hxi.trans he0
      | ⟨1, _⟩ => right; left; exact hxi.trans ha_cast.symm
      | ⟨2, _⟩ => right; right; left; exact hxi.trans hb_cast.symm
      | ⟨3, _⟩ => right; right; right; exact hxi.trans hD_cast.symm
    · rintro (rfl | rfl | rfl | rfl)
      · exact h0_mem
      · rw [ha_cast]; exact (e 1).2
      · rw [hb_cast]; exact (e 2).2
      · rw [hD_cast]; exact (e 3).2
  have hgcd : Nat.gcd (Nat.gcd a b) D = 1 :=
    gcd_eq_one_of_fourSet_isNormalized (hA_eq ▸ hnorm)
  refine ⟨a, b, D, by omega, by omega, by omega, hgcd, hA_eq, ?_⟩
  rw [hA_eq, fourSet_diam (by omega) (by omega)]

private lemma affine_diff_mul_eq {l μ : ℚ} {x₁ x₂ y₁ y₂ : ℤ}
    (h₁ : (y₁ : ℚ) = l * (x₁ : ℚ) + μ) (h₂ : (y₂ : ℚ) = l * (x₂ : ℚ) + μ) :
    l.den * (y₁ - y₂).natAbs = l.num.natAbs * (x₁ - x₂).natAbs := by
  have hden_ne : (l.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr l.den_nz
  have hmul : (l.den : ℚ) * l = (l.num : ℚ) := by
    nth_rw 2 [← l.num_div_den]
    exact mul_div_cancel₀ _ hden_ne
  have hrat : ((l.den : ℤ) * (y₁ - y₂) : ℚ) = (l.num * (x₁ - x₂) : ℚ) := by
    push_cast
    rw [h₁, h₂]
    calc (l.den : ℚ) * (l * (x₁ : ℚ) + μ - (l * (x₂ : ℚ) + μ))
        = ((l.den : ℚ) * l) * ((x₁ : ℚ) - (x₂ : ℚ)) := by ring
      _ = (l.num : ℚ) * ((x₁ : ℚ) - (x₂ : ℚ)) := by rw [hmul]
  have hint : (l.den : ℤ) * (y₁ - y₂) = l.num * (x₁ - x₂) := by
    exact_mod_cast hrat
  have habs : ((l.den : ℤ) * (y₁ - y₂)).natAbs = (l.num * (x₁ - x₂)).natAbs :=
    congrArg Int.natAbs hint
  simpa [Int.natAbs_mul] using habs

private lemma affine_diffGcd_eq {A B : Finset ℤ} {l μ : ℚ}
    (himg : B.image (Int.cast : ℤ → ℚ) = A.image (fun x : ℤ ↦ l * x + μ)) :
    l.den * diffGcd B = l.num.natAbs * diffGcd A := by
  have hmulB : l.den * diffGcd B = (B ×ˢ B).gcd (fun p ↦ l.den * (p.1 - p.2).natAbs) := by
    rw [diffGcd_def, Finset.gcd_mul_left]
    simp
  have hmulA : l.num.natAbs * diffGcd A =
      (A ×ˢ A).gcd (fun p ↦ l.num.natAbs * (p.1 - p.2).natAbs) := by
    rw [diffGcd_def, Finset.gcd_mul_left]
    simp
  have hdvd₁ : l.den * diffGcd B ∣ l.num.natAbs * diffGcd A := by
    rw [hmulA]
    refine Finset.dvd_gcd fun u hu ↦ ?_
    obtain ⟨hx₁, hx₂⟩ := Finset.mem_product.mp hu
    have hmem₁ : l * (u.1 : ℚ) + μ ∈ B.image (Int.cast : ℤ → ℚ) := by
      rw [himg]
      exact Finset.mem_image_of_mem _ hx₁
    have hmem₂ : l * (u.2 : ℚ) + μ ∈ B.image (Int.cast : ℤ → ℚ) := by
      rw [himg]
      exact Finset.mem_image_of_mem _ hx₂
    obtain ⟨y₁, hy₁, hy₁_eq⟩ := Finset.mem_image.mp hmem₁
    obtain ⟨y₂, hy₂, hy₂_eq⟩ := Finset.mem_image.mp hmem₂
    have hgcd_dvd : diffGcd B ∣ (y₁ - y₂).natAbs := by
      rw [diffGcd_def]
      exact Finset.gcd_dvd (b := (y₁, y₂)) (Finset.mem_product.mpr ⟨hy₁, hy₂⟩)
    rw [← affine_diff_mul_eq hy₁_eq hy₂_eq]
    exact Nat.mul_dvd_mul_left l.den hgcd_dvd
  have hdvd₂ : l.num.natAbs * diffGcd A ∣ l.den * diffGcd B := by
    rw [hmulB]
    refine Finset.dvd_gcd fun v hv ↦ ?_
    obtain ⟨hy₁, hy₂⟩ := Finset.mem_product.mp hv
    have hmem₁ : (v.1 : ℚ) ∈ A.image (fun x : ℤ ↦ l * x + μ) := by
      rw [← himg]
      exact Finset.mem_image_of_mem _ hy₁
    have hmem₂ : (v.2 : ℚ) ∈ A.image (fun x : ℤ ↦ l * x + μ) := by
      rw [← himg]
      exact Finset.mem_image_of_mem _ hy₂
    obtain ⟨x₁, hx₁, hx₁_eq⟩ := Finset.mem_image.mp hmem₁
    obtain ⟨x₂, hx₂, hx₂_eq⟩ := Finset.mem_image.mp hmem₂
    have hgcd_dvd : diffGcd A ∣ (x₁ - x₂).natAbs := by
      rw [diffGcd_def]
      exact Finset.gcd_dvd (b := (x₁, x₂)) (Finset.mem_product.mpr ⟨hx₁, hx₂⟩)
    rw [affine_diff_mul_eq hx₁_eq.symm hx₂_eq.symm]
    exact Nat.mul_dvd_mul_left l.num.natAbs hgcd_dvd
  exact Nat.dvd_antisymm hdvd₁ hdvd₂

private lemma natAbs_sub_le_diam {S : Finset ℤ} (hS : S.Nonempty) {u v : ℤ}
    (hu : u ∈ S) (hv : v ∈ S) : (u - v).natAbs ≤ diam S := by
  rw [diam_eq_natAbs_of_nonempty hS]
  have hu₁ : u ≤ S.max' hS := Finset.le_max' S u hu
  have hu₀ : S.min' hS ≤ u := Finset.min'_le S u hu
  have hv₁ : v ≤ S.max' hS := Finset.le_max' S v hv
  have hv₀ : S.min' hS ≤ v := Finset.min'_le S v hv
  omega

private lemma affine_diam_eq {A B : Finset ℤ} {l μ : ℚ} (hA : A.Nonempty) (hB : B.Nonempty)
    (himg : B.image (Int.cast : ℤ → ℚ) = A.image (fun x : ℤ ↦ l * x + μ)) :
    l.den * diam B = l.num.natAbs * diam A := by
  have hle₁ : l.num.natAbs * diam A ≤ l.den * diam B := by
    rw [diam_eq_natAbs_of_nonempty hA]
    have hmem₁ : l * (A.max' hA : ℚ) + μ ∈ B.image (Int.cast : ℤ → ℚ) := by
      rw [himg]
      exact Finset.mem_image_of_mem _ (Finset.max'_mem A hA)
    have hmem₂ : l * (A.min' hA : ℚ) + μ ∈ B.image (Int.cast : ℤ → ℚ) := by
      rw [himg]
      exact Finset.mem_image_of_mem _ (Finset.min'_mem A hA)
    obtain ⟨y₁, hy₁, hy₁_eq⟩ := Finset.mem_image.mp hmem₁
    obtain ⟨y₂, hy₂, hy₂_eq⟩ := Finset.mem_image.mp hmem₂
    rw [← affine_diff_mul_eq hy₁_eq hy₂_eq]
    exact Nat.mul_le_mul_left l.den (natAbs_sub_le_diam hB hy₁ hy₂)
  have hle₂ : l.den * diam B ≤ l.num.natAbs * diam A := by
    rw [diam_eq_natAbs_of_nonempty hB]
    have hmem₁ : (B.max' hB : ℚ) ∈ A.image (fun x : ℤ ↦ l * x + μ) := by
      rw [← himg]
      exact Finset.mem_image_of_mem _ (Finset.max'_mem B hB)
    have hmem₂ : (B.min' hB : ℚ) ∈ A.image (fun x : ℤ ↦ l * x + μ) := by
      rw [← himg]
      exact Finset.mem_image_of_mem _ (Finset.min'_mem B hB)
    obtain ⟨x₁, hx₁, hx₁_eq⟩ := Finset.mem_image.mp hmem₁
    obtain ⟨x₂, hx₂, hx₂_eq⟩ := Finset.mem_image.mp hmem₂
    rw [affine_diff_mul_eq hx₁_eq.symm hx₂_eq.symm]
    exact Nat.mul_le_mul_left l.num.natAbs (natAbs_sub_le_diam hA hx₁ hx₂)
  exact le_antisymm hle₂ hle₁

/-- Rational affine equivalence preserves `normDiam` for sets of cardinality at least `2`. -/
theorem normDiam_eq_of_isAffineEquiv {A B : Finset ℤ} (hA : 2 ≤ A.card)
    (hAB : Finset.IsAffineEquiv A B) : normDiam A = normDiam B := by
  have hB : 2 ≤ B.card := hAB.card_eq ▸ hA
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨l, μ, _, himg⟩ := hAB
  have hgcd := affine_diffGcd_eq himg
  have hdiam := affine_diam_eq hAne hBne himg
  have hdvdA : diam A = normDiam A * diffGcd A := (Nat.div_mul_cancel (diffGcd_dvd_diam A)).symm
  have hdvdB : diam B = normDiam B * diffGcd B := (Nat.div_mul_cancel (diffGcd_dvd_diam B)).symm
  have hmul : normDiam B * (l.den * diffGcd B) = normDiam A * (l.den * diffGcd B) := by
    calc normDiam B * (l.den * diffGcd B)
        = l.den * (normDiam B * diffGcd B) := by ring
      _ = l.den * diam B := by rw [← hdvdB]
      _ = l.num.natAbs * diam A := hdiam
      _ = l.num.natAbs * (normDiam A * diffGcd A) := by rw [hdvdA]
      _ = normDiam A * (l.num.natAbs * diffGcd A) := by ring
      _ = normDiam A * (l.den * diffGcd B) := by rw [hgcd]
  have hpos : 0 < l.den * diffGcd B :=
    mul_pos l.den_pos (diffGcd_pos_iff.mpr hB)
  exact (Nat.eq_of_mul_eq_mul_right hpos hmul).symm

/-- Every four-element integer set `A` has the same `h`-fold sumset cardinality as a normalized
set `fourSet a b D` satisfying `0 < a < b < D`, `Nat.gcd (Nat.gcd a b) D = 1`, `a + b ≤ D`,
and `D = normDiam A`. -/
theorem exists_normalized_fourSet_eq_card_nsmul (A : Finset ℤ) (hA : A.card = 4) (h : ℕ) :
    ∃ a b D : ℕ, 0 < a ∧ a < b ∧ b < D ∧ Nat.gcd (Nat.gcd a b) D = 1 ∧
      a + b ≤ D ∧ D = normDiam A ∧ (h • fourSet a b D).card = (h • A).card := by
  obtain ⟨A', hnorm, hAA'⟩ := Finset.exists_isNormalized_isAffineEquiv (by omega : 2 ≤ A.card)
  have hA'card : A'.card = 4 := hAA'.card_eq ▸ hA
  obtain ⟨a₀, b₀, D, ha₀, hab₀, hbD₀, hgcd₀, hA'eq, hDdiam⟩ :=
    exists_isNormalized_fourSet_of_isNormalized hnorm hA'card
  have hDnd : D = normDiam A := by
    rw [hDdiam, ← normDiam_eq_diam_of_isNormalized hnorm,
      normDiam_eq_of_isAffineEquiv (by omega) hAA']
  by_cases habD : a₀ + b₀ ≤ D
  · refine ⟨a₀, b₀, D, ha₀, hab₀, hbD₀, hgcd₀, habD, hDnd, ?_⟩
    rw [← hA'eq, hAA'.card_nsmul_eq h]
  · let a := D - b₀
    let b := D - a₀
    have hrefl_eq : A'.reflectAt (D : ℤ) = fourSet a b D := by
      rw [hA'eq]
      exact fourSet_reflectAt (by omega) (by omega)
    have hmax : A'.max' hnorm.nonempty = (D : ℤ) := by
      have hne := fourSet_nonempty a₀ b₀ D
      have hmax0 : (fourSet a₀ b₀ D).max' hne = (D : ℤ) := by
        refine le_antisymm (Finset.max'_le _ _ _ fun x hx ↦ ?_)
          (Finset.le_max' _ (D : ℤ) (by simp))
        rcases mem_fourSet.mp hx with rfl | rfl | rfl | rfl <;> omega
      simpa [hA'eq] using hmax0
    have hrefl_norm : (fourSet a b D).IsNormalized := by
      rw [← hrefl_eq, ← hmax]
      exact hnorm.reflectAt_max'
    have hgcd : Nat.gcd (Nat.gcd a b) D = 1 :=
      gcd_eq_one_of_fourSet_isNormalized hrefl_norm
    have hAff : Finset.IsAffineEquiv A (fourSet a b D) :=
      hAA'.trans (hrefl_eq ▸ Finset.isAffineEquiv_reflectAt (D : ℤ) A')
    refine ⟨a, b, D, by omega, by omega, by omega, hgcd, by omega, hDnd, ?_⟩
    exact (hAff.card_nsmul_eq h).symm

/-- Replacement criterion for `universalDiameter h 4`: if every four-element integer set `A`
with `D₀ < normDiam A` can be replaced by a four-element set `B` with `(h • B).card = (h • A).card`
and `normDiam B ≤ D₀`, then `universalDiameter h 4 ≤ D₀`. -/
theorem replacement_le_universalDiameter {h D₀ : ℕ} (hh : 2 ≤ h)
    (hrep : ∀ A : Finset ℤ, A.card = 4 → D₀ < normDiam A →
      ∃ B : Finset ℤ, B.card = 4 ∧ (h • B).card = (h • A).card ∧ normDiam B ≤ D₀) :
    universalDiameter h 4 ≤ D₀ := by
  obtain ⟨k, rfl⟩ : ∃ k, h = k + 2 := ⟨h - 2, (Nat.sub_add_cancel hh).symm⟩
  rw [universalDiameter_le_iff]
  refine Set.Subset.antisymm ?_ (intervalSumsetCardSpectrum_subset (k + 2) 4 D₀)
  intro n hn
  obtain ⟨A, hA, hnA⟩ := mem_sumsetCardSpectrum_iff.mp hn
  have hex : ∃ X : Finset ℤ, X.card = 4 ∧ ((k + 2) • X).card = n ∧ normDiam X ≤ D₀ := by
    by_cases hle : normDiam A ≤ D₀
    · exact ⟨A, hA, hnA, hle⟩
    · obtain ⟨B, hB, hBB, hndB⟩ := hrep A hA (lt_of_not_ge hle)
      exact ⟨B, hB, hBB.trans hnA, hndB⟩
  obtain ⟨X, hX, hnX, hndX⟩ := hex
  obtain ⟨a, b, D, ha, hab, hbD, _, _, hDnd, hcard_eq⟩ :=
    exists_normalized_fourSet_eq_card_nsmul X hX (k + 2)
  refine mem_intervalSumsetCardSpectrum_iff.mpr ⟨fourSet a b D, ?_, fourSet_card ha hab hbD, ?_⟩
  · intro x hx
    rw [Finset.mem_Icc]
    rcases mem_fourSet.mp hx with rfl | rfl | rfl | rfl <;> omega
  · exact hcard_eq.trans hnX

end FourPoint

end Papers.arxiv_2610_02216

end
