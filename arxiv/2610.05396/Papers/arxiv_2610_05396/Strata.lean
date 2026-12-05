/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reginald Koo, Zhenheng Li, "Enumeration of
   Upper Triangular Symplectic Renner Monoids", arXiv:2610.05396,
   https://arxiv.org/abs/2610.05396. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_05396.UpperTriangular
public import TauCeti.LinearAlgebra.Matrix.Antitranspose

import Mathlib.Tactic.FinCases

/-!
# Rank Strata, Anti-Transpose Symmetry, and Interior Shift Operators on `\mathbb{B}_n`

Formalization of the foundational Section 3 structures (lines 684–876) of Reginald Koo and
Zhenheng Li, *Enumeration of Upper Triangular Symplectic Renner Monoids* (`arXiv:2610.05396`,
`Enumeration_of_Upper_Triangular_Symplectic_Monoids_-_Final.tex`).

## Main declarations

All declarations reside in `namespace Papers.arxiv_2610_05396`:

- **Zero rook element and rank strata**: `zeroRook`, `zeroRook_def`,
  `eq_zeroRook_of_dom_eq_empty`, `upperTriangularSymplecticFinset`,
  `upperTriangularSymplecticRank`, `sympRankCount`, `sympRankCountInt`, `sympTotalCount`,
  `upperTriangularSymplecticRank_zero`, `upperTriangularSymplecticRank_eq_empty_of_lt`,
  `upperTriangularSymplecticRank_two_mul`, `upperTriangularSymplecticFinset_eq_disjiUnion`,
  `upperTriangularSymplecticFinset_eq_insert_disjiUnion`,
  `card_upperTriangularSymplecticMonoid_eq_one_add_sum`, `sympTotalCount_eq_one_add_sum`,
  `isProper_of_mem_upperTriangularSymplecticRank_le`.
- **Anti-transpose involution**: `RookMonoid.antiTranspose`,
  `RookMonoid.antiTranspose_def`, `RookMonoid.dom_antiTranspose`, `RookMonoid.ran_antiTranspose`,
  `toMatrixHom_antiTranspose`, `mem_upperTriangularSymplecticRank_antiTranspose_iff`.
- **Interior restriction, interior embedding, and single-pair extension**: `restrictInterior`,
  `embedInterior`, `RookMonoid.insertPair`, `apply_embedInterior_restrictInterior_eq`,
  `isProperAdmissible_tauLift_dom_of_le`, `isProperAdmissible_tauLift_ran_of_le`,
  `isProperAdmissible_tauMap_of_avoid`, `restrictInterior_mem_rank_of_lifts`,
  `mem_upperTriangularSymplecticRank_of_boundary`, `card_interior_sdiff_tauLift`.

## Source correspondence

- Lines 688–700: rank strata `\mathbb{B}_{n,r}` (`upperTriangularSymplecticRank`), counts
  `b_{n,r}` (`sympRankCount`, `sympRankCountInt`), totals `b_n` (`sympTotalCount`), and disjoint
  union decomposition `card_upperTriangularSymplecticMonoid_eq_one_add_sum`.
- Lemma `\label{anti-diag-lemma}` (lines 870–876): `RookMonoid.antiTranspose`,
  `toMatrixHom_antiTranspose` (intertwining with `Matrix.antitranspose`), and
  `mem_upperTriangularSymplecticRank_antiTranspose_iff`.

## Formalization Notes

None (all formal statements match the compiled `.tex`).

## Editorial notes

In the proof of `\label{anti-diag-lemma}` (line 875 of the compiled `.tex`), the domain and range
of the anti-transpose `g` of `f` are stated as `D(g) = R(f)` and `R(g) = D(f)`; the actual
identities are `D(g) = θ(R(f))` and `R(g) = θ(D(f))` (`RookMonoid.dom_antiTranspose`,
`RookMonoid.ran_antiTranspose`), where `θ` is `Fin.rev`. The statement of `\label{anti-diag-lemma}`
itself remains valid (`mem_upperTriangularSymplecticRank_antiTranspose_iff`).
-/

@[expose] public section

namespace Papers.arxiv_2610_05396

open scoped Nat RookMonoid

/-! ### 1. Zero element, `\mathbb{B}_n` finset, and rank strata `\mathbb{B}_{n,r}` -/

/-- The zero transformation `0 : RookMonoid m` with empty domain and empty range. -/
def zeroRook (m : ℕ) : RookMonoid m :=
  RookMonoid.ofPairs [] (by simp) (by simp)

/-- Definitional characterization of `zeroRook`. -/
theorem zeroRook_def (m : ℕ) :
    zeroRook m = RookMonoid.ofPairs [] (by simp) (by simp) := rfl

/-- Pointwise evaluation of `zeroRook m` is always `none`. -/
@[simp, grind =]
theorem apply_zeroRook (m : ℕ) (j : Fin m) : (zeroRook m).apply j = none := by
  rw [zeroRook_def]
  cases h : (RookMonoid.ofPairs (m := m) [] (by simp) (by simp)).apply j with
  | none => rfl
  | some i =>
    have hm : (i, j) ∈ ([] : List (Fin m × Fin m)) :=
      (RookMonoid.apply_ofPairs_eq_some_iff (by simp) (by simp)).mp h
    simp at hm

/-- Domain of `zeroRook m` is empty. -/
@[simp, grind =]
theorem dom_zeroRook (m : ℕ) : (zeroRook m).dom = ∅ := by
  ext j
  simp [RookMonoid.mem_dom_iff]

/-- Range of `zeroRook m` is empty. -/
@[simp, grind =]
theorem ran_zeroRook (m : ℕ) : (zeroRook m).ran = ∅ := by
  ext i
  simp [RookMonoid.mem_ran_iff]

/-- `zeroRook m` is upper triangular. -/
@[simp, grind ←]
theorem isUpperTriangular_zeroRook (m : ℕ) : (zeroRook m).IsUpperTriangular := by
  intro j i h
  simp at h

/-- `zeroRook (2 * n)` is symplectic. -/
@[simp, grind ←]
theorem isSymplectic_zeroRook (n : ℕ) : (zeroRook (2 * n)).IsSymplectic := by
  refine ⟨by simp, fun I hI _ ↦ ?_⟩
  rw [dom_zeroRook, Finset.subset_empty] at hI
  simp [hI]

/-- `zeroRook (2 * n)` belongs to `upperTriangularSymplecticMonoid n`. -/
@[grind ←]
theorem zeroRook_mem_upperTriangularSymplecticMonoid (n : ℕ) :
    zeroRook (2 * n) ∈ upperTriangularSymplecticMonoid n := by
  rw [mem_upperTriangularSymplecticMonoid_iff]
  exact ⟨isSymplectic_zeroRook n, isUpperTriangular_zeroRook (2 * n)⟩

/-- Any element `f : RookMonoid m` with empty domain equals `zeroRook m`. -/
theorem eq_zeroRook_of_dom_eq_empty {m : ℕ} {f : RookMonoid m} (hf : f.dom = ∅) :
    f = zeroRook m := by
  ext j
  rw [apply_zeroRook]
  cases h : f.apply j with
  | none => rfl
  | some i =>
    have hj : j ∈ f.dom := RookMonoid.mem_dom_iff.mpr ⟨i, h⟩
    rw [hf] at hj
    simp at hj

/-- The finset of all elements of `upperTriangularSymplecticMonoid n`. -/
def upperTriangularSymplecticFinset (n : ℕ) : Finset (RookMonoid (2 * n)) :=
  Finset.univ.filter (· ∈ upperTriangularSymplecticMonoid n)

/-- Definitional characterization of `upperTriangularSymplecticFinset`. -/
theorem upperTriangularSymplecticFinset_def (n : ℕ) :
    upperTriangularSymplecticFinset n =
      Finset.univ.filter (· ∈ upperTriangularSymplecticMonoid n) :=
  rfl

/-- Membership characterization for `upperTriangularSymplecticFinset n`. -/
@[simp, grind =]
theorem mem_upperTriangularSymplecticFinset_iff {n : ℕ} {f : RookMonoid (2 * n)} :
    f ∈ upperTriangularSymplecticFinset n ↔ f ∈ upperTriangularSymplecticMonoid n := by
  simp [upperTriangularSymplecticFinset_def]

/-- Cardinality of `upperTriangularSymplecticFinset n` equals
`Fintype.card (upperTriangularSymplecticMonoid n)`. -/
theorem card_upperTriangularSymplecticFinset (n : ℕ) :
    (upperTriangularSymplecticFinset n).card =
      Fintype.card (upperTriangularSymplecticMonoid n) := by
  rw [upperTriangularSymplecticFinset_def, Fintype.card_subtype]

/-- The rank-`r` stratum `\mathbb{B}_{n,r} = {f ∈ \mathbb{B}_n | |D(f)| = r}`. -/
def upperTriangularSymplecticRank (n r : ℕ) : Finset (RookMonoid (2 * n)) :=
  (upperTriangularSymplecticFinset n).filter fun f ↦ f.dom.card = r

/-- Definitional characterization of `upperTriangularSymplecticRank`. -/
theorem upperTriangularSymplecticRank_def (n r : ℕ) :
    upperTriangularSymplecticRank n r =
      (upperTriangularSymplecticFinset n).filter fun f ↦ f.dom.card = r :=
  rfl

/-- Membership characterization for `upperTriangularSymplecticRank n r`. -/
@[simp, grind =]
theorem mem_upperTriangularSymplecticRank_iff {n r : ℕ} {f : RookMonoid (2 * n)} :
    f ∈ upperTriangularSymplecticRank n r ↔
      f ∈ upperTriangularSymplecticMonoid n ∧ f.dom.card = r := by
  simp [upperTriangularSymplecticRank_def]

/-- Every element of `\mathbb{B}_{n,r}` with `1 ≤ n` and `r ≤ n` is a proper rook
transformation. -/
theorem isProper_of_mem_upperTriangularSymplecticRank_le {n r : ℕ} (hn : 1 ≤ n) (hr : r ≤ n)
    {f : RookMonoid (2 * n)} (hf : f ∈ upperTriangularSymplecticRank n r) : f.IsProper := by
  rw [RookMonoid.isProper_iff]
  intro hu
  have hc : f.dom.card = 2 * n := by rw [hu, Finset.card_univ, Fintype.card_fin]
  have hcr := (mem_upperTriangularSymplecticRank_iff.mp hf).2
  omega

/-- For every `n : ℕ`, `\mathbb{B}_{n,0} = {zeroRook (2 * n)}`. -/
theorem upperTriangularSymplecticRank_zero (n : ℕ) :
    upperTriangularSymplecticRank n 0 = {zeroRook (2 * n)} := by
  ext f
  rw [mem_upperTriangularSymplecticRank_iff, Finset.mem_singleton, Finset.card_eq_zero]
  exact ⟨fun ⟨_, hf⟩ ↦ eq_zeroRook_of_dom_eq_empty hf,
    fun hf ↦ hf ▸ ⟨zeroRook_mem_upperTriangularSymplecticMonoid n, dom_zeroRook (2 * n)⟩⟩

/-- Cardinality `|\mathbb{B}_{n,0}| = 1` for every `n : ℕ`. -/
@[simp]
theorem card_upperTriangularSymplecticRank_zero (n : ℕ) :
    (upperTriangularSymplecticRank n 0).card = 1 := by
  rw [upperTriangularSymplecticRank_zero, Finset.card_singleton]

/-- There are no proper upper triangular symplectic elements of rank between `n + 1` and `2n - 1`
inclusive (`\label{lemma:properSymplectic}` b applied to `\mathbb{B}_n`). -/
theorem upperTriangularSymplecticRank_eq_empty_of_lt {n r : ℕ} (hr1 : n < r) (hr2 : r < 2 * n) :
    upperTriangularSymplecticRank n r = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro f hf
  rw [mem_upperTriangularSymplecticRank_iff, mem_upperTriangularSymplecticMonoid_iff] at hf
  have hprop : f.IsProper := by
    rw [RookMonoid.isProper_iff]
    intro huniv
    have hcard : f.dom.card = 2 * n := by rw [huniv, Finset.card_univ, Fintype.card_fin]
    omega
  have hle := RookMonoid.card_dom_le_of_isProper_of_isSymplectic hprop hf.1.1
  omega

/-- There are no elements of `\mathbb{B}_n` of rank strictly greater than `2 * n`. -/
theorem upperTriangularSymplecticRank_eq_empty_of_two_mul_lt {n r : ℕ} (hr : 2 * n < r) :
    upperTriangularSymplecticRank n r = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro f hf
  have hle : f.dom.card ≤ 2 * n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ f.dom
  have hcard := (mem_upperTriangularSymplecticRank_iff.mp hf).2
  omega

/-- Top stratum `\mathbb{B}_{n, 2n} = {1}` (`n : ℕ`). -/
theorem upperTriangularSymplecticRank_two_mul (n : ℕ) :
    upperTriangularSymplecticRank n (2 * n) = {1} := by
  ext f
  rw [mem_upperTriangularSymplecticRank_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨hf, hcard⟩
    have hfull : f.IsFull := by
      rw [RookMonoid.isFull_iff, ← Finset.card_eq_iff_eq_univ, Fintype.card_fin]
      exact hcard
    exact RookMonoid.eq_one_of_isUpperTriangular_of_isFull
      (mem_upperTriangularSymplecticMonoid_iff.mp hf).2 hfull
  · rintro rfl
    exact ⟨(upperTriangularSymplecticMonoid n).one_mem,
      by rw [RookMonoid.dom_one, Finset.card_univ, Fintype.card_fin]⟩

/-- Cardinality `|\mathbb{B}_{n, 2n}| = 1`. -/
theorem card_upperTriangularSymplecticRank_two_mul (n : ℕ) :
    (upperTriangularSymplecticRank n (2 * n)).card = 1 := by
  rw [upperTriangularSymplecticRank_two_mul n, Finset.card_singleton]

/-- Full disjoint union decomposition `\mathbb{B}_n = ⊔_{r=0}^{2n} \mathbb{B}_{n,r}`. -/
theorem upperTriangularSymplecticFinset_eq_disjiUnion (n : ℕ) :
    ∃ hpw : Set.PairwiseDisjoint (Finset.range (2 * n + 1) : Set ℕ)
        (upperTriangularSymplecticRank n),
      upperTriangularSymplecticFinset n =
        (Finset.range (2 * n + 1)).disjiUnion (upperTriangularSymplecticRank n) hpw := by
  have hpw : Set.PairwiseDisjoint (Finset.range (2 * n + 1) : Set ℕ)
      (upperTriangularSymplecticRank n) := fun _ _ _ _ hne ↦
    Finset.disjoint_left.mpr fun f h1 h2 ↦
      hne ((mem_upperTriangularSymplecticRank_iff.mp h1).2.symm.trans
        (mem_upperTriangularSymplecticRank_iff.mp h2).2)
  refine ⟨hpw, ?_⟩
  ext f
  rw [Finset.mem_disjiUnion, mem_upperTriangularSymplecticFinset_iff]
  constructor
  · intro hf
    refine ⟨f.dom.card, Finset.mem_range.mpr ?_,
      mem_upperTriangularSymplecticRank_iff.mpr ⟨hf, rfl⟩⟩
    exact Nat.lt_succ_of_le (by simpa [Fintype.card_fin] using f.dom.card_le_univ)
  · rintro ⟨r, _, hfr⟩
    exact (mem_upperTriangularSymplecticRank_iff.mp hfr).1

private theorem one_notMem_disjiUnion_rank {n : ℕ} (hn : 1 ≤ n)
    (hpw : Set.PairwiseDisjoint (Finset.range (n + 1) : Set ℕ)
      (upperTriangularSymplecticRank n)) :
    (1 : RookMonoid (2 * n)) ∉
      (Finset.range (n + 1)).disjiUnion (upperTriangularSymplecticRank n) hpw := by
  rw [Finset.mem_disjiUnion]
  rintro ⟨r, hr, hf⟩
  rw [Finset.mem_range] at hr
  have hcard := (mem_upperTriangularSymplecticRank_iff.mp hf).2
  rw [RookMonoid.dom_one, Finset.card_univ, Fintype.card_fin] at hcard
  omega

/-- Disjoint union decomposition
`\mathbb{B}_n = (⊔_{r=0}^n \mathbb{B}_{n,r}) ⊔ {1}` for `1 ≤ n`. -/
theorem upperTriangularSymplecticFinset_eq_insert_disjiUnion {n : ℕ} (hn : 1 ≤ n) :
    ∃ hpw : Set.PairwiseDisjoint (Finset.range (n + 1) : Set ℕ)
        (upperTriangularSymplecticRank n),
      upperTriangularSymplecticFinset n =
        insert 1 ((Finset.range (n + 1)).disjiUnion (upperTriangularSymplecticRank n) hpw) ∧
          (1 : RookMonoid (2 * n)) ∉
            (Finset.range (n + 1)).disjiUnion (upperTriangularSymplecticRank n) hpw := by
  have hpw : Set.PairwiseDisjoint (Finset.range (n + 1) : Set ℕ)
      (upperTriangularSymplecticRank n) := fun _ _ _ _ hne ↦
    Finset.disjoint_left.mpr fun f h1 h2 ↦
      hne ((mem_upperTriangularSymplecticRank_iff.mp h1).2.symm.trans
        (mem_upperTriangularSymplecticRank_iff.mp h2).2)
  refine ⟨hpw, ?_, one_notMem_disjiUnion_rank hn hpw⟩
  ext f
  rw [Finset.mem_insert, Finset.mem_disjiUnion, mem_upperTriangularSymplecticFinset_iff]
  constructor
  · intro hf
    by_cases hfull : f.IsFull
    · exact Or.inl (RookMonoid.eq_one_of_isUpperTriangular_of_isFull
        (mem_upperTriangularSymplecticMonoid_iff.mp hf).2 hfull)
    · have hprop : f.IsProper := RookMonoid.isProper_iff_not_isFull.mpr hfull
      have hle := RookMonoid.card_dom_le_of_isProper_of_isSymplectic hprop
        (mem_upperTriangularSymplecticMonoid_iff.mp hf).1
      exact Or.inr ⟨f.dom.card, Finset.mem_range.mpr (Nat.lt_succ_of_le hle),
        mem_upperTriangularSymplecticRank_iff.mpr ⟨hf, rfl⟩⟩
  · rintro (rfl | ⟨r, _, hfr⟩)
    · exact (upperTriangularSymplecticMonoid n).one_mem
    · exact (mem_upperTriangularSymplecticRank_iff.mp hfr).1

/-- For `1 ≤ n`, `|\mathbb{B}_n| = 1 + ∑_{r=0}^n |\mathbb{B}_{n,r}|`. -/
theorem card_upperTriangularSymplecticMonoid_eq_one_add_sum {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (upperTriangularSymplecticMonoid n) =
      1 + ∑ r ∈ Finset.range (n + 1), (upperTriangularSymplecticRank n r).card := by
  obtain ⟨hpw, hEq, hnot⟩ := upperTriangularSymplecticFinset_eq_insert_disjiUnion hn
  rw [← card_upperTriangularSymplecticFinset, hEq, Finset.card_insert_of_notMem hnot,
    Finset.card_disjiUnion, add_comm]

/-- Proper rank count `b_{n,r} = |\mathbb{B}_{n,r}|` for `r ≤ n` and `0` for `n < r`. -/
def sympRankCount (n r : ℕ) : ℕ :=
  if r ≤ n then (upperTriangularSymplecticRank n r).card else 0

/-- Definitional characterization of `sympRankCount`. -/
theorem sympRankCount_def (n r : ℕ) :
    sympRankCount n r = if r ≤ n then (upperTriangularSymplecticRank n r).card else 0 :=
  rfl

/-- Evaluation of `sympRankCount n r` for `r ≤ n`. -/
@[simp, grind =]
theorem sympRankCount_of_le {n r : ℕ} (hr : r ≤ n) :
    sympRankCount n r = (upperTriangularSymplecticRank n r).card := by
  simp [sympRankCount_def, hr]

/-- Vanishing of `sympRankCount n r` above the diagonal `n < r`. -/
@[simp, grind =]
theorem sympRankCount_eq_zero_of_lt {n r : ℕ} (hr : n < r) : sympRankCount n r = 0 := by
  simp [sympRankCount_def, Nat.not_le_of_gt hr]

/-- Base value `sympRankCount n 0 = 1` for every `n : ℕ`. -/
theorem sympRankCount_zero_right (n : ℕ) : sympRankCount n 0 = 1 := by
  simp

/-- Row-0 values: `sympRankCount 0 r = 1` if `r = 0`, else `0`. -/
theorem sympRankCount_zero_left (r : ℕ) : sympRankCount 0 r = if r = 0 then 1 else 0 := by
  cases r with
  | zero => exact sympRankCount_zero_right 0
  | succ r => simp

/-- Integer-indexed rank count `b_{n, r}` matching the paper's convention `b_{0,0} = 1` and
`b_{n, r} = 0` for `r < 0` or `n < r`. -/
def sympRankCountInt (n : ℕ) (r : ℤ) : ℕ :=
  if 0 ≤ r then sympRankCount n r.toNat else 0

/-- Definitional characterization of `sympRankCountInt`. -/
theorem sympRankCountInt_def (n : ℕ) (r : ℤ) :
    sympRankCountInt n r = if 0 ≤ r then sympRankCount n r.toNat else 0 := rfl

/-- Coincidence with `sympRankCount` for natural-number ranks. -/
@[simp, grind =]
theorem sympRankCountInt_natCast (n r : ℕ) : sympRankCountInt n (r : ℤ) = sympRankCount n r := by
  simp [sympRankCountInt_def]

/-- Vanishing of `sympRankCountInt n r` when `r < 0` or `(n : ℤ) < r`. -/
@[simp, grind =]
theorem sympRankCountInt_eq_zero_of_neg_or_lt {n : ℕ} {r : ℤ} (hr : r < 0 ∨ (n : ℤ) < r) :
    sympRankCountInt n r = 0 := by
  rcases hr with hneg | hgt
  · simp [sympRankCountInt_def, not_le.mpr hneg]
  · rw [sympRankCountInt_def]
    split_ifs with h0
    · exact sympRankCount_eq_zero_of_lt (by omega)
    · rfl

/-- Base value `sympRankCountInt 0 0 = 1`. -/
@[simp]
theorem sympRankCountInt_zero_zero : sympRankCountInt 0 0 = 1 := by
  rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, sympRankCountInt_natCast, sympRankCount_zero_right]

/-- Sequence `b_n` of orders `|\mathbb{B}_n|` for `n ≥ 1`, with the convention `b_0 = 2`. -/
def sympTotalCount (n : ℕ) : ℕ :=
  if n = 0 then 2 else Fintype.card (upperTriangularSymplecticMonoid n)

/-- Definitional characterization of `sympTotalCount`. -/
theorem sympTotalCount_def (n : ℕ) :
    sympTotalCount n = if n = 0 then 2 else Fintype.card (upperTriangularSymplecticMonoid n) :=
  rfl

/-- Convention `sympTotalCount 0 = 2`. -/
@[simp]
theorem sympTotalCount_zero : sympTotalCount 0 = 2 := by
  simp [sympTotalCount_def]

/-- For `1 ≤ n`, `sympTotalCount n = Fintype.card (upperTriangularSymplecticMonoid n)`. -/
@[simp, grind =]
theorem sympTotalCount_eq_card {n : ℕ} (hn : 1 ≤ n) :
    sympTotalCount n = Fintype.card (upperTriangularSymplecticMonoid n) := by
  simp [sympTotalCount_def, show n ≠ 0 by omega]

/-- Identity `b_n = 1 + ∑_{r=0}^n b_{n,r}` for all `n : ℕ`. -/
theorem sympTotalCount_eq_one_add_sum (n : ℕ) :
    sympTotalCount n = 1 + ∑ r ∈ Finset.range (n + 1), sympRankCount n r := by
  cases n with
  | zero =>
    rw [sympTotalCount_zero, Finset.range_one, Finset.sum_singleton, sympRankCount_zero_right]
  | succ n =>
    rw [sympTotalCount_eq_card (Nat.succ_pos n),
      card_upperTriangularSymplecticMonoid_eq_one_add_sum (Nat.succ_pos n)]
    congr 1
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    exact (sympRankCount_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))).symm

/-! ### 2. Anti-transpose involution -/

namespace RookMonoid

/-- The anti-transpose `g = [a_{θ(j), θ(i)}]` of `f = [a_{i,j}]`, realized algebraically as
`revElt m * f.partialInv * revElt m`. -/
def antiTranspose {m : ℕ} (f : RookMonoid m) : RookMonoid m :=
  revElt m * f.partialInv * revElt m

/-- Definitional characterization of `RookMonoid.antiTranspose`. -/
theorem antiTranspose_def {m : ℕ} (f : RookMonoid m) :
    f.antiTranspose = revElt m * f.partialInv * revElt m :=
  rfl

/-- Pointwise evaluation of `f.antiTranspose`: `g(j) = i` iff `f(θ(i)) = θ(j)`. -/
@[simp, grind =]
theorem apply_antiTranspose_eq_some_iff {m : ℕ} (f : RookMonoid m) (j i : Fin m) :
    f.antiTranspose.apply j = some i ↔ f.apply (Fin.rev i) = some (Fin.rev j) := by
  rw [antiTranspose_def, apply_mul_eq_some_iff]
  constructor
  · rintro ⟨k, hjk, hki⟩
    rcases apply_mul_eq_some_iff.mp hki with ⟨l, hkl, hli⟩
    rw [apply_revElt, Option.some.injEq] at hjk hli
    subst hjk
    have hl_eq : l = Fin.rev i := by rw [← hli, Fin.rev_rev]
    subst hl_eq
    exact apply_partialInv_eq_some_iff.mp hkl
  · intro h
    refine ⟨Fin.rev j, apply_revElt m j, ?_⟩
    exact apply_mul_eq_some_iff.mpr ⟨Fin.rev i, apply_partialInv_eq_some_iff.mpr h,
      by simp [Fin.rev_rev]⟩

/-- Anti-transposition is an involution on `RookMonoid m`. -/
@[simp, grind =]
theorem antiTranspose_antiTranspose {m : ℕ} (f : RookMonoid m) :
    f.antiTranspose.antiTranspose = f := by
  refine RookMonoid.ext_mem_iff fun j i ↦ ?_
  simp [Option.mem_def, Fin.rev_rev]

/-- Domain of `f.antiTranspose` is `f.ran.image Fin.rev` (correcting `D(g) = R(f)` in the proof
of `\label{anti-diag-lemma}`). -/
@[simp, grind =]
theorem dom_antiTranspose {m : ℕ} (f : RookMonoid m) :
    f.antiTranspose.dom = f.ran.image Fin.rev := by
  ext j
  simp only [mem_dom_iff, apply_antiTranspose_eq_some_iff, Finset.mem_image, mem_ran_iff]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨Fin.rev j, ⟨Fin.rev i, hi⟩, Fin.rev_rev j⟩
  · rintro ⟨k, ⟨i, hi⟩, rfl⟩
    exact ⟨Fin.rev i, by simpa only [Fin.rev_rev] using hi⟩

/-- Range of `f.antiTranspose` is `f.dom.image Fin.rev` (correcting `R(g) = D(f)` in the proof
of `\label{anti-diag-lemma}`). -/
@[simp, grind =]
theorem ran_antiTranspose {m : ℕ} (f : RookMonoid m) :
    f.antiTranspose.ran = f.dom.image Fin.rev := by
  ext i
  simp only [mem_ran_iff, apply_antiTranspose_eq_some_iff, Finset.mem_image, mem_dom_iff]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨Fin.rev i, ⟨Fin.rev j, hj⟩, Fin.rev_rev i⟩
  · rintro ⟨k, ⟨j, hj⟩, rfl⟩
    exact ⟨Fin.rev j, by simpa only [Fin.rev_rev] using hj⟩

/-- `antiTranspose` preserves domain cardinality. -/
@[grind =]
theorem card_dom_antiTranspose {m : ℕ} (f : RookMonoid m) :
    f.antiTranspose.dom.card = f.dom.card := by
  rw [dom_antiTranspose, Finset.card_image_of_injective _ Fin.rev_injective,
    ← card_dom_eq_card_ran]

/-- `f.antiTranspose` is upper triangular iff `f` is upper triangular. -/
@[simp, grind =]
theorem isUpperTriangular_antiTranspose_iff {m : ℕ} {f : RookMonoid m} :
    f.antiTranspose.IsUpperTriangular ↔ f.IsUpperTriangular := by
  rw [isUpperTriangular_iff, isUpperTriangular_iff]
  constructor
  · intro hg j i h
    have hg' := hg (Fin.rev i) (Fin.rev j)
      ((apply_antiTranspose_eq_some_iff f (Fin.rev i) (Fin.rev j)).mpr (by simpa using h))
    exact Fin.rev_le_rev.mp hg'
  · intro hf j i h
    rw [apply_antiTranspose_eq_some_iff] at h
    exact Fin.rev_le_rev.mp (hf (Fin.rev i) (Fin.rev j) h)

/-- `f.antiTranspose` is symplectic iff `f` is symplectic. -/
@[simp, grind =]
theorem isSymplectic_antiTranspose_iff {n : ℕ} {f : RookMonoid (2 * n)} :
    f.antiTranspose.IsSymplectic ↔ f.IsSymplectic := by
  constructor
  · intro hg
    have hf : f.antiTranspose.antiTranspose.IsSymplectic :=
      (isSymplectic_revElt.mul hg.partialInv).mul isSymplectic_revElt
    simpa only [antiTranspose_antiTranspose] using hf
  · intro hf
    exact (isSymplectic_revElt.mul hf.partialInv).mul isSymplectic_revElt

end RookMonoid

/-- `toMatrixHom` intertwines `RookMonoid.antiTranspose` with the canonical matrix anti-transpose
`Matrix.antitranspose` (`g_{i,j} = a_{θ(j), θ(i)}`). -/
@[simp, grind =]
theorem toMatrixHom_antiTranspose (m : ℕ) (R : Type*) [CommSemiring R] (f : RookMonoid m) :
    toMatrixHom m R f.antiTranspose = (toMatrixHom m R f).antitranspose := by
  ext i j
  simp [Matrix.antitranspose_apply, toMatrixHom_apply]

/-- Characterization of `antiTranspose` membership in `\mathbb{B}_{n,r}`. -/
theorem mem_upperTriangularSymplecticRank_antiTranspose_iff {n r : ℕ}
    {f : RookMonoid (2 * n)} :
    f.antiTranspose ∈ upperTriangularSymplecticRank n r ↔
      f ∈ upperTriangularSymplecticRank n r := by
  simp only [mem_upperTriangularSymplecticRank_iff, mem_upperTriangularSymplecticMonoid_iff,
    RookMonoid.isSymplectic_antiTranspose_iff, RookMonoid.isUpperTriangular_antiTranspose_iff,
    RookMonoid.card_dom_antiTranspose]

/-! ### 3. Interior restriction, interior embedding, and single-pair insertion -/

/-- Interior restriction `f ↦ f'` deleting row `0`, row `Fin.rev 0`, column `0`, and column
`Fin.rev 0` from `f : RookMonoid (2 * n)` (`1 ≤ n`). -/
def restrictInterior {n : ℕ} (hn : 1 ≤ n) (f : RookMonoid (2 * n)) :
    RookMonoid (2 * (n - 1)) :=
  MulOpposite.op
    { toPEquiv :=
        { toFun := fun j ↦
            (f.apply (interiorEmbed hn j)).bind fun i ↦
              if hi : 0 < i.1 ∧ i.1 + 1 < 2 * n then
                some ⟨i.1 - 1, by have := i.isLt; omega⟩
              else none
          invFun := fun i ↦
            (f.partialInv.apply (interiorEmbed hn i)).bind fun j ↦
              if hj : 0 < j.1 ∧ j.1 + 1 < 2 * n then
                some ⟨j.1 - 1, by have := j.isLt; omega⟩
              else none
          inv := fun j i ↦ by
            simp only [Option.bind_eq_some_iff]
            constructor
            · rintro ⟨x, hx, hxb⟩
              by_cases hx_bd : 0 < x.1 ∧ x.1 + 1 < 2 * n
              · simp only [hx_bd.1, hx_bd.2, and_self, ↓reduceDIte, Option.some.injEq] at hxb
                have hjx : interiorEmbed hn j = x := by
                  rw [← hxb]
                  exact Fin.ext (by simp only [val_interiorEmbed]; omega)
                rw [← hjx] at hx
                refine ⟨interiorEmbed hn i,
                  RookMonoid.apply_partialInv_eq_some_iff.mp hx, ?_⟩
                have hi_bd : 0 < (interiorEmbed hn i).1 ∧
                    (interiorEmbed hn i).1 + 1 < 2 * n := by
                  simp only [val_interiorEmbed]; omega
                simp only [hi_bd.1, hi_bd.2, and_self, ↓reduceDIte, Option.some.injEq]
                exact Fin.ext (by simp only [val_interiorEmbed]; omega)
              · simp [hx_bd] at hxb
            · rintro ⟨y, hy, hyb⟩
              by_cases hy_bd : 0 < y.1 ∧ y.1 + 1 < 2 * n
              · simp only [hy_bd.1, hy_bd.2, and_self, ↓reduceDIte, Option.some.injEq] at hyb
                have hiy : interiorEmbed hn i = y := by
                  rw [← hyb]
                  exact Fin.ext (by simp only [val_interiorEmbed]; omega)
                rw [← hiy] at hy
                refine ⟨interiorEmbed hn j,
                  RookMonoid.apply_partialInv_eq_some_iff.mpr hy, ?_⟩
                have hj_bd : 0 < (interiorEmbed hn j).1 ∧
                    (interiorEmbed hn j).1 + 1 < 2 * n := by
                  simp only [val_interiorEmbed]; omega
                simp only [hj_bd.1, hj_bd.2, and_self, ↓reduceDIte, Option.some.injEq]
                exact Fin.ext (by simp only [val_interiorEmbed]; omega)
              · simp [hy_bd] at hyb } }

/-- Pointwise evaluation of `restrictInterior`. -/
@[simp, grind =]
theorem apply_restrictInterior_eq_some_iff {n : ℕ} (hn : 1 ≤ n) (f : RookMonoid (2 * n))
    (j i : Fin (2 * (n - 1))) :
    (restrictInterior hn f).apply j = some i ↔
      f.apply (interiorEmbed hn j) = some (interiorEmbed hn i) := by
  rw [RookMonoid.apply_def, restrictInterior, MulOpposite.unop_op]
  change (f.apply (interiorEmbed hn j)).bind _ = some i ↔ _
  simp only [Option.bind_eq_some_iff]
  constructor
  · rintro ⟨x, hx, hxb⟩
    by_cases hx_bd : 0 < x.1 ∧ x.1 + 1 < 2 * n
    · simp only [hx_bd.1, hx_bd.2, and_self, ↓reduceDIte, Option.some.injEq] at hxb
      subst hxb
      have hx_eq : interiorEmbed hn ⟨x.1 - 1, by have := x.isLt; omega⟩ = x :=
        Fin.ext (by simp only [val_interiorEmbed]; omega)
      rw [hx_eq]
      exact hx
    · simp [hx_bd] at hxb
  · intro h
    refine ⟨interiorEmbed hn i, h, ?_⟩
    have hi_bd : 0 < (interiorEmbed hn i).1 ∧ (interiorEmbed hn i).1 + 1 < 2 * n := by
      simp only [val_interiorEmbed]; omega
    simp only [hi_bd.1, hi_bd.2, and_self, ↓reduceDIte]
    exact congrArg some (Fin.ext (by simp only [val_interiorEmbed]; omega))

/-- Upper triangularity is preserved under `restrictInterior`. -/
theorem RookMonoid.IsUpperTriangular.restrictInterior {n : ℕ} (hn : 1 ≤ n)
    {f : RookMonoid (2 * n)} (hf : f.IsUpperTriangular) :
    (restrictInterior hn f).IsUpperTriangular := by
  intro j i h
  rw [apply_restrictInterior_eq_some_iff] at h
  have hle := hf.le_of_apply_eq_some h
  change (interiorEmbed hn i).1 ≤ (interiorEmbed hn j).1 at hle
  simp only [val_interiorEmbed] at hle
  exact Nat.le_of_add_le_add_right hle

/-- Membership characterization for `(restrictInterior hn f).dom` when `f` is upper
triangular. -/
theorem mem_dom_restrictInterior_iff {n : ℕ} (hn : 1 ≤ n) {f : RookMonoid (2 * n)}
    (hf : f.IsUpperTriangular) {x : Fin (2 * (n - 1))} :
    x ∈ (restrictInterior hn f).dom ↔
      interiorEmbed hn x ∈ f.dom ∧
        f.apply (interiorEmbed hn x) ≠ some (⟨0, by omega⟩ : Fin (2 * n)) := by
  rw [RookMonoid.mem_dom_iff, RookMonoid.mem_dom_iff]
  constructor
  · rintro ⟨y, hy⟩
    rw [apply_restrictInterior_eq_some_iff] at hy
    refine ⟨⟨interiorEmbed hn y, hy⟩, ?_⟩
    rw [hy]
    intro heq
    exact interiorEmbed_ne_zero hn y (Option.some.inj heq)
  · rintro ⟨⟨r, hr⟩, hr0⟩
    have hr_pos : 0 < r.1 := by
      by_contra hle
      have hr_z : r = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
      exact hr0 (hr_z ▸ hr)
    have hr_lt : r.1 + 1 < 2 * n := by
      by_contra hge
      have hrl := r.isLt
      have hr_last : r = Fin.rev ⟨0, by omega⟩ :=
        Fin.ext (by simp only [Fin.val_rev]; omega)
      have hle := hf.le_of_apply_eq_some (hr_last ▸ hr)
      change (Fin.rev ⟨0, by omega⟩ : Fin (2 * n)).1 ≤ (interiorEmbed hn x).1 at hle
      simp only [Fin.val_rev, val_interiorEmbed] at hle
      omega
    refine ⟨⟨r.1 - 1, by omega⟩, (apply_restrictInterior_eq_some_iff hn f x _).mpr ?_⟩
    have heq : interiorEmbed hn ⟨r.1 - 1, by omega⟩ = r :=
      Fin.ext (by simp only [val_interiorEmbed]; omega)
    rw [heq]; exact hr

/-- Membership characterization for `(restrictInterior hn f).ran` when `f` is upper
triangular. -/
theorem mem_ran_restrictInterior_iff {n : ℕ} (hn : 1 ≤ n) {f : RookMonoid (2 * n)}
    (hf : f.IsUpperTriangular) {y : Fin (2 * (n - 1))} :
    y ∈ (restrictInterior hn f).ran ↔
      interiorEmbed hn y ∈ f.ran ∧
        f.apply (Fin.rev (⟨0, by omega⟩ : Fin (2 * n))) ≠ some (interiorEmbed hn y) := by
  rw [RookMonoid.mem_ran_iff, RookMonoid.mem_ran_iff]
  constructor
  · rintro ⟨x, hx⟩
    rw [apply_restrictInterior_eq_some_iff] at hx
    refine ⟨⟨interiorEmbed hn x, hx⟩, ?_⟩
    intro heq
    exact interiorEmbed_ne_rev_zero hn x (RookMonoid.apply_inj hx heq)
  · rintro ⟨⟨c, hc⟩, hclast⟩
    have hc_pos : 0 < c.1 := by
      by_contra hle
      have hc0 : c = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
      have hle0 := hf.le_of_apply_eq_some (hc0 ▸ hc)
      change (interiorEmbed hn y).1 ≤ (⟨0, by omega⟩ : Fin (2 * n)).1 at hle0
      simp only [val_interiorEmbed] at hle0
      omega
    have hc_lt : c.1 + 1 < 2 * n := by
      by_contra hge
      have hcl_lt := c.isLt
      have hcl : c = Fin.rev ⟨0, by omega⟩ :=
        Fin.ext (by simp only [Fin.val_rev]; omega)
      exact hclast (hcl ▸ hc)
    refine ⟨⟨c.1 - 1, by omega⟩, (apply_restrictInterior_eq_some_iff hn f _ y).mpr ?_⟩
    have heq : interiorEmbed hn ⟨c.1 - 1, by omega⟩ = c :=
      Fin.ext (by simp only [val_interiorEmbed]; omega)
    rw [heq]; exact hc

/-- Lifting `g : RookMonoid (2 * (n - 1))` into the interior of `RookMonoid (2 * n)`, padding
row/column `0` and `Fin.rev 0` with zeros. -/
def embedInterior {n : ℕ} (hn : 1 ≤ n) (g : RookMonoid (2 * (n - 1))) : RookMonoid (2 * n) :=
  MulOpposite.op
    { toPEquiv :=
        { toFun := fun j ↦
            if hj : 0 < j.1 ∧ j.1 + 1 < 2 * n then
              (g.apply ⟨j.1 - 1, by have := j.isLt; omega⟩).map (interiorEmbed hn)
            else none
          invFun := fun i ↦
            if hi : 0 < i.1 ∧ i.1 + 1 < 2 * n then
              (g.partialInv.apply ⟨i.1 - 1, by have := i.isLt; omega⟩).map (interiorEmbed hn)
            else none
          inv := fun j i ↦ by
            constructor
            · intro h
              by_cases hi : 0 < i.1 ∧ i.1 + 1 < 2 * n
              · simp only [hi.1, hi.2, and_self, ↓reduceDIte, Option.map_eq_some_iff] at h
                rcases h with ⟨x, hx, rfl⟩
                have hj : 0 < (interiorEmbed hn x).1 ∧
                    (interiorEmbed hn x).1 + 1 < 2 * n := by
                  simp only [val_interiorEmbed]; omega
                simp only [hj.1, hj.2, and_self, ↓reduceDIte, Option.map_eq_some_iff]
                have hxx :
                    (⟨(interiorEmbed hn x).1 - 1, by
                      have := (interiorEmbed hn x).isLt; omega⟩ : Fin (2 * (n - 1))) = x :=
                  Fin.ext (by simp only [val_interiorEmbed]; omega)
                exact ⟨⟨i.1 - 1, by have := i.isLt; omega⟩,
                  (congrArg g.apply hxx).trans (RookMonoid.apply_partialInv_eq_some_iff.mp hx),
                  Fin.ext (by simp only [val_interiorEmbed]; omega)⟩
              · simp [hi] at h
            · intro h
              by_cases hj : 0 < j.1 ∧ j.1 + 1 < 2 * n
              · simp only [hj.1, hj.2, and_self, ↓reduceDIte, Option.map_eq_some_iff] at h
                rcases h with ⟨y, hy, rfl⟩
                have hi : 0 < (interiorEmbed hn y).1 ∧
                    (interiorEmbed hn y).1 + 1 < 2 * n := by
                  simp only [val_interiorEmbed]; omega
                simp only [hi.1, hi.2, and_self, ↓reduceDIte, Option.map_eq_some_iff]
                have hyy :
                    (⟨(interiorEmbed hn y).1 - 1, by
                      have := (interiorEmbed hn y).isLt; omega⟩ : Fin (2 * (n - 1))) = y :=
                  Fin.ext (by simp only [val_interiorEmbed]; omega)
                exact ⟨⟨j.1 - 1, by have := j.isLt; omega⟩,
                  (congrArg g.partialInv.apply hyy).trans
                    (RookMonoid.apply_partialInv_eq_some_iff.mpr hy),
                  Fin.ext (by simp only [val_interiorEmbed]; omega)⟩
              · simp [hj] at h } }

private theorem apply_embedInterior_eq {n : ℕ} (hn : 1 ≤ n) (g : RookMonoid (2 * (n - 1)))
    (j : Fin (2 * n)) :
    (embedInterior hn g).apply j =
      if hj : 0 < j.1 ∧ j.1 + 1 < 2 * n then
        (g.apply ⟨j.1 - 1, by have := j.isLt; omega⟩).map (interiorEmbed hn)
      else none :=
  rfl

/-- Interior evaluation of `embedInterior`. -/
@[grind =]
theorem apply_embedInterior_interior {n : ℕ} (hn : 1 ≤ n) (g : RookMonoid (2 * (n - 1)))
    (j : Fin (2 * (n - 1))) :
    (embedInterior hn g).apply (interiorEmbed hn j) = (g.apply j).map (interiorEmbed hn) := by
  rw [apply_embedInterior_eq]
  have hj : 0 < (interiorEmbed hn j).1 ∧ (interiorEmbed hn j).1 + 1 < 2 * n := by
    simp only [val_interiorEmbed]; omega
  simp only [hj.1, hj.2, and_self, ↓reduceDIte]
  congr 2

/-- Pointwise `some`-evaluation of `embedInterior`. -/
@[simp, grind =]
theorem apply_embedInterior_eq_some_iff {n : ℕ} (hn : 1 ≤ n) (g : RookMonoid (2 * (n - 1)))
    (j i : Fin (2 * n)) :
    (embedInterior hn g).apply j = some i ↔
      ∃ j' i' : Fin (2 * (n - 1)),
        j = interiorEmbed hn j' ∧ i = interiorEmbed hn i' ∧ g.apply j' = some i' := by
  rw [apply_embedInterior_eq]
  constructor
  · intro h
    by_cases hj : 0 < j.1 ∧ j.1 + 1 < 2 * n
    · simp only [hj.1, hj.2, and_self, ↓reduceDIte, Option.map_eq_some_iff] at h
      rcases h with ⟨i', hi', rfl⟩
      refine ⟨⟨j.1 - 1, by have := j.isLt; omega⟩, i', Fin.ext (by simp; omega), rfl, hi'⟩
    · simp [hj] at h
  · rintro ⟨j', i', rfl, rfl, hji'⟩
    have h1 := apply_embedInterior_interior hn g j'
    rw [apply_embedInterior_eq] at h1
    simpa [hji'] using h1

/-- Evaluation of `embedInterior` at `0` is `none`. -/
@[simp]
theorem apply_embedInterior_zero {n : ℕ} (hn : 1 ≤ n) (g : RookMonoid (2 * (n - 1))) :
    (embedInterior hn g).apply ⟨0, by omega⟩ = none := by
  rw [apply_embedInterior_eq]
  simp

/-- Evaluation of `embedInterior` at `Fin.rev 0` is `none`. -/
@[simp]
theorem apply_embedInterior_rev_zero {n : ℕ} (hn : 1 ≤ n) (g : RookMonoid (2 * (n - 1))) :
    (embedInterior hn g).apply (Fin.rev ⟨0, by omega⟩) = none := by
  rw [apply_embedInterior_eq]
  have hnot : ¬ (0 < (Fin.rev (⟨0, by omega⟩ : Fin (2 * n))).1 ∧
      (Fin.rev (⟨0, by omega⟩ : Fin (2 * n))).1 + 1 < 2 * n) := by
    simp only [Fin.val_rev]; omega
  simp only [hnot, ↓reduceDIte]

/-- Domain of `embedInterior hn g` is `tauLift hn g.dom`. -/
@[simp, grind =]
theorem dom_embedInterior {n : ℕ} (hn : 1 ≤ n) (g : RookMonoid (2 * (n - 1))) :
    (embedInterior hn g).dom = tauLift hn g.dom := by
  ext j
  rw [RookMonoid.mem_dom_iff, mem_tauLift]
  constructor
  · rintro ⟨i, hi⟩
    rw [apply_embedInterior_eq_some_iff] at hi
    rcases hi with ⟨j', i', rfl, _, hj'i'⟩
    exact ⟨j', RookMonoid.mem_dom_iff.mpr ⟨i', hj'i'⟩, rfl⟩
  · rintro ⟨j', hj', rfl⟩
    rcases RookMonoid.mem_dom_iff.mp hj' with ⟨i', hj'i'⟩
    exact ⟨interiorEmbed hn i',
      (apply_embedInterior_eq_some_iff hn g _ _).mpr ⟨j', i', rfl, rfl, hj'i'⟩⟩

/-- Range of `embedInterior hn g` is `tauLift hn g.ran`. -/
@[simp, grind =]
theorem ran_embedInterior {n : ℕ} (hn : 1 ≤ n) (g : RookMonoid (2 * (n - 1))) :
    (embedInterior hn g).ran = tauLift hn g.ran := by
  ext i
  rw [RookMonoid.mem_ran_iff, mem_tauLift]
  constructor
  · rintro ⟨j, hj⟩
    rw [apply_embedInterior_eq_some_iff] at hj
    rcases hj with ⟨j', i', _, rfl, hj'i'⟩
    exact ⟨i', RookMonoid.mem_ran_iff.mpr ⟨j', hj'i'⟩, rfl⟩
  · rintro ⟨i', hi', rfl⟩
    rcases RookMonoid.mem_ran_iff.mp hi' with ⟨j', hj'i'⟩
    exact ⟨interiorEmbed hn j',
      (apply_embedInterior_eq_some_iff hn g _ _).mpr ⟨j', i', rfl, rfl, hj'i'⟩⟩

/-- Upper triangularity of `embedInterior hn g` is equivalent to upper triangularity of `g`. -/
@[simp, grind =]
theorem isUpperTriangular_embedInterior_iff {n : ℕ} (hn : 1 ≤ n)
    (g : RookMonoid (2 * (n - 1))) :
    (embedInterior hn g).IsUpperTriangular ↔ g.IsUpperTriangular := by
  simp only [RookMonoid.isUpperTriangular_iff, apply_embedInterior_eq_some_iff]
  constructor
  · intro h j' i' hji'
    have hle := h (interiorEmbed hn j') (interiorEmbed hn i') ⟨j', i', rfl, rfl, hji'⟩
    change (interiorEmbed hn i').1 ≤ (interiorEmbed hn j').1 at hle
    simp only [val_interiorEmbed] at hle
    exact Nat.le_of_add_le_add_right hle
  · rintro h j i ⟨j', i', rfl, rfl, hji'⟩
    exact Nat.add_le_add_right (h j' i' hji') 1

/-- Left-inverse identity `restrictInterior hn (embedInterior hn g) = g`. -/
@[simp, grind =]
theorem restrictInterior_embedInterior {n : ℕ} (hn : 1 ≤ n) (g : RookMonoid (2 * (n - 1))) :
    restrictInterior hn (embedInterior hn g) = g := by
  refine RookMonoid.ext_mem_iff fun j i ↦ ?_
  change (restrictInterior hn (embedInterior hn g)).apply j = some i ↔ g.apply j = some i
  rw [apply_restrictInterior_eq_some_iff, apply_embedInterior_eq_some_iff]
  exact ⟨fun ⟨j', i', hj', hi', h⟩ ↦
    (interiorEmbed hn).injective hj'.symm ▸ (interiorEmbed hn).injective hi'.symm ▸ h,
    fun h ↦ ⟨j, i, rfl, rfl, h⟩⟩

/-- Pointwise recovery of `f` by `embedInterior hn (restrictInterior hn f)` on any interior column
`col ∉ {0, Fin.rev 0}` whose image (if any) also avoids `{0, Fin.rev 0}`. -/
theorem apply_embedInterior_restrictInterior_eq {n : ℕ} (hn : 1 ≤ n)
    (f : RookMonoid (2 * n)) (col : Fin (2 * n))
    (hc0 : col ≠ ⟨0, by omega⟩) (hclast : col ≠ Fin.rev ⟨0, by omega⟩)
    (hrow : ∀ row : Fin (2 * n), f.apply col = some row →
      row ≠ ⟨0, by omega⟩ ∧ row ≠ Fin.rev ⟨0, by omega⟩) :
    (embedInterior hn (restrictInterior hn f)).apply col = f.apply col := by
  cases hfc : f.apply col with
  | none =>
    cases he : (embedInterior hn (restrictInterior hn f)).apply col with
    | none => rfl
    | some row =>
      rw [apply_embedInterior_eq_some_iff] at he
      rcases he with ⟨j', i', hcol', _, hji'⟩
      rw [apply_restrictInterior_eq_some_iff, ← hcol', hfc] at hji'
      simp at hji'
  | some row =>
    obtain ⟨hr0, hrlast⟩ := hrow row hfc
    have hc_pos : 0 < col.1 := Nat.pos_of_ne_zero fun h ↦ hc0 (Fin.ext h)
    have hc_lt : col.1 + 1 < 2 * n := by
      by_contra hge
      have hcl := col.isLt
      exact hclast (Fin.ext (by simp only [Fin.val_rev]; omega))
    have hr_pos : 0 < row.1 := Nat.pos_of_ne_zero fun h ↦ hr0 (Fin.ext h)
    have hr_lt : row.1 + 1 < 2 * n := by
      by_contra hge
      have hrl := row.isLt
      exact hrlast (Fin.ext (by simp only [Fin.val_rev]; omega))
    have hc' : interiorEmbed hn ⟨col.1 - 1, by omega⟩ = col :=
      Fin.ext (by simp only [val_interiorEmbed]; omega)
    have hr' : interiorEmbed hn ⟨row.1 - 1, by omega⟩ = row :=
      Fin.ext (by simp only [val_interiorEmbed]; omega)
    exact (apply_embedInterior_eq_some_iff hn (restrictInterior hn f) col row).mpr
      ⟨⟨col.1 - 1, by omega⟩, ⟨row.1 - 1, by omega⟩, hc'.symm, hr'.symm,
        (apply_restrictInterior_eq_some_iff hn f _ _).mpr (by rw [hc', hr', hfc])⟩

/-- Adjoining a single pair `(row, col)` to `f : RookMonoid m` when `row ∉ f.ran` and
`col ∉ f.dom`. -/
def RookMonoid.insertPair {m : ℕ} (f : RookMonoid m) (row col : Fin m)
    (hrow : row ∉ f.ran) (hcol : col ∉ f.dom) : RookMonoid m :=
  MulOpposite.op
    { toPEquiv :=
        { toFun := fun x ↦ if x = col then some row else f.apply x
          invFun := fun y ↦ if y = row then some col else f.partialInv.apply y
          inv := fun x y ↦ by
            by_cases hx : x = col <;> by_cases hy : y = row
            · simp [hx, hy]
            · subst hx
              simp only [hy, ↓reduceIte]
              constructor
              · intro hf
                exact False.elim (hcol (RookMonoid.mem_dom_iff.mpr
                  ⟨y, RookMonoid.apply_partialInv_eq_some_iff.mp hf⟩))
              · intro hxy
                exact False.elim (hy (Option.some.inj hxy).symm)
            · subst hy
              simp only [hx, ↓reduceIte]
              constructor
              · intro hxy
                exact False.elim (hx (Option.some.inj hxy).symm)
              · intro hf
                exact False.elim (hrow (RookMonoid.mem_ran_iff.mpr ⟨x, hf⟩))
            · simp [hx, hy] } }

/-- Pointwise evaluation of `RookMonoid.insertPair`. -/
@[simp, grind =]
theorem apply_insertPair {m : ℕ} (f : RookMonoid m) (row col : Fin m)
    (hrow : row ∉ f.ran) (hcol : col ∉ f.dom) (x : Fin m) :
    (f.insertPair row col hrow hcol).apply x = if x = col then some row else f.apply x :=
  rfl

/-- Domain of `RookMonoid.insertPair`. -/
@[simp, grind =]
theorem dom_insertPair {m : ℕ} (f : RookMonoid m) (row col : Fin m)
    (hrow : row ∉ f.ran) (hcol : col ∉ f.dom) :
    (f.insertPair row col hrow hcol).dom = insert col f.dom := by
  ext x
  rw [RookMonoid.mem_dom_iff, Finset.mem_insert, apply_insertPair]
  by_cases hx : x = col
  · subst hx; simp
  · simp [hx]

/-- Range of `RookMonoid.insertPair`. -/
@[simp, grind =]
theorem ran_insertPair {m : ℕ} (f : RookMonoid m) (row col : Fin m)
    (hrow : row ∉ f.ran) (hcol : col ∉ f.dom) :
    (f.insertPair row col hrow hcol).ran = insert row f.ran := by
  ext y
  rw [RookMonoid.mem_ran_iff, Finset.mem_insert]
  simp_rw [apply_insertPair]
  constructor
  · rintro ⟨x, hx⟩
    split_ifs at hx with hxc
    · exact Or.inl (Option.some.inj hx).symm
    · exact Or.inr (RookMonoid.mem_ran_iff.mpr ⟨x, hx⟩)
  · rintro (rfl | hy)
    · exact ⟨col, by simp⟩
    · rcases RookMonoid.mem_ran_iff.mp hy with ⟨x, hx⟩
      have hne : x ≠ col := fun h ↦ hcol (h ▸ RookMonoid.mem_dom_iff.mpr ⟨y, hx⟩)
      exact ⟨x, by simp [hne, hx]⟩

/-- Upper triangularity criterion for `RookMonoid.insertPair`. -/
@[simp, grind =]
theorem isUpperTriangular_insertPair_iff {m : ℕ} (f : RookMonoid m) (row col : Fin m)
    (hrow : row ∉ f.ran) (hcol : col ∉ f.dom) :
    (f.insertPair row col hrow hcol).IsUpperTriangular ↔ row ≤ col ∧ f.IsUpperTriangular := by
  simp only [RookMonoid.isUpperTriangular_iff, apply_insertPair]
  constructor
  · intro h
    refine ⟨h col row (by simp), fun j i hij ↦ h j i ?_⟩
    have hne : j ≠ col := fun hc ↦ hcol (hc ▸ RookMonoid.mem_dom_iff.mpr ⟨i, hij⟩)
    simp [hne, hij]
  · rintro ⟨hle, hf⟩ j i hij
    split_ifs at hij with hjc
    · subst hjc
      exact (Option.some.inj hij) ▸ hle
    · exact hf j i hij

/-- `restrictInterior` ignores an inserted boundary pair `(row, col)`. -/
theorem restrictInterior_insertPair {n : ℕ} (hn : 1 ≤ n) (f : RookMonoid (2 * n))
    (row col : Fin (2 * n)) (hrow : row ∉ f.ran) (hcol : col ∉ f.dom)
    (hbdy : (row = ⟨0, by omega⟩ ∨ row = Fin.rev ⟨0, by omega⟩) ∨
      (col = ⟨0, by omega⟩ ∨ col = Fin.rev ⟨0, by omega⟩)) :
    restrictInterior hn (f.insertPair row col hrow hcol) = restrictInterior hn f := by
  refine RookMonoid.ext_mem_iff fun j i ↦ ?_
  change (restrictInterior hn (f.insertPair row col hrow hcol)).apply j = some i ↔
    (restrictInterior hn f).apply j = some i
  rw [apply_restrictInterior_eq_some_iff, apply_restrictInterior_eq_some_iff, apply_insertPair]
  have hcol_ne : ∀ (h : col = ⟨0, by omega⟩ ∨ col = Fin.rev ⟨0, by omega⟩),
      interiorEmbed hn j ≠ col := fun h hj ↦ h.elim
    (fun hc ↦ interiorEmbed_ne_zero hn j (hj.trans hc))
    (fun hc ↦ interiorEmbed_ne_rev_zero hn j (hj.trans hc))
  have hrow_ne : ∀ (h : row = ⟨0, by omega⟩ ∨ row = Fin.rev ⟨0, by omega⟩),
      interiorEmbed hn i ≠ row := fun h hi ↦ h.elim
    (fun hr ↦ interiorEmbed_ne_zero hn i (hi.trans hr))
    (fun hr ↦ interiorEmbed_ne_rev_zero hn i (hi.trans hr))
  rcases hbdy with hr | hc
  · split_ifs with hjc
    · exact ⟨fun h ↦ False.elim (hrow_ne hr (Option.some.inj h).symm),
        fun hf ↦ False.elim (hcol (hjc ▸ RookMonoid.mem_dom_iff.mpr ⟨_, hf⟩))⟩
    · rfl
  · simp only [hcol_ne hc, ↓reduceIte]

/-- Lifting `g.dom` via `tauLift` preserves proper admissibility for `g ∈ \mathbb{B}_{n-1, k}`
when `k ≤ n - 1` (`1 ≤ n`). -/
theorem isProperAdmissible_tauLift_dom_of_le {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n - 1)
    {g : RookMonoid (2 * (n - 1))} (hg : g ∈ upperTriangularSymplecticRank (n - 1) k) :
    IsProperAdmissible (tauLift hn g.dom) := by
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · have he : g.dom = ∅ := Finset.card_eq_zero.mp (by
      have hcard := (mem_upperTriangularSymplecticRank_iff.mp hg).2; omega)
    rw [he, tauLift_def, Finset.map_empty]
    exact isProperAdmissible_empty (by omega)
  · have hg_prop : g.IsProper :=
      isProper_of_mem_upperTriangularSymplecticRank_le (by omega) hk hg
    have hg_adm : g.dom ∈ properAdmissibleSubsets (n - 1) :=
      mem_properAdmissibleSubsets.mpr ((mem_upperTriangularSymplecticMonoid_of_isProper_iff
        hg_prop).mp (mem_upperTriangularSymplecticRank_iff.mp hg).1).1
    exact mem_properAdmissibleSubsets.mp (mem_interiorAdmissibleSubsets_iff.mp
      ((tauLift_mem_interiorAdmissibleSubsets_iff hn2 g.dom).mpr hg_adm)).1

/-- Lifting `g.ran` via `tauLift` preserves proper admissibility for `g ∈ \mathbb{B}_{n-1, k}`
when `k ≤ n - 1` (`1 ≤ n`). -/
theorem isProperAdmissible_tauLift_ran_of_le {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n - 1)
    {g : RookMonoid (2 * (n - 1))} (hg : g ∈ upperTriangularSymplecticRank (n - 1) k) :
    IsProperAdmissible (tauLift hn g.ran) := by
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · have he : g.ran = ∅ := Finset.card_eq_zero.mp (by
      rw [← RookMonoid.card_dom_eq_card_ran]
      have hcard := (mem_upperTriangularSymplecticRank_iff.mp hg).2; omega)
    rw [he, tauLift_def, Finset.map_empty]
    exact isProperAdmissible_empty (by omega)
  · have hg_prop : g.IsProper :=
      isProper_of_mem_upperTriangularSymplecticRank_le (by omega) hk hg
    have hg_adm : g.ran ∈ properAdmissibleSubsets (n - 1) :=
      mem_properAdmissibleSubsets.mpr ((mem_upperTriangularSymplecticMonoid_of_isProper_iff
        hg_prop).mp (mem_upperTriangularSymplecticRank_iff.mp hg).1).2.1
    exact mem_properAdmissibleSubsets.mp (mem_interiorAdmissibleSubsets_iff.mp
      ((tauLift_mem_interiorAdmissibleSubsets_iff hn2 g.ran).mpr hg_adm)).1

/-- Transfer of proper admissibility along `tauLift hn` and `tauMap hn` for subsets `I` avoiding
`0` and `Fin.rev 0` when `2 ≤ n`. -/
theorem isProperAdmissible_tauMap_of_avoid {n : ℕ} (hn : 2 ≤ n)
    {I : Finset (Fin (2 * n))} (hI : IsProperAdmissible I)
    (h0 : (⟨0, by omega⟩ : Fin (2 * n)) ∉ I)
    (hlast : Fin.rev (⟨0, by omega⟩ : Fin (2 * n)) ∉ I) :
    IsProperAdmissible (tauMap (by omega : 1 ≤ n) I) ∧
      tauLift (by omega : 1 ≤ n) (tauMap (by omega : 1 ≤ n) I) = I := by
  have hn1 : 1 ≤ n := by omega
  have hI_int : I ∈ interiorAdmissibleSubsets n :=
    (mem_interiorAdmissibleSubsets_of_one_le hn1).mpr
      ⟨mem_properAdmissibleSubsets.mpr hI, h0, hlast⟩
  have hmap : tauMap hn1 I ∈ properAdmissibleSubsets (n - 1) :=
    (tau_lemma_a hn h0 hlast).mp hI_int
  exact ⟨mem_properAdmissibleSubsets.mp hmap, tauLift_tauMap_of_subset hn1 h0 hlast⟩

/-- Transfer of `restrictInterior hn f ∈ \mathbb{B}_{n-1, k}` given explicit domain and range
lifting identities `tauLift hn (restrictInterior hn f).dom = D` and
`tauLift hn (restrictInterior hn f).ran = R` into proper admissible subsets of `Fin (2 * n)`. -/
theorem restrictInterior_mem_rank_of_lifts {n k : ℕ} (hn : 1 ≤ n)
    {f : RookMonoid (2 * n)} (hf_ut : f.IsUpperTriangular)
    (hf_prop : f.IsProper) (hf_sym : f.IsSymplectic)
    {D R : Finset (Fin (2 * n))} (hD_sub : D ⊆ f.dom) (hR_sub : R ⊆ f.ran)
    (hD_card : D.card = k) (hD_lift : tauLift hn (restrictInterior hn f).dom = D)
    (hR_lift : tauLift hn (restrictInterior hn f).ran = R)
    (h0D : (⟨0, by omega⟩ : Fin (2 * n)) ∉ D)
    (hlastD : Fin.rev (⟨0, by omega⟩ : Fin (2 * n)) ∉ D)
    (h0R : (⟨0, by omega⟩ : Fin (2 * n)) ∉ R)
    (hlastR : Fin.rev (⟨0, by omega⟩ : Fin (2 * n)) ∉ R) :
    restrictInterior hn f ∈ upperTriangularSymplecticRank (n - 1) k := by
  have hf_dom_adm : IsProperAdmissible f.dom := hf_sym.dom_isProperAdmissible hf_prop
  have hf_ran_adm : IsProperAdmissible f.ran := hf_sym.ran_isProperAdmissible hf_prop
  have hcard : (restrictInterior hn f).dom.card = k := by
    rw [← card_tauLift hn, hD_lift, hD_card]
  have hut : (restrictInterior hn f).IsUpperTriangular := hf_ut.restrictInterior hn
  rw [mem_upperTriangularSymplecticRank_iff, mem_upperTriangularSymplecticMonoid_iff]
  refine ⟨⟨?_, hut⟩, hcard⟩
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · have he : restrictInterior hn f = 1 :=
      RookMonoid.ext fun j ↦ Fin.elim0 ⟨j.1, by have := j.isLt; omega⟩
    exact he ▸ RookMonoid.isSymplectic_one
  · have hg_prop : (restrictInterior hn f).IsProper := by
      rw [RookMonoid.isProper_iff]
      intro huniv
      have hcard_univ : (restrictInterior hn f).dom.card = 2 * (n - 1) := by
        rw [huniv, Finset.card_univ, Fintype.card_fin]
      have hD_le : D.card ≤ n := by
        have h := card_le_half_of_isProperAdmissible (even_two_mul n)
          (hf_dom_adm.subset hD_sub)
        omega
      have h_le : 2 * (n - 1) ≤ n := by omega
      rcases (by omega : n = 2 ∨ 3 ≤ n) with rfl | _
      · have hD_adm : IsProperAdmissible D := hf_dom_adm.subset hD_sub
        have hD_int : D ∈ interiorAdmissibleSubsets 2 :=
          (mem_interiorAdmissibleSubsets_of_one_le hn).mpr
            ⟨mem_properAdmissibleSubsets.mpr hD_adm, h0D, hlastD⟩
        have hmap := (tau_lemma_a (by omega : 2 ≤ 2) h0D hlastD).mp hD_int
        rw [← hD_lift, tauMap_tauLift] at hmap
        exact (mem_properAdmissibleSubsets.mp hmap).ne_univ huniv
      · omega
    rw [RookMonoid.isSymplectic_iff_of_isProper hg_prop]
    have hD_adm : IsProperAdmissible D := hf_dom_adm.subset hD_sub
    have hR_adm : IsProperAdmissible R := hf_ran_adm.subset hR_sub
    have hD_int : D ∈ interiorAdmissibleSubsets n :=
      (mem_interiorAdmissibleSubsets_of_one_le hn).mpr
        ⟨mem_properAdmissibleSubsets.mpr hD_adm, h0D, hlastD⟩
    have hR_int : R ∈ interiorAdmissibleSubsets n :=
      (mem_interiorAdmissibleSubsets_of_one_le hn).mpr
        ⟨mem_properAdmissibleSubsets.mpr hR_adm, h0R, hlastR⟩
    have hmD := (tau_lemma_a hn2 h0D hlastD).mp hD_int
    have hmR := (tau_lemma_a hn2 h0R hlastR).mp hR_int
    rw [← hD_lift, tauMap_tauLift] at hmD
    rw [← hR_lift, tauMap_tauLift] at hmR
    exact ⟨(mem_properAdmissibleSubsets.mp hmD).isAdmissible,
      (mem_properAdmissibleSubsets.mp hmR).isAdmissible⟩

/-- Any upper triangular `f : RookMonoid (2 * n)` with proper admissible domain and range of
cardinality `r` belongs to `\mathbb{B}_{n, r}`. -/
theorem mem_upperTriangularSymplecticRank_of_boundary {n r : ℕ}
    {f : RookMonoid (2 * n)} (hf_ut : f.IsUpperTriangular)
    (hf_dom : IsProperAdmissible f.dom) (hf_ran : IsProperAdmissible f.ran)
    (hf_card : f.dom.card = r) :
    f ∈ upperTriangularSymplecticRank n r := by
  rw [mem_upperTriangularSymplecticRank_iff,
    mem_upperTriangularSymplecticMonoid_of_isProper_iff
      (RookMonoid.isProper_iff.mpr hf_dom.ne_univ)]
  exact ⟨⟨hf_dom, hf_ran, hf_ut⟩, hf_card⟩

/-- Complement count in the interior `{1, …, 2n - 2}` after removing `J ∪ θ(J)` for
`J = tauLift hn S`, where `S` is proper admissible of cardinality `k` (`2 ≤ n`). -/
theorem card_interior_sdiff_tauLift {n k : ℕ} (hn : 2 ≤ n)
    {S : Finset (Fin (2 * (n - 1)))} (hS : IsProperAdmissible S) (hSk : S.card = k) :
    (Finset.univ.filter fun x : Fin (2 * n) ↦
        x ≠ ⟨0, by omega⟩ ∧ x ≠ Fin.rev ⟨0, by omega⟩ ∧
          x ∉ tauLift (by omega : 1 ≤ n) S ∧
          Fin.rev x ∉ tauLift (by omega : 1 ≤ n) S).card =
      2 * n - 2 - 2 * k := by
  have hn1 : 1 ≤ n := by omega
  let z₀ : Fin (2 * n) := ⟨0, by omega⟩
  let zlast : Fin (2 * n) := Fin.rev z₀
  let interior : Finset (Fin (2 * n)) := (Finset.univ.erase z₀).erase zlast
  let J : Finset (Fin (2 * n)) := tauLift hn1 S
  have hJ_adm : IsProperAdmissible J := mem_properAdmissibleSubsets.mp
    (mem_interiorAdmissibleSubsets_iff.mp ((tauLift_mem_interiorAdmissibleSubsets_iff hn S).mpr
      (mem_properAdmissibleSubsets.mpr hS))).1
  have hz_ne : z₀ ≠ zlast := (rev_ne_self_of_even (even_two_mul n) z₀).symm
  have hz_mem : zlast ∈ Finset.univ.erase z₀ :=
    Finset.mem_erase.mpr ⟨hz_ne.symm, Finset.mem_univ zlast⟩
  have hint_card : interior.card = 2 * n - 2 := by
    rw [Finset.card_erase_of_mem hz_mem, Finset.card_erase_of_mem (Finset.mem_univ z₀),
      Finset.card_univ, Fintype.card_fin]
    omega
  have hJ_sub : J ∪ J.image Fin.rev ⊆ interior := by
    intro x hx
    rw [Finset.mem_erase, Finset.mem_erase]
    have hx_sub : x ∈ J ∨ ∃ y ∈ J, Fin.rev y = x := by
      rcases Finset.mem_union.mp hx with h | h
      · exact Or.inl h
      · exact Or.inr (Finset.mem_image.mp h)
    refine ⟨?_, ?_, Finset.mem_univ x⟩
    · rintro rfl
      rcases hx_sub with hJ | ⟨y, hy, hyrev⟩
      · exact rev_zero_notMem_tauLift hn1 S hJ
      · have hy' : y = z₀ := by
          rw [← Fin.rev_rev y, hyrev]
          exact Fin.rev_rev z₀
        rw [hy'] at hy
        exact zero_notMem_tauLift hn1 S hy
    · rintro rfl
      rcases hx_sub with hJ | ⟨y, hy, hyrev⟩
      · exact zero_notMem_tauLift hn1 S hJ
      · have hy' : y = zlast := Fin.rev_eq_iff.mp hyrev
        rw [hy'] at hy
        exact rev_zero_notMem_tauLift hn1 S hy
  have hEq : (Finset.univ.filter fun x : Fin (2 * n) ↦
      x ≠ z₀ ∧ x ≠ zlast ∧ x ∉ J ∧ Fin.rev x ∉ J) = interior \ (J ∪ J.image Fin.rev) := by
    ext x
    simp only [interior, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Finset.mem_union, Finset.mem_image, Finset.mem_erase, not_or, not_exists, not_and]
    constructor
    · rintro ⟨hx0, hxlast, hxJ, hxrev⟩
      refine ⟨⟨hxlast, hx0, trivial⟩, hxJ, fun y hy hyrev ↦ hxrev ?_⟩
      rw [← hyrev, Fin.rev_rev]
      exact hy
    · rintro ⟨⟨hxlast, hx0, _⟩, hxJ, hnorev⟩
      exact ⟨hx0, hxlast, hxJ, fun hrev ↦ hnorev (Fin.rev x) hrev (Fin.rev_rev x)⟩
  have hU_card : (J ∪ J.image Fin.rev).card = 2 * k := by
    rw [Finset.card_union_of_disjoint hJ_adm.disjoint_rev.symm,
      Finset.card_image_of_injective J Fin.rev_injective, card_tauLift, hSk]
    omega
  rw [hEq, Finset.card_sdiff_of_subset hJ_sub, hint_card, hU_card]

end Papers.arxiv_2610_05396
