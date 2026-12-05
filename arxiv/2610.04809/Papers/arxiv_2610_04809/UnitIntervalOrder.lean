module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sihong Pan, Mark Skandera, Jiayuan Wang,
   "From Unit Interval Orders to Totally Nonnegative Matrices: Permanental Inequalities and
   Bruhat-Increasing Bijections", arXiv:2610.04809, https://arxiv.org/abs/2610.04809. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Fishburn.IsoClass
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyNonneg
public import Mathlib.Order.Antichain

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
/-!
# Unit Interval Orders and Their Antiadjacency Matrices

This module formalizes the first part of Section 2 of Pan, Skandera, and Wang (`arXiv:2610.04809`),
developing the set $\mathcal{A}_n$ of $0$-$1$ antiadjacency matrices of unit interval orders, their
total nonnegativity, the $(3+1)$-free and $(2+2)$-free characterization of unit interval orders,
canonical labeling by down-set minus up-set score, and the peak characterization of maximal
antichain intervals.

## Main declarations

- `IsAntiAdjUIO`, `IsAntiAdjUIO.toRing`, `AntiAdjUIO`: matrices $A \in \mathcal{A}_n$ ($0$-$1$
  entries, weakly increasing down columns, weakly decreasing right across rows, and $1$ on and
  below the diagonal).
- `IsAntiAdjUIO.det_submatrix_eq_zero_or_one`, `IsAntiAdjUIO.isTotallyNonneg`: every minor of
  $A \in \mathcal{A}_n$ equals $0$ or $1$, giving total nonnegativity over ordered commutative
  rings (`ℤ`, `ℝ`).
- `ThreePlusOne`, `IsThreePlusOneFree`, `IsUnitIntervalOrder`, `antiadjPoset`, `posetAntiAdj`:
  unit interval orders (`(2+2)`-free and `(3+1)`-free) and their antiadjacency correspondence.
- `arScore`, `IsARLabeling`, `exists_arLabeling`, `IsARLabeling.isAntiAdjUIO`,
  `IsARLabeling.orderIsoAntiadjPoset`: canonical score $\beta$ and labeling theorem.
- `IsAntiAdjPeak`, `isMaxAntichain_posetInterval_iff_peak`,
  `IsARLabeling.isMaxAntichain_image_Icc_iff_peak`, `exists_posetInterval_of_isMaxAntichain`:
  correspondence between maximal antichain intervals $[c, d]$ and Dyck-path peaks.

## Source correspondence

- Section 2: `IsAntiAdjUIO`, `AntiAdjUIO`; Observation 2.1: `IsAntiAdjUIO.isTotallyNonneg`;
  Algorithm 2.2: `arScore`, `IsARLabeling`, `exists_arLabeling`,
  `IsARLabeling.isAntiAdjUIO`; Proposition 2.3:
  `isMaxAntichain_posetInterval_iff_peak`, `IsARLabeling.isMaxAntichain_image_Icc_iff_peak`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Matrix PaperLib OrderDual

namespace Papers.arxiv_2610_04809

private lemma card_fin_filter_le {n : ℕ} (u : Fin n) :
    (Finset.univ.filter (· ≤ u)).card = u.val + 1 := by
  have heq : (Finset.univ.filter (· ≤ u)).image Fin.val = Finset.range (u.val + 1) := by
    ext m
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range,
      Fin.le_iff_val_le_val]
    exact ⟨by rintro ⟨a, ha, rfl⟩; omega, fun hm ↦ ⟨⟨m, by omega⟩, Nat.le_of_lt_succ hm, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, heq, Finset.card_range]

/-! ### 1. Antiadjacency matrices $\mathcal{A}_n$ -/

section AntiAdjUIO

/-- A matrix `A : Matrix (Fin n) (Fin n) ℕ` belongs to $\mathcal{A}_n$ (`IsAntiAdjUIO A`) if its
entries lie in `{0, 1}`, it is weakly increasing down columns, weakly decreasing right across rows,
and all entries on or below the main diagonal equal `1`. -/
def IsAntiAdjUIO {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) : Prop :=
  (∀ i j : Fin n, A i j = 0 ∨ A i j = 1) ∧
  (∀ i₁ i₂ j : Fin n, i₁ ≤ i₂ → A i₁ j ≤ A i₂ j) ∧
  (∀ i j₁ j₂ : Fin n, j₁ ≤ j₂ → A i j₂ ≤ A i j₁) ∧
  (∀ i j : Fin n, j ≤ i → A i j = 1)

theorem isAntiAdjUIO_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) :
    IsAntiAdjUIO A ↔
      (∀ i j : Fin n, A i j = 0 ∨ A i j = 1) ∧
      (∀ i₁ i₂ j : Fin n, i₁ ≤ i₂ → A i₁ j ≤ A i₂ j) ∧
      (∀ i j₁ j₂ : Fin n, j₁ ≤ j₂ → A i j₂ ≤ A i j₁) ∧
      (∀ i j : Fin n, j ≤ i → A i j = 1) := Iff.rfl

instance instDecidableIsAntiAdjUIO {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) :
    Decidable (IsAntiAdjUIO A) :=
  decidable_of_iff
    ((((List.finRange n).all fun i ↦ (List.finRange n).all fun j ↦
          decide (A i j = 0 ∨ A i j = 1)) &&
       ((List.finRange n).all fun i₁ ↦ (List.finRange n).all fun i₂ ↦
          (List.finRange n).all fun j ↦ decide (i₁ ≤ i₂ → A i₁ j ≤ A i₂ j)) &&
       ((List.finRange n).all fun i ↦ (List.finRange n).all fun j₁ ↦
          (List.finRange n).all fun j₂ ↦ decide (j₁ ≤ j₂ → A i j₂ ≤ A i j₁)) &&
       ((List.finRange n).all fun i ↦ (List.finRange n).all fun j ↦
          decide (j ≤ i → A i j = 1))) = true)
    (by simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
      decide_eq_true_eq, isAntiAdjUIO_def, and_assoc])

namespace IsAntiAdjUIO

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}

theorem entry_zero_or_one (hA : IsAntiAdjUIO A) (i j : Fin n) : A i j = 0 ∨ A i j = 1 := hA.1 i j
theorem col_mono (hA : IsAntiAdjUIO A) {i₁ i₂ : Fin n} (j : Fin n) (hi : i₁ ≤ i₂) :
    A i₁ j ≤ A i₂ j := hA.2.1 i₁ i₂ j hi
theorem row_anti (hA : IsAntiAdjUIO A) (i : Fin n) {j₁ j₂ : Fin n} (hj : j₁ ≤ j₂) :
    A i j₂ ≤ A i j₁ := hA.2.2.1 i j₁ j₂ hj
theorem one_of_ge (hA : IsAntiAdjUIO A) {i j : Fin n} (hij : j ≤ i) : A i j = 1 := hA.2.2.2 i j hij
theorem diag_eq_one (hA : IsAntiAdjUIO A) (i : Fin n) : A i i = 1 := hA.one_of_ge le_rfl

theorem entry_le_one (hA : IsAntiAdjUIO A) (i j : Fin n) : A i j ≤ 1 := by
  rcases hA.entry_zero_or_one i j with h | h <;> omega

theorem entry_eq_one_iff_ne_zero (hA : IsAntiAdjUIO A) {i j : Fin n} :
    A i j = 1 ↔ A i j ≠ 0 := by rcases hA.entry_zero_or_one i j with h | h <;> simp [h]

theorem lt_of_eq_zero (hA : IsAntiAdjUIO A) {i j : Fin n} (h0 : A i j = 0) : i < j := by
  by_contra hnot; have := hA.one_of_ge (not_lt.mp hnot); omega

theorem zero_of_zero_mono (hA : IsAntiAdjUIO A) {i₁ i₂ j₁ j₂ : Fin n}
    (hi : i₂ ≤ i₁) (hj : j₁ ≤ j₂) (h0 : A i₁ j₁ = 0) : A i₂ j₂ = 0 := by
  have := (hA.col_mono j₂ hi).trans (hA.row_anti i₁ hj); omega

theorem one_of_one_mono (hA : IsAntiAdjUIO A) {i₁ i₂ j₁ j₂ : Fin n}
    (hi : i₁ ≤ i₂) (hj : j₂ ≤ j₁) (h1 : A i₁ j₁ = 1) : A i₂ j₂ = 1 := by
  have := (hA.row_anti i₁ hj).trans (hA.col_mono j₂ hi)
  have := hA.entry_le_one i₂ j₂; omega

/-- Cast a natural-valued matrix `A` to entries in any semiring `R`. -/
def toRing (R : Type*) [Semiring R] (A : Matrix (Fin n) (Fin n) ℕ) : Matrix (Fin n) (Fin n) R :=
  A.map Nat.cast

@[simp, grind =]
theorem toRing_apply (R : Type*) [Semiring R] (A : Matrix (Fin n) (Fin n) ℕ) (i j : Fin n) :
    toRing R A i j = (A i j : R) := rfl

theorem toRing_submatrix (R : Type*) [Semiring R] (A : Matrix (Fin n) (Fin n) ℕ)
    {k : ℕ} (rows cols : Fin k → Fin n) :
    (toRing R A).submatrix rows cols = (A.submatrix rows cols).map Nat.cast := rfl

end IsAntiAdjUIO

/-- The finite type $\mathcal{A}_n$ of $n \times n$ antiadjacency matrices of unit interval
orders. -/
def AntiAdjUIO (n : ℕ) : Type := { A : Matrix (Fin n) (Fin n) ℕ // IsAntiAdjUIO A }

@[ext]
theorem AntiAdjUIO.ext {n : ℕ} {A B : AntiAdjUIO n} (h : A.1 = B.1) : A = B := Subtype.ext h

instance instFiniteAntiAdjUIO (n : ℕ) : Finite (AntiAdjUIO n) := by
  refine Finite.of_injective (fun (A : AntiAdjUIO n) i j ↦ decide (A.1 i j = 1))
    fun A B h ↦ Subtype.ext (Matrix.ext fun i j ↦ ?_)
  have hij : decide (A.1 i j = 1) = decide (B.1 i j = 1) := congrFun (congrFun h i) j
  rcases A.2.entry_zero_or_one i j with hA | hA <;>
    rcases B.2.entry_zero_or_one i j with hB | hB <;> simp [hA, hB] at hij ⊢

noncomputable instance instFintypeAntiAdjUIO (n : ℕ) : Fintype (AntiAdjUIO n) :=
  Fintype.ofFinite (AntiAdjUIO n)

/-- The all-ones $n \times n$ matrix belongs to $\mathcal{A}_n$. -/
theorem isAntiAdjUIO_ones (n : ℕ) : IsAntiAdjUIO (Matrix.of fun (_ _ : Fin n) ↦ 1) :=
  ⟨fun _ _ ↦ Or.inr rfl, fun _ _ _ _ ↦ le_rfl, fun _ _ _ _ ↦ le_rfl, fun _ _ _ ↦ rfl⟩

/-- The lower-triangular $0$-$1$ matrix `(if j ≤ i then 1 else 0)` belongs to $\mathcal{A}_n$. -/
theorem isAntiAdjUIO_lowerTriangular (n : ℕ) :
    IsAntiAdjUIO (Matrix.of fun (i j : Fin n) ↦ if j ≤ i then 1 else 0) := by
  refine ⟨fun i j ↦ ?_, fun i₁ i₂ j hi ↦ ?_, fun i j₁ j₂ hj ↦ ?_, fun i j hij ↦ ?_⟩
  · simp only [Matrix.of_apply]; split_ifs <;> simp
  · simp only [Matrix.of_apply]; split_ifs with h1 h2 <;> omega
  · simp only [Matrix.of_apply]; split_ifs with h1 h2 <;> omega
  · simp [hij]

end AntiAdjUIO

/-! ### 2. Total nonnegativity of $\mathcal{A}_n$ -/

section TotallyNonneg

private def rowOnes {k : ℕ} (B : Matrix (Fin k) (Fin k) ℕ) (i : Fin k) : ℕ :=
  (Finset.univ.filter fun j : Fin k ↦ B i j = 1).card

private lemma det_eq_zero_of_zero_upper_right_block {k : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin k) (Fin k) R) (u : Fin k)
    (hzero : ∀ ⦃i j : Fin k⦄, i ≤ u → u ≤ j → M i j = 0) : M.det = 0 := by
  rw [Matrix.det_apply']
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  suffices ∃ i : Fin k, σ i ≤ u ∧ u ≤ i by
    obtain ⟨i, hσu, hui⟩ := this
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) (hzero hσu hui))
  by_contra hnot
  let S : Finset (Fin k) := Finset.univ.filter (u ≤ ·)
  let T : Finset (Fin k) := Finset.univ.filter (u < ·)
  have himg : S.image σ ⊆ T := fun y hy ↦ by
    simp only [S, T, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    obtain ⟨i, hui, rfl⟩ := hy
    exact lt_of_not_ge fun hle ↦ hnot ⟨i, hle, hui⟩
  have hle := Finset.card_le_card himg
  rw [Finset.card_image_of_injective S σ.injective] at hle
  have hsub : T ⊂ S := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx ↦ ?_, fun heq ↦ ?_⟩
    · simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx.le
    · have hu : u ∈ S := by simp [S]
      rw [← heq] at hu; simp [T] at hu
  exact (Finset.card_lt_card hsub).not_ge hle

private lemma isLowerTriangular_of_isAntiAdjUIO_of_rows_ne {k : ℕ}
    {B : Matrix (Fin k) (Fin k) ℕ} (hB : IsAntiAdjUIO B)
    (hdistinct : ∀ i₁ i₂ : Fin k, i₁ < i₂ → B i₁ ≠ B i₂) :
    ∀ ⦃i j : Fin k⦄, i < j → B i j = 0 := by
  have hsub : ∀ i : Fin k, Finset.univ.filter (· ≤ i) ⊆ Finset.univ.filter (fun j ↦ B i j = 1) :=
    fun i j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hB.one_of_ge (Finset.mem_filter.mp hj).2⟩
  have hstrict : StrictMono (rowOnes B) := fun i₁ i₂ hlt ↦ by
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun j hj ↦ ?_, fun heq ↦ ?_⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hB.one_of_one_mono hlt.le le_rfl hj
    · refine hdistinct i₁ i₂ hlt (funext fun j ↦ ?_)
      have hmem := Finset.ext_iff.mp heq j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      rcases hB.entry_zero_or_one i₁ j with h1 | h1 <;>
        rcases hB.entry_zero_or_one i₂ j with h2 | h2 <;> simp [h1, h2] at hmem ⊢
  have hstep : ∀ d : ℕ, ∀ (i : Fin k) (hlt : i.val + d < k),
      rowOnes B i + d ≤ rowOnes B ⟨i.val + d, hlt⟩ := by
    intro d; induction d with
    | zero => intro i _; simp
    | succ d ih =>
      intro i hlt; have hd : i.val + d < k := by omega
      have h1 := ih i hd
      have h2 := hstrict (show (⟨i.val + d, hd⟩ : Fin k) < ⟨i.val + (d + 1), hlt⟩ from
        Fin.mk_lt_mk.mpr (by omega))
      omega
  have hcard_up : ∀ i : Fin k, rowOnes B i ≤ i.val + 1 := fun i ↦ by
    have hd_lt : i.val + (k - 1 - i.val) < k := by omega
    have h1 := hstep (k - 1 - i.val) i hd_lt
    have h2 : rowOnes B ⟨i.val + (k - 1 - i.val), hd_lt⟩ ≤ k := by
      simpa [rowOnes] using Finset.card_le_univ
        (Finset.univ.filter fun j : Fin k ↦ B ⟨i.val + (k - 1 - i.val), hd_lt⟩ j = 1)
    omega
  intro i j hij
  have hset_eq : Finset.univ.filter (· ≤ i) = Finset.univ.filter (fun c ↦ B i c = 1) := by
    refine Finset.eq_of_subset_of_card_le (hsub i) ?_
    rw [card_fin_filter_le i]; exact hcard_up i
  by_contra hne
  have hjmem : j ∈ Finset.univ.filter (fun c ↦ B i c = 1) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ j, (hB.entry_eq_one_iff_ne_zero).mpr hne⟩
  rw [← hset_eq, Finset.mem_filter] at hjmem; exact hij.not_ge hjmem.2

/-- Every square minor of `A ∈ \mathcal{A}_n` with strictly increasing row and column indices has
determinant equal to `0` or `1` over any commutative ring `R`. -/
theorem IsAntiAdjUIO.det_submatrix_eq_zero_or_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (hA : IsAntiAdjUIO A) (R : Type*) [CommRing R] {k : ℕ} {rows cols : Fin k → Fin n}
    (hrows : StrictMono rows) (hcols : StrictMono cols) :
    ((IsAntiAdjUIO.toRing R A).submatrix rows cols).det = 0 ∨
      ((IsAntiAdjUIO.toRing R A).submatrix rows cols).det = 1 := by
  let B : Matrix (Fin k) (Fin k) ℕ := A.submatrix rows cols
  let BR : Matrix (Fin k) (Fin k) R := (IsAntiAdjUIO.toRing R A).submatrix rows cols
  change BR.det = 0 ∨ BR.det = 1
  by_cases hdiag : ∃ u : Fin k, B u u = 0
  · obtain ⟨u, hu⟩ := hdiag
    refine Or.inl (det_eq_zero_of_zero_upper_right_block BR u fun i j hiu huj ↦ ?_)
    have h0 : A (rows i) (cols j) = 0 :=
      hA.zero_of_zero_mono (hrows.monotone hiu) (hcols.monotone huj) hu
    simp [BR, IsAntiAdjUIO.toRing, h0]
  · push Not at hdiag
    have hB : IsAntiAdjUIO B :=
      ⟨fun i j ↦ hA.entry_zero_or_one _ _,
       fun i₁ i₂ j hi ↦ hA.col_mono _ (hrows.monotone hi),
       fun i j₁ j₂ hj ↦ hA.row_anti _ (hcols.monotone hj),
       fun i j hij ↦ hA.one_of_one_mono le_rfl (hcols.monotone hij)
         ((hA.entry_eq_one_iff_ne_zero).mpr (hdiag i))⟩
    by_cases hdup : ∃ i₁ i₂ : Fin k, i₁ < i₂ ∧ B i₁ = B i₂
    · obtain ⟨i₁, i₂, hlt, heq⟩ := hdup
      refine Or.inl (Matrix.det_zero_of_row_eq hlt.ne (funext fun j ↦ ?_))
      simpa [BR, B, IsAntiAdjUIO.toRing] using congrArg (Nat.cast (R := R)) (congrFun heq j)
    · push Not at hdup
      have hlow_nat := isLowerTriangular_of_isAntiAdjUIO_of_rows_ne hB hdup
      have hlow_R : BR.IsLowerTriangular := fun i j hij ↦ by
        have h0 : A (rows i) (cols j) = 0 := hlow_nat (toDual_lt_toDual.mp hij)
        simp [BR, IsAntiAdjUIO.toRing, h0]
      refine Or.inr ?_
      rw [Matrix.det_of_isLowerTriangular BR hlow_R]
      refine Finset.prod_eq_one fun i _ ↦ ?_
      have hd : A (rows i) (cols i) = 1 := hB.diag_eq_one i
      simp [BR, IsAntiAdjUIO.toRing, hd]

/-- Every matrix in $\mathcal{A}_n$ is totally nonnegative over any ordered commutative ring `R`. -/
theorem IsAntiAdjUIO.isTotallyNonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (hA : IsAntiAdjUIO A) (R : Type*) [CommRing R] [PartialOrder R] [IsOrderedRing R] :
    (IsAntiAdjUIO.toRing R A).IsTotallyNonneg := by
  intro k rows cols hrows hcols
  rcases hA.det_submatrix_eq_zero_or_one R hrows hcols with h0 | h1
  · rw [h0]
  · rw [h1]; exact zero_le_one

/-- Every matrix in $\mathcal{A}_n$, cast to `Matrix (Fin n) (Fin n) ℤ`, is totally nonnegative. -/
theorem IsAntiAdjUIO.isTotallyNonneg_int {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (hA : IsAntiAdjUIO A) : (IsAntiAdjUIO.toRing ℤ A).IsTotallyNonneg := hA.isTotallyNonneg ℤ

/-- Every matrix in $\mathcal{A}_n$, cast to `Matrix (Fin n) (Fin n) ℝ`, is totally nonnegative. -/
theorem IsAntiAdjUIO.isTotallyNonneg_real {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (hA : IsAntiAdjUIO A) : (IsAntiAdjUIO.toRing ℝ A).IsTotallyNonneg := hA.isTotallyNonneg ℝ

end TotallyNonneg

/-! ### 3. Unit interval orders (`3 + 1` and `2 + 2` avoidance) and $A \leftrightarrow P(A)$ -/

section UnitIntervalOrder

/-- The four-element poset `3 + 1`, formed as the disjoint union of a `3`-element chain and a
singleton. -/
@[ext]
structure ThreePlusOne where
  /-- Underlying tagged element in `Fin 3 ⊕ Fin 1`. -/
  val : Fin 3 ⊕ Fin 1
  deriving DecidableEq

instance instFintypeThreePlusOne : Fintype ThreePlusOne :=
  Fintype.ofEquiv (Fin 3 ⊕ Fin 1)
    { toFun := ThreePlusOne.mk, invFun := ThreePlusOne.val,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- Boolean comparison for `ThreePlusOne`. -/
def threePlusOneLE (a b : ThreePlusOne) : Bool :=
  match a.val, b.val with
  | .inl x, .inl y => decide (x ≤ y)
  | .inr x, .inr y => decide (x ≤ y)
  | _, _ => false

instance instPartialOrderThreePlusOne : PartialOrder ThreePlusOne where
  le a b := threePlusOneLE a b = true
  le_refl a := by rcases a with ⟨x | x⟩ <;> simp [threePlusOneLE]
  le_trans a b c hab hbc := by
    rcases a with ⟨x | x⟩ <;> rcases b with ⟨y | y⟩ <;> rcases c with ⟨z | z⟩ <;>
      simp only [threePlusOneLE, decide_eq_true_eq, Bool.false_eq_true] at hab hbc ⊢
    · exact le_trans hab hbc
    · exact le_trans hab hbc
  le_antisymm a b hab hba := by
    rcases a with ⟨x | x⟩ <;> rcases b with ⟨y | y⟩ <;>
      simp only [threePlusOneLE, decide_eq_true_eq, Bool.false_eq_true] at hab hba
    · exact congrArg ThreePlusOne.mk (congrArg Sum.inl (le_antisymm hab hba))
    · exact congrArg ThreePlusOne.mk (congrArg Sum.inr (le_antisymm hab hba))

instance instDecidableLEThreePlusOne : DecidableRel (α := ThreePlusOne) (· ≤ ·) :=
  fun a b ↦ inferInstanceAs (Decidable (threePlusOneLE a b = true))

instance instDecidableLTThreePlusOne : DecidableRel (α := ThreePlusOne) (· < ·) :=
  fun a b ↦ decidable_of_iff (a ≤ b ∧ ¬ b ≤ a) lt_iff_le_not_ge.symm

@[simp]
theorem threePlusOne_le_iff (a b : ThreePlusOne) :
    a ≤ b ↔ (∃ x y, a.val = .inl x ∧ b.val = .inl y ∧ x ≤ y) ∨
      (∃ x y, a.val = .inr x ∧ b.val = .inr y ∧ x ≤ y) := by
  change threePlusOneLE a b = true ↔ _
  rcases a with ⟨x | x⟩ <;> rcases b with ⟨y | y⟩ <;> simp [threePlusOneLE]

/-- A poset `α` is **$(3+1)$-free** if it admits no order embedding of `ThreePlusOne`. -/
def IsThreePlusOneFree (α : Type*) [PartialOrder α] : Prop := IsEmpty (ThreePlusOne ↪o α)

theorem isThreePlusOneFree_def (α : Type*) [PartialOrder α] :
    IsThreePlusOneFree α = IsEmpty (ThreePlusOne ↪o α) := rfl

@[simp, grind =]
theorem isThreePlusOneFree_iff (α : Type*) [PartialOrder α] :
    IsThreePlusOneFree α ↔ IsEmpty (ThreePlusOne ↪o α) := Iff.rfl

/-- Elementwise four-point characterization of `IsThreePlusOneFree`: whenever `a < b < c`, no
element `d` can be incomparable to both `a` and `c` (equivalently, `d ≤ c ∨ a ≤ d`). -/
theorem isThreePlusOneFree_iff_forall (α : Type*) [PartialOrder α] :
    IsThreePlusOneFree α ↔ ∀ a b c d : α, a < b → b < c → d ≤ c ∨ a ≤ d := by
  constructor
  · intro h a b c d hab hbc
    by_contra hnot; push Not at hnot
    rcases hnot with ⟨hndc, hnad⟩
    let fn : ThreePlusOne → α := fun x ↦ match x.val with
      | .inl 0 => a | .inl 1 => b | .inl 2 => c | .inr 0 => d
    have hac : a < c := hab.trans hbc
    have hmap : ∀ u v : ThreePlusOne, fn u ≤ fn v ↔ u ≤ v := by
      intro u v
      rcases u with ⟨x | x⟩ <;> rcases v with ⟨y | y⟩
      · fin_cases x <;> fin_cases y
        exacts [iff_of_true le_rfl (by simp), iff_of_true hab.le (by simp),
          iff_of_true hac.le (by simp), iff_of_false hab.not_ge (by simp),
          iff_of_true le_rfl (by simp), iff_of_true hbc.le (by simp),
          iff_of_false hac.not_ge (by simp), iff_of_false hbc.not_ge (by simp),
          iff_of_true le_rfl (by simp)]
      · have hy : y = 0 := Subsingleton.elim y 0; subst hy; fin_cases x
        exacts [iff_of_false hnad (by simp), iff_of_false (fun h ↦ hnad (hab.le.trans h)) (by simp),
          iff_of_false (fun h ↦ hnad (hac.le.trans h)) (by simp)]
      · have hx : x = 0 := Subsingleton.elim x 0; subst hx; fin_cases y
        exacts [iff_of_false (fun h ↦ hndc (h.trans hac.le)) (by simp),
          iff_of_false (fun h ↦ hndc (h.trans hbc.le)) (by simp), iff_of_false hndc (by simp)]
      · have hx : x = 0 := Subsingleton.elim x 0; have hy : y = 0 := Subsingleton.elim y 0
        subst hx hy; exact iff_of_true le_rfl (by simp)
    have hinj : Function.Injective fn := fun u v huv ↦
      le_antisymm ((hmap u v).mp huv.le) ((hmap v u).mp huv.symm.le)
    exact h.false ⟨⟨fn, hinj⟩, hmap _ _⟩
  · intro h; refine ⟨fun f ↦ ?_⟩
    have h01 : f ⟨.inl 0⟩ < f ⟨.inl 1⟩ := f.lt_iff_lt.mpr (by simp [lt_iff_le_not_ge])
    have h12 : f ⟨.inl 1⟩ < f ⟨.inl 2⟩ := f.lt_iff_lt.mpr (by simp [lt_iff_le_not_ge])
    rcases h _ _ _ (f ⟨.inr 0⟩) h01 h12 with hle | hle
    · have hle' : (⟨.inr 0⟩ : ThreePlusOne) ≤ ⟨.inl 2⟩ := f.le_iff_le.mp hle; simp at hle'
    · have hle' : (⟨.inl 0⟩ : ThreePlusOne) ≤ ⟨.inr 0⟩ := f.le_iff_le.mp hle; simp at hle'

/-- A poset `α` is a **unit interval order** (`IsUnitIntervalOrder α`) if it contains no induced
copy of `2 + 2` or `3 + 1`. -/
def IsUnitIntervalOrder (α : Type*) [PartialOrder α] : Prop :=
  Order.IsTwoPlusTwoFree α ∧ IsThreePlusOneFree α

theorem isUnitIntervalOrder_def (α : Type*) [PartialOrder α] :
    IsUnitIntervalOrder α = (Order.IsTwoPlusTwoFree α ∧ IsThreePlusOneFree α) := rfl

@[simp, grind =]
theorem isUnitIntervalOrder_iff (α : Type*) [PartialOrder α] :
    IsUnitIntervalOrder α ↔ Order.IsTwoPlusTwoFree α ∧ IsThreePlusOneFree α := Iff.rfl

/-- Order isomorphism preserves `IsThreePlusOneFree`. -/
theorem isThreePlusOneFree_iff_of_orderIso {α β : Type*} [PartialOrder α] [PartialOrder β]
    (e : α ≃o β) : IsThreePlusOneFree α ↔ IsThreePlusOneFree β := by
  simp only [isThreePlusOneFree_iff_forall]
  exact ⟨fun h a b c d hab hbc ↦
      (h (e.symm a) (e.symm b) (e.symm c) (e.symm d)
        (e.symm.lt_iff_lt.mpr hab) (e.symm.lt_iff_lt.mpr hbc)).imp
        (fun h1 ↦ by simpa using e.le_iff_le.mpr h1)
        (fun h2 ↦ by simpa using e.le_iff_le.mpr h2),
    fun h a b c d hab hbc ↦
      (h (e a) (e b) (e c) (e d) (e.lt_iff_lt.mpr hab) (e.lt_iff_lt.mpr hbc)).imp
        e.le_iff_le.mp e.le_iff_le.mp⟩

/-- Order isomorphism preserves `IsUnitIntervalOrder`. -/
theorem isUnitIntervalOrder_iff_of_orderIso {α β : Type*} [PartialOrder α] [PartialOrder β]
    (e : α ≃o β) : IsUnitIntervalOrder α ↔ IsUnitIntervalOrder β :=
  and_congr (Order.isTwoPlusTwoFree_iff_of_orderIso e) (isThreePlusOneFree_iff_of_orderIso e)

/-- Given `A ∈ \mathcal{A}_n`, construct the finite poset $P(A)$ on `Fin n` in which
$i \le_{P(A)} j \iff i = j \lor A_{i,j} = 0$ (so strictly $i <_{P(A)} j \iff A_{i,j} = 0$). -/
def antiadjPoset {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ} (hA : IsAntiAdjUIO A) :
    Order.FinPoset n where
  toPartialOrder :=
    { le := fun i j ↦ i = j ∨ A i j = 0
      lt := fun i j ↦ A i j = 0
      le_refl := fun i ↦ Or.inl rfl
      le_trans := fun i j k hij hjk ↦ by
        rcases hij with rfl | hij0
        · exact hjk
        · rcases hjk with rfl | hjk0
          · exact Or.inr hij0
          · exact Or.inr (hA.zero_of_zero_mono le_rfl (hA.lt_of_eq_zero hjk0).le hij0)
      lt_iff_le_not_ge := fun i j ↦ ⟨fun h0 ↦ by
          have hij := hA.lt_of_eq_zero h0
          refine ⟨Or.inr h0, ?_⟩; rintro (rfl | hji0)
          · exact lt_irrefl _ hij
          · exact lt_asymm hij (hA.lt_of_eq_zero hji0),
        by rintro ⟨rfl | h0, hnot⟩; exacts [absurd (Or.inl rfl) hnot, h0]⟩
      le_antisymm := fun i j hij hji ↦ by
        rcases hij with rfl | hij0
        · rfl
        · rcases hji with rfl | hji0
          · rfl
          · exact absurd (hA.lt_of_eq_zero hji0) (hA.lt_of_eq_zero hij0).not_gt }

@[grind =]
theorem antiadjPoset_elem_lt_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (hA : IsAntiAdjUIO A) (x y : (antiadjPoset hA).Elem) :
    x < y ↔ A x.val y.val = 0 := Iff.rfl

@[grind =]
theorem antiadjPoset_elem_le_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (hA : IsAntiAdjUIO A) (x y : (antiadjPoset hA).Elem) :
    x ≤ y ↔ x = y ∨ A x.val y.val = 0 := by
  change x.val = y.val ∨ A x.val y.val = 0 ↔ x = y ∨ A x.val y.val = 0
  rw [Order.FinPoset.Elem.ext_iff]

/-- Every poset $P(A)$ arising from $A \in \mathcal{A}_n$ is a unit interval order (`(2+2)`-free and
`(3+1)`-free). -/
theorem IsAntiAdjUIO.isUnitIntervalOrder {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (hA : IsAntiAdjUIO A) : IsUnitIntervalOrder (antiadjPoset hA).Elem := by
  refine ⟨?_, ?_⟩
  · rw [Order.isTwoPlusTwoFree_iff_forall]; intro a b c d hab hcd
    rw [antiadjPoset_elem_lt_iff] at hab hcd; simp only [antiadjPoset_elem_le_iff]
    exact (le_total a.val c.val).imp (fun hac ↦ Or.inr (hA.zero_of_zero_mono hac le_rfl hcd))
      (fun hca ↦ Or.inr (hA.zero_of_zero_mono hca le_rfl hab))
  · rw [isThreePlusOneFree_iff_forall]; intro a b c d hab hbc
    rw [antiadjPoset_elem_lt_iff] at hab hbc; simp only [antiadjPoset_elem_le_iff]
    exact (le_or_gt d.val b.val).imp (fun hdb ↦ Or.inr (hA.zero_of_zero_mono hdb le_rfl hbc))
      (fun hbd ↦ Or.inr (hA.zero_of_zero_mono le_rfl hbd.le hab))

/-- The **antiadjacency matrix** of a finite poset `α` with respect to a labeling `e : Fin n ≃ α`:
its `(i, j)` entry is `0` if `e i < e j` and `1` otherwise. -/
def posetAntiAdj {α : Type*} [PartialOrder α] [DecidableLT α] {n : ℕ} (e : Fin n ≃ α) :
    Matrix (Fin n) (Fin n) ℕ :=
  Matrix.of fun i j ↦ if e i < e j then 0 else 1

@[simp, grind =]
theorem posetAntiAdj_apply {α : Type*} [PartialOrder α] [DecidableLT α] {n : ℕ}
    (e : Fin n ≃ α) (i j : Fin n) :
    posetAntiAdj e i j = if e i < e j then 0 else 1 := rfl

/-- Recovering `A` from `antiadjPoset hA` under the canonical labeling `i ↦ ⟨i⟩`. -/
@[simp]
theorem posetAntiAdj_antiadjPoset {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ} (hA : IsAntiAdjUIO A) :
    posetAntiAdj
      ({ toFun := Order.FinPoset.Elem.mk, invFun := Order.FinPoset.Elem.val,
         left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl } :
        Fin n ≃ (antiadjPoset hA).Elem) = A := by
  ext i j; rw [posetAntiAdj_apply]
  have hiff : (⟨i⟩ : (antiadjPoset hA).Elem) < ⟨j⟩ ↔ A i j = 0 := Iff.rfl
  split_ifs with hlt
  · exact (hiff.mp hlt).symm
  · exact ((hA.entry_eq_one_iff_ne_zero).mpr (mt hiff.mpr hlt)).symm

end UnitIntervalOrder

/-! ### 4. Canonical score labeling (`arScore`, `IsARLabeling`) and converse theorem -/

section ARLabeling

/-- The canonical down-set minus up-set score
$\beta(y) = \#\{x \in P \mid x \le_P y\} - \#\{z \in P \mid y \le_P z\}$. -/
def arScore {α : Type*} [Fintype α] [PartialOrder α] [DecidableLE α] (y : α) : ℤ :=
  ((Finset.univ.filter fun x : α ↦ x ≤ y).card : ℤ) -
    ((Finset.univ.filter fun z : α ↦ y ≤ z).card : ℤ)

theorem arScore_def {α : Type*} [Fintype α] [PartialOrder α] [DecidableLE α] (y : α) :
    arScore y = ((Finset.univ.filter fun x : α ↦ x ≤ y).card : ℤ) -
      ((Finset.univ.filter fun z : α ↦ y ≤ z).card : ℤ) := rfl

/-- Equivalent expression of `arScore` in terms of strict down-sets and strict up-sets:
$\beta(y) = \#\{x \mid x < y\} - \#\{z \mid y < z\}$. -/
theorem arScore_eq_strict_sub {α : Type*} [Fintype α] [PartialOrder α]
    [DecidableLE α] [DecidableLT α] (y : α) :
    arScore y = ((Order.finStrictDownSet y).card : ℤ) - ((Order.finStrictUpSet y).card : ℤ) := by
  classical
  have hdown : Finset.univ.filter (fun x : α ↦ x ≤ y) = insert y (Order.finStrictDownSet y) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Order.mem_finStrictDownSet, le_iff_eq_or_lt]
  have hup : Finset.univ.filter (fun z : α ↦ y ≤ z) = insert y (Order.finStrictUpSet y) := by
    ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Order.mem_finStrictUpSet, le_iff_eq_or_lt, eq_comm]
  rw [arScore_def, hdown, hup, Finset.card_insert_of_notMem (by simp),
    Finset.card_insert_of_notMem (by simp)]; omega

/-- Strict monotonicity of `arScore` along `<` in any finite poset. -/
theorem arScore_lt_of_lt {α : Type*} [Fintype α] [PartialOrder α] [DecidableLE α]
    {x y : α} (hxy : x < y) : arScore x < arScore y := by
  classical
  rw [arScore_eq_strict_sub, arScore_eq_strict_sub]
  have hsub1 : Order.finStrictDownSet x ⊂ Order.finStrictDownSet y :=
    Finset.ssubset_iff_subset_ne.mpr
      ⟨fun u hu ↦ Order.mem_finStrictDownSet.mpr ((Order.mem_finStrictDownSet.mp hu).trans hxy),
       fun heq ↦ lt_irrefl x (Order.mem_finStrictDownSet.mp
         (heq ▸ Order.mem_finStrictDownSet.mpr hxy))⟩
  have hsub2 : Order.finStrictUpSet y ⊂ Order.finStrictUpSet x :=
    Finset.ssubset_iff_subset_ne.mpr
      ⟨fun u hu ↦ Order.mem_finStrictUpSet.mpr (hxy.trans (Order.mem_finStrictUpSet.mp hu)),
       fun heq ↦ lt_irrefl y (Order.mem_finStrictUpSet.mp
         (heq ▸ Order.mem_finStrictUpSet.mpr hxy))⟩
  have hc1 := Finset.card_lt_card hsub1
  have hc2 := Finset.card_lt_card hsub2; omega

/-- Key unit-interval-order property: in a finite unit interval order (`(2+2)`-free and
`(3+1)`-free), whenever `arScore x ≤ arScore y`, we have `finStrictDownSet x ⊆ finStrictDownSet y`
and `finStrictUpSet y ⊆ finStrictUpSet x`. -/
theorem strictSets_subset_of_arScore_le {α : Type*} [Fintype α] [PartialOrder α]
    [DecidableLE α] [DecidableLT α] (hα : IsUnitIntervalOrder α) {x y : α}
    (hscore : arScore x ≤ arScore y) :
    Order.finStrictDownSet x ⊆ Order.finStrictDownSet y ∧
      Order.finStrictUpSet y ⊆ Order.finStrictUpSet x := by
  classical
  rcases hα with ⟨h22, h31⟩
  have hdown_tot : Order.finStrictDownSet x ⊆ Order.finStrictDownSet y ∨
      Order.finStrictDownSet y ⊆ Order.finStrictDownSet x := by
    simpa only [← Order.coe_finStrictDownSet, Finset.coe_subset] using
      (Order.isTwoPlusTwoFree_iff_strictDownSet_chain α).mp h22 x y
  have hup_tot : Order.finStrictUpSet x ⊆ Order.finStrictUpSet y ∨
      Order.finStrictUpSet y ⊆ Order.finStrictUpSet x := by
    simpa only [← Order.coe_finStrictUpSet, Finset.coe_subset] using
      (Order.isTwoPlusTwoFree_iff_strictUpSet_chain α).mp h22 x y
  have no_both_strict : ∀ u v : α,
      ¬ (Order.finStrictDownSet u ⊂ Order.finStrictDownSet v ∧
         Order.finStrictUpSet u ⊂ Order.finStrictUpSet v) := fun u v ⟨hD, hU⟩ ↦ by
    obtain ⟨a, ha_v, ha_nu⟩ := Finset.exists_of_ssubset hD
    obtain ⟨c, hc_v, hc_nu⟩ := Finset.exists_of_ssubset hU
    rw [Order.mem_finStrictDownSet] at ha_v ha_nu; rw [Order.mem_finStrictUpSet] at hc_v hc_nu
    rcases (isThreePlusOneFree_iff_forall α).mp h31 a v c u ha_v hc_v with huc | hau
    · exact (eq_or_lt_of_le huc).elim (fun h ↦ ha_nu (h ▸ ha_v.trans hc_v)) hc_nu
    · exact (eq_or_lt_of_le hau).elim (fun h ↦ hc_nu (h ▸ ha_v.trans hc_v)) ha_nu
  rw [arScore_eq_strict_sub, arScore_eq_strict_sub] at hscore
  refine ⟨?_, ?_⟩
  · refine hdown_tot.elim id fun hyx ↦ ?_
    by_cases heqD : Order.finStrictDownSet y = Order.finStrictDownSet x
    · rw [heqD]
    · exfalso; have hssD := Finset.ssubset_iff_subset_ne.mpr ⟨hyx, heqD⟩
      have hcD := Finset.card_lt_card hssD
      have hcU : (Order.finStrictUpSet y).card < (Order.finStrictUpSet x).card := by omega
      exact hup_tot.elim (fun huxy ↦ (Finset.card_le_card huxy).not_gt hcU) fun huyx ↦
        no_both_strict y x ⟨hssD, Finset.ssubset_iff_subset_ne.mpr
          ⟨huyx, fun h ↦ by rw [h] at hcU; exact lt_irrefl _ hcU⟩⟩
  · refine hup_tot.symm.elim id fun huxy ↦ ?_
    by_cases heqU : Order.finStrictUpSet x = Order.finStrictUpSet y
    · rw [heqU]
    · exfalso; have hssU := Finset.ssubset_iff_subset_ne.mpr ⟨huxy, heqU⟩
      have hcU := Finset.card_lt_card hssU
      have hcD : (Order.finStrictDownSet x).card < (Order.finStrictDownSet y).card := by omega
      exact hdown_tot.elim
        (fun hdxy ↦ no_both_strict x y ⟨Finset.ssubset_iff_subset_ne.mpr
          ⟨hdxy, fun h ↦ by rw [h] at hcD; exact lt_irrefl _ hcD⟩, hssU⟩)
        fun hdyx ↦ (Finset.card_le_card hdyx).not_gt hcD

/-- A bijection `e : Fin n ≃ α` is a **score-nondecreasing labeling** (`IsARLabeling e`) if
$\beta(e_0) \le \beta(e_1) \le \cdots \le \beta(e_{n-1})$. -/
def IsARLabeling {α : Type*} [Fintype α] [PartialOrder α] [DecidableLE α] {n : ℕ}
    (e : Fin n ≃ α) : Prop :=
  Monotone (fun i : Fin n ↦ arScore (e i))

theorem isARLabeling_def {α : Type*} [Fintype α] [PartialOrder α] [DecidableLE α] {n : ℕ}
    (e : Fin n ≃ α) : IsARLabeling e ↔ Monotone (fun i : Fin n ↦ arScore (e i)) := Iff.rfl

/-- Every finite poset `α` admits a labeling `e : Fin (Fintype.card α) ≃ α` satisfying
`IsARLabeling e`. -/
theorem exists_arLabeling (α : Type*) [Fintype α] [PartialOrder α] [DecidableLE α] :
    ∃ e : Fin (Fintype.card α) ≃ α, IsARLabeling e := by
  classical
  let l : List α :=
    (Finset.univ : Finset α).toList.mergeSort (fun x y ↦ decide (arScore x ≤ arScore y))
  have hperm : l.Perm (Finset.univ : Finset α).toList := List.mergeSort_perm _ _
  have hnodup : l.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList _)
  have hlen : l.length = Fintype.card α := by
    rw [hperm.length_eq, Finset.length_toList, Finset.card_univ]
  have hsorted : l.Pairwise (fun x y ↦ arScore x ≤ arScore y) :=
    (List.pairwise_mergeSort
      (le := fun x y ↦ decide (arScore x ≤ arScore y))
      (fun x y z hxy hyz ↦
        decide_eq_true (le_trans (of_decide_eq_true hxy) (of_decide_eq_true hyz)))
      (fun x y ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _)
      (Finset.univ : Finset α).toList).imp fun h ↦ of_decide_eq_true h
  let f : Fin (Fintype.card α) → α := fun i ↦ l[i.val]'(by omega)
  have hinj : Function.Injective f := fun i j hij ↦ Fin.ext ((hnodup.getElem_inj_iff).mp hij)
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, Fintype.card_fin _⟩
  refine ⟨Equiv.ofBijective f hbij, fun i j hij ↦ ?_⟩
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp hsorted i.val j.val (by omega) (by omega) hlt

/-- **Converse of the $A \leftrightarrow P(A)$ correspondence**: for any finite unit interval order
`α` and any `IsARLabeling` `e : Fin n ≃ α`, the antiadjacency matrix `posetAntiAdj e` belongs to
$\mathcal{A}_n$. -/
theorem IsARLabeling.isAntiAdjUIO {α : Type*} [Fintype α] [PartialOrder α]
    [DecidableLE α] [DecidableLT α] {n : ℕ} {e : Fin n ≃ α}
    (hα : IsUnitIntervalOrder α) (he : IsARLabeling e) :
    IsAntiAdjUIO (posetAntiAdj e) := by
  refine ⟨fun i j ↦ ?_, fun i₁ i₂ j hi ↦ ?_, fun i j₁ j₂ hj ↦ ?_, fun i j hij ↦ ?_⟩
  · simp only [posetAntiAdj_apply]; split_ifs <;> simp
  · simp only [posetAntiAdj_apply]
    by_cases h1 : e i₁ < e j <;> by_cases h2 : e i₂ < e j
    · simp [h1, h2]
    · simp [h1, h2]
    · exact absurd (Order.mem_finStrictUpSet.mp
        ((strictSets_subset_of_arScore_le hα (he hi)).2 (Order.mem_finStrictUpSet.mpr h2))) h1
    · simp [h1, h2]
  · simp only [posetAntiAdj_apply]
    by_cases h1 : e i < e j₂ <;> by_cases h2 : e i < e j₁
    · simp [h1, h2]
    · simp [h1, h2]
    · exact absurd (Order.mem_finStrictDownSet.mp
        ((strictSets_subset_of_arScore_le hα (he hj)).1 (Order.mem_finStrictDownSet.mpr h2))) h1
    · simp [h1, h2]
  · simp only [posetAntiAdj_apply, ite_eq_right_iff]
    exact fun hlt ↦ absurd (arScore_lt_of_lt hlt) (he hij).not_gt

/-- Explicit order isomorphism `(antiadjPoset (he.isAntiAdjUIO hα)).Elem ≃o α` induced by an
`IsARLabeling` `e : Fin n ≃ α`. -/
def IsARLabeling.orderIsoAntiadjPoset {α : Type*} [Fintype α] [PartialOrder α]
    [DecidableLE α] [DecidableLT α] {n : ℕ} {e : Fin n ≃ α}
    (hα : IsUnitIntervalOrder α) (he : IsARLabeling e) :
    (antiadjPoset (he.isAntiAdjUIO hα)).Elem ≃o α where
  toFun x := e x.val
  invFun a := ⟨e.symm a⟩
  left_inv x := by simp
  right_inv a := e.apply_symm_apply a
  map_rel_iff' := by
    intro x y; change e x.val ≤ e y.val ↔ x ≤ y
    rw [antiadjPoset_elem_le_iff, posetAntiAdj_apply]
    constructor
    · intro hle
      exact (eq_or_lt_of_le hle).imp (fun heq ↦ Order.FinPoset.Elem.ext (e.injective heq))
        (fun hlt ↦ ite_eq_left_iff.mpr fun hnot ↦ absurd hlt hnot)
    · rintro (rfl | h0)
      · exact le_rfl
      · by_cases hlt : e x.val < e y.val
        · exact hlt.le
        · simp [hlt] at h0

/-- On `antiadjPoset hA`, the identity labeling `i ↦ ⟨i⟩` already satisfies `IsARLabeling`. -/
theorem isARLabeling_antiadjPoset {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ} (hA : IsAntiAdjUIO A) :
    IsARLabeling
      ({ toFun := Order.FinPoset.Elem.mk, invFun := Order.FinPoset.Elem.val,
         left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl } :
        Fin n ≃ (antiadjPoset hA).Elem) := by
  intro i₁ i₂ hi
  change arScore (⟨i₁⟩ : (antiadjPoset hA).Elem) ≤ arScore (⟨i₂⟩ : (antiadjPoset hA).Elem)
  rw [arScore_eq_strict_sub, arScore_eq_strict_sub]
  have hsubD : Order.finStrictDownSet (⟨i₁⟩ : (antiadjPoset hA).Elem) ⊆
      Order.finStrictDownSet (⟨i₂⟩ : (antiadjPoset hA).Elem) := fun u hu ↦ by
    rw [Order.mem_finStrictDownSet, antiadjPoset_elem_lt_iff] at hu ⊢
    exact hA.zero_of_zero_mono le_rfl hi hu
  have hsubU : Order.finStrictUpSet (⟨i₂⟩ : (antiadjPoset hA).Elem) ⊆
      Order.finStrictUpSet (⟨i₁⟩ : (antiadjPoset hA).Elem) := fun u hu ↦ by
    rw [Order.mem_finStrictUpSet, antiadjPoset_elem_lt_iff] at hu ⊢
    exact hA.zero_of_zero_mono hi le_rfl hu
  have hcD := Finset.card_le_card hsubD
  have hcU := Finset.card_le_card hsubU; omega

end ARLabeling

/-! ### 5. Peak entries and maximal antichains -/

section Peaks

/-- An entry `(c, d)` of `A` is a **Dyck-path peak** (`IsAntiAdjPeak A c d`) if `A c d = 1`,
`(c, d)` is the rightmost nonzero entry in row `c`, and `(c, d)` is the topmost nonzero entry in
column `d`. -/
def IsAntiAdjPeak {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (c d : Fin n) : Prop :=
  A c d = 1 ∧ (∀ j : Fin n, d < j → A c j = 0) ∧ (∀ i : Fin n, i < c → A i d = 0)

theorem isAntiAdjPeak_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (c d : Fin n) :
    IsAntiAdjPeak A c d ↔
      A c d = 1 ∧ (∀ j : Fin n, d < j → A c j = 0) ∧ (∀ i : Fin n, i < c → A i d = 0) := Iff.rfl

instance instDecidableIsAntiAdjPeak {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (c d : Fin n) :
    Decidable (IsAntiAdjPeak A c d) :=
  decidable_of_iff
    ((decide (A c d = 1) &&
      ((List.finRange n).all fun j ↦ decide (d < j → A c j = 0)) &&
      ((List.finRange n).all fun i ↦ decide (i < c → A i d = 0))) = true)
    (by simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
      decide_eq_true_eq, isAntiAdjPeak_def, and_assoc])

theorem IsAntiAdjPeak.le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ} (hA : IsAntiAdjUIO A)
    {c d : Fin n} (hp : IsAntiAdjPeak A c d) : c ≤ d := by
  by_contra hlt; have := hp.2.1 c (not_le.mp hlt); have := hA.diag_eq_one c; omega

/-- Embedding an index interval `[c, d] ⊆ Fin n` as a subset of `(antiadjPoset hA).Elem`. -/
def posetInterval {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ} (hA : IsAntiAdjUIO A)
    (c d : Fin n) : Set (antiadjPoset hA).Elem :=
  { x | c ≤ x.val ∧ x.val ≤ d }

@[simp, grind =]
theorem mem_posetInterval {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ} (hA : IsAntiAdjUIO A)
    {c d : Fin n} {x : (antiadjPoset hA).Elem} :
    x ∈ posetInterval hA c d ↔ c ≤ x.val ∧ x.val ≤ d := Iff.rfl

private lemma isAntichain_posetInterval_of_eq_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (hA : IsAntiAdjUIO A) {c d : Fin n} (hcd1 : A c d = 1) :
    IsAntichain (· ≤ ·) (posetInterval hA c d) := fun x hx y hy hne hle ↦ by
  have hle' : x ≤ y := hle; rw [antiadjPoset_elem_le_iff] at hle'
  rcases hle' with rfl | hxy0
  · exact hne rfl
  · have := hA.one_of_one_mono hx.1 hy.2 hcd1; omega

/-- For any $A \in \mathcal{A}_n$ and indices `c ≤ d` in `Fin n`, `posetInterval hA c d` is a
maximal antichain of $P(A)$ if and only if `(c, d)` is a peak of `A` (`IsAntiAdjPeak A c d`). -/
theorem isMaxAntichain_posetInterval_iff_peak {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (hA : IsAntiAdjUIO A) {c d : Fin n} (hcd : c ≤ d) :
    IsMaxAntichain (· ≤ ·) (posetInterval hA c d) ↔ IsAntiAdjPeak A c d := by
  constructor
  · intro hmax
    have hcd1 : A c d = 1 := by
      rcases eq_or_lt_of_le hcd with rfl | hlt
      · exact hA.diag_eq_one c
      · have hnle : ¬ ((⟨c⟩ : (antiadjPoset hA).Elem) ≤ ⟨d⟩) :=
          hmax.isAntichain ⟨le_rfl, hcd⟩ ⟨hcd, le_rfl⟩
            (fun h ↦ hlt.ne (congrArg Order.FinPoset.Elem.val h))
        rw [antiadjPoset_elem_le_iff] at hnle; push Not at hnle
        exact (hA.entry_eq_one_iff_ne_zero).mpr hnle.2
    refine ⟨hcd1, fun j hdj ↦ ?_, fun i hic ↦ ?_⟩
    · have hj_not : (⟨j⟩ : (antiadjPoset hA).Elem) ∉ posetInterval hA c d :=
        fun h ↦ hdj.not_ge h.2
      have hnot_anti : ¬ IsAntichain (· ≤ ·) (insert ⟨j⟩ (posetInterval hA c d)) := fun hanti ↦
        hj_not (hmax.2 hanti (Set.subset_insert _ _) ▸ Set.mem_insert _ _)
      rw [isAntichain_insert] at hnot_anti; push Not at hnot_anti
      obtain ⟨x, hx_mem, hxj_ne, hcomp⟩ := hnot_anti hmax.isAntichain
      by_cases h1 : (⟨j⟩ : (antiadjPoset hA).Elem) ≤ x
      · exfalso; rw [antiadjPoset_elem_le_iff] at h1
        exact h1.elim (fun h ↦ hxj_ne h) (fun h0 ↦ (hA.lt_of_eq_zero h0).not_gt
          (hx_mem.2.trans_lt hdj))
      · have h2 := hcomp h1; rw [antiadjPoset_elem_le_iff] at h2
        exact h2.elim (fun h ↦ absurd h.symm hxj_ne)
          (fun h0 ↦ hA.zero_of_zero_mono hx_mem.1 le_rfl h0)
    · have hi_not : (⟨i⟩ : (antiadjPoset hA).Elem) ∉ posetInterval hA c d :=
        fun h ↦ hic.not_ge h.1
      have hnot_anti : ¬ IsAntichain (· ≤ ·) (insert ⟨i⟩ (posetInterval hA c d)) := fun hanti ↦
        hi_not (hmax.2 hanti (Set.subset_insert _ _) ▸ Set.mem_insert _ _)
      rw [isAntichain_insert] at hnot_anti; push Not at hnot_anti
      obtain ⟨x, hx_mem, hix_ne, hcomp⟩ := hnot_anti hmax.isAntichain
      by_cases h1 : (⟨i⟩ : (antiadjPoset hA).Elem) ≤ x
      · rw [antiadjPoset_elem_le_iff] at h1
        exact h1.elim (fun h ↦ absurd h hix_ne) (fun h0 ↦ hA.zero_of_zero_mono le_rfl hx_mem.2 h0)
      · exfalso; have h2 := hcomp h1; rw [antiadjPoset_elem_le_iff] at h2
        exact h2.elim (fun h ↦ hix_ne h.symm)
          (fun h0 ↦ (hA.lt_of_eq_zero h0).not_gt (hic.trans_le hx_mem.1))
  · rintro ⟨hcd1, hright, htop⟩
    refine ⟨fun x hx y hy hne hle ↦ ?_,
      fun t ht hsub ↦ Set.Subset.antisymm hsub fun z hz ↦ ?_⟩
    · have hle' : x ≤ y := hle; rw [antiadjPoset_elem_le_iff] at hle'
      rcases hle' with rfl | hxy0
      · exact hne rfl
      · have := hA.one_of_one_mono hx.1 hy.2 hcd1; omega
    · by_contra hz_not; rw [mem_posetInterval] at hz_not
      rcases (by omega : z.val < c ∨ d < z.val) with hzc | hdz
      · exact ht hz (hsub ⟨hcd, le_rfl⟩)
          (fun heq ↦ (hzc.trans_le hcd).ne (congrArg (fun x ↦ x.val) heq))
          ((antiadjPoset_elem_le_iff hA z ⟨d⟩).mpr (Or.inr (htop z.val hzc)))
      · exact ht (hsub ⟨le_rfl, hcd⟩) hz
          (fun heq ↦ (hcd.trans_lt hdz).ne (congrArg (fun x ↦ x.val) heq))
          ((antiadjPoset_elem_le_iff hA ⟨c⟩ z).mpr (Or.inr (hright z.val hdz)))

/-- For any finite unit interval order `α` and score-nondecreasing labeling `e : Fin n ≃ α`, let
`A = posetAntiAdj e`. For `c ≤ d` in `Fin n`, the image `e '' Set.Icc c d` is a maximal antichain
in `α` if and only if `IsAntiAdjPeak A c d`. -/
theorem IsARLabeling.isMaxAntichain_image_Icc_iff_peak {α : Type*} [Fintype α]
    [PartialOrder α] [DecidableLE α] [DecidableLT α] {n : ℕ} {e : Fin n ≃ α}
    (hα : IsUnitIntervalOrder α) (he : IsARLabeling e) {c d : Fin n} (hcd : c ≤ d) :
    IsMaxAntichain (· ≤ ·) (e '' Set.Icc c d) ↔ IsAntiAdjPeak (posetAntiAdj e) c d := by
  let hA := he.isAntiAdjUIO hα; let iso := he.orderIsoAntiadjPoset hα
  have himg : e '' Set.Icc c d = iso '' posetInterval hA c d := by
    ext a; simp only [Set.mem_image, Set.mem_Icc, mem_posetInterval]
    exact ⟨fun ⟨i, hi, hia⟩ ↦ ⟨⟨i⟩, hi, hia⟩, fun ⟨x, hx, hxa⟩ ↦ ⟨x.val, hx, hxa⟩⟩
  rw [himg, ← isMaxAntichain_posetInterval_iff_peak hA hcd]
  exact ⟨fun hm ↦
    ⟨by simpa [Set.preimage_image_eq _ iso.injective] using hm.isAntichain.preimage_iso iso,
     fun t ht hsub ↦ Set.image_injective.mpr iso.injective (hm.2 (ht.image_iso iso)
       (Set.image_mono hsub))⟩,
    fun hm ↦ ⟨hm.isAntichain.image_iso iso, fun t ht hsub ↦ by
      simpa [iso.image_preimage] using
        congrArg (Set.image iso) (hm.2 (ht.preimage_iso iso) (Set.image_subset_iff.mp hsub))⟩⟩

/-- Every maximal antichain of $P(A)$ on a nonempty index set (`0 < n`) is a contiguous interval
`posetInterval hA c d` for a peak `(c, d)` with `c ≤ d`. -/
theorem exists_posetInterval_of_isMaxAntichain {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℕ} (hA : IsAntiAdjUIO A)
    {s : Set (antiadjPoset hA).Elem} (hs : IsMaxAntichain (· ≤ ·) s) :
    ∃ c d : Fin n, c ≤ d ∧ s = posetInterval hA c d ∧ IsAntiAdjPeak A c d := by
  obtain ⟨x₀, hx₀⟩ := (hs.nonempty_iff).mp ⟨⟨0⟩⟩
  classical
  let fs : Finset (Fin n) :=
    (Finset.univ.filter fun x : (antiadjPoset hA).Elem ↦ x ∈ s).image (fun x ↦ x.val)
  have hfs_ne : fs.Nonempty :=
    ⟨x₀.val, Finset.mem_image.mpr ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, hx₀⟩, rfl⟩⟩
  let c : Fin n := fs.min' hfs_ne; let d : Fin n := fs.max' hfs_ne
  have hcd : c ≤ d := Finset.min'_le fs d (Finset.max'_mem fs hfs_ne)
  have hc_in_s : (⟨c⟩ : (antiadjPoset hA).Elem) ∈ s := by
    obtain ⟨x, hx, hval⟩ := Finset.mem_image.mp (Finset.min'_mem fs hfs_ne)
    exact (Order.FinPoset.Elem.ext hval : x = ⟨c⟩) ▸ (Finset.mem_filter.mp hx).2
  have hd_in_s : (⟨d⟩ : (antiadjPoset hA).Elem) ∈ s := by
    obtain ⟨x, hx, hval⟩ := Finset.mem_image.mp (Finset.max'_mem fs hfs_ne)
    exact (Order.FinPoset.Elem.ext hval : x = ⟨d⟩) ▸ (Finset.mem_filter.mp hx).2
  have hcd1 : A c d = 1 := by
    rcases eq_or_lt_of_le hcd with heq | hlt
    · rw [heq]; exact hA.diag_eq_one d
    · have hnle : ¬ ((⟨c⟩ : (antiadjPoset hA).Elem) ≤ ⟨d⟩) :=
        hs.isAntichain hc_in_s hd_in_s (fun h ↦ hlt.ne (congrArg Order.FinPoset.Elem.val h))
      rw [antiadjPoset_elem_le_iff] at hnle; push Not at hnle
      exact (hA.entry_eq_one_iff_ne_zero).mpr hnle.2
  have hsub_s_int : s ⊆ posetInterval hA c d := fun x hx ↦
    let hxfs : x.val ∈ fs := Finset.mem_image.mpr
      ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩, rfl⟩
    ⟨Finset.min'_le fs x.val hxfs, Finset.le_max' fs x.val hxfs⟩
  have hs_eq : s = posetInterval hA c d :=
    hs.2 (isAntichain_posetInterval_of_eq_one hA hcd1) hsub_s_int
  exact ⟨c, d, hcd, hs_eq, (isMaxAntichain_posetInterval_iff_peak hA hcd).mp (hs_eq ▸ hs)⟩

end Peaks

/-! ### 6. Non-vacuity witnesses on $n = 4$ -/

section Witnesses

/-- The concrete $4 \times 4$ matrix in $\mathcal{A}_4$ with row ones counts `1, 3, 3, 4`. -/
def exampleMatrixFour : Matrix (Fin 4) (Fin 4) ℕ :=
  !![1, 0, 0, 0; 1, 1, 1, 0; 1, 1, 1, 0; 1, 1, 1, 1]

/-- `exampleMatrixFour` belongs to $\mathcal{A}_4$. -/
theorem isAntiAdjUIO_exampleMatrixFour : IsAntiAdjUIO exampleMatrixFour := by decide

/-- `exampleMatrixFour` is totally nonnegative over `ℝ`, defines a 4-element unit interval order on
`Fin 4`, and has a Dyck-path peak at `(1, 2)` (`[2, 3]` in 1-indexed coordinates). -/
theorem exampleMatrixFour_properties :
    (IsAntiAdjUIO.toRing ℝ exampleMatrixFour).IsTotallyNonneg ∧
    IsUnitIntervalOrder (antiadjPoset isAntiAdjUIO_exampleMatrixFour).Elem ∧
    IsAntiAdjPeak exampleMatrixFour 1 2 :=
  ⟨isAntiAdjUIO_exampleMatrixFour.isTotallyNonneg_real,
   isAntiAdjUIO_exampleMatrixFour.isUnitIntervalOrder, by decide⟩

end Witnesses

end Papers.arxiv_2610_04809
