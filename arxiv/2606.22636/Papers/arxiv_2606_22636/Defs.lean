module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weibo Fu, Qian Qin, Guanyang Wang,
   "Spectral Gap for the Binary Fixed-Margin Swap Chain", arXiv:2606.22636,
   https://arxiv.org/abs/2606.22636. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.MarkovChain.DisjointDecomposition
public import PaperLib.Probability.MarkovChain.GibbsAveraging
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Definitions for the Binary Fixed-Margin Swap and Heat-Bath Chains

This module defines the state space `Ω(r, c)` of `m × n` binary matrices with prescribed row
and column sums, the uniform distribution on finite state spaces, unordered index pairs,
`2 × 2` checkerboard swap moves, the non-lazy and lazy swap transition matrices `P_sw`, and
the two-row conditional expectation projections `E_θ` together with the two-row heat-bath
transition matrix `P_H`. All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2606_22636

open Finset Matrix ProbabilityTheory

/-! ## Row/Column Margins and Fixed-Margin State Space -/

/-- The row sum of row `i` in an `m × n` binary matrix `X`. -/
def rowSum {m n : ℕ} (X : Matrix (Fin m) (Fin n) Bool) (i : Fin m) : ℕ :=
  ∑ j : Fin n, if X i j then 1 else 0

/-- Definitional equation for `rowSum`. -/
theorem rowSum_def {m n : ℕ} :
    (rowSum (m := m) (n := n)) = fun X i ↦ ∑ j : Fin n, if X i j then 1 else 0 := by rfl

/-- Evaluation of `rowSum` at a matrix and row index. -/
theorem rowSum_apply {m n : ℕ} (X : Matrix (Fin m) (Fin n) Bool) (i : Fin m) :
    rowSum X i = ∑ j : Fin n, if X i j then 1 else 0 := by rfl

/-- The column sum of column `j` in an `m × n` binary matrix `X`. -/
def colSum {m n : ℕ} (X : Matrix (Fin m) (Fin n) Bool) (j : Fin n) : ℕ :=
  ∑ i : Fin m, if X i j then 1 else 0

/-- Definitional equation for `colSum`. -/
theorem colSum_def {m n : ℕ} :
    (colSum (m := m) (n := n)) = fun X j ↦ ∑ i : Fin m, if X i j then 1 else 0 := by rfl

/-- Evaluation of `colSum` at a matrix and column index. -/
theorem colSum_apply {m n : ℕ} (X : Matrix (Fin m) (Fin n) Bool) (j : Fin n) :
    colSum X j = ∑ i : Fin m, if X i j then 1 else 0 := by rfl

/-- The finite state space `Ω(r, c)` of `m × n` binary matrices with row sums `r` and column
sums `c`. -/
abbrev FixedMarginSpace {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ) : Type :=
  {X : Matrix (Fin m) (Fin n) Bool // (∀ i, rowSum X i = r i) ∧ (∀ j, colSum X j = c j)}

/-- Every matrix in `FixedMarginSpace r c` has row sums equal to `r`. -/
@[simp]
theorem rowSum_val {m n : ℕ} {r : Fin m → ℕ} {c : Fin n → ℕ}
    (X : FixedMarginSpace r c) (i : Fin m) : rowSum X.1 i = r i :=
  X.2.1 i

/-- Every matrix in `FixedMarginSpace r c` has column sums equal to `c`. -/
@[simp]
theorem colSum_val {m n : ℕ} {r : Fin m → ℕ} {c : Fin n → ℕ}
    (X : FixedMarginSpace r c) (j : Fin n) : colSum X.1 j = c j :=
  X.2.2 j

/-- The number of `m × n` binary matrices with fixed margins is at most `2 ^ (m * n)`. -/
theorem card_fixedMarginSpace_le {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ) :
    Fintype.card (FixedMarginSpace r c) ≤ 2 ^ (m * n) := by
  calc
    Fintype.card (FixedMarginSpace r c)
        ≤ Fintype.card (Matrix (Fin m) (Fin n) Bool) := Fintype.card_subtype_le _
    _ = Fintype.card (Fin m × Fin n → Bool) :=
      Fintype.card_congr (Matrix.of.symm.trans (Equiv.curry (Fin m) (Fin n) Bool).symm)
    _ = 2 ^ (m * n) := by
      simp [Fintype.card_prod]

/-! ## Uniform Distribution on a Finite Type -/

/-- The uniform probability distribution on a finite type `S`. -/
noncomputable def uniformDist (S : Type*) [Fintype S] : S → ℝ :=
  fun _ ↦ (Fintype.card S : ℝ)⁻¹

/-- Definitional equation for `uniformDist`. -/
theorem uniformDist_def (S : Type*) [Fintype S] :
    uniformDist S = fun _ ↦ (Fintype.card S : ℝ)⁻¹ := by rfl

/-- Evaluation of `uniformDist` at any state. -/
@[simp]
theorem uniformDist_apply (S : Type*) [Fintype S] (x : S) :
    uniformDist S x = (Fintype.card S : ℝ)⁻¹ := by rfl

/-- Every entry of `uniformDist S` is nonnegative. -/
theorem uniformDist_nonneg (S : Type*) [Fintype S] (x : S) : 0 ≤ uniformDist S x := by
  simp [uniformDist_apply]

/-- Every entry of `uniformDist S` is strictly positive when `S` is nonempty. -/
theorem uniformDist_pos (S : Type*) [Fintype S] [Nonempty S] (x : S) :
    0 < uniformDist S x := by
  rw [uniformDist_apply]
  exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)

/-- The uniform distribution on a nonempty finite type is a probability distribution. -/
theorem isProbDist_uniformDist (S : Type*) [Fintype S] [Nonempty S] :
    IsProbDist (uniformDist S) := by
  rw [isProbDist_iff]
  refine ⟨uniformDist_nonneg S, ?_⟩
  simp only [uniformDist_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact mul_inv_cancel₀ hcard

/-- The minimum value of `uniformDist S` over `S` is `(Fintype.card S : ℝ)⁻¹`. -/
theorem inf'_uniformDist (S : Type*) [Fintype S] [Nonempty S] :
    Finset.univ.inf' Finset.univ_nonempty (uniformDist S) = (Fintype.card S : ℝ)⁻¹ := by
  refine le_antisymm ?_ ?_
  · obtain ⟨x⟩ := ‹Nonempty S›
    exact (Finset.inf'_le (f := uniformDist S) (Finset.mem_univ x)).trans_eq (uniformDist_apply S x)
  · exact Finset.le_inf' _ _ fun x _ ↦ (uniformDist_apply S x).ge

/-! ## Unordered Pairs of Distinct Indices -/

/-- The type of unordered pairs of distinct indices in `Fin k`. -/
abbrev IndexPair (k : ℕ) : Type :=
  {p : Finset (Fin k) // p.card = 2}

/-- The number of unordered pairs in `Fin k` is `k.choose 2`. -/
theorem card_indexPair (k : ℕ) : Fintype.card (IndexPair k) = k.choose 2 := by
  have heq : Fintype.card (IndexPair k) =
      Fintype.card (Finset.powersetCard 2 (Finset.univ : Finset (Fin k))) := by
    refine Fintype.card_congr
      { toFun := fun p ↦ ⟨p.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, p.2⟩⟩
        invFun := fun p ↦ ⟨p.1, (Finset.mem_powersetCard.mp p.2).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [heq, Fintype.card_coe, Finset.card_powersetCard, Finset.card_fin]

/-- There is at least one unordered pair of distinct indices in `Fin k` when `2 ≤ k`. -/
theorem card_indexPair_pos {k : ℕ} (hk : 2 ≤ k) : 0 < Fintype.card (IndexPair k) := by
  rw [card_indexPair]
  exact Nat.choose_pos hk

/-- Construct an `IndexPair k` from two distinct indices `a, b : Fin k`. -/
def mkIndexPair {k : ℕ} {a b : Fin k} (hab : a ≠ b) : IndexPair k :=
  ⟨{a, b}, Finset.card_pair hab⟩

/-- Definitional equation for `mkIndexPair`. -/
theorem mkIndexPair_def {k : ℕ} {a b : Fin k} (hab : a ≠ b) :
    mkIndexPair hab = ⟨{a, b}, Finset.card_pair hab⟩ := by rfl

/-- The underlying finset of `mkIndexPair hab` is `{a, b}`. -/
@[simp]
theorem mkIndexPair_val {k : ℕ} {a b : Fin k} (hab : a ≠ b) :
    (mkIndexPair hab).1 = {a, b} := by rfl

/-- `mkIndexPair` is symmetric in its two arguments. -/
theorem mkIndexPair_comm {k : ℕ} {a b : Fin k} (hab : a ≠ b) :
    mkIndexPair hab = mkIndexPair hab.symm := by
  apply Subtype.ext
  simp [Finset.pair_comm]

/-- Every `IndexPair k` has underlying finset `{a, b}` for some distinct `a, b : Fin k`. -/
theorem exists_eq_pair {k : ℕ} (p : IndexPair k) :
    ∃ a b : Fin k, a ≠ b ∧ p.1 = {a, b} :=
  Finset.card_eq_two.mp p.2

/-- Every `IndexPair k` is of the form `mkIndexPair hab` for some distinct `a, b : Fin k`. -/
theorem exists_eq_mkIndexPair {k : ℕ} (p : IndexPair k) :
    ∃ (a b : Fin k) (hab : a ≠ b), p = mkIndexPair hab := by
  obtain ⟨a, b, hab, hp⟩ := exists_eq_pair p
  exact ⟨a, b, hab, Subtype.ext hp⟩

/-! ## 2×2 Checkerboard Swap Move -/

/-- A `2 × 2` submatrix indexed by `(a, b)` and `(u, v)` is switchable if `a ≠ b`, `u ≠ v`,
and its entries form one of the two `2 × 2` permutation matrices. -/
def IsSwitchable {m n : ℕ} (X : Matrix (Fin m) (Fin n) Bool)
    (a b : Fin m) (u v : Fin n) : Prop :=
  a ≠ b ∧ u ≠ v ∧
    ((X a u = true ∧ X a v = false ∧ X b u = false ∧ X b v = true) ∨
      (X a u = false ∧ X a v = true ∧ X b u = true ∧ X b v = false))

/-- Definitional equation for `IsSwitchable`. -/
theorem isSwitchable_def {m n : ℕ} (X : Matrix (Fin m) (Fin n) Bool)
    (a b : Fin m) (u v : Fin n) :
    IsSwitchable X a b u v =
      (a ≠ b ∧ u ≠ v ∧
        ((X a u = true ∧ X a v = false ∧ X b u = false ∧ X b v = true) ∨
          (X a u = false ∧ X a v = true ∧ X b u = true ∧ X b v = false))) := by rfl

/-- Characterization of `IsSwitchable`. -/
theorem isSwitchable_iff {m n : ℕ} (X : Matrix (Fin m) (Fin n) Bool)
    (a b : Fin m) (u v : Fin n) :
    IsSwitchable X a b u v ↔
      a ≠ b ∧ u ≠ v ∧
        ((X a u = true ∧ X a v = false ∧ X b u = false ∧ X b v = true) ∨
          (X a u = false ∧ X a v = true ∧ X b u = true ∧ X b v = false)) := Iff.rfl

/-- Decidability of `IsSwitchable`. -/
instance instDecidableIsSwitchable {m n : ℕ} (X : Matrix (Fin m) (Fin n) Bool)
    (a b : Fin m) (u v : Fin n) : Decidable (IsSwitchable X a b u v) :=
  decidable_of_iff _ (isSwitchable_iff X a b u v).symm

/-- `IsSwitchable` is symmetric in the row indices `(a, b)`. -/
theorem isSwitchable_symm_row {m n : ℕ} (X : Matrix (Fin m) (Fin n) Bool)
    (a b : Fin m) (u v : Fin n) :
    IsSwitchable X a b u v ↔ IsSwitchable X b a u v := by
  simp only [isSwitchable_iff]
  tauto

/-- `IsSwitchable` is symmetric in the column indices `(u, v)`. -/
theorem isSwitchable_symm_col {m n : ℕ} (X : Matrix (Fin m) (Fin n) Bool)
    (a b : Fin m) (u v : Fin n) :
    IsSwitchable X a b u v ↔ IsSwitchable X a b v u := by
  simp only [isSwitchable_iff]
  tauto

/-- Apply a `2 × 2` checkerboard swap on rows `{a, b}` and columns `{u, v}` if switchable,
and leave `X` unchanged otherwise. -/
def swapBlockMatrix {m n : ℕ} (X : Matrix (Fin m) (Fin n) Bool)
    (a b : Fin m) (u v : Fin n) : Matrix (Fin m) (Fin n) Bool :=
  Matrix.of fun i j ↦
    if IsSwitchable X a b u v ∧ (i = a ∨ i = b) ∧ (j = u ∨ j = v) then !X i j else X i j

/-- Definitional equation for `swapBlockMatrix`. -/
theorem swapBlockMatrix_def {m n : ℕ} (X : Matrix (Fin m) (Fin n) Bool)
    (a b : Fin m) (u v : Fin n) :
    swapBlockMatrix X a b u v =
      Matrix.of fun i j ↦
        if IsSwitchable X a b u v ∧ (i = a ∨ i = b) ∧ (j = u ∨ j = v) then !X i j else X i j := by
  rfl

/-- Entrywise evaluation of `swapBlockMatrix`. -/
theorem swapBlockMatrix_apply {m n : ℕ} (X : Matrix (Fin m) (Fin n) Bool)
    (a b : Fin m) (u v : Fin n) (i : Fin m) (j : Fin n) :
    swapBlockMatrix X a b u v i j =
      if IsSwitchable X a b u v ∧ (i = a ∨ i = b) ∧ (j = u ∨ j = v) then !X i j else X i j := by
  rfl

/-- `swapBlockMatrix` leaves entries outside `{a, b} × {u, v}` unchanged. -/
theorem swapBlockMatrix_eq_of_not_mem {m n : ℕ} (X : Matrix (Fin m) (Fin n) Bool)
    (a b : Fin m) (u v : Fin n) {i : Fin m} {j : Fin n}
    (h : i ∉ ({a, b} : Finset (Fin m)) ∨ j ∉ ({u, v} : Finset (Fin n))) :
    swapBlockMatrix X a b u v i j = X i j := by
  rw [swapBlockMatrix_apply]
  have hnot : ¬ (IsSwitchable X a b u v ∧ (i = a ∨ i = b) ∧ (j = u ∨ j = v)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    tauto
  simp [hnot]

/-- `swapBlockMatrix` is unchanged when the submatrix is not switchable. -/
theorem swapBlockMatrix_of_not_isSwitchable {m n : ℕ} (X : Matrix (Fin m) (Fin n) Bool)
    {a b : Fin m} {u v : Fin n} (h : ¬IsSwitchable X a b u v) :
    swapBlockMatrix X a b u v = X := by
  ext i j
  rw [swapBlockMatrix_apply]
  simp [h]

/-- `swapBlockMatrix` is symmetric in the row indices `(a, b)`. -/
theorem swapBlockMatrix_symm_row {m n : ℕ} (X : Matrix (Fin m) (Fin n) Bool)
    (a b : Fin m) (u v : Fin n) :
    swapBlockMatrix X a b u v = swapBlockMatrix X b a u v := by
  ext i j
  simp only [swapBlockMatrix_apply, isSwitchable_symm_row X a b u v, or_comm]

/-- `swapBlockMatrix` is symmetric in the column indices `(u, v)`. -/
theorem swapBlockMatrix_symm_col {m n : ℕ} (X : Matrix (Fin m) (Fin n) Bool)
    (a b : Fin m) (u v : Fin n) :
    swapBlockMatrix X a b u v = swapBlockMatrix X a b v u := by
  ext i j
  simp only [swapBlockMatrix_apply, isSwitchable_symm_col X a b u v]
  congr 1
  exact propext (by tauto)

/-- Switchability on `(a, b, u, v)` is preserved by `swapBlockMatrix`. -/
theorem isSwitchable_swapBlockMatrix_iff {m n : ℕ} (X : Matrix (Fin m) (Fin n) Bool)
    (a b : Fin m) (u v : Fin n) :
    IsSwitchable (swapBlockMatrix X a b u v) a b u v ↔ IsSwitchable X a b u v := by
  by_cases h : IsSwitchable X a b u v
  · constructor
    · intro _; exact h
    · intro _
      rcases (isSwitchable_iff X a b u v).mp h with ⟨hab, huv, hcases⟩
      rw [isSwitchable_iff]
      refine ⟨hab, huv, ?_⟩
      rcases hcases with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
      · right
        simp [swapBlockMatrix_apply, h, h1, h2, h3, h4]
      · left
        simp [swapBlockMatrix_apply, h, h1, h2, h3, h4]
  · rw [swapBlockMatrix_of_not_isSwitchable X h]

/-- Applying `swapBlockMatrix` twice on the same rows and columns restores `X`. -/
@[simp]
theorem swapBlockMatrix_involutive {m n : ℕ} (X : Matrix (Fin m) (Fin n) Bool)
    (a b : Fin m) (u v : Fin n) :
    swapBlockMatrix (swapBlockMatrix X a b u v) a b u v = X := by
  ext i j
  by_cases h : IsSwitchable X a b u v
  · have h' : IsSwitchable (swapBlockMatrix X a b u v) a b u v :=
      (isSwitchable_swapBlockMatrix_iff X a b u v).mpr h
    rw [swapBlockMatrix_apply, swapBlockMatrix_apply]
    by_cases hij : (i = a ∨ i = b) ∧ (j = u ∨ j = v)
    · simp [h, h', hij]
    · simp [h, h', hij]
  · rw [swapBlockMatrix_of_not_isSwitchable X h, swapBlockMatrix_of_not_isSwitchable X h]

/-- `swapBlockMatrix` preserves all row sums. -/
@[simp]
theorem rowSum_swapBlockMatrix {m n : ℕ} (X : Matrix (Fin m) (Fin n) Bool)
    (a b : Fin m) (u v : Fin n) (i : Fin m) :
    rowSum (swapBlockMatrix X a b u v) i = rowSum X i := by
  by_cases h : IsSwitchable X a b u v
  · rcases (isSwitchable_iff X a b u v).mp h with ⟨hab, huv, hcases⟩
    by_cases hi : i = a ∨ i = b
    · have hsum_split :
          ∀ Y : Matrix (Fin m) (Fin n) Bool,
            rowSum Y i =
              (if Y i u then 1 else 0) + (if Y i v then 1 else 0) +
                ∑ j ∈ (Finset.univ.erase u).erase v, if Y i j then 1 else 0 := by
        intro Y
        rw [rowSum_apply]
        have hv_mem : v ∈ Finset.univ.erase u :=
          Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
          ← Finset.add_sum_erase _ _ hv_mem]
        omega
      rw [hsum_split (swapBlockMatrix X a b u v), hsum_split X]
      have hrest :
          ∑ j ∈ (Finset.univ.erase u).erase v,
              (if swapBlockMatrix X a b u v i j then 1 else 0) =
            ∑ j ∈ (Finset.univ.erase u).erase v, (if X i j then 1 else 0) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjv : j ≠ v := (Finset.mem_erase.mp hj).1
        have hju : j ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        rw [swapBlockMatrix_eq_of_not_mem X a b u v (Or.inr (by simp [hju, hjv]))]
      rw [hrest]
      rcases hi with rfl | rfl <;> rcases hcases with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;>
        simp [swapBlockMatrix_apply, h, h1, h2, h3, h4]
    · rw [rowSum_apply, rowSum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [swapBlockMatrix_eq_of_not_mem X a b u v (Or.inl (by simp [hi]))]
  · rw [swapBlockMatrix_of_not_isSwitchable X h]

/-- `swapBlockMatrix` preserves all column sums. -/
@[simp]
theorem colSum_swapBlockMatrix {m n : ℕ} (X : Matrix (Fin m) (Fin n) Bool)
    (a b : Fin m) (u v : Fin n) (j : Fin n) :
    colSum (swapBlockMatrix X a b u v) j = colSum X j := by
  by_cases h : IsSwitchable X a b u v
  · rcases (isSwitchable_iff X a b u v).mp h with ⟨hab, huv, hcases⟩
    by_cases hj : j = u ∨ j = v
    · have hsum_split :
          ∀ Y : Matrix (Fin m) (Fin n) Bool,
            colSum Y j =
              (if Y a j then 1 else 0) + (if Y b j then 1 else 0) +
                ∑ i ∈ (Finset.univ.erase a).erase b, if Y i j then 1 else 0 := by
        intro Y
        rw [colSum_apply]
        have hb_mem : b ∈ Finset.univ.erase a :=
          Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
          ← Finset.add_sum_erase _ _ hb_mem]
        omega
      rw [hsum_split (swapBlockMatrix X a b u v), hsum_split X]
      have hrest :
          ∑ i ∈ (Finset.univ.erase a).erase b,
              (if swapBlockMatrix X a b u v i j then 1 else 0) =
            ∑ i ∈ (Finset.univ.erase a).erase b, (if X i j then 1 else 0) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hib : i ≠ b := (Finset.mem_erase.mp hi).1
        have hia : i ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        rw [swapBlockMatrix_eq_of_not_mem X a b u v (Or.inl (by simp [hia, hib]))]
      rw [hrest]
      rcases hj with rfl | rfl <;> rcases hcases with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;>
        simp [swapBlockMatrix_apply, h, h1, h2, h3, h4]
    · rw [colSum_apply, colSum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [swapBlockMatrix_eq_of_not_mem X a b u v (Or.inr (by simp [hj]))]
  · rw [swapBlockMatrix_of_not_isSwitchable X h]

/-- Coordinate-free switchability predicate on unordered row and column pairs `(θ, φ)`:
the `2 × 2` submatrix `X|_{θ × φ}` has every row sum and column sum equal to `1`. -/
def IsSwitchableOnPairs {m n : ℕ} (X : Matrix (Fin m) (Fin n) Bool)
    (θ : IndexPair m) (φ : IndexPair n) : Prop :=
  (∀ i ∈ θ.1, (∑ j ∈ φ.1, if X i j then 1 else 0) = 1) ∧
    (∀ j ∈ φ.1, (∑ i ∈ θ.1, if X i j then 1 else 0) = 1)

/-- Definitional equation for `IsSwitchableOnPairs`. -/
theorem isSwitchableOnPairs_def {m n : ℕ} (X : Matrix (Fin m) (Fin n) Bool)
    (θ : IndexPair m) (φ : IndexPair n) :
    IsSwitchableOnPairs X θ φ =
      ((∀ i ∈ θ.1, (∑ j ∈ φ.1, if X i j then 1 else 0) = 1) ∧
        (∀ j ∈ φ.1, (∑ i ∈ θ.1, if X i j then 1 else 0) = 1)) := by rfl

/-- Characterization of `IsSwitchableOnPairs`. -/
theorem isSwitchableOnPairs_iff {m n : ℕ} (X : Matrix (Fin m) (Fin n) Bool)
    (θ : IndexPair m) (φ : IndexPair n) :
    IsSwitchableOnPairs X θ φ ↔
      (∀ i ∈ θ.1, (∑ j ∈ φ.1, if X i j then 1 else 0) = 1) ∧
        (∀ j ∈ φ.1, (∑ i ∈ θ.1, if X i j then 1 else 0) = 1) := Iff.rfl

/-- Decidability of `IsSwitchableOnPairs`. -/
instance instDecidableIsSwitchableOnPairs {m n : ℕ} (X : Matrix (Fin m) (Fin n) Bool)
    (θ : IndexPair m) (φ : IndexPair n) : Decidable (IsSwitchableOnPairs X θ φ) :=
  decidable_of_iff _ (isSwitchableOnPairs_iff X θ φ).symm

/-- `IsSwitchableOnPairs` agrees with `IsSwitchable` on explicit pairs `{a, b}` and `{u, v}`. -/
theorem isSwitchableOnPairs_mkIndexPair_iff {m n : ℕ} (X : Matrix (Fin m) (Fin n) Bool)
    {a b : Fin m} (hab : a ≠ b) {u v : Fin n} (huv : u ≠ v) :
    IsSwitchableOnPairs X (mkIndexPair hab) (mkIndexPair huv) ↔ IsSwitchable X a b u v := by
  rw [isSwitchableOnPairs_iff, isSwitchable_iff]
  simp only [mkIndexPair_val, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
    forall_eq, Finset.sum_pair huv, Finset.sum_pair hab, hab, huv, ne_eq, not_false_eq_true,
    true_and]
  cases X a u <;> cases X a v <;> cases X b u <;> cases X b v <;> decide

/-- Coordinate-free `2 × 2` swap on unordered row and column pairs `(θ, φ)`. -/
def swapOnPairs {m n : ℕ} (X : Matrix (Fin m) (Fin n) Bool)
    (θ : IndexPair m) (φ : IndexPair n) : Matrix (Fin m) (Fin n) Bool :=
  Matrix.of fun i j ↦
    if IsSwitchableOnPairs X θ φ ∧ i ∈ θ.1 ∧ j ∈ φ.1 then !X i j else X i j

/-- Definitional equation for `swapOnPairs`. -/
theorem swapOnPairs_def {m n : ℕ} (X : Matrix (Fin m) (Fin n) Bool)
    (θ : IndexPair m) (φ : IndexPair n) :
    swapOnPairs X θ φ =
      Matrix.of fun i j ↦
        if IsSwitchableOnPairs X θ φ ∧ i ∈ θ.1 ∧ j ∈ φ.1 then !X i j else X i j := by rfl

/-- Entrywise evaluation of `swapOnPairs`. -/
theorem swapOnPairs_apply {m n : ℕ} (X : Matrix (Fin m) (Fin n) Bool)
    (θ : IndexPair m) (φ : IndexPair n) (i : Fin m) (j : Fin n) :
    swapOnPairs X θ φ i j =
      if IsSwitchableOnPairs X θ φ ∧ i ∈ θ.1 ∧ j ∈ φ.1 then !X i j else X i j := by rfl

/-- `swapOnPairs` agrees with `swapBlockMatrix` on explicit pairs `{a, b}` and `{u, v}`. -/
theorem swapOnPairs_mkIndexPair {m n : ℕ} (X : Matrix (Fin m) (Fin n) Bool)
    {a b : Fin m} (hab : a ≠ b) {u v : Fin n} (huv : u ≠ v) :
    swapOnPairs X (mkIndexPair hab) (mkIndexPair huv) = swapBlockMatrix X a b u v := by
  ext i j
  simp only [swapOnPairs_apply, swapBlockMatrix_apply,
    isSwitchableOnPairs_mkIndexPair_iff X hab huv, mkIndexPair_val, Finset.mem_insert,
    Finset.mem_singleton]

/-- `swapOnPairs` leaves entries outside `θ × φ` unchanged. -/
theorem swapOnPairs_eq_of_not_mem {m n : ℕ} (X : Matrix (Fin m) (Fin n) Bool)
    (θ : IndexPair m) (φ : IndexPair n) {i : Fin m} {j : Fin n}
    (h : i ∉ θ.1 ∨ j ∉ φ.1) : swapOnPairs X θ φ i j = X i j := by
  rw [swapOnPairs_apply]
  rcases h with h | h <;> simp [h]

/-- Applying `swapOnPairs` twice on the same pairs restores `X`. -/
@[simp]
theorem swapOnPairs_involutive {m n : ℕ} (X : Matrix (Fin m) (Fin n) Bool)
    (θ : IndexPair m) (φ : IndexPair n) :
    swapOnPairs (swapOnPairs X θ φ) θ φ = X := by
  obtain ⟨a, b, hab, rfl⟩ := exists_eq_mkIndexPair θ
  obtain ⟨u, v, huv, rfl⟩ := exists_eq_mkIndexPair φ
  simp [swapOnPairs_mkIndexPair]

/-- `swapOnPairs` preserves all row sums. -/
@[simp]
theorem rowSum_swapOnPairs {m n : ℕ} (X : Matrix (Fin m) (Fin n) Bool)
    (θ : IndexPair m) (φ : IndexPair n) (i : Fin m) :
    rowSum (swapOnPairs X θ φ) i = rowSum X i := by
  obtain ⟨a, b, hab, rfl⟩ := exists_eq_mkIndexPair θ
  obtain ⟨u, v, huv, rfl⟩ := exists_eq_mkIndexPair φ
  simp [swapOnPairs_mkIndexPair]

/-- `swapOnPairs` preserves all column sums. -/
@[simp]
theorem colSum_swapOnPairs {m n : ℕ} (X : Matrix (Fin m) (Fin n) Bool)
    (θ : IndexPair m) (φ : IndexPair n) (j : Fin n) :
    colSum (swapOnPairs X θ φ) j = colSum X j := by
  obtain ⟨a, b, hab, rfl⟩ := exists_eq_mkIndexPair θ
  obtain ⟨u, v, huv, rfl⟩ := exists_eq_mkIndexPair φ
  simp [swapOnPairs_mkIndexPair]

/-- The `2 × 2` checkerboard swap move lifted to `FixedMarginSpace r c`. -/
def swapMove {m n : ℕ} {r : Fin m → ℕ} {c : Fin n → ℕ}
    (θ : IndexPair m) (φ : IndexPair n) (X : FixedMarginSpace r c) :
    FixedMarginSpace r c :=
  ⟨swapOnPairs X.1 θ φ,
    fun i ↦ by rw [rowSum_swapOnPairs, X.2.1],
    fun j ↦ by rw [colSum_swapOnPairs, X.2.2]⟩

/-- Definitional equation for `swapMove`. -/
theorem swapMove_def {m n : ℕ} {r : Fin m → ℕ} {c : Fin n → ℕ}
    (θ : IndexPair m) (φ : IndexPair n) (X : FixedMarginSpace r c) :
    swapMove θ φ X =
      ⟨swapOnPairs X.1 θ φ,
        fun i ↦ by rw [rowSum_swapOnPairs, X.2.1],
        fun j ↦ by rw [colSum_swapOnPairs, X.2.2]⟩ := by rfl

/-- The underlying matrix of `swapMove θ φ X` is `swapOnPairs X.1 θ φ`. -/
@[simp]
theorem swapMove_val {m n : ℕ} {r : Fin m → ℕ} {c : Fin n → ℕ}
    (θ : IndexPair m) (φ : IndexPair n) (X : FixedMarginSpace r c) :
    (swapMove θ φ X).1 = swapOnPairs X.1 θ φ := by rfl

/-- `swapMove θ φ` is an involution on `FixedMarginSpace r c`. -/
@[simp]
theorem swapMove_involutive {m n : ℕ} {r : Fin m → ℕ} {c : Fin n → ℕ}
    (θ : IndexPair m) (φ : IndexPair n) (X : FixedMarginSpace r c) :
    swapMove θ φ (swapMove θ φ X) = X := by
  apply Subtype.ext
  simp

/-- Because `swapMove θ φ` is involutive, `swapMove θ φ X = Y` iff `swapMove θ φ Y = X`. -/
theorem swapMove_eq_iff {m n : ℕ} {r : Fin m → ℕ} {c : Fin n → ℕ}
    (θ : IndexPair m) (φ : IndexPair n) (X Y : FixedMarginSpace r c) :
    swapMove θ φ X = Y ↔ swapMove θ φ Y = X := by
  constructor <;> rintro rfl <;> exact swapMove_involutive θ φ _

/-! ## Non-Lazy and Lazy Swap Transition Matrices -/

/-- Transition matrix of the non-lazy swap chain on `FixedMarginSpace r c`. -/
noncomputable def nonLazySwapMatrix {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ) :
    Matrix (FixedMarginSpace r c) (FixedMarginSpace r c) ℝ :=
  Matrix.of fun X Y ↦
    ((m.choose 2 : ℝ) * (n.choose 2 : ℝ))⁻¹ *
      ∑ θ : IndexPair m, ∑ φ : IndexPair n, if swapMove θ φ X = Y then (1 : ℝ) else 0

/-- Definitional equation for `nonLazySwapMatrix`. -/
theorem nonLazySwapMatrix_def {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ) :
    nonLazySwapMatrix r c =
      Matrix.of fun X Y ↦
        ((m.choose 2 : ℝ) * (n.choose 2 : ℝ))⁻¹ *
          ∑ θ : IndexPair m, ∑ φ : IndexPair n, if swapMove θ φ X = Y then (1 : ℝ) else 0 := by
  rfl

/-- Entrywise evaluation of `nonLazySwapMatrix`. -/
theorem nonLazySwapMatrix_apply {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ)
    (X Y : FixedMarginSpace r c) :
    nonLazySwapMatrix r c X Y =
      ((m.choose 2 : ℝ) * (n.choose 2 : ℝ))⁻¹ *
        ∑ θ : IndexPair m, ∑ φ : IndexPair n, if swapMove θ φ X = Y then (1 : ℝ) else 0 := by
  rfl

/-- Transition matrix `P_sw` of the lazy swap chain on `FixedMarginSpace r c`. -/
noncomputable def lazySwapMatrix {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ) :
    Matrix (FixedMarginSpace r c) (FixedMarginSpace r c) ℝ :=
  (nonLazySwapMatrix r c).lazyChain

/-- Definitional equation for `lazySwapMatrix`. -/
theorem lazySwapMatrix_def {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ) :
    lazySwapMatrix r c = (nonLazySwapMatrix r c).lazyChain := by rfl

/-- Entrywise evaluation of `lazySwapMatrix`. -/
theorem lazySwapMatrix_apply {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ)
    (X Y : FixedMarginSpace r c) :
    lazySwapMatrix r c X Y =
      (1 / 2 : ℝ) * ((if X = Y then 1 else 0) + nonLazySwapMatrix r c X Y) :=
  Matrix.lazyChain_apply (nonLazySwapMatrix r c) X Y

/-- Every entry of `nonLazySwapMatrix` is nonnegative. -/
theorem nonLazySwapMatrix_nonneg {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ)
    (X Y : FixedMarginSpace r c) : 0 ≤ nonLazySwapMatrix r c X Y := by
  rw [nonLazySwapMatrix_apply]
  refine mul_nonneg ?_ ?_
  · positivity
  · exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num

/-- `nonLazySwapMatrix` is a stochastic matrix whenever `2 ≤ m` and `2 ≤ n`. -/
theorem isStochasticMatrix_nonLazySwapMatrix {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ)
    (hm : 2 ≤ m) (hn : 2 ≤ n) :
    IsStochasticMatrix (nonLazySwapMatrix r c) := by
  rw [isStochasticMatrix_iff]
  refine ⟨nonLazySwapMatrix_nonneg r c, fun X ↦ ?_⟩
  simp only [nonLazySwapMatrix_apply, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner :
      ∑ θ : IndexPair m, ∑ Y : FixedMarginSpace r c, ∑ φ : IndexPair n,
          (if swapMove θ φ X = Y then (1 : ℝ) else 0) =
        (m.choose 2 : ℝ) * (n.choose 2 : ℝ) := by
    trans ∑ θ : IndexPair m, ∑ φ : IndexPair n,
        ∑ Y : FixedMarginSpace r c, (if swapMove θ φ X = Y then (1 : ℝ) else 0)
    · refine Finset.sum_congr rfl fun θ _ ↦ Finset.sum_comm
    · simp
  rw [hinner]
  have hmpos : (0 : ℝ) < (m.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hm)
  have hnpos : (0 : ℝ) < (n.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hn)
  exact inv_mul_cancel₀ (mul_ne_zero hmpos.ne' hnpos.ne')

/-- `lazySwapMatrix` is a stochastic matrix whenever `2 ≤ m` and `2 ≤ n`. -/
theorem isStochasticMatrix_lazySwapMatrix {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ)
    (hm : 2 ≤ m) (hn : 2 ≤ n) :
    IsStochasticMatrix (lazySwapMatrix r c) :=
  Matrix.isStochasticMatrix_lazyChain (isStochasticMatrix_nonLazySwapMatrix r c hm hn)

/-- `nonLazySwapMatrix` is symmetric. -/
theorem nonLazySwapMatrix_symm {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ)
    (X Y : FixedMarginSpace r c) :
    nonLazySwapMatrix r c X Y = nonLazySwapMatrix r c Y X := by
  simp only [nonLazySwapMatrix_apply, swapMove_eq_iff]

/-- `nonLazySwapMatrix` is reversible with respect to the uniform distribution. -/
theorem isReversibleMeasure_nonLazySwapMatrix {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ) :
    IsReversibleMeasure (nonLazySwapMatrix r c) (uniformDist (FixedMarginSpace r c)) := by
  rw [isReversibleMeasure_iff]
  intro X Y
  simp only [uniformDist_apply, nonLazySwapMatrix_symm r c X Y]

/-- `lazySwapMatrix` is reversible with respect to the uniform distribution. -/
theorem isReversibleMeasure_lazySwapMatrix {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ) :
    IsReversibleMeasure (lazySwapMatrix r c) (uniformDist (FixedMarginSpace r c)) :=
  Matrix.isReversibleMeasure_lazyChain (isReversibleMeasure_nonLazySwapMatrix r c)

/-- Every diagonal entry of `lazySwapMatrix` is at least `1 / 2`. -/
theorem half_le_lazySwapMatrix_diag {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ)
    (X : FixedMarginSpace r c) :
    (1 / 2 : ℝ) ≤ lazySwapMatrix r c X X := by
  simp only [lazySwapMatrix_apply, ↓reduceIte]
  linarith [nonLazySwapMatrix_nonneg r c X X]

/-- The absolute spectral gap of `lazySwapMatrix` equals its spectral gap. -/
theorem absSpectralGap_lazySwapMatrix_eq_spectralGap {m n : ℕ}
    (r : Fin m → ℕ) (c : Fin n → ℕ) [Nonempty (FixedMarginSpace r c)]
    (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (lazySwapMatrix r c).absSpectralGap = (lazySwapMatrix r c).spectralGap :=
  Matrix.absSpectralGap_eq_spectralGap_of_half_le_diag
    (isStochasticMatrix_lazySwapMatrix r c hm hn)
    (isReversibleMeasure_lazySwapMatrix r c)
    (isProbDist_uniformDist (FixedMarginSpace r c))
    (uniformDist_pos (FixedMarginSpace r c))
    (half_le_lazySwapMatrix_diag r c)

/-! ## Two-Row Conditional Expectation and Heat-Bath Matrix -/

/-- The restriction of a matrix `X ∈ Ω(r, c)` to all rows outside a finset `S`. -/
def outsideRows {m n : ℕ} {r : Fin m → ℕ} {c : Fin n → ℕ}
    (S : Finset (Fin m)) (X : FixedMarginSpace r c) :
    {i : Fin m // i ∉ S} → Fin n → Bool :=
  fun i j ↦ X.1 i.1 j

/-- Definitional equation for `outsideRows`. -/
theorem outsideRows_def {m n : ℕ} {r : Fin m → ℕ} {c : Fin n → ℕ} (S : Finset (Fin m)) :
    (outsideRows (r := r) (c := c) S) = fun X i j ↦ X.1 i.1 j := by rfl

/-- Evaluation of `outsideRows` at a matrix, row outside `S`, and column. -/
@[simp]
theorem outsideRows_apply {m n : ℕ} {r : Fin m → ℕ} {c : Fin n → ℕ}
    (S : Finset (Fin m)) (X : FixedMarginSpace r c) (i : {i : Fin m // i ∉ S}) (j : Fin n) :
    outsideRows S X i j = X.1 i.1 j := by rfl

/-- A swap move on row pair `θ` leaves all rows outside `θ` unchanged. -/
@[simp]
theorem outsideRows_swapMove {m n : ℕ} {r : Fin m → ℕ} {c : Fin n → ℕ}
    (θ : IndexPair m) (φ : IndexPair n) (X : FixedMarginSpace r c) :
    outsideRows θ.1 (swapMove θ φ X) = outsideRows θ.1 X := by
  funext i j
  simp only [outsideRows_apply, swapMove_val]
  exact swapOnPairs_eq_of_not_mem X.1 θ φ (Or.inl i.2)

/-- The conditional expectation transition matrix `E_θ` resampling the two rows in `θ`
uniformly given all rows outside `θ`. -/
noncomputable def rowPairProj {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ) (θ : IndexPair m) :
    Matrix (FixedMarginSpace r c) (FixedMarginSpace r c) ℝ :=
  ProbabilityTheory.gibbsKernel (uniformDist (FixedMarginSpace r c)) (outsideRows θ.1)

/-- Definitional equation for `rowPairProj`. -/
theorem rowPairProj_def {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ) (θ : IndexPair m) :
    rowPairProj r c θ =
      ProbabilityTheory.gibbsKernel (uniformDist (FixedMarginSpace r c)) (outsideRows θ.1) := by
  rfl

/-- Entrywise evaluation of `rowPairProj`. -/
theorem rowPairProj_apply {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ)
    (θ : IndexPair m) (X Y : FixedMarginSpace r c) :
    rowPairProj r c θ X Y =
      if outsideRows θ.1 Y = outsideRows θ.1 X then
        uniformDist (FixedMarginSpace r c) Y /
          blockMass (uniformDist (FixedMarginSpace r c)) (outsideRows θ.1) (outsideRows θ.1 X)
      else 0 :=
  ProbabilityTheory.gibbsKernel_apply (uniformDist (FixedMarginSpace r c)) (outsideRows θ.1) X Y

/-- Transition matrix `P_H` of the two-row heat-bath chain on `FixedMarginSpace r c`. -/
noncomputable def heatBathMatrix {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ) :
    Matrix (FixedMarginSpace r c) (FixedMarginSpace r c) ℝ :=
  ((m.choose 2 : ℝ)⁻¹) • ∑ θ : IndexPair m, rowPairProj r c θ

/-- Definitional equation for `heatBathMatrix`. -/
theorem heatBathMatrix_def {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ) :
    heatBathMatrix r c = ((m.choose 2 : ℝ)⁻¹) • ∑ θ : IndexPair m, rowPairProj r c θ := by rfl

/-- Entrywise evaluation of `heatBathMatrix`. -/
theorem heatBathMatrix_apply {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ)
    (X Y : FixedMarginSpace r c) :
    heatBathMatrix r c X Y =
      (m.choose 2 : ℝ)⁻¹ * ∑ θ : IndexPair m, rowPairProj r c θ X Y := by
  simp [heatBathMatrix_def, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]

/-- Each two-row conditional expectation `rowPairProj r c θ` is a stochastic matrix. -/
theorem isStochasticMatrix_rowPairProj {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ)
    [Nonempty (FixedMarginSpace r c)] (θ : IndexPair m) :
    IsStochasticMatrix (rowPairProj r c θ) :=
  ProbabilityTheory.isStochasticMatrix_gibbsKernel
    (uniformDist_pos (FixedMarginSpace r c)) (outsideRows θ.1)

/-- Each two-row conditional expectation `rowPairProj r c θ` is reversible with respect to
the uniform distribution. -/
theorem isReversibleMeasure_rowPairProj {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ)
    (θ : IndexPair m) :
    IsReversibleMeasure (rowPairProj r c θ) (uniformDist (FixedMarginSpace r c)) :=
  ProbabilityTheory.isReversibleMeasure_gibbsKernel
    (uniformDist (FixedMarginSpace r c)) (outsideRows θ.1)

/-- Each two-row conditional expectation `rowPairProj r c θ` is idempotent. -/
theorem rowPairProj_mul_self {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ)
    [Nonempty (FixedMarginSpace r c)] (θ : IndexPair m) :
    rowPairProj r c θ * rowPairProj r c θ = rowPairProj r c θ :=
  ProbabilityTheory.gibbsKernel_mul_self
    (uniformDist_pos (FixedMarginSpace r c)) (outsideRows θ.1)

/-- Each `rowPairProj r c θ` is self-adjoint in `L^2(π)`. -/
theorem l2Inner_rowPairProj_mulVec {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ)
    (θ : IndexPair m) (f g : FixedMarginSpace r c → ℝ) :
    l2Inner (uniformDist (FixedMarginSpace r c)) (rowPairProj r c θ *ᵥ f) g =
      l2Inner (uniformDist (FixedMarginSpace r c)) f (rowPairProj r c θ *ᵥ g) :=
  ProbabilityTheory.l2Inner_gibbsKernel_mulVec
    (uniformDist (FixedMarginSpace r c)) (outsideRows θ.1) f g

/-- Each `rowPairProj r c θ` is positive semidefinite in `L^2(π)`. -/
theorem l2Inner_rowPairProj_nonneg {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ)
    [Nonempty (FixedMarginSpace r c)] (θ : IndexPair m) (f : FixedMarginSpace r c → ℝ) :
    0 ≤ l2Inner (uniformDist (FixedMarginSpace r c)) f (rowPairProj r c θ *ᵥ f) := by
  have hEq :
      l2Inner (uniformDist (FixedMarginSpace r c)) f (rowPairProj r c θ *ᵥ f) =
        l2Inner (uniformDist (FixedMarginSpace r c))
          (rowPairProj r c θ *ᵥ f) (rowPairProj r c θ *ᵥ f) := by
    calc
      l2Inner (uniformDist (FixedMarginSpace r c)) f (rowPairProj r c θ *ᵥ f)
          = l2Inner (uniformDist (FixedMarginSpace r c)) f
              ((rowPairProj r c θ * rowPairProj r c θ) *ᵥ f) := by
            rw [rowPairProj_mul_self]
      _ = l2Inner (uniformDist (FixedMarginSpace r c)) f
              (rowPairProj r c θ *ᵥ (rowPairProj r c θ *ᵥ f)) := by
            rw [Matrix.mulVec_mulVec]
      _ = l2Inner (uniformDist (FixedMarginSpace r c))
              (rowPairProj r c θ *ᵥ f) (rowPairProj r c θ *ᵥ f) := by
            rw [← l2Inner_rowPairProj_mulVec]
  rw [hEq]
  exact l2Inner_self_nonneg (uniformDist_nonneg (FixedMarginSpace r c)) _

/-- `heatBathMatrix` is a stochastic matrix whenever `2 ≤ m` and `Ω(r, c)` is nonempty. -/
theorem isStochasticMatrix_heatBathMatrix {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ)
    [Nonempty (FixedMarginSpace r c)] (hm : 2 ≤ m) :
    IsStochasticMatrix (heatBathMatrix r c) := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun X Y ↦ ?_, fun X ↦ ?_⟩
  · rw [heatBathMatrix_apply]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun θ _ ↦ ?_)
    exact (isStochasticMatrix_iff _).mp (isStochasticMatrix_rowPairProj r c θ) |>.1 X Y
  · simp only [heatBathMatrix_apply, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hsum :
        ∑ θ : IndexPair m, ∑ Y : FixedMarginSpace r c, rowPairProj r c θ X Y =
          (m.choose 2 : ℝ) := by
      have h1 : ∀ θ : IndexPair m, ∑ Y : FixedMarginSpace r c, rowPairProj r c θ X Y = 1 :=
        fun θ ↦ ((isStochasticMatrix_iff _).mp (isStochasticMatrix_rowPairProj r c θ)).2 X
      simp [h1]
    rw [hsum]
    have hmpos : (0 : ℝ) < (m.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hm)
    exact inv_mul_cancel₀ hmpos.ne'

/-- `heatBathMatrix` is reversible with respect to the uniform distribution. -/
theorem isReversibleMeasure_heatBathMatrix {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ) :
    IsReversibleMeasure (heatBathMatrix r c) (uniformDist (FixedMarginSpace r c)) := by
  rw [isReversibleMeasure_iff]
  intro X Y
  simp only [heatBathMatrix_apply]
  have hsum :
      ∑ θ : IndexPair m,
          uniformDist (FixedMarginSpace r c) X * rowPairProj r c θ X Y =
        ∑ θ : IndexPair m,
          uniformDist (FixedMarginSpace r c) Y * rowPairProj r c θ Y X := by
    refine Finset.sum_congr rfl fun θ _ ↦ ?_
    exact (isReversibleMeasure_iff _ _).mp (isReversibleMeasure_rowPairProj r c θ) X Y
  calc
    uniformDist (FixedMarginSpace r c) X *
        ((m.choose 2 : ℝ)⁻¹ * ∑ θ : IndexPair m, rowPairProj r c θ X Y)
        = (m.choose 2 : ℝ)⁻¹ *
            ∑ θ : IndexPair m,
              uniformDist (FixedMarginSpace r c) X * rowPairProj r c θ X Y := by
          rw [← Finset.mul_sum]; ring
    _ = (m.choose 2 : ℝ)⁻¹ *
          ∑ θ : IndexPair m,
            uniformDist (FixedMarginSpace r c) Y * rowPairProj r c θ Y X := by
          rw [hsum]
    _ = uniformDist (FixedMarginSpace r c) Y *
          ((m.choose 2 : ℝ)⁻¹ * ∑ θ : IndexPair m, rowPairProj r c θ Y X) := by
          rw [← Finset.mul_sum]; ring

/-- If `X` and `Y` agree outside the row pair `θ`, then `rowPairProj r c θ X Y > 0`. -/
theorem rowPairProj_pos_of_outsideRows_eq {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ)
    [Nonempty (FixedMarginSpace r c)] (θ : IndexPair m) {X Y : FixedMarginSpace r c}
    (h : outsideRows θ.1 X = outsideRows θ.1 Y) :
    0 < rowPairProj r c θ X Y := by
  simp only [rowPairProj_apply, h.symm, ↓reduceIte]
  exact div_pos (uniformDist_pos (FixedMarginSpace r c) Y)
    (ProbabilityTheory.blockMass_apply_pos (uniformDist_pos (FixedMarginSpace r c))
      (outsideRows θ.1) X)

/-- Every diagonal entry of `heatBathMatrix` is strictly positive when `2 ≤ m`. -/
theorem heatBathMatrix_diag_pos {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ)
    [Nonempty (FixedMarginSpace r c)] (hm : 2 ≤ m) (X : FixedMarginSpace r c) :
    0 < heatBathMatrix r c X X := by
  rw [heatBathMatrix_apply]
  have hmpos : (0 : ℝ) < (m.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hm)
  have hne : (Finset.univ : Finset (IndexPair m)).Nonempty := by
    rw [Finset.univ_nonempty_iff]
    exact Fintype.card_pos_iff.mp (card_indexPair_pos hm)
  exact mul_pos (inv_pos.mpr hmpos)
    (Finset.sum_pos (fun θ _ ↦ rowPairProj_pos_of_outsideRows_eq r c θ rfl) hne)

/-- `heatBathMatrix` is positive semidefinite in `L^2(π)`. -/
theorem l2Inner_heatBathMatrix_nonneg {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ)
    [Nonempty (FixedMarginSpace r c)] (f : FixedMarginSpace r c → ℝ) :
    0 ≤ l2Inner (uniformDist (FixedMarginSpace r c)) f (heatBathMatrix r c *ᵥ f) := by
  have hmul :
      heatBathMatrix r c *ᵥ f =
        ((m.choose 2 : ℝ)⁻¹) • ∑ θ : IndexPair m, rowPairProj r c θ *ᵥ f := by
    rw [heatBathMatrix_def, Matrix.smul_mulVec, Matrix.sum_mulVec]
  rw [hmul, l2Inner_comm, l2Inner_smul_left]
  refine mul_nonneg (by positivity) ?_
  have hsum :
      l2Inner (uniformDist (FixedMarginSpace r c))
          (∑ θ : IndexPair m, rowPairProj r c θ *ᵥ f) f =
        ∑ θ : IndexPair m,
          l2Inner (uniformDist (FixedMarginSpace r c)) (rowPairProj r c θ *ᵥ f) f := by
    simp only [l2Inner_def, Finset.sum_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hsum]
  refine Finset.sum_nonneg fun θ _ ↦ ?_
  rw [l2Inner_comm]
  exact l2Inner_rowPairProj_nonneg r c θ f

/-- The absolute spectral gap of `heatBathMatrix` equals its spectral gap. -/
theorem absSpectralGap_heatBathMatrix_eq_spectralGap {m n : ℕ}
    (r : Fin m → ℕ) (c : Fin n → ℕ) [Nonempty (FixedMarginSpace r c)] (hm : 2 ≤ m) :
    (heatBathMatrix r c).absSpectralGap = (heatBathMatrix r c).spectralGap :=
  Matrix.absSpectralGap_eq_spectralGap_of_l2Inner_nonneg
    (isStochasticMatrix_heatBathMatrix r c hm)
    (isReversibleMeasure_heatBathMatrix r c)
    (isProbDist_uniformDist (FixedMarginSpace r c))
    (uniformDist_pos (FixedMarginSpace r c))
    (l2Inner_heatBathMatrix_nonneg r c)

/-- Every swap move has strictly positive transition probability under `heatBathMatrix`. -/
theorem heatBathMatrix_pos_of_swapMove {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ)
    [Nonempty (FixedMarginSpace r c)] (hm : 2 ≤ m)
    (θ : IndexPair m) (φ : IndexPair n) {X Y : FixedMarginSpace r c}
    (h : swapMove θ φ X = Y) :
    0 < heatBathMatrix r c X Y := by
  rw [heatBathMatrix_apply]
  have hmpos : (0 : ℝ) < (m.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hm)
  have hout : outsideRows θ.1 X = outsideRows θ.1 Y := by
    rw [← h, outsideRows_swapMove]
  have hpos : 0 < rowPairProj r c θ X Y := rowPairProj_pos_of_outsideRows_eq r c θ hout
  have hnonneg : ∀ θ' : IndexPair m, 0 ≤ rowPairProj r c θ' X Y := fun θ' ↦
    ((isStochasticMatrix_iff _).mp (isStochasticMatrix_rowPairProj r c θ')).1 X Y
  exact mul_pos (inv_pos.mpr hmpos)
    (Finset.sum_pos' (fun θ' _ ↦ hnonneg θ') ⟨θ, Finset.mem_univ θ, hpos⟩)

end Papers.arxiv_2606_22636
