module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abderrahim Bendahi, Alexandre Duplessis,
   Arnaud Fickinger, "Towards Scalable Persistence-Based Topological Optimization",
   arXiv:2605.10996 (v1), https://arxiv.org/abs/2605.10996v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semifield

/-!
# Subsampling via Random Slicing

This module formalizes projection-stratified subsampling (random slicing) for point clouds in
`ℝ^d`, its maximal rank-gap guarantee, projection-interval and cluster-capture properties,
almost-sure unit-norm normalization under standard Gaussian slice directions, and a concrete
imbalanced two-cluster witness in `ℝ²`.

## Main declarations

- `Papers.arxiv_2605_10996.stratifiedRank`, `Papers.arxiv_2605_10996.stratifiedRank_def`,
  `Papers.arxiv_2605_10996.stratifiedRank_apply`,
  `Papers.arxiv_2605_10996.stratifiedRank_eq_natFloor`,
  `Papers.arxiv_2605_10996.stratifiedRank_eq_intFloor`,
  `Papers.arxiv_2605_10996.stratifiedRank_zero`,
  `Papers.arxiv_2605_10996.stratifiedRank_last`,
  `Papers.arxiv_2605_10996.stratifiedRank_le_sub_one`,
  `Papers.arxiv_2605_10996.stratifiedRank_lt_of_lt`,
  `Papers.arxiv_2605_10996.stratifiedRank_strictMono`,
  `Papers.arxiv_2605_10996.one_le_stratifiedRank_succ_sub`: evenly spaced subsample ranks
  `r_k = ⌊k (n - 1) / (s - 1)⌋`, floor identities, endpoint formulas, and strict monotonicity.
- `Papers.arxiv_2605_10996.stratifiedRank_succ_sub_le_ceil`,
  `Papers.arxiv_2605_10996.stratifiedRank_succ_sub_le_natCeil`,
  `Papers.arxiv_2605_10996.max_stratifiedRank_gap_le`,
  `Papers.arxiv_2605_10996.exists_stratifiedRank_coverage`: maximal rank-gap upper bound
  `max_k (r_{k+1} - r_k) ≤ ⌈(n - 1) / (s - 1)⌉` and rank coverage.
- `Papers.arxiv_2605_10996.normalizeDirection`,
  `Papers.arxiv_2605_10996.norm_normalizeDirection_of_ne_zero`,
  `Papers.arxiv_2605_10996.norm_normalizeDirection_le_one`,
  `Papers.arxiv_2605_10996.sliceProjections`, `Papers.arxiv_2605_10996.sliceSortPerm`,
  `Papers.arxiv_2605_10996.monotone_sliceProjections_comp_sort`,
  `Papers.arxiv_2605_10996.randomSlicingIndexFun`,
  `Papers.arxiv_2605_10996.randomSlicingIndices`,
  `Papers.arxiv_2605_10996.card_randomSlicingIndices`,
  `Papers.arxiv_2605_10996.first_sorted_mem_randomSlicingIndices`,
  `Papers.arxiv_2605_10996.last_sorted_mem_randomSlicingIndices`,
  `Papers.arxiv_2605_10996.exists_randomSlicingIndices_rank_gap`,
  `Papers.arxiv_2605_10996.exists_randomSlicingIndices_proj_gap`,
  `Papers.arxiv_2605_10996.exists_randomSlicingIndices_straddle_gap`,
  `Papers.arxiv_2605_10996.exists_mem_randomSlicingIndices_of_proj_interval`: random slicing
  subsample construction, exact cardinality `s`, endpoint inclusion, and rank/projection coverage.
- `Papers.arxiv_2605_10996.stdGaussianEuclidean`,
  `Papers.arxiv_2605_10996.ae_ne_zero_stdGaussianEuclidean`,
  `Papers.arxiv_2605_10996.ae_norm_normalizeDirection_stdGaussianEuclidean`: standard Gaussian
  slice direction distribution on `EuclideanSpace ℝ (Fin d)` and almost-sure unit-norm
  normalization.
- `Papers.arxiv_2605_10996.twoClusterCloud`, `Papers.arxiv_2605_10996.twoClusterDir`,
  `Papers.arxiv_2605_10996.card_twoClusterCloud_subsampling`,
  `Papers.arxiv_2605_10996.twoClusterCloud_captures_major_cluster`,
  `Papers.arxiv_2605_10996.twoClusterCloud_captures_minor_cluster`,
  `Papers.arxiv_2605_10996.twoClusterCloud_max_rank_gap_le`: concrete `n = 20`, `s = 5`
  two-cluster witness in `ℝ²` with `17` points near `(0, 0)` and `3` points near `(10, 0)`.

## Source correspondence

Formalizes `arXiv:2605.10996v1` (`iclr2026_conference.tex`):
- Section 4.1, Equation `\label{eq:proj_strat_def}`: `stratifiedRank`,
  `stratifiedRank_eq_natFloor`, `stratifiedRank_eq_intFloor`, `randomSlicingIndexFun`,
  `randomSlicingIndices`, `card_randomSlicingIndices`.
- Lemma `\label{lem:rank_gap_short}` and Appendix B:
  `stratifiedRank_succ_sub_le_ceil`, `stratifiedRank_succ_sub_le_natCeil`,
  `max_stratifiedRank_gap_le`, `exists_stratifiedRank_coverage`,
  `exists_randomSlicingIndices_rank_gap`, `exists_randomSlicingIndices_proj_gap`.
- Appendix A.1 (`\label{app:random_slicing}`, Algorithm 1 `\label{alg:random_slicing}`):
  `normalizeDirection`, `sliceProjections`, `sliceSortPerm`,
  `monotone_sliceProjections_comp_sort`, `first_sorted_mem_randomSlicingIndices`,
  `last_sorted_mem_randomSlicingIndices`, `stdGaussianEuclidean`,
  `ae_ne_zero_stdGaussianEuclidean`, `ae_norm_normalizeDirection_stdGaussianEuclidean`.
- Section 4.1 Geometric Intuition: `twoClusterCloud`,
  `twoClusterDir`, `card_twoClusterCloud_subsampling`, `twoClusterCloud_captures_major_cluster`,
  `twoClusterCloud_captures_minor_cluster`, `twoClusterCloud_max_rank_gap_le`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace RealInnerProductSpace
open MeasureTheory

namespace Papers.arxiv_2605_10996

/-! ### Stratified Ranks and Maximal Rank Gap -/

/-- Evenly spaced subsample rank `⌊k (n - 1) / (s - 1)⌋` for point cloud size `n` and
target subsample size `s`. -/
def stratifiedRank (n s k : ℕ) : ℕ :=
  (k * (n - 1)) / (s - 1)

/-- Defining formula for `stratifiedRank`. -/
theorem stratifiedRank_def (n s k : ℕ) :
    stratifiedRank n s k = (k * (n - 1)) / (s - 1) :=
  rfl

@[simp, grind =]
theorem stratifiedRank_apply (n s k : ℕ) :
    stratifiedRank n s k = (k * (n - 1)) / (s - 1) :=
  rfl

/-- For `1 ≤ n` and `2 ≤ s`, `stratifiedRank n s k` equals the natural-number floor
`⌊k * (n - 1) / (s - 1)⌋₊` in `ℝ`. -/
theorem stratifiedRank_eq_natFloor {n s : ℕ} (hn : 1 ≤ n) (hs : 2 ≤ s) (k : ℕ) :
    stratifiedRank n s k = ⌊(k : ℝ) * ((n : ℝ) - 1) / ((s : ℝ) - 1)⌋₊ := by
  rw [stratifiedRank_def, ← Nat.floor_div_eq_div (K := ℝ)]
  congr 2
  · rw [Nat.cast_mul, Nat.cast_sub hn, Nat.cast_one]
  · rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]

/-- For `1 ≤ n` and `2 ≤ s`, `stratifiedRank n s k` cast to `ℝ` equals the integer floor
`⌊k * (n - 1) / (s - 1)⌋` in `ℝ`. -/
theorem stratifiedRank_eq_intFloor {n s : ℕ} (hn : 1 ≤ n) (hs : 2 ≤ s) (k : ℕ) :
    (stratifiedRank n s k : ℝ) = ⌊(k : ℝ) * ((n : ℝ) - 1) / ((s : ℝ) - 1)⌋ := by
  rw [stratifiedRank_eq_natFloor hn hs k]
  refine natCast_floor_eq_intCast_floor ?_
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hn)
  have hs1 : (0 : ℝ) ≤ (s : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ s))
  positivity

/-- At subsample index `k = 0`, the stratified rank is `0`. -/
theorem stratifiedRank_zero (n s : ℕ) : stratifiedRank n s 0 = 0 := by
  rw [stratifiedRank_def, zero_mul, Nat.zero_div]

/-- At the final subsample index `k = s - 1` (for `2 ≤ s`), the stratified rank equals `n - 1`. -/
theorem stratifiedRank_last (n : ℕ) {s : ℕ} (hs : 2 ≤ s) :
    stratifiedRank n s (s - 1) = n - 1 := by
  rw [stratifiedRank_def, Nat.mul_div_cancel_left _ (by omega)]

/-- For `2 ≤ s`, `s ≤ n`, and `k < s`, `stratifiedRank n s k` is at most `n - 1`. -/
theorem stratifiedRank_le_sub_one {n s k : ℕ} (hs : 2 ≤ s) (hsn : s ≤ n) (hk : k < s) :
    stratifiedRank n s k ≤ n - 1 := by
  have hn : 1 ≤ n := by omega
  rw [stratifiedRank_eq_natFloor hn hs k]
  refine Nat.floor_le_of_le ?_
  have hs_pos : (0 : ℝ) < (s : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < s))
  rw [div_le_iff₀ hs_pos]
  have hk_le : (k : ℝ) ≤ (s : ℝ) - 1 := by
    have hks : k ≤ s - 1 := by omega
    have hcast := Nat.cast_le (α := ℝ).mpr hks
    rwa [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one] at hcast
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hn)
  rw [Nat.cast_sub hn, Nat.cast_one]
  nlinarith

/-- For `2 ≤ s`, `s ≤ n`, and `k < s`, `stratifiedRank n s k` is strictly less than `n`. -/
theorem stratifiedRank_lt_of_lt {n s k : ℕ} (hs : 2 ≤ s) (hsn : s ≤ n) (hk : k < s) :
    stratifiedRank n s k < n :=
  lt_of_le_of_lt (stratifiedRank_le_sub_one hs hsn hk) (by omega)

private lemma stratifiedRank_strictMono_aux {n s k₁ k₂ : ℕ} (hs : 2 ≤ s) (hsn : s ≤ n)
    (hk₁₂ : k₁ < k₂) :
    stratifiedRank n s k₁ < stratifiedRank n s k₂ := by
  have hs1 : 0 < s - 1 := by omega
  have hle : k₁ * (n - 1) + (s - 1) ≤ k₂ * (n - 1) := by
    calc
      k₁ * (n - 1) + (s - 1) ≤ k₁ * (n - 1) + (n - 1) := by omega
      _ = (k₁ + 1) * (n - 1) := by ring
      _ ≤ k₂ * (n - 1) := Nat.mul_le_mul_right _ hk₁₂
  rw [stratifiedRank_def, stratifiedRank_def, Nat.lt_iff_add_one_le, ← Nat.add_div_right _ hs1]
  exact Nat.div_le_div_right hle

/-- For `2 ≤ s` and `s ≤ n`, `stratifiedRank n s` is strictly monotone on `{0, ..., s - 1}`. -/
theorem stratifiedRank_strictMono {n s k₁ k₂ : ℕ} (hs : 2 ≤ s) (hsn : s ≤ n)
    (hk₁₂ : k₁ < k₂) (hk₂ : k₂ < s) :
    stratifiedRank n s k₁ < stratifiedRank n s k₂ := by
  have hlt_n : stratifiedRank n s k₂ < n := stratifiedRank_lt_of_lt hs hsn hk₂
  have hlt := stratifiedRank_strictMono_aux hs hsn hk₁₂
  omega

/-- Consecutive stratified ranks for `2 ≤ s`, `s ≤ n`, and `k + 1 < s` increase by at least `1`. -/
theorem one_le_stratifiedRank_succ_sub {n s k : ℕ} (hs : 2 ≤ s) (hsn : s ≤ n)
    (hk : k + 1 < s) :
    1 ≤ stratifiedRank n s (k + 1) - stratifiedRank n s k := by
  have hlt := stratifiedRank_strictMono hs hsn (by omega : k < k + 1) hk
  omega

/-- Maximal rank gap bound (integer-ceiling form): for `2 ≤ s`, `s ≤ n`, and `k + 1 < s`,
the rank increment `r_{k+1} - r_k` is at most `⌈(n - 1) / (s - 1)⌉`. -/
theorem stratifiedRank_succ_sub_le_ceil {n s k : ℕ} (hs : 2 ≤ s) (hsn : s ≤ n)
    (hk : k + 1 < s) :
    ((stratifiedRank n s (k + 1) : ℤ) - stratifiedRank n s k) ≤
      ⌈((n : ℝ) - 1) / ((s : ℝ) - 1)⌉ := by
  have hn : 1 ≤ n := by omega
  set Δ : ℝ := ((n : ℝ) - 1) / ((s : ℝ) - 1)
  have h1 : (stratifiedRank n s (k + 1) : ℝ) ≤ (k : ℝ) * Δ + Δ := by
    rw [stratifiedRank_eq_intFloor hn hs (k + 1)]
    have hmul : ((k + 1 : ℕ) : ℝ) * ((n : ℝ) - 1) / ((s : ℝ) - 1) = (k : ℝ) * Δ + Δ := by
      push_cast
      ring
    rw [hmul]
    exact Int.floor_le _
  have h2 : (k : ℝ) * Δ - 1 < (stratifiedRank n s k : ℝ) := by
    rw [stratifiedRank_eq_intFloor hn hs k]
    have hmul : (k : ℝ) * ((n : ℝ) - 1) / ((s : ℝ) - 1) = (k : ℝ) * Δ := by
      ring
    rw [hmul]
    exact Int.sub_one_lt_floor _
  have h3 : (((stratifiedRank n s (k + 1) : ℤ) - stratifiedRank n s k : ℤ) : ℝ) <
      ((⌈Δ⌉ + 1 : ℤ) : ℝ) := by
    push_cast
    linarith [Int.le_ceil Δ]
  exact Int.lt_add_one_iff.mp (Int.cast_lt.mp h3)

/-- Maximal rank gap bound (natural-ceiling form): for `2 ≤ s`, `s ≤ n`, and `k + 1 < s`,
the natural-number rank increment `r_{k+1} - r_k` is at most `⌈(n - 1) / (s - 1)⌉₊`. -/
theorem stratifiedRank_succ_sub_le_natCeil {n s k : ℕ} (hs : 2 ≤ s) (hsn : s ≤ n)
    (hk : k + 1 < s) :
    stratifiedRank n s (k + 1) - stratifiedRank n s k ≤
      Nat.ceil (((n : ℝ) - 1) / ((s : ℝ) - 1)) := by
  have hle : stratifiedRank n s k ≤ stratifiedRank n s (k + 1) :=
    (stratifiedRank_strictMono hs hsn (by omega : k < k + 1) hk).le
  have hΔ : (0 : ℝ) ≤ ((n : ℝ) - 1) / ((s : ℝ) - 1) := by
    have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ n))
    have hs1 : (0 : ℝ) ≤ (s : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ s))
    positivity
  rw [← Int.ofNat_le, Int.ofNat_sub hle, Int.natCast_ceil_eq_ceil hΔ]
  exact stratifiedRank_succ_sub_le_ceil hs hsn hk

/-- For `2 ≤ s` and `s ≤ n`, the maximum rank gap over `k ∈ {0, ..., s - 2}` is at most
`⌈(n - 1) / (s - 1)⌉₊`. -/
theorem max_stratifiedRank_gap_le {n s : ℕ} (hs : 2 ≤ s) (hsn : s ≤ n) :
    (Finset.range (s - 1)).sup' (Finset.nonempty_range_iff.mpr (by omega))
        (fun k ↦ stratifiedRank n s (k + 1) - stratifiedRank n s k) ≤
      Nat.ceil (((n : ℝ) - 1) / ((s : ℝ) - 1)) := by
  refine Finset.sup'_le _ _ fun k hk ↦ ?_
  exact stratifiedRank_succ_sub_le_natCeil hs hsn (by rw [Finset.mem_range] at hk; omega)

private lemma exists_stratifiedRank_bracket {n s m : ℕ} (hs : 2 ≤ s) (hm : m < n) :
    ∃ k : ℕ, k + 1 < s ∧ stratifiedRank n s k ≤ m ∧ m ≤ stratifiedRank n s (k + 1) := by
  let A : Finset ℕ := (Finset.range (s - 1)).filter (fun k ↦ stratifiedRank n s k ≤ m)
  have hA0 : 0 ∈ A := by
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, by simp⟩
  obtain ⟨k, hkA, hkmax⟩ := A.exists_max_image id ⟨0, hA0⟩
  rw [Finset.mem_filter, Finset.mem_range] at hkA
  refine ⟨k, by omega, hkA.2, ?_⟩
  by_cases hlast : k + 1 = s - 1
  · rw [hlast, stratifiedRank_last n hs]
    omega
  · by_contra hlt
    have hk1A : k + 1 ∈ A := by
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, by omega⟩
    have hle := hkmax (k + 1) hk1A
    change k + 1 ≤ k at hle
    omega

/-- Every rank `m < n` is covered below by some stratified rank `r_k` (`k < s`) within rank gap
at most `⌈(n - 1) / (s - 1)⌉₊`. -/
theorem exists_stratifiedRank_coverage {n s m : ℕ} (hs : 2 ≤ s) (hsn : s ≤ n) (hm : m < n) :
    ∃ k < s, stratifiedRank n s k ≤ m ∧
      m - stratifiedRank n s k ≤ Nat.ceil (((n : ℝ) - 1) / ((s : ℝ) - 1)) := by
  obtain ⟨k, hk, hle1, hle2⟩ := exists_stratifiedRank_bracket hs hm
  refine ⟨k, by omega, hle1, ?_⟩
  exact (Nat.sub_le_sub_right hle2 _).trans (stratifiedRank_succ_sub_le_natCeil hs hsn hk)

/-! ### Random Slicing Construction -/

/-- Unit-norm normalization of a direction vector `u ∈ EuclideanSpace ℝ (Fin d)` (`0` maps to
`0`). -/
noncomputable def normalizeDirection {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  ‖u‖⁻¹ • u

/-- Defining formula for `normalizeDirection`. -/
theorem normalizeDirection_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    normalizeDirection u = ‖u‖⁻¹ • u :=
  rfl

@[simp, grind =]
theorem normalizeDirection_apply {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    normalizeDirection u i = ‖u‖⁻¹ * u i :=
  rfl

/-- Any nonzero direction vector has Euclidean norm `1` after normalization. -/
theorem norm_normalizeDirection_of_ne_zero {d : ℕ} {u : EuclideanSpace ℝ (Fin d)}
    (hu : u ≠ 0) :
    ‖normalizeDirection u‖ = 1 := by
  rw [normalizeDirection_def, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]

/-- Normalized direction vectors always have Euclidean norm at most `1`. -/
theorem norm_normalizeDirection_le_one {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    ‖normalizeDirection u‖ ≤ 1 := by
  by_cases hu : u = 0
  · simp [normalizeDirection_def, hu]
  · exact (norm_normalizeDirection_of_ne_zero hu).le

/-- If `u` already has unit Euclidean norm, `normalizeDirection u = u`. -/
theorem normalizeDirection_of_norm_eq_one {d : ℕ} {u : EuclideanSpace ℝ (Fin d)}
    (hu : ‖u‖ = 1) :
    normalizeDirection u = u := by
  rw [normalizeDirection_def, hu, inv_one, one_smul]

/-- One-dimensional projections `t_i = ⟨x_i, u / ‖u‖⟩` of point cloud `x` along direction `u`. -/
noncomputable def sliceProjections {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d)) (i : Fin n) : ℝ :=
  ⟪x i, normalizeDirection u⟫_ℝ

/-- Defining formula for `sliceProjections`. -/
theorem sliceProjections_def {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d)) :
    sliceProjections x u = fun i ↦ ⟪x i, normalizeDirection u⟫_ℝ :=
  rfl

@[simp, grind =]
theorem sliceProjections_apply {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    sliceProjections x u i = ⟪x i, normalizeDirection u⟫_ℝ :=
  rfl

/-- Permutation sorting the 1D slice projections `sliceProjections x u` in nondecreasing order. -/
noncomputable def sliceSortPerm {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d)) : Equiv.Perm (Fin n) :=
  Tuple.sort (sliceProjections x u)

/-- Defining formula for `sliceSortPerm`. -/
theorem sliceSortPerm_def {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d)) :
    sliceSortPerm x u = Tuple.sort (sliceProjections x u) :=
  rfl

/-- Composing `sliceProjections x u` with `sliceSortPerm x u` yields a monotone tuple. -/
theorem monotone_sliceProjections_comp_sort {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d)) :
    Monotone (sliceProjections x u ∘ sliceSortPerm x u) :=
  Tuple.monotone_sort (sliceProjections x u)

/-- Maps subsample index `k : Fin s` to cloud index `π(r_k)` under permutation `π`. -/
def randomSlicingIndexFun (n s : ℕ) (hs₂ : 2 ≤ s) (hsn : s ≤ n) (π : Equiv.Perm (Fin n))
    (k : Fin s) : Fin n :=
  π ⟨stratifiedRank n s k.1, stratifiedRank_lt_of_lt hs₂ hsn k.2⟩

/-- Defining formula for `randomSlicingIndexFun`. -/
theorem randomSlicingIndexFun_def (n s : ℕ) (hs₂ : 2 ≤ s) (hsn : s ≤ n)
    (π : Equiv.Perm (Fin n)) (k : Fin s) :
    randomSlicingIndexFun n s hs₂ hsn π k =
      π ⟨stratifiedRank n s k.1, stratifiedRank_lt_of_lt hs₂ hsn k.2⟩ :=
  rfl

@[simp, grind =]
theorem randomSlicingIndexFun_apply (n s : ℕ) (hs₂ : 2 ≤ s) (hsn : s ≤ n)
    (π : Equiv.Perm (Fin n)) (k : Fin s) :
    randomSlicingIndexFun n s hs₂ hsn π k =
      π ⟨stratifiedRank n s k.1, stratifiedRank_lt_of_lt hs₂ hsn k.2⟩ :=
  rfl

/-- For `2 ≤ s ≤ n`, `randomSlicingIndexFun n s hs₂ hsn π` is injective. -/
theorem randomSlicingIndexFun_injective {n s : ℕ} (hs₂ : 2 ≤ s) (hsn : s ≤ n)
    (π : Equiv.Perm (Fin n)) :
    Function.Injective (randomSlicingIndexFun n s hs₂ hsn π) := by
  intro k₁ k₂ h
  rcases lt_trichotomy k₁.1 k₂.1 with hlt | heq | hgt
  · have hr := stratifiedRank_strictMono hs₂ hsn hlt k₂.2
    have hval := congrArg Fin.val (π.injective h)
    dsimp only at hval
    omega
  · exact Fin.ext heq
  · have hr := stratifiedRank_strictMono hs₂ hsn hgt k₁.2
    have hval := congrArg Fin.val (π.injective h)
    dsimp only at hval
    omega

/-- Projection-stratified subsample `S(u)` of size `s` for point cloud `x` along direction `u`. -/
noncomputable def randomSlicingIndices {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d)) (s : ℕ) (hs₂ : 2 ≤ s) (hsn : s ≤ n) : Finset (Fin n) :=
  Finset.univ.image (randomSlicingIndexFun n s hs₂ hsn (sliceSortPerm x u))

/-- Defining formula for `randomSlicingIndices`. -/
theorem randomSlicingIndices_def {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d)) (s : ℕ) (hs₂ : 2 ≤ s) (hsn : s ≤ n) :
    randomSlicingIndices x u s hs₂ hsn =
      Finset.univ.image (randomSlicingIndexFun n s hs₂ hsn (sliceSortPerm x u)) :=
  rfl

/-- The random slicing subsample `randomSlicingIndices x u s hs₂ hsn` has cardinality `s`. -/
theorem card_randomSlicingIndices {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d)) (s : ℕ) (hs₂ : 2 ≤ s) (hsn : s ≤ n) :
    (randomSlicingIndices x u s hs₂ hsn).card = s := by
  rw [randomSlicingIndices_def,
    Finset.card_image_of_injective _ (randomSlicingIndexFun_injective hs₂ hsn _),
    Finset.card_fin]

/-- The point of minimum projected value (`sliceSortPerm x u ⟨0, _⟩`) belongs to
`randomSlicingIndices x u s hs₂ hsn`. -/
theorem first_sorted_mem_randomSlicingIndices {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d)) (s : ℕ) (hs₂ : 2 ≤ s) (hsn : s ≤ n) :
    sliceSortPerm x u ⟨0, by omega⟩ ∈ randomSlicingIndices x u s hs₂ hsn := by
  rw [randomSlicingIndices_def, Finset.mem_image]
  refine ⟨⟨0, by omega⟩, Finset.mem_univ _, ?_⟩
  rw [randomSlicingIndexFun_apply]
  congr 1
  ext
  exact stratifiedRank_zero n s

/-- The point of maximum projected value (`sliceSortPerm x u ⟨n - 1, _⟩`) belongs to
`randomSlicingIndices x u s hs₂ hsn`. -/
theorem last_sorted_mem_randomSlicingIndices {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d)) (s : ℕ) (hs₂ : 2 ≤ s) (hsn : s ≤ n) :
    sliceSortPerm x u ⟨n - 1, by omega⟩ ∈ randomSlicingIndices x u s hs₂ hsn := by
  rw [randomSlicingIndices_def, Finset.mem_image]
  refine ⟨⟨s - 1, by omega⟩, Finset.mem_univ _, ?_⟩
  rw [randomSlicingIndexFun_apply]
  congr 1
  ext
  exact stratifiedRank_last n hs₂

/-- Every point `i : Fin n` is preceded in sorted slice order by a selected point
`j ∈ randomSlicingIndices x u s hs₂ hsn` within rank gap at most `⌈(n - 1) / (s - 1)⌉₊`. -/
theorem exists_randomSlicingIndices_rank_gap {d n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d))
    (s : ℕ) (hs₂ : 2 ≤ s) (hsn : s ≤ n) (i : Fin n) :
    ∃ j ∈ randomSlicingIndices x u s hs₂ hsn,
      (sliceSortPerm x u).symm j ≤ (sliceSortPerm x u).symm i ∧
      ((sliceSortPerm x u).symm i : ℕ) - ((sliceSortPerm x u).symm j : ℕ) ≤
        Nat.ceil (((n : ℝ) - 1) / ((s : ℝ) - 1)) := by
  obtain ⟨k, hk, hle, hgap⟩ :=
    exists_stratifiedRank_coverage hs₂ hsn ((sliceSortPerm x u).symm i).isLt
  refine ⟨randomSlicingIndexFun n s hs₂ hsn (sliceSortPerm x u) ⟨k, hk⟩,
    Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
  simp only [randomSlicingIndexFun_apply, Equiv.symm_apply_apply]
  exact ⟨hle, hgap⟩

/-- Every point `i : Fin n` is bracketed in 1D slice projection by two selected points
`j₁, j₂ ∈ randomSlicingIndices x u s hs₂ hsn` whose sorted ranks differ by at most
`⌈(n - 1) / (s - 1)⌉₊`. -/
theorem exists_randomSlicingIndices_proj_gap {d n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d))
    (s : ℕ) (hs₂ : 2 ≤ s) (hsn : s ≤ n) (i : Fin n) :
    ∃ j₁ ∈ randomSlicingIndices x u s hs₂ hsn,
      ∃ j₂ ∈ randomSlicingIndices x u s hs₂ hsn,
        sliceProjections x u j₁ ≤ sliceProjections x u i ∧
        sliceProjections x u i ≤ sliceProjections x u j₂ ∧
        ((sliceSortPerm x u).symm j₂ : ℕ) - ((sliceSortPerm x u).symm j₁ : ℕ) ≤
          Nat.ceil (((n : ℝ) - 1) / ((s : ℝ) - 1)) := by
  obtain ⟨k, hk, hle1, hle2⟩ :=
    exists_stratifiedRank_bracket hs₂ ((sliceSortPerm x u).symm i).isLt
  let r₁ : Fin n := ⟨stratifiedRank n s k, stratifiedRank_lt_of_lt hs₂ hsn (by omega)⟩
  let r₂ : Fin n := ⟨stratifiedRank n s (k + 1), stratifiedRank_lt_of_lt hs₂ hsn hk⟩
  refine ⟨sliceSortPerm x u r₁, ?_, sliceSortPerm x u r₂, ?_, ?_, ?_, ?_⟩
  · exact Finset.mem_image.mpr ⟨⟨k, by omega⟩, Finset.mem_univ _, rfl⟩
  · exact Finset.mem_image.mpr ⟨⟨k + 1, hk⟩, Finset.mem_univ _, rfl⟩
  · have hmono := monotone_sliceProjections_comp_sort x u
      (show r₁ ≤ (sliceSortPerm x u).symm i from hle1)
    simpa [Function.comp_apply] using hmono
  · have hmono := monotone_sliceProjections_comp_sort x u
      (show (sliceSortPerm x u).symm i ≤ r₂ from hle2)
    simpa [Function.comp_apply] using hmono
  · simp only [Equiv.symm_apply_apply, r₁, r₂]
    exact stratifiedRank_succ_sub_le_natCeil hs₂ hsn hk

/-- Whenever a threshold `c` lies strictly in a gap between nonempty lower and upper subsets of
1D slice projections (`sliceProjections x u i ≠ c`), random slicing allocates points `j₁, j₂` on
both sides of `c` within sorted rank gap at most `⌈(n - 1) / (s - 1)⌉₊`. -/
theorem exists_randomSlicingIndices_straddle_gap {d n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d))
    (s : ℕ) (hs₂ : 2 ≤ s) (hsn : s ≤ n) (c : ℝ)
    (hlow : ∃ i₁ : Fin n, sliceProjections x u i₁ < c)
    (hhigh : ∃ i₂ : Fin n, c < sliceProjections x u i₂)
    (hgap : ∀ i : Fin n, sliceProjections x u i ≠ c) :
    ∃ j₁ ∈ randomSlicingIndices x u s hs₂ hsn,
      ∃ j₂ ∈ randomSlicingIndices x u s hs₂ hsn,
        sliceProjections x u j₁ < c ∧
        c < sliceProjections x u j₂ ∧
        ((sliceSortPerm x u).symm j₂ : ℕ) - ((sliceSortPerm x u).symm j₁ : ℕ) ≤
          Nat.ceil (((n : ℝ) - 1) / ((s : ℝ) - 1)) := by
  let f : Fin s → Fin n := randomSlicingIndexFun n s hs₂ hsn (sliceSortPerm x u)
  let B : Finset (Fin s) := Finset.univ.filter (fun k ↦ sliceProjections x u (f k) < c)
  have hk0 : (⟨0, by omega⟩ : Fin s) ∈ B := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    obtain ⟨i₁, hi₁⟩ := hlow
    have hle : (⟨0, by omega⟩ : Fin n) ≤ (sliceSortPerm x u).symm i₁ :=
      Fin.mk_le_mk.mpr (Nat.zero_le _)
    have hmono := monotone_sliceProjections_comp_sort x u hle
    have hf0 : f ⟨0, by omega⟩ = sliceSortPerm x u ⟨0, by omega⟩ := by
      dsimp only [f]
      rw [randomSlicingIndexFun_apply]
      congr 1
      ext
      exact stratifiedRank_zero n s
    rw [hf0]
    exact lt_of_le_of_lt (by simpa [Function.comp_apply] using hmono) hi₁
  have hklast : (⟨s - 1, by omega⟩ : Fin s) ∉ B := by
    rw [Finset.mem_filter]
    rintro ⟨_, hlt⟩
    obtain ⟨i₂, hi₂⟩ := hhigh
    have hle : (sliceSortPerm x u).symm i₂ ≤ (⟨n - 1, by omega⟩ : Fin n) := by
      rw [Fin.le_def]
      exact Nat.le_pred_of_lt ((sliceSortPerm x u).symm i₂).isLt
    have hmono := monotone_sliceProjections_comp_sort x u hle
    have hfl : f ⟨s - 1, by omega⟩ = sliceSortPerm x u ⟨n - 1, by omega⟩ := by
      dsimp only [f]
      rw [randomSlicingIndexFun_apply]
      congr 1
      ext
      exact stratifiedRank_last n hs₂
    rw [hfl] at hlt
    have hge : c < sliceProjections x u (sliceSortPerm x u ⟨n - 1, by omega⟩) :=
      lt_of_lt_of_le hi₂ (by simpa [Function.comp_apply] using hmono)
    exact lt_asymm hlt hge
  obtain ⟨k, hkB, hkmax⟩ := B.exists_max_image Fin.val ⟨⟨0, by omega⟩, hk0⟩
  have hkne : k ≠ ⟨s - 1, by omega⟩ := fun heq ↦ hklast (heq ▸ hkB)
  have hk1 : k.1 + 1 < s := by
    have hlt := k.isLt
    have hvalne : k.1 ≠ s - 1 := fun heq ↦ hkne (Fin.ext heq)
    omega
  let k' : Fin s := ⟨k.1 + 1, hk1⟩
  have hk'notB : k' ∉ B := by
    intro hk'B
    have hle := hkmax k' hk'B
    change k.1 + 1 ≤ k.1 at hle
    omega
  rw [Finset.mem_filter] at hkB hk'notB
  have hgec : c ≤ sliceProjections x u (f k') := by
    by_contra hlt
    exact hk'notB ⟨Finset.mem_univ _, not_le.mp hlt⟩
  have hgtc : c < sliceProjections x u (f k') :=
    lt_of_le_of_ne hgec (hgap (f k')).symm
  refine ⟨f k, Finset.mem_image_of_mem _ (Finset.mem_univ _),
    f k', Finset.mem_image_of_mem _ (Finset.mem_univ _), hkB.2, hgtc, ?_⟩
  simp only [f, randomSlicingIndexFun_apply, Equiv.symm_apply_apply, k']
  exact stratifiedRank_succ_sub_le_natCeil hs₂ hsn hk1

/-- Any subset `C` of cloud indices that is convex in 1D slice projection order and has
cardinality strictly exceeding `⌈(n - 1) / (s - 1)⌉₊` is captured by `randomSlicingIndices`. -/
theorem exists_mem_randomSlicingIndices_of_proj_interval {d n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d))
    (s : ℕ) (hs₂ : 2 ≤ s) (hsn : s ≤ n) (C : Finset (Fin n))
    (hconv : ∀ a ∈ C, ∀ c ∈ C, ∀ b : Fin n,
      sliceProjections x u a ≤ sliceProjections x u b →
      sliceProjections x u b ≤ sliceProjections x u c → b ∈ C)
    (hcard : Nat.ceil (((n : ℝ) - 1) / ((s : ℝ) - 1)) < C.card) :
    ∃ j ∈ randomSlicingIndices x u s hs₂ hsn, j ∈ C := by
  let Cranks : Finset (Fin n) := C.map (sliceSortPerm x u).symm.toEmbedding
  have hCranks_card : Cranks.card = C.card := Finset.card_map _
  have hCranks_ne : Cranks.Nonempty := by
    rw [← Finset.card_pos, hCranks_card]
    omega
  let rmin := Cranks.min' hCranks_ne
  let rmax := Cranks.max' hCranks_ne
  have hrmin_le_max : (rmin : ℕ) ≤ (rmax : ℕ) :=
    Cranks.min'_le rmax (Cranks.max'_mem hCranks_ne)
  have hrmin_mem : sliceSortPerm x u rmin ∈ C := by
    have hmem := Cranks.min'_mem hCranks_ne
    rw [Finset.mem_map] at hmem
    obtain ⟨a, haC, haeq⟩ := hmem
    simpa [rmin, ← haeq] using haC
  have hrmax_mem : sliceSortPerm x u rmax ∈ C := by
    have hmem := Cranks.max'_mem hCranks_ne
    rw [Finset.mem_map] at hmem
    obtain ⟨a, haC, haeq⟩ := hmem
    simpa [rmax, ← haeq] using haC
  have hr_sub : Cranks ⊆ Finset.Icc rmin rmax := by
    intro r hr
    rw [Finset.mem_Icc]
    exact ⟨Cranks.min'_le r hr, Cranks.le_max' r hr⟩
  have hIcc_card : (Finset.Icc rmin rmax).card = (rmax : ℕ) + 1 - (rmin : ℕ) :=
    Fin.card_Icc rmin rmax
  have hgap_le : Nat.ceil (((n : ℝ) - 1) / ((s : ℝ) - 1)) ≤ (rmax : ℕ) - (rmin : ℕ) := by
    have h1 : C.card ≤ (Finset.Icc rmin rmax).card :=
      hCranks_card ▸ Finset.card_le_card hr_sub
    omega
  obtain ⟨j, hjS, hjle, hjgap⟩ :=
    exists_randomSlicingIndices_rank_gap x u s hs₂ hsn (sliceSortPerm x u rmax)
  rw [Equiv.symm_apply_apply] at hjle hjgap
  have hrmin_le : rmin ≤ (sliceSortPerm x u).symm j := by
    change (rmin : ℕ) ≤ ((sliceSortPerm x u).symm j : ℕ)
    change ((sliceSortPerm x u).symm j : ℕ) ≤ (rmax : ℕ) at hjle
    omega
  refine ⟨j, hjS,
    hconv (sliceSortPerm x u rmin) hrmin_mem (sliceSortPerm x u rmax) hrmax_mem j ?_ ?_⟩
  · have hmono := monotone_sliceProjections_comp_sort x u hrmin_le
    simpa [Function.comp_apply] using hmono
  · have hmono := monotone_sliceProjections_comp_sort x u hjle
    simpa [Function.comp_apply] using hmono

/-! ### Gaussian Slice Direction Non-Degeneracy -/

/-- Standard multivariate Gaussian distribution `𝒩(0, I_d)` on `EuclideanSpace ℝ (Fin d)`,
defined as the pushforward of the `d`-fold product of `𝒩(0, 1)` along
`(WithLp.equiv 2 (Fin d → ℝ)).symm`. -/
noncomputable def stdGaussianEuclidean (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (Measure.pi (fun _ : Fin d ↦ ProbabilityTheory.gaussianReal 0 1)).map
    (WithLp.equiv 2 (Fin d → ℝ)).symm

/-- Defining formula for `stdGaussianEuclidean`. -/
theorem stdGaussianEuclidean_def (d : ℕ) :
    stdGaussianEuclidean d =
      (Measure.pi (fun _ : Fin d ↦ ProbabilityTheory.gaussianReal 0 1)).map
        (WithLp.equiv 2 (Fin d → ℝ)).symm :=
  rfl

private lemma stdGaussianEuclidean_eq_map_toLp (d : ℕ) :
    stdGaussianEuclidean d =
      (Measure.pi (fun _ : Fin d ↦ ProbabilityTheory.gaussianReal 0 1)).map
        (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) := by
  rw [stdGaussianEuclidean_def, WithLp.equiv_symm_apply]

/-- `stdGaussianEuclidean d` is a probability measure for every dimension `d`. -/
instance instIsProbabilityMeasureStdGaussianEuclidean (d : ℕ) :
    IsProbabilityMeasure (stdGaussianEuclidean d) := by
  rw [stdGaussianEuclidean_def]
  infer_instance

/-- For `1 ≤ d`, a standard Gaussian slice direction `u ~ 𝒩(0, I_d)` is almost surely nonzero. -/
theorem ae_ne_zero_stdGaussianEuclidean {d : ℕ} (hd : 1 ≤ d) :
    ∀ᵐ u ∂(stdGaussianEuclidean d), u ≠ 0 := by
  rw [stdGaussianEuclidean_eq_map_toLp]
  have hmeas : AEMeasurable (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d))
      (Measure.pi fun _ : Fin d ↦ ProbabilityTheory.gaussianReal 0 1) := by
    fun_prop
  have hs : MeasurableSet {u : EuclideanSpace ℝ (Fin d) | u ≠ 0} :=
    isClosed_singleton.isOpen_compl.measurableSet
  rw [ae_map_iff hmeas hs]
  have hnull : NullSingletonClass (ProbabilityTheory.gaussianReal 0 1) :=
    ProbabilityTheory.nullSingletonClass_gaussianReal one_ne_zero
  have hae : ∀ᵐ y : Fin d → ℝ ∂(Measure.pi fun _ : Fin d ↦ ProbabilityTheory.gaussianReal 0 1),
      y ⟨0, hd⟩ ≠ 0 :=
    Measure.ae_eval_ne (fun _ : Fin d ↦ ProbabilityTheory.gaussianReal 0 1) (⟨0, hd⟩ : Fin d) 0
  refine hae.mono fun y hy hzero ↦ hy ?_
  have hcoord := congrArg (fun u : EuclideanSpace ℝ (Fin d) ↦ u ⟨0, hd⟩) hzero
  simpa using hcoord

/-- For `1 ≤ d`, the normalized Gaussian slice direction almost surely has unit Euclidean norm. -/
theorem ae_norm_normalizeDirection_stdGaussianEuclidean {d : ℕ} (hd : 1 ≤ d) :
    ∀ᵐ u ∂(stdGaussianEuclidean d), ‖normalizeDirection u‖ = 1 :=
  (ae_ne_zero_stdGaussianEuclidean hd).mono fun _ hu ↦ norm_normalizeDirection_of_ne_zero hu

/-! ### Concrete Imbalanced Two-Cluster Witness -/

/-- Concrete imbalanced two-cluster point cloud in `ℝ²` (`n = 20`): `17` points clustered near
`(0, 0)` (indices `0..16`) and `3` points clustered near `(10, 0)` (indices `17..19`). -/
noncomputable def twoClusterCloud (i : Fin 20) : EuclideanSpace ℝ (Fin 2) :=
  if i.1 < 17 then
    WithLp.toLp 2 ![(i.1 : ℝ) / 20, if i.1 % 2 = 0 then (1 : ℝ) / 10 else -(1 : ℝ) / 10]
  else
    WithLp.toLp 2
      ![10 + ((i.1 - 17 : ℕ) : ℝ) / 10, if i.1 % 2 = 0 then (1 : ℝ) / 10 else -(1 : ℝ) / 10]

/-- Horizontal unit slice direction `u = (1, 0)` in `ℝ²`. -/
noncomputable def twoClusterDir : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, 0]

/-- Center `(10, 0)` of the minority cluster in `twoClusterCloud`. -/
noncomputable def minorClusterCenter : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![10, 0]

/-- The slice direction `twoClusterDir = (1, 0)` has unit Euclidean norm. -/
theorem norm_twoClusterDir : ‖twoClusterDir‖ = 1 := by
  have hsq : ‖twoClusterDir‖ ^ 2 = 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [twoClusterDir, Fin.sum_univ_two]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

private lemma sliceProjections_twoClusterCloud (i : Fin 20) :
    sliceProjections twoClusterCloud twoClusterDir i =
      if i.1 < 17 then (i.1 : ℝ) / 20 else 10 + ((i.1 - 17 : ℕ) : ℝ) / 10 := by
  rw [sliceProjections_apply, normalizeDirection_of_norm_eq_one norm_twoClusterDir,
    PiLp.inner_apply, Fin.sum_univ_two]
  by_cases hi : i.1 < 17 <;> simp [twoClusterCloud, twoClusterDir, hi]

private lemma strictMono_sliceProjections_twoClusterCloud :
    StrictMono (sliceProjections twoClusterCloud twoClusterDir) := by
  intro i j hij
  rw [sliceProjections_twoClusterCloud i, sliceProjections_twoClusterCloud j]
  have hij_val : i.1 < j.1 := hij
  split_ifs with hi hj hj
  · exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hij_val) (by norm_num)
  · have hi_le : (i.1 : ℝ) ≤ 16 := by exact_mod_cast (by omega : i.1 ≤ 16)
    have hj_nonneg : (0 : ℝ) ≤ ((j.1 - 17 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  · omega
  · have hsub : i.1 - 17 < j.1 - 17 := by omega
    have hlt : ((i.1 - 17 : ℕ) : ℝ) / 10 < ((j.1 - 17 : ℕ) : ℝ) / 10 :=
      div_lt_div_of_pos_right (Nat.cast_lt.mpr hsub) (by norm_num)
    linarith

private lemma sliceSortPerm_twoClusterCloud :
    sliceSortPerm twoClusterCloud twoClusterDir = Equiv.refl (Fin 20) := by
  rw [sliceSortPerm_def, Tuple.sort_eq_refl_iff_monotone]
  exact strictMono_sliceProjections_twoClusterCloud.monotone

/-- For `twoClusterCloud` (`n = 20`) and `s = 5`, the random slicing subsample along `(1, 0)` has
cardinality `5`. -/
theorem card_twoClusterCloud_subsampling :
    (randomSlicingIndices twoClusterCloud twoClusterDir 5 (by decide) (by decide)).card = 5 :=
  card_randomSlicingIndices twoClusterCloud twoClusterDir 5 (by decide) (by decide)

/-- Random slicing of `twoClusterCloud` with `s = 5` along `(1, 0)` captures the dominant cluster
near `(0, 0)` (`dist x 0 < 1`). -/
theorem twoClusterCloud_captures_major_cluster :
    ∃ i ∈ randomSlicingIndices twoClusterCloud twoClusterDir 5 (by decide) (by decide),
      dist (twoClusterCloud i) 0 < 1 := by
  refine ⟨0, ?_, ?_⟩
  · have hfirst := first_sorted_mem_randomSlicingIndices
      twoClusterCloud twoClusterDir 5 (by decide) (by decide)
    simpa [sliceSortPerm_twoClusterCloud] using hfirst
  · have hsq : dist (twoClusterCloud 0) 0 ^ 2 < 1 ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq]
      simp [twoClusterCloud, Fin.sum_univ_two]
      norm_num
    exact (sq_lt_sq₀ dist_nonneg zero_le_one).mp hsq

/-- Random slicing of `twoClusterCloud` with `s = 5` along `(1, 0)` captures the minority cluster
near `(10, 0)` (`dist x (10, 0) < 1`). -/
theorem twoClusterCloud_captures_minor_cluster :
    ∃ i ∈ randomSlicingIndices twoClusterCloud twoClusterDir 5 (by decide) (by decide),
      dist (twoClusterCloud i) minorClusterCenter < 1 := by
  refine ⟨19, ?_, ?_⟩
  · have hlast := last_sorted_mem_randomSlicingIndices
      twoClusterCloud twoClusterDir 5 (by decide) (by decide)
    simpa [sliceSortPerm_twoClusterCloud] using hlast
  · have hsq : dist (twoClusterCloud 19) minorClusterCenter ^ 2 < 1 ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq]
      simp [twoClusterCloud, minorClusterCenter, Fin.sum_univ_two]
      norm_num
    exact (sq_lt_sq₀ dist_nonneg zero_le_one).mp hsq

/-- On `twoClusterCloud` (`n = 20`, `s = 5`), the maximal rank gap is bounded by `5` and every
point is covered within rank gap `≤ 5`. -/
theorem twoClusterCloud_max_rank_gap_le :
    (Finset.range (5 - 1)).sup' (Finset.nonempty_range_iff.mpr (by omega))
        (fun k ↦ stratifiedRank 20 5 (k + 1) - stratifiedRank 20 5 k) ≤ 5 ∧
      ∀ i : Fin 20,
        ∃ j ∈ randomSlicingIndices twoClusterCloud twoClusterDir 5 (by decide) (by decide),
          (sliceSortPerm twoClusterCloud twoClusterDir).symm j ≤
            (sliceSortPerm twoClusterCloud twoClusterDir).symm i ∧
          ((sliceSortPerm twoClusterCloud twoClusterDir).symm i : ℕ) -
            ((sliceSortPerm twoClusterCloud twoClusterDir).symm j : ℕ) ≤ 5 := by
  have hceil : Nat.ceil (((20 : ℝ) - 1) / ((5 : ℝ) - 1)) ≤ 5 :=
    Nat.ceil_le.mpr (by norm_num)
  refine ⟨(max_stratifiedRank_gap_le (n := 20) (s := 5) (by omega) (by omega)).trans hceil,
    fun i ↦ ?_⟩
  obtain ⟨j, hjS, hjle, hjgap⟩ :=
    exists_randomSlicingIndices_rank_gap twoClusterCloud twoClusterDir 5 (by decide) (by decide) i
  exact ⟨j, hjS, hjle, hjgap.trans hceil⟩

end Papers.arxiv_2605_10996

end
