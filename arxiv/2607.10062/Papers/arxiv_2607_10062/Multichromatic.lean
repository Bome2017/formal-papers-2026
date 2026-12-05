module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Theodore Fung, Csaba D. Tóth, "Bichromatic
   Geometric Spanners", arXiv:2607.10062 (v2), https://arxiv.org/abs/2607.10062v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2607_10062.Basic
public import Papers.arxiv_2607_10062.Tiling

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Planar Multichromatic `(3 + ε)`-Spanners

This module formalizes the planar multichromatic `(3 + ε)`-spanner construction and stretch proof
from "Bichromatic Geometric Spanners" (`arXiv:2607.10062v2`, Section 2.6 / `ssec:multichromatic`;
sparsity, existence, and the Case 3b erratum witness are proved in `MultiSparsity`):

* **Construction (`μ = 14`, `s ∈ {14, 15}`)**: `multiPairEdges` (`multiPairType1Edges` and
  `multiPairType2Edges`) and `multiSpanner` over `Tiling.spacing_lemma` with `μ = 14`, using
  both unshifted (`tile`) and half-height shifted (`shiftedTile`) rectangular tilings.
* **Stretch theorem (`lem:genstretch`)**: `multiSpanner_isSpanner` proves that for `0 < ε < 1`
  and pairwise disjoint `P : Fin k → Finset (EuclideanSpace ℝ (Fin 2))`,
  `multiSpanner P ε` is a Euclidean `(3 + ε)`-spanner of `multipartitePointGraph P`.
-/

public section

namespace Papers.arxiv_2607_10062

open scoped Function

/-! ### Generalized tiles, `3 × 3` neighborhoods, and distance bounds -/

section MultiTiles

/-- Generalized rectangular tile: `tile` when `shift = false` and `shiftedTile` when
`shift = true`. -/
@[expose] def multiTile (shift : Bool) (ε θ lam : ℝ) (i j : ℤ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  if shift then shiftedTile ε θ lam i j else tile ε θ lam i j

theorem multiTile_def (shift : Bool) (ε θ lam : ℝ) (i j : ℤ) :
    multiTile shift ε θ lam i j = if shift then shiftedTile ε θ lam i j else tile ε θ lam i j := by
  rfl

@[simp]
theorem multiTile_false (ε θ lam : ℝ) (i j : ℤ) :
    multiTile false ε θ lam i j = tile ε θ lam i j := by
  rfl

@[simp]
theorem multiTile_true (ε θ lam : ℝ) (i j : ℤ) :
    multiTile true ε θ lam i j = shiftedTile ε θ lam i j := by
  rfl

theorem mem_multiTile_iff {shift : Bool} {ε θ lam : ℝ} (hlam : 0 < lam) {i j : ℤ}
    {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ multiTile shift ε θ lam i j ↔
      (i - 1 : ℝ) * lam ≤ (rotCW θ p) 0 ∧ (rotCW θ p) 0 ≤ (i : ℝ) * lam ∧
        (if shift then ((j : ℝ) - 1 / 2) * delta ε * lam
          else (j - 1 : ℝ) * delta ε * lam) ≤ (rotCW θ p) 1 ∧
        (rotCW θ p) 1 ≤ (if shift then ((j : ℝ) + 1 / 2) * delta ε * lam
          else (j : ℝ) * delta ε * lam) := by
  cases shift <;> simp [multiTile, mem_tile_iff hlam, mem_shiftedTile_iff hlam]

/-- The `3 × 3` tile neighborhood around `(i, j)`. -/
def multiTileNeighborhood (shift : Bool) (ε θ lam : ℝ) (i j : ℤ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  ⋃ di ∈ ({-1, 0, 1} : Finset ℤ), ⋃ dj ∈ ({-1, 0, 1} : Finset ℤ),
    multiTile shift ε θ lam (i + di) (j + dj)

theorem mem_multiTileNeighborhood_iff {shift : Bool} {ε θ lam : ℝ} {i j : ℤ}
    {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ multiTileNeighborhood shift ε θ lam i j ↔
      ∃ di ∈ ({-1, 0, 1} : Finset ℤ), ∃ dj ∈ ({-1, 0, 1} : Finset ℤ),
        p ∈ multiTile shift ε θ lam (i + di) (j + dj) := by
  simp [multiTileNeighborhood]

theorem subset_multiTileNeighborhood (shift : Bool) (ε θ lam : ℝ) (i j : ℤ) :
    multiTile shift ε θ lam i j ⊆ multiTileNeighborhood shift ε θ lam i j := by
  intro p hp
  exact mem_multiTileNeighborhood_iff.mpr ⟨0, by simp, 0, by simp, by simpa using hp⟩

theorem mem_multiTileNeighborhood_coords {shift : Bool} {ε θ lam : ℝ}
    (hlam : 0 < lam) {i j : ℤ} {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ multiTileNeighborhood shift ε θ lam i j) :
    (i - 2 : ℝ) * lam ≤ (rotCW θ p) 0 ∧ (rotCW θ p) 0 ≤ (i + 1 : ℝ) * lam ∧
      (if shift then ((j : ℝ) - 3 / 2) * delta ε * lam
        else (j - 2 : ℝ) * delta ε * lam) ≤ (rotCW θ p) 1 ∧
      (rotCW θ p) 1 ≤ (if shift then ((j : ℝ) + 3 / 2) * delta ε * lam
        else (j + 1 : ℝ) * delta ε * lam) := by
  obtain ⟨di, hdi, dj, hdj, hp_tile⟩ := mem_multiTileNeighborhood_iff.mp hp
  rw [mem_multiTile_iff hlam] at hp_tile
  have hdi_le : (-1 : ℝ) ≤ (di : ℝ) ∧ (di : ℝ) ≤ 1 := by
    rcases (by simpa using hdi : di = -1 ∨ di = 0 ∨ di = 1) with rfl | rfl | rfl <;> norm_num
  have hdj_le : (-1 : ℝ) ≤ (dj : ℝ) ∧ (dj : ℝ) ≤ 1 := by
    rcases (by simpa using hdj : dj = -1 ∨ dj = 0 ∨ dj = 1) with rfl | rfl | rfl <;> norm_num
  have hδlam : 0 ≤ delta ε * lam := mul_nonneg (delta_nonneg ε) hlam.le
  refine ⟨le_trans (mul_le_mul_of_nonneg_right (by push_cast; linarith) hlam.le) hp_tile.1,
    le_trans hp_tile.2.1 (mul_le_mul_of_nonneg_right (by push_cast; linarith) hlam.le), ?_, ?_⟩
  · cases shift <;> simp only [Bool.false_eq_true, ↓reduceIte] at hp_tile ⊢
    · have h := mul_le_mul_of_nonneg_right
        (show (j - 2 : ℝ) ≤ ((j + dj : ℤ) - 1 : ℝ) by push_cast; linarith) hδlam
      rw [← mul_assoc, ← mul_assoc] at h; exact le_trans h hp_tile.2.2.1
    · have h := mul_le_mul_of_nonneg_right
        (show ((j : ℝ) - 3 / 2) ≤ (((j + dj : ℤ) : ℝ) - 1 / 2) by push_cast; linarith) hδlam
      rw [← mul_assoc, ← mul_assoc] at h; exact le_trans h hp_tile.2.2.1
  · cases shift <;> simp only [Bool.false_eq_true, ↓reduceIte] at hp_tile ⊢
    · have h := mul_le_mul_of_nonneg_right
        (show ((j + dj : ℤ) : ℝ) ≤ (j + 1 : ℝ) by push_cast; linarith) hδlam
      rw [← mul_assoc, ← mul_assoc] at h; exact le_trans hp_tile.2.2.2 h
    · have h := mul_le_mul_of_nonneg_right
        (show (((j + dj : ℤ) : ℝ) + 1 / 2) ≤ ((j : ℝ) + 3 / 2) by push_cast; linarith) hδlam
      rw [← mul_assoc, ← mul_assoc] at h; exact le_trans hp_tile.2.2.2 h

private theorem mem_multiTileNeighborhood_of_coords {shift : Bool} {ε θ lam : ℝ}
    (hlam : 0 < lam) {i j : ℤ} {p : EuclideanSpace ℝ (Fin 2)}
    (hx0 : (i - 2 : ℝ) * lam ≤ (rotCW θ p) 0) (hx1 : (rotCW θ p) 0 ≤ (i + 1 : ℝ) * lam)
    (hy0 : (if shift then ((j : ℝ) - 3 / 2) * delta ε * lam
      else (j - 2 : ℝ) * delta ε * lam) ≤ (rotCW θ p) 1)
    (hy1 : (rotCW θ p) 1 ≤ (if shift then ((j : ℝ) + 3 / 2) * delta ε * lam
      else (j + 1 : ℝ) * delta ε * lam)) :
    p ∈ multiTileNeighborhood shift ε θ lam i j := by
  have hdi : ∃ di ∈ ({-1, 0, 1} : Finset ℤ),
      ((i + di : ℤ) - 1 : ℝ) * lam ≤ (rotCW θ p) 0 ∧
      (rotCW θ p) 0 ≤ ((i + di : ℤ) : ℝ) * lam := by
    by_cases h1 : (rotCW θ p) 0 ≤ (i - 1 : ℝ) * lam
    · exact ⟨-1, by simp, by push_cast; linarith, by push_cast; linarith⟩
    · by_cases h2 : (rotCW θ p) 0 ≤ (i : ℝ) * lam
      · exact ⟨0, by simp, by push_cast; linarith, by push_cast; linarith⟩
      · exact ⟨1, by simp, by push_cast; linarith, by push_cast; linarith⟩
  have hdj : ∃ dj ∈ ({-1, 0, 1} : Finset ℤ),
      (if shift then (((j + dj : ℤ) : ℝ) - 1 / 2) * delta ε * lam
        else ((j + dj : ℤ) - 1 : ℝ) * delta ε * lam) ≤ (rotCW θ p) 1 ∧
      (rotCW θ p) 1 ≤ (if shift then (((j + dj : ℤ) : ℝ) + 1 / 2) * delta ε * lam
        else ((j + dj : ℤ) : ℝ) * delta ε * lam) := by
    cases shift <;> simp only [Bool.false_eq_true, ↓reduceIte] at hy0 hy1 ⊢
    · by_cases h1 : (rotCW θ p) 1 ≤ (j - 1 : ℝ) * delta ε * lam
      · exact ⟨-1, by simp, by push_cast; linarith, by push_cast; linarith⟩
      · by_cases h2 : (rotCW θ p) 1 ≤ (j : ℝ) * delta ε * lam
        · exact ⟨0, by simp, by push_cast; linarith, by push_cast; linarith⟩
        · exact ⟨1, by simp, by push_cast; linarith, by push_cast; linarith⟩
    · by_cases h1 : (rotCW θ p) 1 ≤ ((j : ℝ) - 1 / 2) * delta ε * lam
      · exact ⟨-1, by simp, by push_cast; linarith, by push_cast; linarith⟩
      · by_cases h2 : (rotCW θ p) 1 ≤ ((j : ℝ) + 1 / 2) * delta ε * lam
        · exact ⟨0, by simp, by push_cast; linarith, by push_cast; linarith⟩
        · exact ⟨1, by simp, by push_cast; linarith, by push_cast; linarith⟩
  obtain ⟨di, hdi_mem, hdi_bounds⟩ := hdi
  obtain ⟨dj, hdj_mem, hdj_bounds⟩ := hdj
  exact mem_multiTileNeighborhood_iff.mpr
    ⟨di, hdi_mem, dj, hdj_mem,
      (mem_multiTile_iff hlam).mpr ⟨hdi_bounds.1, hdi_bounds.2, hdj_bounds⟩⟩

private theorem dist_eq_sqrt_sq_multi (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q = Real.sqrt ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]; simp [Real.dist_eq, sq_abs]

private theorem dist_le_lam_mul_sqrt_multi {ε θ lam A B : ℝ} (hlam : 0 < lam)
    {p q : EuclideanSpace ℝ (Fin 2)}
    (hx : |(rotCW θ p) 0 - (rotCW θ q) 0| ≤ A * lam)
    (hy : |(rotCW θ p) 1 - (rotCW θ q) 1| ≤ B * delta ε * lam) :
    dist p q ≤ lam * Real.sqrt (A ^ 2 + (B * delta ε) ^ 2) := by
  rw [← dist_rotCW θ p q, dist_eq_sqrt_sq_multi]
  have hx2 : ((rotCW θ p) 0 - (rotCW θ q) 0) ^ 2 ≤ (A * lam) ^ 2 := by
    simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg ((rotCW θ p) 0 - (rotCW θ q) 0)]) hx
  have hy2 : ((rotCW θ p) 1 - (rotCW θ q) 1) ^ 2 ≤ (B * delta ε * lam) ^ 2 := by
    simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg ((rotCW θ p) 1 - (rotCW θ q) 1)]) hy
  calc Real.sqrt (((rotCW θ p) 0 - (rotCW θ q) 0) ^ 2 + ((rotCW θ p) 1 - (rotCW θ q) 1) ^ 2)
      ≤ Real.sqrt (lam ^ 2 * (A ^ 2 + (B * delta ε) ^ 2)) :=
        Real.sqrt_le_sqrt (by linarith [show (A * lam) ^ 2 + (B * delta ε * lam) ^ 2 =
          lam ^ 2 * (A ^ 2 + (B * delta ε) ^ 2) by ring])
    _ = lam * Real.sqrt (A ^ 2 + (B * delta ε) ^ 2) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hlam.le]

private theorem dist_le_of_rotCW_diag_multi {ε θ lam A : ℝ} (hε : 0 ≤ ε) (hlam : 0 < lam)
    (hA : 0 ≤ A) {p q : EuclideanSpace ℝ (Fin 2)}
    (hx : |(rotCW θ p) 0 - (rotCW θ q) 0| ≤ A * lam)
    (hy : |(rotCW θ p) 1 - (rotCW θ q) 1| ≤ A * delta ε * lam) :
    dist p q ≤ A * lam * (1 + ε / 14) := by
  have h1 := dist_le_lam_mul_sqrt_multi hlam hx hy
  have h2 : Real.sqrt (A ^ 2 + (A * delta ε) ^ 2) = A * Real.sqrt (1 ^ 2 + delta ε ^ 2) := by
    rw [show A ^ 2 + (A * delta ε) ^ 2 = A ^ 2 * (1 ^ 2 + delta ε ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hA]
  have h3 : Real.sqrt (1 ^ 2 + delta ε ^ 2) ≤ 1 + ε / 14 := by
    have h := sqrt_add_sq_le le_rfl (delta_nonneg ε); rw [sq_delta hε] at h ⊢; linarith
  rw [h2] at h1
  calc dist p q ≤ lam * (A * Real.sqrt (1 ^ 2 + delta ε ^ 2)) := h1
    _ ≤ lam * (A * (1 + ε / 14)) := by gcongr
    _ = A * lam * (1 + ε / 14) := by ring

/-- Distance upper bound from rotated coordinate bounds via `sqrt_add_sq_le`. -/
theorem dist_le_of_rotCW_bound_multi {ε θ lam A B C : ℝ} (hε : 0 ≤ ε) (hlam : 0 < lam)
    (hA : 1 ≤ A) (hB : 0 ≤ B) {p q : EuclideanSpace ℝ (Fin 2)}
    (hx : |(rotCW θ p) 0 - (rotCW θ q) 0| ≤ A * lam)
    (hy : |(rotCW θ p) 1 - (rotCW θ q) 1| ≤ B * delta ε * lam)
    (hC : C = A + B ^ 2 * ε / 14) : dist p q ≤ lam * C := by
  have h1 := dist_le_lam_mul_sqrt_multi hlam hx hy
  have h2 := sqrt_add_sq_le hA (mul_nonneg hB (delta_nonneg ε))
  have h3 : Real.sqrt (A ^ 2 + (B * delta ε) ^ 2) ≤ C := by
    rw [mul_pow, sq_delta hε] at h2 ⊢
    linarith [show B ^ 2 * (ε / 7) / 2 = B ^ 2 * ε / 14 by ring]
  exact le_trans h1 (mul_le_mul_of_nonneg_left h3 hlam.le)

private theorem abs_rotCW_one_nbr_nbr_multi {shift : Bool} {ε θ lam : ℝ}
    (hlam : 0 < lam) {i₁ i₂ j : ℤ} {p q : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ multiTileNeighborhood shift ε θ lam i₁ j)
    (hq : q ∈ multiTileNeighborhood shift ε θ lam i₂ j) :
    |(rotCW θ p) 1 - (rotCW θ q) 1| ≤ 3 * delta ε * lam := by
  have hpc := mem_multiTileNeighborhood_coords hlam hp
  have hqc := mem_multiTileNeighborhood_coords hlam hq
  cases shift <;> simp only [Bool.false_eq_true, ↓reduceIte] at hpc hqc <;>
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Distance upper bound between a point in a tile and a point in its `3 × 3` neighborhood. -/
theorem dist_multiTile_nbr_le {shift : Bool} {ε θ lam : ℝ}
    (hε0 : 0 < ε) (hlam : 0 < lam) {i j : ℤ} {p q : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ multiTile shift ε θ lam i j)
    (hq : q ∈ multiTileNeighborhood shift ε θ lam i j) :
    dist p q ≤ 2 * lam * (1 + ε / 14) := by
  have hpc := (mem_multiTile_iff hlam).mp hp
  have hqc := mem_multiTileNeighborhood_coords hlam hq
  have hx : |(rotCW θ p) 0 - (rotCW θ q) 0| ≤ 2 * lam := abs_le.mpr ⟨by linarith, by linarith⟩
  have hy : |(rotCW θ p) 1 - (rotCW θ q) 1| ≤ 2 * delta ε * lam := by
    cases shift <;> simp only [Bool.false_eq_true, ↓reduceIte] at hpc hqc <;>
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact dist_le_of_rotCW_diag_multi hε0.le hlam (by norm_num) hx hy

/-- Diameter upper bound on a `3 × 3` generalized tile neighborhood. -/
theorem dist_multiTileNeighborhood_le {shift : Bool} {ε θ lam : ℝ}
    (hε0 : 0 < ε) (hlam : 0 < lam) {i j : ℤ} {q₁ q₂ : EuclideanSpace ℝ (Fin 2)}
    (hq₁ : q₁ ∈ multiTileNeighborhood shift ε θ lam i j)
    (hq₂ : q₂ ∈ multiTileNeighborhood shift ε θ lam i j) :
    dist q₁ q₂ ≤ 3 * lam * (1 + ε / 14) := by
  have hq₁c := mem_multiTileNeighborhood_coords hlam hq₁
  have hq₂c := mem_multiTileNeighborhood_coords hlam hq₂
  exact dist_le_of_rotCW_diag_multi hε0.le hlam (by norm_num)
    (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_rotCW_one_nbr_nbr_multi hlam hq₁ hq₂)

private theorem rotCW_zero_sep14_nbr {shift : Bool} {ε θ lam : ℝ} (hlam : 0 < lam)
    {i j : ℤ} {s : ℕ} (hs : s ∈ ({14, 15} : Finset ℕ)) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ multiTileNeighborhood shift ε θ lam (i + s) j) :
    (i + 12 : ℝ) * lam ≤ (rotCW θ p) 0 ∧ (rotCW θ p) 0 ≤ (i + 16 : ℝ) * lam := by
  have hpc := mem_multiTileNeighborhood_coords hlam hp
  have hs_le : (14 : ℝ) ≤ (s : ℝ) ∧ (s : ℝ) ≤ 15 := by
    rcases (by simpa using hs : s = 14 ∨ s = 15) with rfl | rfl <;> norm_num
  exact ⟨le_trans (mul_le_mul_of_nonneg_right (by push_cast; linarith) hlam.le) hpc.1,
    le_trans hpc.2.1 (mul_le_mul_of_nonneg_right (by push_cast; linarith) hlam.le)⟩

/-- Distance upper bound between points in `s`-separated (`s ∈ {14, 15}`) `3 × 3`
neighborhoods. -/
theorem dist_multiTileNbr_sep14_le {shift : Bool} {ε θ lam : ℝ}
    (hε0 : 0 < ε) (hlam : 0 < lam) {i j : ℤ} {s : ℕ}
    (hs : s ∈ ({14, 15} : Finset ℕ)) {p₁ p₂ : EuclideanSpace ℝ (Fin 2)}
    (hp₁ : p₁ ∈ multiTileNeighborhood shift ε θ lam i j)
    (hp₂ : p₂ ∈ multiTileNeighborhood shift ε θ lam (i + s) j) :
    dist p₁ p₂ ≤ lam * (18 + 9 * ε / 14) := by
  have hp₁c := mem_multiTileNeighborhood_coords hlam hp₁
  obtain ⟨hlo, hhi⟩ := rotCW_zero_sep14_nbr hlam hs hp₂
  exact dist_le_of_rotCW_bound_multi hε0.le hlam (by norm_num : (1 : ℝ) ≤ 18)
    (by norm_num : (0 : ℝ) ≤ 3) (abs_le.mpr ⟨by linarith, by linarith⟩)
    (abs_rotCW_one_nbr_nbr_multi hlam hp₁ hp₂) (by norm_num)

/-- Distance lower bound `13 * lam ≤ dist u v` for `s`-separated (`s ∈ {14, 15}`) tiles. -/
theorem le_dist_multiTile_sep14 {shift : Bool} {ε θ lam : ℝ} (hlam : 0 < lam)
    {i j : ℤ} {s : ℕ} (hs : s ∈ ({14, 15} : Finset ℕ))
    {u v : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ multiTile shift ε θ lam i j) (hv : v ∈ multiTile shift ε θ lam (i + s) j) :
    13 * lam ≤ dist u v := by
  have huc := (mem_multiTile_iff hlam).mp hu
  have hvc := (mem_multiTile_iff hlam).mp hv
  have hs_le : (14 : ℝ) ≤ (s : ℝ) := by
    rcases (by simpa using hs : s = 14 ∨ s = 15) with rfl | rfl <;> norm_num
  have hvx : (i + 13 : ℝ) * lam ≤ (rotCW θ v) 0 :=
    le_trans (mul_le_mul_of_nonneg_right (by push_cast; linarith) hlam.le) hvc.1
  have hdx : 13 * lam ≤ (rotCW θ v) 0 - (rotCW θ u) 0 := by linarith
  rw [← dist_rotCW θ u v, dist_comm, dist_eq_sqrt_sq_multi]
  have h1 : (13 * lam) ^ 2 ≤ ((rotCW θ v) 0 - (rotCW θ u) 0) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hdx 2
  exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ((rotCW θ v) 1 - (rotCW θ u) 1)])

end MultiTiles

/-! ### Multichromatic spanner construction (`μ = 14`, `s ∈ {14, 15}`) -/

section MultiConstruction

/-- Union of all color classes in a `k`-partite planar point family `P`. -/
@[expose] def multiPointUnion {k : ℕ} [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    (P : Fin k → Finset (EuclideanSpace ℝ (Fin 2))) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  Finset.univ.biUnion P

/-- Color index of `x` in `P` (unique when `P` is pairwise disjoint). -/
noncomputable def multiColorOf {k : ℕ} (P : Fin k → Finset (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) : ℕ :=
  @dite ℕ (∃ α : Fin k, x ∈ P α) (Classical.propDecidable _)
    (fun h => (Classical.choose h).1) (fun _ => 0)

theorem multiColorOf_eq_of_mem {k : ℕ}
    {P : Fin k → Finset (EuclideanSpace ℝ (Fin 2))}
    (hdisj : Pairwise (Disjoint on P)) {α : Fin k}
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ P α) :
    multiColorOf P x = α.1 := by
  have hex : ∃ β : Fin k, x ∈ P β := ⟨α, hx⟩
  dsimp [multiColorOf]
  rw [dite_eq_left hex]
  have hβ := Classical.choose_spec hex
  by_contra hne
  exact Finset.disjoint_left.mp (hdisj (Fin.val_ne_iff.mp hne)) hβ hx

theorem multi_adj_of_colorOf_ne {k : ℕ} [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    {P : Fin k → Finset (EuclideanSpace ℝ (Fin 2))}
    (hdisj : Pairwise (Disjoint on P)) {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ multiPointUnion P) (hy : y ∈ multiPointUnion P)
    (hne : multiColorOf P x ≠ multiColorOf P y) :
    (multipartitePointGraph P).Adj x y := by
  rw [multiPointUnion, Finset.mem_biUnion] at hx hy
  obtain ⟨α, _, hα⟩ := hx
  obtain ⟨β, _, hβ⟩ := hy
  have hαβ : α ≠ β := fun h =>
    hne (by rw [multiColorOf_eq_of_mem hdisj hα, multiColorOf_eq_of_mem hdisj hβ, h])
  have hxy : x ≠ y := fun h => hne (by rw [h])
  rw [multipartitePointGraph_adj]
  exact ⟨hxy, α, β, hαβ, hα, hβ⟩

/-- Points of `U` in the closed tile `multiTile shift ε θ lam i j`. -/
noncomputable def multiTilePts (U : Finset (EuclideanSpace ℝ (Fin 2))) (ε : ℝ)
    (shift : Bool) (θ lam : ℝ) (i j : ℤ) : Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical
  exact U.filter (· ∈ multiTile shift ε θ lam i j)

/-- Points of `U` in the `3 × 3` neighborhood `multiTileNeighborhood shift ε θ lam i j`. -/
noncomputable def multiNeighborhoodPts (U : Finset (EuclideanSpace ℝ (Fin 2))) (ε : ℝ)
    (shift : Bool) (θ lam : ℝ) (i j : ℤ) : Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical
  exact U.filter (· ∈ multiTileNeighborhood shift ε θ lam i j)

theorem mem_multiTilePts_iff {U : Finset (EuclideanSpace ℝ (Fin 2))} {ε : ℝ}
    {shift : Bool} {θ lam : ℝ} {i j : ℤ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ multiTilePts U ε shift θ lam i j ↔ x ∈ U ∧ x ∈ multiTile shift ε θ lam i j := by
  classical
  simp [multiTilePts]

theorem mem_multiNeighborhoodPts_iff {U : Finset (EuclideanSpace ℝ (Fin 2))} {ε : ℝ}
    {shift : Bool} {θ lam : ℝ} {i j : ℤ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ multiNeighborhoodPts U ε shift θ lam i j ↔
      x ∈ U ∧ x ∈ multiTileNeighborhood shift ε θ lam i j := by
  classical
  simp [multiNeighborhoodPts]

theorem multiTilePts_subset_nbrPts (U : Finset (EuclideanSpace ℝ (Fin 2))) (ε : ℝ)
    (shift : Bool) (θ lam : ℝ) (i j : ℤ) :
    multiTilePts U ε shift θ lam i j ⊆ multiNeighborhoodPts U ε shift θ lam i j := by
  intro x hx
  rw [mem_multiTilePts_iff] at hx
  exact mem_multiNeighborhoodPts_iff.mpr
    ⟨hx.1, subset_multiTileNeighborhood shift ε θ lam i j hx.2⟩

/-- Monochromaticity of a finite point set with respect to `multiColorOf P`. -/
@[expose] def multiIsMono {k : ℕ} (P : Fin k → Finset (EuclideanSpace ℝ (Fin 2)))
    (A : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, multiColorOf P x = multiColorOf P y

theorem exists_ne_multiColor_of_not_isMono {k : ℕ}
    {P : Fin k → Finset (EuclideanSpace ℝ (Fin 2))}
    {A : Finset (EuclideanSpace ℝ (Fin 2))} (hnot : ¬ multiIsMono P A) (c : ℕ) :
    (A.filter (fun y => multiColorOf P y ≠ c)).Nonempty := by
  obtain ⟨x, hx, y, hy, hxy⟩ := by dsimp [multiIsMono] at hnot; push Not at hnot; exact hnot
  by_cases hxc : multiColorOf P x = c
  · exact ⟨y, Finset.mem_filter.mpr ⟨hy, by rw [← hxc]; exact hxy.symm⟩⟩
  · exact ⟨x, Finset.mem_filter.mpr ⟨hx, hxc⟩⟩

/-- Element of nonempty `s` minimizing `f`. -/
noncomputable def multiMinBy {α : Type*} (s : Finset α) (f : α → ℝ)
    (hs : s.Nonempty) : α :=
  Classical.choose (Finset.exists_min_image s f hs)

theorem multiMinBy_mem {α : Type*} (s : Finset α) (f : α → ℝ) (hs : s.Nonempty) :
    multiMinBy s f hs ∈ s :=
  (Classical.choose_spec (Finset.exists_min_image s f hs)).1

theorem multiMinBy_le {α : Type*} (s : Finset α) (f : α → ℝ) (hs : s.Nonempty)
    {y : α} (hy : y ∈ s) : f (multiMinBy s f hs) ≤ f y :=
  (Classical.choose_spec (Finset.exists_min_image s f hs)).2 y hy

/-- Element of nonempty `s` maximizing `f`. -/
noncomputable def multiMaxBy {α : Type*} (s : Finset α) (f : α → ℝ)
    (hs : s.Nonempty) : α :=
  Classical.choose (Finset.exists_max_image s f hs)

theorem multiMaxBy_mem {α : Type*} (s : Finset α) (f : α → ℝ) (hs : s.Nonempty) :
    multiMaxBy s f hs ∈ s :=
  (Classical.choose_spec (Finset.exists_max_image s f hs)).1

theorem le_multiMaxBy {α : Type*} (s : Finset α) (f : α → ℝ) (hs : s.Nonempty)
    {y : α} (hy : y ∈ s) : f y ≤ f (multiMaxBy s f hs) :=
  (Classical.choose_spec (Finset.exists_max_image s f hs)).2 y hy

/-- At most 4 closed tile indices `(i, j)` that can contain `x` at `(ε, θ, lam, shift)`. -/
noncomputable def multiTileCodes (ε θ lam : ℝ) (shift : Bool)
    (x : EuclideanSpace ℝ (Fin 2)) : Finset (ℤ × ℤ) :=
  let ix := Int.floor ((rotCW θ x) 0 / lam)
  let iy := (rotCW θ x) 1 / (delta ε * lam)
  let jSet := if shift then Finset.Icc (Int.floor (iy + 1 / 2) - 1) (Int.floor (iy + 1 / 2))
    else Finset.Icc (Int.floor iy) (Int.floor iy + 1)
  Finset.Icc ix (ix + 1) ×ˢ jSet

theorem multiTileCodes_def (ε θ lam : ℝ) (shift : Bool)
    (x : EuclideanSpace ℝ (Fin 2)) :
    multiTileCodes ε θ lam shift x =
      (let ix := Int.floor ((rotCW θ x) 0 / lam)
      let iy := (rotCW θ x) 1 / (delta ε * lam)
      let jSet := if shift then Finset.Icc (Int.floor (iy + 1 / 2) - 1) (Int.floor (iy + 1 / 2))
        else Finset.Icc (Int.floor iy) (Int.floor iy + 1)
      Finset.Icc ix (ix + 1) ×ˢ jSet) := by
  rfl

theorem card_multiTileCodes_le (ε θ lam : ℝ) (shift : Bool)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (multiTileCodes ε θ lam shift x).card ≤ 4 := by
  dsimp [multiTileCodes]
  rw [Finset.card_product]
  have hx : (Finset.Icc (Int.floor ((rotCW θ x) 0 / lam))
      (Int.floor ((rotCW θ x) 0 / lam) + 1)).card = 2 := by
    rw [Int.card_Icc]; omega
  have hy : ((if shift then Finset.Icc
        (Int.floor ((rotCW θ x) 1 / (delta ε * lam) + 1 / 2) - 1)
        (Int.floor ((rotCW θ x) 1 / (delta ε * lam) + 1 / 2))
      else Finset.Icc (Int.floor ((rotCW θ x) 1 / (delta ε * lam)))
        (Int.floor ((rotCW θ x) 1 / (delta ε * lam)) + 1))).card = 2 := by
    cases shift
    · simp [Int.card_Icc]; omega
    · simp [Int.card_Icc]
  rw [hx, hy]

theorem mem_multiTileCodes_of_mem {ε : ℝ} (hε0 : 0 < ε) {θ lam : ℝ} (hlam : 0 < lam)
    {shift : Bool} {i j : ℤ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ multiTile shift ε θ lam i j) :
    (i, j) ∈ multiTileCodes ε θ lam shift x := by
  rw [mem_multiTile_iff hlam] at hx
  have hδlam : 0 < delta ε * lam := mul_pos (delta_pos hε0) hlam
  dsimp [multiTileCodes]
  rw [Finset.mem_product, Finset.mem_Icc]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have h1 : (rotCW θ x) 0 / lam ≤ (i : ℝ) := (div_le_iff₀ hlam).mpr hx.2.1
    have hfl : (Int.floor ((rotCW θ x) 0 / lam) : ℝ) ≤ (i : ℝ) :=
      (Int.floor_le _).trans h1
    exact Int.cast_le.mp hfl
  · have h1 : (i - 1 : ℝ) ≤ (rotCW θ x) 0 / lam := (le_div_iff₀ hlam).mpr hx.1
    have hlt := Int.lt_floor_add_one ((rotCW θ x) 0 / lam)
    have hi : i < Int.floor ((rotCW θ x) 0 / lam) + 2 := by
      exact_mod_cast (by linarith : (i : ℝ) < (Int.floor ((rotCW θ x) 0 / lam) : ℝ) + 2)
    omega
  · cases shift <;> simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_Icc] at hx ⊢
    · have h1 : (j - 1 : ℝ) ≤ (rotCW θ x) 1 / (delta ε * lam) :=
        (le_div_iff₀ hδlam).mpr (by linarith)
      have h2 : (rotCW θ x) 1 / (delta ε * lam) ≤ (j : ℝ) :=
        (div_le_iff₀ hδlam).mpr (by linarith)
      have hfl := Int.floor_le ((rotCW θ x) 1 / (delta ε * lam))
      have hlt := Int.lt_floor_add_one ((rotCW θ x) 1 / (delta ε * lam))
      have hlo : Int.floor ((rotCW θ x) 1 / (delta ε * lam)) ≤ j :=
        by exact_mod_cast hfl.trans h2
      have hhi : j < Int.floor ((rotCW θ x) 1 / (delta ε * lam)) + 2 := by
        exact_mod_cast (by linarith :
          (j : ℝ) < (Int.floor ((rotCW θ x) 1 / (delta ε * lam)) : ℝ) + 2)
      omega
    · have h1 : ((j : ℝ) - 1 / 2) ≤ (rotCW θ x) 1 / (delta ε * lam) :=
        (le_div_iff₀ hδlam).mpr (by linarith)
      have h2 : (rotCW θ x) 1 / (delta ε * lam) ≤ ((j : ℝ) + 1 / 2) :=
        (div_le_iff₀ hδlam).mpr (by linarith)
      have hfl := Int.floor_le ((rotCW θ x) 1 / (delta ε * lam) + 1 / 2)
      have hlt := Int.lt_floor_add_one ((rotCW θ x) 1 / (delta ε * lam) + 1 / 2)
      have hlo : Int.floor ((rotCW θ x) 1 / (delta ε * lam) + 1 / 2) - 1 ≤ j := by
        exact_mod_cast (by push_cast; linarith :
          ((Int.floor ((rotCW θ x) 1 / (delta ε * lam) + 1 / 2) - 1 : ℤ) : ℝ) ≤ (j : ℝ))
      have hhi : j < Int.floor ((rotCW θ x) 1 / (delta ε * lam) + 1 / 2) + 1 := by
        exact_mod_cast (by linarith :
          (j : ℝ) < (Int.floor ((rotCW θ x) 1 / (delta ε * lam) + 1 / 2) : ℝ) + 1)
      omega

/-- Finite set of active tile indices `(i, j)` containing at least one point of `U`. -/
noncomputable def multiActiveIdxs (U : Finset (EuclideanSpace ℝ (Fin 2))) (ε : ℝ)
    (shift : Bool) (θ lam : ℝ) : Finset (ℤ × ℤ) := by
  classical
  exact (U.biUnion (multiTileCodes ε θ lam shift)).filter
    fun idx => (multiTilePts U ε shift θ lam idx.1 idx.2).Nonempty

theorem mem_multiActiveIdxs_iff {U : Finset (EuclideanSpace ℝ (Fin 2))} {ε : ℝ}
    (hε0 : 0 < ε) {shift : Bool} {θ lam : ℝ} (hlam : 0 < lam) {i j : ℤ} :
    (i, j) ∈ multiActiveIdxs U ε shift θ lam ↔ (multiTilePts U ε shift θ lam i j).Nonempty := by
  classical
  dsimp [multiActiveIdxs]
  rw [Finset.mem_filter, Finset.mem_biUnion]
  refine ⟨fun h => h.2, ?_⟩
  rintro ⟨x, hx⟩
  have hx' := mem_multiTilePts_iff.mp hx
  exact ⟨⟨x, hx'.1, mem_multiTileCodes_of_mem hε0 hlam hx'.2⟩, ⟨x, hx⟩⟩

theorem card_multiActiveIdxs_le (U : Finset (EuclideanSpace ℝ (Fin 2))) (ε : ℝ)
    (shift : Bool) (θ lam : ℝ) : (multiActiveIdxs U ε shift θ lam).card ≤ 4 * U.card := by
  classical
  refine (Finset.card_filter_le _ _).trans (Finset.card_biUnion_le.trans ?_)
  calc ∑ x ∈ U, (multiTileCodes ε θ lam shift x).card
      ≤ ∑ _ ∈ U, 4 := Finset.sum_le_sum fun x _ => card_multiTileCodes_le ε θ lam shift x
    _ = 4 * U.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Finite range of scale exponents `p` for `μ = 14` determined by pairwise distances in `U`. -/
noncomputable def multiScaleRange (U : Finset (EuclideanSpace ℝ (Fin 2))) : Finset ℤ := by
  classical
  exact (
    let offDiag := (U ×ˢ U).filter (fun q => ¬ q.1 = q.2)
    if h : offDiag.Nonempty then
      let qMin := multiMinBy offDiag (fun q => dist q.1 q.2) h
      let qMax := multiMaxBy offDiag (fun q => dist q.1 q.2) h
      Finset.Icc (Int.floor (Real.log (dist qMin.1 qMin.2 / 17) / Real.log (scaleBase 14)) - 1)
        (Int.ceil (Real.log (dist qMax.1 qMax.2) / Real.log (scaleBase 14)) + 1)
    else ∅)

theorem mem_multiScaleRange_of_separated {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {U : Finset (EuclideanSpace ℝ (Fin 2))} {shift : Bool} {θ : ℝ} {p i j : ℤ} {s : ℕ}
    (hs : s ∈ ({14, 15} : Finset ℕ)) {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ multiTilePts U ε shift θ (scaleFactor 14 p) i j)
    (hy : y ∈ multiTilePts U ε shift θ (scaleFactor 14 p) (i + s) j) :
    p ∈ multiScaleRange U := by
  classical
  let lam := scaleFactor 14 p
  have hlam : 0 < lam := scaleFactor_pos 14 p
  obtain ⟨hxU, hxT⟩ := mem_multiTilePts_iff.mp hx
  obtain ⟨hyU, hyT⟩ := mem_multiTilePts_iff.mp hy
  have hdist_lo : 13 * lam ≤ dist x y := le_dist_multiTile_sep14 hlam hs hxT hyT
  have hxy_ne : x ≠ y := fun h => by subst h; rw [dist_self] at hdist_lo; linarith
  have hxTc := (mem_multiTile_iff hlam).mp hxT
  have hyTc := (mem_multiTile_iff hlam).mp hyT
  have hs_le : (14 : ℝ) ≤ (s : ℝ) ∧ (s : ℝ) ≤ 15 := by
    rcases (by simpa using hs : s = 14 ∨ s = 15) with rfl | rfl <;> norm_num
  have hy0_lo : (i + 13 : ℝ) * lam ≤ (rotCW θ y) 0 :=
    le_trans (mul_le_mul_of_nonneg_right (by push_cast; linarith) hlam.le) hyTc.1
  have hy0_hi : (rotCW θ y) 0 ≤ (i + 15 : ℝ) * lam :=
    le_trans hyTc.2.1 (mul_le_mul_of_nonneg_right (by push_cast; linarith) hlam.le)
  have hdx : |(rotCW θ x) 0 - (rotCW θ y) 0| ≤ 16 * lam := abs_le.mpr ⟨by linarith, by linarith⟩
  have hdy : |(rotCW θ x) 1 - (rotCW θ y) 1| ≤ 1 * delta ε * lam := by
    cases shift <;> simp only [Bool.false_eq_true, ↓reduceIte] at hxTc hyTc <;>
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hbox := dist_le_of_rotCW_bound_multi (C := 16 + ε / 14) hε0.le hlam
    (by norm_num : (1 : ℝ) ≤ 16) zero_le_one hdx hdy (by ring)
  have hdist_hi : dist x y < 17 * lam := by nlinarith
  dsimp [multiScaleRange]
  split_ifs with hoff
  · rw [Finset.mem_Icc]
    have hmem_off : (x, y) ∈ (U ×ˢ U).filter (fun q => ¬ q.1 = q.2) :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxU, hyU⟩, hxy_ne⟩
    let qMin := multiMinBy ((U ×ˢ U).filter (fun q => ¬ q.1 = q.2)) (fun q => dist q.1 q.2) hoff
    let qMax := multiMaxBy ((U ×ˢ U).filter (fun q => ¬ q.1 = q.2)) (fun q => dist q.1 q.2) hoff
    have hqMin_pos : 0 < dist qMin.1 qMin.2 :=
      dist_pos.mpr (Finset.mem_filter.mp (multiMinBy_mem _ _ hoff)).2
    have hqMin_le : dist qMin.1 qMin.2 ≤ dist x y :=
      multiMinBy_le _ (fun q => dist q.1 q.2) hoff hmem_off
    have hqMax_ge : dist x y ≤ dist qMax.1 qMax.2 :=
      le_multiMaxBy _ (fun q => dist q.1 q.2) hoff hmem_off
    have hlogγ : 0 < Real.log (scaleBase 14) := Real.log_pos (scaleBase_gt_one 14)
    have hlam_exp : lam = Real.exp ((p : ℝ) * Real.log (scaleBase 14)) := by
      dsimp [lam]; rw [scaleFactor_zpow, ← Real.rpow_intCast,
        Real.rpow_def_of_pos (scaleBase_pos 14), mul_comm]
    constructor
    · have hlt : Real.log (dist qMin.1 qMin.2 / 17) / Real.log (scaleBase 14) < (p : ℝ) := by
        rw [div_lt_iff₀ hlogγ, ← Real.exp_lt_exp, ← hlam_exp,
          Real.exp_log (div_pos hqMin_pos (by norm_num))]
        linarith
      have hfl := Int.floor_le (Real.log (dist qMin.1 qMin.2 / 17) / Real.log (scaleBase 14))
      have hltZ : Int.floor (Real.log (dist qMin.1 qMin.2 / 17) / Real.log (scaleBase 14)) < p :=
        Int.cast_lt.mp (hfl.trans_lt hlt)
      dsimp only [qMin] at hltZ; omega
    · have hle : (p : ℝ) ≤ Real.log (dist qMax.1 qMax.2) / Real.log (scaleBase 14) := by
        rw [le_div_iff₀ hlogγ, ← Real.exp_le_exp, ← hlam_exp, Real.exp_log (by linarith)]
        linarith
      have hceil := Int.le_ceil (Real.log (dist qMax.1 qMax.2) / Real.log (scaleBase 14))
      have hleZ : p ≤ Int.ceil (Real.log (dist qMax.1 qMax.2) / Real.log (scaleBase 14)) :=
        Int.cast_le.mp (hle.trans hceil)
      dsimp only [qMax] at hleZ; omega
  · exfalso; exact hoff ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxU, hyU⟩, hxy_ne⟩⟩

/-- Type-1 edges (Cases 1–2) added for `s`-separated tiles `(i, j)` and `(i + s, j)` at `μ = 14`. -/
noncomputable def multiPairType1Edges {k : ℕ} [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    (P : Fin k → Finset (EuclideanSpace ℝ (Fin 2))) (ε : ℝ)
    (shift : Bool) (θ : ℝ) (p i j : ℤ) (s : ℕ) : Finset (Sym2 (EuclideanSpace ℝ (Fin 2))) := by
  classical
  exact (
    let U := multiPointUnion P
    let lam := scaleFactor 14 p
    let T₁ := multiTilePts U ε shift θ lam i j
    let T₂ := multiTilePts U ε shift θ lam (i + s) j
    let N₁ := multiNeighborhoodPts U ε shift θ lam i j
    let N₂ := multiNeighborhoodPts U ε shift θ lam (i + s) j
    let fX : EuclideanSpace ℝ (Fin 2) → ℝ := fun q => (rotCW θ q) 0
    if h : T₁.Nonempty ∧ T₂.Nonempty then
      have hN1 : N₁.Nonempty := h.1.mono (multiTilePts_subset_nbrPts U ε shift θ lam i j)
      have hN2 : N₂.Nonempty := h.2.mono (multiTilePts_subset_nbrPts U ε shift θ lam (i + s) j)
      if h1 : multiIsMono P N₁ ∧ multiIsMono P N₂ then
        let rStar := multiMaxBy N₁ fX hN1
        let bStar := multiMinBy N₂ fX hN2
        if multiColorOf P rStar = multiColorOf P bStar then ∅
        else (T₁.image fun r => s(r, bStar)) ∪ (T₂.image fun b => s(rStar, b)) ∪ {s(rStar, bStar)}
      else if h2L : multiIsMono P N₁ ∧ ¬ multiIsMono P N₂ then
        let r₀ := multiMaxBy T₁ fX h.1
        have hN2' := exists_ne_multiColor_of_not_isMono h2L.2 (multiColorOf P r₀)
        let vStar := multiMinBy (N₂.filter fun y => multiColorOf P y ≠ multiColorOf P r₀) fX hN2'
        T₁.image fun r => s(r, vStar)
      else if h2R : ¬ multiIsMono P N₁ ∧ multiIsMono P N₂ then
        let b₀ := multiMinBy T₂ fX h.2
        have hN1' := exists_ne_multiColor_of_not_isMono h2R.1 (multiColorOf P b₀)
        let uStar := multiMaxBy (N₁.filter fun x => multiColorOf P x ≠ multiColorOf P b₀) fX hN1'
        T₂.image fun b => s(uStar, b)
      else ∅
    else ∅)

/-- Type-2 edges (Case 3) added for `s`-separated tiles `(i, j)` and `(i + s, j)` at `μ = 14`. -/
noncomputable def multiPairType2Edges {k : ℕ} [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    (P : Fin k → Finset (EuclideanSpace ℝ (Fin 2))) (ε : ℝ)
    (shift : Bool) (θ : ℝ) (p i j : ℤ) (s : ℕ) : Finset (Sym2 (EuclideanSpace ℝ (Fin 2))) := by
  classical
  exact (
    let U := multiPointUnion P
    let lam := scaleFactor 14 p
    let T₁ := multiTilePts U ε shift θ lam i j
    let T₂ := multiTilePts U ε shift θ lam (i + s) j
    let N₁ := multiNeighborhoodPts U ε shift θ lam i j
    let N₂ := multiNeighborhoodPts U ε shift θ lam (i + s) j
    let fX : EuclideanSpace ℝ (Fin 2) → ℝ := fun q => (rotCW θ q) 0
    if h : T₁.Nonempty ∧ T₂.Nonempty then
      have hN1 : N₁.Nonempty := h.1.mono (multiTilePts_subset_nbrPts U ε shift θ lam i j)
      have hN2 : N₂.Nonempty := h.2.mono (multiTilePts_subset_nbrPts U ε shift θ lam (i + s) j)
      if h3 : ¬ multiIsMono P N₁ ∧ ¬ multiIsMono P N₂ then
        let r₁ := multiMaxBy N₁ fX hN1
        have hN1' := exists_ne_multiColor_of_not_isMono h3.1 (multiColorOf P r₁)
        let b₁ := multiMaxBy (N₁.filter fun x => multiColorOf P x ≠ multiColorOf P r₁) fX hN1'
        have hN2a := exists_ne_multiColor_of_not_isMono h3.2 (multiColorOf P r₁)
        have hN2b := exists_ne_multiColor_of_not_isMono h3.2 (multiColorOf P b₁)
        let u₂ := multiMinBy (N₂.filter fun y => multiColorOf P y ≠ multiColorOf P r₁) fX hN2a
        let v₂ := multiMinBy (N₂.filter fun y => multiColorOf P y ≠ multiColorOf P b₁) fX hN2b
        {s(r₁, u₂), s(b₁, v₂)}
      else ∅
    else ∅)

/-- Total edges (Cases 0–3) contributed by `s`-separated tiles `(i, j)` and `(i + s, j)` at
`μ = 14`. -/
noncomputable def multiPairEdges {k : ℕ} [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    (P : Fin k → Finset (EuclideanSpace ℝ (Fin 2))) (ε : ℝ)
    (shift : Bool) (θ : ℝ) (p i j : ℤ) (s : ℕ) : Finset (Sym2 (EuclideanSpace ℝ (Fin 2))) :=
  multiPairType1Edges P ε shift θ p i j s ∪ multiPairType2Edges P ε shift θ p i j s

theorem multiPairEdges_def {k : ℕ} [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    (P : Fin k → Finset (EuclideanSpace ℝ (Fin 2))) (ε : ℝ)
    (shift : Bool) (θ : ℝ) (p i j : ℤ) (s : ℕ) :
    multiPairEdges P ε shift θ p i j s =
      multiPairType1Edges P ε shift θ p i j s ∪ multiPairType2Edges P ε shift θ p i j s := by
  rfl

/-- Finite edge set of the planar multichromatic `(3 + ε)`-spanner `multiSpanner P ε`. -/
noncomputable def multiSpannerEdgeFinset {k : ℕ}
    (P : Fin k → Finset (EuclideanSpace ℝ (Fin 2))) (ε : ℝ) :
    Finset (Sym2 (EuclideanSpace ℝ (Fin 2))) := by
  classical
  exact if Pairwise (Disjoint on P) then
    let U := multiPointUnion P
    (angleSet ε 14).biUnion fun θ =>
      (Finset.univ : Finset Bool).biUnion fun shift =>
        (multiScaleRange U).biUnion fun p =>
          (multiActiveIdxs U ε shift θ (scaleFactor 14 p)).biUnion fun idx =>
            ({14, 15} : Finset ℕ).biUnion fun s =>
              multiPairEdges P ε shift θ p idx.1 idx.2 s
  else ∅

/-- The planar multichromatic `(3 + ε)`-spanner on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def multiSpanner {k : ℕ}
    (P : Fin k → Finset (EuclideanSpace ℝ (Fin 2))) (ε : ℝ) :
    SimpleGraph (EuclideanSpace ℝ (Fin 2)) :=
  SimpleGraph.fromEdgeSet (multiSpannerEdgeFinset P ε : Set (Sym2 (EuclideanSpace ℝ (Fin 2))))

theorem multiSpanner_def {k : ℕ}
    (P : Fin k → Finset (EuclideanSpace ℝ (Fin 2))) (ε : ℝ) :
    multiSpanner P ε =
      SimpleGraph.fromEdgeSet
        (multiSpannerEdgeFinset P ε : Set (Sym2 (EuclideanSpace ℝ (Fin 2)))) := by
  rfl

private theorem multiPairEdges_endpoints {k : ℕ} [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    {P : Fin k → Finset (EuclideanSpace ℝ (Fin 2))} {ε : ℝ} {shift : Bool} {θ : ℝ}
    {p i j : ℤ} {s : ℕ} {e : Sym2 (EuclideanSpace ℝ (Fin 2))}
    (he : e ∈ multiPairEdges P ε shift θ p i j s) :
    ∃ x y, e = s(x, y) ∧ x ∈ multiPointUnion P ∧ y ∈ multiPointUnion P ∧
      multiColorOf P x ≠ multiColorOf P y := by
  classical
  set U := multiPointUnion P
  set lam := scaleFactor 14 p
  set T₁ := multiTilePts U ε shift θ lam i j
  set T₂ := multiTilePts U ε shift θ lam (i + s) j
  set N₁ := multiNeighborhoodPts U ε shift θ lam i j
  set N₂ := multiNeighborhoodPts U ε shift θ lam (i + s) j
  have hT1N1 : ∀ x ∈ T₁, x ∈ N₁ := fun x hx => multiTilePts_subset_nbrPts U ε shift θ lam i j hx
  have hT2N2 : ∀ y ∈ T₂, y ∈ N₂ :=
    fun y hy => multiTilePts_subset_nbrPts U ε shift θ lam (i + s) j hy
  have hN1U : ∀ x ∈ N₁, x ∈ U := fun x hx => (mem_multiNeighborhoodPts_iff.mp hx).1
  have hN2U : ∀ y ∈ N₂, y ∈ U := fun y hy => (mem_multiNeighborhoodPts_iff.mp hy).1
  rcases Finset.mem_union.mp he with he1 | he2
  · dsimp [multiPairType1Edges] at he1
    split_ifs at he1 with h h1 hcol h2L h2R <;>
      try exact absurd he1 (Finset.notMem_empty _)
    · have hN1 : N₁.Nonempty := h.1.mono (multiTilePts_subset_nbrPts U ε shift θ lam i j)
      have hN2 : N₂.Nonempty := h.2.mono (multiTilePts_subset_nbrPts U ε shift θ lam (i + s) j)
      set rStar := multiMaxBy N₁ (fun q => (rotCW θ q) 0) hN1
      set bStar := multiMinBy N₂ (fun q => (rotCW θ q) 0) hN2
      have hrStar : rStar ∈ N₁ := multiMaxBy_mem N₁ _ hN1
      have hbStar : bStar ∈ N₂ := multiMinBy_mem N₂ _ hN2
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at he1
      rcases he1 with (⟨r, hr, rfl⟩ | ⟨b, hb, rfl⟩) | rfl
      · exact ⟨r, bStar, rfl, hN1U r (hT1N1 r hr), hN2U bStar hbStar,
          by rw [h1.1 r (hT1N1 r hr) rStar hrStar]; exact hcol⟩
      · exact ⟨rStar, b, rfl, hN1U rStar hrStar, hN2U b (hT2N2 b hb),
          by rw [h1.2 b (hT2N2 b hb) bStar hbStar]; exact hcol⟩
      · exact ⟨rStar, bStar, rfl, hN1U rStar hrStar, hN2U bStar hbStar, hcol⟩
    · simp only [Finset.mem_image] at he1
      obtain ⟨r, hr, rfl⟩ := he1
      set r₀ := multiMaxBy T₁ (fun q => (rotCW θ q) 0) h.1
      have hr₀ : r₀ ∈ N₁ := hT1N1 r₀ (multiMaxBy_mem T₁ _ h.1)
      have hvStar := Finset.mem_filter.mp (multiMinBy_mem _ (fun q => (rotCW θ q) 0)
        (exists_ne_multiColor_of_not_isMono h2L.2 (multiColorOf P r₀)))
      exact ⟨r, _, rfl, hN1U r (hT1N1 r hr), hN2U _ hvStar.1,
        by rw [h2L.1 r (hT1N1 r hr) r₀ hr₀]; exact hvStar.2.symm⟩
    · simp only [Finset.mem_image] at he1
      obtain ⟨b, hb, rfl⟩ := he1
      set b₀ := multiMinBy T₂ (fun q => (rotCW θ q) 0) h.2
      have hb₀ : b₀ ∈ N₂ := hT2N2 b₀ (multiMinBy_mem T₂ _ h.2)
      have huStar := Finset.mem_filter.mp (multiMaxBy_mem _ (fun q => (rotCW θ q) 0)
        (exists_ne_multiColor_of_not_isMono h2R.1 (multiColorOf P b₀)))
      exact ⟨_, b, rfl, hN1U _ huStar.1, hN2U b (hT2N2 b hb),
        by rw [h2R.2 b (hT2N2 b hb) b₀ hb₀]; exact huStar.2⟩
  · dsimp [multiPairType2Edges] at he2
    split_ifs at he2 with h h3 <;> try exact absurd he2 (Finset.notMem_empty _)
    have hN1 : N₁.Nonempty := h.1.mono (multiTilePts_subset_nbrPts U ε shift θ lam i j)
    set r₁ := multiMaxBy N₁ (fun q => (rotCW θ q) 0) hN1
    have hr₁ : r₁ ∈ N₁ := multiMaxBy_mem N₁ _ hN1
    have hN1' := exists_ne_multiColor_of_not_isMono h3.1 (multiColorOf P r₁)
    have hb₁ := Finset.mem_filter.mp (multiMaxBy_mem _ (fun q => (rotCW θ q) 0) hN1')
    have hu₂ := Finset.mem_filter.mp (multiMinBy_mem _ (fun q => (rotCW θ q) 0)
      (exists_ne_multiColor_of_not_isMono h3.2 (multiColorOf P r₁)))
    have hv₂ := Finset.mem_filter.mp (multiMinBy_mem _ (fun q => (rotCW θ q) 0)
      (exists_ne_multiColor_of_not_isMono h3.2
        (multiColorOf P (multiMaxBy _ (fun q => (rotCW θ q) 0) hN1'))))
    simp only [Finset.mem_insert, Finset.mem_singleton] at he2
    rcases he2 with rfl | rfl
    · exact ⟨r₁, _, rfl, hN1U r₁ hr₁, hN2U _ hu₂.1, hu₂.2.symm⟩
    · exact ⟨_, _, rfl, hN1U _ hb₁.1, hN2U _ hv₂.1, hv₂.2.symm⟩

/-- Every edge of `multiSpanner P ε` lies in `multipartitePointGraph P`. -/
theorem multiSpanner_le {k : ℕ} (P : Fin k → Finset (EuclideanSpace ℝ (Fin 2))) (ε : ℝ) :
    multiSpanner P ε ≤ multipartitePointGraph P := by
  classical
  intro x y hxy
  rw [multiSpanner, SimpleGraph.fromEdgeSet_adj] at hxy
  dsimp [multiSpannerEdgeFinset] at hxy
  split_ifs at hxy with hdisj
  · have hmem := hxy.1
    simp only [Finset.mem_coe, Finset.mem_biUnion] at hmem
    obtain ⟨θ, _, shift, _, p, _, idx, _, s, _, he⟩ := hmem
    obtain ⟨a, b, hab, haU, hbU, hcol⟩ := multiPairEdges_endpoints he
    rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact multi_adj_of_colorOf_ne hdisj haU hbU hcol
    · exact multi_adj_of_colorOf_ne hdisj hbU haU hcol.symm
  · simp at hxy

/-- Finiteness instance for `(multiSpanner P ε).edgeSet`. -/
noncomputable scoped instance fintypeEdgeSetMultiSpanner {k : ℕ}
    (P : Fin k → Finset (EuclideanSpace ℝ (Fin 2))) (ε : ℝ) :
    Fintype (multiSpanner P ε).edgeSet := by
  classical
  refine Fintype.ofFinset ((multiSpannerEdgeFinset P ε).filter (fun e => ¬ e.IsDiag)) fun e => ?_
  induction e using Sym2.ind with
  | h u v =>
    rw [Finset.mem_filter, multiSpanner_def, SimpleGraph.mem_edgeSet, SimpleGraph.fromEdgeSet_adj]
    simp [and_comm]

theorem card_multiSpanner_edgeFinset_le_finset {k : ℕ}
    (P : Fin k → Finset (EuclideanSpace ℝ (Fin 2))) (ε : ℝ)
    [Fintype (multiSpanner P ε).edgeSet] :
    (multiSpanner P ε).edgeFinset.card ≤ (multiSpannerEdgeFinset P ε).card := by
  classical
  refine Finset.card_le_card fun e he => ?_
  induction e using Sym2.ind with
  | h u v =>
    rw [SimpleGraph.mem_edgeFinset, multiSpanner, SimpleGraph.mem_edgeSet,
      SimpleGraph.fromEdgeSet_adj] at he
    exact he.1

theorem card_multiSpannerEdgeFinset_le_sum {k : ℕ}
    (P : Fin k → Finset (EuclideanSpace ℝ (Fin 2))) (ε : ℝ) :
    (multiSpannerEdgeFinset P ε).card ≤
      ∑ θ ∈ angleSet ε 14, ∑ shift ∈ (Finset.univ : Finset Bool),
        ∑ p ∈ multiScaleRange (multiPointUnion P),
          ∑ idx ∈ multiActiveIdxs (multiPointUnion P) ε shift θ (scaleFactor 14 p),
            ∑ s ∈ ({14, 15} : Finset ℕ), (multiPairEdges P ε shift θ p idx.1 idx.2 s).card := by
  classical
  dsimp [multiSpannerEdgeFinset]
  split_ifs with hdisj
  · refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun θ _ => ?_)
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun shift _ => ?_)
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun p _ => ?_)
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun idx _ => ?_)
    exact Finset.card_biUnion_le
  · simp

theorem multiPairType1Edges_eq_empty_of_inactive {k : ℕ}
    (P : Fin k → Finset (EuclideanSpace ℝ (Fin 2))) (ε : ℝ)
    (shift : Bool) (θ : ℝ) (p i j : ℤ) (s : ℕ)
    (hnot : ¬ ((multiTilePts (multiPointUnion P) ε shift θ (scaleFactor 14 p) i j).Nonempty ∧
      (multiTilePts (multiPointUnion P) ε shift θ (scaleFactor 14 p) (i + s) j).Nonempty)) :
    multiPairType1Edges P ε shift θ p i j s = ∅ := by
  classical
  dsimp [multiPairType1Edges]
  exact dite_eq_right hnot

theorem multiPairType1Edges_case1_eq {k : ℕ}
    (P : Fin k → Finset (EuclideanSpace ℝ (Fin 2))) (ε : ℝ)
    (shift : Bool) (θ : ℝ) (p i j : ℤ) (s : ℕ)
    (hAct : (multiTilePts (multiPointUnion P) ε shift θ (scaleFactor 14 p) i j).Nonempty ∧
      (multiTilePts (multiPointUnion P) ε shift θ (scaleFactor 14 p) (i + s) j).Nonempty)
    (h1 : multiIsMono P
      (multiNeighborhoodPts (multiPointUnion P) ε shift θ (scaleFactor 14 p) i j))
    (h2 : multiIsMono P
      (multiNeighborhoodPts (multiPointUnion P) ε shift θ (scaleFactor 14 p) (i + s) j))
    (hcol : multiColorOf P (multiMaxBy
        (multiNeighborhoodPts (multiPointUnion P) ε shift θ (scaleFactor 14 p) i j)
        (fun q => (rotCW θ q) 0)
        (hAct.1.mono (multiTilePts_subset_nbrPts _ _ _ _ _ _ _))) ≠
      multiColorOf P (multiMinBy
        (multiNeighborhoodPts (multiPointUnion P) ε shift θ (scaleFactor 14 p) (i + s) j)
        (fun q => (rotCW θ q) 0)
        (hAct.2.mono (multiTilePts_subset_nbrPts _ _ _ _ _ _ _)))) :
    let U := multiPointUnion P
    let lam := scaleFactor 14 p
    let T₁ := multiTilePts U ε shift θ lam i j
    let T₂ := multiTilePts U ε shift θ lam (i + s) j
    let N₁ := multiNeighborhoodPts U ε shift θ lam i j
    let N₂ := multiNeighborhoodPts U ε shift θ lam (i + s) j
    let fX : EuclideanSpace ℝ (Fin 2) → ℝ := fun q => (rotCW θ q) 0
    let rStar := multiMaxBy N₁ fX (hAct.1.mono (multiTilePts_subset_nbrPts _ _ _ _ _ _ _))
    let bStar := multiMinBy N₂ fX (hAct.2.mono (multiTilePts_subset_nbrPts _ _ _ _ _ _ _))
    multiPairType1Edges P ε shift θ p i j s =
      (T₁.image fun r => s(r, bStar)) ∪ (T₂.image fun b => s(rStar, b)) ∪ {s(rStar, bStar)} := by
  classical
  dsimp [multiPairType1Edges]
  rw [dite_eq_left hAct, ite_eq_left ⟨h1, h2⟩, ite_eq_right hcol]

private theorem mem_multiPairType1Edges_case1 {k : ℕ}
    {P : Fin k → Finset (EuclideanSpace ℝ (Fin 2))} {ε : ℝ}
    {shift : Bool} {θ : ℝ} {p i j : ℤ} {s : ℕ}
    {u v rStar bStar : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ multiTilePts (multiPointUnion P) ε shift θ (scaleFactor 14 p) i j)
    (hv : v ∈ multiTilePts (multiPointUnion P) ε shift θ (scaleFactor 14 p) (i + s) j)
    (h1 : multiIsMono P
      (multiNeighborhoodPts (multiPointUnion P) ε shift θ (scaleFactor 14 p) i j))
    (h2 : multiIsMono P
      (multiNeighborhoodPts (multiPointUnion P) ε shift θ (scaleFactor 14 p) (i + s) j))
    (hcol_uv : multiColorOf P u ≠ multiColorOf P v)
    (hrStar_eq : rStar = multiMaxBy
      (multiNeighborhoodPts (multiPointUnion P) ε shift θ (scaleFactor 14 p) i j)
      (fun q => (rotCW θ q) 0)
      (Finset.Nonempty.mono (multiTilePts_subset_nbrPts _ _ _ _ _ _ _) ⟨u, hu⟩))
    (hbStar_eq : bStar = multiMinBy
      (multiNeighborhoodPts (multiPointUnion P) ε shift θ (scaleFactor 14 p) (i + s) j)
      (fun q => (rotCW θ q) 0)
      (Finset.Nonempty.mono (multiTilePts_subset_nbrPts _ _ _ _ _ _ _) ⟨v, hv⟩)) :
    s(u, bStar) ∈ multiPairType1Edges P ε shift θ p i j s ∧
      s(bStar, rStar) ∈ multiPairType1Edges P ε shift θ p i j s ∧
      s(rStar, v) ∈ multiPairType1Edges P ε shift θ p i j s := by
  classical
  subst hrStar_eq hbStar_eq
  have hAct : (multiTilePts (multiPointUnion P) ε shift θ (scaleFactor 14 p) i j).Nonempty ∧
      (multiTilePts (multiPointUnion P) ε shift θ (scaleFactor 14 p) (i + s) j).Nonempty :=
    ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
  have hN1 := hAct.1.mono (multiTilePts_subset_nbrPts (multiPointUnion P) ε shift θ
    (scaleFactor 14 p) i j)
  have hN2 := hAct.2.mono (multiTilePts_subset_nbrPts (multiPointUnion P) ε shift θ
    (scaleFactor 14 p) (i + s) j)
  have huN1 := multiTilePts_subset_nbrPts (multiPointUnion P) ε shift θ (scaleFactor 14 p) i j hu
  have hvN2 := multiTilePts_subset_nbrPts (multiPointUnion P) ε shift θ
    (scaleFactor 14 p) (i + s) j hv
  have hcol : multiColorOf P (multiMaxBy _ (fun q => (rotCW θ q) 0) hN1) ≠
      multiColorOf P (multiMinBy _ (fun q => (rotCW θ q) 0) hN2) := by
    rw [h1 _ (multiMaxBy_mem _ _ hN1) u huN1, h2 _ (multiMinBy_mem _ _ hN2) v hvN2]
    exact hcol_uv
  dsimp [multiPairType1Edges]
  rw [dite_eq_left hAct, ite_eq_left ⟨h1, h2⟩, ite_eq_right hcol]
  refine ⟨?_, ?_, ?_⟩
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hu))
  · rw [Sym2.eq_swap]
    exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv))

theorem multiPairType1Edges_case1_eq_empty {k : ℕ}
    (P : Fin k → Finset (EuclideanSpace ℝ (Fin 2))) (ε : ℝ)
    (shift : Bool) (θ : ℝ) (p i j : ℤ) (s : ℕ)
    (hAct : (multiTilePts (multiPointUnion P) ε shift θ (scaleFactor 14 p) i j).Nonempty ∧
      (multiTilePts (multiPointUnion P) ε shift θ (scaleFactor 14 p) (i + s) j).Nonempty)
    (h1 : multiIsMono P
      (multiNeighborhoodPts (multiPointUnion P) ε shift θ (scaleFactor 14 p) i j))
    (h2 : multiIsMono P
      (multiNeighborhoodPts (multiPointUnion P) ε shift θ (scaleFactor 14 p) (i + s) j))
    (hcol : multiColorOf P (multiMaxBy
        (multiNeighborhoodPts (multiPointUnion P) ε shift θ (scaleFactor 14 p) i j)
        (fun q => (rotCW θ q) 0)
        (hAct.1.mono (multiTilePts_subset_nbrPts _ _ _ _ _ _ _))) =
      multiColorOf P (multiMinBy
        (multiNeighborhoodPts (multiPointUnion P) ε shift θ (scaleFactor 14 p) (i + s) j)
        (fun q => (rotCW θ q) 0)
        (hAct.2.mono (multiTilePts_subset_nbrPts _ _ _ _ _ _ _)))) :
    multiPairType1Edges P ε shift θ p i j s = ∅ := by
  classical
  dsimp [multiPairType1Edges]
  rw [dite_eq_left hAct, ite_eq_left ⟨h1, h2⟩, ite_eq_left hcol]

theorem multiPairType1Edges_case2L_eq {k : ℕ}
    (P : Fin k → Finset (EuclideanSpace ℝ (Fin 2))) (ε : ℝ)
    (shift : Bool) (θ : ℝ) (p i j : ℤ) (s : ℕ)
    (hAct : (multiTilePts (multiPointUnion P) ε shift θ (scaleFactor 14 p) i j).Nonempty ∧
      (multiTilePts (multiPointUnion P) ε shift θ (scaleFactor 14 p) (i + s) j).Nonempty)
    (h1 : multiIsMono P
      (multiNeighborhoodPts (multiPointUnion P) ε shift θ (scaleFactor 14 p) i j))
    (h2 : ¬ multiIsMono P
      (multiNeighborhoodPts (multiPointUnion P) ε shift θ (scaleFactor 14 p) (i + s) j)) :
    let U := multiPointUnion P
    let lam := scaleFactor 14 p
    let T₁ := multiTilePts U ε shift θ lam i j
    let N₂ := multiNeighborhoodPts U ε shift θ lam (i + s) j
    let fX : EuclideanSpace ℝ (Fin 2) → ℝ := fun q => (rotCW θ q) 0
    let r₀ := multiMaxBy T₁ fX hAct.1
    let vStar := multiMinBy (N₂.filter fun y => multiColorOf P y ≠ multiColorOf P r₀) fX
      (exists_ne_multiColor_of_not_isMono h2 (multiColorOf P r₀))
    multiPairType1Edges P ε shift θ p i j s = T₁.image fun r => s(r, vStar) := by
  classical
  dsimp [multiPairType1Edges]
  rw [dite_eq_left hAct, ite_eq_right (fun h => h2 h.2), dite_eq_left ⟨h1, h2⟩]

theorem multiPairType1Edges_case2R_eq {k : ℕ}
    (P : Fin k → Finset (EuclideanSpace ℝ (Fin 2))) (ε : ℝ)
    (shift : Bool) (θ : ℝ) (p i j : ℤ) (s : ℕ)
    (hAct : (multiTilePts (multiPointUnion P) ε shift θ (scaleFactor 14 p) i j).Nonempty ∧
      (multiTilePts (multiPointUnion P) ε shift θ (scaleFactor 14 p) (i + s) j).Nonempty)
    (h1 : ¬ multiIsMono P
      (multiNeighborhoodPts (multiPointUnion P) ε shift θ (scaleFactor 14 p) i j))
    (h2 : multiIsMono P
      (multiNeighborhoodPts (multiPointUnion P) ε shift θ (scaleFactor 14 p) (i + s) j)) :
    let U := multiPointUnion P
    let lam := scaleFactor 14 p
    let T₂ := multiTilePts U ε shift θ lam (i + s) j
    let N₁ := multiNeighborhoodPts U ε shift θ lam i j
    let fX : EuclideanSpace ℝ (Fin 2) → ℝ := fun q => (rotCW θ q) 0
    let b₀ := multiMinBy T₂ fX hAct.2
    let uStar := multiMaxBy (N₁.filter fun x => multiColorOf P x ≠ multiColorOf P b₀) fX
      (exists_ne_multiColor_of_not_isMono h1 (multiColorOf P b₀))
    multiPairType1Edges P ε shift θ p i j s = T₂.image fun b => s(uStar, b) := by
  classical
  dsimp [multiPairType1Edges]
  rw [dite_eq_left hAct, ite_eq_right (fun h => h1 h.1), dite_eq_right (fun h => h1 h.1),
    dite_eq_left ⟨h1, h2⟩]

theorem multiPairType1Edges_eq_empty_of_case3 {k : ℕ}
    (P : Fin k → Finset (EuclideanSpace ℝ (Fin 2))) (ε : ℝ)
    (shift : Bool) (θ : ℝ) (p i j : ℤ) (s : ℕ)
    (h1 : ¬ multiIsMono P
      (multiNeighborhoodPts (multiPointUnion P) ε shift θ (scaleFactor 14 p) i j))
    (h2 : ¬ multiIsMono P
      (multiNeighborhoodPts (multiPointUnion P) ε shift θ (scaleFactor 14 p) (i + s) j)) :
    multiPairType1Edges P ε shift θ p i j s = ∅ := by
  classical
  dsimp [multiPairType1Edges]
  by_cases hAct :
      (multiTilePts (multiPointUnion P) ε shift θ (scaleFactor 14 p) i j).Nonempty ∧
      (multiTilePts (multiPointUnion P) ε shift θ (scaleFactor 14 p) (i + s) j).Nonempty
  · rw [dite_eq_left hAct, ite_eq_right (fun h => h1 h.1),
      dite_eq_right (fun h => h1 h.1), dite_eq_right (fun h => h2 h.2)]
  · exact dite_eq_right hAct

theorem multiPairType2Edges_case3_eq {k : ℕ}
    (P : Fin k → Finset (EuclideanSpace ℝ (Fin 2))) (ε : ℝ)
    (shift : Bool) (θ : ℝ) (p i j : ℤ) (s : ℕ)
    (hAct : (multiTilePts (multiPointUnion P) ε shift θ (scaleFactor 14 p) i j).Nonempty ∧
      (multiTilePts (multiPointUnion P) ε shift θ (scaleFactor 14 p) (i + s) j).Nonempty)
    (h1 : ¬ multiIsMono P
      (multiNeighborhoodPts (multiPointUnion P) ε shift θ (scaleFactor 14 p) i j))
    (h2 : ¬ multiIsMono P
      (multiNeighborhoodPts (multiPointUnion P) ε shift θ (scaleFactor 14 p) (i + s) j)) :
    let U := multiPointUnion P
    let lam := scaleFactor 14 p
    let N₁ := multiNeighborhoodPts U ε shift θ lam i j
    let N₂ := multiNeighborhoodPts U ε shift θ lam (i + s) j
    let fX : EuclideanSpace ℝ (Fin 2) → ℝ := fun q => (rotCW θ q) 0
    let r₁ := multiMaxBy N₁ fX (hAct.1.mono (multiTilePts_subset_nbrPts _ _ _ _ _ _ _))
    let b₁ := multiMaxBy (N₁.filter fun x => multiColorOf P x ≠ multiColorOf P r₁) fX
      (exists_ne_multiColor_of_not_isMono h1 (multiColorOf P r₁))
    let u₂ := multiMinBy (N₂.filter fun y => multiColorOf P y ≠ multiColorOf P r₁) fX
      (exists_ne_multiColor_of_not_isMono h2 (multiColorOf P r₁))
    let v₂ := multiMinBy (N₂.filter fun y => multiColorOf P y ≠ multiColorOf P b₁) fX
      (exists_ne_multiColor_of_not_isMono h2 (multiColorOf P b₁))
    multiPairType2Edges P ε shift θ p i j s = {s(r₁, u₂), s(b₁, v₂)} := by
  classical
  dsimp [multiPairType2Edges]
  rw [dite_eq_left hAct, dite_eq_left ⟨h1, h2⟩]

theorem multiPairType2Edges_eq_empty_of_inactive {k : ℕ}
    (P : Fin k → Finset (EuclideanSpace ℝ (Fin 2))) (ε : ℝ)
    (shift : Bool) (θ : ℝ) (p i j : ℤ) (s : ℕ)
    (hnot : ¬ ((multiTilePts (multiPointUnion P) ε shift θ (scaleFactor 14 p) i j).Nonempty ∧
      (multiTilePts (multiPointUnion P) ε shift θ (scaleFactor 14 p) (i + s) j).Nonempty)) :
    multiPairType2Edges P ε shift θ p i j s = ∅ := by
  classical
  dsimp [multiPairType2Edges]
  exact dite_eq_right hnot

theorem card_multiPairType2Edges_le {k : ℕ}
    (P : Fin k → Finset (EuclideanSpace ℝ (Fin 2))) (ε : ℝ)
    (shift : Bool) (θ : ℝ) (p i j : ℤ) (s : ℕ) :
    (multiPairType2Edges P ε shift θ p i j s).card ≤ 2 := by
  classical
  dsimp [multiPairType2Edges]
  split_ifs
  · exact (Finset.card_insert_le _ _).trans (by simp)
  · simp
  · simp

end MultiConstruction

/-! ### Stretch analysis (`lem:genstretch`) -/

section MultiStretch

private theorem dist_case1_edge14_le {ε θ lam B dx : ℝ} (hε : 0 ≤ ε) (hlam : 0 < lam)
    {p₁ p₂ : EuclideanSpace ℝ (Fin 2)}
    (hx_lo : 11 * lam ≤ (rotCW θ p₂) 0 - (rotCW θ p₁) 0)
    (hx_hi : (rotCW θ p₂) 0 - (rotCW θ p₁) 0 ≤ dx)
    (hy : |(rotCW θ p₂) 1 - (rotCW θ p₁) 1| ≤ B * delta ε * lam) :
    dist p₁ p₂ ≤ dx + B ^ 2 * ε / 154 * lam := by
  rw [← dist_rotCW θ p₁ p₂, dist_comm, dist_eq_sqrt_sq_multi,
    ← sq_abs ((rotCW θ p₂) 1 - (rotCW θ p₁) 1)]
  have h1 := sqrt_add_sq_le_scaled
    (x := (rotCW θ p₂) 0 - (rotCW θ p₁) 0)
    (y := |(rotCW θ p₂) 1 - (rotCW θ p₁) 1|) (by positivity) hx_lo (abs_nonneg _)
  have hy2 : |(rotCW θ p₂) 1 - (rotCW θ p₁) 1| ^ 2 ≤ (B * delta ε * lam) ^ 2 := by
    simpa [sq_abs] using sq_le_sq'
      (by linarith [abs_nonneg ((rotCW θ p₂) 1 - (rotCW θ p₁) 1)]) hy
  have hle : |(rotCW θ p₂) 1 - (rotCW θ p₁) 1| ^ 2 / (2 * (11 * lam)) ≤
      (B * delta ε * lam) ^ 2 / (2 * (11 * lam)) :=
    div_le_div_of_nonneg_right hy2 (by positivity)
  have heq : (B * delta ε * lam) ^ 2 / (2 * (11 * lam)) = B ^ 2 * ε / 154 * lam := by
    have hne : lam ≠ 0 := hlam.ne'
    calc (B * delta ε * lam) ^ 2 / (2 * (11 * lam))
        = B ^ 2 * (delta ε ^ 2) * lam / 22 := by field_simp; ring
      _ = B ^ 2 * (ε / 7) * lam / 22 := by rw [sq_delta hε]
      _ = B ^ 2 * ε / 154 * lam := by ring
  linarith

private theorem multi_case3_alg {ε lam d : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hlam : 0 < lam) (hd : 13 * lam ≤ d) :
    (3 + ε) * (2 * lam * (1 + ε / 14)) + lam * (18 + 9 * ε / 14) +
      (3 + ε) * (5 * lam * (1 + ε / 14)) ≤ (3 + ε) * d := by
  have hε2 : ε ^ 2 < ε := by nlinarith
  have h1 : lam * (18 + 9 * ε / 14 + 7 * (3 + ε) * (1 + ε / 14)) ≤ lam * (13 * (3 + ε)) :=
    mul_le_mul_of_nonneg_left (by linarith) hlam.le
  have h2 : (3 + ε) * (13 * lam) ≤ (3 + ε) * d := mul_le_mul_of_nonneg_left hd (by linarith)
  linarith

private theorem multi_walk_tile_to_nbr {k : ℕ}
    {P : Fin k → Finset (EuclideanSpace ℝ (Fin 2))} (hdisj : Pairwise (Disjoint on P))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {shift : Bool} {θ lam : ℝ} (hlam : 0 < lam)
    {i j : ℤ} {a x : EuclideanSpace ℝ (Fin 2)}
    (ha : a ∈ multiTilePts (multiPointUnion P) ε shift θ lam i j)
    (hx : x ∈ multiNeighborhoodPts (multiPointUnion P) ε shift θ lam i j)
    (hmono : ¬ multiIsMono P (multiNeighborhoodPts (multiPointUnion P) ε shift θ lam i j))
    (hIH : ∀ a' b', (multipartitePointGraph P).Adj a' b' → dist a' b' < 13 * lam →
      ∃ w : (multiSpanner P ε).Walk a' b', walkWeight dist w ≤ (3 + ε) * dist a' b') :
    ∃ w : (multiSpanner P ε).Walk a x,
      walkWeight dist w ≤ (3 + ε) * (5 * lam * (1 + ε / 14)) := by
  obtain ⟨haU, haT⟩ := mem_multiTilePts_iff.mp ha
  obtain ⟨hxU, hxN⟩ := mem_multiNeighborhoodPts_iff.mp hx
  have h2le : ∀ q, q ∈ multiTileNeighborhood shift ε θ lam i j →
      dist a q ≤ 2 * lam * (1 + ε / 14) := fun q hq => dist_multiTile_nbr_le hε0 hlam haT hq
  by_cases hcol : multiColorOf P a ≠ multiColorOf P x
  · have hdist : dist a x ≤ 2 * lam * (1 + ε / 14) := h2le x hxN
    obtain ⟨w, hw⟩ := hIH a x (multi_adj_of_colorOf_ne hdisj haU hxU hcol) (by nlinarith)
    have h1 : 2 * lam * (1 + ε / 14) ≤ 5 * lam * (1 + ε / 14) := by nlinarith
    exact ⟨w, hw.trans (mul_le_mul_of_nonneg_left (hdist.trans h1) (by positivity))⟩
  · push Not at hcol
    obtain ⟨z, hz⟩ := exists_ne_multiColor_of_not_isMono hmono (multiColorOf P a)
    rw [Finset.mem_filter] at hz
    obtain ⟨hzU, hzN⟩ := mem_multiNeighborhoodPts_iff.mp hz.1
    have haz : dist a z ≤ 2 * lam * (1 + ε / 14) := h2le z hzN
    have hzx : dist z x ≤ 3 * lam * (1 + ε / 14) := dist_multiTileNeighborhood_le hε0 hlam hzN hxN
    obtain ⟨w₁, hw₁⟩ := hIH a z (multi_adj_of_colorOf_ne hdisj haU hzU hz.2.symm) (by nlinarith)
    obtain ⟨w₂, hw₂⟩ := hIH z x
      (multi_adj_of_colorOf_ne hdisj hzU hxU (by rw [← hcol]; exact hz.2)) (by nlinarith)
    refine ⟨w₁.append w₂, ?_⟩
    rw [walkWeight_append]
    calc walkWeight dist w₁ + walkWeight dist w₂
        ≤ (3 + ε) * dist a z + (3 + ε) * dist z x := add_le_add hw₁ hw₂
      _ ≤ (3 + ε) * (2 * lam * (1 + ε / 14)) + (3 + ε) * (3 * lam * (1 + ε / 14)) := by gcongr
      _ = (3 + ε) * (5 * lam * (1 + ε / 14)) := by ring

private theorem multi_case1_alg {ε lam dx d : ℝ} (hε0 : 0 < ε) (hlam : 0 < lam)
    (hdx : dx ≤ d) (hd : 13 * lam ≤ d) :
    (dx + 3 ^ 2 * ε / 154 * lam) + (dx + 3 ^ 2 * ε / 154 * lam) +
      (dx + 3 ^ 2 * ε / 154 * lam) ≤ (3 + ε) * d := by
  have h1 : 27 / 154 * ε * lam ≤ ε * d := by
    have hlam_d : lam ≤ d / 13 := by linarith
    have hd_nn : 0 ≤ d := by linarith
    calc 27 / 154 * ε * lam ≤ 27 / 154 * ε * (d / 13) :=
          mul_le_mul_of_nonneg_left hlam_d (by positivity)
      _ = 27 / 2002 * (ε * d) := by ring
      _ ≤ 1 * (ε * d) := mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hε0.le hd_nn)
      _ = ε * d := one_mul _
  linarith

private theorem multi_stretch_case1_dist {ε : ℝ} (hε0 : 0 < ε) {shift : Bool} {θ : ℝ}
    {p i j : ℤ} {s : ℕ} (hs : s ∈ ({14, 15} : Finset ℕ))
    {u v rStar bStar : EuclideanSpace ℝ (Fin 2)}
    (huT : u ∈ multiTile shift ε θ (scaleFactor 14 p) i j)
    (hvT : v ∈ multiTile shift ε θ (scaleFactor 14 p) (i + s) j)
    (hrStarN : rStar ∈ multiTileNeighborhood shift ε θ (scaleFactor 14 p) i j)
    (hbStarN : bStar ∈ multiTileNeighborhood shift ε θ (scaleFactor 14 p) (i + s) j)
    (hu_rStar : (rotCW θ u) 0 ≤ (rotCW θ rStar) 0)
    (hbStar_v : (rotCW θ bStar) 0 ≤ (rotCW θ v) 0)
    (hdist_lb : 13 * scaleFactor 14 p ≤ dist u v) :
    dist u bStar + dist bStar rStar + dist rStar v ≤ (3 + ε) * dist u v := by
  have hlam : 0 < scaleFactor 14 p := scaleFactor_pos 14 p
  have hrStar_c := mem_multiTileNeighborhood_coords hlam hrStarN
  obtain ⟨hbStar_x_lo, _⟩ := rotCW_zero_sep14_nbr hlam hs hbStarN
  have hx_sep : 11 * scaleFactor 14 p ≤ (rotCW θ bStar) 0 - (rotCW θ rStar) 0 := by
    linarith only [hrStar_c.2.1, hbStar_x_lo]
  have hx1 : 11 * scaleFactor 14 p ≤ (rotCW θ bStar) 0 - (rotCW θ u) 0 := by
    linarith only [hx_sep, hu_rStar]
  have hx3 : 11 * scaleFactor 14 p ≤ (rotCW θ v) 0 - (rotCW θ rStar) 0 := by
    linarith only [hx_sep, hbStar_v]
  let dx : ℝ := (rotCW θ v) 0 - (rotCW θ u) 0
  have hd1 : dist u bStar ≤ dx + (3 : ℝ) ^ 2 * ε / 154 * scaleFactor 14 p :=
    dist_case1_edge14_le hε0.le hlam hx1 (sub_le_sub_right hbStar_v _)
      (abs_rotCW_one_nbr_nbr_multi hlam hbStarN
        (subset_multiTileNeighborhood shift ε θ (scaleFactor 14 p) i j huT))
  have hd2 : dist bStar rStar ≤ dx + (3 : ℝ) ^ 2 * ε / 154 * scaleFactor 14 p := by
    rw [dist_comm]
    exact dist_case1_edge14_le hε0.le hlam hx_sep (sub_le_sub hbStar_v hu_rStar)
      (abs_rotCW_one_nbr_nbr_multi hlam hbStarN hrStarN)
  have hd3 : dist rStar v ≤ dx + (3 : ℝ) ^ 2 * ε / 154 * scaleFactor 14 p :=
    dist_case1_edge14_le hε0.le hlam hx3 (sub_le_sub_left hu_rStar _)
      (abs_rotCW_one_nbr_nbr_multi hlam
        (subset_multiTileNeighborhood shift ε θ (scaleFactor 14 p) (i + s) j hvT) hrStarN)
  have hdx_le : dx ≤ dist u v := by
    dsimp [dx]
    rw [← dist_rotCW θ u v, dist_comm, dist_eq_sqrt_sq_multi]
    exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  exact (add_le_add (add_le_add hd1 hd2) hd3).trans (multi_case1_alg hε0 hlam hdx_le hdist_lb)

private theorem multi_stretch_case1_walk {G : SimpleGraph (EuclideanSpace ℝ (Fin 2))}
    {ε : ℝ} (hε0 : 0 < ε) {shift : Bool} {θ : ℝ} {p i j : ℤ} {s : ℕ}
    (hs : s ∈ ({14, 15} : Finset ℕ)) {u v rStar bStar : EuclideanSpace ℝ (Fin 2)}
    (huT : u ∈ multiTile shift ε θ (scaleFactor 14 p) i j)
    (hvT : v ∈ multiTile shift ε θ (scaleFactor 14 p) (i + s) j)
    (hrStarN : rStar ∈ multiTileNeighborhood shift ε θ (scaleFactor 14 p) i j)
    (hbStarN : bStar ∈ multiTileNeighborhood shift ε θ (scaleFactor 14 p) (i + s) j)
    (hu_rStar : (rotCW θ u) 0 ≤ (rotCW θ rStar) 0)
    (hbStar_v : (rotCW θ bStar) 0 ≤ (rotCW θ v) 0)
    (hdist_lb : 13 * scaleFactor 14 p ≤ dist u v)
    (hadj1 : G.Adj u bStar) (hadj2 : G.Adj bStar rStar) (hadj3 : G.Adj rStar v) :
    ∃ w : G.Walk u v, walkWeight dist w ≤ (3 + ε) * dist u v := by
  refine ⟨SimpleGraph.Walk.cons hadj1
    (SimpleGraph.Walk.cons hadj2 (SimpleGraph.Walk.cons hadj3 .nil)), ?_⟩
  rw [walkWeight_cons, walkWeight_cons, walkWeight_cons, walkWeight_nil, add_zero, ← add_assoc]
  exact multi_stretch_case1_dist hε0 hs huT hvT hrStarN hbStarN hu_rStar hbStar_v hdist_lb

private theorem multi_stretch_case1 {k : ℕ}
    {P : Fin k → Finset (EuclideanSpace ℝ (Fin 2))}
    {ε : ℝ} (hε0 : 0 < ε) {shift : Bool} {θ : ℝ} {p i j : ℤ} {s : ℕ}
    (hs : s ∈ ({14, 15} : Finset ℕ)) {u v : EuclideanSpace ℝ (Fin 2)}
    (huT : u ∈ multiTile shift ε θ (scaleFactor 14 p) i j)
    (hvT : v ∈ multiTile shift ε θ (scaleFactor 14 p) (i + s) j)
    (huT₁ : u ∈ multiTilePts (multiPointUnion P) ε shift θ (scaleFactor 14 p) i j)
    (hvT₂ : v ∈ multiTilePts (multiPointUnion P) ε shift θ (scaleFactor 14 p) (i + s) j)
    (hcol_ne : multiColorOf P u ≠ multiColorOf P v)
    (hdist_lb : 13 * scaleFactor 14 p ≤ dist u v)
    (hadj_of_mem : ∀ {p₁ p₂ : EuclideanSpace ℝ (Fin 2)},
      s(p₁, p₂) ∈ multiPairEdges P ε shift θ p i j s → (multiSpanner P ε).Adj p₁ p₂)
    (hmono1 : multiIsMono P
      (multiNeighborhoodPts (multiPointUnion P) ε shift θ (scaleFactor 14 p) i j))
    (hmono2 : multiIsMono P
      (multiNeighborhoodPts (multiPointUnion P) ε shift θ (scaleFactor 14 p) (i + s) j)) :
    ∃ w : (multiSpanner P ε).Walk u v, walkWeight dist w ≤ (3 + ε) * dist u v := by
  have hN1 : (multiNeighborhoodPts (multiPointUnion P) ε shift θ
      (scaleFactor 14 p) i j).Nonempty :=
    Finset.Nonempty.mono (multiTilePts_subset_nbrPts _ _ _ _ _ _ _) ⟨u, huT₁⟩
  have hN2 : (multiNeighborhoodPts (multiPointUnion P) ε shift θ
      (scaleFactor 14 p) (i + s) j).Nonempty :=
    Finset.Nonempty.mono (multiTilePts_subset_nbrPts _ _ _ _ _ _ _) ⟨v, hvT₂⟩
  obtain ⟨rStar, hrStar_eq⟩ : ∃ x, x = multiMaxBy
      (multiNeighborhoodPts (multiPointUnion P) ε shift θ (scaleFactor 14 p) i j)
      (fun q => (rotCW θ q) 0) hN1 := ⟨_, rfl⟩
  obtain ⟨bStar, hbStar_eq⟩ : ∃ x, x = multiMinBy
      (multiNeighborhoodPts (multiPointUnion P) ε shift θ (scaleFactor 14 p) (i + s) j)
      (fun q => (rotCW θ q) 0) hN2 := ⟨_, rfl⟩
  have hrStar_N1 := hrStar_eq ▸ multiMaxBy_mem _ (fun q => (rotCW θ q) 0) hN1
  have hbStar_N2 := hbStar_eq ▸ multiMinBy_mem _ (fun q => (rotCW θ q) 0) hN2
  obtain ⟨he1, he2, he3⟩ := mem_multiPairType1Edges_case1 huT₁ hvT₂ hmono1 hmono2 hcol_ne
    hrStar_eq hbStar_eq
  exact multi_stretch_case1_walk (G := multiSpanner P ε) hε0 hs huT hvT
    (mem_multiNeighborhoodPts_iff.mp hrStar_N1).2
    (mem_multiNeighborhoodPts_iff.mp hbStar_N2).2
    (hrStar_eq ▸ le_multiMaxBy _ (fun q => (rotCW θ q) 0) hN1
      (multiTilePts_subset_nbrPts _ _ _ _ _ _ _ huT₁))
    (hbStar_eq ▸ multiMinBy_le _ (fun q => (rotCW θ q) 0) hN2
      (multiTilePts_subset_nbrPts _ _ _ _ _ _ _ hvT₂))
    hdist_lb
    (hadj_of_mem (Finset.mem_union_left _ he1))
    (hadj_of_mem (Finset.mem_union_left _ he2))
    (hadj_of_mem (Finset.mem_union_left _ he3))

private theorem multi_stretch_case2L {k : ℕ}
    {P : Fin k → Finset (EuclideanSpace ℝ (Fin 2))} (hdisj : Pairwise (Disjoint on P))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {shift : Bool} {θ : ℝ} {p i j : ℤ} {s : ℕ}
    (hs : s ∈ ({14, 15} : Finset ℕ)) {u v : EuclideanSpace ℝ (Fin 2)}
    (huT : u ∈ multiTile shift ε θ (scaleFactor 14 p) i j)
    (huT₁ : u ∈ multiTilePts (multiPointUnion P) ε shift θ (scaleFactor 14 p) i j)
    (hvT₂ : v ∈ multiTilePts (multiPointUnion P) ε shift θ (scaleFactor 14 p) (i + s) j)
    (hdist_lb : 13 * scaleFactor 14 p ≤ dist u v)
    (hIH_lam : ∀ a' b', (multipartitePointGraph P).Adj a' b' →
      dist a' b' < 13 * scaleFactor 14 p →
      ∃ w : (multiSpanner P ε).Walk a' b', walkWeight dist w ≤ (3 + ε) * dist a' b')
    (hadj_of_mem : ∀ {p₁ p₂ : EuclideanSpace ℝ (Fin 2)},
      s(p₁, p₂) ∈ multiPairEdges P ε shift θ p i j s → (multiSpanner P ε).Adj p₁ p₂)
    (hmono1 : multiIsMono P
      (multiNeighborhoodPts (multiPointUnion P) ε shift θ (scaleFactor 14 p) i j))
    (hmono2 : ¬ multiIsMono P
      (multiNeighborhoodPts (multiPointUnion P) ε shift θ (scaleFactor 14 p) (i + s) j)) :
    ∃ w : (multiSpanner P ε).Walk u v, walkWeight dist w ≤ (3 + ε) * dist u v := by
  have hlam : 0 < scaleFactor 14 p := scaleFactor_pos 14 p
  have hTpair : (multiTilePts (multiPointUnion P) ε shift θ (scaleFactor 14 p) i j).Nonempty ∧
      (multiTilePts (multiPointUnion P) ε shift θ (scaleFactor 14 p) (i + s) j).Nonempty :=
    ⟨⟨u, huT₁⟩, ⟨v, hvT₂⟩⟩
  let fX : EuclideanSpace ℝ (Fin 2) → ℝ := fun q => (rotCW θ q) 0
  let r₀ := multiMaxBy
    (multiTilePts (multiPointUnion P) ε shift θ (scaleFactor 14 p) i j) fX hTpair.1
  let N₂ := multiNeighborhoodPts (multiPointUnion P) ε shift θ (scaleFactor 14 p) (i + s) j
  have hN2' := exists_ne_multiColor_of_not_isMono hmono2 (multiColorOf P r₀)
  let vStar := multiMinBy (N₂.filter fun z => multiColorOf P z ≠ multiColorOf P r₀) fX hN2'
  have hvStar_N2 : vStar ∈ N₂ := (Finset.mem_filter.mp (multiMinBy_mem _ fX hN2')).1
  have hpe := multiPairType1Edges_case2L_eq P ε shift θ p i j s hTpair hmono1 hmono2
  have hadj1 : (multiSpanner P ε).Adj u vStar := by
    refine hadj_of_mem (Finset.mem_union_left _ ?_)
    rw [hpe]
    exact Finset.mem_image_of_mem _ huT₁
  obtain ⟨_, hvStarN⟩ := mem_multiNeighborhoodPts_iff.mp hvStar_N2
  have hdist1 := dist_multiTileNbr_sep14_le hε0 hlam hs
    (subset_multiTileNeighborhood shift ε θ (scaleFactor 14 p) i j huT) hvStarN
  obtain ⟨w₂, hw₂⟩ := multi_walk_tile_to_nbr hdisj hε0 hε1 hlam hvT₂ hvStar_N2 hmono2 hIH_lam
  refine ⟨SimpleGraph.Walk.cons hadj1 w₂.reverse, ?_⟩
  rw [walkWeight_cons, walkWeight_reverse _ dist_comm]
  have h2pos : 0 ≤ (3 + ε) * (2 * scaleFactor 14 p * (1 + ε / 14)) := by positivity
  linarith only [hdist1, hw₂, h2pos, multi_case3_alg hε0 hε1 hlam hdist_lb]

private theorem multi_stretch_case2R {k : ℕ}
    {P : Fin k → Finset (EuclideanSpace ℝ (Fin 2))} (hdisj : Pairwise (Disjoint on P))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {shift : Bool} {θ : ℝ} {p i j : ℤ} {s : ℕ}
    (hs : s ∈ ({14, 15} : Finset ℕ)) {u v : EuclideanSpace ℝ (Fin 2)}
    (hvT : v ∈ multiTile shift ε θ (scaleFactor 14 p) (i + s) j)
    (huT₁ : u ∈ multiTilePts (multiPointUnion P) ε shift θ (scaleFactor 14 p) i j)
    (hvT₂ : v ∈ multiTilePts (multiPointUnion P) ε shift θ (scaleFactor 14 p) (i + s) j)
    (hdist_lb : 13 * scaleFactor 14 p ≤ dist u v)
    (hIH_lam : ∀ a' b', (multipartitePointGraph P).Adj a' b' →
      dist a' b' < 13 * scaleFactor 14 p →
      ∃ w : (multiSpanner P ε).Walk a' b', walkWeight dist w ≤ (3 + ε) * dist a' b')
    (hadj_of_mem : ∀ {p₁ p₂ : EuclideanSpace ℝ (Fin 2)},
      s(p₁, p₂) ∈ multiPairEdges P ε shift θ p i j s → (multiSpanner P ε).Adj p₁ p₂)
    (hmono1 : ¬ multiIsMono P
      (multiNeighborhoodPts (multiPointUnion P) ε shift θ (scaleFactor 14 p) i j))
    (hmono2 : multiIsMono P
      (multiNeighborhoodPts (multiPointUnion P) ε shift θ (scaleFactor 14 p) (i + s) j)) :
    ∃ w : (multiSpanner P ε).Walk u v, walkWeight dist w ≤ (3 + ε) * dist u v := by
  have hlam : 0 < scaleFactor 14 p := scaleFactor_pos 14 p
  have hTpair : (multiTilePts (multiPointUnion P) ε shift θ (scaleFactor 14 p) i j).Nonempty ∧
      (multiTilePts (multiPointUnion P) ε shift θ (scaleFactor 14 p) (i + s) j).Nonempty :=
    ⟨⟨u, huT₁⟩, ⟨v, hvT₂⟩⟩
  let N₁ := multiNeighborhoodPts (multiPointUnion P) ε shift θ (scaleFactor 14 p) i j
  let b₀ := multiMinBy (multiTilePts (multiPointUnion P) ε shift θ (scaleFactor 14 p) (i + s) j)
    (fun q => (rotCW θ q) 0) hTpair.2
  have hN1' := exists_ne_multiColor_of_not_isMono hmono1 (multiColorOf P b₀)
  let uStar := multiMaxBy (N₁.filter fun z => multiColorOf P z ≠ multiColorOf P b₀)
    (fun q => (rotCW θ q) 0) hN1'
  have huStar_N1 : uStar ∈ N₁ := (Finset.mem_filter.mp (multiMaxBy_mem _ _ hN1')).1
  have hpe := multiPairType1Edges_case2R_eq P ε shift θ p i j s hTpair hmono1 hmono2
  have hadj2 : (multiSpanner P ε).Adj uStar v := by
    refine hadj_of_mem (Finset.mem_union_left _ ?_)
    rw [hpe]
    exact Finset.mem_image_of_mem _ hvT₂
  obtain ⟨_, huStarN⟩ := mem_multiNeighborhoodPts_iff.mp huStar_N1
  have hdist2 := dist_multiTileNbr_sep14_le hε0 hlam hs huStarN
    (subset_multiTileNeighborhood shift ε θ (scaleFactor 14 p) (i + s) j hvT)
  obtain ⟨w₁, hw₁⟩ := multi_walk_tile_to_nbr hdisj hε0 hε1 hlam huT₁ huStar_N1 hmono1 hIH_lam
  refine ⟨w₁.append (SimpleGraph.Walk.cons hadj2 .nil), ?_⟩
  rw [walkWeight_append, walkWeight_cons, walkWeight_nil, add_zero]
  have h2pos : 0 ≤ (3 + ε) * (2 * scaleFactor 14 p * (1 + ε / 14)) := by positivity
  linarith only [hw₁, hdist2, h2pos, multi_case3_alg hε0 hε1 hlam hdist_lb]

private theorem multi_stretch_case3 {k : ℕ}
    {P : Fin k → Finset (EuclideanSpace ℝ (Fin 2))} (hdisj : Pairwise (Disjoint on P))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {shift : Bool} {θ : ℝ} {p i j : ℤ} {s : ℕ}
    (hs : s ∈ ({14, 15} : Finset ℕ)) {u v : EuclideanSpace ℝ (Fin 2)}
    (huU : u ∈ multiPointUnion P)
    (huT : u ∈ multiTile shift ε θ (scaleFactor 14 p) i j)
    (huT₁ : u ∈ multiTilePts (multiPointUnion P) ε shift θ (scaleFactor 14 p) i j)
    (hvT₂ : v ∈ multiTilePts (multiPointUnion P) ε shift θ (scaleFactor 14 p) (i + s) j)
    (hdist_lb : 13 * scaleFactor 14 p ≤ dist u v)
    (hIH_lam : ∀ a' b', (multipartitePointGraph P).Adj a' b' →
      dist a' b' < 13 * scaleFactor 14 p →
      ∃ w : (multiSpanner P ε).Walk a' b', walkWeight dist w ≤ (3 + ε) * dist a' b')
    (hadj_of_mem : ∀ {p₁ p₂ : EuclideanSpace ℝ (Fin 2)},
      s(p₁, p₂) ∈ multiPairEdges P ε shift θ p i j s → (multiSpanner P ε).Adj p₁ p₂)
    (hmono1 : ¬ multiIsMono P
      (multiNeighborhoodPts (multiPointUnion P) ε shift θ (scaleFactor 14 p) i j))
    (hmono2 : ¬ multiIsMono P
      (multiNeighborhoodPts (multiPointUnion P) ε shift θ (scaleFactor 14 p) (i + s) j)) :
    ∃ w : (multiSpanner P ε).Walk u v, walkWeight dist w ≤ (3 + ε) * dist u v := by
  let lam := scaleFactor 14 p
  have hlam : 0 < lam := scaleFactor_pos 14 p
  let N₁ := multiNeighborhoodPts (multiPointUnion P) ε shift θ lam i j
  let N₂ := multiNeighborhoodPts (multiPointUnion P) ε shift θ lam (i + s) j
  have hTpair : (multiTilePts (multiPointUnion P) ε shift θ lam i j).Nonempty ∧
      (multiTilePts (multiPointUnion P) ε shift θ lam (i + s) j).Nonempty :=
    ⟨⟨u, huT₁⟩, ⟨v, hvT₂⟩⟩
  have hN1 : N₁.Nonempty := hTpair.1.mono (multiTilePts_subset_nbrPts _ ε shift θ lam i j)
  let fX : EuclideanSpace ℝ (Fin 2) → ℝ := fun q => (rotCW θ q) 0
  let r₁ := multiMaxBy N₁ fX hN1
  have hN1' := exists_ne_multiColor_of_not_isMono hmono1 (multiColorOf P r₁)
  let b₁ := multiMaxBy (N₁.filter fun z => multiColorOf P z ≠ multiColorOf P r₁) fX hN1'
  have hb₁_mem := Finset.mem_filter.mp (multiMaxBy_mem _ fX hN1')
  have hN2a := exists_ne_multiColor_of_not_isMono hmono2 (multiColorOf P r₁)
  have hN2b := exists_ne_multiColor_of_not_isMono hmono2 (multiColorOf P b₁)
  let u₂ := multiMinBy (N₂.filter fun z => multiColorOf P z ≠ multiColorOf P r₁) fX hN2a
  let v₂ := multiMinBy (N₂.filter fun z => multiColorOf P z ≠ multiColorOf P b₁) fX hN2b
  have hr₁_N1 : r₁ ∈ N₁ := multiMaxBy_mem N₁ fX hN1
  have hu₂_N2 : u₂ ∈ N₂ := (Finset.mem_filter.mp (multiMinBy_mem _ fX hN2a)).1
  have hv₂_N2 : v₂ ∈ N₂ := (Finset.mem_filter.mp (multiMinBy_mem _ fX hN2b)).1
  have hpe := multiPairType2Edges_case3_eq P ε shift θ p i j s hTpair hmono1 hmono2
  have hedge_mem : ∀ e ∈ ({s(r₁, u₂), s(b₁, v₂)} : Finset (Sym2 (EuclideanSpace ℝ (Fin 2)))),
      e ∈ multiPairEdges P ε shift θ p i j s := fun e he => by
    rw [multiPairEdges_def, hpe]
    exact Finset.mem_union_right _ he
  have hbridge : ∃ x₁ ∈ N₁, ∃ y₂ ∈ N₂,
      multiColorOf P x₁ ≠ multiColorOf P u ∧ (multiSpanner P ε).Adj x₁ y₂ := by
    by_cases hur : multiColorOf P r₁ = multiColorOf P u
    · exact ⟨b₁, hb₁_mem.1, v₂, hv₂_N2, by rw [← hur]; exact hb₁_mem.2,
        hadj_of_mem (hedge_mem _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))⟩
    · exact ⟨r₁, hr₁_N1, u₂, hu₂_N2, hur,
        hadj_of_mem (hedge_mem _ (Finset.mem_insert_self _ _))⟩
  obtain ⟨x₁, hx₁N1, y₂, hy₂N2, hx₁_col, hadj_bridge⟩ := hbridge
  obtain ⟨hx₁U, hx₁N⟩ := mem_multiNeighborhoodPts_iff.mp hx₁N1
  obtain ⟨_, hy₂N⟩ := mem_multiNeighborhoodPts_iff.mp hy₂N2
  have hdist_ux1 : dist u x₁ ≤ 2 * lam * (1 + ε / 14) :=
    dist_multiTile_nbr_le hε0 hlam huT hx₁N
  obtain ⟨w₁, hw₁⟩ := hIH_lam u x₁
    (multi_adj_of_colorOf_ne hdisj huU hx₁U hx₁_col.symm) (by nlinarith)
  have hdist_bridge := dist_multiTileNbr_sep14_le hε0 hlam hs hx₁N hy₂N
  obtain ⟨w₂, hw₂⟩ := multi_walk_tile_to_nbr hdisj hε0 hε1 hlam hvT₂ hy₂N2 hmono2 hIH_lam
  refine ⟨w₁.append (SimpleGraph.Walk.cons hadj_bridge w₂.reverse), ?_⟩
  rw [walkWeight_append, walkWeight_cons, walkWeight_reverse _ dist_comm]
  have h3pos : 0 ≤ 3 + ε := by linarith
  linarith only [hw₁, hdist_bridge, hw₂, multi_case3_alg hε0 hε1 hlam hdist_lb,
    mul_le_mul_of_nonneg_left hdist_ux1 h3pos]

/-- Stretch theorem (`lem:genstretch`): for `0 < ε < 1` and pairwise disjoint
`P : Fin k → Finset (EuclideanSpace ℝ (Fin 2))`, `multiSpanner P ε` is a Euclidean
`(3 + ε)`-spanner of `multipartitePointGraph P`. -/
theorem multiSpanner_isSpanner {k : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (P : Fin k → Finset (EuclideanSpace ℝ (Fin 2))) (hdisj : Pairwise (Disjoint on P)) :
    IsEuclideanSpanner (multipartitePointGraph P) (multiSpanner P ε) (3 + ε) := by
  classical
  refine ⟨multiSpanner_le P ε, fun a b hab => ?_⟩
  let U := multiPointUnion P
  let pairSet := (U ×ˢ U).filter (fun q => (multipartitePointGraph P).Adj q.1 q.2)
  let rank : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℕ :=
    fun q => (pairSet.filter (fun q' => dist q'.1 q'.2 < dist q.1 q.2)).card
  have to_pairSet : ∀ {u v}, (multipartitePointGraph P).Adj u v → (u, v) ∈ pairSet := by
    intro u v huv
    rw [multipartitePointGraph_adj] at huv
    obtain ⟨hne, α, β, hαβ, huα, hvβ⟩ := huv
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_biUnion.mpr ⟨α, Finset.mem_univ α, huα⟩,
       Finset.mem_biUnion.mpr ⟨β, Finset.mem_univ β, hvβ⟩⟩,
      (multipartitePointGraph_adj P u v).mpr ⟨hne, α, β, hαβ, huα, hvβ⟩⟩
  suffices hmain : ∀ n : ℕ, ∀ q ∈ pairSet, rank q ≤ n →
      ∃ w : (multiSpanner P ε).Walk q.1 q.2, walkWeight dist w ≤ (3 + ε) * dist q.1 q.2 from
    hmain (rank (a, b)) (a, b) (to_pairSet hab) le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rintro ⟨u, v⟩ huv hrank
    have huv_adj : (multipartitePointGraph P).Adj u v := (Finset.mem_filter.mp huv).2
    have huv_ne : u ≠ v := huv_adj.ne
    have huv_mem := Finset.mem_product.mp (Finset.mem_filter.mp huv).1
    have huU : u ∈ U := huv_mem.1
    have hvU : v ∈ U := huv_mem.2
    have hcol_ne : multiColorOf P u ≠ multiColorOf P v := by
      rw [multipartitePointGraph_adj] at huv_adj
      obtain ⟨_, α, β, hαβ, huα, hvβ⟩ := huv_adj
      rw [multiColorOf_eq_of_mem hdisj huα, multiColorOf_eq_of_mem hdisj hvβ]
      exact Fin.val_ne_iff.mpr hαβ
    have hIH : ∀ a' b', (multipartitePointGraph P).Adj a' b' → dist a' b' < dist u v →
        ∃ w : (multiSpanner P ε).Walk a' b', walkWeight dist w ≤ (3 + ε) * dist a' b' := by
      intro a' b' hab' hlt
      have hab'_mem := to_pairSet hab'
      have hrank_lt : rank (a', b') < rank (u, v) := by
        refine Finset.card_lt_card ?_
        refine Finset.ssubset_iff_of_subset ?_ |>.mpr
          ⟨(a', b'), Finset.mem_filter.mpr ⟨hab'_mem, hlt⟩, by simp⟩
        intro q hq
        obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
        exact Finset.mem_filter.mpr ⟨hq1, lt_trans hq2 hlt⟩
      exact ih (rank (a', b')) (lt_of_lt_of_le hrank_lt hrank) (a', b') hab'_mem le_rfl
    obtain ⟨θ, hθ, p, i, j, s, hs_or, htiles⟩ :=
      spacing_lemma hε0 hε1 (by norm_num : 1 ≤ 14) (by norm_num : 14 ≤ 14) huv_ne
    have hs : s ∈ ({14, 15} : Finset ℕ) := by rcases hs_or with rfl | rfl <;> simp
    have hshift_ex : ∃ shift : Bool,
        u ∈ multiTile shift ε θ (scaleFactor 14 p) i j ∧
          v ∈ multiTile shift ε θ (scaleFactor 14 p) (i + s) j := by
      rcases htiles with ⟨hu_t, hv_t⟩ | ⟨hu_st, hv_st⟩
      · exact ⟨false, (multiTile_false _ _ _ _ _).symm ▸ hu_t,
          (multiTile_false _ _ _ _ _).symm ▸ hv_t⟩
      · exact ⟨true, (multiTile_true _ _ _ _ _).symm ▸ hu_st,
          (multiTile_true _ _ _ _ _).symm ▸ hv_st⟩
    obtain ⟨shift, huT, hvT⟩ := hshift_ex
    let lam := scaleFactor 14 p
    have hlam : 0 < lam := scaleFactor_pos 14 p
    have huT₁ : u ∈ multiTilePts U ε shift θ lam i j := mem_multiTilePts_iff.mpr ⟨huU, huT⟩
    have hvT₂ : v ∈ multiTilePts U ε shift θ lam (i + s) j := mem_multiTilePts_iff.mpr ⟨hvU, hvT⟩
    have hp_range : p ∈ multiScaleRange U :=
      mem_multiScaleRange_of_separated hε0 hε1 hs huT₁ hvT₂
    have hidx_act : (i, j) ∈ multiActiveIdxs U ε shift θ lam :=
      (mem_multiActiveIdxs_iff hε0 hlam).mpr ⟨u, huT₁⟩
    have hadj_of_mem : ∀ {p₁ p₂ : EuclideanSpace ℝ (Fin 2)},
        s(p₁, p₂) ∈ multiPairEdges P ε shift θ p i j s → (multiSpanner P ε).Adj p₁ p₂ := by
      intro p₁ p₂ he
      obtain ⟨q₁, q₂, hq, _, _, hqcol⟩ := multiPairEdges_endpoints he
      have hne12 : p₁ ≠ p₂ := by
        rcases Sym2.eq_iff.mp hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact fun h => hqcol (by rw [h])
      rw [multiSpanner, SimpleGraph.fromEdgeSet_adj]
      refine ⟨?_, hne12⟩
      dsimp [multiSpannerEdgeFinset]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hdisj h)]
      exact Finset.mem_biUnion.mpr ⟨θ, hθ, Finset.mem_biUnion.mpr ⟨shift, Finset.mem_univ _,
        Finset.mem_biUnion.mpr ⟨p, hp_range, Finset.mem_biUnion.mpr ⟨(i, j), hidx_act,
          Finset.mem_biUnion.mpr ⟨s, hs, he⟩⟩⟩⟩⟩
    have hdist_lb : 13 * lam ≤ dist u v := le_dist_multiTile_sep14 hlam hs huT hvT
    have hIH_lam : ∀ a' b', (multipartitePointGraph P).Adj a' b' → dist a' b' < 13 * lam →
        ∃ w : (multiSpanner P ε).Walk a' b', walkWeight dist w ≤ (3 + ε) * dist a' b' :=
      fun a' b' hab' hlt => hIH a' b' hab' (lt_of_lt_of_le hlt hdist_lb)
    by_cases hmono1 : multiIsMono P (multiNeighborhoodPts U ε shift θ lam i j) <;>
      by_cases hmono2 : multiIsMono P (multiNeighborhoodPts U ε shift θ lam (i + s) j)
    · exact multi_stretch_case1 hε0 hs huT hvT huT₁ hvT₂ hcol_ne hdist_lb
        hadj_of_mem hmono1 hmono2
    · exact multi_stretch_case2L hdisj hε0 hε1 hs huT huT₁ hvT₂ hdist_lb hIH_lam
        hadj_of_mem hmono1 hmono2
    · exact multi_stretch_case2R hdisj hε0 hε1 hs hvT huT₁ hvT₂ hdist_lb hIH_lam
        hadj_of_mem hmono1 hmono2
    · exact multi_stretch_case3 hdisj hε0 hε1 hs huU huT huT₁ hvT₂ hdist_lb hIH_lam
        hadj_of_mem hmono1 hmono2

end MultiStretch

end Papers.arxiv_2607_10062

end
