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
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Max
public import Papers.arxiv_2607_10062.Basic
public import Papers.arxiv_2607_10062.Tiling

import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Planar Bichromatic `(3 + ε)`-Spanner Construction

This module formalizes the planar bichromatic `(3 + ε)`-spanner construction and literal-statement
counterexample from "Bichromatic Geometric Spanners" (`arXiv:2607.10062v2`, Section 2.2):

* **Generalized tiles and `3 × 3` neighborhoods**: `genTile` unifies unshifted tiles
  `tile ε θ lam i j` and half-height shifted tiles `shiftedTile ε θ lam i j`, and
  `genTileNeighborhood` forms the `3 × 3` union of neighboring tiles, with coordinate
  characterizations `mem_genTile_iff` and `mem_genTileNeighborhood_coords` and Euclidean
  distance bounds (`dist_genTile_neighborhood_le`, `dist_genTileNeighborhood_le`,
  `dist_genTile_sep_neighborhood_le`, `dist_genTileNeighborhood_sep_tile_le`,
  `dist_genTileNeighborhood_sep_le`, `le_dist_genTile_sep`).
* **Extreme representatives and pair edges**: `rightmostIn` and `leftmostIn` select points in a
  nonempty finite planar set maximizing or minimizing the clockwise-rotated `x`-coordinate, with
  membership and extremality lemmas `rightmostIn_mem`, `rightmostIn_spec`, `leftmostIn_mem`,
  and `leftmostIn_spec`. `pairEdges` implements Cases 0–3 for separation parameter `μ = 11`
  and column offsets `s ∈ {11, 12}` across both unshifted and shifted tilings, generating
  `bichromaticSpanner` and `bichromaticSpanner_le`.
* **Literal-construction counterexample**: `bichromaticSpannerLiteral` models the literal
  Section 2.2 construction (`μ = 9`, fixed column offset `10`, both unshifted and shifted
  tiles), and `literal_spanner_counterexample` proves that it is empty and fails to be a
  `(3 + ε)`-spanner on `ε = 7 / 100`, `R = {mkR2 (1 / 10000) 0}`, `B = {mkR2 (902 / 100) 0}`.

## Main declarations

* `Papers.arxiv_2607_10062.genTile`, `Papers.arxiv_2607_10062.genTileNeighborhood`
* `Papers.arxiv_2607_10062.dist_genTile_neighborhood_le`,
  `Papers.arxiv_2607_10062.dist_genTileNeighborhood_le`,
  `Papers.arxiv_2607_10062.dist_genTile_sep_neighborhood_le`,
  `Papers.arxiv_2607_10062.dist_genTileNeighborhood_sep_tile_le`,
  `Papers.arxiv_2607_10062.dist_genTileNeighborhood_sep_le`,
  `Papers.arxiv_2607_10062.le_dist_genTile_sep`
* `Papers.arxiv_2607_10062.rightmostIn`, `Papers.arxiv_2607_10062.leftmostIn`
* `Papers.arxiv_2607_10062.pairEdges`, `Papers.arxiv_2607_10062.bichromaticSpanner`,
  `Papers.arxiv_2607_10062.bichromaticSpanner_le`
* `Papers.arxiv_2607_10062.bichromaticSpannerLiteral`,
  `Papers.arxiv_2607_10062.literal_spanner_counterexample`

## Source correspondence

* Section 2.2 (`subsec:construct`): `rightmostIn`, `leftmostIn`, `pairEdges`,
  `bichromaticSpanner`, `bichromaticSpanner_le`, `bichromaticSpannerLiteral`,
  `literal_spanner_counterexample`.

## Formalization notes

Two statement discrepancies in Sections 2.2–2.3 of `arXiv:2607.10062v2` are resolved here
(in `v2`, `arxiv-main.tex:316` already includes both unshifted tiles `T_{θ, λ}` and
translated tiles `T'_{θ, λ}`):
1. Both column offsets `s ∈ {μ, μ + 1}` must be included (rather than only `i + μ + 1`).
2. Using separation constant `μ = 11` (`s ∈ {11, 12}`) ensures `10 λ` horizontal separation,
   dominating the resulting Case 2 (`(29 + 47 ε / 7) λ`) and Case 3 (`(27 + 81 ε / 14) λ`)
   inductive bounds by `(3 + ε) · 10 λ` (whereas `μ = 9` or `μ = 10` leaves worst-case bounds
   exceeding `(3 + ε) · (μ - 1) λ` for small `ε`).
`literal_spanner_counterexample` exhibits a concrete two-point instance where the literal
Section 2.2 construction (including both unshifted and shifted tiles) produces no edges.
-/

public section

namespace Papers.arxiv_2607_10062

/-! ### Generalized tiles and 3x3 neighborhoods -/

section TilesAndNeighborhoods

/-- Generalized planar rectangular tile `T_{θ, λ}(i, j)` when `shift = false` and half-height
shifted tile `T'_{θ, λ}(i, j)` when `shift = true`. -/
@[expose] def genTile (shift : Bool) (ε θ lam : ℝ) (i j : ℤ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  if shift then shiftedTile ε θ lam i j else tile ε θ lam i j

@[simp]
theorem genTile_false (ε θ lam : ℝ) (i j : ℤ) :
    genTile false ε θ lam i j = tile ε θ lam i j := by
  rfl

@[simp]
theorem genTile_true (ε θ lam : ℝ) (i j : ℤ) :
    genTile true ε θ lam i j = shiftedTile ε θ lam i j := by
  rfl

theorem mem_genTile_iff {shift : Bool} {ε θ lam : ℝ} (hlam : 0 < lam) {i j : ℤ}
    {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ genTile shift ε θ lam i j ↔
      (i - 1 : ℝ) * lam ≤ (rotCW θ p) 0 ∧ (rotCW θ p) 0 ≤ (i : ℝ) * lam ∧
        (if shift then ((j : ℝ) - 1 / 2) * delta ε * lam
          else (j - 1 : ℝ) * delta ε * lam) ≤ (rotCW θ p) 1 ∧
        (rotCW θ p) 1 ≤ (if shift then ((j : ℝ) + 1 / 2) * delta ε * lam
          else (j : ℝ) * delta ε * lam) := by
  cases shift
  · simp [genTile, mem_tile_iff hlam]
  · simp [genTile, mem_shiftedTile_iff hlam]

/-- The `3 × 3` tile neighborhood `N_{θ, λ}(i, j)` (or `N'_{θ, λ}(i, j)`) consisting of
`genTile shift ε θ lam (i + di) (j + dj)` for `di, dj ∈ {-1, 0, 1}`. -/
def genTileNeighborhood (shift : Bool) (ε θ lam : ℝ) (i j : ℤ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  ⋃ di ∈ ({-1, 0, 1} : Finset ℤ), ⋃ dj ∈ ({-1, 0, 1} : Finset ℤ),
    genTile shift ε θ lam (i + di) (j + dj)

/-- Membership characterization for `genTileNeighborhood`. -/
theorem mem_genTileNeighborhood_iff {shift : Bool} {ε θ lam : ℝ} {i j : ℤ}
    {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ genTileNeighborhood shift ε θ lam i j ↔
      ∃ di ∈ ({-1, 0, 1} : Finset ℤ), ∃ dj ∈ ({-1, 0, 1} : Finset ℤ),
        p ∈ genTile shift ε θ lam (i + di) (j + dj) := by
  simp [genTileNeighborhood]

/-- Every tile is contained in its `3 × 3` neighborhood. -/
theorem subset_genTileNeighborhood (shift : Bool) (ε θ lam : ℝ) (i j : ℤ) :
    genTile shift ε θ lam i j ⊆ genTileNeighborhood shift ε θ lam i j := by
  intro p hp
  exact mem_genTileNeighborhood_iff.mpr ⟨0, by simp, 0, by simp, by simpa using hp⟩

/-- Coordinate bounds for points in a `3 × 3` tile neighborhood. -/
theorem mem_genTileNeighborhood_coords {shift : Bool} {ε θ lam : ℝ}
    (hlam : 0 < lam) {i j : ℤ} {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ genTileNeighborhood shift ε θ lam i j) :
    (i - 2 : ℝ) * lam ≤ (rotCW θ p) 0 ∧ (rotCW θ p) 0 ≤ (i + 1 : ℝ) * lam ∧
      (if shift then ((j : ℝ) - 3 / 2) * delta ε * lam
        else (j - 2 : ℝ) * delta ε * lam) ≤ (rotCW θ p) 1 ∧
      (rotCW θ p) 1 ≤ (if shift then ((j : ℝ) + 3 / 2) * delta ε * lam
        else (j + 1 : ℝ) * delta ε * lam) := by
  obtain ⟨di, hdi, dj, hdj, hp_tile⟩ := mem_genTileNeighborhood_iff.mp hp
  rw [mem_genTile_iff hlam] at hp_tile
  have hdi_le : (-1 : ℝ) ≤ (di : ℝ) ∧ (di : ℝ) ≤ 1 := by
    rcases (by simpa using hdi : di = -1 ∨ di = 0 ∨ di = 1) with rfl | rfl | rfl <;> norm_num
  have hdj_le : (-1 : ℝ) ≤ (dj : ℝ) ∧ (dj : ℝ) ≤ 1 := by
    rcases (by simpa using hdj : dj = -1 ∨ dj = 0 ∨ dj = 1) with rfl | rfl | rfl <;> norm_num
  have hδlam : 0 ≤ delta ε * lam := mul_nonneg (delta_nonneg ε) hlam.le
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; linarith) hlam.le) hp_tile.1
  · exact le_trans hp_tile.2.1 (mul_le_mul_of_nonneg_right (by push_cast; linarith) hlam.le)
  · cases shift
    · simp only [Bool.false_eq_true, ↓reduceIte] at hp_tile ⊢
      have hlo : (j - 2 : ℝ) ≤ ((j + dj : ℤ) - 1 : ℝ) := by push_cast; linarith
      have hmul := mul_le_mul_of_nonneg_right hlo hδlam
      rw [← mul_assoc, ← mul_assoc] at hmul
      exact le_trans hmul hp_tile.2.2.1
    · simp only [↓reduceIte] at hp_tile ⊢
      have hlo : ((j : ℝ) - 3 / 2) ≤ (((j + dj : ℤ) : ℝ) - 1 / 2) := by push_cast; linarith
      have hmul := mul_le_mul_of_nonneg_right hlo hδlam
      rw [← mul_assoc, ← mul_assoc] at hmul
      exact le_trans hmul hp_tile.2.2.1
  · cases shift
    · simp only [Bool.false_eq_true, ↓reduceIte] at hp_tile ⊢
      have hhi : ((j + dj : ℤ) : ℝ) ≤ (j + 1 : ℝ) := by push_cast; linarith
      have hmul := mul_le_mul_of_nonneg_right hhi hδlam
      rw [← mul_assoc, ← mul_assoc] at hmul
      exact le_trans hp_tile.2.2.2 hmul
    · simp only [↓reduceIte] at hp_tile ⊢
      have hhi : (((j + dj : ℤ) : ℝ) + 1 / 2) ≤ ((j : ℝ) + 3 / 2) := by push_cast; linarith
      have hmul := mul_le_mul_of_nonneg_right hhi hδlam
      rw [← mul_assoc, ← mul_assoc] at hmul
      exact le_trans hp_tile.2.2.2 hmul

private theorem dist_eq_sqrt_sq (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q = Real.sqrt ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

private theorem dist_le_lam_mul_sqrt {ε θ lam A B : ℝ} (hlam : 0 < lam)
    {p q : EuclideanSpace ℝ (Fin 2)}
    (hx : |(rotCW θ p) 0 - (rotCW θ q) 0| ≤ A * lam)
    (hy : |(rotCW θ p) 1 - (rotCW θ q) 1| ≤ B * delta ε * lam) :
    dist p q ≤ lam * Real.sqrt (A ^ 2 + (B * delta ε) ^ 2) := by
  rw [← dist_rotCW θ p q, dist_eq_sqrt_sq]
  have hx2 : ((rotCW θ p) 0 - (rotCW θ q) 0) ^ 2 ≤ (A * lam) ^ 2 := by
    simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg ((rotCW θ p) 0 - (rotCW θ q) 0)]) hx
  have hy2 : ((rotCW θ p) 1 - (rotCW θ q) 1) ^ 2 ≤ (B * delta ε * lam) ^ 2 := by
    simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg ((rotCW θ p) 1 - (rotCW θ q) 1)]) hy
  calc Real.sqrt (((rotCW θ p) 0 - (rotCW θ q) 0) ^ 2 +
        ((rotCW θ p) 1 - (rotCW θ q) 1) ^ 2)
      ≤ Real.sqrt (lam ^ 2 * (A ^ 2 + (B * delta ε) ^ 2)) :=
        Real.sqrt_le_sqrt (by linarith [show (A * lam) ^ 2 + (B * delta ε * lam) ^ 2 =
          lam ^ 2 * (A ^ 2 + (B * delta ε) ^ 2) by ring])
    _ = lam * Real.sqrt (A ^ 2 + (B * delta ε) ^ 2) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hlam.le]

private theorem dist_le_of_rotCW_diag {ε θ lam A : ℝ} (hε : 0 ≤ ε) (hlam : 0 < lam)
    (hA : 0 ≤ A) {p q : EuclideanSpace ℝ (Fin 2)}
    (hx : |(rotCW θ p) 0 - (rotCW θ q) 0| ≤ A * lam)
    (hy : |(rotCW θ p) 1 - (rotCW θ q) 1| ≤ A * delta ε * lam) :
    dist p q ≤ A * lam * (1 + ε / 14) := by
  have h1 := dist_le_lam_mul_sqrt hlam hx hy
  have h2 : Real.sqrt (A ^ 2 + (A * delta ε) ^ 2) = A * Real.sqrt (1 ^ 2 + delta ε ^ 2) := by
    rw [show A ^ 2 + (A * delta ε) ^ 2 = A ^ 2 * (1 ^ 2 + delta ε ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hA]
  have h3 : Real.sqrt (1 ^ 2 + delta ε ^ 2) ≤ 1 + ε / 14 := by
    have h := sqrt_add_sq_le le_rfl (delta_nonneg ε)
    rw [sq_delta hε] at h ⊢; linarith
  rw [h2] at h1
  calc dist p q ≤ lam * (A * Real.sqrt (1 ^ 2 + delta ε ^ 2)) := h1
    _ ≤ lam * (A * (1 + ε / 14)) := by gcongr
    _ = A * lam * (1 + ε / 14) := by ring

private theorem dist_le_of_rotCW_bound {ε θ lam A B C : ℝ} (hε : 0 ≤ ε) (hlam : 0 < lam)
    (hA : 1 ≤ A) (hB : 0 ≤ B) {p q : EuclideanSpace ℝ (Fin 2)}
    (hx : |(rotCW θ p) 0 - (rotCW θ q) 0| ≤ A * lam)
    (hy : |(rotCW θ p) 1 - (rotCW θ q) 1| ≤ B * delta ε * lam)
    (hC : C = A + B ^ 2 * ε / 14) :
    dist p q ≤ lam * C := by
  have h1 := dist_le_lam_mul_sqrt hlam hx hy
  have h2 := sqrt_add_sq_le hA (mul_nonneg hB (delta_nonneg ε))
  have h2' : Real.sqrt (A ^ 2 + (B * delta ε) ^ 2) ≤ C := by
    rw [mul_pow, sq_delta hε] at h2 ⊢
    linarith [show B ^ 2 * (ε / 7) / 2 = B ^ 2 * ε / 14 by ring]
  exact le_trans h1 (mul_le_mul_of_nonneg_left h2' hlam.le)

private theorem abs_rotCW_one_tile_neighborhood {shift : Bool} {ε θ lam : ℝ}
    (hlam : 0 < lam) {i₁ i₂ j : ℤ} {p q : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ genTile shift ε θ lam i₁ j)
    (hq : q ∈ genTileNeighborhood shift ε θ lam i₂ j) :
    |(rotCW θ p) 1 - (rotCW θ q) 1| ≤ 2 * delta ε * lam := by
  rw [mem_genTile_iff hlam] at hp
  have hqc := mem_genTileNeighborhood_coords hlam hq
  cases shift
  · simp only [Bool.false_eq_true, ↓reduceIte] at hp hqc
    rw [abs_le]
    constructor <;> linarith
  · simp only [↓reduceIte] at hp hqc
    rw [abs_le]
    constructor <;> linarith

private theorem abs_rotCW_one_neighborhood_neighborhood {shift : Bool} {ε θ lam : ℝ}
    (hlam : 0 < lam) {i₁ i₂ j : ℤ} {p q : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ genTileNeighborhood shift ε θ lam i₁ j)
    (hq : q ∈ genTileNeighborhood shift ε θ lam i₂ j) :
    |(rotCW θ p) 1 - (rotCW θ q) 1| ≤ 3 * delta ε * lam := by
  have hpc := mem_genTileNeighborhood_coords hlam hp
  have hqc := mem_genTileNeighborhood_coords hlam hq
  cases shift
  · simp only [Bool.false_eq_true, ↓reduceIte] at hpc hqc
    rw [abs_le]
    constructor <;> linarith
  · simp only [↓reduceIte] at hpc hqc
    rw [abs_le]
    constructor <;> linarith

/-- Any point in a tile and any point in its `3 × 3` neighborhood are at distance at most
`2 * lam * (1 + ε / 14)`. -/
theorem dist_genTile_neighborhood_le {shift : Bool} {ε θ lam : ℝ}
    (hε0 : 0 < ε) (hlam : 0 < lam) {i j : ℤ} {p q : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ genTile shift ε θ lam i j)
    (hq : q ∈ genTileNeighborhood shift ε θ lam i j) :
    dist p q ≤ 2 * lam * (1 + ε / 14) := by
  have hpc := (mem_genTile_iff hlam).mp hp
  have hqc := mem_genTileNeighborhood_coords hlam hq
  have hx : |(rotCW θ p) 0 - (rotCW θ q) 0| ≤ 2 * lam := by
    rw [abs_le]
    constructor <;> linarith
  exact dist_le_of_rotCW_diag hε0.le hlam (by norm_num) hx
    (abs_rotCW_one_tile_neighborhood hlam hp hq)

/-- Any two points in the same `3 × 3` tile neighborhood are at distance at most
`3 * lam * (1 + ε / 14)`. -/
theorem dist_genTileNeighborhood_le {shift : Bool} {ε θ lam : ℝ}
    (hε0 : 0 < ε) (hlam : 0 < lam) {i j : ℤ} {q₁ q₂ : EuclideanSpace ℝ (Fin 2)}
    (hq₁ : q₁ ∈ genTileNeighborhood shift ε θ lam i j)
    (hq₂ : q₂ ∈ genTileNeighborhood shift ε θ lam i j) :
    dist q₁ q₂ ≤ 3 * lam * (1 + ε / 14) := by
  have hq₁c := mem_genTileNeighborhood_coords hlam hq₁
  have hq₂c := mem_genTileNeighborhood_coords hlam hq₂
  have hx : |(rotCW θ q₁) 0 - (rotCW θ q₂) 0| ≤ 3 * lam := by
    rw [abs_le]
    constructor <;> linarith
  exact dist_le_of_rotCW_diag hε0.le hlam (by norm_num) hx
    (abs_rotCW_one_neighborhood_neighborhood hlam hq₁ hq₂)

private theorem rotCW_zero_sep_neighborhood {shift : Bool} {ε θ lam : ℝ} (hlam : 0 < lam)
    {i j : ℤ} {s : ℕ} (hs : s ∈ ({11, 12} : Finset ℕ)) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ genTileNeighborhood shift ε θ lam (i + s) j) :
    (i + 9 : ℝ) * lam ≤ (rotCW θ p) 0 ∧ (rotCW θ p) 0 ≤ (i + 13 : ℝ) * lam := by
  have hpc := mem_genTileNeighborhood_coords hlam hp
  have hs_le : (11 : ℝ) ≤ (s : ℝ) ∧ (s : ℝ) ≤ 12 := by
    rcases (by simpa using hs : s = 11 ∨ s = 12) with rfl | rfl <;> norm_num
  exact ⟨le_trans (mul_le_mul_of_nonneg_right (by push_cast; linarith) hlam.le) hpc.1,
    le_trans hpc.2.1 (mul_le_mul_of_nonneg_right (by push_cast; linarith) hlam.le)⟩

private theorem rotCW_zero_sep_tile {shift : Bool} {ε θ lam : ℝ} (hlam : 0 < lam)
    {i j : ℤ} {s : ℕ} (hs : s ∈ ({11, 12} : Finset ℕ)) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ genTile shift ε θ lam (i + s) j) :
    (i + 10 : ℝ) * lam ≤ (rotCW θ p) 0 ∧ (rotCW θ p) 0 ≤ (i + 12 : ℝ) * lam := by
  have hpc := (mem_genTile_iff hlam).mp hp
  have hs_le : (11 : ℝ) ≤ (s : ℝ) ∧ (s : ℝ) ≤ 12 := by
    rcases (by simpa using hs : s = 11 ∨ s = 12) with rfl | rfl <;> norm_num
  exact ⟨le_trans (mul_le_mul_of_nonneg_right (by push_cast; linarith) hlam.le) hpc.1,
    le_trans hpc.2.1 (mul_le_mul_of_nonneg_right (by push_cast; linarith) hlam.le)⟩

/-- Distance bound between a point in tile `(i, j)` and a point in the `3 × 3` neighborhood
of `(i + s, j)` for `s ∈ {11, 12}`. -/
theorem dist_genTile_sep_neighborhood_le {shift : Bool} {ε θ lam : ℝ}
    (hε0 : 0 < ε) (hlam : 0 < lam) {i j : ℤ} {s : ℕ}
    (hs : s ∈ ({11, 12} : Finset ℕ)) {p₁ p₂ : EuclideanSpace ℝ (Fin 2)}
    (hp₁ : p₁ ∈ genTile shift ε θ lam i j)
    (hp₂ : p₂ ∈ genTileNeighborhood shift ε θ lam (i + s) j) :
    dist p₁ p₂ ≤ lam * (14 + 2 * ε / 7) := by
  have hp₁c := (mem_genTile_iff hlam).mp hp₁
  obtain ⟨hlo, hhi⟩ := rotCW_zero_sep_neighborhood hlam hs hp₂
  have hx : |(rotCW θ p₁) 0 - (rotCW θ p₂) 0| ≤ 14 * lam := by
    rw [abs_le]
    constructor <;> linarith
  exact dist_le_of_rotCW_bound hε0.le hlam (by norm_num) (by norm_num) hx
    (abs_rotCW_one_tile_neighborhood hlam hp₁ hp₂) (by ring)

/-- Distance bound between a point in the `3 × 3` neighborhood of `(i, j)` and a point in
tile `(i + s, j)` for `s ∈ {11, 12}`. -/
theorem dist_genTileNeighborhood_sep_tile_le {shift : Bool} {ε θ lam : ℝ}
    (hε0 : 0 < ε) (hlam : 0 < lam) {i j : ℤ} {s : ℕ}
    (hs : s ∈ ({11, 12} : Finset ℕ)) {p₁ p₂ : EuclideanSpace ℝ (Fin 2)}
    (hp₁ : p₁ ∈ genTileNeighborhood shift ε θ lam i j)
    (hp₂ : p₂ ∈ genTile shift ε θ lam (i + s) j) :
    dist p₁ p₂ ≤ lam * (14 + 2 * ε / 7) := by
  have hp₁c := mem_genTileNeighborhood_coords hlam hp₁
  obtain ⟨hlo, hhi⟩ := rotCW_zero_sep_tile hlam hs hp₂
  have hx : |(rotCW θ p₁) 0 - (rotCW θ p₂) 0| ≤ 14 * lam := by
    rw [abs_le]
    constructor <;> linarith
  have hy : |(rotCW θ p₁) 1 - (rotCW θ p₂) 1| ≤ 2 * delta ε * lam := by
    rw [abs_sub_comm]
    exact abs_rotCW_one_tile_neighborhood hlam hp₂ hp₁
  exact dist_le_of_rotCW_bound hε0.le hlam (by norm_num) (by norm_num) hx hy (by ring)

/-- Distance bound between points in `s`-separated `3 × 3` neighborhoods for `s ∈ {11, 12}`. -/
theorem dist_genTileNeighborhood_sep_le {shift : Bool} {ε θ lam : ℝ}
    (hε0 : 0 < ε) (hlam : 0 < lam) {i j : ℤ} {s : ℕ}
    (hs : s ∈ ({11, 12} : Finset ℕ)) {p₁ p₂ : EuclideanSpace ℝ (Fin 2)}
    (hp₁ : p₁ ∈ genTileNeighborhood shift ε θ lam i j)
    (hp₂ : p₂ ∈ genTileNeighborhood shift ε θ lam (i + s) j) :
    dist p₁ p₂ ≤ lam * (15 + 9 * ε / 14) := by
  have hp₁c := mem_genTileNeighborhood_coords hlam hp₁
  obtain ⟨hlo, hhi⟩ := rotCW_zero_sep_neighborhood hlam hs hp₂
  have hx : |(rotCW θ p₁) 0 - (rotCW θ p₂) 0| ≤ 15 * lam := by
    rw [abs_le]
    constructor <;> linarith
  exact dist_le_of_rotCW_bound hε0.le hlam (by norm_num) (by norm_num) hx
    (abs_rotCW_one_neighborhood_neighborhood hlam hp₁ hp₂) (by ring)

/-- Lower bound `10 * lam ≤ dist r b` for points in `s`-separated tiles with `s ∈ {11, 12}`. -/
theorem le_dist_genTile_sep {shift : Bool} {ε θ lam : ℝ} (hlam : 0 < lam)
    {i j : ℤ} {s : ℕ} (hs : s ∈ ({11, 12} : Finset ℕ))
    {r b : EuclideanSpace ℝ (Fin 2)}
    (hr : r ∈ genTile shift ε θ lam i j)
    (hb : b ∈ genTile shift ε θ lam (i + s) j) :
    10 * lam ≤ dist r b := by
  have hrc := (mem_genTile_iff hlam).mp hr
  obtain ⟨hbx, _⟩ := rotCW_zero_sep_tile hlam hs hb
  have hdx : 10 * lam ≤ (rotCW θ b) 0 - (rotCW θ r) 0 := by linarith
  rw [← dist_rotCW θ r b, dist_comm, dist_eq_sqrt_sq]
  have h1 : (10 * lam) ^ 2 ≤ ((rotCW θ b) 0 - (rotCW θ r) 0) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hdx 2
  exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ((rotCW θ b) 1 - (rotCW θ r) 1)])

end TilesAndNeighborhoods

/-! ### Extreme representatives, pair edges, and bichromatic spanner construction -/

section SpannerConstruction

/-- Classical subset of a finite set `S` satisfying a predicate `P`. -/
noncomputable def filterMem {α : Type*} (S : Finset α) (P : α → Prop) : Finset α := by
  classical
  exact S.filter P

/-- Membership characterization for `filterMem`. -/
@[simp]
theorem mem_filterMem {α : Type*} {S : Finset α} {P : α → Prop} {x : α} :
    x ∈ filterMem S P ↔ x ∈ S ∧ P x := by
  classical
  simp [filterMem]

/-- A point in a nonempty finite planar set `Q` maximizing its `x`-coordinate after clockwise
rotation through `θ`. -/
noncomputable def rightmostIn (θ : ℝ) (Q : Finset (EuclideanSpace ℝ (Fin 2)))
    (hQ : Q.Nonempty) : EuclideanSpace ℝ (Fin 2) :=
  Classical.choose (Q.exists_max_image (fun q ↦ (rotCW θ q) 0) hQ)

/-- Membership of `rightmostIn θ Q hQ` in `Q`. -/
theorem rightmostIn_mem (θ : ℝ) (Q : Finset (EuclideanSpace ℝ (Fin 2)))
    (hQ : Q.Nonempty) : rightmostIn θ Q hQ ∈ Q :=
  (Classical.choose_spec (Q.exists_max_image (fun q ↦ (rotCW θ q) 0) hQ)).1

/-- Maximality of the rotated `x`-coordinate of `rightmostIn θ Q hQ` over `Q`. -/
theorem rightmostIn_spec (θ : ℝ) (Q : Finset (EuclideanSpace ℝ (Fin 2)))
    (hQ : Q.Nonempty) {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ Q) :
    (rotCW θ q) 0 ≤ (rotCW θ (rightmostIn θ Q hQ)) 0 :=
  (Classical.choose_spec (Q.exists_max_image (fun q ↦ (rotCW θ q) 0) hQ)).2 q hq

/-- A point in a nonempty finite planar set `Q` minimizing its `x`-coordinate after clockwise
rotation through `θ`. -/
noncomputable def leftmostIn (θ : ℝ) (Q : Finset (EuclideanSpace ℝ (Fin 2)))
    (hQ : Q.Nonempty) : EuclideanSpace ℝ (Fin 2) :=
  Classical.choose (Q.exists_min_image (fun q ↦ (rotCW θ q) 0) hQ)

/-- Membership of `leftmostIn θ Q hQ` in `Q`. -/
theorem leftmostIn_mem (θ : ℝ) (Q : Finset (EuclideanSpace ℝ (Fin 2)))
    (hQ : Q.Nonempty) : leftmostIn θ Q hQ ∈ Q :=
  (Classical.choose_spec (Q.exists_min_image (fun q ↦ (rotCW θ q) 0) hQ)).1

/-- Minimality of the rotated `x`-coordinate of `leftmostIn θ Q hQ` over `Q`. -/
theorem leftmostIn_spec (θ : ℝ) (Q : Finset (EuclideanSpace ℝ (Fin 2)))
    (hQ : Q.Nonempty) {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ Q) :
    (rotCW θ (leftmostIn θ Q hQ)) 0 ≤ (rotCW θ q) 0 :=
  (Classical.choose_spec (Q.exists_min_image (fun q ↦ (rotCW θ q) 0) hQ)).2 q hq

/-- Edges added by Cases 0–3 for separation constant `μ` between `s`-separated tiles `(i, j)`
and `(i + s, j)` at scale `scaleFactor μ p`, angle `θ`, and shift flag `shift`. -/
noncomputable def tilePairEdges (μ : ℕ) (R B : Finset (EuclideanSpace ℝ (Fin 2)))
    (ε : ℝ) (shift : Bool) (θ : ℝ) (p i j : ℤ) (s : ℕ) :
    Finset (Sym2 (EuclideanSpace ℝ (Fin 2))) := by
  classical
  exact (
    let lam := scaleFactor μ p
    let T₁ := genTile shift ε θ lam i j
    let T₂ := genTile shift ε θ lam (i + s) j
    let N₁ := genTileNeighborhood shift ε θ lam i j
    let N₂ := genTileNeighborhood shift ε θ lam (i + s) j
    let S₁ := filterMem (R ∪ B) (· ∈ T₁)
    let S₂ := filterMem (R ∪ B) (· ∈ T₂)
    if hAct : S₁.Nonempty ∧ S₂.Nonempty then
      let T₁R := filterMem R (· ∈ T₁)
      let T₁B := filterMem B (· ∈ T₁)
      let T₂R := filterMem R (· ∈ T₂)
      let T₂B := filterMem B (· ∈ T₂)
      let N₁R := filterMem R (· ∈ N₁)
      let N₁B := filterMem B (· ∈ N₁)
      let N₂R := filterMem R (· ∈ N₂)
      let N₂B := filterMem B (· ∈ N₂)
      if h1R : N₁R.Nonempty then
        if h1B : N₁B.Nonempty then
          if h2R : N₂R.Nonempty then
            if h2B : N₂B.Nonempty then
              let rStar := rightmostIn θ N₁R h1R
              let bStar := leftmostIn θ N₂B h2B
              let bStar2 := rightmostIn θ N₁B h1B
              let rStar2 := leftmostIn θ N₂R h2R
              let e₁ := s(rStar, bStar)
              let e₂ := s(rStar2, bStar2)
              {e₁, e₂}
            else
              let bStar2 := rightmostIn θ N₁B h1B
              T₂R.image fun r ↦ s(bStar2, r)
          else
            if h2B : N₂B.Nonempty then
              let rStar := rightmostIn θ N₁R h1R
              T₂B.image fun b ↦ s(rStar, b)
            else
              ∅
        else
          if h2R : N₂R.Nonempty then
            if h2B : N₂B.Nonempty then
              let bStar := leftmostIn θ N₂B h2B
              T₁R.image fun r ↦ s(bStar, r)
            else
              ∅
          else
            if h2B : N₂B.Nonempty then
              let rStar := rightmostIn θ N₁R h1R
              let bStar := leftmostIn θ N₂B h2B
              let e₁ := s(rStar, bStar)
              {e₁} ∪ (T₂B.image fun b ↦ s(rStar, b)) ∪
                (T₁R.image fun r ↦ s(bStar, r))
            else
              ∅
      else
        if h1B : N₁B.Nonempty then
          if h2R : N₂R.Nonempty then
            if h2B : N₂B.Nonempty then
              let rStar2 := leftmostIn θ N₂R h2R
              T₁B.image fun b ↦ s(rStar2, b)
            else
              let bStar2 := rightmostIn θ N₁B h1B
              let rStar2 := leftmostIn θ N₂R h2R
              let e₁ := s(rStar2, bStar2)
              {e₁} ∪ (T₂R.image fun r ↦ s(bStar2, r)) ∪
                (T₁B.image fun b ↦ s(rStar2, b))
          else
            ∅
        else
          ∅
    else
      ∅)

/-- Pair edges for separation constant `μ = 11` between tiles `(i, j)` and `(i + s, j)`. -/
noncomputable def pairEdges (R B : Finset (EuclideanSpace ℝ (Fin 2)))
    (ε : ℝ) (shift : Bool) (θ : ℝ) (p i j : ℤ) (s : ℕ) :
    Finset (Sym2 (EuclideanSpace ℝ (Fin 2))) :=
  tilePairEdges 11 R B ε shift θ p i j s

/-- Edge set of the planar bichromatic `(3 + ε)`-spanner `bichromaticSpanner R B ε`. -/
noncomputable def bichromaticSpannerEdgeSet (R B : Finset (EuclideanSpace ℝ (Fin 2))) (ε : ℝ) :
    Set (Sym2 (EuclideanSpace ℝ (Fin 2))) :=
  ⋃ θ ∈ angleSet ε 11, ⋃ shift : Bool, ⋃ p : ℤ, ⋃ i : ℤ, ⋃ j : ℤ,
    ⋃ s ∈ ({11, 12} : Finset ℕ),
      (pairEdges R B ε shift θ p i j s : Set (Sym2 (EuclideanSpace ℝ (Fin 2))))

/-- The planar bichromatic `(3 + ε)`-spanner graph on `R ∪ B`. -/
noncomputable def bichromaticSpanner (R B : Finset (EuclideanSpace ℝ (Fin 2))) (ε : ℝ) :
    SimpleGraph (EuclideanSpace ℝ (Fin 2)) :=
  SimpleGraph.fromEdgeSet (bichromaticSpannerEdgeSet R B ε)

private theorem tilePairEdges_mem_RB {μ : ℕ}
    {R B : Finset (EuclideanSpace ℝ (Fin 2))} {ε : ℝ} {shift : Bool} {θ : ℝ}
    {p i j : ℤ} {s : ℕ} {e : Sym2 (EuclideanSpace ℝ (Fin 2))}
    (he : e ∈ tilePairEdges μ R B ε shift θ p i j s) :
    ∃ x ∈ R, ∃ y ∈ B, e = s(x, y) := by
  classical
  have hImgR : ∀ {y : EuclideanSpace ℝ (Fin 2)} {Q : Finset (EuclideanSpace ℝ (Fin 2))},
      y ∈ B → (∀ q ∈ Q, q ∈ R) → e ∈ Q.image (fun q ↦ s(y, q)) →
      ∃ x ∈ R, ∃ z ∈ B, e = s(x, z) := by
    intro y Q hy hQ himg
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp himg
    exact ⟨q, hQ q hq, y, hy, Sym2.eq_swap⟩
  have hImgB : ∀ {x : EuclideanSpace ℝ (Fin 2)} {Q : Finset (EuclideanSpace ℝ (Fin 2))},
      x ∈ R → (∀ q ∈ Q, q ∈ B) → e ∈ Q.image (fun q ↦ s(x, q)) →
      ∃ z ∈ R, ∃ y ∈ B, e = s(z, y) := by
    intro x Q hx hQ himg
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp himg
    exact ⟨x, hx, q, hQ q hq, rfl⟩
  have hSingUnion : ∀ {x y : EuclideanSpace ℝ (Fin 2)}
      {Q₂ Q₁ : Finset (EuclideanSpace ℝ (Fin 2))},
      x ∈ R → y ∈ B → (∀ q ∈ Q₂, q ∈ B) → (∀ q ∈ Q₁, q ∈ R) →
      e ∈ ({s(x, y)} ∪ (Q₂.image fun b ↦ s(x, b)) ∪ (Q₁.image fun r ↦ s(y, r))) →
      ∃ z ∈ R, ∃ w ∈ B, e = s(z, w) := by
    intro x y Q₂ Q₁ hx hy hQ₂ hQ₁ hu
    simp only [Finset.mem_union, Finset.mem_singleton] at hu
    rcases hu with (rfl | h2) | h1
    · exact ⟨x, hx, y, hy, rfl⟩
    · exact hImgB hx hQ₂ h2
    · exact hImgR hy hQ₁ h1
  unfold tilePairEdges at he
  dsimp only at he
  by_cases hAct :
      (filterMem (R ∪ B) (· ∈ genTile shift ε θ (scaleFactor μ p) i j)).Nonempty ∧
      (filterMem (R ∪ B) (· ∈ genTile shift ε θ (scaleFactor μ p) (i + s) j)).Nonempty
  · rw [dite_eq_left_of_eq_true (eq_true hAct)] at he
    let P₂R :=
      (filterMem R (· ∈ genTileNeighborhood shift ε θ (scaleFactor μ p) (i + s) j)).Nonempty
    let P₂B :=
      (filterMem B (· ∈ genTileNeighborhood shift ε θ (scaleFactor μ p) (i + s) j)).Nonempty
    by_cases h1R :
        (filterMem R (· ∈ genTileNeighborhood shift ε θ (scaleFactor μ p) i j)).Nonempty
    · rw [dite_eq_left_of_eq_true (eq_true h1R)] at he
      by_cases h1B :
          (filterMem B (· ∈ genTileNeighborhood shift ε θ (scaleFactor μ p) i j)).Nonempty
      · rw [dite_eq_left_of_eq_true (eq_true h1B)] at he
        by_cases h2R : P₂R
        · rw [dite_eq_left_of_eq_true (eq_true h2R)] at he
          by_cases h2B : P₂B
          · rw [dite_eq_left_of_eq_true (eq_true h2B)] at he
            simp only [Finset.mem_insert, Finset.mem_singleton] at he
            rcases he with rfl | rfl
            · exact ⟨_, (mem_filterMem.mp (rightmostIn_mem θ _ h1R)).1,
                _, (mem_filterMem.mp (leftmostIn_mem θ _ h2B)).1, rfl⟩
            · exact ⟨_, (mem_filterMem.mp (leftmostIn_mem θ _ h2R)).1,
                _, (mem_filterMem.mp (rightmostIn_mem θ _ h1B)).1, rfl⟩
          · rw [dite_eq_right_of_eq_false (eq_false h2B)] at he
            exact hImgR (mem_filterMem.mp (rightmostIn_mem θ _ h1B)).1
              (fun q hq ↦ (mem_filterMem.mp hq).1) he
        · rw [dite_eq_right_of_eq_false (eq_false h2R)] at he
          by_cases h2B : P₂B
          · rw [dite_eq_left_of_eq_true (eq_true h2B)] at he
            exact hImgB (mem_filterMem.mp (rightmostIn_mem θ _ h1R)).1
              (fun q hq ↦ (mem_filterMem.mp hq).1) he
          · rw [dite_eq_right_of_eq_false (eq_false h2B)] at he; simp at he
      · rw [dite_eq_right_of_eq_false (eq_false h1B)] at he
        by_cases h2R : P₂R
        · rw [dite_eq_left_of_eq_true (eq_true h2R)] at he
          by_cases h2B : P₂B
          · rw [dite_eq_left_of_eq_true (eq_true h2B)] at he
            exact hImgR (mem_filterMem.mp (leftmostIn_mem θ _ h2B)).1
              (fun q hq ↦ (mem_filterMem.mp hq).1) he
          · rw [dite_eq_right_of_eq_false (eq_false h2B)] at he; simp at he
        · rw [dite_eq_right_of_eq_false (eq_false h2R)] at he
          by_cases h2B : P₂B
          · rw [dite_eq_left_of_eq_true (eq_true h2B)] at he
            exact hSingUnion (mem_filterMem.mp (rightmostIn_mem θ _ h1R)).1
              (mem_filterMem.mp (leftmostIn_mem θ _ h2B)).1
              (fun q hq ↦ (mem_filterMem.mp hq).1) (fun q hq ↦ (mem_filterMem.mp hq).1) he
          · rw [dite_eq_right_of_eq_false (eq_false h2B)] at he; simp at he
    · rw [dite_eq_right_of_eq_false (eq_false h1R)] at he
      by_cases h1B :
          (filterMem B (· ∈ genTileNeighborhood shift ε θ (scaleFactor μ p) i j)).Nonempty
      · rw [dite_eq_left_of_eq_true (eq_true h1B)] at he
        by_cases h2R : P₂R
        · rw [dite_eq_left_of_eq_true (eq_true h2R)] at he
          by_cases h2B : P₂B
          · rw [dite_eq_left_of_eq_true (eq_true h2B)] at he
            exact hImgB (mem_filterMem.mp (leftmostIn_mem θ _ h2R)).1
              (fun q hq ↦ (mem_filterMem.mp hq).1) he
          · rw [dite_eq_right_of_eq_false (eq_false h2B)] at he
            rw [Finset.union_right_comm] at he
            exact hSingUnion (mem_filterMem.mp (leftmostIn_mem θ _ h2R)).1
              (mem_filterMem.mp (rightmostIn_mem θ _ h1B)).1
              (fun q hq ↦ (mem_filterMem.mp hq).1) (fun q hq ↦ (mem_filterMem.mp hq).1) he
        · rw [dite_eq_right_of_eq_false (eq_false h2R)] at he; simp at he
      · rw [dite_eq_right_of_eq_false (eq_false h1B)] at he; simp at he
  · rw [dite_eq_right_of_eq_false (eq_false hAct)] at he; simp at he

/-- Membership of an edge in `tilePairEdges` yields one red and one blue endpoint. -/
theorem tilePairEdges_mem_endpoints {μ : ℕ}
    {R B : Finset (EuclideanSpace ℝ (Fin 2))} {ε : ℝ} {shift : Bool} {θ : ℝ}
    {p i j : ℤ} {s : ℕ} {e : Sym2 (EuclideanSpace ℝ (Fin 2))}
    (he : e ∈ tilePairEdges μ R B ε shift θ p i j s) :
    ∃ x ∈ R, ∃ y ∈ B, e = s(x, y) :=
  tilePairEdges_mem_RB he

/-- Definitional unfolding lemma for `pairEdges`. -/
theorem pairEdges_def (R B : Finset (EuclideanSpace ℝ (Fin 2)))
    (ε : ℝ) (shift : Bool) (θ : ℝ) (p i j : ℤ) (s : ℕ) :
    pairEdges R B ε shift θ p i j s = tilePairEdges 11 R B ε shift θ p i j s := by
  rfl

/-- Adjacency characterization for `bichromaticSpanner`. -/
theorem bichromaticSpanner_adj_iff (R B : Finset (EuclideanSpace ℝ (Fin 2))) (ε : ℝ)
    (u v : EuclideanSpace ℝ (Fin 2)) :
    (bichromaticSpanner R B ε).Adj u v ↔
      u ≠ v ∧ ∃ θ ∈ angleSet ε 11, ∃ shift : Bool, ∃ p i j : ℤ,
        ∃ s ∈ ({11, 12} : Finset ℕ), s(u, v) ∈ pairEdges R B ε shift θ p i j s := by
  rw [bichromaticSpanner, SimpleGraph.fromEdgeSet_adj, and_comm]
  simp only [bichromaticSpannerEdgeSet, Set.mem_iUnion, Finset.mem_coe, exists_prop]

/-- Membership of `s(u, v)` in `pairEdges` yields adjacency in `bichromaticSpanner` when `R` and
`B` are disjoint. -/
theorem bichromaticSpanner_adj_of_mem {R B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hdisj : Disjoint R B) {ε : ℝ} {shift : Bool} {θ : ℝ} (hθ : θ ∈ angleSet ε 11)
    {p i j : ℤ} {s : ℕ} (hs : s ∈ ({11, 12} : Finset ℕ))
    {u v : EuclideanSpace ℝ (Fin 2)}
    (he : s(u, v) ∈ pairEdges R B ε shift θ p i j s) :
    (bichromaticSpanner R B ε).Adj u v := by
  rw [bichromaticSpanner_adj_iff]
  have huv_ne : u ≠ v := by
    obtain ⟨x, hxR, y, hyB, hsym⟩ := tilePairEdges_mem_RB he
    have hxy : x ≠ y := fun h ↦ Finset.disjoint_left.mp hdisj hxR (h ▸ hyB)
    rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hxy
    · exact hxy.symm
  exact ⟨huv_ne, θ, hθ, shift, p, i, j, s, hs, he⟩

/-- Endpoints of any edge in `tilePairEdges` are adjacent in `bipartitePointGraph R B` when
`Disjoint R B`. -/
theorem bipartite_of_mem_tilePairEdges {μ : ℕ}
    {R B : Finset (EuclideanSpace ℝ (Fin 2))} (hdisj : Disjoint R B)
    {ε : ℝ} {shift : Bool} {θ : ℝ} {p i j : ℤ} {s : ℕ}
    {u v : EuclideanSpace ℝ (Fin 2)}
    (he : s(u, v) ∈ tilePairEdges μ R B ε shift θ p i j s) :
    (bipartitePointGraph R B).Adj u v := by
  obtain ⟨x, hxR, y, hyB, hsym⟩ := tilePairEdges_mem_RB he
  have hne : x ≠ y := fun h ↦ Finset.disjoint_left.mp hdisj hxR (h ▸ hyB)
  rw [Sym2.eq_iff] at hsym
  rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (bipartitePointGraph_adj R B u v).mpr ⟨hne, Or.inl ⟨hxR, hyB⟩⟩
  · exact (bipartitePointGraph_adj R B u v).mpr ⟨hne.symm, Or.inr ⟨hyB, hxR⟩⟩

/-- Every edge of `bichromaticSpanner R B ε` lies in `bipartitePointGraph R B` whenever `R` and
`B` are disjoint. -/
theorem bichromaticSpanner_le {R B : Finset (EuclideanSpace ℝ (Fin 2))} {ε : ℝ}
    (hdisj : Disjoint R B) :
    bichromaticSpanner R B ε ≤ bipartitePointGraph R B := by
  intro u v huv
  rw [bichromaticSpanner, SimpleGraph.fromEdgeSet_adj] at huv
  simp only [bichromaticSpannerEdgeSet, Set.mem_iUnion, Finset.mem_coe, exists_prop] at huv
  obtain ⟨⟨θ, _, shift, p, i, j, s, _, he⟩, _⟩ := huv
  exact bipartite_of_mem_tilePairEdges hdisj he

/-- Active-pair criterion from points in `R` and `B` inside the two separated tiles. -/
private theorem active_of_mem_tiles {μ : ℕ} {R B : Finset (EuclideanSpace ℝ (Fin 2))}
    {ε : ℝ} {shift : Bool} {θ : ℝ} {p i j : ℤ} {s : ℕ} {r b : EuclideanSpace ℝ (Fin 2)}
    (hr : r ∈ filterMem R (· ∈ genTile shift ε θ (scaleFactor μ p) i j))
    (hb : b ∈ filterMem B (· ∈ genTile shift ε θ (scaleFactor μ p) (i + s) j)) :
    (filterMem (R ∪ B) (· ∈ genTile shift ε θ (scaleFactor μ p) i j)).Nonempty ∧
      (filterMem (R ∪ B) (· ∈ genTile shift ε θ (scaleFactor μ p) (i + s) j)).Nonempty := by
  obtain ⟨hrR, hrT⟩ := mem_filterMem.mp hr
  obtain ⟨hbB, hbT⟩ := mem_filterMem.mp hb
  exact ⟨⟨r, mem_filterMem.mpr ⟨Finset.mem_union_left B hrR, hrT⟩⟩,
    ⟨b, mem_filterMem.mpr ⟨Finset.mem_union_right R hbB, hbT⟩⟩⟩

/-- Case 1 membership for `pairEdges` (`N₁` red-monochromatic, `N₂` blue-monochromatic). -/
theorem mem_pairEdges_case1 {R B : Finset (EuclideanSpace ℝ (Fin 2))}
    {ε : ℝ} {shift : Bool} {θ : ℝ} {p i j : ℤ} {s : ℕ}
    {r b : EuclideanSpace ℝ (Fin 2)}
    (hr : r ∈ filterMem R (· ∈ genTile shift ε θ (scaleFactor 11 p) i j))
    (hb : b ∈ filterMem B (· ∈ genTile shift ε θ (scaleFactor 11 p) (i + s) j))
    (h1R : (filterMem R (· ∈ genTileNeighborhood shift ε θ (scaleFactor 11 p) i j)).Nonempty)
    (h1B : ¬ (filterMem B (· ∈ genTileNeighborhood shift ε θ (scaleFactor 11 p) i j)).Nonempty)
    (h2R :
      ¬ (filterMem R (· ∈ genTileNeighborhood shift ε θ (scaleFactor 11 p) (i + s) j)).Nonempty)
    (h2B :
      (filterMem B (· ∈ genTileNeighborhood shift ε θ (scaleFactor 11 p) (i + s) j)).Nonempty) :
    let rStar := rightmostIn θ
      (filterMem R (· ∈ genTileNeighborhood shift ε θ (scaleFactor 11 p) i j)) h1R
    let bStar := leftmostIn θ
      (filterMem B (· ∈ genTileNeighborhood shift ε θ (scaleFactor 11 p) (i + s) j)) h2B
    s(r, bStar) ∈ pairEdges R B ε shift θ p i j s ∧
      s(bStar, rStar) ∈ pairEdges R B ε shift θ p i j s ∧
      s(rStar, b) ∈ pairEdges R B ε shift θ p i j s := by
  classical
  dsimp only
  unfold pairEdges tilePairEdges
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true (active_of_mem_tiles hr hb)),
    dite_eq_left_of_eq_true (eq_true h1R), dite_eq_right_of_eq_false (eq_false h1B),
    dite_eq_right_of_eq_false (eq_false h2R), dite_eq_left_of_eq_true (eq_true h2B)]
  refine ⟨?_, ?_, ?_⟩
  · simp only [Finset.mem_union, Finset.mem_image]
    right
    exact ⟨r, hr, Sym2.eq_swap⟩
  · rw [Sym2.eq_swap]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self _))
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hb))

/-- Case 2 (left monochromatic) membership for `pairEdges`. -/
theorem mem_pairEdges_case2_left {R B : Finset (EuclideanSpace ℝ (Fin 2))}
    {ε : ℝ} {shift : Bool} {θ : ℝ} {p i j : ℤ} {s : ℕ}
    {r b : EuclideanSpace ℝ (Fin 2)}
    (hr : r ∈ filterMem R (· ∈ genTile shift ε θ (scaleFactor 11 p) i j))
    (hb : b ∈ filterMem B (· ∈ genTile shift ε θ (scaleFactor 11 p) (i + s) j))
    (h1R : (filterMem R (· ∈ genTileNeighborhood shift ε θ (scaleFactor 11 p) i j)).Nonempty)
    (h1B : ¬ (filterMem B (· ∈ genTileNeighborhood shift ε θ (scaleFactor 11 p) i j)).Nonempty)
    (h2R :
      (filterMem R (· ∈ genTileNeighborhood shift ε θ (scaleFactor 11 p) (i + s) j)).Nonempty)
    (h2B :
      (filterMem B (· ∈ genTileNeighborhood shift ε θ (scaleFactor 11 p) (i + s) j)).Nonempty) :
    s(r, leftmostIn θ
      (filterMem B (· ∈ genTileNeighborhood shift ε θ (scaleFactor 11 p) (i + s) j)) h2B) ∈
      pairEdges R B ε shift θ p i j s := by
  classical
  unfold pairEdges tilePairEdges
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true (active_of_mem_tiles hr hb)),
    dite_eq_left_of_eq_true (eq_true h1R), dite_eq_right_of_eq_false (eq_false h1B),
    dite_eq_left_of_eq_true (eq_true h2R), dite_eq_left_of_eq_true (eq_true h2B), Sym2.eq_swap]
  exact Finset.mem_image_of_mem _ hr

/-- Case 2 (right monochromatic) membership for `pairEdges`. -/
theorem mem_pairEdges_case2_right {R B : Finset (EuclideanSpace ℝ (Fin 2))}
    {ε : ℝ} {shift : Bool} {θ : ℝ} {p i j : ℤ} {s : ℕ}
    {r b : EuclideanSpace ℝ (Fin 2)}
    (hr : r ∈ filterMem R (· ∈ genTile shift ε θ (scaleFactor 11 p) i j))
    (hb : b ∈ filterMem B (· ∈ genTile shift ε θ (scaleFactor 11 p) (i + s) j))
    (h1R : (filterMem R (· ∈ genTileNeighborhood shift ε θ (scaleFactor 11 p) i j)).Nonempty)
    (h1B : (filterMem B (· ∈ genTileNeighborhood shift ε θ (scaleFactor 11 p) i j)).Nonempty)
    (h2R :
      ¬ (filterMem R (· ∈ genTileNeighborhood shift ε θ (scaleFactor 11 p) (i + s) j)).Nonempty)
    (h2B :
      (filterMem B (· ∈ genTileNeighborhood shift ε θ (scaleFactor 11 p) (i + s) j)).Nonempty) :
    s(rightmostIn θ
      (filterMem R (· ∈ genTileNeighborhood shift ε θ (scaleFactor 11 p) i j)) h1R, b) ∈
      pairEdges R B ε shift θ p i j s := by
  classical
  unfold pairEdges tilePairEdges
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true (active_of_mem_tiles hr hb)),
    dite_eq_left_of_eq_true (eq_true h1R), dite_eq_left_of_eq_true (eq_true h1B),
    dite_eq_right_of_eq_false (eq_false h2R), dite_eq_left_of_eq_true (eq_true h2B)]
  exact Finset.mem_image_of_mem _ hb

/-- Case 3 (both bichromatic) bridge edge membership for `pairEdges`. -/
theorem mem_pairEdges_case3 {R B : Finset (EuclideanSpace ℝ (Fin 2))}
    {ε : ℝ} {shift : Bool} {θ : ℝ} {p i j : ℤ} {s : ℕ}
    {r b : EuclideanSpace ℝ (Fin 2)}
    (hr : r ∈ filterMem R (· ∈ genTile shift ε θ (scaleFactor 11 p) i j))
    (hb : b ∈ filterMem B (· ∈ genTile shift ε θ (scaleFactor 11 p) (i + s) j))
    (h1R : (filterMem R (· ∈ genTileNeighborhood shift ε θ (scaleFactor 11 p) i j)).Nonempty)
    (h1B : (filterMem B (· ∈ genTileNeighborhood shift ε θ (scaleFactor 11 p) i j)).Nonempty)
    (h2R :
      (filterMem R (· ∈ genTileNeighborhood shift ε θ (scaleFactor 11 p) (i + s) j)).Nonempty)
    (h2B :
      (filterMem B (· ∈ genTileNeighborhood shift ε θ (scaleFactor 11 p) (i + s) j)).Nonempty) :
    s(rightmostIn θ
        (filterMem B (· ∈ genTileNeighborhood shift ε θ (scaleFactor 11 p) i j)) h1B,
      leftmostIn θ
        (filterMem R (· ∈ genTileNeighborhood shift ε θ (scaleFactor 11 p) (i + s) j)) h2R) ∈
      pairEdges R B ε shift θ p i j s := by
  classical
  unfold pairEdges tilePairEdges
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true (active_of_mem_tiles hr hb)),
    dite_eq_left_of_eq_true (eq_true h1R), dite_eq_left_of_eq_true (eq_true h1B),
    dite_eq_left_of_eq_true (eq_true h2R), dite_eq_left_of_eq_true (eq_true h2B)]
  exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr Sym2.eq_swap)

/-- Explicit formula for `tilePairEdges` in Case 3 when both neighborhoods are bichromatic. -/
theorem tilePairEdges_case3_eq {μ : ℕ} {R B : Finset (EuclideanSpace ℝ (Fin 2))}
    {ε : ℝ} {shift : Bool} {θ : ℝ} {p i j : ℤ} {s : ℕ}
    (hAct : (filterMem (R ∪ B) (· ∈ genTile shift ε θ (scaleFactor μ p) i j)).Nonempty ∧
      (filterMem (R ∪ B) (· ∈ genTile shift ε θ (scaleFactor μ p) (i + s) j)).Nonempty)
    (h1R : (filterMem R (· ∈ genTileNeighborhood shift ε θ (scaleFactor μ p) i j)).Nonempty)
    (h1B : (filterMem B (· ∈ genTileNeighborhood shift ε θ (scaleFactor μ p) i j)).Nonempty)
    (h2R : (filterMem R (· ∈ genTileNeighborhood shift ε θ (scaleFactor μ p) (i + s) j)).Nonempty)
    (h2B : (filterMem B (· ∈ genTileNeighborhood shift ε θ (scaleFactor μ p) (i + s) j)).Nonempty) :
    tilePairEdges μ R B ε shift θ p i j s =
      ({s(rightmostIn θ (filterMem R (· ∈ genTileNeighborhood shift ε θ (scaleFactor μ p) i j)) h1R,
          leftmostIn θ (filterMem B (· ∈ genTileNeighborhood shift ε θ (scaleFactor μ p) (i + s) j))
            h2B),
        s(leftmostIn θ (filterMem R (· ∈ genTileNeighborhood shift ε θ (scaleFactor μ p) (i + s) j))
            h2R,
          rightmostIn θ (filterMem B (· ∈ genTileNeighborhood shift ε θ (scaleFactor μ p) i j))
            h1B)} : Finset (Sym2 (EuclideanSpace ℝ (Fin 2)))) := by
  classical
  unfold tilePairEdges
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true hAct),
    dite_eq_left_of_eq_true (eq_true h1R), dite_eq_left_of_eq_true (eq_true h1B),
    dite_eq_left_of_eq_true (eq_true h2R), dite_eq_left_of_eq_true (eq_true h2B)]

/-- Explicit formula for `tilePairEdges` when the left neighborhood is red-only and the right is
blue-only (Case 1). -/
theorem tilePairEdges_case1_RB_eq {μ : ℕ} {R B : Finset (EuclideanSpace ℝ (Fin 2))}
    {ε : ℝ} {shift : Bool} {θ : ℝ} {p i j : ℤ} {s : ℕ}
    (hAct : (filterMem (R ∪ B) (· ∈ genTile shift ε θ (scaleFactor μ p) i j)).Nonempty ∧
      (filterMem (R ∪ B) (· ∈ genTile shift ε θ (scaleFactor μ p) (i + s) j)).Nonempty)
    (h1R : (filterMem R (· ∈ genTileNeighborhood shift ε θ (scaleFactor μ p) i j)).Nonempty)
    (h1B : ¬ (filterMem B (· ∈ genTileNeighborhood shift ε θ (scaleFactor μ p) i j)).Nonempty)
    (h2R :
      ¬ (filterMem R (· ∈ genTileNeighborhood shift ε θ (scaleFactor μ p) (i + s) j)).Nonempty)
    (h2B : (filterMem B (· ∈ genTileNeighborhood shift ε θ (scaleFactor μ p) (i + s) j)).Nonempty) :
    tilePairEdges μ R B ε shift θ p i j s =
      ({s(rightmostIn θ (filterMem R (· ∈ genTileNeighborhood shift ε θ (scaleFactor μ p) i j)) h1R,
          leftmostIn θ (filterMem B (· ∈ genTileNeighborhood shift ε θ (scaleFactor μ p) (i + s) j))
            h2B)} ∪
        ((filterMem B (· ∈ genTile shift ε θ (scaleFactor μ p) (i + s) j)).image fun b ↦
          s(rightmostIn θ (filterMem R (· ∈ genTileNeighborhood shift ε θ (scaleFactor μ p) i j))
            h1R, b)) ∪
        ((filterMem R (· ∈ genTile shift ε θ (scaleFactor μ p) i j)).image fun r ↦
          s(leftmostIn θ
              (filterMem B (· ∈ genTileNeighborhood shift ε θ (scaleFactor μ p) (i + s) j))
              h2B,
            r))) := by
  classical
  unfold tilePairEdges
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true hAct),
    dite_eq_left_of_eq_true (eq_true h1R), dite_eq_right_of_eq_false (eq_false h1B),
    dite_eq_right_of_eq_false (eq_false h2R), dite_eq_left_of_eq_true (eq_true h2B)]

/-- Explicit formula for `tilePairEdges` when the left neighborhood is blue-only and the right is
red-only (Case 1 symmetric). -/
theorem tilePairEdges_case1_BR_eq {μ : ℕ} {R B : Finset (EuclideanSpace ℝ (Fin 2))}
    {ε : ℝ} {shift : Bool} {θ : ℝ} {p i j : ℤ} {s : ℕ}
    (hAct : (filterMem (R ∪ B) (· ∈ genTile shift ε θ (scaleFactor μ p) i j)).Nonempty ∧
      (filterMem (R ∪ B) (· ∈ genTile shift ε θ (scaleFactor μ p) (i + s) j)).Nonempty)
    (h1R : ¬ (filterMem R (· ∈ genTileNeighborhood shift ε θ (scaleFactor μ p) i j)).Nonempty)
    (h1B : (filterMem B (· ∈ genTileNeighborhood shift ε θ (scaleFactor μ p) i j)).Nonempty)
    (h2R : (filterMem R (· ∈ genTileNeighborhood shift ε θ (scaleFactor μ p) (i + s) j)).Nonempty)
    (h2B :
      ¬ (filterMem B (· ∈ genTileNeighborhood shift ε θ (scaleFactor μ p) (i + s) j)).Nonempty) :
    tilePairEdges μ R B ε shift θ p i j s =
      ({s(leftmostIn θ (filterMem R (· ∈ genTileNeighborhood shift ε θ (scaleFactor μ p) (i + s) j))
            h2R,
          rightmostIn θ (filterMem B (· ∈ genTileNeighborhood shift ε θ (scaleFactor μ p) i j))
            h1B)} ∪
        ((filterMem R (· ∈ genTile shift ε θ (scaleFactor μ p) (i + s) j)).image fun r ↦
          s(rightmostIn θ (filterMem B (· ∈ genTileNeighborhood shift ε θ (scaleFactor μ p) i j))
            h1B, r)) ∪
        ((filterMem B (· ∈ genTile shift ε θ (scaleFactor μ p) i j)).image fun b ↦
          s(leftmostIn θ
              (filterMem R (· ∈ genTileNeighborhood shift ε θ (scaleFactor μ p) (i + s) j))
              h2R,
            b))) := by
  classical
  unfold tilePairEdges
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true hAct),
    dite_eq_right_of_eq_false (eq_false h1R), dite_eq_left_of_eq_true (eq_true h1B),
    dite_eq_left_of_eq_true (eq_true h2R), dite_eq_right_of_eq_false (eq_false h2B)]

/-- Explicit formula for `tilePairEdges` in Case 2 (left red-only, right bichromatic). -/
theorem tilePairEdges_case2_leftR_eq {μ : ℕ} {R B : Finset (EuclideanSpace ℝ (Fin 2))}
    {ε : ℝ} {shift : Bool} {θ : ℝ} {p i j : ℤ} {s : ℕ}
    (hAct : (filterMem (R ∪ B) (· ∈ genTile shift ε θ (scaleFactor μ p) i j)).Nonempty ∧
      (filterMem (R ∪ B) (· ∈ genTile shift ε θ (scaleFactor μ p) (i + s) j)).Nonempty)
    (h1R : (filterMem R (· ∈ genTileNeighborhood shift ε θ (scaleFactor μ p) i j)).Nonempty)
    (h1B : ¬ (filterMem B (· ∈ genTileNeighborhood shift ε θ (scaleFactor μ p) i j)).Nonempty)
    (h2R : (filterMem R (· ∈ genTileNeighborhood shift ε θ (scaleFactor μ p) (i + s) j)).Nonempty)
    (h2B : (filterMem B (· ∈ genTileNeighborhood shift ε θ (scaleFactor μ p) (i + s) j)).Nonempty) :
    tilePairEdges μ R B ε shift θ p i j s =
      ((filterMem R (· ∈ genTile shift ε θ (scaleFactor μ p) i j)).image fun r ↦
        s(leftmostIn θ (filterMem B (· ∈ genTileNeighborhood shift ε θ (scaleFactor μ p) (i + s) j))
          h2B, r)) := by
  classical
  unfold tilePairEdges
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true hAct),
    dite_eq_left_of_eq_true (eq_true h1R), dite_eq_right_of_eq_false (eq_false h1B),
    dite_eq_left_of_eq_true (eq_true h2R), dite_eq_left_of_eq_true (eq_true h2B)]

/-- Explicit formula for `tilePairEdges` in Case 2 (left blue-only, right bichromatic). -/
theorem tilePairEdges_case2_leftB_eq {μ : ℕ} {R B : Finset (EuclideanSpace ℝ (Fin 2))}
    {ε : ℝ} {shift : Bool} {θ : ℝ} {p i j : ℤ} {s : ℕ}
    (hAct : (filterMem (R ∪ B) (· ∈ genTile shift ε θ (scaleFactor μ p) i j)).Nonempty ∧
      (filterMem (R ∪ B) (· ∈ genTile shift ε θ (scaleFactor μ p) (i + s) j)).Nonempty)
    (h1R : ¬ (filterMem R (· ∈ genTileNeighborhood shift ε θ (scaleFactor μ p) i j)).Nonempty)
    (h1B : (filterMem B (· ∈ genTileNeighborhood shift ε θ (scaleFactor μ p) i j)).Nonempty)
    (h2R : (filterMem R (· ∈ genTileNeighborhood shift ε θ (scaleFactor μ p) (i + s) j)).Nonempty)
    (h2B : (filterMem B (· ∈ genTileNeighborhood shift ε θ (scaleFactor μ p) (i + s) j)).Nonempty) :
    tilePairEdges μ R B ε shift θ p i j s =
      ((filterMem B (· ∈ genTile shift ε θ (scaleFactor μ p) i j)).image fun b ↦
        s(leftmostIn θ (filterMem R (· ∈ genTileNeighborhood shift ε θ (scaleFactor μ p) (i + s) j))
          h2R, b)) := by
  classical
  unfold tilePairEdges
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true hAct),
    dite_eq_right_of_eq_false (eq_false h1R), dite_eq_left_of_eq_true (eq_true h1B),
    dite_eq_left_of_eq_true (eq_true h2R), dite_eq_left_of_eq_true (eq_true h2B)]

/-- Explicit formula for `tilePairEdges` in Case 2 (left bichromatic, right blue-only). -/
theorem tilePairEdges_case2_rightB_eq {μ : ℕ} {R B : Finset (EuclideanSpace ℝ (Fin 2))}
    {ε : ℝ} {shift : Bool} {θ : ℝ} {p i j : ℤ} {s : ℕ}
    (hAct : (filterMem (R ∪ B) (· ∈ genTile shift ε θ (scaleFactor μ p) i j)).Nonempty ∧
      (filterMem (R ∪ B) (· ∈ genTile shift ε θ (scaleFactor μ p) (i + s) j)).Nonempty)
    (h1R : (filterMem R (· ∈ genTileNeighborhood shift ε θ (scaleFactor μ p) i j)).Nonempty)
    (h1B : (filterMem B (· ∈ genTileNeighborhood shift ε θ (scaleFactor μ p) i j)).Nonempty)
    (h2R :
      ¬ (filterMem R (· ∈ genTileNeighborhood shift ε θ (scaleFactor μ p) (i + s) j)).Nonempty)
    (h2B : (filterMem B (· ∈ genTileNeighborhood shift ε θ (scaleFactor μ p) (i + s) j)).Nonempty) :
    tilePairEdges μ R B ε shift θ p i j s =
      ((filterMem B (· ∈ genTile shift ε θ (scaleFactor μ p) (i + s) j)).image fun b ↦
        s(rightmostIn θ (filterMem R (· ∈ genTileNeighborhood shift ε θ (scaleFactor μ p) i j)) h1R,
          b)) := by
  classical
  unfold tilePairEdges
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true hAct),
    dite_eq_left_of_eq_true (eq_true h1R), dite_eq_left_of_eq_true (eq_true h1B),
    dite_eq_right_of_eq_false (eq_false h2R), dite_eq_left_of_eq_true (eq_true h2B)]

/-- Explicit formula for `tilePairEdges` in Case 2 (left bichromatic, right red-only). -/
theorem tilePairEdges_case2_rightR_eq {μ : ℕ} {R B : Finset (EuclideanSpace ℝ (Fin 2))}
    {ε : ℝ} {shift : Bool} {θ : ℝ} {p i j : ℤ} {s : ℕ}
    (hAct : (filterMem (R ∪ B) (· ∈ genTile shift ε θ (scaleFactor μ p) i j)).Nonempty ∧
      (filterMem (R ∪ B) (· ∈ genTile shift ε θ (scaleFactor μ p) (i + s) j)).Nonempty)
    (h1R : (filterMem R (· ∈ genTileNeighborhood shift ε θ (scaleFactor μ p) i j)).Nonempty)
    (h1B : (filterMem B (· ∈ genTileNeighborhood shift ε θ (scaleFactor μ p) i j)).Nonempty)
    (h2R : (filterMem R (· ∈ genTileNeighborhood shift ε θ (scaleFactor μ p) (i + s) j)).Nonempty)
    (h2B :
      ¬ (filterMem B (· ∈ genTileNeighborhood shift ε θ (scaleFactor μ p) (i + s) j)).Nonempty) :
    tilePairEdges μ R B ε shift θ p i j s =
      ((filterMem R (· ∈ genTile shift ε θ (scaleFactor μ p) (i + s) j)).image fun r ↦
        s(rightmostIn θ (filterMem B (· ∈ genTileNeighborhood shift ε θ (scaleFactor μ p) i j)) h1B,
          r)) := by
  classical
  unfold tilePairEdges
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true hAct),
    dite_eq_left_of_eq_true (eq_true h1R), dite_eq_left_of_eq_true (eq_true h1B),
    dite_eq_left_of_eq_true (eq_true h2R), dite_eq_right_of_eq_false (eq_false h2B)]

/-- `tilePairEdges` is empty whenever either tile is inactive or both neighborhoods are empty or
same-color monochromatic. -/
theorem tilePairEdges_empty_of_inactive {μ : ℕ}
    {R B : Finset (EuclideanSpace ℝ (Fin 2))} {ε : ℝ} {shift : Bool} {θ : ℝ}
    {p i j : ℤ} {s : ℕ}
    (h : ¬ ((filterMem (R ∪ B) (· ∈ genTile shift ε θ (scaleFactor μ p) i j)).Nonempty ∧
      (filterMem (R ∪ B) (· ∈ genTile shift ε θ (scaleFactor μ p) (i + s) j)).Nonempty)) :
    tilePairEdges μ R B ε shift θ p i j s = ∅ := by
  unfold tilePairEdges
  dsimp only
  rw [dite_eq_right_of_eq_false (eq_false h)]

/-- `tilePairEdges` is empty in Case 0 (same color or missing color across both neighborhoods). -/
theorem tilePairEdges_empty_of_case0 {μ : ℕ}
    {R B : Finset (EuclideanSpace ℝ (Fin 2))} {ε : ℝ} {shift : Bool} {θ : ℝ}
    {p i j : ℤ} {s : ℕ}
    (hnoRB :
      ¬ ((filterMem R (· ∈ genTileNeighborhood shift ε θ (scaleFactor μ p) i j)).Nonempty ∧
        (filterMem B (· ∈ genTileNeighborhood shift ε θ (scaleFactor μ p) (i + s) j)).Nonempty))
    (hnoBR :
      ¬ ((filterMem B (· ∈ genTileNeighborhood shift ε θ (scaleFactor μ p) i j)).Nonempty ∧
        (filterMem R (· ∈ genTileNeighborhood shift ε θ (scaleFactor μ p) (i + s) j)).Nonempty)) :
    tilePairEdges μ R B ε shift θ p i j s = ∅ := by
  classical
  unfold tilePairEdges
  dsimp only
  split_ifs
  all_goals first | rfl | (exfalso; tauto)

/-- Edge set of the literal Section 2.2 construction (`μ = 9`, fixed column offset `10`,
including both unshifted and shifted tiles). -/
noncomputable def bichromaticSpannerLiteralEdgeSet
    (R B : Finset (EuclideanSpace ℝ (Fin 2))) (ε : ℝ) :
    Set (Sym2 (EuclideanSpace ℝ (Fin 2))) :=
  ⋃ shift : Bool, ⋃ θ ∈ angleSet ε 9, ⋃ p : ℤ, ⋃ i : ℤ, ⋃ j : ℤ,
    (tilePairEdges 9 R B ε shift θ p i j 10 : Set (Sym2 (EuclideanSpace ℝ (Fin 2))))

/-- Literal Section 2.2 spanner graph using `μ = 9`, fixed column offset `10`, and both
unshifted tiles `tile` and shifted tiles `shiftedTile`. -/
noncomputable def bichromaticSpannerLiteral (R B : Finset (EuclideanSpace ℝ (Fin 2))) (ε : ℝ) :
    SimpleGraph (EuclideanSpace ℝ (Fin 2)) :=
  SimpleGraph.fromEdgeSet (bichromaticSpannerLiteralEdgeSet R B ε)

/-- Explicit counterexample to the literal Section 2.2 construction (including both unshifted and
shifted tiles at `μ = 9` and fixed column offset `10`): for `ε = 7 / 100`,
`R = {mkR2 (1 / 10000) 0}`, and `B = {mkR2 (902 / 100) 0}`, `bichromaticSpannerLiteral R B ε`
has no edges and fails to be a `(3 + ε)`-spanner of `bipartitePointGraph R B`. -/
theorem literal_spanner_counterexample :
    let ε : ℝ := 7 / 100
    let R : Finset (EuclideanSpace ℝ (Fin 2)) := {mkR2 (1 / 10000) 0}
    let B : Finset (EuclideanSpace ℝ (Fin 2)) := {mkR2 (902 / 100) 0}
    bichromaticSpannerLiteral R B ε = ⊥ ∧
      ¬ IsEuclideanSpanner (bipartitePointGraph R B) (bichromaticSpannerLiteral R B ε) (3 + ε) := by
  dsimp only
  let ε : ℝ := 7 / 100
  let a : EuclideanSpace ℝ (Fin 2) := mkR2 (1 / 10000) 0
  let b : EuclideanSpace ℝ (Fin 2) := mkR2 (902 / 100) 0
  let R : Finset (EuclideanSpace ℝ (Fin 2)) := {a}
  let B : Finset (EuclideanSpace ℝ (Fin 2)) := {b}
  obtain ⟨hab, hno⟩ := literal_spacing_counterexample
  have hemp : bichromaticSpannerLiteral R B ε = ⊥ := by
    ext u v
    simp only [SimpleGraph.bot_adj, iff_false]
    intro huv
    rw [bichromaticSpannerLiteral, SimpleGraph.fromEdgeSet_adj] at huv
    simp only [bichromaticSpannerLiteralEdgeSet, Set.mem_iUnion, Finset.mem_coe,
      exists_prop] at huv
    obtain ⟨⟨shift, θ, _, p, i, j, he⟩, _⟩ := huv
    have hact : (filterMem (R ∪ B) (· ∈ genTile shift ε θ (scaleFactor 9 p) i j)).Nonempty ∧
        (filterMem (R ∪ B)
          (· ∈ genTile shift ε θ (scaleFactor 9 p) (i + 10) j)).Nonempty := by
      by_contra hnot
      rw [tilePairEdges_empty_of_inactive hnot] at he
      simp at he
    obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := hact
    rw [mem_filterMem, Finset.mem_union, Finset.mem_singleton, Finset.mem_singleton] at hx hy
    have hlam : 0 < scaleFactor 9 p := scaleFactor_pos 9 p
    have hcast : ((i + 10 : ℤ) - 1 : ℝ) = (i : ℝ) + 9 := by push_cast; ring
    apply hno
    refine ⟨θ, p, i, j, ?_⟩
    cases shift
    · rw [genTile_false] at hx hy
      have hxy_ne : x ≠ y := by
        rintro rfl
        have hx1 := (mem_tile_iff hlam).mp hx.2
        have hx2 := (mem_tile_iff hlam).mp hy.2
        rw [hcast] at hx2
        linarith
      rcases hx.1 with hx_eq | hx_eq <;> rcases hy.1 with hy_eq | hy_eq
      · exact absurd (hx_eq.trans hy_eq.symm) hxy_ne
      · rw [hx_eq] at hx
        rw [hy_eq] at hy
        exact Or.inl ⟨hx.2, hy.2⟩
      · rw [hx_eq] at hx
        rw [hy_eq] at hy
        exact Or.inr (Or.inl ⟨hx.2, hy.2⟩)
      · exact absurd (hx_eq.trans hy_eq.symm) hxy_ne
    · rw [genTile_true] at hx hy
      have hxy_ne : x ≠ y := by
        rintro rfl
        have hx1 := (mem_shiftedTile_iff hlam).mp hx.2
        have hx2 := (mem_shiftedTile_iff hlam).mp hy.2
        rw [hcast] at hx2
        linarith
      rcases hx.1 with hx_eq | hx_eq <;> rcases hy.1 with hy_eq | hy_eq
      · exact absurd (hx_eq.trans hy_eq.symm) hxy_ne
      · rw [hx_eq] at hx
        rw [hy_eq] at hy
        exact Or.inr (Or.inr (Or.inl ⟨hx.2, hy.2⟩))
      · rw [hx_eq] at hx
        rw [hy_eq] at hy
        exact Or.inr (Or.inr (Or.inr ⟨hx.2, hy.2⟩))
      · exact absurd (hx_eq.trans hy_eq.symm) hxy_ne
  refine ⟨hemp, ?_⟩
  rw [hemp]
  intro hsp
  have hadj : (bipartitePointGraph R B).Adj a b :=
    (bipartitePointGraph_adj R B a b).mpr ⟨hab, Or.inl ⟨Finset.mem_singleton_self a,
      Finset.mem_singleton_self b⟩⟩
  obtain ⟨w, _⟩ := hsp.2 hadj
  match h : b, w with
  | _, .nil => exact hab h.symm
  | _, .cons hadj_bot _ => exact hadj_bot

end SpannerConstruction

end Papers.arxiv_2607_10062

end
