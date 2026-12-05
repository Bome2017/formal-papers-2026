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
public import Papers.arxiv_2607_10062.Basic
public import Papers.arxiv_2607_10062.PlanarSpanner

import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2607_10062.Tiling

/-!
# Stretch Analysis for the Planar Bichromatic `(3 + ε)`-Spanner

This module formalizes the stretch proof from "Bichromatic Geometric Spanners"
(`arXiv:2607.10062v2`, Section 2.3):

* `bichromaticSpanner_isSpanner`: proves by strong induction on bichromatic pair distances that for
  `0 < ε < 1` and disjoint finite planar point sets `R, B`, `bichromaticSpanner R B ε` is a
  Euclidean `(3 + ε)`-spanner of `bipartitePointGraph R B`.

## Main declarations

* `Papers.arxiv_2607_10062.bichromaticSpanner_isSpanner`

## Source correspondence

* Section 2.3 (`lem:stretch`): `bichromaticSpanner_isSpanner`.

## Formalization notes

See `Papers/arxiv_2607_10062/PlanarSpanner.lean` and `Papers/arxiv_2607_10062/README.md` for
the separation parameter `μ = 11` and column offset `s ∈ {11, 12}` refinement used in the
inductive step.
-/

public section

namespace Papers.arxiv_2607_10062

section StretchAnalysis

private theorem dist_eq_sqrt_sq_stretch (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q = Real.sqrt ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

private theorem abs_rotCW_one_tile_nbr {shift : Bool} {ε θ lam : ℝ}
    (hlam : 0 < lam) {i₁ i₂ j : ℤ} {p q : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ genTile shift ε θ lam i₁ j)
    (hq : q ∈ genTileNeighborhood shift ε θ lam i₂ j) :
    |(rotCW θ p) 1 - (rotCW θ q) 1| ≤ 2 * delta ε * lam := by
  rw [mem_genTile_iff hlam] at hp
  have hqc := mem_genTileNeighborhood_coords hlam hq
  cases shift
  · simp only [Bool.false_eq_true, ↓reduceIte] at hp hqc
    rw [abs_le]; constructor <;> linarith
  · simp only [↓reduceIte] at hp hqc
    rw [abs_le]; constructor <;> linarith

private theorem abs_rotCW_one_nbr_nbr {shift : Bool} {ε θ lam : ℝ}
    (hlam : 0 < lam) {i₁ i₂ j : ℤ} {p q : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ genTileNeighborhood shift ε θ lam i₁ j)
    (hq : q ∈ genTileNeighborhood shift ε θ lam i₂ j) :
    |(rotCW θ p) 1 - (rotCW θ q) 1| ≤ 3 * delta ε * lam := by
  have hpc := mem_genTileNeighborhood_coords hlam hp
  have hqc := mem_genTileNeighborhood_coords hlam hq
  cases shift
  · simp only [Bool.false_eq_true, ↓reduceIte] at hpc hqc
    rw [abs_le]; constructor <;> linarith
  · simp only [↓reduceIte] at hpc hqc
    rw [abs_le]; constructor <;> linarith

private theorem rotCW_zero_sep_nbr {shift : Bool} {ε θ lam : ℝ} (hlam : 0 < lam)
    {i j : ℤ} {s : ℕ} (hs : s ∈ ({11, 12} : Finset ℕ)) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ genTileNeighborhood shift ε θ lam (i + s) j) :
    (i + 9 : ℝ) * lam ≤ (rotCW θ p) 0 ∧ (rotCW θ p) 0 ≤ (i + 13 : ℝ) * lam := by
  have hpc := mem_genTileNeighborhood_coords hlam hp
  have hs_le : (11 : ℝ) ≤ (s : ℝ) ∧ (s : ℝ) ≤ 12 := by
    rcases (by simpa using hs : s = 11 ∨ s = 12) with rfl | rfl <;> norm_num
  exact ⟨le_trans (mul_le_mul_of_nonneg_right (by push_cast; linarith) hlam.le) hpc.1,
    le_trans hpc.2.1 (mul_le_mul_of_nonneg_right (by push_cast; linarith) hlam.le)⟩

private theorem dist_case1_edge_le {ε θ lam B dx : ℝ} (hε : 0 ≤ ε) (hlam : 0 < lam)
    {p₁ p₂ : EuclideanSpace ℝ (Fin 2)}
    (hx_lo : 8 * lam ≤ (rotCW θ p₂) 0 - (rotCW θ p₁) 0)
    (hx_hi : (rotCW θ p₂) 0 - (rotCW θ p₁) 0 ≤ dx)
    (hy : |(rotCW θ p₂) 1 - (rotCW θ p₁) 1| ≤ B * delta ε * lam) :
    dist p₁ p₂ ≤ dx + B ^ 2 * ε / 112 * lam := by
  rw [← dist_rotCW θ p₁ p₂, dist_comm, dist_eq_sqrt_sq_stretch,
    ← sq_abs ((rotCW θ p₂) 1 - (rotCW θ p₁) 1)]
  have h1 := sqrt_add_sq_le_scaled
    (x := (rotCW θ p₂) 0 - (rotCW θ p₁) 0)
    (y := |(rotCW θ p₂) 1 - (rotCW θ p₁) 1|) (by positivity) hx_lo (abs_nonneg _)
  have hy2 : |(rotCW θ p₂) 1 - (rotCW θ p₁) 1| ^ 2 ≤ (B * delta ε * lam) ^ 2 := by
    simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg ((rotCW θ p₂) 1 - (rotCW θ p₁) 1)]) hy
  have hle : |(rotCW θ p₂) 1 - (rotCW θ p₁) 1| ^ 2 / (2 * (8 * lam)) ≤
      (B * delta ε * lam) ^ 2 / (2 * (8 * lam)) :=
    div_le_div_of_nonneg_right hy2 (by positivity)
  have heq : (B * delta ε * lam) ^ 2 / (2 * (8 * lam)) = B ^ 2 * ε / 112 * lam := by
    have hne : lam ≠ 0 := hlam.ne'
    calc (B * delta ε * lam) ^ 2 / (2 * (8 * lam))
        = B ^ 2 * (delta ε ^ 2) * lam / 16 := by field_simp; ring
      _ = B ^ 2 * (ε / 7) * lam / 16 := by rw [sq_delta hε]
      _ = B ^ 2 * ε / 112 * lam := by ring
  linarith

private theorem two_tile_lt_dist {ε lam d : ℝ} (hε1 : ε < 1) (hlam : 0 < lam)
    (hd : 10 * lam ≤ d) : 2 * lam * (1 + ε / 14) < d := by nlinarith

private theorem three_tile_lt_dist {ε lam d : ℝ} (hε1 : ε < 1) (hlam : 0 < lam)
    (hd : 10 * lam ≤ d) : 3 * lam * (1 + ε / 14) < d := by nlinarith

private theorem case1_algebra_le {ε lam dx d : ℝ} (hε0 : 0 < ε) (hlam : 0 < lam)
    (hdx : dx ≤ d) (hd : 10 * lam ≤ d) :
    (dx + 2 ^ 2 * ε / 112 * lam) + (dx + 3 ^ 2 * ε / 112 * lam) +
      (dx + 2 ^ 2 * ε / 112 * lam) ≤ (3 + ε) * d := by
  have h1 : 17 / 112 * ε * lam ≤ ε * d := by
    have hlam_d : lam ≤ d / 10 := by linarith
    have hd_nn : 0 ≤ d := by linarith
    calc 17 / 112 * ε * lam ≤ 17 / 112 * ε * (d / 10) :=
          mul_le_mul_of_nonneg_left hlam_d (by positivity)
      _ = (17 / 1120) * (ε * d) := by ring
      _ ≤ 1 * (ε * d) :=
          mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hε0.le hd_nn)
      _ = ε * d := one_mul _
  linarith

private theorem case2_algebra_le {ε lam d : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hlam : 0 < lam) (hd : 10 * lam ≤ d) :
    lam * (14 + 2 * ε / 7) + (3 + ε) * (3 * lam * (1 + ε / 14)) +
      (3 + ε) * (2 * lam * (1 + ε / 14)) ≤ (3 + ε) * d := by
  have hε2 : ε ^ 2 < ε := by nlinarith
  have h1 : lam * (14 + 2 * ε / 7 + 5 * (3 + ε) * (1 + ε / 14)) ≤ lam * (10 * (3 + ε)) :=
    mul_le_mul_of_nonneg_left (by linarith) hlam.le
  have h2 : (3 + ε) * (10 * lam) ≤ (3 + ε) * d := mul_le_mul_of_nonneg_left hd (by linarith)
  linarith

private theorem case3_algebra_le {ε lam d : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hlam : 0 < lam) (hd : 10 * lam ≤ d) :
    (3 + ε) * (2 * lam * (1 + ε / 14)) + lam * (15 + 9 * ε / 14) +
      (3 + ε) * (2 * lam * (1 + ε / 14)) ≤ (3 + ε) * d := by
  have hε2 : ε ^ 2 < ε := by nlinarith
  have h1 : lam * (4 * (3 + ε) * (1 + ε / 14) + 15 + 9 * ε / 14) ≤ lam * (10 * (3 + ε)) :=
    mul_le_mul_of_nonneg_left (by linarith) hlam.le
  have h2 : (3 + ε) * (10 * lam) ≤ (3 + ε) * d := mul_le_mul_of_nonneg_left hd (by linarith)
  linarith

private theorem stretch_case1 {R B : Finset (EuclideanSpace ℝ (Fin 2))} (hdisj : Disjoint R B)
    {ε : ℝ} (hε0 : 0 < ε) {shift : Bool} {θ : ℝ} (hθ : θ ∈ angleSet ε 11)
    {p i j : ℤ} {s : ℕ} (hs : s ∈ ({11, 12} : Finset ℕ))
    {r b : EuclideanSpace ℝ (Fin 2)} (hrR : r ∈ R) (hbB : b ∈ B)
    (hrT : r ∈ genTile shift ε θ (scaleFactor 11 p) i j)
    (hbT : b ∈ genTile shift ε θ (scaleFactor 11 p) (i + s) j)
    (h1R : (filterMem R (· ∈ genTileNeighborhood shift ε θ (scaleFactor 11 p) i j)).Nonempty)
    (h1B : ¬ (filterMem B (· ∈ genTileNeighborhood shift ε θ (scaleFactor 11 p) i j)).Nonempty)
    (h2R : ¬ (filterMem R
      (· ∈ genTileNeighborhood shift ε θ (scaleFactor 11 p) (i + s) j)).Nonempty)
    (h2B : (filterMem B
      (· ∈ genTileNeighborhood shift ε θ (scaleFactor 11 p) (i + s) j)).Nonempty) :
    ∃ w : (bichromaticSpanner R B ε).Walk r b, walkWeight dist w ≤ (3 + ε) * dist r b := by
  let lam : ℝ := scaleFactor 11 p
  have hlam : 0 < lam := scaleFactor_pos 11 p
  have hdist_lb : 10 * lam ≤ dist r b := le_dist_genTile_sep hlam hs hrT hbT
  let rStar := rightmostIn θ (filterMem R (· ∈ genTileNeighborhood shift ε θ lam i j)) h1R
  let bStar := leftmostIn θ (filterMem B (· ∈ genTileNeighborhood shift ε θ lam (i + s) j)) h2B
  have hrStarN₁ : rStar ∈ genTileNeighborhood shift ε θ lam i j :=
    (mem_filterMem.mp (rightmostIn_mem θ _ h1R)).2
  have hbStarN₂ : bStar ∈ genTileNeighborhood shift ε θ lam (i + s) j :=
    (mem_filterMem.mp (leftmostIn_mem θ _ h2B)).2
  have hr_rStar : (rotCW θ r) 0 ≤ (rotCW θ rStar) 0 := rightmostIn_spec θ _ h1R
    (mem_filterMem.mpr ⟨hrR, subset_genTileNeighborhood shift ε θ lam i j hrT⟩)
  have hbStar_b : (rotCW θ bStar) 0 ≤ (rotCW θ b) 0 := leftmostIn_spec θ _ h2B
    (mem_filterMem.mpr ⟨hbB, subset_genTileNeighborhood shift ε θ lam (i + s) j hbT⟩)
  have hrStar_c := mem_genTileNeighborhood_coords hlam hrStarN₁
  obtain ⟨hbStar_x_lo, _⟩ := rotCW_zero_sep_nbr hlam hs hbStarN₂
  have hx_sep : 8 * lam ≤ (rotCW θ bStar) 0 - (rotCW θ rStar) 0 := by linarith [hrStar_c.2.1]
  let dx : ℝ := (rotCW θ b) 0 - (rotCW θ r) 0
  have hy1 : |(rotCW θ bStar) 1 - (rotCW θ r) 1| ≤ 2 * delta ε * lam := by
    rw [abs_sub_comm]; exact abs_rotCW_one_tile_nbr hlam hrT hbStarN₂
  have hy2 := abs_rotCW_one_nbr_nbr hlam hbStarN₂ hrStarN₁
  have hy3 := abs_rotCW_one_tile_nbr hlam hbT hrStarN₁
  have hx1 : 8 * lam ≤ (rotCW θ bStar) 0 - (rotCW θ r) 0 := by linarith
  have hx3 : 8 * lam ≤ (rotCW θ b) 0 - (rotCW θ rStar) 0 := by linarith
  have hd1 := dist_case1_edge_le (B := 2) (dx := dx) hε0.le hlam hx1 (by dsimp [dx]; linarith) hy1
  have hd2 : dist bStar rStar ≤ dx + 3 ^ 2 * ε / 112 * lam := by
    rw [dist_comm]
    exact dist_case1_edge_le (B := 3) (dx := dx) hε0.le hlam hx_sep (by dsimp [dx]; linarith) hy2
  have hd3 := dist_case1_edge_le (B := 2) (dx := dx) hε0.le hlam hx3 (by dsimp [dx]; linarith) hy3
  have hdx_le : dx ≤ dist r b := by
    rw [← dist_rotCW θ r b, dist_comm, dist_eq_sqrt_sq_stretch]
    exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have he_pair := mem_pairEdges_case1 (mem_filterMem.mpr ⟨hrR, hrT⟩)
    (mem_filterMem.mpr ⟨hbB, hbT⟩) h1R h1B h2R h2B
  refine ⟨SimpleGraph.Walk.cons (bichromaticSpanner_adj_of_mem hdisj hθ hs he_pair.1)
    (SimpleGraph.Walk.cons (bichromaticSpanner_adj_of_mem hdisj hθ hs he_pair.2.1)
      (SimpleGraph.Walk.cons (bichromaticSpanner_adj_of_mem hdisj hθ hs he_pair.2.2) .nil)), ?_⟩
  rw [walkWeight_cons, walkWeight_cons, walkWeight_cons, walkWeight_nil, add_zero]
  linarith [case1_algebra_le hε0 hlam hdx_le hdist_lb]

private theorem stretch_case2_left {R B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hdisj : Disjoint R B) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {shift : Bool} {θ : ℝ} (hθ : θ ∈ angleSet ε 11)
    {p i j : ℤ} {s : ℕ} (hs : s ∈ ({11, 12} : Finset ℕ))
    {r b : EuclideanSpace ℝ (Fin 2)} (hrR : r ∈ R) (hbB : b ∈ B)
    (hrT : r ∈ genTile shift ε θ (scaleFactor 11 p) i j)
    (hbT : b ∈ genTile shift ε θ (scaleFactor 11 p) (i + s) j)
    (h1R : (filterMem R (· ∈ genTileNeighborhood shift ε θ (scaleFactor 11 p) i j)).Nonempty)
    (h1B : ¬ (filterMem B (· ∈ genTileNeighborhood shift ε θ (scaleFactor 11 p) i j)).Nonempty)
    (h2R : (filterMem R
      (· ∈ genTileNeighborhood shift ε θ (scaleFactor 11 p) (i + s) j)).Nonempty)
    (h2B : (filterMem B
      (· ∈ genTileNeighborhood shift ε θ (scaleFactor 11 p) (i + s) j)).Nonempty)
    (ih : ∀ ⦃x y : EuclideanSpace ℝ (Fin 2)⦄,
      ((x ∈ R ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ R)) → dist x y < dist r b →
      ∃ w : (bichromaticSpanner R B ε).Walk x y, walkWeight dist w ≤ (3 + ε) * dist x y) :
    ∃ w : (bichromaticSpanner R B ε).Walk r b, walkWeight dist w ≤ (3 + ε) * dist r b := by
  let lam : ℝ := scaleFactor 11 p
  have hlam : 0 < lam := scaleFactor_pos 11 p
  have hdist_lb : 10 * lam ≤ dist r b := le_dist_genTile_sep hlam hs hrT hbT
  let bStar := leftmostIn θ (filterMem B (· ∈ genTileNeighborhood shift ε θ lam (i + s) j)) h2B
  obtain ⟨rTilde, hrTilde⟩ := h2R
  have hrTilde_mem := mem_filterMem.mp hrTilde
  have hbStar_mem := mem_filterMem.mp (leftmostIn_mem θ _ h2B)
  have hd1 := dist_genTile_sep_neighborhood_le hε0 hlam hs hrT hbStar_mem.2
  have hd2 := dist_genTileNeighborhood_le hε0 hlam hbStar_mem.2 hrTilde_mem.2
  have hd3 : dist rTilde b ≤ 2 * lam * (1 + ε / 14) := by
    rw [dist_comm]; exact dist_genTile_neighborhood_le hε0 hlam hbT hrTilde_mem.2
  obtain ⟨P₁, hP₁⟩ := ih (Or.inr ⟨hbStar_mem.1, hrTilde_mem.1⟩)
    (lt_of_le_of_lt hd2 (three_tile_lt_dist hε1 hlam hdist_lb))
  obtain ⟨P₂, hP₂⟩ := ih (Or.inl ⟨hrTilde_mem.1, hbB⟩)
    (lt_of_le_of_lt hd3 (two_tile_lt_dist hε1 hlam hdist_lb))
  have hadj := bichromaticSpanner_adj_of_mem hdisj hθ hs (mem_pairEdges_case2_left
    (mem_filterMem.mpr ⟨hrR, hrT⟩) (mem_filterMem.mpr ⟨hbB, hbT⟩) h1R h1B ⟨rTilde, hrTilde⟩ h2B)
  refine ⟨SimpleGraph.Walk.cons hadj (P₁.append P₂), ?_⟩
  rw [walkWeight_cons, walkWeight_append]
  have h3pos : 0 ≤ 3 + ε := by linarith
  linarith [case2_algebra_le hε0 hε1 hlam hdist_lb,
    mul_le_mul_of_nonneg_left hd2 h3pos, mul_le_mul_of_nonneg_left hd3 h3pos]

private theorem stretch_case2_right {R B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hdisj : Disjoint R B) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {shift : Bool} {θ : ℝ} (hθ : θ ∈ angleSet ε 11)
    {p i j : ℤ} {s : ℕ} (hs : s ∈ ({11, 12} : Finset ℕ))
    {r b : EuclideanSpace ℝ (Fin 2)} (hrR : r ∈ R) (hbB : b ∈ B)
    (hrT : r ∈ genTile shift ε θ (scaleFactor 11 p) i j)
    (hbT : b ∈ genTile shift ε θ (scaleFactor 11 p) (i + s) j)
    (h1R : (filterMem R (· ∈ genTileNeighborhood shift ε θ (scaleFactor 11 p) i j)).Nonempty)
    (h1B : (filterMem B (· ∈ genTileNeighborhood shift ε θ (scaleFactor 11 p) i j)).Nonempty)
    (h2R : ¬ (filterMem R
      (· ∈ genTileNeighborhood shift ε θ (scaleFactor 11 p) (i + s) j)).Nonempty)
    (h2B : (filterMem B
      (· ∈ genTileNeighborhood shift ε θ (scaleFactor 11 p) (i + s) j)).Nonempty)
    (ih : ∀ ⦃x y : EuclideanSpace ℝ (Fin 2)⦄,
      ((x ∈ R ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ R)) → dist x y < dist r b →
      ∃ w : (bichromaticSpanner R B ε).Walk x y, walkWeight dist w ≤ (3 + ε) * dist x y) :
    ∃ w : (bichromaticSpanner R B ε).Walk r b, walkWeight dist w ≤ (3 + ε) * dist r b := by
  let lam : ℝ := scaleFactor 11 p
  have hlam : 0 < lam := scaleFactor_pos 11 p
  have hdist_lb : 10 * lam ≤ dist r b := le_dist_genTile_sep hlam hs hrT hbT
  let rStar := rightmostIn θ (filterMem R (· ∈ genTileNeighborhood shift ε θ lam i j)) h1R
  obtain ⟨bTilde, hbTilde⟩ := h1B
  have hbTilde_mem := mem_filterMem.mp hbTilde
  have hrStar_mem := mem_filterMem.mp (rightmostIn_mem θ _ h1R)
  have hd1 := dist_genTile_neighborhood_le hε0 hlam hrT hbTilde_mem.2
  have hd2 := dist_genTileNeighborhood_le hε0 hlam hbTilde_mem.2 hrStar_mem.2
  have hd3 := dist_genTileNeighborhood_sep_tile_le hε0 hlam hs hrStar_mem.2 hbT
  obtain ⟨P₁, hP₁⟩ := ih (Or.inl ⟨hrR, hbTilde_mem.1⟩)
    (lt_of_le_of_lt hd1 (two_tile_lt_dist hε1 hlam hdist_lb))
  obtain ⟨P₂, hP₂⟩ := ih (Or.inr ⟨hbTilde_mem.1, hrStar_mem.1⟩)
    (lt_of_le_of_lt hd2 (three_tile_lt_dist hε1 hlam hdist_lb))
  have hadj := bichromaticSpanner_adj_of_mem hdisj hθ hs (mem_pairEdges_case2_right
    (mem_filterMem.mpr ⟨hrR, hrT⟩) (mem_filterMem.mpr ⟨hbB, hbT⟩) h1R ⟨bTilde, hbTilde⟩ h2R h2B)
  refine ⟨P₁.append (P₂.append (SimpleGraph.Walk.cons hadj .nil)), ?_⟩
  rw [walkWeight_append, walkWeight_append, walkWeight_cons, walkWeight_nil, add_zero]
  have h3pos : 0 ≤ 3 + ε := by linarith
  linarith [case2_algebra_le hε0 hε1 hlam hdist_lb,
    mul_le_mul_of_nonneg_left hd1 h3pos, mul_le_mul_of_nonneg_left hd2 h3pos]

private theorem stretch_case3 {R B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hdisj : Disjoint R B) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {shift : Bool} {θ : ℝ} (hθ : θ ∈ angleSet ε 11)
    {p i j : ℤ} {s : ℕ} (hs : s ∈ ({11, 12} : Finset ℕ))
    {r b : EuclideanSpace ℝ (Fin 2)} (hrR : r ∈ R) (hbB : b ∈ B)
    (hrT : r ∈ genTile shift ε θ (scaleFactor 11 p) i j)
    (hbT : b ∈ genTile shift ε θ (scaleFactor 11 p) (i + s) j)
    (h1R : (filterMem R (· ∈ genTileNeighborhood shift ε θ (scaleFactor 11 p) i j)).Nonempty)
    (h1B : (filterMem B (· ∈ genTileNeighborhood shift ε θ (scaleFactor 11 p) i j)).Nonempty)
    (h2R : (filterMem R
      (· ∈ genTileNeighborhood shift ε θ (scaleFactor 11 p) (i + s) j)).Nonempty)
    (h2B : (filterMem B
      (· ∈ genTileNeighborhood shift ε θ (scaleFactor 11 p) (i + s) j)).Nonempty)
    (ih : ∀ ⦃x y : EuclideanSpace ℝ (Fin 2)⦄,
      ((x ∈ R ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ R)) → dist x y < dist r b →
      ∃ w : (bichromaticSpanner R B ε).Walk x y, walkWeight dist w ≤ (3 + ε) * dist x y) :
    ∃ w : (bichromaticSpanner R B ε).Walk r b, walkWeight dist w ≤ (3 + ε) * dist r b := by
  let lam : ℝ := scaleFactor 11 p
  have hlam : 0 < lam := scaleFactor_pos 11 p
  have hdist_lb : 10 * lam ≤ dist r b := le_dist_genTile_sep hlam hs hrT hbT
  let bStar2 := rightmostIn θ (filterMem B (· ∈ genTileNeighborhood shift ε θ lam i j)) h1B
  let rStar2 := leftmostIn θ (filterMem R (· ∈ genTileNeighborhood shift ε θ lam (i + s) j)) h2R
  have hbStar2_mem := mem_filterMem.mp (rightmostIn_mem θ _ h1B)
  have hrStar2_mem := mem_filterMem.mp (leftmostIn_mem θ _ h2R)
  have hd1 := dist_genTile_neighborhood_le hε0 hlam hrT hbStar2_mem.2
  have hd2 := dist_genTileNeighborhood_sep_le hε0 hlam hs hbStar2_mem.2 hrStar2_mem.2
  have hd3 : dist rStar2 b ≤ 2 * lam * (1 + ε / 14) := by
    rw [dist_comm]; exact dist_genTile_neighborhood_le hε0 hlam hbT hrStar2_mem.2
  obtain ⟨P₁, hP₁⟩ := ih (Or.inl ⟨hrR, hbStar2_mem.1⟩)
    (lt_of_le_of_lt hd1 (two_tile_lt_dist hε1 hlam hdist_lb))
  obtain ⟨P₂, hP₂⟩ := ih (Or.inl ⟨hrStar2_mem.1, hbB⟩)
    (lt_of_le_of_lt hd3 (two_tile_lt_dist hε1 hlam hdist_lb))
  have hadj := bichromaticSpanner_adj_of_mem hdisj hθ hs (mem_pairEdges_case3
    (mem_filterMem.mpr ⟨hrR, hrT⟩) (mem_filterMem.mpr ⟨hbB, hbT⟩) h1R h1B h2R h2B)
  refine ⟨P₁.append (SimpleGraph.Walk.cons hadj P₂), ?_⟩
  rw [walkWeight_append, walkWeight_cons]
  have h3pos : 0 ≤ 3 + ε := by linarith
  linarith [case3_algebra_le hε0 hε1 hlam hdist_lb,
    mul_le_mul_of_nonneg_left hd1 h3pos, mul_le_mul_of_nonneg_left hd3 h3pos]

private theorem card_pairFilter_lt {R B : Finset (EuclideanSpace ℝ (Fin 2))}
    {x y r b : EuclideanSpace ℝ (Fin 2)} (hxR : x ∈ R) (hyB : y ∈ B)
    (hlt : dist x y < dist r b) :
    (filterMem (R ×ˢ B) (fun q ↦ dist q.1 q.2 < dist x y)).card <
      (filterMem (R ×ˢ B) (fun q ↦ dist q.1 q.2 < dist r b)).card := by
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ?_)
  · intro q hq
    obtain ⟨hqRB, hq_lt⟩ := mem_filterMem.mp hq
    exact mem_filterMem.mpr ⟨hqRB, lt_trans hq_lt hlt⟩
  · refine ⟨(x, y), mem_filterMem.mpr ⟨Finset.mem_product.mpr ⟨hxR, hyB⟩, hlt⟩, ?_⟩
    intro hmem
    exact (lt_irrefl (dist x y)) (mem_filterMem.mp hmem).2

private theorem bichromaticSpanner_walk_step {R B : Finset (EuclideanSpace ℝ (Fin 2))}
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hdisj : Disjoint R B)
    {r b : EuclideanSpace ℝ (Fin 2)} (hrR : r ∈ R) (hbB : b ∈ B)
    (ih : ∀ ⦃x y : EuclideanSpace ℝ (Fin 2)⦄,
      ((x ∈ R ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ R)) → dist x y < dist r b →
      ∃ w : (bichromaticSpanner R B ε).Walk x y, walkWeight dist w ≤ (3 + ε) * dist x y) :
    ∃ w : (bichromaticSpanner R B ε).Walk r b, walkWeight dist w ≤ (3 + ε) * dist r b := by
  have hrb_ne : r ≠ b := fun h ↦ Finset.disjoint_left.mp hdisj hrR (h ▸ hbB)
  obtain ⟨θ, hθ, p, i, j, s, hs_or, htiles⟩ :=
    spacing_lemma hε0 hε1 (by norm_num : 1 ≤ 11) (by norm_num : 11 ≤ 14) hrb_ne
  have hs : s ∈ ({11, 12} : Finset ℕ) := by
    rcases hs_or with rfl | rfl <;> simp
  have hshift_ex : ∃ shift : Bool,
      r ∈ genTile shift ε θ (scaleFactor 11 p) i j ∧
        b ∈ genTile shift ε θ (scaleFactor 11 p) (i + s) j := by
    rcases htiles with ⟨hr_t, hb_t⟩ | ⟨hr_st, hb_st⟩
    · exact ⟨false, (genTile_false _ _ _ _ _).symm ▸ hr_t, (genTile_false _ _ _ _ _).symm ▸ hb_t⟩
    · exact ⟨true, (genTile_true _ _ _ _ _).symm ▸ hr_st, (genTile_true _ _ _ _ _).symm ▸ hb_st⟩
  obtain ⟨shift, hrT, hbT⟩ := hshift_ex
  have h1R :
      (filterMem R (· ∈ genTileNeighborhood shift ε θ (scaleFactor 11 p) i j)).Nonempty :=
    ⟨r, mem_filterMem.mpr ⟨hrR, subset_genTileNeighborhood shift ε θ (scaleFactor 11 p) i j hrT⟩⟩
  have h2B :
      (filterMem B
        (· ∈ genTileNeighborhood shift ε θ (scaleFactor 11 p) (i + s) j)).Nonempty :=
    ⟨b, mem_filterMem.mpr
      ⟨hbB, subset_genTileNeighborhood shift ε θ (scaleFactor 11 p) (i + s) j hbT⟩⟩
  by_cases h1B :
      (filterMem B (· ∈ genTileNeighborhood shift ε θ (scaleFactor 11 p) i j)).Nonempty <;>
    by_cases h2R :
      (filterMem R
        (· ∈ genTileNeighborhood shift ε θ (scaleFactor 11 p) (i + s) j)).Nonempty
  · exact stretch_case3 hdisj hε0 hε1 hθ hs hrR hbB hrT hbT h1R h1B h2R h2B ih
  · exact stretch_case2_right hdisj hε0 hε1 hθ hs hrR hbB hrT hbT h1R h1B h2R h2B ih
  · exact stretch_case2_left hdisj hε0 hε1 hθ hs hrR hbB hrT hbT h1R h1B h2R h2B ih
  · exact stretch_case1 hdisj hε0 hθ hs hrR hbB hrT hbT h1R h1B h2R h2B

private theorem bichromaticSpanner_walk_exists {R B : Finset (EuclideanSpace ℝ (Fin 2))}
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hdisj : Disjoint R B) :
    ∀ m : ℕ, ∀ r ∈ R, ∀ b ∈ B,
      (filterMem (R ×ˢ B) (fun q ↦ dist q.1 q.2 < dist r b)).card ≤ m →
      ∃ w : (bichromaticSpanner R B ε).Walk r b, walkWeight dist w ≤ (3 + ε) * dist r b := by
  intro m
  induction m with
  | zero =>
    intro r hrR b hbB hm
    refine bichromaticSpanner_walk_step hε0 hε1 hdisj hrR hbB fun x y hxy hlt ↦ ?_
    exfalso
    rcases hxy with ⟨hxR, hyB⟩ | ⟨hxB, hyR⟩
    · have hcard := card_pairFilter_lt hxR hyB hlt
      omega
    · have hlt' : dist y x < dist r b := by simpa [dist_comm] using hlt
      have hcard := card_pairFilter_lt hyR hxB hlt'
      omega
  | succ k ih_k =>
    intro r hrR b hbB hm
    refine bichromaticSpanner_walk_step hε0 hε1 hdisj hrR hbB fun x y hxy hlt ↦ ?_
    rcases hxy with ⟨hxR, hyB⟩ | ⟨hxB, hyR⟩
    · have hcard := card_pairFilter_lt hxR hyB hlt
      exact ih_k x hxR y hyB (by omega)
    · have hlt' : dist y x < dist r b := by simpa [dist_comm] using hlt
      have hcard := card_pairFilter_lt hyR hxB hlt'
      obtain ⟨w, hw⟩ := ih_k y hyR x hxB (by omega)
      refine ⟨w.reverse, ?_⟩
      rw [walkWeight_reverse _ dist_comm, dist_comm]
      exact hw

/-- Main stretch theorem: for `0 < ε < 1` and disjoint finite planar point sets `R, B`,
`bichromaticSpanner R B ε` is a Euclidean `(3 + ε)`-spanner of `bipartitePointGraph R B`. -/
theorem bichromaticSpanner_isSpanner {R B : Finset (EuclideanSpace ℝ (Fin 2))} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hdisj : Disjoint R B) :
    IsEuclideanSpanner (bipartitePointGraph R B) (bichromaticSpanner R B ε) (3 + ε) := by
  refine ⟨bichromaticSpanner_le hdisj, ?_⟩
  have hdir := bichromaticSpanner_walk_exists (ε := ε) hε0 hε1 hdisj
  intro u v huv
  rw [bipartitePointGraph_adj] at huv
  rcases huv.2 with ⟨huR, hvB⟩ | ⟨huB, hvR⟩
  · exact hdir _ u huR v hvB le_rfl
  · obtain ⟨w, hw⟩ := hdir _ v hvR u huB le_rfl
    refine ⟨w.reverse, ?_⟩
    rw [walkWeight_reverse _ dist_comm, dist_comm]
    exact hw

end StretchAnalysis

end Papers.arxiv_2607_10062

end
