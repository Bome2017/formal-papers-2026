module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Su Gao, Steve Jackson, "On regulated
   partitions", arXiv:2603.04693 (arXiv:2603.04693v1), https://arxiv.org/abs/2603.04693v1. Original
   paper copyright (c) 2026 Su Gao, Steve Jackson, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of CC BY
   4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Data.Fintype.Prod
public import Papers.arxiv_2603_04693.PartialTiling2D

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The $m \times m$ Grid Repetition of $\mathcal{T}_2$

This module formalizes the $m \times m$ grid repetition of the 2D partial tiling $\mathcal{T}_2$
on $[-m(2s+1)^3, m(2s+1)^3]^2 \cap \mathbb{Z}^2$ with shared corner tiles at grid nodes, together
with boundary band separation, global pairwise $\ell_\infty$-separation, edge-proximity
classification, cell-wise projection surjectivity, and segment containment.

## Main declarations

- `Papers.arxiv_2603_04693.tiledHalfLen`, `Papers.arxiv_2603_04693.cellCenter`,
  `Papers.arxiv_2603_04693.tiled2Centers`, `Papers.arxiv_2603_04693.mem_tiled2Centers`:
  half-side length $L = m(2s+1)^3$, cell center coordinates, and tile centers of the $m \times m$
  grid repetition of $\mathcal{T}_2$.
- `Papers.arxiv_2603_04693.IsGridNode`, `Papers.arxiv_2603_04693.InNegBand`,
  `Papers.arxiv_2603_04693.InPosBand`, `Papers.arxiv_2603_04693.sep_inNegBand_inPosBand`,
  `Papers.arxiv_2603_04693.sep_inNegBand_isGridNode`,
  `Papers.arxiv_2603_04693.sep_inPosBand_isGridNode`,
  `Papers.arxiv_2603_04693.sep_isGridNode`: grid nodes and boundary bands with pairwise
  separation strictly greater than $2s$.
- `Papers.arxiv_2603_04693.tiled2Centers_bounds`,
  `Papers.arxiv_2603_04693.mem_tiled2Centers_rot90`,
  `Papers.arxiv_2603_04693.mem_tiled2Centers_neg`,
  `Papers.arxiv_2603_04693.tiled2Centers_sep`: bounds, rotational symmetries, and pairwise
  $\ell_\infty$-separation of the $m \times m$ tiled grid.
- `Papers.arxiv_2603_04693.tiled2Centers_near_right`,
  `Papers.arxiv_2603_04693.tiled2Centers_near_top`,
  `Papers.arxiv_2603_04693.tiled2Centers_near_left`,
  `Papers.arxiv_2603_04693.tiled2Centers_near_bottom`,
  `Papers.arxiv_2603_04693.exists_tiled2Centers_in_cell`,
  `Papers.arxiv_2603_04693.exists_tiled2Centers_in_segment`: edge-proximity classification,
  cell-level projection surjectivity, and segment containment for length at least $4(2s+1)^3$.

## Source correspondence

- `RegulatedPartitions20260304.tex` (`arXiv:2603.04693v1`):
  - Section 8.2 (partial tiling $\mathcal{T}_2$, property (d)):
    `Papers.arxiv_2603_04693.tiledHalfLen`, `Papers.arxiv_2603_04693.cellCenter`,
    `Papers.arxiv_2603_04693.tiled2Centers`, `Papers.arxiv_2603_04693.tiled2Centers_bounds`,
    `Papers.arxiv_2603_04693.tiled2Centers_sep`,
    `Papers.arxiv_2603_04693.tiled2Centers_near_right`,
    `Papers.arxiv_2603_04693.exists_tiled2Centers_in_cell`,
    `Papers.arxiv_2603_04693.exists_tiled2Centers_in_segment`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_04693

section Tiled2D

/-- Half-side length $L = m \cdot (2s + 1)^3$ of the $m \times m$ tiled square $[-L, L]^2$. -/
def tiledHalfLen (s m : ℕ) : ℤ := (m : ℤ) * tileM s

/-- Definitional unfolding of `Papers.arxiv_2603_04693.tiledHalfLen`. -/
lemma tiledHalfLen_def (s m : ℕ) : tiledHalfLen s m = (m : ℤ) * tileM s := by rfl

/-- Center coordinate $-L + (2k + 1) M$ of the $k$-th cell along one axis in an $m \times m$
grid of copies of $\mathcal{T}_2$. -/
def cellCenter (s m : ℕ) (k : Fin m) : ℤ :=
  -tiledHalfLen s m + (2 * (k : ℤ) + 1) * tileM s

/-- Definitional unfolding of `Papers.arxiv_2603_04693.cellCenter`. -/
lemma cellCenter_def (s m : ℕ) (k : Fin m) :
    cellCenter s m k = -tiledHalfLen s m + (2 * (k : ℤ) + 1) * tileM s := by rfl

/-- The $m \times m$ grid repetition of $\mathcal{T}_2$ on $[-mM, mM]^2$ with adjacent corner
tiles coinciding. -/
def tiled2Centers (s m : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.univ : Finset (Fin m × Fin m)).biUnion fun k ↦
    (tiling2Centers s).image fun p ↦ (cellCenter s m k.1 + p.1, cellCenter s m k.2 + p.2)

/-- Definitional unfolding of `Papers.arxiv_2603_04693.tiled2Centers`. -/
lemma tiled2Centers_def (s m : ℕ) :
    tiled2Centers s m =
      (Finset.univ : Finset (Fin m × Fin m)).biUnion fun k ↦
        (tiling2Centers s).image fun p ↦ (cellCenter s m k.1 + p.1, cellCenter s m k.2 + p.2) := by
  rfl

/-- Membership characterization for `Papers.arxiv_2603_04693.tiled2Centers`. -/
lemma mem_tiled2Centers {s m : ℕ} {x y : ℤ} :
    (x, y) ∈ tiled2Centers s m ↔
      ∃ (k₁ k₂ : Fin m) (u v : ℤ), (u, v) ∈ tiling2Centers s ∧
        x = cellCenter s m k₁ + u ∧ y = cellCenter s m k₂ + v := by
  simp only [tiled2Centers_def, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨k₁, k₂, u, v, huv, hx, hy⟩
    exact ⟨k₁, k₂, u, v, huv, hx.symm, hy.symm⟩
  · rintro ⟨k₁, k₂, u, v, huv, hx, hy⟩
    exact ⟨k₁, k₂, u, v, huv, hx.symm, hy.symm⟩

/-- A grid node coordinate $-L + 2jM$ ($0 \le j \le m$) shared by adjacent copies of
$\mathcal{T}_2$. -/
def IsGridNode (s m : ℕ) (z : ℤ) : Prop :=
  ∃ j : Fin (m + 1), z = -tiledHalfLen s m + 2 * (j : ℤ) * tileM s

/-- Definitional unfolding of `Papers.arxiv_2603_04693.IsGridNode`. -/
lemma isGridNode_def (s m : ℕ) (z : ℤ) :
    IsGridNode s m z = ∃ j : Fin (m + 1), z = -tiledHalfLen s m + 2 * (j : ℤ) * tileM s := by
  rfl

/-- The negative boundary band of the $m \times m$ tiled grid: points inside the lower half
$[c_k - M + (2s + 1), c_k - (2s + 1)]$ of some cell $k \in \mathrm{Fin}\,m$. -/
def InNegBand (s m : ℕ) (z : ℤ) : Prop :=
  ∃ k : Fin m, z ∈ Set.Icc (cellCenter s m k - tileM s + tileStep s)
    (cellCenter s m k - tileStep s)

/-- Definitional unfolding of `Papers.arxiv_2603_04693.InNegBand`. -/
lemma inNegBand_def (s m : ℕ) (z : ℤ) :
    InNegBand s m z =
      ∃ k : Fin m, z ∈ Set.Icc (cellCenter s m k - tileM s + tileStep s)
        (cellCenter s m k - tileStep s) := by rfl

/-- The positive boundary band of the $m \times m$ tiled grid: points inside the upper half
$[c_k + (2s + 1), c_k + M - (2s + 1)]$ of some cell $k \in \mathrm{Fin}\,m$. -/
def InPosBand (s m : ℕ) (z : ℤ) : Prop :=
  ∃ k : Fin m, z ∈ Set.Icc (cellCenter s m k + tileStep s)
    (cellCenter s m k + tileM s - tileStep s)

/-- Definitional unfolding of `Papers.arxiv_2603_04693.InPosBand`. -/
lemma inPosBand_def (s m : ℕ) (z : ℤ) :
    InPosBand s m z =
      ∃ k : Fin m, z ∈ Set.Icc (cellCenter s m k + tileStep s)
        (cellCenter s m k + tileM s - tileStep s) := by rfl

/-- Every point of `InNegBand` is separated by strictly more than $2s$ from every point of
`InPosBand`. -/
theorem sep_inNegBand_inPosBand {s m : ℕ} {z₁ z₂ : ℤ}
    (h1 : InNegBand s m z₁) (h2 : InPosBand s m z₂) :
    2 * (s : ℤ) < |z₁ - z₂| := by
  have hstep := tileStep_def s
  have hM := tileM_pos s
  obtain ⟨k₁, h1l, h1u⟩ := h1
  obtain ⟨k₂, h2l, h2u⟩ := h2
  rw [cellCenter_def] at h1l h1u h2l h2u
  rcases lt_trichotomy k₁.val k₂.val with hlt | heq | hgt
  · have hstep_k : (k₁ : ℤ) + 1 ≤ (k₂ : ℤ) := by omega
    have hdiff : z₁ + tileStep s ≤ z₂ := by nlinarith
    rw [abs_of_neg (by omega)]; omega
  · have hdiff : z₁ + 2 * tileStep s ≤ z₂ := by
      have : (k₁ : ℤ) = (k₂ : ℤ) := by exact_mod_cast heq
      nlinarith
    rw [abs_of_neg (by omega)]; omega
  · have hstep_k : (k₂ : ℤ) + 1 ≤ (k₁ : ℤ) := by omega
    have hdiff : z₂ + 2 * tileStep s ≤ z₁ := by nlinarith
    rw [abs_of_pos (by omega)]; omega

/-- Every point of `InNegBand` is separated by strictly more than $2s$ from every grid node. -/
theorem sep_inNegBand_isGridNode {s m : ℕ} {z₁ z₂ : ℤ}
    (h1 : InNegBand s m z₁) (h2 : IsGridNode s m z₂) :
    2 * (s : ℤ) < |z₁ - z₂| := by
  have hstep := tileStep_def s
  have hM := tileM_pos s
  obtain ⟨k, h1l, h1u⟩ := h1
  obtain ⟨j, rfl⟩ := h2
  rw [cellCenter_def] at h1l h1u
  by_cases hjk : (j : ℤ) ≤ (k : ℤ)
  · have hdiff : -tiledHalfLen s m + 2 * (j : ℤ) * tileM s + tileStep s ≤ z₁ := by nlinarith
    rw [abs_of_pos (by omega)]; omega
  · have hjk' : (k : ℤ) + 1 ≤ (j : ℤ) := by omega
    have hdiff : z₁ + tileStep s ≤ -tiledHalfLen s m + 2 * (j : ℤ) * tileM s := by nlinarith
    rw [abs_of_neg (by omega)]; omega

/-- Every point of `InPosBand` is separated by strictly more than $2s$ from every grid node. -/
theorem sep_inPosBand_isGridNode {s m : ℕ} {z₁ z₂ : ℤ}
    (h1 : InPosBand s m z₁) (h2 : IsGridNode s m z₂) :
    2 * (s : ℤ) < |z₁ - z₂| := by
  have hstep := tileStep_def s
  have hM := tileM_pos s
  obtain ⟨k, h1l, h1u⟩ := h1
  obtain ⟨j, rfl⟩ := h2
  rw [cellCenter_def] at h1l h1u
  by_cases hjk : (j : ℤ) ≤ (k : ℤ)
  · have hdiff : -tiledHalfLen s m + 2 * (j : ℤ) * tileM s + tileStep s ≤ z₁ := by nlinarith
    rw [abs_of_pos (by omega)]; omega
  · have hjk' : (k : ℤ) + 1 ≤ (j : ℤ) := by omega
    have hdiff : z₁ + tileStep s ≤ -tiledHalfLen s m + 2 * (j : ℤ) * tileM s := by nlinarith
    rw [abs_of_neg (by omega)]; omega

/-- Any two distinct grid nodes are separated by at least $2M > 2s$. -/
theorem sep_isGridNode {s m : ℕ} {z₁ z₂ : ℤ}
    (h1 : IsGridNode s m z₁) (h2 : IsGridNode s m z₂) (hne : z₁ ≠ z₂) :
    2 * (s : ℤ) < |z₁ - z₂| := by
  have hM := tileM_pos s
  have hstep_le_M := tileStep_le_tileM s
  rw [tileStep_def] at hstep_le_M
  obtain ⟨j₁, rfl⟩ := h1
  obtain ⟨j₂, rfl⟩ := h2
  have hjne : (j₁ : ℤ) ≠ (j₂ : ℤ) := fun heq ↦ hne (by rw [heq])
  rw [show (-tiledHalfLen s m + 2 * (j₁ : ℤ) * tileM s) -
      (-tiledHalfLen s m + 2 * (j₂ : ℤ) * tileM s) = ((j₁ : ℤ) - (j₂ : ℤ)) * (2 * tileM s) by
    ring]
  rcases lt_or_gt_of_ne hjne with hlt | hgt
  · have hneg : ((j₁ : ℤ) - (j₂ : ℤ)) * (2 * tileM s) ≤ -(2 * tileM s) := by nlinarith
    rw [abs_of_nonpos (by linarith)]; linarith
  · have hpos : 2 * tileM s ≤ ((j₁ : ℤ) - (j₂ : ℤ)) * (2 * tileM s) := by nlinarith
    rw [abs_of_nonneg (by linarith)]; linarith

private lemma cellCenter_rev {s m : ℕ} (k : Fin m) :
    cellCenter s m ⟨m - 1 - k.val, by omega⟩ = -cellCenter s m k := by
  have hk : ((m - 1 - k.val : ℕ) : ℤ) = (m : ℤ) - 1 - (k : ℤ) := by omega
  rw [cellCenter_def, cellCenter_def, tiledHalfLen_def]
  simp only [hk]
  ring

/-- Negation maps `IsGridNode` to `IsGridNode`. -/
lemma isGridNode_neg_iff {s m : ℕ} {z : ℤ} :
    IsGridNode s m (-z) ↔ IsGridNode s m z := by
  have hdir : ∀ w : ℤ, IsGridNode s m w → IsGridNode s m (-w) := by
    rintro w ⟨j, rfl⟩
    refine ⟨⟨m - j.val, by omega⟩, ?_⟩
    have hj : ((m - j.val : ℕ) : ℤ) = (m : ℤ) - (j : ℤ) := by omega
    rw [tiledHalfLen_def]
    simp only [hj]
    ring
  exact ⟨fun h ↦ by simpa only [neg_neg] using hdir (-z) h, hdir z⟩

/-- Negation swaps `InNegBand` and `InPosBand`. -/
lemma inNegBand_neg_iff {s m : ℕ} {z : ℤ} :
    InNegBand s m (-z) ↔ InPosBand s m z := by
  constructor
  · rintro ⟨k, hl, hu⟩
    refine ⟨⟨m - 1 - k.val, by omega⟩, ?_, ?_⟩ <;> rw [cellCenter_rev k] <;> omega
  · rintro ⟨k, hl, hu⟩
    refine ⟨⟨m - 1 - k.val, by omega⟩, ?_, ?_⟩ <;> rw [cellCenter_rev k] <;> omega

/-- Every center point of `tiled2Centers s m` lies in $[-mM, mM]^2$. -/
theorem tiled2Centers_bounds {s m : ℕ} {x y : ℤ} (h : (x, y) ∈ tiled2Centers s m) :
    -tiledHalfLen s m ≤ x ∧ x ≤ tiledHalfLen s m ∧
      -tiledHalfLen s m ≤ y ∧ y ≤ tiledHalfLen s m := by
  have hM := tileM_pos s
  obtain ⟨k₁, k₂, u, v, huv, rfl, rfl⟩ := mem_tiled2Centers.mp h
  obtain ⟨hu1, hu2, hv1, hv2⟩ := tiling2Centers_bounds huv
  rw [cellCenter_def, cellCenter_def, tiledHalfLen_def]
  have hk₁ : 0 ≤ (k₁ : ℤ) ∧ (k₁ : ℤ) + 1 ≤ (m : ℤ) := by omega
  have hk₂ : 0 ≤ (k₂ : ℤ) ∧ (k₂ : ℤ) + 1 ≤ (m : ℤ) := by omega
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- $90^\circ$ counterclockwise rotational invariance of
`Papers.arxiv_2603_04693.tiled2Centers`. -/
theorem mem_tiled2Centers_rot90 {s m : ℕ} {x y : ℤ} :
    (-y, x) ∈ tiled2Centers s m ↔ (x, y) ∈ tiled2Centers s m := by
  have hdir : ∀ u v : ℤ, (u, v) ∈ tiled2Centers s m → (-v, u) ∈ tiled2Centers s m := by
    intro u v h
    obtain ⟨k₁, k₂, p, q, hpq, rfl, rfl⟩ := mem_tiled2Centers.mp h
    refine mem_tiled2Centers.mpr ⟨⟨m - 1 - k₂.val, by omega⟩, k₁, -q, p,
      mem_tiling2Centers_rot90.mpr hpq, ?_, rfl⟩
    rw [cellCenter_rev k₂]; ring
  refine ⟨fun h ↦ ?_, hdir x y⟩
  have h1 := hdir _ _ h
  have h2 := hdir _ _ h1
  have h3 := hdir _ _ h2
  simpa only [neg_neg] using h3

/-- Central inversion invariance of `Papers.arxiv_2603_04693.tiled2Centers`. -/
theorem mem_tiled2Centers_neg {s m : ℕ} {x y : ℤ} :
    (-x, -y) ∈ tiled2Centers s m ↔ (x, y) ∈ tiled2Centers s m := by
  have h1 := mem_tiled2Centers_rot90 (s := s) (m := m) (x := -y) (y := x)
  have h2 := mem_tiled2Centers_rot90 (s := s) (m := m) (x := x) (y := y)
  simpa only [neg_neg] using h1.trans h2

private lemma mem_tiled2Centers_rot270 {s m : ℕ} {x y : ℤ}
    (h : (x, y) ∈ tiled2Centers s m) : (y, -x) ∈ tiled2Centers s m := by
  have h1 := mem_tiled2Centers_rot90.mpr h
  have h2 := mem_tiled2Centers_rot90.mpr h1
  have h3 := mem_tiled2Centers_rot90.mpr h2
  simpa only [neg_neg] using h3

private lemma cellCenter_add_tileM_isGridNode {s m : ℕ} (k : Fin m) :
    IsGridNode s m (cellCenter s m k + tileM s) := by
  refine ⟨⟨k.val + 1, by omega⟩, ?_⟩
  rw [cellCenter_def]; push_cast; ring

private lemma cellCenter_sub_tileM_isGridNode {s m : ℕ} (k : Fin m) :
    IsGridNode s m (cellCenter s m k - tileM s) := by
  refine ⟨⟨k.val, by omega⟩, ?_⟩
  rw [cellCenter_def]; ring

private lemma sep_cells_gt_one {s m : ℕ} {k₁ k₂ : Fin m} {u₁ u₂ : ℤ}
    (hu₁ : -tileM s ≤ u₁ ∧ u₁ ≤ tileM s) (hu₂ : -tileM s ≤ u₂ ∧ u₂ ≤ tileM s)
    (hk : k₁.val + 2 ≤ k₂.val) :
    2 * (s : ℤ) < |(cellCenter s m k₁ + u₁) - (cellCenter s m k₂ + u₂)| := by
  have hM := tileM_pos s
  have hstep_le_M := tileStep_le_tileM s
  rw [tileStep_def] at hstep_le_M
  have hk' : (k₁ : ℤ) + 2 ≤ (k₂ : ℤ) := by omega
  have hdiff : (cellCenter s m k₁ + u₁) + 2 * tileM s ≤ cellCenter s m k₂ + u₂ := by
    rw [cellCenter_def, cellCenter_def]; nlinarith
  rw [abs_of_neg (by linarith)]; linarith

private lemma sep_cells_adj_x {s m : ℕ} (hs : 1 ≤ s) {a₁ a₂ b₁ b₂ : Fin m} {p₁ q₁ p₂ q₂ : ℤ}
    (hp₁ : (p₁, q₁) ∈ tiling2Centers s) (hp₂ : (p₂, q₂) ∈ tiling2Centers s)
    (ha : a₁.val + 1 = a₂.val)
    (hne : (cellCenter s m a₁ + p₁, cellCenter s m b₁ + q₁) ≠
      (cellCenter s m a₂ + p₂, cellCenter s m b₂ + q₂)) :
    2 * (s : ℤ) < |(cellCenter s m a₁ + p₁) - (cellCenter s m a₂ + p₂)| ∨
      2 * (s : ℤ) < |(cellCenter s m b₁ + q₁) - (cellCenter s m b₂ + q₂)| := by
  obtain ⟨_, hp₁u, _, _⟩ := tiling2Centers_bounds hp₁
  obtain ⟨hp₂l, _, _, _⟩ := tiling2Centers_bounds hp₂
  have hcdiff : cellCenter s m a₂ - cellCenter s m a₁ = 2 * tileM s := by
    rw [cellCenter_def, cellCenter_def]
    have : (a₂ : ℤ) = (a₁ : ℤ) + 1 := by omega
    rw [this]; ring
  by_cases hclose : |(cellCenter s m a₁ + p₁) - (cellCenter s m a₂ + p₂)| ≤ 2 * (s : ℤ)
  · right
    have hgap : 2 * tileM s - p₁ + p₂ ≤ 2 * (s : ℤ) := by
      have hval : (cellCenter s m a₂ + p₂) - (cellCenter s m a₁ + p₁) =
          2 * tileM s - p₁ + p₂ := by linarith
      rw [abs_sub_comm, hval, abs_of_nonneg (by linarith)] at hclose
      exact hclose
    have hr1 := tiling2Centers_near_right hs hp₁ (by linarith)
    have hl2 := tiling2Centers_near_left hs hp₂ (by linarith)
    have hy1 : (p₁ = tileM s ∧ IsGridNode s m (cellCenter s m b₁ + q₁)) ∨
        InNegBand s m (cellCenter s m b₁ + q₁) := by
      rcases hr1 with ⟨hp₁M, rfl | rfl⟩ | hq1Icc
      · exact Or.inl ⟨hp₁M, cellCenter_add_tileM_isGridNode b₁⟩
      · exact Or.inl ⟨hp₁M, by
          simpa only [sub_eq_add_neg] using cellCenter_sub_tileM_isGridNode b₁⟩
      · exact Or.inr ⟨b₁, by simp only [Set.mem_Icc] at hq1Icc ⊢; omega⟩
    have hy2 : (p₂ = -tileM s ∧ IsGridNode s m (cellCenter s m b₂ + q₂)) ∨
        InPosBand s m (cellCenter s m b₂ + q₂) := by
      rcases hl2 with ⟨hp₂M, rfl | rfl⟩ | hq2Icc
      · exact Or.inl ⟨hp₂M, by
          simpa only [sub_eq_add_neg] using cellCenter_sub_tileM_isGridNode b₂⟩
      · exact Or.inl ⟨hp₂M, cellCenter_add_tileM_isGridNode b₂⟩
      · exact Or.inr ⟨b₂, by simp only [Set.mem_Icc] at hq2Icc ⊢; omega⟩
    rcases hy1 with ⟨hp₁M, hn1⟩ | hb1 <;> rcases hy2 with ⟨hp₂M, hn2⟩ | hb2
    · exact sep_isGridNode hn1 hn2 (fun hyeq ↦ hne (Prod.ext (by linarith) hyeq))
    · rw [abs_sub_comm]; exact sep_inPosBand_isGridNode hb2 hn1
    · exact sep_inNegBand_isGridNode hb1 hn2
    · exact sep_inNegBand_inPosBand hb1 hb2
  · left; omega

/-- Property (d) of $\mathcal{T}_2$: any two distinct center points of `tiled2Centers s m` are
separated by strictly more than $2s$ in at least one coordinate. -/
theorem tiled2Centers_sep {s m : ℕ} (hs : 1 ≤ s) {x₁ y₁ x₂ y₂ : ℤ}
    (h1 : (x₁, y₁) ∈ tiled2Centers s m) (h2 : (x₂, y₂) ∈ tiled2Centers s m)
    (hne : (x₁, y₁) ≠ (x₂, y₂)) :
    2 * (s : ℤ) < |x₁ - x₂| ∨ 2 * (s : ℤ) < |y₁ - y₂| := by
  obtain ⟨k₁, l₁, u₁, v₁, huv₁, rfl, rfl⟩ := mem_tiled2Centers.mp h1
  obtain ⟨k₂, l₂, u₂, v₂, huv₂, rfl, rfl⟩ := mem_tiled2Centers.mp h2
  obtain ⟨hu₁l, hu₁u, hv₁l, hv₁u⟩ := tiling2Centers_bounds huv₁
  obtain ⟨hu₂l, hu₂u, hv₂l, hv₂u⟩ := tiling2Centers_bounds huv₂
  by_cases hkx : k₁.val + 2 ≤ k₂.val
  · left; exact sep_cells_gt_one ⟨hu₁l, hu₁u⟩ ⟨hu₂l, hu₂u⟩ hkx
  by_cases hkx' : k₂.val + 2 ≤ k₁.val
  · left; rw [abs_sub_comm]; exact sep_cells_gt_one ⟨hu₂l, hu₂u⟩ ⟨hu₁l, hu₁u⟩ hkx'
  by_cases hly : l₁.val + 2 ≤ l₂.val
  · right; exact sep_cells_gt_one ⟨hv₁l, hv₁u⟩ ⟨hv₂l, hv₂u⟩ hly
  by_cases hly' : l₂.val + 2 ≤ l₁.val
  · right; rw [abs_sub_comm]; exact sep_cells_gt_one ⟨hv₂l, hv₂u⟩ ⟨hv₁l, hv₁u⟩ hly'
  by_cases hkeq : k₁ = k₂
  · subst hkeq
    by_cases hleq : l₁ = l₂
    · subst hleq
      have hne_uv : (u₁, v₁) ≠ (u₂, v₂) := fun heq ↦ hne (by
        simp only [Prod.mk.injEq] at heq ⊢; omega)
      simpa only [add_sub_add_left_eq_sub] using tiling2Centers_sep hs huv₁ huv₂ hne_uv
    · have hrot_adj : ∀ {a b₁ b₂ : Fin m} {p₁ q₁ p₂ q₂ : ℤ},
          (p₁, q₁) ∈ tiling2Centers s → (p₂, q₂) ∈ tiling2Centers s → b₁.val + 1 = b₂.val →
          (cellCenter s m a + p₁, cellCenter s m b₁ + q₁) ≠
            (cellCenter s m a + p₂, cellCenter s m b₂ + q₂) →
          2 * (s : ℤ) < |(cellCenter s m a + p₁) - (cellCenter s m a + p₂)| ∨
            2 * (s : ℤ) < |(cellCenter s m b₁ + q₁) - (cellCenter s m b₂ + q₂)| := by
        intro a b₁ b₂ p₁ q₁ p₂ q₂ hp₁ hp₂ hb hne'
        have hsym := cellCenter_rev (s := s) a
        have hne_rot : (cellCenter s m b₁ + q₁,
            cellCenter s m ⟨m - 1 - a.val, by omega⟩ + (-p₁)) ≠
            (cellCenter s m b₂ + q₂,
              cellCenter s m ⟨m - 1 - a.val, by omega⟩ + (-p₂)) := by
          intro heq; apply hne'
          simp only [Prod.mk.injEq, hsym] at heq ⊢; omega
        rcases sep_cells_adj_x hs (mem_tiling2Centers_rot270 hp₁)
            (mem_tiling2Centers_rot270 hp₂) hb hne_rot with hy | hx
        · right; exact hy
        · left
          simpa only [hsym, show (-cellCenter s m a + -p₁) - (-cellCenter s m a + -p₂) =
            -((cellCenter s m a + p₁) - (cellCenter s m a + p₂)) by ring, abs_neg] using hx
      have hlt_or : l₁.val + 1 = l₂.val ∨ l₂.val + 1 = l₁.val := by
        have : l₁.val ≠ l₂.val := fun h ↦ hleq (Fin.ext h); omega
      rcases hlt_or with hl | hl
      · exact hrot_adj huv₁ huv₂ hl hne
      · rcases hrot_adj huv₂ huv₁ hl (Ne.symm hne) with hx | hy
        · left; rwa [abs_sub_comm]
        · right; rwa [abs_sub_comm]
  · have hlt_or : k₁.val + 1 = k₂.val ∨ k₂.val + 1 = k₁.val := by
      have : k₁.val ≠ k₂.val := fun h ↦ hkeq (Fin.ext h); omega
    rcases hlt_or with hk | hk
    · exact sep_cells_adj_x hs huv₁ huv₂ hk hne
    · rcases sep_cells_adj_x hs huv₂ huv₁ hk (Ne.symm hne) with hx | hy
      · left; rwa [abs_sub_comm]
      · right; rwa [abs_sub_comm]

/-- Edge proximity along the right edge $x \ge L - 2s$ of `tiled2Centers s m`: every center
point within $2s$ of $x = L$ is either a grid-node boundary point $(L, y)$ or satisfies
`InNegBand s m y`. -/
theorem tiled2Centers_near_right {s m : ℕ} (hs : 1 ≤ s) {x y : ℤ}
    (h : (x, y) ∈ tiled2Centers s m) (hx : tiledHalfLen s m - 2 * (s : ℤ) ≤ x) :
    (x = tiledHalfLen s m ∧ IsGridNode s m y) ∨ InNegBand s m y := by
  have hM := tileM_pos s
  have h2s_lt_M : 2 * (s : ℤ) < 2 * tileM s := by
    have := two_mul_tileStep_lt_tileM hs
    rw [tileStep_def] at this; linarith
  obtain ⟨k₁, k₂, u, v, huv, rfl, rfl⟩ := mem_tiled2Centers.mp h
  obtain ⟨_, hu2, _, _⟩ := tiling2Centers_bounds huv
  have hk₁_last : (k₁ : ℤ) + 1 = (m : ℤ) := by
    rw [cellCenter_def, tiledHalfLen_def] at hx
    by_contra hne
    have hk₁_le : (k₁ : ℤ) + 2 ≤ (m : ℤ) := by omega
    nlinarith
  have hc₁ : cellCenter s m k₁ = tiledHalfLen s m - tileM s := by
    rw [cellCenter_def, tiledHalfLen_def]; nlinarith
  rcases tiling2Centers_near_right hs huv (by linarith) with ⟨rfl, rfl | rfl⟩ | hvIcc
  · left; exact ⟨by linarith, cellCenter_add_tileM_isGridNode k₂⟩
  · left
    exact ⟨by linarith, by
      simpa only [sub_eq_add_neg] using cellCenter_sub_tileM_isGridNode k₂⟩
  · right; exact ⟨k₂, by simp only [Set.mem_Icc] at hvIcc ⊢; omega⟩

/-- Edge proximity along the top edge $y \ge L - 2s$ of `tiled2Centers s m`. -/
theorem tiled2Centers_near_top {s m : ℕ} (hs : 1 ≤ s) {x y : ℤ}
    (h : (x, y) ∈ tiled2Centers s m) (hy : tiledHalfLen s m - 2 * (s : ℤ) ≤ y) :
    (y = tiledHalfLen s m ∧ IsGridNode s m x) ∨ InPosBand s m x := by
  rcases tiled2Centers_near_right hs (mem_tiled2Centers_rot270 h) hy with ⟨hyL, hnode⟩ | hband
  · left; exact ⟨hyL, isGridNode_neg_iff.mp hnode⟩
  · right; exact inNegBand_neg_iff.mp hband

/-- Edge proximity along the left edge $x \le -L + 2s$ of `tiled2Centers s m`. -/
theorem tiled2Centers_near_left {s m : ℕ} (hs : 1 ≤ s) {x y : ℤ}
    (h : (x, y) ∈ tiled2Centers s m) (hx : x ≤ -tiledHalfLen s m + 2 * (s : ℤ)) :
    (x = -tiledHalfLen s m ∧ IsGridNode s m y) ∨ InPosBand s m y := by
  have hneg : (-x, -y) ∈ tiled2Centers s m := mem_tiled2Centers_neg.mpr h
  rcases tiled2Centers_near_right hs hneg (by omega) with ⟨hxL, hnode⟩ | hband
  · left; exact ⟨by omega, isGridNode_neg_iff.mp hnode⟩
  · right; exact inNegBand_neg_iff.mp hband

/-- Edge proximity along the bottom edge $y \le -L + 2s$ of `tiled2Centers s m`. -/
theorem tiled2Centers_near_bottom {s m : ℕ} (hs : 1 ≤ s) {x y : ℤ}
    (h : (x, y) ∈ tiled2Centers s m) (hy : y ≤ -tiledHalfLen s m + 2 * (s : ℤ)) :
    (y = -tiledHalfLen s m ∧ IsGridNode s m x) ∨ InNegBand s m x := by
  have hrot : (-y, x) ∈ tiled2Centers s m := mem_tiled2Centers_rot90.mpr h
  rcases tiled2Centers_near_right hs hrot (by omega) with ⟨hyL, hnode⟩ | hband
  · left; exact ⟨by omega, hnode⟩
  · right; exact hband

private lemma exists_cell_of_mem_Icc {s m : ℕ} (hm : 1 ≤ m) {z : ℤ}
    (hz : z ∈ Set.Icc (-tiledHalfLen s m) (tiledHalfLen s m)) :
    ∃ k₀ : Fin m, z ∈ Set.Icc (cellCenter s m k₀ - tileM s) (cellCenter s m k₀ + tileM s) := by
  have hM := tileM_pos s
  let idx : ℤ := (z + tiledHalfLen s m) / (2 * tileM s)
  have h2M : 0 < 2 * tileM s := by omega
  have hidx0 : 0 ≤ idx := Int.ediv_nonneg (by linarith [hz.1]) (le_of_lt h2M)
  by_cases htop : z = tiledHalfLen s m
  · have hm1 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
    refine ⟨⟨m - 1, by omega⟩, ?_, ?_⟩
    · rw [cellCenter_def, tiledHalfLen_def] at *; simp only [hm1]; nlinarith
    · rw [cellCenter_def, tiledHalfLen_def] at *; simp only [hm1]; nlinarith
  · have hlt : z + tiledHalfLen s m < (m : ℤ) * (2 * tileM s) := by
      have hz2 : z < tiledHalfLen s m := lt_of_le_of_ne hz.2 htop
      rw [tiledHalfLen_def] at hz2 ⊢; linarith
    have hidx_lt : idx < (m : ℤ) := (Int.ediv_lt_iff_lt_mul h2M).mpr hlt
    have htoNat : idx.toNat < m := by omega
    have hk₀ : ((⟨idx.toNat, htoNat⟩ : Fin m) : ℤ) = idx := by
      change (idx.toNat : ℤ) = idx; omega
    have hdiv := Int.emod_add_mul_ediv (z + tiledHalfLen s m) (2 * tileM s)
    have hrem0 : 0 ≤ (z + tiledHalfLen s m) % (2 * tileM s) := Int.emod_nonneg _ (ne_of_gt h2M)
    have hrem1 : (z + tiledHalfLen s m) % (2 * tileM s) < 2 * tileM s :=
      Int.emod_lt_of_pos _ h2M
    refine ⟨⟨idx.toNat, htoNat⟩, ?_, ?_⟩ <;> rw [cellCenter_def, hk₀] <;> linarith

/-- Coordinate projection of `tiled2Centers s m` inside any cell $k \in \mathrm{Fin}\,m$: for
every $z \in [-L, L]$ and every $k \in \mathrm{Fin}\,m$, there are center points in cell $k$
having $x$-coordinate $z$ (respectively $y$-coordinate $z$). -/
theorem exists_tiled2Centers_in_cell {s m : ℕ} (hm : 1 ≤ m) {z : ℤ}
    (hz : z ∈ Set.Icc (-tiledHalfLen s m) (tiledHalfLen s m)) (k : Fin m) :
    (∃ y : ℤ, (z, y) ∈ tiled2Centers s m ∧
      y ∈ Set.Icc (cellCenter s m k - tileM s) (cellCenter s m k + tileM s)) ∧
    (∃ x : ℤ, (x, z) ∈ tiled2Centers s m ∧
      x ∈ Set.Icc (cellCenter s m k - tileM s) (cellCenter s m k + tileM s)) := by
  obtain ⟨k₀, hz1, hz2⟩ := exists_cell_of_mem_Icc hm hz
  have hu_mem : z - cellCenter s m k₀ ∈ Set.Icc (-tileM s) (tileM s) := ⟨by omega, by omega⟩
  obtain ⟨⟨v, hv⟩, ⟨u, hu⟩⟩ := tiling2Centers_proj_surj hu_mem
  obtain ⟨_, _, hv1, hv2⟩ := tiling2Centers_bounds hv
  obtain ⟨hu1, hu2, _, _⟩ := tiling2Centers_bounds hu
  refine ⟨⟨cellCenter s m k + v,
      mem_tiled2Centers.mpr ⟨k₀, k, z - cellCenter s m k₀, v, hv, by ring, rfl⟩,
      by omega, by omega⟩,
    ⟨cellCenter s m k + u,
      mem_tiled2Centers.mpr ⟨k, k₀, u, z - cellCenter s m k₀, hu, rfl, by ring⟩,
      by omega, by omega⟩⟩

private lemma exists_half_cell {s m : ℕ} {a b δ : ℤ}
    (hM : 0 < tileM s) (hδ0 : 0 ≤ δ) (hδM : δ ≤ tileM s)
    (ha : -tiledHalfLen s m ≤ a) (hb : b ≤ tiledHalfLen s m)
    (hs_pos : 0 < (s : ℤ)) (h2s_lt_M : 2 * (s : ℤ) < tileM s) (hlen : 4 * tileM s ≤ b - a) :
    ∃ k : Fin m,
      a + (s : ℤ) ≤ cellCenter s m k - tileM s + δ ∧
      cellCenter s m k + δ ≤ b - (s : ℤ) := by
  have h2M : 0 < 2 * tileM s := by omega
  let N : ℤ := a + (s : ℤ) + tiledHalfLen s m - δ + 2 * tileM s - 1
  let q : ℤ := N / (2 * tileM s)
  have hdiv := Int.emod_add_mul_ediv N (2 * tileM s)
  have hrem0 : 0 ≤ N % (2 * tileM s) := Int.emod_nonneg _ (ne_of_gt h2M)
  have hrem1 : N % (2 * tileM s) < 2 * tileM s := Int.emod_lt_of_pos _ h2M
  have hN : N = a + (s : ℤ) + tiledHalfLen s m - δ + 2 * tileM s - 1 := rfl
  have hq0 : 0 ≤ q := Int.ediv_nonneg (by linarith) (le_of_lt h2M)
  have hlo : a + (s : ℤ) ≤ -tiledHalfLen s m + 2 * q * tileM s + δ := by linarith
  have hhi : -tiledHalfLen s m + (2 * q * tileM s + tileM s) + δ ≤ b - (s : ℤ) := by linarith
  have hq_lt : q < (m : ℤ) := by
    have h1 : -tiledHalfLen s m + (2 * q * tileM s + tileM s) ≤ tiledHalfLen s m := by linarith
    rw [tiledHalfLen_def] at h1; nlinarith
  have htoNat : q.toNat < m := by omega
  have hq_eq : ((⟨q.toNat, htoNat⟩ : Fin m) : ℤ) = q := by change (q.toNat : ℤ) = q; omega
  refine ⟨⟨q.toNat, htoNat⟩, ?_, ?_⟩ <;> rw [cellCenter_def, hq_eq] <;> linarith

/-- Segment containment for `tiled2Centers s m`: along any horizontal or vertical segment of
length at least $D = 4(2s + 1)^3$ inside $[-L, L]^2$, there is a tile center in
`tiled2Centers s m` whose $(2s + 1)$-point segment lies completely inside $[a, b]$. -/
theorem exists_tiled2Centers_in_segment {s m : ℕ} (hs : 1 ≤ s) (hm : 1 ≤ m) {z a b : ℤ}
    (hz : z ∈ Set.Icc (-tiledHalfLen s m) (tiledHalfLen s m))
    (ha : a ∈ Set.Icc (-tiledHalfLen s m) (tiledHalfLen s m))
    (hb : b ∈ Set.Icc (-tiledHalfLen s m) (tiledHalfLen s m))
    (hlen : tileD s ≤ b - a) :
    (∃ y : ℤ, (z, y) ∈ tiled2Centers s m ∧ a + (s : ℤ) ≤ y ∧ y ≤ b - (s : ℤ)) ∧
    (∃ x : ℤ, (x, z) ∈ tiled2Centers s m ∧ a + (s : ℤ) ≤ x ∧ x ≤ b - (s : ℤ)) := by
  have hM := tileM_pos s
  have h2s_lt_M : 2 * (s : ℤ) < tileM s := by
    have := two_mul_tileStep_lt_tileM hs
    rw [tileStep_def] at this; linarith
  have hlen' : 4 * tileM s ≤ b - a := by rwa [tileD_def] at hlen
  obtain ⟨k_lo, hk_lo1, hk_lo2⟩ := exists_half_cell (m := m) hM le_rfl (le_of_lt hM)
    ha.1 hb.2 (by omega) h2s_lt_M hlen'
  obtain ⟨k_hi, hk_hi1, hk_hi2⟩ := exists_half_cell (m := m) hM (le_of_lt hM) le_rfl
    ha.1 hb.2 (by omega) h2s_lt_M hlen'
  obtain ⟨k₀, hz1, hz2⟩ := exists_cell_of_mem_Icc hm hz
  have hy_ex : ∃ y : ℤ, (z, y) ∈ tiled2Centers s m ∧ a + (s : ℤ) ≤ y ∧ y ≤ b - (s : ℤ) := by
    by_cases hsign : cellCenter s m k₀ ≤ z
    · obtain ⟨v, hv, hv1, hv2⟩ :=
        exists_y_tiling2Centers_of_nonneg (s := s) (z := z - cellCenter s m k₀)
          (by omega) (by omega)
      exact ⟨cellCenter s m k_lo + v,
        mem_tiled2Centers.mpr ⟨k₀, k_lo, z - cellCenter s m k₀, v, hv, by ring, rfl⟩,
        by omega, by omega⟩
    · obtain ⟨v, hv, hv1, hv2⟩ :=
        exists_y_tiling2Centers_of_nonpos (s := s) (z := z - cellCenter s m k₀)
          (by omega) (by omega)
      exact ⟨cellCenter s m k_hi + v,
        mem_tiled2Centers.mpr ⟨k₀, k_hi, z - cellCenter s m k₀, v, hv, by ring, rfl⟩,
        by omega, by omega⟩
  have hx_ex : ∃ x : ℤ, (x, z) ∈ tiled2Centers s m ∧ a + (s : ℤ) ≤ x ∧ x ≤ b - (s : ℤ) := by
    by_cases hsign : cellCenter s m k₀ ≤ z
    · obtain ⟨v, hv, hv1, hv2⟩ :=
        exists_y_tiling2Centers_of_nonneg (s := s) (z := z - cellCenter s m k₀)
          (by omega) (by omega)
      exact ⟨cellCenter s m k_hi + (-v),
        mem_tiled2Centers.mpr ⟨k_hi, k₀, -v, z - cellCenter s m k₀,
          mem_tiling2Centers_rot90.mpr hv, rfl, by ring⟩,
        by omega, by omega⟩
    · obtain ⟨v, hv, hv1, hv2⟩ :=
        exists_y_tiling2Centers_of_nonpos (s := s) (z := z - cellCenter s m k₀)
          (by omega) (by omega)
      exact ⟨cellCenter s m k_lo + (-v),
        mem_tiled2Centers.mpr ⟨k_lo, k₀, -v, z - cellCenter s m k₀,
          mem_tiling2Centers_rot90.mpr hv, rfl, by ring⟩,
        by omega, by omega⟩
  exact ⟨hy_ex, hx_ex⟩

end Tiled2D

end Papers.arxiv_2603_04693
