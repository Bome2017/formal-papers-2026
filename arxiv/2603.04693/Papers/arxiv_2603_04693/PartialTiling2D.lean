module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Su Gao, Steve Jackson, "On regulated
   partitions", arXiv:2603.04693 (arXiv:2603.04693v1), https://arxiv.org/abs/2603.04693v1. Original
   paper copyright (c) 2026 Su Gao, Steve Jackson, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of CC BY
   4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Int.Interval

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Scale Parameters and the 2D Partial Tiling $\mathcal{T}_2$

This module formalizes the scale parameters and the finite 2D partial tiling $\mathcal{T}_2$ of
$[-(2s+1)^3, (2s+1)^3]^2 \cap \mathbb{Z}^2$ by $(2s+1)$-squares, together with its rotational
symmetries, pairwise $\ell_\infty$-separation, coordinate projection surjectivity, corner
containment, and boundary-proximity band classification.

## Main declarations

- `Papers.arxiv_2603_04693.tileStep`, `Papers.arxiv_2603_04693.tileA`,
  `Papers.arxiv_2603_04693.tileM`, `Papers.arxiv_2603_04693.tileD`: scale parameters
  $2s + 1$, $(2s + 1)^2$, $(2s + 1)^3$, and $4(2s + 1)^3$.
- `Papers.arxiv_2603_04693.tiling2Index`, `Papers.arxiv_2603_04693.tiling2Centers`: the finite
  set of tile center points for the 2D partial tiling $\mathcal{T}_2$.
- `Papers.arxiv_2603_04693.tiling2Centers_bounds`,
  `Papers.arxiv_2603_04693.mem_tiling2Centers_rot90`,
  `Papers.arxiv_2603_04693.mem_tiling2Centers_neg`,
  `Papers.arxiv_2603_04693.mem_tiling2Centers_rot270`: coordinate bounds and rotational
  symmetries of $\mathcal{T}_2$.
- `Papers.arxiv_2603_04693.tiling2Centers_sep`,
  `Papers.arxiv_2603_04693.tiling2Centers_proj_surj`,
  `Papers.arxiv_2603_04693.tiling2Centers_corners`,
  `Papers.arxiv_2603_04693.tiling2Centers_near_right`,
  `Papers.arxiv_2603_04693.tiling2Centers_near_top`,
  `Papers.arxiv_2603_04693.tiling2Centers_near_left`,
  `Papers.arxiv_2603_04693.tiling2Centers_near_bottom`: pairwise $\ell_\infty$-separation
  greater than $2s$, signed and full coordinate projection surjectivity onto $[-M, M]$, corner
  containment, and edge-proximity band separation.

## Source correspondence

- `RegulatedPartitions20260304.tex` (`arXiv:2603.04693v1`):
  - Section 8.2 (partial tiling $\mathcal{T}_2$, properties (a)–(c)):
    `Papers.arxiv_2603_04693.tileStep`, `Papers.arxiv_2603_04693.tileA`,
    `Papers.arxiv_2603_04693.tileM`, `Papers.arxiv_2603_04693.tileD`,
    `Papers.arxiv_2603_04693.tiling2Index`, `Papers.arxiv_2603_04693.tiling2Centers`,
    `Papers.arxiv_2603_04693.tiling2Centers_bounds`,
    `Papers.arxiv_2603_04693.mem_tiling2Centers_rot90`,
    `Papers.arxiv_2603_04693.tiling2Centers_sep`,
    `Papers.arxiv_2603_04693.tiling2Centers_proj_surj`,
    `Papers.arxiv_2603_04693.tiling2Centers_corners`,
    `Papers.arxiv_2603_04693.tiling2Centers_near_right`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_04693

section Parameters

/-- Side length $2s + 1$ of an elementary tile $[-s, s]^d \cap \mathbb{Z}^d$. -/
def tileStep (s : ℕ) : ℤ := 2 * (s : ℤ) + 1

/-- Parameter $A = (2s + 1)^2$ governing the index grid of the partial tiling $\mathcal{T}_2$. -/
def tileA (s : ℕ) : ℤ := (tileStep s) ^ 2

/-- Half-side length $M = (2s + 1)^3$ of the square of corner tile centers in $\mathcal{T}_2$. -/
def tileM (s : ℕ) : ℤ := (tileStep s) ^ 3

/-- Minimum segment length $D = 4(2s + 1)^3$ guaranteed to contain an entire tile segment. -/
def tileD (s : ℕ) : ℤ := 4 * tileM s

/-- Definitional unfolding of `Papers.arxiv_2603_04693.tileStep`. -/
lemma tileStep_def (s : ℕ) : tileStep s = 2 * (s : ℤ) + 1 := by rfl

/-- Definitional unfolding of `Papers.arxiv_2603_04693.tileA`. -/
lemma tileA_def (s : ℕ) : tileA s = (tileStep s) ^ 2 := by rfl

/-- Definitional unfolding of `Papers.arxiv_2603_04693.tileM`. -/
lemma tileM_def (s : ℕ) : tileM s = (tileStep s) ^ 3 := by rfl

/-- Definitional unfolding of `Papers.arxiv_2603_04693.tileD`. -/
lemma tileD_def (s : ℕ) : tileD s = 4 * tileM s := by rfl

/-- Elementary relation $M = (2s + 1) A$. -/
lemma tileM_eq_step_mul_A (s : ℕ) : tileM s = tileStep s * tileA s := by
  simp only [tileM_def, tileA_def]; ring

/-- Elementary identity $A + 2s \cdot A = M$. -/
lemma tileA_add_two_mul_A (s : ℕ) : tileA s + 2 * (s : ℤ) * tileA s = tileM s := by
  rw [tileM_eq_step_mul_A, tileStep_def]; ring

/-- Positivity of `tileStep s`. -/
lemma tileStep_pos (s : ℕ) : 0 < tileStep s := by
  rw [tileStep_def]; omega

/-- For $s \ge 1$, the tile step satisfies $3 \le 2s + 1$. -/
lemma three_le_tileStep {s : ℕ} (hs : 1 ≤ s) : 3 ≤ tileStep s := by
  rw [tileStep_def]; omega

/-- Positivity of `tileA s`. -/
lemma tileA_pos (s : ℕ) : 0 < tileA s := by
  rw [tileA_def]; exact sq_pos_of_pos (tileStep_pos s)

/-- Positivity of `tileM s`. -/
lemma tileM_pos (s : ℕ) : 0 < tileM s := by
  rw [tileM_def]; exact pow_pos (tileStep_pos s) 3

/-- The tile step is always at most $A = (2s + 1)^2$. -/
lemma tileStep_le_tileA (s : ℕ) : tileStep s ≤ tileA s := by
  have h1 : 1 ≤ tileStep s := by rw [tileStep_def]; omega
  rw [tileA_def]; nlinarith

/-- The tile step is always at most $M = (2s + 1)^3$. -/
lemma tileStep_le_tileM (s : ℕ) : tileStep s ≤ tileM s := by
  have h1 : 1 ≤ tileStep s := by rw [tileStep_def]; omega
  have hA := tileStep_le_tileA s
  rw [tileM_eq_step_mul_A]; nlinarith

/-- For $s \ge 1$, the tile step is strictly smaller than $A = (2s + 1)^2$. -/
lemma tileStep_lt_tileA {s : ℕ} (hs : 1 ≤ s) : tileStep s < tileA s := by
  have h3 := three_le_tileStep hs
  rw [tileA_def]; nlinarith

/-- Lower bound $3 \cdot (2s + 1) \le A$ for $s \ge 1$. -/
lemma three_mul_tileStep_le_tileA {s : ℕ} (hs : 1 ≤ s) : 3 * tileStep s ≤ tileA s := by
  have h3 := three_le_tileStep hs
  rw [tileA_def]; nlinarith

/-- For $s \ge 1$, the strict bound $2(2s + 1) < M = (2s + 1)^3$ holds. -/
lemma two_mul_tileStep_lt_tileM {s : ℕ} (hs : 1 ≤ s) : 2 * tileStep s < tileM s := by
  have h3 := three_le_tileStep hs
  have hA := three_mul_tileStep_le_tileA hs
  rw [tileM_eq_step_mul_A]; nlinarith

private lemma lt_abs_mul_of_ne {a b c : ℤ} (hc : 0 < c) (hab : a ≠ b) :
    c - 1 < |(a - b) * c| := by
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · have hneg : (a - b) * c ≤ -c := by nlinarith
    rw [abs_of_nonpos (by linarith)]; linarith
  · have hpos : c ≤ (a - b) * c := by nlinarith
    rw [abs_of_nonneg (by linarith)]; linarith

end Parameters

section Tiling2D

/-- Parameter set $([0, A - 1] \times [0, 2s]) \cup \{(A, 2s)\}$ for the four quadrants of
$\mathcal{T}_2$. -/
def tiling2Index (s : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc 0 (tileA s - 1) ×ˢ Finset.Icc 0 (2 * (s : ℤ))) ∪ {(tileA s, 2 * (s : ℤ))}

/-- Definitional unfolding of `Papers.arxiv_2603_04693.tiling2Index`. -/
lemma tiling2Index_def (s : ℕ) :
    tiling2Index s =
      (Finset.Icc 0 (tileA s - 1) ×ˢ Finset.Icc 0 (2 * (s : ℤ))) ∪
        {(tileA s, 2 * (s : ℤ))} := by rfl

/-- Membership characterization for `Papers.arxiv_2603_04693.tiling2Index`. -/
@[simp, grind =]
lemma mem_tiling2Index {s : ℕ} {α β : ℤ} :
    (α, β) ∈ tiling2Index s ↔
      ((0 ≤ α ∧ α ≤ tileA s - 1) ∧ (0 ≤ β ∧ β ≤ 2 * (s : ℤ))) ∨
        (α = tileA s ∧ β = 2 * (s : ℤ)) := by
  simp only [tiling2Index_def, Finset.mem_union, Finset.mem_product, Finset.mem_Icc,
    Finset.mem_singleton, Prod.mk.injEq]

/-- The finite set of tile center points of the 2D partial tiling $\mathcal{T}_2$. -/
def tiling2Centers (s : ℕ) : Finset (ℤ × ℤ) :=
  (tiling2Index s).image (fun p ↦ (p.1 * tileStep s, p.1 + p.2 * tileA s)) ∪
    (tiling2Index s).image (fun p ↦ (-p.1 - p.2 * tileA s, p.1 * tileStep s)) ∪
    (tiling2Index s).image (fun p ↦ (-p.1 * tileStep s, -p.1 - p.2 * tileA s)) ∪
    (tiling2Index s).image (fun p ↦ (p.1 + p.2 * tileA s, -p.1 * tileStep s))

/-- Definitional unfolding of `Papers.arxiv_2603_04693.tiling2Centers`. -/
lemma tiling2Centers_def (s : ℕ) :
    tiling2Centers s =
      (tiling2Index s).image (fun p ↦ (p.1 * tileStep s, p.1 + p.2 * tileA s)) ∪
        (tiling2Index s).image (fun p ↦ (-p.1 - p.2 * tileA s, p.1 * tileStep s)) ∪
        (tiling2Index s).image (fun p ↦ (-p.1 * tileStep s, -p.1 - p.2 * tileA s)) ∪
        (tiling2Index s).image (fun p ↦ (p.1 + p.2 * tileA s, -p.1 * tileStep s)) := by rfl

private lemma mem_tiling2Centers_iff_quads {s : ℕ} {x y : ℤ} :
    (x, y) ∈ tiling2Centers s ↔
      (∃ α β, (α, β) ∈ tiling2Index s ∧ x = α * tileStep s ∧ y = α + β * tileA s) ∨
      (∃ α β, (α, β) ∈ tiling2Index s ∧ x = -α - β * tileA s ∧ y = α * tileStep s) ∨
      (∃ α β, (α, β) ∈ tiling2Index s ∧ x = -α * tileStep s ∧ y = -α - β * tileA s) ∨
      (∃ α β, (α, β) ∈ tiling2Index s ∧ x = α + β * tileA s ∧ y = -α * tileStep s) := by
  simp only [tiling2Centers_def, Finset.mem_union, Finset.mem_image, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro (((⟨α, β, h, hx, hy⟩ | ⟨α, β, h, hx, hy⟩) |
      ⟨α, β, h, hx, hy⟩) | ⟨α, β, h, hx, hy⟩)
    · exact Or.inl ⟨α, β, h, hx.symm, hy.symm⟩
    · exact Or.inr (Or.inl ⟨α, β, h, hx.symm, hy.symm⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨α, β, h, hx.symm, hy.symm⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨α, β, h, hx.symm, hy.symm⟩))
  · rintro (⟨α, β, h, hx, hy⟩ | ⟨α, β, h, hx, hy⟩ |
      ⟨α, β, h, hx, hy⟩ | ⟨α, β, h, hx, hy⟩)
    · left; left; left; exact ⟨α, β, h, hx.symm, hy.symm⟩
    · left; left; right; exact ⟨α, β, h, hx.symm, hy.symm⟩
    · left; right; exact ⟨α, β, h, hx.symm, hy.symm⟩
    · right; exact ⟨α, β, h, hx.symm, hy.symm⟩

private lemma q1_bounds {s : ℕ} {α β : ℤ} (h : (α, β) ∈ tiling2Index s) :
    0 ≤ α * tileStep s ∧ α * tileStep s ≤ tileM s ∧
      0 ≤ α + β * tileA s ∧ α + β * tileA s ≤ tileM s := by
  have hstep := tileStep_pos s
  have hA := tileA_pos s
  have hMA := tileM_eq_step_mul_A s
  have hMsum := tileA_add_two_mul_A s
  rw [mem_tiling2Index] at h
  rcases h with ⟨⟨hα0, hα1⟩, ⟨hβ0, hβ1⟩⟩ | ⟨rfl, rfl⟩
  · refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  · refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- Every center point of $\mathcal{T}_2$ lies in $[-M, M]^2$. -/
theorem tiling2Centers_bounds {s : ℕ} {x y : ℤ} (h : (x, y) ∈ tiling2Centers s) :
    -tileM s ≤ x ∧ x ≤ tileM s ∧ -tileM s ≤ y ∧ y ≤ tileM s := by
  have hM := tileM_pos s
  rw [mem_tiling2Centers_iff_quads] at h
  rcases h with ⟨α, β, hab, rfl, rfl⟩ | ⟨α, β, hab, rfl, rfl⟩ |
    ⟨α, β, hab, rfl, rfl⟩ | ⟨α, β, hab, rfl, rfl⟩ <;>
  · obtain ⟨h1, h2, h3, h4⟩ := q1_bounds hab
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- $90^\circ$ counterclockwise rotational invariance of
`Papers.arxiv_2603_04693.tiling2Centers`. -/
theorem mem_tiling2Centers_rot90 {s : ℕ} {x y : ℤ} :
    (-y, x) ∈ tiling2Centers s ↔ (x, y) ∈ tiling2Centers s := by
  simp only [mem_tiling2Centers_iff_quads]
  constructor
  · rintro (⟨α, β, hab, h1, h2⟩ | ⟨α, β, hab, h1, h2⟩ |
      ⟨α, β, hab, h1, h2⟩ | ⟨α, β, hab, h1, h2⟩)
    · right; right; right; exact ⟨α, β, hab, h2, by linarith⟩
    · left; exact ⟨α, β, hab, h2, by linarith⟩
    · right; left; exact ⟨α, β, hab, by linarith, by linarith⟩
    · right; right; left; exact ⟨α, β, hab, by linarith, by linarith⟩
  · rintro (⟨α, β, hab, h1, h2⟩ | ⟨α, β, hab, h1, h2⟩ |
      ⟨α, β, hab, h1, h2⟩ | ⟨α, β, hab, h1, h2⟩)
    · right; left; exact ⟨α, β, hab, by linarith, h1⟩
    · right; right; left; exact ⟨α, β, hab, by linarith, by linarith⟩
    · right; right; right; exact ⟨α, β, hab, by linarith, by linarith⟩
    · left; exact ⟨α, β, hab, by linarith, h1⟩

/-- Central inversion ($180^\circ$ rotation) invariance of
`Papers.arxiv_2603_04693.tiling2Centers`. -/
theorem mem_tiling2Centers_neg {s : ℕ} {x y : ℤ} :
    (-x, -y) ∈ tiling2Centers s ↔ (x, y) ∈ tiling2Centers s := by
  have h1 := mem_tiling2Centers_rot90 (s := s) (x := -y) (y := x)
  have h2 := mem_tiling2Centers_rot90 (s := s) (x := x) (y := y)
  simpa only [neg_neg] using h1.trans h2

/-- $270^\circ$ counterclockwise ($90^\circ$ clockwise) rotational invariance of
`Papers.arxiv_2603_04693.tiling2Centers`. -/
theorem mem_tiling2Centers_rot270 {s : ℕ} {x y : ℤ}
    (h : (x, y) ∈ tiling2Centers s) : (y, -x) ∈ tiling2Centers s := by
  have h1 := mem_tiling2Centers_rot90.mpr h
  have h2 := mem_tiling2Centers_rot90.mpr h1
  have h3 := mem_tiling2Centers_rot90.mpr h2
  simpa only [neg_neg] using h3

private lemma sep_q1_q1 {s : ℕ} {α₁ β₁ α₂ β₂ : ℤ}
    (hne : (α₁ * tileStep s, α₁ + β₁ * tileA s) ≠ (α₂ * tileStep s, α₂ + β₂ * tileA s)) :
    2 * (s : ℤ) < |α₁ * tileStep s - α₂ * tileStep s| ∨
      2 * (s : ℤ) < |(α₁ + β₁ * tileA s) - (α₂ + β₂ * tileA s)| := by
  have hstep := tileStep_def s
  have hA := tileA_pos s
  by_cases hα : α₁ = α₂
  · subst hα
    right
    have hβne : β₁ ≠ β₂ := fun hβ ↦ hne (by rw [hβ])
    have h1 := lt_abs_mul_of_ne hA hβne
    have hstep_le_A := tileStep_le_tileA s
    rw [show (α₁ + β₁ * tileA s) - (α₁ + β₂ * tileA s) = (β₁ - β₂) * tileA s by ring]
    linarith
  · left
    have h1 := lt_abs_mul_of_ne (tileStep_pos s) hα
    rw [show α₁ * tileStep s - α₂ * tileStep s = (α₁ - α₂) * tileStep s by ring]
    linarith

private lemma sep_q1_q2 {s : ℕ} (hs : 1 ≤ s) {α₁ β₁ α₂ β₂ : ℤ}
    (h1 : (α₁, β₁) ∈ tiling2Index s) (h2 : (α₂, β₂) ∈ tiling2Index s)
    (hne : (α₁ * tileStep s, α₁ + β₁ * tileA s) ≠ (-α₂ - β₂ * tileA s, α₂ * tileStep s)) :
    2 * (s : ℤ) < |α₁ * tileStep s - (-α₂ - β₂ * tileA s)| ∨
      2 * (s : ℤ) < |(α₁ + β₁ * tileA s) - α₂ * tileStep s| := by
  have hstep := tileStep_def s
  have hstep_pos := tileStep_pos s
  have hA_pos := tileA_pos s
  have hstep_lt_A := tileStep_lt_tileA hs
  rw [mem_tiling2Index] at h1 h2
  have hα₁0 : 0 ≤ α₁ := by rcases h1 with ⟨⟨h, _⟩, _⟩ | ⟨rfl, _⟩ <;> linarith
  have hβ₁0 : 0 ≤ β₁ := by rcases h1 with ⟨_, ⟨h, _⟩⟩ | ⟨_, rfl⟩ <;> omega
  have hα₂0 : 0 ≤ α₂ := by rcases h2 with ⟨⟨h, _⟩, _⟩ | ⟨rfl, _⟩ <;> linarith
  have hβ₂0 : 0 ≤ β₂ := by rcases h2 with ⟨_, ⟨h, _⟩⟩ | ⟨_, rfl⟩ <;> omega
  have hxsum : |α₁ * tileStep s - (-α₂ - β₂ * tileA s)| =
      α₁ * tileStep s + α₂ + β₂ * tileA s := by
    rw [show α₁ * tileStep s - (-α₂ - β₂ * tileA s) =
      α₁ * tileStep s + α₂ + β₂ * tileA s by ring, abs_of_nonneg (by nlinarith)]
  by_cases hα₁ : 1 ≤ α₁
  · left; rw [hxsum]; nlinarith
  · have hα₁_eq : α₁ = 0 := by omega
    subst hα₁_eq
    by_cases hβ₂ : 1 ≤ β₂
    · left; rw [hxsum]; nlinarith
    · have hβ₂_eq : β₂ = 0 := by omega
      subst hβ₂_eq
      by_cases hα₂ : 1 ≤ α₂
      · by_cases hβ₁ : β₁ = 0
        · subst hβ₁
          right
          rw [show (0 + 0 * tileA s) - α₂ * tileStep s = -(α₂ * tileStep s) by ring,
            abs_neg, abs_of_nonneg (by nlinarith)]
          nlinarith
        · have hβ₁_ge : 1 ≤ β₁ := by omega
          by_cases hα₂_big : tileStep s ≤ α₂
          · left; rw [hxsum]; nlinarith
          · right
            have hlt : α₂ * tileStep s ≤ (tileStep s - 1) * tileStep s := by nlinarith
            have hAeq : tileA s = tileStep s * tileStep s := by rw [tileA_def]; ring
            have hdiff_ge : tileStep s ≤ (0 + β₁ * tileA s) - α₂ * tileStep s := by nlinarith
            rw [abs_of_nonneg (by linarith)]; omega
      · have hα₂_eq : α₂ = 0 := by omega
        subst hα₂_eq
        have hβ₁_ne : β₁ ≠ 0 := fun h0 ↦ hne (by simp [h0])
        right
        have hβ₁_ge : 1 ≤ β₁ := by omega
        rw [show (0 + β₁ * tileA s) - 0 * tileStep s = β₁ * tileA s by ring,
          abs_of_nonneg (by nlinarith)]
        nlinarith

private lemma sep_q1_q3 {s : ℕ} {α₁ β₁ α₂ β₂ : ℤ}
    (h1 : (α₁, β₁) ∈ tiling2Index s) (h2 : (α₂, β₂) ∈ tiling2Index s)
    (hne : (α₁ * tileStep s, α₁ + β₁ * tileA s) ≠ (-α₂ * tileStep s, -α₂ - β₂ * tileA s)) :
    2 * (s : ℤ) < |α₁ * tileStep s - (-α₂ * tileStep s)| ∨
      2 * (s : ℤ) < |(α₁ + β₁ * tileA s) - (-α₂ - β₂ * tileA s)| := by
  have hstep := tileStep_def s
  have hstep_pos := tileStep_pos s
  have hA_pos := tileA_pos s
  rw [mem_tiling2Index] at h1 h2
  have hα₁0 : 0 ≤ α₁ := by rcases h1 with ⟨⟨h, _⟩, _⟩ | ⟨rfl, _⟩ <;> linarith
  have hβ₁0 : 0 ≤ β₁ := by rcases h1 with ⟨_, ⟨h, _⟩⟩ | ⟨_, rfl⟩ <;> omega
  have hα₂0 : 0 ≤ α₂ := by rcases h2 with ⟨⟨h, _⟩, _⟩ | ⟨rfl, _⟩ <;> linarith
  have hβ₂0 : 0 ≤ β₂ := by rcases h2 with ⟨_, ⟨h, _⟩⟩ | ⟨_, rfl⟩ <;> omega
  by_cases hα : 1 ≤ α₁ + α₂
  · left
    rw [show α₁ * tileStep s - (-α₂ * tileStep s) = (α₁ + α₂) * tileStep s by ring,
      abs_of_nonneg (by nlinarith)]
    nlinarith
  · have hα₁_eq : α₁ = 0 := by omega
    have hα₂_eq : α₂ = 0 := by omega
    subst hα₁_eq; subst hα₂_eq
    have hβ_ge : 1 ≤ β₁ + β₂ := by
      by_contra hlt
      have hβ₁0' : β₁ = 0 := by omega
      have hβ₂0' : β₂ = 0 := by omega
      subst hβ₁0'; subst hβ₂0'
      exact hne (by simp)
    right
    rw [show (0 + β₁ * tileA s) - (-0 - β₂ * tileA s) = (β₁ + β₂) * tileA s by ring,
      abs_of_nonneg (by nlinarith)]
    have hstep_le_A := tileStep_le_tileA s
    nlinarith

private lemma sep_q1_any {s : ℕ} (hs : 1 ≤ s) {α₁ β₁ u₂ v₂ : ℤ}
    (hab₁ : (α₁, β₁) ∈ tiling2Index s) (hu₂ : (u₂, v₂) ∈ tiling2Centers s)
    (hne : (α₁ * tileStep s, α₁ + β₁ * tileA s) ≠ (u₂, v₂)) :
    2 * (s : ℤ) < |α₁ * tileStep s - u₂| ∨
      2 * (s : ℤ) < |(α₁ + β₁ * tileA s) - v₂| := by
  rw [mem_tiling2Centers_iff_quads] at hu₂
  rcases hu₂ with ⟨α₂, β₂, hab₂, rfl, rfl⟩ | ⟨α₂, β₂, hab₂, rfl, rfl⟩ |
    ⟨α₂, β₂, hab₂, rfl, rfl⟩ | ⟨α₂, β₂, hab₂, rfl, rfl⟩
  · exact sep_q1_q1 hne
  · exact sep_q1_q2 hs hab₁ hab₂ hne
  · exact sep_q1_q3 hab₁ hab₂ hne
  · have hne_rot : (α₂ * tileStep s, α₂ + β₂ * tileA s) ≠
        (-α₁ - β₁ * tileA s, α₁ * tileStep s) := by
      intro heq; apply hne
      simp only [Prod.mk.injEq] at heq ⊢
      exact ⟨heq.2.symm, by linarith [heq.1]⟩
    rcases sep_q1_q2 hs hab₂ hab₁ hne_rot with hx | hy
    · right; simpa only [show α₂ * tileStep s - (-α₁ - β₁ * tileA s) =
        (α₁ + β₁ * tileA s) - (-α₂ * tileStep s) by ring] using hx
    · left; simpa only [show (α₂ + β₂ * tileA s) - α₁ * tileStep s =
        -(α₁ * tileStep s - (α₂ + β₂ * tileA s)) by ring, abs_neg] using hy

/-- Property (a) of $\mathcal{T}_2$: any two distinct tile center points are separated by strictly
more than $2s$ in at least one coordinate. -/
theorem tiling2Centers_sep {s : ℕ} (hs : 1 ≤ s) {x₁ y₁ x₂ y₂ : ℤ}
    (h1 : (x₁, y₁) ∈ tiling2Centers s) (h2 : (x₂, y₂) ∈ tiling2Centers s)
    (hne : (x₁, y₁) ≠ (x₂, y₂)) :
    2 * (s : ℤ) < |x₁ - x₂| ∨ 2 * (s : ℤ) < |y₁ - y₂| := by
  rw [mem_tiling2Centers_iff_quads] at h1
  rcases h1 with ⟨α, β, hab, rfl, rfl⟩ | ⟨α, β, hab, rfl, rfl⟩ |
    ⟨α, β, hab, rfl, rfl⟩ | ⟨α, β, hab, rfl, rfl⟩
  · exact sep_q1_any hs hab h2 hne
  · have hsep := sep_q1_any hs hab (mem_tiling2Centers_rot270 h2) (by
      intro heq; apply hne; simp only [Prod.mk.injEq] at heq ⊢
      exact ⟨by linarith [heq.2], heq.1⟩)
    rcases hsep with h | h
    · right; exact h
    · left; simpa only [show (α + β * tileA s) - (-x₂) = -((-α - β * tileA s) - x₂) by ring,
        abs_neg] using h
  · have hsep := sep_q1_any hs hab (mem_tiling2Centers_neg.mpr h2) (by
      intro heq; apply hne; simp only [Prod.mk.injEq] at heq ⊢
      exact ⟨by linarith [heq.1], by linarith [heq.2]⟩)
    rcases hsep with h | h
    · left; simpa only [show α * tileStep s - (-x₂) = -(-α * tileStep s - x₂) by ring,
        abs_neg] using h
    · right; simpa only [show (α + β * tileA s) - (-y₂) = -((-α - β * tileA s) - y₂) by ring,
        abs_neg] using h
  · have hsep := sep_q1_any hs hab (mem_tiling2Centers_rot90.mpr h2) (by
      intro heq; apply hne; simp only [Prod.mk.injEq] at heq ⊢
      exact ⟨heq.2, by linarith [heq.1]⟩)
    rcases hsep with h | h
    · right; simpa only [show α * tileStep s - (-y₂) = -(-α * tileStep s - y₂) by ring,
        abs_neg] using h
    · left; exact h

/-- Signed coordinate projection surjectivity on $[0, M]$: every $z \in [0, M]$ is the
$x$-coordinate of a center point $(z, y) \in \mathcal{T}_2$ with $y \in [-M, 0]$. -/
theorem exists_y_tiling2Centers_of_nonneg {s : ℕ} {z : ℤ}
    (hz0 : 0 ≤ z) (hzM : z ≤ tileM s) :
    ∃ y : ℤ, (z, y) ∈ tiling2Centers s ∧ y ∈ Set.Icc (-tileM s) 0 := by
  have hstep := tileStep_pos s
  have hA := tileA_pos s
  have hMA := tileM_eq_step_mul_A s
  have hMsum := tileA_add_two_mul_A s
  by_cases htop : z = tileM s
  · refine ⟨-tileM s, ?_, le_rfl, by linarith [tileM_pos s]⟩
    rw [mem_tiling2Centers_iff_quads]
    right; right; right
    refine ⟨tileA s, 2 * (s : ℤ), by simp, ?_, ?_⟩
    · rw [htop, hMsum]
    · rw [hMA]; ring
  · have hz_lt : z < (2 * (s : ℤ) + 1) * tileA s := by
      have : (2 * (s : ℤ) + 1) * tileA s = tileM s := by rw [hMA, tileStep_def]
      omega
    let β : ℤ := z / tileA s
    let α : ℤ := z % tileA s
    have hα0 : 0 ≤ α := Int.emod_nonneg z (ne_of_gt hA)
    have hα1 : α < tileA s := Int.emod_lt_of_pos z hA
    have hβ0 : 0 ≤ β := Int.ediv_nonneg hz0 (le_of_lt hA)
    have hβ1 : β ≤ 2 * (s : ℤ) := by
      have hlt : β < 2 * (s : ℤ) + 1 := (Int.ediv_lt_iff_lt_mul hA).mpr (by linarith)
      omega
    have hdiv : α + β * tileA s = z := by
      have h := Int.emod_add_mul_ediv z (tileA s)
      linarith
    refine ⟨-α * tileStep s, ?_, by nlinarith, by nlinarith⟩
    rw [mem_tiling2Centers_iff_quads]
    right; right; right
    exact ⟨α, β, mem_tiling2Index.mpr (Or.inl ⟨⟨hα0, by omega⟩, ⟨hβ0, hβ1⟩⟩), hdiv.symm, rfl⟩

/-- Signed coordinate projection surjectivity on $[-M, 0]$: every $z \in [-M, 0]$ is the
$x$-coordinate of a center point $(z, y) \in \mathcal{T}_2$ with $y \in [0, M]$. -/
theorem exists_y_tiling2Centers_of_nonpos {s : ℕ} {z : ℤ}
    (hzM : -tileM s ≤ z) (hz0 : z ≤ 0) :
    ∃ y : ℤ, (z, y) ∈ tiling2Centers s ∧ y ∈ Set.Icc 0 (tileM s) := by
  obtain ⟨y, hy, hy1, hy2⟩ :=
    exists_y_tiling2Centers_of_nonneg (s := s) (z := -z) (by omega) (by omega)
  exact ⟨-y, by simpa only [neg_neg] using mem_tiling2Centers_neg.mpr hy, by omega, by omega⟩

/-- Property (b) of $\mathcal{T}_2$: both coordinate projections of `tiling2Centers s` cover the
entire integer interval $[-M, M]$. -/
theorem tiling2Centers_proj_surj {s : ℕ} {z : ℤ} (hz : z ∈ Set.Icc (-tileM s) (tileM s)) :
    (∃ y : ℤ, (z, y) ∈ tiling2Centers s) ∧ (∃ x : ℤ, (x, z) ∈ tiling2Centers s) := by
  have hx : ∃ y : ℤ, (z, y) ∈ tiling2Centers s := by
    by_cases hz0 : 0 ≤ z
    · obtain ⟨y, hy, _⟩ := exists_y_tiling2Centers_of_nonneg hz0 hz.2
      exact ⟨y, hy⟩
    · obtain ⟨y, hy, _⟩ := exists_y_tiling2Centers_of_nonpos hz.1 (by omega)
      exact ⟨y, hy⟩
  refine ⟨hx, ?_⟩
  obtain ⟨y, hy⟩ := hx
  exact ⟨-y, mem_tiling2Centers_rot90.mpr hy⟩

/-- Property (c) of $\mathcal{T}_2$: all four corners $(\pm M, \pm M)$ belong to
`tiling2Centers s`. -/
theorem tiling2Centers_corners (s : ℕ) :
    (tileM s, tileM s) ∈ tiling2Centers s ∧
    (-tileM s, tileM s) ∈ tiling2Centers s ∧
    (-tileM s, -tileM s) ∈ tiling2Centers s ∧
    (tileM s, -tileM s) ∈ tiling2Centers s := by
  have h1 : (tileM s, tileM s) ∈ tiling2Centers s := by
    rw [mem_tiling2Centers_iff_quads]
    left
    refine ⟨tileA s, 2 * (s : ℤ), by simp, ?_, ?_⟩
    · rw [tileM_eq_step_mul_A]; ring
    · rw [tileA_add_two_mul_A]
  have h2 : (-tileM s, tileM s) ∈ tiling2Centers s := mem_tiling2Centers_rot90.mpr h1
  have h3 : (-tileM s, -tileM s) ∈ tiling2Centers s := mem_tiling2Centers_neg.mpr h1
  have h4 : (tileM s, -tileM s) ∈ tiling2Centers s := by
    simpa only [neg_neg] using mem_tiling2Centers_rot90.mpr h3
  exact ⟨h1, h2, h3, h4⟩

/-- Boundary proximity along the right edge $x \ge M - 2s$ of $\mathcal{T}_2$: every center point
within $2s$ of the right edge is either a right corner $(M, \pm M)$ or lies in the negative
vertical band $[-M + (2s + 1), -(2s + 1)]$. -/
theorem tiling2Centers_near_right {s : ℕ} (hs : 1 ≤ s) {x y : ℤ}
    (h : (x, y) ∈ tiling2Centers s) (hx : tileM s - 2 * (s : ℤ) ≤ x) :
    (x = tileM s ∧ (y = tileM s ∨ y = -tileM s)) ∨
      y ∈ Set.Icc (-tileM s + tileStep s) (-tileStep s) := by
  have hstep_def := tileStep_def s
  have hstep_pos := tileStep_pos s
  have hA_pos := tileA_pos s
  have hMA := tileM_eq_step_mul_A s
  have hMsum := tileA_add_two_mul_A s
  have h2step_M := two_mul_tileStep_lt_tileM hs
  rw [mem_tiling2Centers_iff_quads] at h
  rcases h with ⟨α, β, hab, rfl, rfl⟩ | ⟨α, β, hab, rfl, rfl⟩ |
    ⟨α, β, hab, rfl, rfl⟩ | ⟨α, β, hab, rfl, rfl⟩
  · rw [mem_tiling2Index] at hab
    rcases hab with ⟨⟨_, hα1⟩, _⟩ | ⟨rfl, rfl⟩
    · have : α * tileStep s ≤ tileM s - tileStep s := by nlinarith
      omega
    · left; exact ⟨by rw [hMA]; ring, Or.inl hMsum⟩
  · obtain ⟨_, _, h2y0, _⟩ := q1_bounds hab
    linarith
  · obtain ⟨h3x0, _, _, _⟩ := q1_bounds hab
    linarith
  · rw [mem_tiling2Index] at hab
    rcases hab with ⟨⟨hα0, hα1⟩, ⟨hβ0, hβ1⟩⟩ | ⟨rfl, rfl⟩
    · have hβ_eq : β = 2 * (s : ℤ) := by
        by_contra hne
        have hβ_le : β ≤ 2 * (s : ℤ) - 1 := by omega
        have hbound : α + β * tileA s ≤ tileM s - tileA s - 1 := by nlinarith
        have hstep_le_A := tileStep_le_tileA s
        omega
      subst hβ_eq
      have hα_pos : 1 ≤ α := by
        have h3step_A := three_mul_tileStep_le_tileA hs
        nlinarith
      right
      refine ⟨?_, ?_⟩ <;> nlinarith
    · left; exact ⟨hMsum, Or.inr (by rw [hMA]; ring)⟩

/-- Boundary proximity along the top edge $y \ge M - 2s$ of $\mathcal{T}_2$. -/
theorem tiling2Centers_near_top {s : ℕ} (hs : 1 ≤ s) {x y : ℤ}
    (h : (x, y) ∈ tiling2Centers s) (hy : tileM s - 2 * (s : ℤ) ≤ y) :
    (y = tileM s ∧ (x = -tileM s ∨ x = tileM s)) ∨
      x ∈ Set.Icc (tileStep s) (tileM s - tileStep s) := by
  have hrot := mem_tiling2Centers_rot270 h
  rcases tiling2Centers_near_right hs hrot hy with ⟨hyM, hxM | hxM⟩ | hxIcc
  · left; exact ⟨hyM, Or.inl (by omega)⟩
  · left; exact ⟨hyM, Or.inr (by omega)⟩
  · right; simp only [Set.mem_Icc] at hxIcc ⊢; omega

/-- Boundary proximity along the left edge $x \le -M + 2s$ of $\mathcal{T}_2$. -/
theorem tiling2Centers_near_left {s : ℕ} (hs : 1 ≤ s) {x y : ℤ}
    (h : (x, y) ∈ tiling2Centers s) (hx : x ≤ -tileM s + 2 * (s : ℤ)) :
    (x = -tileM s ∧ (y = -tileM s ∨ y = tileM s)) ∨
      y ∈ Set.Icc (tileStep s) (tileM s - tileStep s) := by
  have hneg : (-x, -y) ∈ tiling2Centers s := mem_tiling2Centers_neg.mpr h
  rcases tiling2Centers_near_right hs hneg (by omega) with ⟨hxM, hyM | hyM⟩ | hyIcc
  · left; exact ⟨by omega, Or.inl (by omega)⟩
  · left; exact ⟨by omega, Or.inr (by omega)⟩
  · right; simp only [Set.mem_Icc] at hyIcc ⊢; omega

/-- Boundary proximity along the bottom edge $y \le -M + 2s$ of $\mathcal{T}_2$. -/
theorem tiling2Centers_near_bottom {s : ℕ} (hs : 1 ≤ s) {x y : ℤ}
    (h : (x, y) ∈ tiling2Centers s) (hy : y ≤ -tileM s + 2 * (s : ℤ)) :
    (y = -tileM s ∧ (x = tileM s ∨ x = -tileM s)) ∨
      x ∈ Set.Icc (-tileM s + tileStep s) (-tileStep s) := by
  have hrot : (-y, x) ∈ tiling2Centers s := mem_tiling2Centers_rot90.mpr h
  rcases tiling2Centers_near_right hs hrot (by omega) with ⟨hyM, hxM | hxM⟩ | hxIcc
  · left; exact ⟨by omega, Or.inl hxM⟩
  · left; exact ⟨by omega, Or.inr hxM⟩
  · right; exact hxIcc

end Tiling2D

end Papers.arxiv_2603_04693
