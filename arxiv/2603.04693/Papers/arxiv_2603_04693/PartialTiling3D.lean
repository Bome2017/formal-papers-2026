module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Su Gao, Steve Jackson, "On regulated
   partitions", arXiv:2603.04693 (arXiv:2603.04693v1), https://arxiv.org/abs/2603.04693v1. Original
   paper copyright (c) 2026 Su Gao, Steve Jackson, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of CC BY
   4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Grid.IntRect
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2603_04693.PartialTilingGrid

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# 3D Partial Tiling $\mathcal{T}_3$ and Cube-Face Roll-Down Construction

This module formalizes the 3D "roll-down" cube-face partial tiling $\mathcal{T}_3$ of the six
faces of $[-m(2s+1)^3, m(2s+1)^3]^3 \cap \mathbb{Z}^3$ by $(2s+1)$-cubes, proving boundary
containment, pairwise $\ell_\infty$-separation and cube disjointness, disjointness from an
interior cube $[-t, t]^3$, and the segment-covering property for axis-parallel segments of length
at least $4(2s+1)^3$.

## Main declarations

- `Papers.arxiv_2603_04693.faceCenters3D`, `Papers.arxiv_2603_04693.faceCenters3D_def`,
  `Papers.arxiv_2603_04693.mem_faceCenters3D`: the cube-face center set obtained by placing
  `Papers.arxiv_2603_04693.tiled2Centers` on all six faces of $[-L, L]^3$.
- `Papers.arxiv_2603_04693.faceCenters3D_bounds`, `Papers.arxiv_2603_04693.faceCenters3D_sep`:
  boundary containment and coordinatewise separation strictly greater than $2s$.
- `Papers.arxiv_2603_04693.disjoint_ofLInfBall_faceCenters3D`,
  `Papers.arxiv_2603_04693.disjoint_center_ball_faceCenters3D`,
  `Papers.arxiv_2603_04693.exists_faceCenter3D_on_segment`: pairwise disjointness of distinct
  $(2s+1)$-cube tiles, disjointness from an interior cube $[-t, t]^3$, and the segment-covering
  property for axis-parallel segments of length at least $4(2s+1)^3$.

## Source correspondence

- `RegulatedPartitions20260304.tex` (`arXiv:2603.04693v1`):
  - Section 8.2 (3D partial tiling $\mathcal{T}_3$, property (e),
    Cases 1–2): `Papers.arxiv_2603_04693.faceCenters3D`,
    `Papers.arxiv_2603_04693.faceCenters3D_bounds`,
    `Papers.arxiv_2603_04693.faceCenters3D_sep`,
    `Papers.arxiv_2603_04693.disjoint_ofLInfBall_faceCenters3D`,
    `Papers.arxiv_2603_04693.disjoint_center_ball_faceCenters3D`,
    `Papers.arxiv_2603_04693.exists_faceCenter3D_on_segment`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_04693

section CubeFace3D

/-- The 3D "roll-down" cube-face partial tiling center set on the six faces of $[-L, L]^3$
($L = m(2s + 1)^3$), obtained by placing `tiled2Centers s m` cyclically on the positive faces
and with swapped orientation on the negative faces. -/
def faceCenters3D (s m : ℕ) : Finset (Fin 3 → ℤ) :=
  (tiled2Centers s m).image (fun p ↦ ![p.1, p.2, tiledHalfLen s m]) ∪
    (tiled2Centers s m).image (fun p ↦ ![tiledHalfLen s m, p.1, p.2]) ∪
    (tiled2Centers s m).image (fun p ↦ ![p.2, tiledHalfLen s m, p.1]) ∪
    (tiled2Centers s m).image (fun p ↦ ![p.2, p.1, -tiledHalfLen s m]) ∪
    (tiled2Centers s m).image (fun p ↦ ![-tiledHalfLen s m, p.2, p.1]) ∪
    (tiled2Centers s m).image (fun p ↦ ![p.1, -tiledHalfLen s m, p.2])

/-- Definitional unfolding of `Papers.arxiv_2603_04693.faceCenters3D`. -/
lemma faceCenters3D_def (s m : ℕ) :
    faceCenters3D s m =
      (tiled2Centers s m).image (fun p ↦ ![p.1, p.2, tiledHalfLen s m]) ∪
        (tiled2Centers s m).image (fun p ↦ ![tiledHalfLen s m, p.1, p.2]) ∪
        (tiled2Centers s m).image (fun p ↦ ![p.2, tiledHalfLen s m, p.1]) ∪
        (tiled2Centers s m).image (fun p ↦ ![p.2, p.1, -tiledHalfLen s m]) ∪
        (tiled2Centers s m).image (fun p ↦ ![-tiledHalfLen s m, p.2, p.1]) ∪
        (tiled2Centers s m).image (fun p ↦ ![p.1, -tiledHalfLen s m, p.2]) := by rfl

/-- Explicit six-face characterization of membership in
`Papers.arxiv_2603_04693.faceCenters3D`. -/
lemma mem_faceCenters3D {s m : ℕ} {v : Fin 3 → ℤ} :
    v ∈ faceCenters3D s m ↔
      (v 2 = tiledHalfLen s m ∧ (v 0, v 1) ∈ tiled2Centers s m) ∨
      (v 0 = tiledHalfLen s m ∧ (v 1, v 2) ∈ tiled2Centers s m) ∨
      (v 1 = tiledHalfLen s m ∧ (v 2, v 0) ∈ tiled2Centers s m) ∨
      (v 2 = -tiledHalfLen s m ∧ (v 1, v 0) ∈ tiled2Centers s m) ∨
      (v 0 = -tiledHalfLen s m ∧ (v 2, v 1) ∈ tiled2Centers s m) ∨
      (v 1 = -tiledHalfLen s m ∧ (v 0, v 2) ∈ tiled2Centers s m) := by
  have hvec : ∀ (a b c : ℤ), (![a, b, c] : Fin 3 → ℤ) = v ↔ v 0 = a ∧ v 1 = b ∧ v 2 = c := by
    intro a b c
    constructor
    · intro h; subst h; simp
    · rintro ⟨h0, h1, h2⟩; ext i; fin_cases i <;> simp [h0, h1, h2]
  simp only [faceCenters3D_def, Finset.mem_union, Finset.mem_image, Prod.exists, hvec]
  constructor
  · rintro (((((⟨a, b, h, rfl, rfl, h2⟩ | ⟨a, b, h, h0, rfl, rfl⟩) |
      ⟨a, b, h, rfl, h1, rfl⟩) | ⟨a, b, h, rfl, rfl, h2⟩) |
      ⟨a, b, h, h0, rfl, rfl⟩) | ⟨a, b, h, rfl, h1, rfl⟩)
    · exact Or.inl ⟨h2, h⟩
    · exact Or.inr (Or.inl ⟨h0, h⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h0, h⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h⟩))))
  · rintro (⟨h2, h⟩ | ⟨h0, h⟩ | ⟨h1, h⟩ | ⟨h2, h⟩ | ⟨h0, h⟩ | ⟨h1, h⟩)
    · left; left; left; left; left; exact ⟨v 0, v 1, h, rfl, rfl, h2⟩
    · left; left; left; left; right; exact ⟨v 1, v 2, h, h0, rfl, rfl⟩
    · left; left; left; right; exact ⟨v 2, v 0, h, rfl, h1, rfl⟩
    · left; left; right; exact ⟨v 1, v 0, h, rfl, rfl, h2⟩
    · left; right; exact ⟨v 2, v 1, h, h0, rfl, rfl⟩
    · right; exact ⟨v 0, v 2, h, rfl, h1, rfl⟩

/-- Every center point of `faceCenters3D s m` lies on the boundary of $[-L, L]^3$: every
coordinate is in $[-L, L]$ and at least one coordinate has absolute value $L$. -/
theorem faceCenters3D_bounds {s m : ℕ} {v : Fin 3 → ℤ} (h : v ∈ faceCenters3D s m) :
    (∀ i : Fin 3, -tiledHalfLen s m ≤ v i ∧ v i ≤ tiledHalfLen s m) ∧
      ∃ i : Fin 3, |v i| = tiledHalfLen s m := by
  have hL0 : 0 ≤ tiledHalfLen s m := by
    rw [tiledHalfLen_def]; exact mul_nonneg (Int.natCast_nonneg m) (le_of_lt (tileM_pos s))
  rw [mem_faceCenters3D] at h
  rcases h with ⟨h2, ht⟩ | ⟨h0, ht⟩ | ⟨h1, ht⟩ | ⟨h2, ht⟩ | ⟨h0, ht⟩ | ⟨h1, ht⟩ <;>
  · obtain ⟨ha1, ha2, hb1, hb2⟩ := tiled2Centers_bounds ht
    refine ⟨fun i ↦ by fin_cases i <;> simp <;> omega, ?_⟩
    first
    | exact ⟨2, by rw [h2, abs_of_nonneg hL0]⟩
    | exact ⟨0, by rw [h0, abs_of_nonneg hL0]⟩
    | exact ⟨1, by rw [h1, abs_of_nonneg hL0]⟩
    | exact ⟨2, by rw [h2, abs_neg, abs_of_nonneg hL0]⟩
    | exact ⟨0, by rw [h0, abs_neg, abs_of_nonneg hL0]⟩
    | exact ⟨1, by rw [h1, abs_neg, abs_of_nonneg hL0]⟩

private def cyc3 (v : Fin 3 → ℤ) : Fin 3 → ℤ := ![v 1, v 2, v 0]

private def flip3 (v : Fin 3 → ℤ) : Fin 3 → ℤ := ![-v 1, -v 0, -v 2]

private lemma mem_faceCenters3D_cyc3 {s m : ℕ} {v : Fin 3 → ℤ} :
    cyc3 v ∈ faceCenters3D s m ↔ v ∈ faceCenters3D s m := by
  have h0 : cyc3 v 0 = v 1 := rfl
  have h1 : cyc3 v 1 = v 2 := rfl
  have h2 : cyc3 v 2 = v 0 := rfl
  rw [mem_faceCenters3D, mem_faceCenters3D, h0, h1, h2]
  constructor
  · rintro (h | h | h | h | h | h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · rintro (h | h | h | h | h | h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))

private lemma mem_faceCenters3D_flip3 {s m : ℕ} {v : Fin 3 → ℤ} :
    flip3 v ∈ faceCenters3D s m ↔ v ∈ faceCenters3D s m := by
  have h0 : flip3 v 0 = -v 1 := rfl
  have h1 : flip3 v 1 = -v 0 := rfl
  have h2 : flip3 v 2 = -v 2 := rfl
  rw [mem_faceCenters3D, mem_faceCenters3D, h0, h1, h2]
  simp only [mem_tiled2Centers_neg, neg_eq_iff_eq_neg, neg_neg]
  constructor
  · rintro (h | h | h | h | h | h)
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inl h)
  · rintro (h | h | h | h | h | h)
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inl h)

private lemma sep3_cyc3 {s : ℕ} {v₁ v₂ : Fin 3 → ℤ}
    (h : ∃ i : Fin 3, 2 * (s : ℤ) < |cyc3 v₁ i - cyc3 v₂ i|) :
    ∃ i : Fin 3, 2 * (s : ℤ) < |v₁ i - v₂ i| := by
  obtain ⟨i, hi⟩ := h
  fin_cases i
  · exact ⟨1, hi⟩
  · exact ⟨2, hi⟩
  · exact ⟨0, hi⟩

private lemma sep3_flip3 {s : ℕ} {v₁ v₂ : Fin 3 → ℤ}
    (h : ∃ i : Fin 3, 2 * (s : ℤ) < |flip3 v₁ i - flip3 v₂ i|) :
    ∃ i : Fin 3, 2 * (s : ℤ) < |v₁ i - v₂ i| := by
  obtain ⟨i, hi⟩ := h
  fin_cases i
  · change 2 * (s : ℤ) < |-v₁ 1 - -v₂ 1| at hi
    exact ⟨1, by rwa [show -v₁ 1 - -v₂ 1 = -(v₁ 1 - v₂ 1) by ring, abs_neg] at hi⟩
  · change 2 * (s : ℤ) < |-v₁ 0 - -v₂ 0| at hi
    exact ⟨0, by rwa [show -v₁ 0 - -v₂ 0 = -(v₁ 0 - v₂ 0) by ring, abs_neg] at hi⟩
  · change 2 * (s : ℤ) < |-v₁ 2 - -v₂ 2| at hi
    exact ⟨2, by rwa [show -v₁ 2 - -v₂ 2 = -(v₁ 2 - v₂ 2) by ring, abs_neg] at hi⟩

private lemma sep3_zPos_xPos {s m : ℕ} (hs : 1 ≤ s) {v₁ v₂ : Fin 3 → ℤ}
    (hz₁ : v₁ 2 = tiledHalfLen s m) (ht₁ : (v₁ 0, v₁ 1) ∈ tiled2Centers s m)
    (hx₂ : v₂ 0 = tiledHalfLen s m) (ht₂ : (v₂ 1, v₂ 2) ∈ tiled2Centers s m)
    (hne : v₁ ≠ v₂) :
    ∃ i : Fin 3, 2 * (s : ℤ) < |v₁ i - v₂ i| := by
  obtain ⟨_, hx₁_le, _, _⟩ := tiled2Centers_bounds ht₁
  obtain ⟨_, _, _, hz₂_le⟩ := tiled2Centers_bounds ht₂
  by_cases h0 : 2 * (s : ℤ) < |v₁ 0 - v₂ 0|
  · exact ⟨0, h0⟩
  by_cases h2 : 2 * (s : ℤ) < |v₁ 2 - v₂ 2|
  · exact ⟨2, h2⟩
  refine ⟨1, ?_⟩
  have hx₁_near : tiledHalfLen s m - 2 * (s : ℤ) ≤ v₁ 0 := by
    rw [hx₂, abs_of_nonpos (by omega)] at h0; omega
  have hz₂_near : tiledHalfLen s m - 2 * (s : ℤ) ≤ v₂ 2 := by
    rw [hz₁, abs_of_nonneg (by omega)] at h2; omega
  rcases tiled2Centers_near_right hs ht₁ hx₁_near with ⟨hx₁L, hn1⟩ | hb1 <;>
    rcases tiled2Centers_near_top hs ht₂ hz₂_near with ⟨hz₂L, hn2⟩ | hb2
  · have hyne : v₁ 1 ≠ v₂ 1 := by
      intro hyeq; apply hne; ext i; fin_cases i <;> simp [hx₁L, hx₂, hyeq, hz₁, hz₂L]
    exact sep_isGridNode hn1 hn2 hyne
  · rw [abs_sub_comm]; exact sep_inPosBand_isGridNode hb2 hn1
  · exact sep_inNegBand_isGridNode hb1 hn2
  · exact sep_inNegBand_inPosBand hb1 hb2

private lemma sep3_zPos_xNeg {s m : ℕ} (hs : 1 ≤ s) {v₁ v₂ : Fin 3 → ℤ}
    (hz₁ : v₁ 2 = tiledHalfLen s m) (ht₁ : (v₁ 0, v₁ 1) ∈ tiled2Centers s m)
    (hx₂ : v₂ 0 = -tiledHalfLen s m) (ht₂ : (v₂ 2, v₂ 1) ∈ tiled2Centers s m)
    (hne : v₁ ≠ v₂) :
    ∃ i : Fin 3, 2 * (s : ℤ) < |v₁ i - v₂ i| := by
  obtain ⟨hx₁_ge, _, _, _⟩ := tiled2Centers_bounds ht₁
  obtain ⟨_, hz₂_le, _, _⟩ := tiled2Centers_bounds ht₂
  by_cases h0 : 2 * (s : ℤ) < |v₁ 0 - v₂ 0|
  · exact ⟨0, h0⟩
  by_cases h2 : 2 * (s : ℤ) < |v₁ 2 - v₂ 2|
  · exact ⟨2, h2⟩
  refine ⟨1, ?_⟩
  have hx₁_near : v₁ 0 ≤ -tiledHalfLen s m + 2 * (s : ℤ) := by
    rw [hx₂, abs_of_nonneg (by omega)] at h0; omega
  have hz₂_near : tiledHalfLen s m - 2 * (s : ℤ) ≤ v₂ 2 := by
    rw [hz₁, abs_of_nonneg (by omega)] at h2; omega
  rcases tiled2Centers_near_left hs ht₁ hx₁_near with ⟨hx₁L, hn1⟩ | hb1 <;>
    rcases tiled2Centers_near_right hs ht₂ hz₂_near with ⟨hz₂L, hn2⟩ | hb2
  · have hyne : v₁ 1 ≠ v₂ 1 := by
      intro hyeq; apply hne; ext i; fin_cases i <;> simp [hx₁L, hx₂, hyeq, hz₁, hz₂L]
    exact sep_isGridNode hn1 hn2 hyne
  · rw [abs_sub_comm]; exact sep_inNegBand_isGridNode hb2 hn1
  · exact sep_inPosBand_isGridNode hb1 hn2
  · rw [abs_sub_comm]; exact sep_inNegBand_inPosBand hb2 hb1

private lemma sep3_zPos_any {s m : ℕ} (hs : 1 ≤ s) (hm : 1 ≤ m) {v₁ v₂ : Fin 3 → ℤ}
    (hz₁ : v₁ 2 = tiledHalfLen s m) (ht₁ : (v₁ 0, v₁ 1) ∈ tiled2Centers s m)
    (h2 : v₂ ∈ faceCenters3D s m) (hne : v₁ ≠ v₂) :
    ∃ i : Fin 3, 2 * (s : ℤ) < |v₁ i - v₂ i| := by
  have hL_big : 2 * (s : ℤ) < 2 * tiledHalfLen s m := by
    have hM := two_mul_tileStep_lt_tileM hs
    rw [tileStep_def] at hM; rw [tiledHalfLen_def]
    have hm1 : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
    nlinarith
  rw [mem_faceCenters3D] at h2
  rcases h2 with ⟨hz₂, ht₂⟩ | ⟨hx₂, ht₂⟩ | ⟨hy₂, ht₂⟩ | ⟨hz₂, ht₂⟩ | ⟨hx₂, ht₂⟩ | ⟨hy₂, ht₂⟩
  · have hne2 : (v₁ 0, v₁ 1) ≠ (v₂ 0, v₂ 1) := by
      intro heq; apply hne; simp only [Prod.mk.injEq] at heq
      ext i; fin_cases i <;> simp [heq.1, heq.2, hz₁, hz₂]
    rcases tiled2Centers_sep hs ht₁ ht₂ hne2 with hx | hy
    · exact ⟨0, hx⟩
    · exact ⟨1, hy⟩
  · exact sep3_zPos_xPos hs hz₁ ht₁ hx₂ ht₂ hne
  · have h1' : cyc3 (cyc3 v₁) 0 = tiledHalfLen s m ∧
        (cyc3 (cyc3 v₁) 1, cyc3 (cyc3 v₁) 2) ∈ tiled2Centers s m := ⟨hz₁, ht₁⟩
    have h2' : cyc3 (cyc3 v₂) 2 = tiledHalfLen s m ∧
        (cyc3 (cyc3 v₂) 0, cyc3 (cyc3 v₂) 1) ∈ tiled2Centers s m := ⟨hy₂, ht₂⟩
    have hne' : cyc3 (cyc3 v₂) ≠ cyc3 (cyc3 v₁) := by
      intro heq; apply hne; ext i; fin_cases i
      · exact (congr_fun heq 1).symm
      · exact (congr_fun heq 2).symm
      · exact (congr_fun heq 0).symm
    obtain ⟨i, hi⟩ := sep3_zPos_xPos hs h2'.1 h2'.2 h1'.1 h1'.2 hne'
    exact sep3_cyc3 (sep3_cyc3 ⟨i, by rwa [abs_sub_comm]⟩)
  · refine ⟨2, ?_⟩
    rw [hz₁, hz₂, show tiledHalfLen s m - -tiledHalfLen s m = 2 * tiledHalfLen s m by ring,
      abs_of_pos (by linarith)]
    exact hL_big
  · exact sep3_zPos_xNeg hs hz₁ ht₁ hx₂ ht₂ hne
  · by_cases h1 : 2 * (s : ℤ) < |v₁ 1 - v₂ 1|
    · exact ⟨1, h1⟩
    by_cases h2 : 2 * (s : ℤ) < |v₁ 2 - v₂ 2|
    · exact ⟨2, h2⟩
    refine ⟨0, ?_⟩
    obtain ⟨_, _, hy₁_ge, _⟩ := tiled2Centers_bounds ht₁
    obtain ⟨_, _, _, hz₂_le⟩ := tiled2Centers_bounds ht₂
    have hy₁_near : v₁ 1 ≤ -tiledHalfLen s m + 2 * (s : ℤ) := by
      rw [hy₂, abs_of_nonneg (by omega)] at h1; omega
    have hz₂_near : tiledHalfLen s m - 2 * (s : ℤ) ≤ v₂ 2 := by
      rw [hz₁, abs_of_nonneg (by omega)] at h2; omega
    rcases tiled2Centers_near_bottom hs ht₁ hy₁_near with ⟨hy₁L, hn1⟩ | hb1 <;>
      rcases tiled2Centers_near_top hs ht₂ hz₂_near with ⟨hz₂L, hn2⟩ | hb2
    · have hxne : v₁ 0 ≠ v₂ 0 := by
        intro hxeq; apply hne; ext i; fin_cases i <;> simp [hxeq, hy₁L, hy₂, hz₁, hz₂L]
      exact sep_isGridNode hn1 hn2 hxne
    · rw [abs_sub_comm]; exact sep_inPosBand_isGridNode hb2 hn1
    · exact sep_inNegBand_isGridNode hb1 hn2
    · exact sep_inNegBand_inPosBand hb1 hb2

/-- Coordinate separation for distinct center points of `faceCenters3D s m`: any two distinct
centers differ by strictly more than $2s$ in at least one coordinate. -/
theorem faceCenters3D_sep {s m : ℕ} (hs : 1 ≤ s) (hm : 1 ≤ m) {c₁ c₂ : Fin 3 → ℤ}
    (h1 : c₁ ∈ faceCenters3D s m) (h2 : c₂ ∈ faceCenters3D s m) (hne : c₁ ≠ c₂) :
    ∃ i : Fin 3, 2 * (s : ℤ) < |c₁ i - c₂ i| := by
  have h1' := mem_faceCenters3D.mp h1
  rcases h1' with ⟨hz, ht⟩ | ⟨hx, ht⟩ | ⟨hy, ht⟩ | ⟨hz, ht⟩ | ⟨hx, ht⟩ | ⟨hy, ht⟩
  · exact sep3_zPos_any hs hm hz ht h2 hne
  · refine sep3_cyc3 (sep3_zPos_any hs hm hx ht (mem_faceCenters3D_cyc3.mpr h2) ?_)
    intro heq; apply hne; ext i; fin_cases i
    · exact congr_fun heq 2
    · exact congr_fun heq 0
    · exact congr_fun heq 1
  · refine sep3_cyc3 (sep3_cyc3 (sep3_zPos_any hs hm hy ht
      (mem_faceCenters3D_cyc3.mpr (mem_faceCenters3D_cyc3.mpr h2)) ?_))
    intro heq; apply hne; ext i; fin_cases i
    · exact congr_fun heq 1
    · exact congr_fun heq 2
    · exact congr_fun heq 0
  · refine sep3_flip3 (sep3_zPos_any hs hm
      (show flip3 c₁ 2 = tiledHalfLen s m by change -c₁ 2 = _; omega)
      (show (flip3 c₁ 0, flip3 c₁ 1) ∈ tiled2Centers s m from mem_tiled2Centers_neg.mpr ht)
      (mem_faceCenters3D_flip3.mpr h2) ?_)
    intro heq; apply hne; ext i; fin_cases i
    · have h := congr_fun heq 1; change -c₁ 0 = -c₂ 0 at h; exact neg_inj.mp h
    · have h := congr_fun heq 0; change -c₁ 1 = -c₂ 1 at h; exact neg_inj.mp h
    · have h := congr_fun heq 2; change -c₁ 2 = -c₂ 2 at h; exact neg_inj.mp h
  · refine sep3_cyc3 (sep3_flip3 (sep3_zPos_any hs hm
      (show flip3 (cyc3 c₁) 2 = tiledHalfLen s m by change -c₁ 0 = _; omega)
      (show (flip3 (cyc3 c₁) 0, flip3 (cyc3 c₁) 1) ∈ tiled2Centers s m from
        mem_tiled2Centers_neg.mpr ht)
      (mem_faceCenters3D_flip3.mpr (mem_faceCenters3D_cyc3.mpr h2)) ?_))
    intro heq; apply hne; ext i; fin_cases i
    · have h := congr_fun heq 2; change -c₁ 0 = -c₂ 0 at h; exact neg_inj.mp h
    · have h := congr_fun heq 1; change -c₁ 1 = -c₂ 1 at h; exact neg_inj.mp h
    · have h := congr_fun heq 0; change -c₁ 2 = -c₂ 2 at h; exact neg_inj.mp h
  · refine sep3_cyc3 (sep3_cyc3 (sep3_flip3 (sep3_zPos_any hs hm
      (show flip3 (cyc3 (cyc3 c₁)) 2 = tiledHalfLen s m by change -c₁ 1 = _; omega)
      (show (flip3 (cyc3 (cyc3 c₁)) 0, flip3 (cyc3 (cyc3 c₁)) 1) ∈ tiled2Centers s m from
        mem_tiled2Centers_neg.mpr ht)
      (mem_faceCenters3D_flip3.mpr (mem_faceCenters3D_cyc3.mpr
        (mem_faceCenters3D_cyc3.mpr h2))) ?_)))
    intro heq; apply hne; ext i; fin_cases i
    · have h := congr_fun heq 0; change -c₁ 0 = -c₂ 0 at h; exact neg_inj.mp h
    · have h := congr_fun heq 2; change -c₁ 1 = -c₂ 1 at h; exact neg_inj.mp h
    · have h := congr_fun heq 1; change -c₁ 2 = -c₂ 2 at h; exact neg_inj.mp h

/-- Property (e) of $\mathcal{T}_3$: distinct $(2s + 1)$-cube tiles placed at the centers of
`faceCenters3D s m` are pairwise disjoint. -/
theorem disjoint_ofLInfBall_faceCenters3D {s m : ℕ} (hs : 1 ≤ s) (hm : 1 ≤ m)
    {c₁ c₂ : Fin 3 → ℤ} (h1 : c₁ ∈ faceCenters3D s m) (h2 : c₂ ∈ faceCenters3D s m)
    (hne : c₁ ≠ c₂) :
    Disjoint (Combinatorics.Grid.GenIntRect.ofLInfBall c₁ s).toFinset
      (Combinatorics.Grid.GenIntRect.ofLInfBall c₂ s).toFinset := by
  obtain ⟨i, hi⟩ := faceCenters3D_sep hs hm h1 h2 hne
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rw [Combinatorics.Grid.GenIntRect.mem_toFinset] at hx₁ hx₂
  have h1i := hx₁ i
  have h2i := hx₂ i
  simp only [Combinatorics.Grid.GenIntRect.ofLInfBall_lower,
    Combinatorics.Grid.GenIntRect.ofLInfBall_upper] at h1i h2i
  rcases le_or_gt (c₁ i) (c₂ i) with hle | hgt
  · rw [abs_of_nonpos (by omega)] at hi; omega
  · rw [abs_of_pos (by omega)] at hi; omega

/-- Every tile in `faceCenters3D s m` is disjoint from the central cube $[-t, t]^3$ whenever
$t + 2s < m \cdot (2s + 1)^3$. -/
theorem disjoint_center_ball_faceCenters3D {s m t : ℕ}
    (ht : (t : ℤ) + 2 * (s : ℤ) < (m : ℤ) * tileM s)
    {c : Fin 3 → ℤ} (hc : c ∈ faceCenters3D s m) :
    Disjoint (Combinatorics.Grid.GenIntRect.ofLInfBall (0 : Fin 3 → ℤ) t).toFinset
      (Combinatorics.Grid.GenIntRect.ofLInfBall c s).toFinset := by
  obtain ⟨_, i, hi⟩ := faceCenters3D_bounds hc
  rw [tiledHalfLen_def] at hi
  rw [Finset.disjoint_left]
  intro x hx₀ hxc
  rw [Combinatorics.Grid.GenIntRect.mem_toFinset] at hx₀ hxc
  have h0i := hx₀ i
  have hci := hxc i
  simp only [Combinatorics.Grid.GenIntRect.ofLInfBall_lower,
    Combinatorics.Grid.GenIntRect.ofLInfBall_upper, Pi.zero_apply, zero_sub, zero_add] at h0i hci
  rcases le_or_gt 0 (c i) with hnn | hneg
  · rw [abs_of_nonneg hnn] at hi; omega
  · rw [abs_of_neg hneg] at hi; omega

/-- Segment-covering lemma for `faceCenters3D s m`: any axis-parallel segment of length at least
$D = 4(2s + 1)^3$ on any face of $[-L, L]^3$ contains the entire $(2s + 1)$-point tile segment
$[c_{i_{\mathrm{par}}} - s, c_{i_{\mathrm{par}}} + s]$ for some center $c$ in
`faceCenters3D s m` on that face and line. -/
theorem exists_faceCenter3D_on_segment {s m : ℕ} (hs : 1 ≤ s) (hm : 1 ≤ m)
    (i_face : Fin 3) (b_sign : Bool) (i_par i_orth : Fin 3)
    (hpar : i_par ≠ i_face) (horth : i_orth ≠ i_face) (hpar_orth : i_orth ≠ i_par)
    {z₀ a b : ℤ}
    (hz₀ : z₀ ∈ Set.Icc (-tiledHalfLen s m) (tiledHalfLen s m))
    (ha : a ∈ Set.Icc (-tiledHalfLen s m) (tiledHalfLen s m))
    (hb : b ∈ Set.Icc (-tiledHalfLen s m) (tiledHalfLen s m))
    (hlen : tileD s ≤ b - a) :
    ∃ c ∈ faceCenters3D s m,
      c i_face = (if b_sign then tiledHalfLen s m else -tiledHalfLen s m) ∧
      c i_orth = z₀ ∧
      a ≤ c i_par - (s : ℤ) ∧
      c i_par + (s : ℤ) ≤ b := by
  obtain ⟨⟨y_val, hy_mem, hy_lo, hy_hi⟩, ⟨x_val, hx_mem, hx_lo, hx_hi⟩⟩ :=
    exists_tiled2Centers_in_segment hs hm hz₀ ha hb hlen
  let L := tiledHalfLen s m
  fin_cases i_face
  · cases b_sign <;> fin_cases i_par <;> fin_cases i_orth
    all_goals try exact absurd rfl hpar
    all_goals try exact absurd rfl horth
    all_goals try exact absurd rfl hpar_orth
    · refine ⟨![-L, y_val, z₀], mem_faceCenters3D.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨rfl, hy_mem⟩))))), rfl, rfl, by change a ≤ y_val - _; omega,
        by change y_val + _ ≤ b; omega⟩
    · refine ⟨![-L, z₀, x_val], mem_faceCenters3D.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨rfl, hx_mem⟩))))), rfl, rfl, by change a ≤ x_val - _; omega,
        by change x_val + _ ≤ b; omega⟩
    · refine ⟨![L, x_val, z₀], mem_faceCenters3D.mpr (Or.inr (Or.inl ⟨rfl, hx_mem⟩)),
        rfl, rfl, by change a ≤ x_val - _; omega, by change x_val + _ ≤ b; omega⟩
    · refine ⟨![L, z₀, y_val], mem_faceCenters3D.mpr (Or.inr (Or.inl ⟨rfl, hy_mem⟩)),
        rfl, rfl, by change a ≤ y_val - _; omega, by change y_val + _ ≤ b; omega⟩
  · cases b_sign <;> fin_cases i_par <;> fin_cases i_orth
    all_goals try exact absurd rfl hpar
    all_goals try exact absurd rfl horth
    all_goals try exact absurd rfl hpar_orth
    · refine ⟨![x_val, -L, z₀], mem_faceCenters3D.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨rfl, hx_mem⟩))))), rfl, rfl, by change a ≤ x_val - _; omega,
        by change x_val + _ ≤ b; omega⟩
    · refine ⟨![z₀, -L, y_val], mem_faceCenters3D.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨rfl, hy_mem⟩))))), rfl, rfl, by change a ≤ y_val - _; omega,
        by change y_val + _ ≤ b; omega⟩
    · refine ⟨![y_val, L, z₀], mem_faceCenters3D.mpr (Or.inr (Or.inr (Or.inl ⟨rfl, hy_mem⟩))),
        rfl, rfl, by change a ≤ y_val - _; omega, by change y_val + _ ≤ b; omega⟩
    · refine ⟨![z₀, L, x_val], mem_faceCenters3D.mpr (Or.inr (Or.inr (Or.inl ⟨rfl, hx_mem⟩))),
        rfl, rfl, by change a ≤ x_val - _; omega, by change x_val + _ ≤ b; omega⟩
  · cases b_sign <;> fin_cases i_par <;> fin_cases i_orth
    all_goals try exact absurd rfl hpar
    all_goals try exact absurd rfl horth
    all_goals try exact absurd rfl hpar_orth
    · refine ⟨![y_val, z₀, -L], mem_faceCenters3D.mpr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨rfl, hy_mem⟩)))), rfl, rfl, by change a ≤ y_val - _; omega,
        by change y_val + _ ≤ b; omega⟩
    · refine ⟨![z₀, x_val, -L], mem_faceCenters3D.mpr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨rfl, hx_mem⟩)))), rfl, rfl, by change a ≤ x_val - _; omega,
        by change x_val + _ ≤ b; omega⟩
    · refine ⟨![x_val, z₀, L], mem_faceCenters3D.mpr (Or.inl ⟨rfl, hx_mem⟩),
        rfl, rfl, by change a ≤ x_val - _; omega, by change x_val + _ ≤ b; omega⟩
    · refine ⟨![z₀, y_val, L], mem_faceCenters3D.mpr (Or.inl ⟨rfl, hy_mem⟩),
        rfl, rfl, by change a ≤ y_val - _; omega, by change y_val + _ ≤ b; omega⟩

end CubeFace3D

end Papers.arxiv_2603_04693
