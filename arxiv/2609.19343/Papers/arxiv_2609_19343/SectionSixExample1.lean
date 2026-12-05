module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanmaya Karmarkar, Yves Lucet,
   "Computing the convex envelope of bivariate piecewise linear-quadratic functions in linear
   time", arXiv:2609.19343 (v1), https://arxiv.org/abs/2609.19343. Original paper copyright
   (c) 2026 Tanmaya Karmarkar, Yves Lucet, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_19343.BiconjugateExpressions
public import Papers.arxiv_2609_19343.EdgeSubdifferentials
public import Papers.arxiv_2609_19343.ExamplesAndCounterexamples
public import Papers.arxiv_2609_19343.TriangleConjugates

import Mathlib.Analysis.Convex.Join

/-!
# Section 6 Example 1: Seven-Piece Conjugate, Table 5 Pieces, and Biconjugate

Formalizes Example 1 (`\label{ex1}`, Table 5 `\label{table:Fig3}`, Figures `\label{fig:exp}` and
`\label{fig:biconjugate}`, lines 665–741) of Tanmaya Karmarkar and Yves Lucet, *"Computing the
convex envelope of bivariate piecewise linear-quadratic functions in linear time"*,
`arXiv:2609.19343v1` (`biconjugate.tex`):

- **Seven dual regions covering $\mathbb{R}^2$ (`ex1ConjPiece1`..`ex1ConjPiece7`)**:
  full covering (`ex1ConjPieces_union`), extreme-point verification clarifying the printed
  vertices in Piece 2 (`(1/2, 3/2)` repeated instead of `(1, 2)`, line 671) and Piece 7
  (`(0, 0)` instead of `(1, 2)`, line 682), and exact coincidence with
  `(bilinearProd + charIndicator ex1Trapezoid)^*` on every piece
  (`fenchelConjugate_bilinearProd_ex1Trapezoid_on_pieces`).
- **Piece-by-piece second conjugates (`ex1Table5B1`..`ex1Table5B4`)**:
  exact computation of `(f_i^* + charIndicator P_i)^*(x)` for all seven pieces $i = 1, \dots, 7$
  over `ex1Trapezoid`, recovering Table 5 and showing their pointwise
  supremum equals `ex1BiconjugateFun` (`ex1_piecewise_biconjugate_sup_eq`).

## Main declarations

- `Papers.arxiv_2609_19343.ex1ConjPiece1` .. `Papers.arxiv_2609_19343.ex1ConjPiece7`,
  `Papers.arxiv_2609_19343.ex1ConjPieces_union`,
  `Papers.arxiv_2609_19343.fenchelConjugate_bilinearProd_ex1Trapezoid_eq_max`,
  `Papers.arxiv_2609_19343.fenchelConjugate_bilinearProd_ex1Trapezoid_on_pieces`.
- `Papers.arxiv_2609_19343.ex1ConjPiece2_extreme_vertices`,
  `Papers.arxiv_2609_19343.ex1ConjPiece7_extreme_vertex_not_zero`,
  `Papers.arxiv_2609_19343.ex1Table5B1` .. `Papers.arxiv_2609_19343.ex1Table5B4`,
  `Papers.arxiv_2609_19343.fenchelConjugate_ex1ConjPiece1_eq` ..
  `Papers.arxiv_2609_19343.fenchelConjugate_ex1ConjPiece7_eq`,
  `Papers.arxiv_2609_19343.ex1_piecewise_biconjugate_sup_eq`.

## Source correspondence

Anchored to Section 6 Example 1 (`\label{ex1}`, lines 665–741) of `biconjugate.tex`
(`arXiv:2609.19343v1`).

## Formalization Notes

- In Example 1 (line 671 of `arXiv:2609.19343v1`), Piece 2 lists the vertex `(1/2, 3/2)` twice;
  its two extreme points are `(1/2, 3/2)` and `(1, 2)` (`ex1ConjPiece2_extreme_vertices`).
- In Example 1 (line 682 of `arXiv:2609.19343v1`), Piece 7 lists the vertex `(0, 0)`, which does
  not belong to $\{s \mid 1 - s_0 \le 0 \land 2 - s_1 \le 0\}$; its unique extreme point is
  `(1, 2)` (`ex1ConjPiece7_extreme_vertex_not_zero`).
-/

public section

namespace Papers.arxiv_2609_19343

open Set VariationalAnalysis

/-! ### 1. Seven Conjugate Pieces of Example 1 (`\label{ex1}`, lines 669–682) -/

/-- Dual Piece 1 of Example 1 (line 669): $\{s \mid -s_0 - s_1 \le 0 \land
2 s_0 s_1 - 8 s_0 + s_0^2 + s_1^2 \le 0 \land s_0 + s_1 - 2 \le 0\}$. -/
def ex1ConjPiece1 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {s | -s 0 - s 1 ≤ 0 ∧ 2 * s 0 * s 1 - 8 * s 0 + s 0 ^ 2 + s 1 ^ 2 ≤ 0 ∧ s 0 + s 1 - 2 ≤ 0}

theorem ex1ConjPiece1_def : ex1ConjPiece1 =
    {s : EuclideanSpace ℝ (Fin 2) |
      -s 0 - s 1 ≤ 0 ∧ 2 * s 0 * s 1 - 8 * s 0 + s 0 ^ 2 + s 1 ^ 2 ≤ 0 ∧ s 0 + s 1 - 2 ≤ 0} :=
  (rfl)

@[simp, grind =] theorem mem_ex1ConjPiece1_iff {s : EuclideanSpace ℝ (Fin 2)} :
    s ∈ ex1ConjPiece1 ↔
      -s 0 - s 1 ≤ 0 ∧ 2 * s 0 * s 1 - 8 * s 0 + s 0 ^ 2 + s 1 ^ 2 ≤ 0 ∧ s 0 + s 1 - 2 ≤ 0 :=
  Iff.rfl

/-- `ex1ConjPiece1` coincides with `piece1ExampleRegion` from Section 4. -/
theorem ex1ConjPiece1_eq_piece1ExampleRegion : ex1ConjPiece1 = piece1ExampleRegion := by
  ext s; simp only [mem_ex1ConjPiece1_iff, mem_piece1ExampleRegion_iff]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨h1, ?_, ?_⟩ <;> linarith [h2, h3]

/-- Dual Piece 2 of Example 1 (line 671): $\{s \mid s_1 - 2 \le 0 \land s_1 - s_0 - 1 \le 0 \land
2 - s_1 - s_0 \le 0\}$. -/
def ex1ConjPiece2 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {s | s 1 - 2 ≤ 0 ∧ s 1 - s 0 - 1 ≤ 0 ∧ 2 - s 1 - s 0 ≤ 0}

theorem ex1ConjPiece2_def : ex1ConjPiece2 =
    {s : EuclideanSpace ℝ (Fin 2) | s 1 - 2 ≤ 0 ∧ s 1 - s 0 - 1 ≤ 0 ∧ 2 - s 1 - s 0 ≤ 0} := (rfl)

@[simp, grind =] theorem mem_ex1ConjPiece2_iff {s : EuclideanSpace ℝ (Fin 2)} :
    s ∈ ex1ConjPiece2 ↔ s 1 - 2 ≤ 0 ∧ s 1 - s 0 - 1 ≤ 0 ∧ 2 - s 1 - s 0 ≤ 0 := Iff.rfl

/-- Dual Piece 3 of Example 1 (line 673): $\{s \mid -s_0 \le 0 \land s_0 + s_1 \le 0\}$. -/
def ex1ConjPiece3 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {s | -s 0 ≤ 0 ∧ s 0 + s 1 ≤ 0}

theorem ex1ConjPiece3_def :
    ex1ConjPiece3 = {s : EuclideanSpace ℝ (Fin 2) | -s 0 ≤ 0 ∧ s 0 + s 1 ≤ 0} := (rfl)

@[simp, grind =] theorem mem_ex1ConjPiece3_iff {s : EuclideanSpace ℝ (Fin 2)} :
    s ∈ ex1ConjPiece3 ↔ -s 0 ≤ 0 ∧ s 0 + s 1 ≤ 0 := Iff.rfl

/-- Dual Piece 4 of Example 1 (line 675): $\{s \mid s_0 \le 0 \land s_0 + s_1 \le 0\}$. -/
def ex1ConjPiece4 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {s | s 0 ≤ 0 ∧ s 0 + s 1 ≤ 0}

theorem ex1ConjPiece4_def :
    ex1ConjPiece4 = {s : EuclideanSpace ℝ (Fin 2) | s 0 ≤ 0 ∧ s 0 + s 1 ≤ 0} := (rfl)

@[simp, grind =] theorem mem_ex1ConjPiece4_iff {s : EuclideanSpace ℝ (Fin 2)} :
    s ∈ ex1ConjPiece4 ↔ s 0 ≤ 0 ∧ s 0 + s 1 ≤ 0 := Iff.rfl

/-- Dual Piece 5 of Example 1 (line 677): $\{s \mid -s_0 - s_1 \le 0 \land
8 s_0 - 2 s_0 s_1 - s_0^2 - s_1^2 \le 0 \land s_0 + s_1 - 2 \le 0\}$. -/
def ex1ConjPiece5 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {s | -s 0 - s 1 ≤ 0 ∧ 8 * s 0 - 2 * s 0 * s 1 - s 0 ^ 2 - s 1 ^ 2 ≤ 0 ∧ s 0 + s 1 - 2 ≤ 0}

theorem ex1ConjPiece5_def : ex1ConjPiece5 =
    {s : EuclideanSpace ℝ (Fin 2) |
      -s 0 - s 1 ≤ 0 ∧ 8 * s 0 - 2 * s 0 * s 1 - s 0 ^ 2 - s 1 ^ 2 ≤ 0 ∧ s 0 + s 1 - 2 ≤ 0} :=
  (rfl)

@[simp, grind =] theorem mem_ex1ConjPiece5_iff {s : EuclideanSpace ℝ (Fin 2)} :
    s ∈ ex1ConjPiece5 ↔
      -s 0 - s 1 ≤ 0 ∧ 8 * s 0 - 2 * s 0 * s 1 - s 0 ^ 2 - s 1 ^ 2 ≤ 0 ∧ s 0 + s 1 - 2 ≤ 0 :=
  Iff.rfl

/-- `ex1ConjPiece5` coincides with `piece5ExampleRegion` from Section 4. -/
theorem ex1ConjPiece5_eq_piece5ExampleRegion : ex1ConjPiece5 = piece5ExampleRegion := by
  ext s; simp only [mem_ex1ConjPiece5_iff, mem_piece5ExampleRegion_iff]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, h3, h2⟩

/-- Dual Piece 6 of Example 1 (line 679): $\{s \mid s_0 - 1 \le 0 \land s_0 - s_1 + 1 \le 0 \land
2 - s_1 - s_0 \le 0\}$. -/
def ex1ConjPiece6 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {s | s 0 - 1 ≤ 0 ∧ s 0 - s 1 + 1 ≤ 0 ∧ 2 - s 1 - s 0 ≤ 0}

theorem ex1ConjPiece6_def : ex1ConjPiece6 =
    {s : EuclideanSpace ℝ (Fin 2) | s 0 - 1 ≤ 0 ∧ s 0 - s 1 + 1 ≤ 0 ∧ 2 - s 1 - s 0 ≤ 0} := (rfl)

@[simp, grind =] theorem mem_ex1ConjPiece6_iff {s : EuclideanSpace ℝ (Fin 2)} :
    s ∈ ex1ConjPiece6 ↔ s 0 - 1 ≤ 0 ∧ s 0 - s 1 + 1 ≤ 0 ∧ 2 - s 1 - s 0 ≤ 0 := Iff.rfl

/-- Dual Piece 7 of Example 1 (line 682): $\{s \mid 1 - s_0 \le 0 \land 2 - s_1 \le 0\}$. -/
def ex1ConjPiece7 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {s | 1 - s 0 ≤ 0 ∧ 2 - s 1 ≤ 0}

theorem ex1ConjPiece7_def :
    ex1ConjPiece7 = {s : EuclideanSpace ℝ (Fin 2) | 1 - s 0 ≤ 0 ∧ 2 - s 1 ≤ 0} := (rfl)

@[simp, grind =] theorem mem_ex1ConjPiece7_iff {s : EuclideanSpace ℝ (Fin 2)} :
    s ∈ ex1ConjPiece7 ↔ 1 - s 0 ≤ 0 ∧ 2 - s 1 ≤ 0 := Iff.rfl

/-! ### 2. Extreme Points and Full Planar Cover of Example 1 -/

private lemma openSegment_coord_eq {x y z : EuclideanSpace ℝ (Fin 2)} {i : Fin 2} {c : ℝ}
    (hxy : z ∈ openSegment ℝ x y) (hz : z i = c) (hx : x i ≤ c) (hy : y i ≤ c) :
    x i = c ∧ y i = c := by
  rcases hxy with ⟨a, b, ha, hb, hab, hcomb⟩
  have hcoord : a * x i + b * y i = c := by
    have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p i) hcomb
    simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hz] using h1
  have hsum_c : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
  refine ⟨le_antisymm hx ?_, le_antisymm hy ?_⟩
  · by_contra! hlt
    have h1 : a * x i < a * c := mul_lt_mul_of_pos_left hlt ha
    have h2 : b * y i ≤ b * c := mul_le_mul_of_nonneg_left hy hb.le
    linarith
  · by_contra! hlt
    have h1 : a * x i ≤ a * c := mul_le_mul_of_nonneg_left hx ha.le
    have h2 : b * y i < b * c := mul_lt_mul_of_pos_left hlt hb
    linarith

private lemma openSegment_coord_eq_ge {x y z : EuclideanSpace ℝ (Fin 2)} {i : Fin 2} {c : ℝ}
    (hxy : z ∈ openSegment ℝ x y) (hz : z i = c) (hx : c ≤ x i) (hy : c ≤ y i) :
    x i = c ∧ y i = c := by
  rcases hxy with ⟨a, b, ha, hb, hab, hcomb⟩
  have hcoord : a * x i + b * y i = c := by
    have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p i) hcomb
    simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hz] using h1
  have hsum_c : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
  refine ⟨le_antisymm ?_ hx, le_antisymm ?_ hy⟩
  · by_contra! hgt
    have h1 : a * c < a * x i := mul_lt_mul_of_pos_left hgt ha
    have h2 : b * c ≤ b * y i := mul_le_mul_of_nonneg_left hy hb.le
    linarith
  · by_contra! hgt
    have h1 : a * c ≤ a * x i := mul_le_mul_of_nonneg_left hx ha.le
    have h2 : b * c < b * y i := mul_lt_mul_of_pos_left hgt hb
    linarith

private lemma openSegment_vec2_coords {x y : EuclideanSpace ℝ (Fin 2)} {c₀ c₁ : ℝ}
    (hxy : vec2 c₀ c₁ ∈ openSegment ℝ x y) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a + b = 1 ∧ a * x 0 + b * y 0 = c₀ ∧ a * x 1 + b * y 1 = c₁ := by
  rcases hxy with ⟨a, b, ha, hb, hab, hcomb⟩
  have hc0 : a * x 0 + b * y 0 = c₀ := by
    simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
      congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hcomb
  have hc1 : a * x 1 + b * y 1 = c₁ := by
    simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
      congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) hcomb
  exact ⟨a, b, ha, hb, hab, hc0, hc1⟩

/-- Extreme points of `ex1ConjPiece1` are $(0, 0)$ and $(1/2, 3/2)$ (line 669). -/
theorem ex1ConjPiece1_extreme_vertices :
    vec2 0 0 ∈ extremePoints ℝ ex1ConjPiece1 ∧
      vec2 (1 / 2) (3 / 2) ∈ extremePoints ℝ ex1ConjPiece1 := by
  refine ⟨?_, ?_⟩
  · rw [ex1ConjPiece1_eq_piece1ExampleRegion, vec2_zero_zero]
    exact zero_mem_extremePoints_piece1ExampleRegion
  · refine mem_extremePoints_iff_left.mpr ⟨by simp; norm_num, fun x hx y hy hmem ↦ ?_⟩
    rw [mem_ex1ConjPiece1_iff] at hx hy
    obtain ⟨a, b, ha, hb, hab, hc0, hc1⟩ := openSegment_vec2_coords hmem
    have hsum : a * (x 0 + x 1) + b * (y 0 + y 1) = 2 := by linarith
    have hxsum : x 0 + x 1 = 2 := by nlinarith [hx.2.2]
    have hysum : y 0 + y 1 = 2 := by nlinarith [hy.2.2]
    have hx0_ge : 1 / 2 ≤ x 0 := by nlinarith [hx.2.1, hxsum]
    have hy0_ge : 1 / 2 ≤ y 0 := by nlinarith [hy.2.1, hysum]
    have hx0 : x 0 = 1 / 2 := by nlinarith
    exact ext_vec2 (by simp [hx0]) (by simp; linarith)

/-- **Erratum check (line 671)**: Piece 2 has two distinct extreme points `(1/2, 3/2)` and `(1, 2)`
rather than `(1/2, 3/2)` repeated twice. -/
theorem ex1ConjPiece2_extreme_vertices :
    vec2 (1 / 2) (3 / 2) ∈ extremePoints ℝ ex1ConjPiece2 ∧
      vec2 1 2 ∈ extremePoints ℝ ex1ConjPiece2 ∧ vec2 1 2 ≠ vec2 (1 / 2) (3 / 2) := by
  refine ⟨mem_extremePoints_iff_left.mpr ⟨by simp; norm_num, fun x hx y hy hmem ↦ ?_⟩,
    mem_extremePoints_iff_left.mpr ⟨by simp; norm_num, fun x hx y hy hmem ↦ ?_⟩,
    fun h ↦ by have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h; norm_num at h0⟩
  · rw [mem_ex1ConjPiece2_iff] at hx hy
    obtain ⟨a, b, ha, hb, hab, hc0, hc1⟩ := openSegment_vec2_coords hmem
    have hxsum : x 0 + x 1 = 2 := by nlinarith [hx.2.2]
    have hx0 : x 0 = 1 / 2 := by nlinarith [hx.2.1, hy.2.1, hy.2.2]
    exact ext_vec2 (by simp [hx0]) (by simp; linarith)
  · rw [mem_ex1ConjPiece2_iff] at hx hy
    obtain ⟨hx1, hy1⟩ := openSegment_coord_eq (i := 1) (c := 2) hmem (by simp)
      (by linarith [hx.1]) (by linarith [hy.1])
    obtain ⟨hx0, _⟩ := openSegment_coord_eq_ge (i := 0) (c := 1) hmem (by simp)
      (by linarith [hx.2.1, hx1]) (by linarith [hy.2.1, hy1])
    exact ext_vec2 (by simp [hx0]) (by simp [hx1])

/-- Extreme points of Pieces 3, 4, 5, and 6 of Example 1 (lines 673–679). -/
theorem ex1ConjPiece3456_extreme_vertices :
    vec2 0 0 ∈ extremePoints ℝ ex1ConjPiece3 ∧
      vec2 0 0 ∈ extremePoints ℝ ex1ConjPiece4 ∧
      vec2 0 0 ∈ extremePoints ℝ ex1ConjPiece5 ∧
      vec2 (1 / 2) (3 / 2) ∈ extremePoints ℝ ex1ConjPiece5 ∧
      vec2 1 2 ∈ extremePoints ℝ ex1ConjPiece6 ∧
      vec2 (1 / 2) (3 / 2) ∈ extremePoints ℝ ex1ConjPiece6 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine mem_extremePoints_iff_left.mpr ⟨by simp, fun x hx y hy hmem ↦ ?_⟩
    rw [mem_ex1ConjPiece3_iff] at hx hy
    obtain ⟨hx0, _⟩ := openSegment_coord_eq_ge (i := 0) (c := 0) hmem (by simp)
      (by linarith [hx.1]) (by linarith [hy.1])
    obtain ⟨hx1, _⟩ := openSegment_coord_eq (i := 1) (c := 0) hmem (by simp)
      (by linarith [hx.1, hx.2]) (by linarith [hy.1, hy.2])
    exact ext_vec2 (by simp [hx0]) (by simp [hx1])
  · refine mem_extremePoints_iff_left.mpr ⟨by simp, fun x hx y hy hmem ↦ ?_⟩
    rw [mem_ex1ConjPiece4_iff] at hx hy
    obtain ⟨hx0, _⟩ := openSegment_coord_eq (i := 0) (c := 0) hmem (by simp) hx.1 hy.1
    obtain ⟨hx1, _⟩ := openSegment_coord_eq (i := 1) (c := 0) hmem (by simp)
      (by linarith [hx.1, hx.2]) (by linarith [hy.1, hy.2])
    exact ext_vec2 (by simp [hx0]) (by simp [hx1])
  · refine mem_extremePoints_iff_left.mpr ⟨by simp, fun x hx y hy hmem ↦ ?_⟩
    rw [mem_ex1ConjPiece5_iff] at hx hy
    obtain ⟨a, b, ha, hb, hab, hc0, hc1⟩ := openSegment_vec2_coords hmem
    have hxsum : x 0 + x 1 = 0 := by nlinarith [hx.1, hy.1]
    have hysum : y 0 + y 1 = 0 := by nlinarith [hx.1, hy.1]
    have hx0_le : x 0 ≤ 0 := by nlinarith [hx.2.1, hxsum]
    have hy0_le : y 0 ≤ 0 := by nlinarith [hy.2.1, hysum]
    exact ext_vec2 (by simp; nlinarith) (by simp; nlinarith)
  · refine mem_extremePoints_iff_left.mpr ⟨by simp; norm_num, fun x hx y hy hmem ↦ ?_⟩
    rw [mem_ex1ConjPiece5_iff] at hx hy
    obtain ⟨a, b, ha, hb, hab, hc0, hc1⟩ := openSegment_vec2_coords hmem
    have hxsum : x 0 + x 1 = 2 := by nlinarith [hx.2.2, hy.2.2]
    have hysum : y 0 + y 1 = 2 := by nlinarith [hx.2.2, hy.2.2]
    have hx0_le : x 0 ≤ 1 / 2 := by nlinarith [hx.2.1, hxsum]
    have hy0_le : y 0 ≤ 1 / 2 := by nlinarith [hy.2.1, hysum]
    exact ext_vec2 (by simp; nlinarith) (by simp; nlinarith)
  · refine mem_extremePoints_iff_left.mpr ⟨by simp; norm_num, fun x hx y hy hmem ↦ ?_⟩
    rw [mem_ex1ConjPiece6_iff] at hx hy
    obtain ⟨hx0, _⟩ := openSegment_coord_eq (i := 0) (c := 1) hmem (by simp)
      (by linarith [hx.1]) (by linarith [hy.1])
    obtain ⟨hx1, _⟩ := openSegment_coord_eq_ge (i := 1) (c := 2) hmem (by simp)
      (by linarith [hx.1, hx.2.1]) (by linarith [hy.1, hy.2.1])
    exact ext_vec2 (by simp [hx0]) (by simp [hx1])
  · refine mem_extremePoints_iff_left.mpr ⟨by simp; norm_num, fun x hx y hy hmem ↦ ?_⟩
    rw [mem_ex1ConjPiece6_iff] at hx hy
    obtain ⟨a, b, ha, hb, hab, hc0, hc1⟩ := openSegment_vec2_coords hmem
    have hxsum : x 0 + x 1 = 2 := by nlinarith [hx.2.2, hy.2.2]
    exact ext_vec2 (by simp; nlinarith [hx.2.1, hy.2.1, hy.2.2]) (by simp; nlinarith)

/-- **Erratum check (line 682)**: Piece 7 has unique extreme point `(1, 2)` and does not contain
`(0, 0)`. -/
theorem ex1ConjPiece7_extreme_vertex_not_zero :
    vec2 1 2 ∈ extremePoints ℝ ex1ConjPiece7 ∧ vec2 0 0 ∉ ex1ConjPiece7 := by
  refine ⟨mem_extremePoints_iff_left.mpr ⟨by simp, fun x hx y hy hmem ↦ ?_⟩, ?_⟩
  · rw [mem_ex1ConjPiece7_iff] at hx hy
    obtain ⟨hx0, _⟩ := openSegment_coord_eq_ge (i := 0) (c := 1) hmem (by simp)
      (by linarith [hx.1]) (by linarith [hy.1])
    obtain ⟨hx1, _⟩ := openSegment_coord_eq_ge (i := 1) (c := 2) hmem (by simp)
      (by linarith [hx.2]) (by linarith [hy.2])
    exact ext_vec2 (by simp [hx0]) (by simp [hx1])
  · simp [mem_ex1ConjPiece7_iff]

/-- The seven dual pieces of Example 1 cover all of $\mathbb{R}^2$. -/
theorem ex1ConjPieces_union :
    ex1ConjPiece1 ∪ ex1ConjPiece2 ∪ ex1ConjPiece3 ∪ ex1ConjPiece4 ∪
      ex1ConjPiece5 ∪ ex1ConjPiece6 ∪ ex1ConjPiece7 = Set.univ := by
  ext s
  simp only [Set.mem_union, Set.mem_univ, iff_true, mem_ex1ConjPiece1_iff, mem_ex1ConjPiece2_iff,
    mem_ex1ConjPiece3_iff, mem_ex1ConjPiece4_iff, mem_ex1ConjPiece5_iff, mem_ex1ConjPiece6_iff,
    mem_ex1ConjPiece7_iff]
  rcases le_total (s 0 + s 1) 0 with hle0 | hge0
  · rcases le_total (s 0) 0 with hs0_le | hs0_ge
    · left; left; left; right; exact ⟨hs0_le, hle0⟩
    · left; left; left; left; right; exact ⟨by linarith, hle0⟩
  · rcases le_total (s 0 + s 1) 2 with hle2 | hge2
    · rcases le_total (2 * s 0 * s 1 - 8 * s 0 + s 0 ^ 2 + s 1 ^ 2) 0 with hp1 | hp5
      · left; left; left; left; left; left; exact ⟨by linarith, hp1, by linarith⟩
      · left; left; right; exact ⟨by linarith, by linarith, by linarith⟩
    · rcases le_total (s 1) 2 with hs1_le | hs1_ge
      · rcases le_total (s 1 - s 0) 1 with hdiff_le | hdiff_ge
        · left; left; left; left; left; right; exact ⟨by linarith, by linarith, by linarith⟩
        · left; right; exact ⟨by linarith, by linarith, by linarith⟩
      · rcases le_total (s 0) 1 with hs0_le | hs0_ge
        · left; right; exact ⟨by linarith, by linarith, by linarith⟩
        · right; exact ⟨by linarith, by linarith⟩

/-! ### 3. Global Conjugate of `bilinearProd + charIndicator ex1Trapezoid` -/

/-- Closed-form expression for `(bilinearProd + charIndicator ex1Trapezoid)^*(s)` as the maximum
of the conjugates over `ex1Cell1` and `ex1Cell2`. -/
theorem fenchelConjugate_bilinearProd_ex1Trapezoid_eq_max (s : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun x ↦ (bilinearProd x : EReal) + charIndicator ex1Trapezoid x) s =
      ((let seg1 :=
          if (s 0 + s 1) / 2 < 0 then 0
          else if 1 < (s 0 + s 1) / 2 then s 0 + s 1 - 1
          else bilinearEdgeConjParabolic 1 0 s
        max (2 * s 0) (max (2 * s 0 + s 1 - 2) (max (s 0 + s 1 - 1) seg1)) : ℝ) : EReal) := by
  let F := fun x ↦ (bilinearProd x : EReal) + charIndicator ex1Trapezoid x
  let F₁ := fun x ↦ (bilinearProd x : EReal) + charIndicator ex1Cell1 x
  let F₂ := fun x ↦ (bilinearProd x : EReal) + charIndicator ex1Cell2 x
  have h1_sub : ex1Cell1 ⊆ ex1Trapezoid := fun _ hx ↦ (mem_ex1Cell1_iff.mp hx).1
  have h2_sub : ex1Cell2 ⊆ ex1Trapezoid := fun _ hx ↦ (mem_ex1Cell2_iff.mp hx).1
  have hle1 : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) F₁ s ≤
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) F s :=
    TauCeti.fenchelConjugate_antitone _ (fun x ↦ by
      dsimp only [F, F₁]
      by_cases hx : x ∈ ex1Cell1
      · rw [charIndicator_of_mem (h1_sub hx), charIndicator_of_mem hx]
      · rw [charIndicator_of_notMem hx, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
        exact le_top) s
  have hle2 : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) F₂ s ≤
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) F s :=
    TauCeti.fenchelConjugate_antitone _ (fun x ↦ by
      dsimp only [F, F₂]
      by_cases hx : x ∈ ex1Cell2
      · rw [charIndicator_of_mem (h2_sub hx), charIndicator_of_mem hx]
      · rw [charIndicator_of_notMem hx, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
        exact le_top) s
  have hmax_eq : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) F s =
      max (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) F₁ s)
        (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) F₂ s) := by
    refine le_antisymm ?_ (max_le hle1 hle2)
    rw [TauCeti.fenchelConjugate_apply]
    refine iSup_le fun x ↦ ?_
    by_cases hx : x ∈ ex1Trapezoid
    · rw [ex1Trapezoid_eq_union] at hx
      rcases hx with hx1 | hx2
      · refine le_trans ?_ (le_max_left _ _)
        rw [TauCeti.fenchelConjugate_apply]
        refine le_trans ?_ (le_iSup (fun y ↦
          ((innerₗ (EuclideanSpace ℝ (Fin 2)) y s : ℝ) : EReal) - F₁ y) x)
        simp only [F, F₁, charIndicator_of_mem (h1_sub hx1), charIndicator_of_mem hx1, le_refl]
      · refine le_trans ?_ (le_max_right _ _)
        rw [TauCeti.fenchelConjugate_apply]
        refine le_trans ?_ (le_iSup (fun y ↦
          ((innerₗ (EuclideanSpace ℝ (Fin 2)) y s : ℝ) : EReal) - F₂ y) x)
        simp only [F, F₂, charIndicator_of_mem (h2_sub hx2), charIndicator_of_mem hx2, le_refl]
    · simp only [F, charIndicator_of_notMem hx, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
        EReal.sub_top, bot_le]
  have hc1 : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) F₁ s =
      ((max (2 * s 0) (if (s 0 + s 1) / 2 < 0 then 0
        else if 1 < (s 0 + s 1) / 2 then s 0 + s 1 - 1
        else bilinearEdgeConjParabolic 1 0 s) : ℝ) : EReal) := by
    have heq := fenchelConjugate_bilinearProd_triangleOneConvex
      (m := 1) (q := 0) (v₁ := vec2 2 0) (v₂ := vec2 0 0) (v₃ := vec2 1 1)
      zero_lt_one (by simp) (by simp) (by simp) (by simp) s
    have hset : ({vec2 2 0, vec2 0 0, vec2 1 1} : Set (EuclideanSpace ℝ (Fin 2))) =
        {vec2 0 0, vec2 2 0, vec2 1 1} := by
      ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    dsimp only [F₁]
    rw [ex1Cell1_eq_convexHull, ← hset, heq, EReal.coe_eq_coe_iff]
    dsimp only
    simp only [vec2_zero, vec2_one]
    rw [show (s 0 + 1 * s 1 - 0) / (2 * 1) = (s 0 + s 1) / 2 by ring]
    norm_num
    refine congrArg₂ max (by ring) ?_
    split_ifs <;> ring
  have hc2 : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) F₂ s =
      ((max (2 * s 0) (max (2 * s 0 + s 1 - 2) (s 0 + s 1 - 1)) : ℝ) : EReal) := by
    have hdet : triangleDet (vec2 2 0) (vec2 2 1) (vec2 1 1) ≠ 0 := by
      rw [triangleDet_apply]; norm_num
    have heq := fenchelConjugate_bilinearProd_triangleNoConvex hdet
      (by simp) (by simp) (by simp) s
    dsimp only [F₂]
    rw [ex1Cell2_eq_convexHull, heq, EReal.coe_eq_coe_iff]
    simp only [vec2_zero, vec2_one]
    refine congrArg₂ max (by ring) (congrArg₂ max (by ring) (by ring))
  have hcoe_max : ∀ u v : ℝ, ((max u v : ℝ) : EReal) = max (u : EReal) (v : EReal) :=
    fun u v ↦ Monotone.map_max EReal.coe_strictMono.monotone
  rw [hmax_eq, hc1, hc2, ← hcoe_max, EReal.coe_eq_coe_iff]
  dsimp only
  refine le_antisymm (max_le (max_le (le_max_left _ _)
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
    (max_le (le_max_left _ _) (max_le ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))) ?_
  exact max_le (le_trans (le_max_left _ _) (le_max_left _ _))
    (max_le (le_trans ((le_max_left _ _).trans (le_max_right _ _)) (le_max_right _ _))
      (max_le (le_trans ((le_max_right _ _).trans (le_max_right _ _)) (le_max_right _ _))
        (le_trans (le_max_right _ _) (le_max_left _ _))))

/-- **Exact seven-piece conjugate formula of Example 1 (`\label{ex1}`, lines 669–682)**:
`(bilinearProd + charIndicator ex1Trapezoid)^*(s)` equals each of the seven explicit formulas on
`ex1ConjPiece1`..`ex1ConjPiece7`. -/
theorem fenchelConjugate_bilinearProd_ex1Trapezoid_on_pieces (s : EuclideanSpace ℝ (Fin 2)) :
    let F_conj := TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun x ↦ (bilinearProd x : EReal) + charIndicator ex1Trapezoid x) s
    (s ∈ ex1ConjPiece1 → F_conj = ((2 * s 0 : ℝ) : EReal)) ∧
    (s ∈ ex1ConjPiece2 → F_conj = ((2 * s 0 : ℝ) : EReal)) ∧
    (s ∈ ex1ConjPiece3 → F_conj = ((2 * s 0 : ℝ) : EReal)) ∧
    (s ∈ ex1ConjPiece4 → F_conj = ((0 : ℝ) : EReal)) ∧
    (s ∈ ex1ConjPiece5 → F_conj = (bilinearEdgeConjParabolic 1 0 s : EReal)) ∧
    (s ∈ ex1ConjPiece6 → F_conj = ((s 0 + s 1 - 1 : ℝ) : EReal)) ∧
    (s ∈ ex1ConjPiece7 → F_conj = ((2 * s 0 + s 1 - 2 : ℝ) : EReal)) := by
  intro F_conj
  have hmax := fenchelConjugate_bilinearProd_ex1Trapezoid_eq_max s
  dsimp only [F_conj]
  refine ⟨fun hs ↦ ?_, fun hs ↦ ?_, fun hs ↦ ?_, fun hs ↦ ?_, fun hs ↦ ?_, fun hs ↦ ?_,
      fun hs ↦ ?_⟩
  · rw [mem_ex1ConjPiece1_iff] at hs
    have hnot_lt : ¬ (s 0 + s 1) / 2 < 0 := by linarith [hs.1]
    have hnot_gt : ¬ 1 < (s 0 + s 1) / 2 := by linarith [hs.2.2]
    have hpar_le : bilinearEdgeConjParabolic 1 0 s ≤ 2 * s 0 := by
      rw [bilinearEdgeConjParabolic_apply]; linarith [hs.2.1]
    have hs1_le2 : s 1 ≤ 2 := by
      have hsq : 0 ≤ (s 0 + s 1 - 4) ^ 2 := sq_nonneg _
      linarith [hs.2.1, hs.2.2]
    have hv_le : s 0 + s 1 - 1 ≤ 2 * s 0 := by
      have hsq : 0 ≤ (s 0 + s 1 - 2) ^ 2 := sq_nonneg _
      linarith [hs.2.1]
    rw [hmax]; dsimp only
    rw [ite_eq_right hnot_lt, ite_eq_right hnot_gt]
    exact congrArg Real.toEReal (max_eq_left (max_le (by linarith) (max_le hv_le hpar_le)))
  · rw [mem_ex1ConjPiece2_iff] at hs
    have hnot_lt : ¬ (s 0 + s 1) / 2 < 0 := by linarith [hs.2.2]
    rw [hmax]; dsimp only; rw [ite_eq_right hnot_lt]
    by_cases hgt : 1 < (s 0 + s 1) / 2
    · rw [ite_eq_left hgt]
      exact congrArg Real.toEReal (max_eq_left (max_le (by linarith [hs.1])
        (max_le (by linarith [hs.2.1]) (by linarith [hs.2.1]))))
    · rw [ite_eq_right hgt]
      have heq : s 0 + s 1 = 2 := by linarith [hs.2.2]
      have hpar : bilinearEdgeConjParabolic 1 0 s = 1 := by
        rw [bilinearEdgeConjParabolic_apply]
        linarith [show (s 0 + s 1) ^ 2 = 4 by rw [heq]; norm_num]
      rw [hpar]
      exact congrArg Real.toEReal (max_eq_left (max_le (by linarith [hs.1])
        (max_le (by linarith [hs.2.1]) (by linarith [hs.2.1, heq]))))
  · rw [mem_ex1ConjPiece3_iff] at hs
    rw [hmax]; dsimp only
    by_cases hlt : (s 0 + s 1) / 2 < 0
    · rw [ite_eq_left hlt]
      exact congrArg Real.toEReal (max_eq_left (max_le (by linarith [hs.1, hs.2])
        (max_le (by linarith [hs.1, hs.2]) (by linarith [hs.1]))))
    · rw [ite_eq_right hlt]
      have hsum0 : s 0 + s 1 = 0 := by linarith [hs.2]
      have hnot_gt : ¬ 1 < (s 0 + s 1) / 2 := by linarith
      have hpar : bilinearEdgeConjParabolic 1 0 s = 0 := by
        rw [bilinearEdgeConjParabolic_apply]
        linarith [show (s 0 + s 1) ^ 2 = 0 by rw [hsum0]; norm_num]
      rw [ite_eq_right hnot_gt, hpar]
      exact congrArg Real.toEReal (max_eq_left (max_le (by linarith [hs.1, hs.2])
        (max_le (by linarith [hs.1, hs.2]) (by linarith [hs.1]))))
  · rw [mem_ex1ConjPiece4_iff] at hs
    rw [hmax]; dsimp only
    by_cases hlt : (s 0 + s 1) / 2 < 0
    · rw [ite_eq_left hlt]
      have hle : max (2 * s 0) (max (2 * s 0 + s 1 - 2) (max (s 0 + s 1 - 1) 0)) = 0 :=
        le_antisymm (max_le (by linarith [hs.1]) (max_le (by linarith [hs.1, hs.2])
          (max_le (by linarith [hs.2]) le_rfl)))
          ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
      exact congrArg Real.toEReal hle
    · rw [ite_eq_right hlt]
      have hsum0 : s 0 + s 1 = 0 := by linarith [hs.2]
      have hnot_gt : ¬ 1 < (s 0 + s 1) / 2 := by linarith
      have hpar : bilinearEdgeConjParabolic 1 0 s = 0 := by
        rw [bilinearEdgeConjParabolic_apply]
        linarith [show (s 0 + s 1) ^ 2 = 0 by rw [hsum0]; norm_num]
      rw [ite_eq_right hnot_gt, hpar]
      have hle : max (2 * s 0) (max (2 * s 0 + s 1 - 2) (max (s 0 + s 1 - 1) 0)) = 0 :=
        le_antisymm (max_le (by linarith [hs.1]) (max_le (by linarith [hs.1, hs.2])
          (max_le (by linarith [hs.2]) le_rfl)))
          ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
      exact congrArg Real.toEReal hle
  · rw [mem_ex1ConjPiece5_iff] at hs
    have hnot_lt : ¬ (s 0 + s 1) / 2 < 0 := by linarith [hs.1]
    have hnot_gt : ¬ 1 < (s 0 + s 1) / 2 := by linarith [hs.2.2]
    have hs0_le : s 0 ≤ 1 / 2 := by
      have hsq : (s 0 + s 1) ^ 2 ≤ 4 := by nlinarith [hs.1, hs.2.2]
      linarith [hs.2.1]
    have hpar_eq : bilinearEdgeConjParabolic 1 0 s = (s 0 + s 1) ^ 2 / 4 := by
      rw [bilinearEdgeConjParabolic_apply]; ring
    have h1 : 2 * s 0 ≤ bilinearEdgeConjParabolic 1 0 s := by rw [hpar_eq]; linarith [hs.2.1]
    have h2 : 2 * s 0 + s 1 - 2 ≤ bilinearEdgeConjParabolic 1 0 s := by
      rw [hpar_eq]; nlinarith [sq_nonneg (s 0 + s 1 - 2)]
    have h3 : s 0 + s 1 - 1 ≤ bilinearEdgeConjParabolic 1 0 s := by
      rw [hpar_eq]; nlinarith [sq_nonneg (s 0 + s 1 - 2)]
    rw [hmax]; dsimp only; rw [ite_eq_right hnot_lt, ite_eq_right hnot_gt]
    exact congrArg Real.toEReal (le_antisymm (max_le h1 (max_le h2 (max_le h3 le_rfl)))
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  · rw [mem_ex1ConjPiece6_iff] at hs
    have hnot_lt : ¬ (s 0 + s 1) / 2 < 0 := by linarith [hs.2.2]
    rw [hmax]; dsimp only; rw [ite_eq_right hnot_lt]
    by_cases hgt : 1 < (s 0 + s 1) / 2
    · rw [ite_eq_left hgt]
      exact congrArg Real.toEReal (le_antisymm (max_le (by linarith [hs.2.1])
        (max_le (by linarith [hs.1]) (max_le le_rfl le_rfl)))
        ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
    · rw [ite_eq_right hgt]
      have heq : s 0 + s 1 = 2 := by linarith [hs.2.2]
      have hpar : bilinearEdgeConjParabolic 1 0 s = 1 := by
        rw [bilinearEdgeConjParabolic_apply]
        linarith [show (s 0 + s 1) ^ 2 = 4 by rw [heq]; norm_num]
      rw [hpar]
      exact congrArg Real.toEReal (le_antisymm (max_le (by linarith [hs.2.1])
        (max_le (by linarith [hs.1]) (max_le le_rfl (by linarith [heq]))))
        ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  · rw [mem_ex1ConjPiece7_iff] at hs
    have hnot_lt : ¬ (s 0 + s 1) / 2 < 0 := by linarith [hs.1, hs.2]
    have hgt : 1 < (s 0 + s 1) / 2 := by linarith [hs.1, hs.2]
    rw [hmax]; dsimp only; rw [ite_eq_right hnot_lt, ite_eq_left hgt]
    exact congrArg Real.toEReal (le_antisymm (max_le (by linarith [hs.2])
      (max_le le_rfl (max_le (by linarith [hs.1]) (by linarith [hs.1]))))
      ((le_max_left _ _).trans (le_max_right _ _)))

/-! ### 4. Table 5 Biconjugate Pieces and Piece-by-Piece Conjugation (lines 688–740) -/

/-- Table 5 piece `b1`: $0$. -/
def ex1Table5B1 (_x : EuclideanSpace ℝ (Fin 2)) : ℝ := 0

theorem ex1Table5B1_def : ex1Table5B1 = fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ) := (rfl)

@[simp, grind =] theorem ex1Table5B1_apply (x : EuclideanSpace ℝ (Fin 2)) : ex1Table5B1 x = 0 :=
  congrFun ex1Table5B1_def x

/-- Table 5 piece `b2`: $2 y^2 / (y - x + 2)$
(continuously $0$ at $(2, 0)$). -/
noncomputable def ex1Table5B2 (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  triangleOneConvexEnv 1 0 (vec2 2 0) x

theorem ex1Table5B2_def :
    ex1Table5B2 = fun x : EuclideanSpace ℝ (Fin 2) ↦ triangleOneConvexEnv 1 0 (vec2 2 0) x := (rfl)

@[simp, grind =] theorem ex1Table5B2_apply (x : EuclideanSpace ℝ (Fin 2)) :
    ex1Table5B2 x = triangleOneConvexEnv 1 0 (vec2 2 0) x := (rfl)

/-- Evaluates `ex1Table5B2` in coordinates as $2 x_1^2 / (x_1 - x_0 + 2)$ away from
$x_1 - x_0 + 2 = 0$. -/
theorem ex1Table5B2_eq_ite (x : EuclideanSpace ℝ (Fin 2)) :
    ex1Table5B2 x = if x 1 - x 0 + 2 = 0 then 0 else 2 * x 1 ^ 2 / (x 1 - x 0 + 2) := by
  rw [ex1Table5B2_apply, vec2_def, triangleOneConvexEnv_exampleOneConvex]

/-- Table 5 piece `b3`: $x / 2 + 3 y / 2 - 1$. -/
noncomputable def ex1Table5B3 (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  x 0 / 2 + 3 * x 1 / 2 - 1

theorem ex1Table5B3_def :
    ex1Table5B3 = fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 / 2 + 3 * x 1 / 2 - 1 := (rfl)

@[simp, grind =] theorem ex1Table5B3_apply (x : EuclideanSpace ℝ (Fin 2)) :
    ex1Table5B3 x = x 0 / 2 + 3 * x 1 / 2 - 1 := (rfl)

/-- Table 5 piece `b4`: $x + 2 y - 2$. -/
def ex1Table5B4 (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  x 0 + 2 * x 1 - 2

theorem ex1Table5B4_def :
    ex1Table5B4 = fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 + 2 * x 1 - 2 := (rfl)

@[simp, grind =] theorem ex1Table5B4_apply (x : EuclideanSpace ℝ (Fin 2)) :
    ex1Table5B4 x = x 0 + 2 * x 1 - 2 := (rfl)

private lemma ex1_parabolic_piece_upper {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ ex1Trapezoid)
    {u : ℝ} (hu2 : u ≤ 2) :
    ((x 0 - x 1 - 2) / 8) * u ^ 2 + x 1 * u ≤
      if x 0 + x 1 ≤ 2 then ex1Table5B2 x else ex1Table5B3 x := by
  rcases mem_ex1Trapezoid_iff.mp hx with ⟨hx1_0, _, _, hx0_2⟩
  by_cases hsum : x 0 + x 1 ≤ 2
  · rw [ite_eq_left hsum, ex1Table5B2_eq_ite]
    by_cases hd0 : x 1 - x 0 + 2 = 0
    · rw [ite_eq_left hd0]
      have hx10 : x 1 = 0 := by linarith
      have hx02 : x 0 = 2 := by linarith
      rw [hx10, hx02]; norm_num
    · rw [ite_eq_right hd0]
      have hd_pos : 0 < x 1 - x 0 + 2 := lt_of_le_of_ne (by linarith) (Ne.symm hd0)
      have hdiff : 2 * x 1 ^ 2 / (x 1 - x 0 + 2) - (((x 0 - x 1 - 2) / 8) * u ^ 2 + x 1 * u) =
          ((x 1 - x 0 + 2) / 8) * (u - 4 * x 1 / (x 1 - x 0 + 2)) ^ 2 := by
        field_simp [hd_pos.ne']; ring
      have hnn : 0 ≤ ((x 1 - x 0 + 2) / 8) * (u - 4 * x 1 / (x 1 - x 0 + 2)) ^ 2 := by positivity
      linarith
  · rw [ite_eq_right hsum, ex1Table5B3_apply]
    have hdiff : x 0 / 2 + 3 * x 1 / 2 - 1 - (((x 0 - x 1 - 2) / 8) * u ^ 2 + x 1 * u) =
        (2 - u) * ((x 1 - x 0 + 2) * (2 - u) + 4 * (x 0 + x 1 - 2)) / 8 := by ring
    have hnn : 0 ≤ (2 - u) * ((x 1 - x 0 + 2) * (2 - u) + 4 * (x 0 + x 1 - 2)) / 8 := by
      have h1 : 0 ≤ 2 - u := by linarith
      have h2 : 0 ≤ x 1 - x 0 + 2 := by linarith
      have h3 : 0 ≤ x 0 + x 1 - 2 := by linarith
      positivity
    linarith

private noncomputable def ex1ParabolicWitnessU (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if x 0 + x 1 ≤ 2 then (if x 1 - x 0 + 2 = 0 then 0 else 4 * x 1 / (x 1 - x 0 + 2)) else 2

private lemma ex1ParabolicWitness_props {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ ex1Trapezoid) :
    let u := ex1ParabolicWitnessU x
    let s := vec2 (u ^ 2 / 8) (u - u ^ 2 / 8)
    s ∈ ex1ConjPiece1 ∧ s ∈ ex1ConjPiece5 ∧
      x 0 * s 0 + x 1 * s 1 - 2 * s 0 =
        (if x 0 + x 1 ≤ 2 then ex1Table5B2 x else ex1Table5B3 x) ∧
      x 0 * s 0 + x 1 * s 1 - bilinearEdgeConjParabolic 1 0 s =
        (if x 0 + x 1 ≤ 2 then ex1Table5B2 x else ex1Table5B3 x) := by
  intro u s
  rcases mem_ex1Trapezoid_iff.mp hx with ⟨hx1_0, _, _, hx0_2⟩
  have hu0 : 0 ≤ u := by
    dsimp only [u, ex1ParabolicWitnessU]
    split_ifs with hsum hd0
    · exact le_rfl
    · have hd_pos : 0 < x 1 - x 0 + 2 := lt_of_le_of_ne (by linarith) (Ne.symm hd0)
      positivity
    · norm_num
  have hu2 : u ≤ 2 := by
    dsimp only [u, ex1ParabolicWitnessU]
    split_ifs with hsum hd0
    · norm_num
    · have hd_pos : 0 < x 1 - x 0 + 2 := lt_of_le_of_ne (by linarith) (Ne.symm hd0)
      rw [div_le_iff₀ hd_pos]; linarith
    · exact le_rfl
  have hs1 : s ∈ ex1ConjPiece1 := by
    rw [mem_ex1ConjPiece1_iff]; simp only [s, vec2_zero, vec2_one]
    exact ⟨by linarith, by ring_nf; exact le_rfl, by linarith⟩
  have hs5 : s ∈ ex1ConjPiece5 := by
    rw [mem_ex1ConjPiece5_iff]; simp only [s, vec2_zero, vec2_one]
    exact ⟨by linarith, by ring_nf; exact le_rfl, by linarith⟩
  have heq1 : x 0 * s 0 + x 1 * s 1 - 2 * s 0 =
      ((x 0 - x 1 - 2) / 8) * u ^ 2 + x 1 * u := by
    simp only [s, vec2_zero, vec2_one]; ring
  have heq5 : x 0 * s 0 + x 1 * s 1 - bilinearEdgeConjParabolic 1 0 s =
      ((x 0 - x 1 - 2) / 8) * u ^ 2 + x 1 * u := by
    rw [bilinearEdgeConjParabolic_apply]; simp only [s, vec2_zero, vec2_one]; ring
  have hval : ((x 0 - x 1 - 2) / 8) * u ^ 2 + x 1 * u =
      if x 0 + x 1 ≤ 2 then ex1Table5B2 x else ex1Table5B3 x := by
    dsimp only [u, ex1ParabolicWitnessU]
    by_cases hsum : x 0 + x 1 ≤ 2
    · rw [ite_eq_left hsum, ite_eq_left hsum, ex1Table5B2_eq_ite]
      by_cases hd0 : x 1 - x 0 + 2 = 0
      · rw [ite_eq_left hd0, ite_eq_left hd0]; simp
      · rw [ite_eq_right hd0, ite_eq_right hd0]
        field_simp [hd0]; ring
    · rw [ite_eq_right hsum, ite_eq_right hsum, ex1Table5B3_apply]; ring
  exact ⟨hs1, hs5, heq1.trans hval, heq5.trans hval⟩

/-- Second conjugate of Piece 1 (`\label{fig:exp}[a]`, Table 5): on `ex1Trapezoid`, equals
`b2` on `ex1Cell1` and `b3` on `ex1Cell2`. -/
theorem fenchelConjugate_ex1ConjPiece1_eq {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ ex1Trapezoid) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun s ↦ ((2 * s 0 : ℝ) : EReal) + charIndicator ex1ConjPiece1 s) x =
      ((if x 0 + x 1 ≤ 2 then ex1Table5B2 x else ex1Table5B3 x : ℝ) : EReal) := by
  rcases mem_ex1Trapezoid_iff.mp hx with ⟨hx1_0, _, _, hx0_2⟩
  rw [TauCeti.fenchelConjugate_apply]
  refine le_antisymm (iSup_le fun s ↦ ?_) ?_
  · by_cases hs : s ∈ ex1ConjPiece1
    · rw [charIndicator_of_mem hs, add_zero, innerₗ_apply_apply, real_inner_comm, inner_vec2,
        ← EReal.coe_sub, EReal.coe_le_coe_iff]
      rw [mem_ex1ConjPiece1_iff] at hs
      have hu_le2 : s 0 + s 1 ≤ 2 := by linarith [hs.2.2]
      have hs0_ge : (s 0 + s 1) ^ 2 / 8 ≤ s 0 := by linarith [hs.2.1]
      have hcoef : x 0 - x 1 - 2 ≤ 0 := by linarith
      have hstep : (x 0 - x 1 - 2) * s 0 ≤ (x 0 - x 1 - 2) * ((s 0 + s 1) ^ 2 / 8) :=
        mul_le_mul_of_nonpos_left hs0_ge hcoef
      have hid : x 0 * s 0 + x 1 * s 1 - 2 * s 0 =
          (x 0 - x 1 - 2) * s 0 + x 1 * (s 0 + s 1) := by ring
      have hbound := ex1_parabolic_piece_upper hx hu_le2
      linarith
    · rw [charIndicator_of_notMem hs, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), EReal.sub_top]
      exact bot_le
  · let u := ex1ParabolicWitnessU x
    let s := vec2 (u ^ 2 / 8) (u - u ^ 2 / 8)
    obtain ⟨hs_mem, -, heq1, -⟩ := ex1ParabolicWitness_props hx
    refine le_trans ?_ (le_iSup (fun y ↦
      ((innerₗ (EuclideanSpace ℝ (Fin 2)) y x : ℝ) : EReal) -
        (((2 * y 0 : ℝ) : EReal) + charIndicator ex1ConjPiece1 y)) s)
    rw [charIndicator_of_mem hs_mem, add_zero, innerₗ_apply_apply, real_inner_comm, inner_vec2,
      ← EReal.coe_sub, EReal.coe_le_coe_iff]
    exact heq1.ge

/-- Second conjugate of Piece 5 (`\label{fig:exp}[e]`, Table 5): equals the same function as
Piece 1 on `ex1Trapezoid` (`b2` on `ex1Cell1`, `b3` on `ex1Cell2`). -/
theorem fenchelConjugate_ex1ConjPiece5_eq {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ ex1Trapezoid) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun s ↦ (bilinearEdgeConjParabolic 1 0 s : EReal) + charIndicator ex1ConjPiece5 s) x =
      ((if x 0 + x 1 ≤ 2 then ex1Table5B2 x else ex1Table5B3 x : ℝ) : EReal) := by
  rcases mem_ex1Trapezoid_iff.mp hx with ⟨_, _, hx10, _⟩
  rw [TauCeti.fenchelConjugate_apply]
  refine le_antisymm (iSup_le fun s ↦ ?_) ?_
  · by_cases hs : s ∈ ex1ConjPiece5
    · rw [charIndicator_of_mem hs, add_zero, innerₗ_apply_apply, real_inner_comm, inner_vec2,
        ← EReal.coe_sub, EReal.coe_le_coe_iff, bilinearEdgeConjParabolic_apply]
      rw [mem_ex1ConjPiece5_iff] at hs
      have hu_le2 : s 0 + s 1 ≤ 2 := by linarith [hs.2.2]
      have hs0_le : s 0 ≤ (s 0 + s 1) ^ 2 / 8 := by linarith [hs.2.1]
      have hcoef : 0 ≤ x 0 - x 1 := by linarith
      have hstep : (x 0 - x 1) * s 0 ≤ (x 0 - x 1) * ((s 0 + s 1) ^ 2 / 8) :=
        mul_le_mul_of_nonneg_left hs0_le hcoef
      have hid : x 0 * s 0 + x 1 * s 1 -
          (1 / (4 * 1) * s 0 ^ 2 + 1 / 2 * s 0 * s 1 + 1 / 4 * s 1 ^ 2 -
            0 / (2 * 1) * s 0 + 0 / 2 * s 1 + 0 ^ 2 / (4 * 1)) =
          (x 0 - x 1) * s 0 + x 1 * (s 0 + s 1) - (s 0 + s 1) ^ 2 / 4 := by ring
      have hbound := ex1_parabolic_piece_upper hx hu_le2
      linarith
    · rw [charIndicator_of_notMem hs, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), EReal.sub_top]
      exact bot_le
  · let u := ex1ParabolicWitnessU x
    let s := vec2 (u ^ 2 / 8) (u - u ^ 2 / 8)
    obtain ⟨-, hs_mem, -, heq5⟩ := ex1ParabolicWitness_props hx
    refine le_trans ?_ (le_iSup (fun y ↦
      ((innerₗ (EuclideanSpace ℝ (Fin 2)) y x : ℝ) : EReal) -
        ((bilinearEdgeConjParabolic 1 0 y : EReal) + charIndicator ex1ConjPiece5 y)) s)
    rw [charIndicator_of_mem hs_mem, add_zero, innerₗ_apply_apply, real_inner_comm, inner_vec2,
      ← EReal.coe_sub, EReal.coe_le_coe_iff]
    exact heq5.ge

/-- Second conjugate of Piece 2 (`\label{fig:exp}[b]`, Table 5): equals `max (b3 x) (b4 x)` on
`ex1Trapezoid`. -/
theorem fenchelConjugate_ex1ConjPiece2_eq {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ ex1Trapezoid) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun s ↦ ((2 * s 0 : ℝ) : EReal) + charIndicator ex1ConjPiece2 s) x =
      ((max (ex1Table5B3 x) (ex1Table5B4 x) : ℝ) : EReal) := by
  rcases mem_ex1Trapezoid_iff.mp hx with ⟨hx1_0, _, _, hx0_2⟩
  rw [TauCeti.fenchelConjugate_apply]
  refine le_antisymm (iSup_le fun s ↦ ?_) ?_
  · by_cases hs : s ∈ ex1ConjPiece2
    · rw [charIndicator_of_mem hs, add_zero, innerₗ_apply_apply, real_inner_comm, inner_vec2,
        ← EReal.coe_sub, EReal.coe_le_coe_iff]
      rw [mem_ex1ConjPiece2_iff] at hs
      let p : ℝ := s 0 + s 1 - 2
      let q : ℝ := s 0 - s 1 + 1
      have hp : 0 ≤ p := by dsimp only [p]; linarith [hs.2.2]
      have hq : 0 ≤ q := by dsimp only [q]; linarith [hs.2.1]
      have hpq : p ≤ 1 + q := by dsimp only [p, q]; linarith [hs.1]
      have hid : x 0 * s 0 + x 1 * s 1 - 2 * s 0 =
          ex1Table5B3 x + ((x 0 + x 1 - 2) / 2) * p + ((x 0 - x 1 - 2) / 2) * q := by
        rw [ex1Table5B3_apply]; dsimp only [p, q]; ring
      rw [hid]
      rcases le_total (x 0 + x 1) 2 with hsum | hsum
      · refine le_trans ?_ (le_max_left _ _)
        nlinarith [mul_nonpos_of_nonpos_of_nonneg (by linarith : (x 0 + x 1 - 2) / 2 ≤ 0) hp,
          mul_nonpos_of_nonpos_of_nonneg (by linarith : (x 0 - x 1 - 2) / 2 ≤ 0) hq]
      · refine le_trans ?_ (le_max_right _ _)
        rw [ex1Table5B3_apply, ex1Table5B4_apply]
        have h1 : ((x 0 + x 1 - 2) / 2) * p ≤ ((x 0 + x 1 - 2) / 2) * (1 + q) :=
          mul_le_mul_of_nonneg_left hpq (by linarith)
        have h2 : (x 0 - 2) * q ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hq
        linarith
    · rw [charIndicator_of_notMem hs, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), EReal.sub_top]
      exact bot_le
  · have hv : ∀ v ∈ ex1ConjPiece2,
        ((x 0 * v 0 + x 1 * v 1 - 2 * v 0 : ℝ) : EReal) ≤ _ := fun v hv ↦ by
      refine le_trans ?_ (le_iSup (fun y ↦
        ((innerₗ (EuclideanSpace ℝ (Fin 2)) y x : ℝ) : EReal) -
          (((2 * y 0 : ℝ) : EReal) + charIndicator ex1ConjPiece2 y)) v)
      rw [charIndicator_of_mem hv, add_zero, innerₗ_apply_apply, real_inner_comm, inner_vec2,
        ← EReal.coe_sub]
    have hv1 := hv (vec2 (1 / 2) (3 / 2)) (by simp [mem_ex1ConjPiece2_iff]; norm_num)
    have hv2 := hv (vec2 1 2) (by simp [mem_ex1ConjPiece2_iff]; norm_num)
    rw [vec2_zero, vec2_one, show x 0 * (1 / 2) + x 1 * (3 / 2) - 2 * (1 / 2) = ex1Table5B3 x by
      rw [ex1Table5B3_apply]; ring] at hv1
    rw [vec2_zero, vec2_one, show x 0 * 1 + x 1 * 2 - 2 * 1 = ex1Table5B4 x by
      rw [ex1Table5B4_apply]; ring] at hv2
    rcases max_cases (ex1Table5B3 x) (ex1Table5B4 x) with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm]
    · exact hv1
    · exact hv2

/-- Second conjugate of Piece 3 (`\label{fig:exp}[c]`, Table 5): equals `0` (`b1`) on
`ex1Trapezoid`. -/
theorem fenchelConjugate_ex1ConjPiece3_eq {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ ex1Trapezoid) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun s ↦ ((2 * s 0 : ℝ) : EReal) + charIndicator ex1ConjPiece3 s) x =
      (ex1Table5B1 x : EReal) := by
  rcases mem_ex1Trapezoid_iff.mp hx with ⟨hx1_0, _, _, hx0_2⟩
  rw [TauCeti.fenchelConjugate_apply, ex1Table5B1_apply]
  refine le_antisymm (iSup_le fun s ↦ ?_) ?_
  · by_cases hs : s ∈ ex1ConjPiece3
    · rw [charIndicator_of_mem hs, add_zero, innerₗ_apply_apply, real_inner_comm, inner_vec2,
        ← EReal.coe_sub, EReal.coe_le_coe_iff]
      rw [mem_ex1ConjPiece3_iff] at hs
      have hid : x 0 * s 0 + x 1 * s 1 - 2 * s 0 =
          (x 0 - x 1 - 2) * s 0 + x 1 * (s 0 + s 1) := by ring
      rw [hid]
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (by linarith : x 0 - x 1 - 2 ≤ 0)
        (by linarith [hs.1] : 0 ≤ s 0), mul_nonpos_of_nonneg_of_nonpos hx1_0 hs.2]
    · rw [charIndicator_of_notMem hs, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), EReal.sub_top]
      exact bot_le
  · refine le_trans ?_ (le_iSup (fun y ↦
      ((innerₗ (EuclideanSpace ℝ (Fin 2)) y x : ℝ) : EReal) -
        (((2 * y 0 : ℝ) : EReal) + charIndicator ex1ConjPiece3 y)) (vec2 0 0))
    rw [charIndicator_of_mem (by simp [mem_ex1ConjPiece3_iff]), add_zero, innerₗ_apply_apply,
      real_inner_comm, inner_vec2]; simp

/-- Second conjugate of Piece 4 (`\label{fig:exp}[d]`, Table 5): equals `0` (`b1`) on
`ex1Trapezoid`. -/
theorem fenchelConjugate_ex1ConjPiece4_eq {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ ex1Trapezoid) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun s ↦ ((0 : ℝ) : EReal) + charIndicator ex1ConjPiece4 s) x =
      (ex1Table5B1 x : EReal) := by
  rcases mem_ex1Trapezoid_iff.mp hx with ⟨hx1_0, _, hx10, _⟩
  rw [TauCeti.fenchelConjugate_apply, ex1Table5B1_apply]
  refine le_antisymm (iSup_le fun s ↦ ?_) ?_
  · by_cases hs : s ∈ ex1ConjPiece4
    · rw [charIndicator_of_mem hs, add_zero, innerₗ_apply_apply, real_inner_comm, inner_vec2,
        ← EReal.coe_sub, EReal.coe_le_coe_iff]
      rw [mem_ex1ConjPiece4_iff] at hs
      have hid : x 0 * s 0 + x 1 * s 1 - 0 = (x 0 - x 1) * s 0 + x 1 * (s 0 + s 1) := by ring
      rw [hid]
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ x 0 - x 1) hs.1,
        mul_nonpos_of_nonneg_of_nonpos hx1_0 hs.2]
    · rw [charIndicator_of_notMem hs, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), EReal.sub_top]
      exact bot_le
  · refine le_trans ?_ (le_iSup (fun y ↦
      ((innerₗ (EuclideanSpace ℝ (Fin 2)) y x : ℝ) : EReal) -
        ((0 : EReal) + charIndicator ex1ConjPiece4 y)) (vec2 0 0))
    rw [charIndicator_of_mem (by simp [mem_ex1ConjPiece4_iff]), add_zero, innerₗ_apply_apply,
      real_inner_comm, inner_vec2]; simp

/-- Second conjugate of Piece 6 (`\label{fig:exp}[f]`, Table 5): equals `max (b3 x) (b4 x)` on
`ex1Trapezoid`. -/
theorem fenchelConjugate_ex1ConjPiece6_eq {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ ex1Trapezoid) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun s ↦ ((s 0 + s 1 - 1 : ℝ) : EReal) + charIndicator ex1ConjPiece6 s) x =
      ((max (ex1Table5B3 x) (ex1Table5B4 x) : ℝ) : EReal) := by
  rcases mem_ex1Trapezoid_iff.mp hx with ⟨_, hx1_1, hx10, _⟩
  rw [TauCeti.fenchelConjugate_apply]
  refine le_antisymm (iSup_le fun s ↦ ?_) ?_
  · by_cases hs : s ∈ ex1ConjPiece6
    · rw [charIndicator_of_mem hs, add_zero, innerₗ_apply_apply, real_inner_comm, inner_vec2,
        ← EReal.coe_sub, EReal.coe_le_coe_iff]
      rw [mem_ex1ConjPiece6_iff] at hs
      let p : ℝ := s 0 + s 1 - 2
      let q : ℝ := s 1 - s 0 - 1
      have hp : 0 ≤ p := by dsimp only [p]; linarith [hs.2.2]
      have hq : 0 ≤ q := by dsimp only [q]; linarith [hs.2.1]
      have hpq : p ≤ 1 + q := by dsimp only [p, q]; linarith [hs.1]
      have hid : x 0 * s 0 + x 1 * s 1 - (s 0 + s 1 - 1) =
          ex1Table5B3 x + ((x 0 + x 1 - 2) / 2) * p + ((x 1 - x 0) / 2) * q := by
        rw [ex1Table5B3_apply]; dsimp only [p, q]; ring
      rw [hid]
      rcases le_total (x 0 + x 1) 2 with hsum | hsum
      · refine le_trans ?_ (le_max_left _ _)
        nlinarith [mul_nonpos_of_nonpos_of_nonneg (by linarith : (x 0 + x 1 - 2) / 2 ≤ 0) hp,
          mul_nonpos_of_nonpos_of_nonneg (by linarith : (x 1 - x 0) / 2 ≤ 0) hq]
      · refine le_trans ?_ (le_max_right _ _)
        rw [ex1Table5B3_apply, ex1Table5B4_apply]
        have h1 : ((x 0 + x 1 - 2) / 2) * p ≤ ((x 0 + x 1 - 2) / 2) * (1 + q) :=
          mul_le_mul_of_nonneg_left hpq (by linarith)
        have h2 : (x 1 - 1) * q ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hq
        linarith
    · rw [charIndicator_of_notMem hs, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), EReal.sub_top]
      exact bot_le
  · have hv : ∀ v ∈ ex1ConjPiece6,
        ((x 0 * v 0 + x 1 * v 1 - (v 0 + v 1 - 1) : ℝ) : EReal) ≤ _ := fun v hv ↦ by
      refine le_trans ?_ (le_iSup (fun y ↦
        ((innerₗ (EuclideanSpace ℝ (Fin 2)) y x : ℝ) : EReal) -
          (((y 0 + y 1 - 1 : ℝ) : EReal) + charIndicator ex1ConjPiece6 y)) v)
      rw [charIndicator_of_mem hv, add_zero, innerₗ_apply_apply, real_inner_comm, inner_vec2,
        ← EReal.coe_sub]
    have hv1 := hv (vec2 (1 / 2) (3 / 2)) (by simp [mem_ex1ConjPiece6_iff]; norm_num)
    have hv2 := hv (vec2 1 2) (by simp [mem_ex1ConjPiece6_iff]; norm_num)
    rw [vec2_zero, vec2_one, show x 0 * (1 / 2) + x 1 * (3 / 2) - (1 / 2 + 3 / 2 - 1) =
      ex1Table5B3 x by rw [ex1Table5B3_apply]; ring] at hv1
    rw [vec2_zero, vec2_one, show x 0 * 1 + x 1 * 2 - (1 + 2 - 1) = ex1Table5B4 x by
      rw [ex1Table5B4_apply]; ring] at hv2
    rcases max_cases (ex1Table5B3 x) (ex1Table5B4 x) with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm]
    · exact hv1
    · exact hv2

/-- Second conjugate of Piece 7 (`\label{fig:exp}[g]`, Table 5): equals `b4` on `ex1Trapezoid`. -/
theorem fenchelConjugate_ex1ConjPiece7_eq {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ ex1Trapezoid) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun s ↦ ((2 * s 0 + s 1 - 2 : ℝ) : EReal) + charIndicator ex1ConjPiece7 s) x =
      (ex1Table5B4 x : EReal) := by
  rcases mem_ex1Trapezoid_iff.mp hx with ⟨_, hx1_1, _, hx0_2⟩
  rw [TauCeti.fenchelConjugate_apply, ex1Table5B4_apply]
  refine le_antisymm (iSup_le fun s ↦ ?_) ?_
  · by_cases hs : s ∈ ex1ConjPiece7
    · rw [charIndicator_of_mem hs, add_zero, innerₗ_apply_apply, real_inner_comm, inner_vec2,
        ← EReal.coe_sub, EReal.coe_le_coe_iff]
      rw [mem_ex1ConjPiece7_iff] at hs
      have hid : x 0 * s 0 + x 1 * s 1 - (2 * s 0 + s 1 - 2) =
          (x 0 + 2 * x 1 - 2) + (x 0 - 2) * (s 0 - 1) + (x 1 - 1) * (s 1 - 2) := by ring
      rw [hid]
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (by linarith : x 0 - 2 ≤ 0)
        (by linarith [hs.1] : 0 ≤ s 0 - 1),
        mul_nonpos_of_nonpos_of_nonneg (by linarith : x 1 - 1 ≤ 0)
          (by linarith [hs.2] : 0 ≤ s 1 - 2)]
    · rw [charIndicator_of_notMem hs, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), EReal.sub_top]
      exact bot_le
  · refine le_trans ?_ (le_iSup (fun y ↦
      ((innerₗ (EuclideanSpace ℝ (Fin 2)) y x : ℝ) : EReal) -
        (((2 * y 0 + y 1 - 2 : ℝ) : EReal) + charIndicator ex1ConjPiece7 y)) (vec2 1 2))
    rw [charIndicator_of_mem (by simp [mem_ex1ConjPiece7_iff]), add_zero,
      innerₗ_apply_apply, real_inner_comm, inner_vec2, vec2_zero, vec2_one, ← EReal.coe_sub,
      EReal.coe_le_coe_iff]
    linarith

private lemma ex1_b4_le_biconjugate {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ ex1Trapezoid) :
    ex1Table5B4 x ≤ ex1BiconjugateFun x := by
  rcases mem_ex1Trapezoid_iff.mp hx with ⟨hx1_0, _, _, hx0_2⟩
  rw [ex1Table5B4_apply, ex1BiconjugateFun_apply]
  split_ifs with hsum hd0
  · have hx10 : x 1 = 0 := by linarith
    have hx02 : x 0 = 2 := by linarith
    rw [hx10, hx02]; norm_num
  · have hd_pos : 0 < x 1 - x 0 + 2 := lt_of_le_of_ne (by linarith) (Ne.symm hd0)
    have hdiff : 2 * x 1 ^ 2 / (x 1 - x 0 + 2) - (x 0 + 2 * x 1 - 2) =
        (2 - x 0) * (2 - x 0 - x 1) / (x 1 - x 0 + 2) := by field_simp [hd_pos.ne']; ring
    have hnn : 0 ≤ (2 - x 0) * (2 - x 0 - x 1) / (x 1 - x 0 + 2) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) hd_pos.le
    linarith
  · exact le_rfl

/-- **Pointwise supremum of all seven piece conjugates (`\label{fig:biconjugate}`, lines 730–739)**:
on `ex1Trapezoid`, taking the maximum of the seven conjugates `(f_i^* + charIndicator P_i)^*`
equals `ex1BiconjugateFun x`. -/
theorem ex1_piecewise_biconjugate_sup_eq {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ ex1Trapezoid) :
    let conjOf : Fin 7 → EuclideanSpace ℝ (Fin 2) → EReal := ![
      fun s ↦ ((2 * s 0 : ℝ) : EReal) + charIndicator ex1ConjPiece1 s,
      fun s ↦ ((2 * s 0 : ℝ) : EReal) + charIndicator ex1ConjPiece2 s,
      fun s ↦ ((2 * s 0 : ℝ) : EReal) + charIndicator ex1ConjPiece3 s,
      fun s ↦ ((0 : ℝ) : EReal) + charIndicator ex1ConjPiece4 s,
      fun s ↦ (bilinearEdgeConjParabolic 1 0 s : EReal) + charIndicator ex1ConjPiece5 s,
      fun s ↦ ((s 0 + s 1 - 1 : ℝ) : EReal) + charIndicator ex1ConjPiece6 s,
      fun s ↦ ((2 * s 0 + s 1 - 2 : ℝ) : EReal) + charIndicator ex1ConjPiece7 s]
    (⨆ i : Fin 7, TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) (conjOf i) x) =
      (ex1BiconjugateFun x : EReal) := by
  intro conjOf
  have h1 := fenchelConjugate_ex1ConjPiece1_eq hx
  have h2 := fenchelConjugate_ex1ConjPiece2_eq hx
  have h3 := fenchelConjugate_ex1ConjPiece3_eq hx
  have h4 := fenchelConjugate_ex1ConjPiece4_eq hx
  have h5 := fenchelConjugate_ex1ConjPiece5_eq hx
  have h6 := fenchelConjugate_ex1ConjPiece6_eq hx
  have h7 := fenchelConjugate_ex1ConjPiece7_eq hx
  have h0_le : (0 : ℝ) ≤ ex1BiconjugateFun x := zero_le_ex1BiconjugateFun hx
  have hb3_le : ex1Table5B3 x ≤ ex1BiconjugateFun x := by
    rw [ex1Table5B3_apply]; exact table5_b3_le_ex1BiconjugateFun hx
  have hb4_le : ex1Table5B4 x ≤ ex1BiconjugateFun x := ex1_b4_le_biconjugate hx
  refine le_antisymm (iSup_le fun i ↦ ?_) ?_
  · fin_cases i
    · change TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun s ↦ ((2 * s 0 : ℝ) : EReal) + charIndicator ex1ConjPiece1 s) x ≤ _
      rw [h1, EReal.coe_le_coe_iff]
      split_ifs with hsum
      · rw [ex1Table5B2_eq_ite, ex1BiconjugateFun_apply, ite_eq_left hsum]
      · rw [ex1Table5B3_apply, ex1BiconjugateFun_apply, ite_eq_right hsum]; linarith
    · change TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun s ↦ ((2 * s 0 : ℝ) : EReal) + charIndicator ex1ConjPiece2 s) x ≤ _
      rw [h2, EReal.coe_le_coe_iff]
      exact max_le hb3_le hb4_le
    · change TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun s ↦ ((2 * s 0 : ℝ) : EReal) + charIndicator ex1ConjPiece3 s) x ≤ _
      rw [h3, ex1Table5B1_apply, EReal.coe_le_coe_iff]; exact h0_le
    · change TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun s ↦ ((0 : ℝ) : EReal) + charIndicator ex1ConjPiece4 s) x ≤ _
      rw [h4, ex1Table5B1_apply, EReal.coe_le_coe_iff]; exact h0_le
    · change TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun s ↦ (bilinearEdgeConjParabolic 1 0 s : EReal) + charIndicator ex1ConjPiece5 s) x ≤ _
      rw [h5, EReal.coe_le_coe_iff]
      split_ifs with hsum
      · rw [ex1Table5B2_eq_ite, ex1BiconjugateFun_apply, ite_eq_left hsum]
      · rw [ex1Table5B3_apply, ex1BiconjugateFun_apply, ite_eq_right hsum]; linarith
    · change TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun s ↦ ((s 0 + s 1 - 1 : ℝ) : EReal) + charIndicator ex1ConjPiece6 s) x ≤ _
      rw [h6, EReal.coe_le_coe_iff]
      exact max_le hb3_le hb4_le
    · change TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun s ↦ ((2 * s 0 + s 1 - 2 : ℝ) : EReal) + charIndicator ex1ConjPiece7 s) x ≤ _
      rw [h7, EReal.coe_le_coe_iff]; exact hb4_le
  · by_cases hsum : x 0 + x 1 ≤ 2
    · refine le_trans ?_ (le_iSup (fun i ↦
        TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) (conjOf i) x) 0)
      change _ ≤ TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun s ↦ ((2 * s 0 : ℝ) : EReal) + charIndicator ex1ConjPiece1 s) x
      rw [h1, EReal.coe_le_coe_iff, ite_eq_left hsum, ex1Table5B2_eq_ite, ex1BiconjugateFun_apply,
        ite_eq_left hsum]
    · refine le_trans ?_ (le_iSup (fun i ↦
        TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) (conjOf i) x) 6)
      change _ ≤ TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun s ↦ ((2 * s 0 + s 1 - 2 : ℝ) : EReal) + charIndicator ex1ConjPiece7 s) x
      rw [h7, ex1Table5B4_apply, EReal.coe_le_coe_iff, ex1BiconjugateFun_apply, ite_eq_right hsum]

end Papers.arxiv_2609_19343

end
