module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric L. Grinberg, Mehmet Z. Orhon, "A Wild
   Steiner-Lehmus Chase", arXiv:2601.15591 (v1), https://arxiv.org/abs/2601.15591, DOI:
   https://doi.org/10.1080/00255572.2025.2594896. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Geometry.Euclidean.Triangle
public import PaperLib.Geometry.Euclidean.AngleBisector

/-!
# Internal Angle Bisectors and Angle-Splitting Cevians

This module defines the internal angle bisector segment foot and length for a triangle in a
Euclidean affine space, together with generalized angle-splitting cevians constructed via
barycentric interpolation along the opposite side and characterized via the Law of Sines.

## Main declarations

- `Papers.arxiv_2601_15591.internalBisectorFoot`: the foot on segment `BC` of the internal angle
  bisector of `∠ B A C`, aliasing `EuclideanGeometry.angleBisectorPoint`.
- `Papers.arxiv_2601_15591.internalBisectorLength`: the length of the internal angle bisector
  segment from `A` to `BC`.
- `Papers.arxiv_2601_15591.angleDividingPoint`: the point on segment `BC` dividing `∠ B A C`
  into given positive angles `θ₁` and `θ₂` summing to `∠ B A C`.
- `Papers.arxiv_2601_15591.angle_internalBisectorFoot_left`,
  `Papers.arxiv_2601_15591.angle_internalBisectorFoot_right`,
  `Papers.arxiv_2601_15591.angle_internalBisectorFoot_eq`: the internal angle bisector halves
  `∠ B A C`.
- `Papers.arxiv_2601_15591.eq_internalBisectorFoot_of_sbtw_of_angle_eq`,
  `Papers.arxiv_2601_15591.existsUnique_internalBisectorFoot`: converse and unique-existence
  characterizations of `internalBisectorFoot`.
- `Papers.arxiv_2601_15591.angle_angleDividingPoint_left`,
  `Papers.arxiv_2601_15591.angle_angleDividingPoint_right`: `angleDividingPoint A B C θ₁ θ₂`
  subtends angles `θ₁` and `θ₂` at `A`.
- `Papers.arxiv_2601_15591.eq_angleDividingPoint_of_sbtw_of_angle_eq`,
  `Papers.arxiv_2601_15591.existsUnique_angleDividingPoint`: converse and unique-existence
  characterizations of `angleDividingPoint`.

## Source correspondence

- Compiled source `2023_08_21_steiner_lehmus_-grinberg_orhon.tex`
  (`arXiv:2601.15591v1`), Section 3 (`Proving The Steiner-Lehmus Theorem.`), lines 144–175 and
  225–236 (internal angle bisectors `ℓ`, `ℓ'` and angle-marking cevian `BD`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_15591

open scoped EuclideanGeometry
open AffineMap Real

section EuclideanBisector

variable {V : Type*} {P : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]

/-- The foot on segment `BC` of the internal angle bisector of `∠ B A C`, defined as an alias
for `EuclideanGeometry.angleBisectorPoint A B C`. -/
noncomputable abbrev internalBisectorFoot (A B C : P) : P :=
  EuclideanGeometry.angleBisectorPoint A B C

/-- Unfolding formula for `internalBisectorFoot`. -/
theorem internalBisectorFoot_def (A B C : P) :
    internalBisectorFoot A B C = AffineMap.lineMap B C (dist A B / (dist A B + dist A C)) :=
  EuclideanGeometry.angleBisectorPoint_def A B C

/-- The length of the internal angle bisector segment from vertex `A` to the opposite side
`BC`. -/
noncomputable def internalBisectorLength (A B C : P) : ℝ :=
  dist A (internalBisectorFoot A B C)

/-- Unfolding formula for `internalBisectorLength`. -/
theorem internalBisectorLength_def (A B C : P) :
    internalBisectorLength A B C = dist A (internalBisectorFoot A B C) := by
  rfl

/-- The point on segment `BC` dividing `∠ B A C` into angles `θ₁` and `θ₂` (where
`θ₁ + θ₂ = ∠ B A C`), constructed via the sine-weighted barycentric ratio
`dist A B * sin θ₁ / (dist A B * sin θ₁ + dist A C * sin θ₂)`. -/
noncomputable def angleDividingPoint (A B C : P) (θ₁ θ₂ : ℝ) : P :=
  lineMap B C (dist A B * Real.sin θ₁ / (dist A B * Real.sin θ₁ + dist A C * Real.sin θ₂))

/-- Unfolding formula for `angleDividingPoint`. -/
theorem angleDividingPoint_def (A B C : P) (θ₁ θ₂ : ℝ) :
    angleDividingPoint A B C θ₁ θ₂ =
      lineMap B C (dist A B * Real.sin θ₁ / (dist A B * Real.sin θ₁ + dist A C * Real.sin θ₂)) := by
  rfl

private lemma not_collinear_swap_left {A B C : P} (hABC : ¬Collinear ℝ ({A, B, C} : Set P)) :
    ¬Collinear ℝ ({B, A, C} : Set P) := by
  intro hBAC
  apply hABC
  have hset : ({A, B, C} : Set P) = {B, A, C} := by
    ext x
    simp [or_left_comm]
  rwa [hset]

private lemma not_collinear_swap_right {A B C : P} (hABC : ¬Collinear ℝ ({A, B, C} : Set P)) :
    ¬Collinear ℝ ({A, C, B} : Set P) := by
  intro hACB
  apply hABC
  have hset : ({A, B, C} : Set P) = {A, C, B} := by
    ext x
    simp [or_comm]
  rwa [hset]

private lemma ne_left_of_not_collinear {A B C : P} (hABC : ¬Collinear ℝ ({A, B, C} : Set P)) :
    B ≠ A := by
  intro h
  apply hABC
  rw [h, Set.insert_idem]
  exact collinear_pair ℝ A C

private lemma ne_right_of_not_collinear {A B C : P} (hABC : ¬Collinear ℝ ({A, B, C} : Set P)) :
    C ≠ A := by
  intro h
  apply hABC
  have hset : ({A, B, C} : Set P) = {A, B} := by
    ext x
    simp [h, or_comm]
  rw [hset]
  exact collinear_pair ℝ A B

private lemma base_ne_of_not_collinear {A B C : P} (hABC : ¬Collinear ℝ ({A, B, C} : Set P)) :
    B ≠ C := by
  intro h
  apply hABC
  have hset : ({A, B, C} : Set P) = {A, C} := by
    ext x
    simp [h]
  rw [hset]
  exact collinear_pair ℝ A C

private lemma not_collinear_of_sbtw_left {A B C D : P}
    (hABC : ¬Collinear ℝ ({A, B, C} : Set P)) (hD : Sbtw ℝ B D C) :
    ¬Collinear ℝ ({A, B, D} : Set P) := by
  intro hABD
  have hBD : B ≠ D := hD.left_ne
  have hBC : B ≠ C := hD.left_ne_right
  have hcol_BDC : Collinear ℝ ({B, D, C} : Set P) := hD.wbtw.collinear
  have hline_BD : line[ℝ, B, D] = affineSpan ℝ ({B, D, C} : Set P) :=
    hcol_BDC.affineSpan_eq_of_ne (Set.mem_insert B _)
      (Set.mem_insert_of_mem B (Set.mem_insert D _)) hBD
  have hline_BC : line[ℝ, B, C] = affineSpan ℝ ({B, D, C} : Set P) :=
    hcol_BDC.affineSpan_eq_of_ne (Set.mem_insert B _)
      (Set.mem_insert_of_mem B (Set.mem_insert_of_mem D (Set.mem_singleton C))) hBC
  have hmemA_BD : A ∈ line[ℝ, B, D] := by
    rw [hABD.affineSpan_eq_of_ne (Set.mem_insert_of_mem A (Set.mem_insert B _))
      (Set.mem_insert_of_mem A (Set.mem_insert_of_mem B (Set.mem_singleton D))) hBD]
    exact subset_affineSpan ℝ _ (Set.mem_insert A _)
  have hmemA_BC : A ∈ line[ℝ, B, C] := by
    rwa [hline_BC, ← hline_BD]
  apply hABC
  have hcol : Collinear ℝ (insert A ({B, C} : Set P)) :=
    (collinear_insert_iff_of_mem_affineSpan (by simpa using hmemA_BC)).mpr (collinear_pair ℝ B C)
  simpa using hcol

private lemma not_collinear_of_sbtw_right {A B C D : P}
    (hABC : ¬Collinear ℝ ({A, B, C} : Set P)) (hD : Sbtw ℝ B D C) :
    ¬Collinear ℝ ({A, D, C} : Set P) :=
  not_collinear_swap_right (not_collinear_of_sbtw_left (not_collinear_swap_right hABC) hD.symm)

private lemma sin_mul_sin_sub_sin_mul_sin_eq (u v w : ℝ) :
    Real.sin u * Real.sin w - Real.sin v * Real.sin (v + w - u) =
      Real.sin (v + w) * Real.sin (u - v) := by
  have h1 : v + w - u = (v + w) - u := rfl
  have h2 : w = (v + w) - v := by ring
  rw [h1, Real.sin_sub (v + w) u, Real.sin_sub u v]
  conv_lhs => rw [h2, Real.sin_sub (v + w) v]
  ring_nf

private lemma sbtw_lineMap_of_pos_of_pos {B C : P} (hBC : B ≠ C) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    Sbtw ℝ B (lineMap B C (a / (a + b))) C := by
  rw [sbtw_lineMap_iff]
  refine ⟨hBC, ?_, ?_⟩
  · exact div_pos ha (add_pos ha hb)
  · rw [div_lt_one (add_pos ha hb)]
    linarith

private lemma dist_left_lineMap_of_nonneg (B C : P) {t : ℝ} (ht : 0 ≤ t) :
    dist B (lineMap B C t) = t * dist B C := by
  rw [dist_comm, dist_eq_norm_vsub, AffineMap.lineMap_vsub_left, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg ht, ← dist_eq_norm_vsub, dist_comm]

private lemma dist_right_lineMap_of_le_one (B C : P) {t : ℝ} (ht : t ≤ 1) :
    dist C (lineMap B C t) = (1 - t) * dist B C := by
  rw [dist_eq_norm_vsub', AffineMap.lineMap_vsub_right, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr ht), ← dist_eq_norm_vsub', dist_comm]

private lemma law_of_sines_cevian_left (A B D : P) :
    Real.sin (∠ B A D) * dist A B = Real.sin (∠ A D B) * dist B D := by
  have h := EuclideanGeometry.sin_angle_mul_dist_eq_sin_angle_mul_dist D A B
  rwa [EuclideanGeometry.angle_comm D A B, EuclideanGeometry.angle_comm B D A] at h

private lemma law_of_sines_cevian_right (A C D : P) :
    Real.sin (∠ D A C) * dist A C = Real.sin (∠ A D C) * dist C D := by
  have h := EuclideanGeometry.sin_angle_mul_dist_eq_sin_angle_mul_dist D A C
  simpa [EuclideanGeometry.angle_comm] using h

private lemma angle_lineMap_ratio_eq {A B C : P} (hABC : ¬Collinear ℝ ({A, B, C} : Set P))
    {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (hsum : θ₁ + θ₂ = ∠ B A C) :
    ∠ B A (lineMap B C
      (dist A B * Real.sin θ₁ / (dist A B * Real.sin θ₁ + dist A C * Real.sin θ₂))) = θ₁ := by
  have hBAC : ¬Collinear ℝ ({B, A, C} : Set P) := not_collinear_swap_left hABC
  have hlt_BAC : ∠ B A C < π := EuclideanGeometry.angle_lt_pi_of_not_collinear hBAC
  have hsin₁ : 0 < Real.sin θ₁ := Real.sin_pos_of_pos_of_lt_pi hθ₁ (by linarith)
  have hsin₂ : 0 < Real.sin θ₂ := Real.sin_pos_of_pos_of_lt_pi hθ₂ (by linarith)
  have hAB : B ≠ A := ne_left_of_not_collinear hABC
  have hAC : C ≠ A := ne_right_of_not_collinear hABC
  have hBC : B ≠ C := base_ne_of_not_collinear hABC
  have hAB_pos : 0 < dist A B := dist_pos.mpr hAB.symm
  have hAC_pos : 0 < dist A C := dist_pos.mpr hAC.symm
  have ha : 0 < dist A B * Real.sin θ₁ := mul_pos hAB_pos hsin₁
  have hb : 0 < dist A C * Real.sin θ₂ := mul_pos hAC_pos hsin₂
  have hab : 0 < dist A B * Real.sin θ₁ + dist A C * Real.sin θ₂ := add_pos ha hb
  generalize hD_eq : lineMap B C
    (dist A B * Real.sin θ₁ / (dist A B * Real.sin θ₁ + dist A C * Real.sin θ₂)) = D
  have hD : Sbtw ℝ B D C := by
    rw [← hD_eq]
    exact sbtw_lineMap_of_pos_of_pos hBC ha hb
  have hABD : ¬Collinear ℝ ({A, B, D} : Set P) := not_collinear_of_sbtw_left hABC hD
  have hADC : ¬Collinear ℝ ({A, D, C} : Set P) := not_collinear_of_sbtw_right hABC hD
  have hang_sum : ∠ B A D + ∠ D A C = ∠ B A C :=
    EuclideanGeometry.angle_add_of_ne_of_ne hAB.symm hAC.symm hD.wbtw
  have hBDC_pi : ∠ B D C = π := hD.angle₁₂₃_eq_pi
  have hADB_add_ADC : ∠ A D B + ∠ A D C = π := by
    have hpi := InnerProductGeometry.angle_add_angle_eq_pi_of_angle_eq_pi (A -ᵥ D) hBDC_pi
    rw [EuclideanGeometry.angle_comm A D B, EuclideanGeometry.angle_comm A D C]
    exact hpi
  have hsin_D : Real.sin (∠ A D B) = Real.sin (∠ A D C) := by
    have : ∠ A D C = π - ∠ A D B := by linarith
    rw [this, Real.sin_pi_sub]
  have hlos1 : Real.sin (∠ B A D) * dist A B = Real.sin (∠ A D B) * dist B D :=
    law_of_sines_cevian_left A B D
  have hlos2 : Real.sin (∠ D A C) * dist A C = Real.sin (∠ A D C) * dist C D :=
    law_of_sines_cevian_right A C D
  have hdist_BD : dist B D =
      (dist A B * Real.sin θ₁ / (dist A B * Real.sin θ₁ + dist A C * Real.sin θ₂)) * dist B C := by
    rw [← hD_eq]
    exact dist_left_lineMap_of_nonneg B C (le_of_lt (div_pos ha hab))
  have hdist_CD : dist C D =
      (dist A C * Real.sin θ₂ / (dist A B * Real.sin θ₁ + dist A C * Real.sin θ₂)) * dist B C := by
    have h1t :
        1 - dist A B * Real.sin θ₁ / (dist A B * Real.sin θ₁ + dist A C * Real.sin θ₂) =
          dist A C * Real.sin θ₂ / (dist A B * Real.sin θ₁ + dist A C * Real.sin θ₂) := by
      field_simp [ne_of_gt hab]
      ring
    have htle : dist A B * Real.sin θ₁ / (dist A B * Real.sin θ₁ + dist A C * Real.sin θ₂) ≤ 1 := by
      rw [div_le_one hab]
      linarith
    rw [← hD_eq, dist_right_lineMap_of_le_one B C htle, h1t]
  have h1' : Real.sin (∠ B A D) * (dist A B * Real.sin θ₁ + dist A C * Real.sin θ₂) =
      Real.sin (∠ A D B) * Real.sin θ₁ * dist B C := by
    have h1 : Real.sin (∠ B A D) * dist A B =
        Real.sin (∠ A D B) *
          ((dist A B * Real.sin θ₁ / (dist A B * Real.sin θ₁ + dist A C * Real.sin θ₂)) *
            dist B C) := hdist_BD ▸ hlos1
    field_simp [ne_of_gt hab] at h1
    exact h1
  have h2' : Real.sin (∠ D A C) * (dist A B * Real.sin θ₁ + dist A C * Real.sin θ₂) =
      Real.sin (∠ A D B) * Real.sin θ₂ * dist B C := by
    have h2 : Real.sin (∠ D A C) * dist A C =
        Real.sin (∠ A D B) *
          ((dist A C * Real.sin θ₂ / (dist A B * Real.sin θ₁ + dist A C * Real.sin θ₂)) *
            dist B C) := by
      rw [hsin_D]
      exact hdist_CD ▸ hlos2
    field_simp [ne_of_gt hab] at h2
    exact h2
  have hcross : Real.sin (∠ B A D) * Real.sin θ₂ = Real.sin θ₁ * Real.sin (∠ D A C) := by
    apply mul_right_cancel₀ (ne_of_gt hab)
    calc
      Real.sin (∠ B A D) * Real.sin θ₂ * (dist A B * Real.sin θ₁ + dist A C * Real.sin θ₂)
          = (Real.sin (∠ B A D) * (dist A B * Real.sin θ₁ + dist A C * Real.sin θ₂)) *
              Real.sin θ₂ := by ring
      _ = (Real.sin (∠ A D B) * Real.sin θ₁ * dist B C) * Real.sin θ₂ := by rw [h1']
      _ = (Real.sin (∠ A D B) * Real.sin θ₂ * dist B C) * Real.sin θ₁ := by ring
      _ = (Real.sin (∠ D A C) * (dist A B * Real.sin θ₁ + dist A C * Real.sin θ₂)) *
            Real.sin θ₁ := by rw [← h2']
      _ = Real.sin θ₁ * Real.sin (∠ D A C) *
            (dist A B * Real.sin θ₁ + dist A C * Real.sin θ₂) := by ring
  have hDAC_eq : ∠ D A C = ∠ B A C - ∠ B A D := by linarith
  have hsin_diff_zero : Real.sin (∠ B A C) * Real.sin (∠ B A D - θ₁) = 0 := by
    have hid := sin_mul_sin_sub_sin_mul_sin_eq (∠ B A D) θ₁ θ₂
    rw [hsum, ← hDAC_eq] at hid
    linarith
  have hsin_BAC_pos : 0 < Real.sin (∠ B A C) :=
    Real.sin_pos_of_pos_of_lt_pi (EuclideanGeometry.angle_pos_of_not_collinear hBAC) hlt_BAC
  have hsin_zero : Real.sin (∠ B A D - θ₁) = 0 :=
    (mul_eq_zero.mp hsin_diff_zero).resolve_left (ne_of_gt hsin_BAC_pos)
  have hBAD_pos : 0 < ∠ B A D :=
    EuclideanGeometry.angle_pos_of_not_collinear (not_collinear_swap_left hABD)
  have hDAC_pos : 0 < ∠ D A C :=
    EuclideanGeometry.angle_pos_of_not_collinear (not_collinear_swap_left hADC)
  have hBAD_lt : ∠ B A D < θ₁ + θ₂ := by linarith
  have hbound1 : -π < ∠ B A D - θ₁ := by linarith
  have hbound2 : ∠ B A D - θ₁ < π := by linarith
  have hdiff_zero : ∠ B A D - θ₁ = 0 :=
    Real.sin_eq_zero_iff_of_lt_of_lt hbound1 hbound2 |>.mp hsin_zero
  linarith

/-- For non-collinear `A, B, C`, `angleDividingPoint A B C θ₁ θ₂` lies strictly between `B`
and `C`. -/
theorem sbtw_angleDividingPoint {A B C : P} (hABC : ¬Collinear ℝ ({A, B, C} : Set P))
    {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (hsum : θ₁ + θ₂ = ∠ B A C) :
    Sbtw ℝ B (angleDividingPoint A B C θ₁ θ₂) C := by
  have hBAC : ¬Collinear ℝ ({B, A, C} : Set P) := not_collinear_swap_left hABC
  have hlt : ∠ B A C < π := EuclideanGeometry.angle_lt_pi_of_not_collinear hBAC
  have ha : 0 < dist A B * Real.sin θ₁ :=
    mul_pos (dist_pos.mpr (ne_left_of_not_collinear hABC).symm)
      (Real.sin_pos_of_pos_of_lt_pi hθ₁ (by linarith))
  have hb : 0 < dist A C * Real.sin θ₂ :=
    mul_pos (dist_pos.mpr (ne_right_of_not_collinear hABC).symm)
      (Real.sin_pos_of_pos_of_lt_pi hθ₂ (by linarith))
  exact sbtw_lineMap_of_pos_of_pos (base_ne_of_not_collinear hABC) ha hb

/-- The angle `∠ B A (angleDividingPoint A B C θ₁ θ₂)` equals `θ₁`. -/
theorem angle_angleDividingPoint_left {A B C : P} (hABC : ¬Collinear ℝ ({A, B, C} : Set P))
    {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (hsum : θ₁ + θ₂ = ∠ B A C) :
    ∠ B A (angleDividingPoint A B C θ₁ θ₂) = θ₁ :=
  angle_lineMap_ratio_eq hABC hθ₁ hθ₂ hsum

/-- The angle `∠ (angleDividingPoint A B C θ₁ θ₂) A C` equals `θ₂`. -/
theorem angle_angleDividingPoint_right {A B C : P} (hABC : ¬Collinear ℝ ({A, B, C} : Set P))
    {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (hsum : θ₁ + θ₂ = ∠ B A C) :
    ∠ (angleDividingPoint A B C θ₁ θ₂) A C = θ₂ := by
  have hD : Sbtw ℝ B (angleDividingPoint A B C θ₁ θ₂) C :=
    sbtw_angleDividingPoint hABC hθ₁ hθ₂ hsum
  have hAB : A ≠ B := (ne_left_of_not_collinear hABC).symm
  have hAC : A ≠ C := (ne_right_of_not_collinear hABC).symm
  have hang_sum : ∠ B A (angleDividingPoint A B C θ₁ θ₂) +
      ∠ (angleDividingPoint A B C θ₁ θ₂) A C = ∠ B A C :=
    EuclideanGeometry.angle_add_of_ne_of_ne hAB hAC hD.wbtw
  rw [angle_angleDividingPoint_left hABC hθ₁ hθ₂ hsum] at hang_sum
  linarith

/-- Any point `D` strictly between `B` and `C` with `∠ B A D = θ₁` equals
`angleDividingPoint A B C θ₁ θ₂`. -/
theorem eq_angleDividingPoint_of_sbtw_of_angle_eq {A B C D : P}
    (hABC : ¬Collinear ℝ ({A, B, C} : Set P)) {θ₁ θ₂ : ℝ}
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (hsum : θ₁ + θ₂ = ∠ B A C)
    (hD : Sbtw ℝ B D C) (hang : ∠ B A D = θ₁) :
    D = angleDividingPoint A B C θ₁ θ₂ := by
  obtain ⟨t, ⟨ht0, ht1⟩, hDt⟩ := hD.wbtw
  have hBAC : ¬Collinear ℝ ({B, A, C} : Set P) := not_collinear_swap_left hABC
  have hlt_BAC : ∠ B A C < π := EuclideanGeometry.angle_lt_pi_of_not_collinear hBAC
  have hsin₁ : 0 < Real.sin θ₁ := Real.sin_pos_of_pos_of_lt_pi hθ₁ (by linarith)
  have hsin₂ : 0 < Real.sin θ₂ := Real.sin_pos_of_pos_of_lt_pi hθ₂ (by linarith)
  have hAB_pos : 0 < dist A B := dist_pos.mpr (ne_left_of_not_collinear hABC).symm
  have hAC_pos : 0 < dist A C := dist_pos.mpr (ne_right_of_not_collinear hABC).symm
  have hab : 0 < dist A B * Real.sin θ₁ + dist A C * Real.sin θ₂ :=
    add_pos (mul_pos hAB_pos hsin₁) (mul_pos hAC_pos hsin₂)
  have hang_sum : ∠ B A D + ∠ D A C = ∠ B A C :=
    EuclideanGeometry.angle_add_of_ne_of_ne
      (ne_left_of_not_collinear hABC).symm (ne_right_of_not_collinear hABC).symm hD.wbtw
  have hang₂ : ∠ D A C = θ₂ := by linarith
  have hADB_add_ADC : ∠ A D B + ∠ A D C = π := by
    have hpi :=
      InnerProductGeometry.angle_add_angle_eq_pi_of_angle_eq_pi (A -ᵥ D) hD.angle₁₂₃_eq_pi
    rw [EuclideanGeometry.angle_comm A D B, EuclideanGeometry.angle_comm A D C]
    exact hpi
  have hsin_D : Real.sin (∠ A D B) = Real.sin (∠ A D C) := by
    have : ∠ A D C = π - ∠ A D B := by linarith
    rw [this, Real.sin_pi_sub]
  have hdist_BD : dist B D = t * dist B C := by
    rw [← hDt]
    exact dist_left_lineMap_of_nonneg B C ht0
  have hdist_CD : dist C D = (1 - t) * dist B C := by
    rw [← hDt]
    exact dist_right_lineMap_of_le_one B C ht1
  have h1 : Real.sin θ₁ * dist A B = Real.sin (∠ A D C) * (t * dist B C) := by
    have hlos := law_of_sines_cevian_left A B D
    rwa [hang, hsin_D, hdist_BD] at hlos
  have h2 : Real.sin θ₂ * dist A C = Real.sin (∠ A D C) * ((1 - t) * dist B C) := by
    have hlos := law_of_sines_cevian_right A C D
    rwa [hang₂, hdist_CD] at hlos
  have hk : Real.sin (∠ A D C) * dist B C =
      dist A B * Real.sin θ₁ + dist A C * Real.sin θ₂ := by
    calc
      Real.sin (∠ A D C) * dist B C
          = Real.sin (∠ A D C) * (t * dist B C) +
              Real.sin (∠ A D C) * ((1 - t) * dist B C) := by ring
      _ = Real.sin θ₁ * dist A B + Real.sin θ₂ * dist A C := by rw [← h1, ← h2]
      _ = dist A B * Real.sin θ₁ + dist A C * Real.sin θ₂ := by ring
  have ht_mul : t * (dist A B * Real.sin θ₁ + dist A C * Real.sin θ₂) =
      dist A B * Real.sin θ₁ := by
    calc
      t * (dist A B * Real.sin θ₁ + dist A C * Real.sin θ₂)
          = t * (Real.sin (∠ A D C) * dist B C) := by rw [hk]
      _ = Real.sin (∠ A D C) * (t * dist B C) := by ring
      _ = Real.sin θ₁ * dist A B := h1.symm
      _ = dist A B * Real.sin θ₁ := by ring
  have ht_eq : t = dist A B * Real.sin θ₁ /
      (dist A B * Real.sin θ₁ + dist A C * Real.sin θ₂) :=
    (eq_div_iff hab.ne').mpr ht_mul
  rw [← hDt, angleDividingPoint_def, ht_eq]

/-- For non-collinear `A, B, C` and positive angles `θ₁, θ₂` summing to `∠ B A C`, there exists
a unique point `D` strictly between `B` and `C` such that `∠ B A D = θ₁`. -/
theorem existsUnique_angleDividingPoint {A B C : P}
    (hABC : ¬Collinear ℝ ({A, B, C} : Set P)) {θ₁ θ₂ : ℝ}
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (hsum : θ₁ + θ₂ = ∠ B A C) :
    ∃! D : P, Sbtw ℝ B D C ∧ ∠ B A D = θ₁ :=
  ⟨angleDividingPoint A B C θ₁ θ₂,
    ⟨sbtw_angleDividingPoint hABC hθ₁ hθ₂ hsum,
      angle_angleDividingPoint_left hABC hθ₁ hθ₂ hsum⟩,
    fun _ ⟨hD, hang⟩ ↦ eq_angleDividingPoint_of_sbtw_of_angle_eq hABC hθ₁ hθ₂ hsum hD hang⟩

/-- For non-collinear `A, B, C`, `internalBisectorFoot A B C` lies strictly between `B`
and `C`. -/
theorem sbtw_internalBisectorFoot {A B C : P} (hABC : ¬Collinear ℝ ({A, B, C} : Set P)) :
    Sbtw ℝ B (internalBisectorFoot A B C) C :=
  EuclideanGeometry.sbtw_angleBisectorPoint_of_not_collinear hABC

/-- `internalBisectorFoot A B C` lies weakly between `B` and `C`. -/
theorem wbtw_internalBisectorFoot (A B C : P) :
    Wbtw ℝ B (internalBisectorFoot A B C) C :=
  EuclideanGeometry.wbtw_angleBisectorPoint A B C

/-- The internal angle bisector foot on `BC` is distinct from `B`. -/
theorem internalBisectorFoot_ne_left {A B C : P} (hABC : ¬Collinear ℝ ({A, B, C} : Set P)) :
    internalBisectorFoot A B C ≠ B :=
  (sbtw_internalBisectorFoot hABC).ne_left

/-- The internal angle bisector foot on `BC` is distinct from `C`. -/
theorem internalBisectorFoot_ne_right {A B C : P} (hABC : ¬Collinear ℝ ({A, B, C} : Set P)) :
    internalBisectorFoot A B C ≠ C :=
  (sbtw_internalBisectorFoot hABC).ne_right

/-- The internal angle bisector foot on `BC` is distinct from `A`. -/
theorem internalBisectorFoot_ne_apex {A B C : P} (hABC : ¬Collinear ℝ ({A, B, C} : Set P)) :
    internalBisectorFoot A B C ≠ A := by
  have h1 : ¬Collinear ℝ ({A, B, internalBisectorFoot A B C} : Set P) :=
    not_collinear_of_sbtw_left hABC (sbtw_internalBisectorFoot hABC)
  intro h
  apply h1
  have hset : ({A, B, internalBisectorFoot A B C} : Set P) = {A, B} := by
    ext x
    simp [h, or_comm]
  rw [hset]
  exact collinear_pair ℝ A B

/-- The internal angle bisector segment has strictly positive length. -/
theorem internalBisectorLength_pos {A B C : P} (hABC : ¬Collinear ℝ ({A, B, C} : Set P)) :
    0 < internalBisectorLength A B C :=
  dist_pos.mpr (internalBisectorFoot_ne_apex hABC).symm

/-- The left sub-triangle `△ A B F` formed by the internal bisector foot `F` is
non-collinear. -/
theorem not_collinear_left_bisector {A B C : P} (hABC : ¬Collinear ℝ ({A, B, C} : Set P)) :
    ¬Collinear ℝ ({A, B, internalBisectorFoot A B C} : Set P) :=
  not_collinear_of_sbtw_left hABC (sbtw_internalBisectorFoot hABC)

/-- The right sub-triangle `△ A F C` formed by the internal bisector foot `F` is
non-collinear. -/
theorem not_collinear_right_bisector {A B C : P} (hABC : ¬Collinear ℝ ({A, B, C} : Set P)) :
    ¬Collinear ℝ ({A, internalBisectorFoot A B C, C} : Set P) :=
  not_collinear_of_sbtw_right hABC (sbtw_internalBisectorFoot hABC)

/-- The left angle `∠ B A (internalBisectorFoot A B C)` equals half of `∠ B A C`. -/
theorem angle_internalBisectorFoot_left {A B C : P} (hABC : ¬Collinear ℝ ({A, B, C} : Set P)) :
    ∠ B A (internalBisectorFoot A B C) = ∠ B A C / 2 :=
  EuclideanGeometry.angle_angleBisectorPoint_left hABC

/-- The right angle `∠ (internalBisectorFoot A B C) A C` equals half of `∠ B A C`. -/
theorem angle_internalBisectorFoot_right {A B C : P} (hABC : ¬Collinear ℝ ({A, B, C} : Set P)) :
    ∠ (internalBisectorFoot A B C) A C = ∠ B A C / 2 :=
  EuclideanGeometry.angle_angleBisectorPoint_right hABC

/-- The internal angle bisector foot divides `∠ B A C` into two equal angles. -/
theorem angle_internalBisectorFoot_eq {A B C : P} (hABC : ¬Collinear ℝ ({A, B, C} : Set P)) :
    ∠ B A (internalBisectorFoot A B C) = ∠ (internalBisectorFoot A B C) A C :=
  EuclideanGeometry.angle_angleBisectorPoint_eq hABC

/-- Any point `D` strictly between `B` and `C` satisfying `∠ B A D = ∠ D A C` equals
`internalBisectorFoot A B C`. -/
theorem eq_internalBisectorFoot_of_sbtw_of_angle_eq {A B C D : P}
    (hABC : ¬Collinear ℝ ({A, B, C} : Set P)) (hD : Sbtw ℝ B D C)
    (hang : ∠ B A D = ∠ D A C) :
    D = internalBisectorFoot A B C :=
  EuclideanGeometry.eq_angleBisectorPoint_of_sbtw_of_angle_eq hABC hD hang

/-- For non-collinear `A, B, C`, there exists a unique point `D` strictly between `B` and `C`
satisfying `∠ B A D = ∠ D A C`. -/
theorem existsUnique_internalBisectorFoot {A B C : P}
    (hABC : ¬Collinear ℝ ({A, B, C} : Set P)) :
    ∃! D : P, Sbtw ℝ B D C ∧ ∠ B A D = ∠ D A C :=
  EuclideanGeometry.existsUnique_angleBisectorPoint hABC

end EuclideanBisector

end Papers.arxiv_2601_15591
