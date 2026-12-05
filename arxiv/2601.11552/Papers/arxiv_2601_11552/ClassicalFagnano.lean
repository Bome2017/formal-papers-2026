module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Triloki Nath and Manohar Choudhary, "Minimal Perimeter Triangle in Nonconvex Quadrangle:
Generalized Fagnano Problem", arXiv:2601.11552, https://arxiv.org/abs/2601.11552. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2601_11552/README.md. -/

public import Papers.arxiv_2601_11552.QuadrangleDefs

import Mathlib.Geometry.Euclidean.Triangle

/-!
# Classical Fagnano Problem, Fejér's Reflection Proof, and Upper Bounds (`arXiv:2601.11552`)

Formalization of Fejér's reflection solution to the classical Fagnano problem, its uniqueness
characterization, the upper bound on the minimal orthic perimeter, and the non-acute / collinear
boundary remarks in general real inner-product affine spaces:

* **Fejér's reflection geometry**: `dist_reflection_lines_eq_two_mul_sin_angle` establishes
  `dist (reflection line[ℝ, A, B] Z) (reflection line[ℝ, A, C] Z) =
  2 * Real.sin (∠ B A C) * dist A Z` for every `Z ∈ affineSpan ℝ {A, B, C}` when `A ≠ B` and
  `A ≠ C`. For acute `△ABC`, `orthic_reflection_vsub_left`, `orthic_reflection_vsub_right`,
  `orthic_reflection_sbtw_left`, `orthic_reflection_sbtw_right`,
  `orthic_reflection_dist_eq_perimeter`, and `orthic_perimeter_eq_two_mul_sin_mul_height` show
  that the two reflections of `orthicFoot A B C` are collinear with `orthicFoot C A B` and
  `orthicFoot B C A` in order, with distance equal to the orthic perimeter
  `2 * Real.sin (∠ B A C) * dist A (orthicFoot A B C)`.
* **Classical Fagnano theorem**: `classicalFagnano_of_mem_lines`, `classicalFagnanoTheorem`,
  `classicalFagnanoTheorem_simplex` (on `Affine.Triangle` / `Affine.Simplex.AcuteAngled` /
  `Affine.Simplex.altitudeFoot`), and `classicalFagnano_fixed_base` prove minimality and
  uniqueness of the orthic triangle among triangles on the side lines or inscribed in an acute
  triangle.
* **Upper bounds on the orthic perimeter**: `orthic_perimeter_lt_two_mul_height`,
  `orthic_perimeter_lt_two_mul_sides`, and `orthic_perimeter_lt_two_mul_min`.
* **Degenerate non-acute and collinear boundary cases**: `classicalFagnano_nonacute_at_A`,
  `collinearQuadrangle_fagnano_acute`, `collinearQuadrangle_fagnano_nonacute_A`,
  `collinearQuadrangle_nonacute_A_attained`, and `collinearQuadrangle_fagnano_nonacute`.

## Main declarations

* `Papers.arxiv_2601_11552.dist_reflection_lines_eq_two_mul_sin_angle`
* `Papers.arxiv_2601_11552.orthic_reflection_vsub_left`, `orthic_reflection_vsub_right`
* `Papers.arxiv_2601_11552.orthic_reflection_sbtw_left`, `orthic_reflection_sbtw_right`
* `Papers.arxiv_2601_11552.orthic_reflection_dist_eq_perimeter`
* `Papers.arxiv_2601_11552.orthic_perimeter_eq_two_mul_sin_mul_height`
* `Papers.arxiv_2601_11552.classicalFagnano_of_mem_lines`,
  `Papers.arxiv_2601_11552.classicalFagnanoTheorem`,
  `Papers.arxiv_2601_11552.classicalFagnanoTheorem_simplex`,
  `Papers.arxiv_2601_11552.classicalFagnano_fixed_base`
* `Papers.arxiv_2601_11552.orthic_perimeter_lt_two_mul_height`,
  `Papers.arxiv_2601_11552.orthic_perimeter_lt_two_mul_sides`,
  `Papers.arxiv_2601_11552.orthic_perimeter_lt_two_mul_min`
* `Papers.arxiv_2601_11552.classicalFagnano_nonacute_at_A`,
  `Papers.arxiv_2601_11552.IsCollinearAcuteQuadrangle.orthic_isAdmissible`,
  `Papers.arxiv_2601_11552.collinearQuadrangle_fagnano_acute`,
  `Papers.arxiv_2601_11552.collinearQuadrangle_fagnano_nonacute_A`,
  `Papers.arxiv_2601_11552.collinearQuadrangle_nonacute_A_attained`,
  `Papers.arxiv_2601_11552.collinearQuadrangle_fagnano_nonacute`

## Source correspondence

Formalizes the classical Fagnano theory of `FNC_Final_Draft.tex`:
* Theorem `\label{classicalFagnanoTheorem}` (Section 2, lines 96-98):
  `classicalFagnano_of_mem_lines`, `classicalFagnanoTheorem`,
  `classicalFagnanoTheorem_simplex`, `classicalFagnano_fixed_base`.
* Non-acute degenerate remark (Section 2, line 101): `classicalFagnano_nonacute_at_A`.
* Collinear boundary remark $\angle BCD = 180^\circ$ (Section 3, lines 151-154):
  `IsCollinearAcuteQuadrangle.orthic_isAdmissible`, `collinearQuadrangle_fagnano_acute`,
  `collinearQuadrangle_fagnano_nonacute_A`, `collinearQuadrangle_nonacute_A_attained`,
  `collinearQuadrangle_fagnano_nonacute`.
* Lemma `\label{lemma01}` (Section 4, lines 250-287): `orthic_perimeter_lt_two_mul_height`,
  `orthic_perimeter_lt_two_mul_sides`, `orthic_perimeter_lt_two_mul_min`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_11552

open EuclideanGeometry
open scoped Real EuclideanGeometry RealInnerProductSpace

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-! ### Helper Lemmas -/

private lemma vsub_mem_span_pair_of_mem_affineSpan_triple {A B C Z : P}
    (hZ : Z ∈ affineSpan ℝ ({A, B, C} : Set P)) :
    ∃ a b : ℝ, a • (B -ᵥ A) + b • (C -ᵥ A) = Z -ᵥ A := by
  have hdir : Z -ᵥ A ∈ vectorSpan ℝ ({A, B, C} : Set P) := by
    rw [← _root_.direction_affineSpan]
    exact AffineSubspace.vsub_mem_direction hZ (subset_affineSpan ℝ _ (by simp))
  rw [vectorSpan_eq_span_vsub_set_right ℝ (Set.mem_insert A _), Set.image_insert_eq,
    Set.image_pair, vsub_self, Submodule.span_insert_zero, Submodule.mem_span_pair] at hdir
  exact hdir

private lemma submodule_reflection_congr {K₁ K₂ : Submodule ℝ V}
    [K₁.HasOrthogonalProjection] [K₂.HasOrthogonalProjection] (h : K₁ = K₂) (x : V) :
    K₁.reflection x = K₂.reflection x := by
  subst h; rfl

private lemma reflection_line_vsub_apply (A B Z : P) :
    reflection line[ℝ, A, B] Z -ᵥ A =
      (2 : ℝ) • (⟪B -ᵥ A, Z -ᵥ A⟫ / ‖B -ᵥ A‖ ^ 2) • (B -ᵥ A) - (Z -ᵥ A) := by
  rw [reflection_apply_of_mem _ _ (left_mem_affineSpan_pair ℝ A B), vadd_vsub]
  have hdir : line[ℝ, A, B].direction = ℝ ∙ (B -ᵥ A) := by
    rw [_root_.direction_affineSpan, vectorSpan_pair_rev]
  rw [submodule_reflection_congr hdir, Submodule.reflection_singleton_apply, two_smul, two_smul]
  simp only [RCLike.ofReal_real_eq_id, id_eq]

private lemma wbtw_of_dist_eq_add_dist {x y z : P} (h : dist x z = dist x y + dist y z) :
    Wbtw ℝ x y z := by
  by_cases hxy : x = y
  · subst hxy; exact wbtw_self_left ℝ x z
  by_cases hzy : z = y
  · subst hzy; exact wbtw_self_right ℝ x z
  have hpi : ∠ x y z = π := by
    rw [dist_comm y z] at h
    exact (dist_eq_add_dist_iff_angle_eq_pi hxy hzy).mp h
  exact (angle_eq_pi_iff_sbtw.mp hpi).wbtw

private lemma not_mem_line_ab_of_orthic_right {A B C : P} (h : IsAcuteTriangle A B C)
    (hmem : orthicFoot B C A ∈ line[ℝ, A, B]) : False := by
  have hsbtw : Sbtw ℝ C (orthicFoot B C A) A := h.rotate.sbtw_orthicFoot
  have hC : C ∈ line[ℝ, A, B] :=
    AffineSubspace.right_mem_of_wbtw hsbtw.symm.wbtw (left_mem_affineSpan_pair ℝ A B)
      hmem hsbtw.right_ne
  exact h.not_collinear (by
    rw [show ({A, B, C} : Set P) = {C, A, B} by ext x; simp; tauto]
    exact collinear_insert_of_mem_affineSpan_pair hC)

private lemma two_mul_norm_le_of_inner_nonpos {x y z : V} (hxy : ⟪x, y⟫ ≤ 0) :
    2 * ‖z‖ ≤ ‖z - x‖ + ‖x - y‖ + ‖z - y‖ := by
  have hsq : ‖x + y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real]
    linarith
  have hxy_le : ‖x + y‖ ≤ ‖x - y‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have htri : ‖(z - x) + (z - y) + (x + y)‖ ≤ ‖z - x‖ + ‖z - y‖ + ‖x + y‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have hid : (z - x) + (z - y) + (x + y) = (2 : ℝ) • z := by module
  rw [hid, norm_smul, Real.norm_of_nonneg (by norm_num)] at htri
  linarith

/-! ### Fejér's Reflection Geometry -/

section FejerReflection

/-- Distance between the reflections of a point `Z ∈ affineSpan ℝ {A, B, C}` across the lines
`line[ℝ, A, B]` and `line[ℝ, A, C]`:
`dist (reflection line[ℝ, A, B] Z) (reflection line[ℝ, A, C] Z) =
  2 * Real.sin (∠ B A C) * dist A Z`. -/
theorem dist_reflection_lines_eq_two_mul_sin_angle {A B C Z : P}
    (hab : A ≠ B) (hac : A ≠ C) (hZ : Z ∈ affineSpan ℝ ({A, B, C} : Set P)) :
    dist (reflection line[ℝ, A, B] Z) (reflection line[ℝ, A, C] Z) =
      2 * Real.sin (∠ B A C) * dist A Z := by
  set u : V := B -ᵥ A
  set v : V := C -ᵥ A
  set z : V := Z -ᵥ A
  have hu : u ≠ 0 := vsub_ne_zero.mpr hab.symm
  have hv : v ≠ 0 := vsub_ne_zero.mpr hac.symm
  have hU : ⟪u, u⟫ ≠ 0 := inner_self_ne_zero.mpr hu
  have hV : ⟪v, v⟫ ≠ 0 := inner_self_ne_zero.mpr hv
  obtain ⟨α, β, hαβ⟩ := vsub_mem_span_pair_of_mem_affineSpan_triple hZ
  have hsin_nn : 0 ≤ Real.sin (∠ B A C) :=
    InnerProductGeometry.sin_angle_nonneg u v
  have hrhs_nn : 0 ≤ 2 * Real.sin (∠ B A C) * dist A Z :=
    mul_nonneg (mul_nonneg (by norm_num) hsin_nn) dist_nonneg
  refine (sq_eq_sq₀ dist_nonneg hrhs_nn).mp ?_
  have hdiff : reflection line[ℝ, A, B] Z -ᵥ reflection line[ℝ, A, C] Z =
      (2 : ℝ) • ((⟪u, z⟫ / ⟪u, u⟫) • u - (⟪v, z⟫ / ⟪v, v⟫) • v) := by
    rw [← vsub_sub_vsub_cancel_right _ _ A, reflection_line_vsub_apply,
      reflection_line_vsub_apply]
    simp only [u, v, z, ← real_inner_self_eq_norm_sq]
    module
  have hlhs : dist (reflection line[ℝ, A, B] Z) (reflection line[ℝ, A, C] Z) ^ 2 =
      4 * ⟪(⟪u, z⟫ / ⟪u, u⟫) • u - (⟪v, z⟫ / ⟪v, v⟫) • v,
        (⟪u, z⟫ / ⟪u, u⟫) • u - (⟪v, z⟫ / ⟪v, v⟫) • v⟫ := by
    rw [dist_eq_norm_vsub V, hdiff, norm_smul, Real.norm_of_nonneg (by norm_num),
      mul_pow, ← real_inner_self_eq_norm_sq]
    norm_num
  have hcos : Real.cos (∠ B A C) ^ 2 = ⟪u, v⟫ ^ 2 / (⟪u, u⟫ * ⟪v, v⟫) := by
    change Real.cos (InnerProductGeometry.angle u v) ^ 2 = _
    rw [InnerProductGeometry.cos_angle, div_pow, mul_pow,
      ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  have hrhs : (2 * Real.sin (∠ B A C) * dist A Z) ^ 2 =
      4 * (1 - ⟪u, v⟫ ^ 2 / (⟪u, u⟫ * ⟪v, v⟫)) * ⟪z, z⟫ := by
    have hsin_sq : Real.sin (∠ B A C) ^ 2 = 1 - Real.cos (∠ B A C) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (∠ B A C)]
    rw [mul_pow, mul_pow, hsin_sq, hcos, dist_eq_norm_vsub' V A Z,
      ← real_inner_self_eq_norm_sq]
    ring
  have hz_eq : z = α • u + β • v := hαβ.symm
  rw [hlhs, hrhs, hz_eq]
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm v u]
  field_simp [hU, hV]
  ring

private lemma orthic_reflection_vsub_left_exact {A B C : P} (h : IsAcuteTriangle A B C) :
    let α := ⟪B -ᵥ A, C -ᵥ A⟫
    let β := ⟪A -ᵥ B, C -ᵥ B⟫
    let γ := ⟪A -ᵥ C, B -ᵥ C⟫
    let r₁ := (β * (α + γ)) / (α * (β + γ))
    0 < r₁ ∧
      orthicFoot C A B -ᵥ reflection line[ℝ, A, B] (orthicFoot A B C) =
        r₁ • (orthicFoot B C A -ᵥ orthicFoot C A B) := by
  intro α β γ r₁
  obtain ⟨hα, hβ, hγ⟩ := isAcuteTriangle_iff_inner_pos.mp h
  have hr₁_pos : 0 < r₁ := by dsimp [r₁]; positivity
  refine ⟨hr₁_pos, ?_⟩
  set u : V := B -ᵥ A
  set v : V := C -ᵥ A
  have huu : ‖u‖ ^ 2 = α + β := by
    have hβeq : β = ‖u‖ ^ 2 - α := by
      dsimp [α, β, u, v]
      rw [← real_inner_self_eq_norm_sq, ← neg_vsub_eq_vsub_rev B A,
        show C -ᵥ B = v - u from (vsub_sub_vsub_cancel_right C B A).symm,
        inner_neg_left, inner_sub_right, real_inner_comm]
      ring
    linarith
  have hvv : ‖v‖ ^ 2 = α + γ := by
    have hγeq : γ = ‖v‖ ^ 2 - α := by
      dsimp [α, γ, u, v]
      rw [← real_inner_self_eq_norm_sq, ← neg_vsub_eq_vsub_rev C A,
        show B -ᵥ C = u - v from (vsub_sub_vsub_cancel_right B C A).symm,
        inner_neg_left, inner_sub_right, real_inner_comm]
      ring
    linarith
  have hcb : ‖C -ᵥ B‖ ^ 2 = β + γ := by
    rw [show C -ᵥ B = v - u from (vsub_sub_vsub_cancel_right C B A).symm,
      ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, huu, hvv]
    dsimp [α, u, v]
    rw [real_inner_comm (C -ᵥ A) (B -ᵥ A)]
    ring
  have hP₃ : orthicFoot C A B -ᵥ A = (α / (α + β)) • u := by
    rw [orthicFoot_eq_lineMap, AffineMap.lineMap_apply, vadd_vsub, real_inner_comm, huu]
  have hP₂ : orthicFoot B C A -ᵥ A = (α / (α + γ)) • v := by
    rw [orthicFoot_comm, orthicFoot_eq_lineMap, AffineMap.lineMap_apply, vadd_vsub, hvv]
  have hP₁ : orthicFoot A B C -ᵥ A = (γ / (β + γ)) • u + (β / (β + γ)) • v := by
    have hnum : ⟪A -ᵥ B, C -ᵥ B⟫ = β := rfl
    rw [orthicFoot_eq_lineMap, AffineMap.lineMap_apply, vadd_vsub_assoc, hcb, hnum,
      ← vsub_sub_vsub_cancel_right C B A]
    have hcoef : 1 - β / (β + γ) = γ / (β + γ) := by
      have hne : β + γ ≠ 0 := (add_pos hβ hγ).ne'
      field_simp; ring
    rw [← hcoef]
    change (β / (β + γ)) • (v - u) + u = (1 - β / (β + γ)) • u + (β / (β + γ)) • v
    module
  have hZ₁ : reflection line[ℝ, A, B] (orthicFoot A B C) -ᵥ A =
      ((2 * (α * β + β * γ + γ * α) - γ * (α + β)) / ((β + γ) * (α + β))) • u -
        (β / (β + γ)) • v := by
    rw [reflection_line_vsub_apply, hP₁, huu]
    have hinner : ⟪u, (γ / (β + γ)) • u + (β / (β + γ)) • v⟫ =
        (α * β + β * γ + γ * α) / (β + γ) := by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, huu]
      change (γ / (β + γ)) * (α + β) + (β / (β + γ)) * α = _
      have hne : β + γ ≠ 0 := (add_pos hβ hγ).ne'
      field_simp; ring
    rw [hinner]
    have hne1 : α + β ≠ 0 := (add_pos hα hβ).ne'
    have hne2 : β + γ ≠ 0 := (add_pos hβ hγ).ne'
    have hc : (2 : ℝ) * (((α * β + β * γ + γ * α) / (β + γ)) / (α + β)) - γ / (β + γ) =
        (2 * (α * β + β * γ + γ * α) - γ * (α + β)) / ((β + γ) * (α + β)) := by
      field_simp
    rw [← hc]
    module
  rw [← vsub_sub_vsub_cancel_right (orthicFoot C A B) _ A,
    ← vsub_sub_vsub_cancel_right (orthicFoot B C A) (orthicFoot C A B) A,
    hP₃, hZ₁, hP₂]
  have hneα : α ≠ 0 := hα.ne'
  have hneαβ : α + β ≠ 0 := (add_pos hα hβ).ne'
  have hneαγ : α + γ ≠ 0 := (add_pos hα hγ).ne'
  have hneβγ : β + γ ≠ 0 := (add_pos hβ hγ).ne'
  have hu_c : α / (α + β) - (2 * (α * β + β * γ + γ * α) - γ * (α + β)) /
      ((β + γ) * (α + β)) = -(r₁ * (α / (α + β))) := by
    dsimp [r₁]; field_simp; ring
  have hv_c : β / (β + γ) = r₁ * (α / (α + γ)) := by
    dsimp [r₁]; field_simp
  calc
    (α / (α + β)) • u -
        (((2 * (α * β + β * γ + γ * α) - γ * (α + β)) / ((β + γ) * (α + β))) • u -
          (β / (β + γ)) • v)
      = (α / (α + β) - (2 * (α * β + β * γ + γ * α) - γ * (α + β)) /
          ((β + γ) * (α + β))) • u + (β / (β + γ)) • v := by module
    _ = (-(r₁ * (α / (α + β)))) • u + (r₁ * (α / (α + γ))) • v := by rw [hu_c, hv_c]
    _ = r₁ • ((α / (α + γ)) • v - (α / (α + β)) • u) := by module

/-- Positive collinear vector-ratio identity on the left reflection across `line[ℝ, A, B]`:
there exists `r₁ > 0` such that
`orthicFoot C A B -ᵥ reflection line[ℝ, A, B] (orthicFoot A B C) =
r₁ • (orthicFoot B C A -ᵥ orthicFoot C A B)`. -/
theorem orthic_reflection_vsub_left {A B C : P} (h : IsAcuteTriangle A B C) :
    ∃ r₁ : ℝ, 0 < r₁ ∧
      orthicFoot C A B -ᵥ reflection line[ℝ, A, B] (orthicFoot A B C) =
        r₁ • (orthicFoot B C A -ᵥ orthicFoot C A B) :=
  ⟨_, orthic_reflection_vsub_left_exact h⟩

/-- Positive collinear vector-ratio identity on the right reflection across `line[ℝ, A, C]`:
there exists `r₂ > 0` such that
`reflection line[ℝ, A, C] (orthicFoot A B C) -ᵥ orthicFoot B C A =
r₂ • (orthicFoot B C A -ᵥ orthicFoot C A B)`. -/
theorem orthic_reflection_vsub_right {A B C : P} (h : IsAcuteTriangle A B C) :
    ∃ r₂ : ℝ, 0 < r₂ ∧
      reflection line[ℝ, A, C] (orthicFoot A B C) -ᵥ orthicFoot B C A =
        r₂ • (orthicFoot B C A -ᵥ orthicFoot C A B) := by
  obtain ⟨r₂, hr₂, heq⟩ := orthic_reflection_vsub_left h.symm_right
  refine ⟨r₂, hr₂, ?_⟩
  rw [orthicFoot_comm A C B, orthicFoot_comm C B A, orthicFoot_comm B A C] at heq
  have hneg := congrArg (-·) heq
  rwa [neg_vsub_eq_vsub_rev, ← smul_neg, neg_vsub_eq_vsub_rev] at hneg

private lemma orthic_p2_ne_p3 {A B C : P} (h : IsAcuteTriangle A B C) :
    orthicFoot B C A ≠ orthicFoot C A B :=
  h.orthic_affineIndependent.injective.ne (by decide : (1 : Fin 3) ≠ 2)

/-- In an acute triangle `(A, B, C)`, `orthicFoot C A B` lies strictly between
`reflection line[ℝ, A, B] (orthicFoot A B C)` and `orthicFoot B C A`. -/
theorem orthic_reflection_sbtw_left {A B C : P} (h : IsAcuteTriangle A B C) :
    Sbtw ℝ (reflection line[ℝ, A, B] (orthicFoot A B C))
      (orthicFoot C A B) (orthicFoot B C A) := by
  obtain ⟨r₁, hr₁, heq⟩ := orthic_reflection_vsub_left h
  set Z₁ := reflection line[ℝ, A, B] (orthicFoot A B C)
  set P₃ := orthicFoot C A B
  set P₂ := orthicFoot B C A
  have hp23 : P₂ -ᵥ P₃ ≠ 0 := vsub_ne_zero.mpr (orthic_p2_ne_p3 h)
  have hz12 : P₂ -ᵥ Z₁ = (1 + r₁) • (P₂ -ᵥ P₃) := by
    rw [← vsub_add_vsub_cancel P₂ P₃ Z₁, heq, add_smul, one_smul]
  have hz12_ne : Z₁ ≠ P₂ := by
    intro hEq
    have h0 : (1 + r₁) • (P₂ -ᵥ P₃) = 0 := by rw [← hz12, hEq, vsub_self]
    rcases smul_eq_zero.mp h0 with h1 | h2
    · linarith
    · exact hp23 h2
  have hline : P₃ = AffineMap.lineMap Z₁ P₂ (r₁ / (1 + r₁)) := by
    apply vsub_left_cancel (p := Z₁)
    rw [AffineMap.lineMap_apply, vadd_vsub, hz12, smul_smul,
      div_mul_cancel₀ _ (by linarith), heq]
  rw [hline, sbtw_lineMap_iff, Set.mem_Ioo]
  refine ⟨hz12_ne, div_pos hr₁ (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

/-- In an acute triangle `(A, B, C)`, `orthicFoot B C A` lies strictly between
`orthicFoot C A B` and `reflection line[ℝ, A, C] (orthicFoot A B C)`. -/
theorem orthic_reflection_sbtw_right {A B C : P} (h : IsAcuteTriangle A B C) :
    Sbtw ℝ (orthicFoot C A B) (orthicFoot B C A)
      (reflection line[ℝ, A, C] (orthicFoot A B C)) := by
  obtain ⟨r₂, hr₂, heq⟩ := orthic_reflection_vsub_right h
  set Z₂ := reflection line[ℝ, A, C] (orthicFoot A B C)
  set P₃ := orthicFoot C A B
  set P₂ := orthicFoot B C A
  have hp23 : P₂ -ᵥ P₃ ≠ 0 := vsub_ne_zero.mpr (orthic_p2_ne_p3 h)
  have hz23 : Z₂ -ᵥ P₃ = (1 + r₂) • (P₂ -ᵥ P₃) := by
    rw [← vsub_add_vsub_cancel Z₂ P₂ P₃, heq, add_smul, one_smul, add_comm]
  have hz23_ne : P₃ ≠ Z₂ := by
    intro hEq
    have h0 : (1 + r₂) • (P₂ -ᵥ P₃) = 0 := by rw [← hz23, ← hEq, vsub_self]
    rcases smul_eq_zero.mp h0 with h1 | h2
    · linarith
    · exact hp23 h2
  have hline : P₂ = AffineMap.lineMap P₃ Z₂ (1 / (1 + r₂)) := by
    apply vsub_left_cancel (p := P₃)
    rw [AffineMap.lineMap_apply, vadd_vsub, hz23, smul_smul,
      div_mul_cancel₀ _ (by linarith), one_smul]
  rw [hline, sbtw_lineMap_iff, Set.mem_Ioo]
  refine ⟨hz23_ne, div_pos zero_lt_one (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

/-- The distance between the reflections of `orthicFoot A B C` across `line[ℝ, A, B]` and
`line[ℝ, A, C]` equals the perimeter of the orthic triangle. -/
theorem orthic_reflection_dist_eq_perimeter {A B C : P} (h : IsAcuteTriangle A B C) :
    dist (reflection line[ℝ, A, B] (orthicFoot A B C))
        (reflection line[ℝ, A, C] (orthicFoot A B C)) =
      trianglePerimeter (orthicFoot A B C) (orthicFoot B C A) (orthicFoot C A B) := by
  set P₁ := orthicFoot A B C
  set P₂ := orthicFoot B C A
  set P₃ := orthicFoot C A B
  set Z₁ := reflection line[ℝ, A, B] P₁
  set Z₂ := reflection line[ℝ, A, C] P₁
  have hleft : Sbtw ℝ Z₁ P₃ P₂ := orthic_reflection_sbtw_left h
  have hright : Sbtw ℝ P₃ P₂ Z₂ := orthic_reflection_sbtw_right h
  have hZ₁Z₂ : Sbtw ℝ Z₁ P₃ Z₂ := hleft.trans_expand_left hright
  have hd₁ : dist Z₁ P₃ = dist P₃ P₁ := by
    rw [dist_comm Z₁ P₃]
    exact dist_reflection_eq_of_mem line[ℝ, A, B] (orthicFoot_mem_line C A B) P₁
  have hd₂ : dist P₂ Z₂ = dist P₂ P₁ := by
    have hP₂_mem : P₂ ∈ line[ℝ, A, C] := by
      rw [Set.pair_comm]; exact orthicFoot_mem_line B C A
    exact dist_reflection_eq_of_mem line[ℝ, A, C] hP₂_mem P₁
  rw [dist_eq_add_dist_of_angle_eq_pi hZ₁Z₂.angle₁₂₃_eq_pi, dist_comm Z₂ P₃,
    dist_eq_add_dist_of_angle_eq_pi hright.angle₁₂₃_eq_pi, dist_comm Z₂ P₂, hd₁, hd₂,
    trianglePerimeter_def, dist_comm P₁ P₂, dist_comm P₃ P₁, dist_comm P₂ P₃]
  ring

/-- The perimeter of the orthic triangle of an acute triangle `(A, B, C)` equals
`2 * Real.sin (∠ B A C) * dist A (orthicFoot A B C)`. -/
theorem orthic_perimeter_eq_two_mul_sin_mul_height {A B C : P} (h : IsAcuteTriangle A B C) :
    trianglePerimeter (orthicFoot A B C) (orthicFoot B C A) (orthicFoot C A B) =
      2 * Real.sin (∠ B A C) * dist A (orthicFoot A B C) := by
  have hmem : orthicFoot A B C ∈ affineSpan ℝ ({A, B, C} : Set P) := by
    have hle : line[ℝ, B, C] ≤ affineSpan ℝ ({A, B, C} : Set P) :=
      affineSpan_mono ℝ (by simp)
    exact hle (orthicFoot_mem_line A B C)
  rw [← orthic_reflection_dist_eq_perimeter h]
  exact dist_reflection_lines_eq_two_mul_sin_angle h.ne_ab h.ne_ca.symm hmem

end FejerReflection

/-! ### Classical Fagnano Theorem -/

section ClassicalFagnano

/-- Minimality and uniqueness of the orthic triangle among all triangles with vertices on the side
lines `line[ℝ, B, C]`, `line[ℝ, A, C]`, and `line[ℝ, A, B]` of an acute triangle `(A, B, C)`. -/
theorem classicalFagnano_of_mem_lines {A B C Z Y X : P} (h : IsAcuteTriangle A B C)
    (hZ : Z ∈ line[ℝ, B, C]) (hY : Y ∈ line[ℝ, A, C]) (hX : X ∈ line[ℝ, A, B]) :
    trianglePerimeter (orthicFoot A B C) (orthicFoot B C A) (orthicFoot C A B) ≤
        trianglePerimeter Z Y X ∧
      (trianglePerimeter (orthicFoot A B C) (orthicFoot B C A) (orthicFoot C A B) =
          trianglePerimeter Z Y X ↔
        Z = orthicFoot A B C ∧ Y = orthicFoot B C A ∧ X = orthicFoot C A B) := by
  set P₁ := orthicFoot A B C
  set P₂ := orthicFoot B C A
  set P₃ := orthicFoot C A B
  set Z₁ := reflection line[ℝ, A, B] Z
  set Z₂ := reflection line[ℝ, A, C] Z
  have hZX : dist Z X = dist Z₁ X := by
    rw [dist_comm Z X, dist_comm Z₁ X]
    exact (dist_reflection_eq_of_mem line[ℝ, A, B] hX Z).symm
  have hYZ : dist Y Z = dist Y Z₂ :=
    (dist_reflection_eq_of_mem line[ℝ, A, C] hY Z).symm
  have hper_refl : trianglePerimeter Z Y X = dist Z₁ X + dist X Y + dist Y Z₂ := by
    rw [trianglePerimeter_def, dist_comm Z Y, hYZ, dist_comm Y X, dist_comm X Z, hZX]
    ring
  have htri1 : dist Z₁ Z₂ ≤ dist Z₁ X + dist X Z₂ := dist_triangle Z₁ X Z₂
  have htri2 : dist X Z₂ ≤ dist X Y + dist Y Z₂ := dist_triangle X Y Z₂
  have hZ_span : Z ∈ affineSpan ℝ ({A, B, C} : Set P) :=
    affineSpan_mono ℝ (by simp) hZ
  have hrefl_dist : dist Z₁ Z₂ = 2 * Real.sin (∠ B A C) * dist A Z :=
    dist_reflection_lines_eq_two_mul_sin_angle h.ne_ab h.ne_ca.symm hZ_span
  have hsin_pos : 0 < Real.sin (∠ B A C) :=
    Real.sin_pos_of_pos_of_lt_pi h.angle_pos_A
      (by linarith [(isAcuteTriangle_iff.mp h).1, Real.pi_pos])
  have hheight_le : dist A P₁ ≤ dist A Z := dist_orthicFoot_le hZ
  have hper_eq : trianglePerimeter P₁ P₂ P₃ = 2 * Real.sin (∠ B A C) * dist A P₁ :=
    orthic_perimeter_eq_two_mul_sin_mul_height h
  have hsin_mul_le : 2 * Real.sin (∠ B A C) * dist A P₁ ≤ 2 * Real.sin (∠ B A C) * dist A Z :=
    mul_le_mul_of_nonneg_left hheight_le (by positivity)
  have hle : trianglePerimeter P₁ P₂ P₃ ≤ trianglePerimeter Z Y X := by linarith
  refine ⟨hle, ⟨fun heq ↦ ?_, ?_⟩⟩
  · have hdist_Z : dist A P₁ = dist A Z := by
      have h2sin_pos : 0 < 2 * Real.sin (∠ B A C) := by positivity
      have hmul_eq : 2 * Real.sin (∠ B A C) * dist A P₁ = 2 * Real.sin (∠ B A C) * dist A Z := by
        linarith
      exact mul_left_cancel₀ h2sin_pos.ne' hmul_eq
    have hZ_eq : Z = P₁ := by
      by_contra hne
      exact (dist_orthicFoot_lt_of_ne hZ hne).ne hdist_Z
    subst hZ_eq
    have hw1 : Wbtw ℝ Z₁ X Z₂ := wbtw_of_dist_eq_add_dist (by linarith)
    have hw2 : Wbtw ℝ X Y Z₂ := wbtw_of_dist_eq_add_dist (by linarith)
    have hsbtwL : Sbtw ℝ Z₁ P₃ P₂ := orthic_reflection_sbtw_left h
    have hsbtwR : Sbtw ℝ P₃ P₂ Z₂ := orthic_reflection_sbtw_right h
    have hZ₁_mem : Z₁ ∈ line[ℝ, P₃, P₂] := by
      rw [Set.pair_comm]; exact hsbtwL.left_mem_affineSpan
    have hZ₂_mem : Z₂ ∈ line[ℝ, P₃, P₂] := hsbtwR.right_mem_affineSpan
    have hX_mem : X ∈ line[ℝ, P₃, P₂] :=
      (affineSpan_pair_le_of_mem_of_mem hZ₁_mem hZ₂_mem) hw1.mem_affineSpan
    have hX_vadd : (X -ᵥ P₃) +ᵥ P₃ ∈ line[ℝ, P₃, P₂] := by
      simpa only [vsub_vadd] using hX_mem
    obtain ⟨t, ht⟩ := vadd_left_mem_affineSpan_pair (k := ℝ).mp hX_vadd
    have hX_eq : X = P₃ := by
      by_cases ht0 : t = 0
      · rw [ht0, zero_smul] at ht; exact (vsub_eq_zero_iff_eq.mp ht.symm)
      · have hXP₃ : X -ᵥ P₃ ∈ line[ℝ, A, B].direction :=
          AffineSubspace.vsub_mem_direction hX (orthicFoot_mem_line C A B)
        have hP₂P₃ : P₂ -ᵥ P₃ ∈ line[ℝ, A, B].direction := by
          have hs : t⁻¹ • (X -ᵥ P₃) ∈ line[ℝ, A, B].direction := Submodule.smul_mem _ _ hXP₃
          rwa [← ht, smul_smul, inv_mul_cancel₀ ht0, one_smul] at hs
        have hP₂_mem : P₂ ∈ line[ℝ, A, B] := by
          rw [← vsub_vadd P₂ P₃]
          exact AffineSubspace.vadd_mem_of_mem_direction hP₂P₃ (orthicFoot_mem_line C A B)
        exact (not_mem_line_ab_of_orthic_right h hP₂_mem).elim
    have hY_mem : Y ∈ line[ℝ, P₂, P₃] := by
      have hw2' : Wbtw ℝ P₃ Y Z₂ := hX_eq ▸ hw2
      rw [Set.pair_comm]
      exact (affineSpan_pair_le_of_mem_of_mem (left_mem_affineSpan_pair ℝ P₃ P₂) hZ₂_mem)
        hw2'.mem_affineSpan
    have hY_vadd : (Y -ᵥ P₂) +ᵥ P₂ ∈ line[ℝ, P₂, P₃] := by
      simpa only [vsub_vadd] using hY_mem
    obtain ⟨s, hs⟩ := vadd_left_mem_affineSpan_pair (k := ℝ).mp hY_vadd
    have hY_eq : Y = P₂ := by
      by_cases hs0 : s = 0
      · rw [hs0, zero_smul] at hs; exact (vsub_eq_zero_iff_eq.mp hs.symm)
      · have hP₂_mem_AC : P₂ ∈ line[ℝ, A, C] := by
          rw [Set.pair_comm]; exact orthicFoot_mem_line B C A
        have hYP₂ : Y -ᵥ P₂ ∈ line[ℝ, A, C].direction :=
          AffineSubspace.vsub_mem_direction hY hP₂_mem_AC
        have hP₃P₂ : P₃ -ᵥ P₂ ∈ line[ℝ, A, C].direction := by
          have hsmul : s⁻¹ • (Y -ᵥ P₂) ∈ line[ℝ, A, C].direction := Submodule.smul_mem _ _ hYP₂
          rwa [← hs, smul_smul, inv_mul_cancel₀ hs0, one_smul] at hsmul
        have hP₃_mem : P₃ ∈ line[ℝ, A, C] := by
          rw [← vsub_vadd P₃ P₂]
          exact AffineSubspace.vadd_mem_of_mem_direction hP₃P₂ hP₂_mem_AC
        have hsbtw3 : Sbtw ℝ A P₃ B := h.rotate.rotate.sbtw_orthicFoot
        have hB_mem : B ∈ line[ℝ, A, C] :=
          AffineSubspace.right_mem_of_wbtw hsbtw3.wbtw (left_mem_affineSpan_pair ℝ A C)
            hP₃_mem hsbtw3.left_ne
        exact (h.not_collinear (by
          rw [show ({A, B, C} : Set P) = {B, A, C} by ext x; simp; tauto]
          exact collinear_insert_of_mem_affineSpan_pair hB_mem)).elim
    exact ⟨rfl, hY_eq, hX_eq⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

/-- **Classical Fagnano Theorem**: among all triangles `(Z, Y, X)` inscribed in an acute triangle
`(A, B, C)` (`IsInscribedInTriangle A B C Z Y X`), the orthic triangle has the unique minimal
perimeter. -/
theorem classicalFagnanoTheorem {A B C Z Y X : P} (h : IsAcuteTriangle A B C)
    (hins : IsInscribedInTriangle A B C Z Y X) :
    trianglePerimeter (orthicFoot A B C) (orthicFoot B C A) (orthicFoot C A B) ≤
        trianglePerimeter Z Y X ∧
      (trianglePerimeter (orthicFoot A B C) (orthicFoot B C A) (orthicFoot C A B) =
          trianglePerimeter Z Y X ↔
        Z = orthicFoot A B C ∧ Y = orthicFoot B C A ∧ X = orthicFoot C A B) := by
  obtain ⟨hZ, hY, hX⟩ := isInscribedInTriangle_iff.mp hins
  exact classicalFagnano_of_mem_lines h hZ.mem_affineSpan
    (by rw [Set.pair_comm]; exact hY.mem_affineSpan) hX.mem_affineSpan

/-- **Classical Fagnano Theorem** stated on Mathlib's `Affine.Triangle ℝ P`,
`Affine.Simplex.AcuteAngled`, and `Affine.Simplex.altitudeFoot`. -/
theorem classicalFagnanoTheorem_simplex {t : Affine.Triangle ℝ P} (ht : t.AcuteAngled)
    {Z Y X : P} (hins : IsInscribedInTriangle (t.points 0) (t.points 1) (t.points 2) Z Y X) :
    trianglePerimeter (t.altitudeFoot 0) (t.altitudeFoot 1) (t.altitudeFoot 2) ≤
        trianglePerimeter Z Y X ∧
      (trianglePerimeter (t.altitudeFoot 0) (t.altitudeFoot 1) (t.altitudeFoot 2) =
          trianglePerimeter Z Y X ↔
        Z = t.altitudeFoot 0 ∧ Y = t.altitudeFoot 1 ∧ X = t.altitudeFoot 2) := by
  have hind : AffineIndependent ℝ ![t.points 0, t.points 1, t.points 2] := by
    have hpts : ![t.points 0, t.points 1, t.points 2] = t.points := by
      ext i; fin_cases i <;> rfl
    rw [hpts]; exact t.independent
  have htri : triangleOfPoints hind = t := by
    ext i; fin_cases i <;> rfl
  have hacute : IsAcuteTriangle (t.points 0) (t.points 1) (t.points 2) := by
    rw [isAcuteTriangle_iff_acuteAngled hind, htri]
    exact ht
  obtain ⟨hf0, hf1, hf2⟩ := orthicFoot_eq_altitudeFoot hind
  rw [htri] at hf0 hf1 hf2
  rw [← hf0, ← hf1, ← hf2, orthicFoot_comm (t.points 1) (t.points 0) (t.points 2)]
  exact classicalFagnanoTheorem hacute hins

/-- Fixed-base specialization of the classical Fagnano theorem: when `Z = orthicFoot A B C`,
`X ∈ line[ℝ, A, B]`, and `Y ∈ line[ℝ, A, C]`, the orthic perimeter is bounded by
`trianglePerimeter (orthicFoot A B C) Y X`, with equality if and only if
`Y = orthicFoot B C A ∧ X = orthicFoot C A B`. -/
theorem classicalFagnano_fixed_base {A B C X Y : P} (h : IsAcuteTriangle A B C)
    (hX : X ∈ line[ℝ, A, B]) (hY : Y ∈ line[ℝ, A, C]) :
    trianglePerimeter (orthicFoot A B C) (orthicFoot B C A) (orthicFoot C A B) ≤
        trianglePerimeter (orthicFoot A B C) Y X ∧
      (trianglePerimeter (orthicFoot A B C) (orthicFoot B C A) (orthicFoot C A B) =
          trianglePerimeter (orthicFoot A B C) Y X ↔
        Y = orthicFoot B C A ∧ X = orthicFoot C A B) := by
  have hres := classicalFagnano_of_mem_lines h (orthicFoot_mem_line A B C) hY hX
  exact ⟨hres.1, hres.2.trans (by simp)⟩

end ClassicalFagnano

/-! ### Upper Bounds on the Orthic Perimeter -/

section OrthicBounds

private lemma orthicFoot_ne_vertex {A B C : P} (h : IsAcuteTriangle A B C) :
    A ≠ orthicFoot A B C := by
  intro heq
  have hmem : A ∈ line[ℝ, B, C] := heq ▸ orthicFoot_mem_line A B C
  exact h.not_collinear (collinear_insert_of_mem_affineSpan_pair hmem)

/-- In an acute triangle `(A, B, C)`, the orthic perimeter is strictly less than twice the altitude
`dist A (orthicFoot A B C)`. -/
theorem orthic_perimeter_lt_two_mul_height {A B C : P} (h : IsAcuteTriangle A B C) :
    trianglePerimeter (orthicFoot A B C) (orthicFoot B C A) (orthicFoot C A B) <
      2 * dist A (orthicFoot A B C) := by
  rw [orthic_perimeter_eq_two_mul_sin_mul_height h]
  have hsin_lt : Real.sin (∠ B A C) < 1 := by
    rw [← Real.sin_pi_div_two]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith [angle_nonneg B A C, Real.pi_pos]) le_rfl (isAcuteTriangle_iff.mp h).1
  have hdist_pos : 0 < dist A (orthicFoot A B C) := dist_pos.mpr (orthicFoot_ne_vertex h)
  nlinarith

/-- In an acute triangle `(A, B, C)`, the orthic perimeter is strictly less than twice each side
length `dist A B`, `dist B C`, and `dist C A`. -/
theorem orthic_perimeter_lt_two_mul_sides {A B C : P} (h : IsAcuteTriangle A B C) :
    trianglePerimeter (orthicFoot A B C) (orthicFoot B C A) (orthicFoot C A B) < 2 * dist A B ∧
      trianglePerimeter (orthicFoot A B C) (orthicFoot B C A) (orthicFoot C A B) <
        2 * dist B C ∧
      trianglePerimeter (orthicFoot A B C) (orthicFoot B C A) (orthicFoot C A B) <
        2 * dist C A := by
  have hA := orthic_perimeter_lt_two_mul_height h
  have hB : trianglePerimeter (orthicFoot A B C) (orthicFoot B C A) (orthicFoot C A B) <
      2 * dist B (orthicFoot B C A) := by
    rw [← trianglePerimeter_rotate]
    exact orthic_perimeter_lt_two_mul_height h.rotate
  have hleAB : dist A (orthicFoot A B C) ≤ dist A B :=
    dist_orthicFoot_le (left_mem_affineSpan_pair ℝ B C)
  have hleAC : dist A (orthicFoot A B C) ≤ dist C A := by
    rw [dist_comm C A]
    exact dist_orthicFoot_le (right_mem_affineSpan_pair ℝ B C)
  have hleBC : dist B (orthicFoot B C A) ≤ dist B C :=
    dist_orthicFoot_le (left_mem_affineSpan_pair ℝ C A)
  exact ⟨by linarith, by linarith, by linarith⟩

/-- In an acute triangle `(A, B, C)`, the orthic perimeter is strictly less than twice the minimum
side length `min (dist A B) (min (dist B C) (dist C A))`. -/
theorem orthic_perimeter_lt_two_mul_min {A B C : P} (h : IsAcuteTriangle A B C) :
    trianglePerimeter (orthicFoot A B C) (orthicFoot B C A) (orthicFoot C A B) <
      2 * min (dist A B) (min (dist B C) (dist C A)) := by
  obtain ⟨hab, hbc, hca⟩ := orthic_perimeter_lt_two_mul_sides h
  rw [mul_min_of_nonneg _ _ (by norm_num), mul_min_of_nonneg _ _ (by norm_num)]
  exact lt_min hab (lt_min hbc hca)

end OrthicBounds

/-! ### Degenerate Non-Acute and Collinear Boundary Cases -/

section NonAcuteAndCollinear

/-- When `(A, B, C)` is non-collinear and `π / 2 ≤ ∠ B A C`, the orthic foot `orthicFoot A B C`
still lies strictly between `B` and `C`, and every inscribed triangle `(Z, Y, X)` has perimeter at
least `2 * dist A (orthicFoot A B C)`, attained by the degenerate inscribed triangle
`(orthicFoot A B C, A, A)`. -/
theorem classicalFagnano_nonacute_at_A {A B C : P}
    (hcol : ¬ Collinear ℝ ({A, B, C} : Set P)) (hangle : π / 2 ≤ ∠ B A C) :
    Sbtw ℝ B (orthicFoot A B C) C ∧
      (∀ ⦃Z Y X : P⦄, IsInscribedInTriangle A B C Z Y X →
        2 * dist A (orthicFoot A B C) ≤ trianglePerimeter Z Y X) ∧
      IsInscribedInTriangle A B C (orthicFoot A B C) A A ∧
      trianglePerimeter (orthicFoot A B C) A A = 2 * dist A (orthicFoot A B C) := by
  have hab : A ≠ B := ne₁₂_of_not_collinear hcol
  have hbc : B ≠ C := ne₂₃_of_not_collinear hcol
  have hsum : ∠ A B C + ∠ B C A + ∠ C A B = π := angle_add_angle_add_angle_eq_pi C hab.symm
  have hBpos : 0 < ∠ A B C := angle_pos_of_not_collinear hcol
  have hCpos : 0 < ∠ A C B := by
    apply angle_pos_of_not_collinear
    rw [show ({A, C, B} : Set P) = {A, B, C} by ext x; simp [or_comm]]
    exact hcol
  have hBlt : ∠ A B C < π / 2 := by
    rw [angle_comm C A B, angle_comm B C A] at hsum; linarith
  have hClt : ∠ A C B < π / 2 := by
    rw [angle_comm C A B, angle_comm B C A] at hsum; linarith
  have hinnerB : 0 < ⟪C -ᵥ B, A -ᵥ B⟫ := by
    rw [real_inner_comm, ← not_le]
    exact fun hle ↦ hBlt.not_ge (InnerProductGeometry.inner_nonpos_iff_pi_div_two_le_angle.mp hle)
  have hinnerC : 0 < ⟪B -ᵥ C, A -ᵥ C⟫ := by
    rw [real_inner_comm, ← not_le]
    exact fun hle ↦ hClt.not_ge (InnerProductGeometry.inner_nonpos_iff_pi_div_two_le_angle.mp hle)
  have hsbtw : Sbtw ℝ B (orthicFoot A B C) C :=
    (sbtw_orthicFoot_iff_inner_pos hbc).mpr ⟨hinnerB, hinnerC⟩
  refine ⟨hsbtw, ?_, ?_, ?_⟩
  · intro Z Y X hins
    obtain ⟨hZ, hY, hX⟩ := isInscribedInTriangle_iff.mp hins
    obtain ⟨t₁, ⟨ht10, _⟩, hX_eq⟩ := hX
    obtain ⟨t₂, ⟨ht20, _⟩, hY_eq⟩ := hY.symm
    have hXY_inner : ⟪X -ᵥ A, Y -ᵥ A⟫ ≤ 0 := by
      rw [← hX_eq, ← hY_eq, AffineMap.lineMap_apply, vadd_vsub, AffineMap.lineMap_apply,
        vadd_vsub, real_inner_smul_left, real_inner_smul_right]
      have hBC_nonpos : ⟪B -ᵥ A, C -ᵥ A⟫ ≤ 0 :=
        InnerProductGeometry.inner_nonpos_iff_pi_div_two_le_angle.mpr hangle
      nlinarith [mul_nonneg ht10 ht20]
    have hnorm := two_mul_norm_le_of_inner_nonpos (z := Z -ᵥ A) hXY_inner
    have hper_Z : 2 * dist A Z ≤ trianglePerimeter Z Y X := by
      rw [dist_eq_norm_vsub' V A Z, trianglePerimeter_def]
      have hd1 : dist Z X = ‖(Z -ᵥ A) - (X -ᵥ A)‖ := by
        rw [vsub_sub_vsub_cancel_right, dist_eq_norm_vsub V]
      have hd2 : dist X Y = ‖(X -ᵥ A) - (Y -ᵥ A)‖ := by
        rw [vsub_sub_vsub_cancel_right, dist_eq_norm_vsub V]
      have hd3 : dist Z Y = ‖(Z -ᵥ A) - (Y -ᵥ A)‖ := by
        rw [vsub_sub_vsub_cancel_right, dist_eq_norm_vsub V]
      rw [dist_comm Y X, dist_comm X Z, hd1, hd2, hd3]
      linarith
    have hfoot_le : dist A (orthicFoot A B C) ≤ dist A Z :=
      dist_orthicFoot_le hZ.mem_affineSpan
    linarith
  · exact isInscribedInTriangle_iff.mpr
      ⟨hsbtw.wbtw, wbtw_self_right ℝ C A, wbtw_self_left ℝ A B⟩
  · rw [trianglePerimeter_def, dist_self, dist_comm (orthicFoot A B C) A]
    ring

/-- In a collinear acute quadrangle `ABCD` with acute `△ABD`, the orthic triangle of `△ABD` is
admissible for the generalized Fagnano problem on `ABCD`. -/
theorem IsCollinearAcuteQuadrangle.orthic_isAdmissible {A B C D : P}
    (hquad : IsCollinearAcuteQuadrangle A B C D) (hacute : IsAcuteTriangle A B D) :
    IsAdmissibleGenFagnano A B C D (orthicFoot D A B) (orthicFoot B D A) (orthicFoot A B D) :=
  (isAdmissibleGenFagnano_iff_isInscribedInTriangle_of_wbtw hquad.wbtw).mpr
    hacute.orthic_isInscribed

/-- Collinear boundary case (`IsCollinearAcuteQuadrangle A B C D`, i.e., `∠ BCD = π`) when `△ABD`
is acute: the orthic triangle of `△ABD` is the unique minimal-perimeter admissible triangle. -/
theorem collinearQuadrangle_fagnano_acute {A B C D X Y Z : P}
    (hquad : IsCollinearAcuteQuadrangle A B C D) (hacute : IsAcuteTriangle A B D)
    (hadm : IsAdmissibleGenFagnano A B C D X Y Z) :
    trianglePerimeter (orthicFoot A B D) (orthicFoot B D A) (orthicFoot D A B) ≤
        trianglePerimeter Z Y X ∧
      (trianglePerimeter (orthicFoot A B D) (orthicFoot B D A) (orthicFoot D A B) =
          trianglePerimeter Z Y X ↔
        Z = orthicFoot A B D ∧ Y = orthicFoot B D A ∧ X = orthicFoot D A B) :=
  classicalFagnanoTheorem hacute
    ((isAdmissibleGenFagnano_iff_isInscribedInTriangle_of_wbtw hquad.wbtw).mp hadm)

/-- Collinear boundary case (`IsCollinearAcuteQuadrangle A B C D`, i.e., `∠ BCD = π`) when
`π / 2 ≤ ∠ B A D`: every admissible triangle has perimeter at least
`2 * dist A (orthicFoot A B D)`, attained at `(A, A, orthicFoot A B D)`. -/
theorem collinearQuadrangle_fagnano_nonacute_A {A B C D X Y Z : P}
    (hquad : IsCollinearAcuteQuadrangle A B C D) (hangle : π / 2 ≤ ∠ B A D)
    (hadm : IsAdmissibleGenFagnano A B C D X Y Z) :
    2 * dist A (orthicFoot A B D) ≤ trianglePerimeter Z Y X :=
  (classicalFagnano_nonacute_at_A hquad.not_collinear hangle).2.1
    ((isAdmissibleGenFagnano_iff_isInscribedInTriangle_of_wbtw hquad.wbtw).mp hadm)

/-- When `IsCollinearAcuteQuadrangle A B C D` and `π / 2 ≤ ∠ B A D`, the degenerate configuration
`(A, A, orthicFoot A B D)` is admissible and attains the lower bound
`2 * dist A (orthicFoot A B D)`. -/
theorem collinearQuadrangle_nonacute_A_attained {A B C D : P}
    (hquad : IsCollinearAcuteQuadrangle A B C D) (hangle : π / 2 ≤ ∠ B A D) :
    IsAdmissibleGenFagnano A B C D A A (orthicFoot A B D) ∧
      trianglePerimeter (orthicFoot A B D) A A = 2 * dist A (orthicFoot A B D) := by
  have hna := classicalFagnano_nonacute_at_A hquad.not_collinear hangle
  exact ⟨(isAdmissibleGenFagnano_iff_isInscribedInTriangle_of_wbtw hquad.wbtw).mpr hna.2.2.1,
    hna.2.2.2⟩

/-- General collinear boundary case (`∠ BCD = π`) when `△ABD` is not acute
(`¬ IsAcuteTriangle A B D`): there exists a degenerate admissible triangle `(X₀, Y₀, Z₀)` with two
coinciding vertices minimizing `trianglePerimeter` over all admissible triangles. -/
theorem collinearQuadrangle_fagnano_nonacute {A B C D : P}
    (hquad : IsCollinearAcuteQuadrangle A B C D) (hnon : ¬ IsAcuteTriangle A B D) :
    ∃ X₀ Y₀ Z₀ : P,
      IsAdmissibleGenFagnano A B C D X₀ Y₀ Z₀ ∧
      (X₀ = Y₀ ∨ X₀ = Z₀ ∨ Y₀ = Z₀) ∧
      ∀ X Y Z : P, IsAdmissibleGenFagnano A B C D X Y Z →
        trianglePerimeter X₀ Y₀ Z₀ ≤ trianglePerimeter X Y Z := by
  rw [isAcuteTriangle_iff] at hnon
  simp only [not_and_or, not_lt] at hnon
  rcases hnon with hA | hB | hD
  · refine ⟨A, A, orthicFoot A B D, (collinearQuadrangle_nonacute_A_attained hquad hA).1,
      Or.inl rfl, fun X Y Z hadm ↦ ?_⟩
    rw [trianglePerimeter_rev A A (orthicFoot A B D),
      (collinearQuadrangle_nonacute_A_attained hquad hA).2, trianglePerimeter_rev X Y Z]
    exact collinearQuadrangle_fagnano_nonacute_A hquad hA hadm
  · have hcolB : ¬ Collinear ℝ ({B, D, A} : Set P) := by
      rw [show ({B, D, A} : Set P) = {A, B, D} by ext x; simp; tauto]
      exact hquad.not_collinear
    have hB' : π / 2 ≤ ∠ D B A := by rwa [angle_comm]
    have hna := classicalFagnano_nonacute_at_A hcolB hB'
    refine ⟨B, orthicFoot B D A, B, ?_, Or.inr (Or.inl rfl), fun X Y Z hadm ↦ ?_⟩
    · rw [isAdmissibleGenFagnano_iff_isInscribedInTriangle_of_wbtw hquad.wbtw]
      exact hna.2.2.1.rotate.rotate
    · have hins :=
        ((isAdmissibleGenFagnano_iff_isInscribedInTriangle_of_wbtw hquad.wbtw).mp hadm).rotate
      have hle := hna.2.1 hins
      rw [trianglePerimeter_comm_left (orthicFoot B D A) B B, hna.2.2.2,
        ← trianglePerimeter_comm_left X Y Z]
      exact hle
  · have hcolD : ¬ Collinear ℝ ({D, A, B} : Set P) := by
      rw [show ({D, A, B} : Set P) = {A, B, D} by ext x; simp; tauto]
      exact hquad.not_collinear
    have hna := classicalFagnano_nonacute_at_A hcolD hD
    refine ⟨orthicFoot D A B, D, D, ?_, Or.inr (Or.inr rfl), fun X Y Z hadm ↦ ?_⟩
    · rw [isAdmissibleGenFagnano_iff_isInscribedInTriangle_of_wbtw hquad.wbtw]
      exact hna.2.2.1.rotate
    · have hadm' := (isAdmissibleGenFagnano_iff_isInscribedInTriangle_of_wbtw hquad.wbtw).mp hadm
      have hle := hna.2.1 hadm'.rotate.rotate
      rw [hna.2.2.2, ← trianglePerimeter_comm_right X Y Z]
      exact hle

end NonAcuteAndCollinear

end Papers.arxiv_2601_11552
