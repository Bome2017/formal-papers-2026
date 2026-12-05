module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Triloki Nath and Manohar Choudhary, "Minimal Perimeter Triangle in Nonconvex Quadrangle:
Generalized Fagnano Problem", arXiv:2601.11552v3, https://arxiv.org/abs/2601.11552v3. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2601_11552/README.md. -/

public import Papers.arxiv_2601_11552.ClassicalFagnano
public import Papers.arxiv_2601_11552.QuadrangleGeometry

import Papers.arxiv_2601_11552.TriangleInequalities

/-!
# Case (A) of the Generalized Fagnano Theorem (`arXiv:2601.11552v3`)

Formalization and proof of Case (A) of Theorem 4.1 and its upper-bound Remark 4.3
in general real inner-product affine spaces (without finite-dimensionality assumptions).

When `ABCD` is a nonconvex acute quadrangle (`IsNonconvexAcuteQuadrangle A B C D`) and the line
through `C` perpendicular to `AC` meets both sides `AB` and `AD` at `M := perpOnRayAB A B C` and
`N := perpOnRayAD A D C`, the orthic triangle `(P₀, Q₀, C)` of `△AMN`—with
`P₀ := orthicFoot N A M` and `Q₀ := orthicFoot M A N`—is the unique minimal-perimeter admissible
triangle for the generalized Fagnano problem on `ABCD`.

## Main declarations

* `Papers.arxiv_2601_11552.caseA_reflection_perimeter_eq`,
  `Papers.arxiv_2601_11552.caseA_reflection_dist_eq_perimeter`,
  `Papers.arxiv_2601_11552.caseA_case1_fixed_C`: Case 1 (`Z = C`), establishing the reflection
  perimeter formula (Equation (5)), identification of the reflected distance
  `|C'C''|` with the orthic perimeter, minimality, and uniqueness `Y = Q₀ ∧ X = P₀`.
* `Papers.arxiv_2601_11552.caseA_case2_interior_AM_AN`: Case 2 (`X ∈ AM`, `Y ∈ AN`,
  `Z ∈ BC ∪ CD` with `Z ≠ C`), constructing the segment-crossing point `L` on `XZ ∩ MN` via an
  affine functional and showing strict perimeter decrease.
* `Papers.arxiv_2601_11552.caseA_case3_mixed_left`,
  `Papers.arxiv_2601_11552.caseA_case3_mixed_right`: Case 3 (mixed configurations
  `Sbtw ℝ A M X` with `Wbtw ℝ A Y N`, and symmetrically `Sbtw ℝ A N Y` with `Wbtw ℝ A X M`).
* `Papers.arxiv_2601_11552.caseA_case4_extended_MB_ND`: Case 4 (`Sbtw ℝ A M X` and
  `Sbtw ℝ A N Y`), using side extension and the orthic upper bound.
* `Papers.arxiv_2601_11552.caseA_minPerimeter`: combined Case (A) optimality and uniqueness across
  all admissible triangles `IsAdmissibleGenFagnano A B C D X Y Z`.
* `Papers.arxiv_2601_11552.caseA_minPerimeter_lt_two_mul_dist`: Remark 4.3 upper bound
  `trianglePerimeter P₀ Q₀ C < 2 * dist M N`.

## Source correspondence

Formalizes Case (A) of Theorem 4.1 and Remark 4.3 from
`FNC_Final_Draft.tex` (Section 4, lines 181, 290–440, 552–555):
* Case 1 (Equations (5)–(6), lines 302–345):
  `caseA_reflection_perimeter_eq`, `caseA_reflection_dist_eq_perimeter`, `caseA_case1_fixed_C`.
* Case 2 (lines 367–391): `caseA_case2_interior_AM_AN`.
* Case 3 (lines 395–414): `caseA_case3_mixed_left`, `caseA_case3_mixed_right`.
* Case 4 (lines 417–431): `caseA_case4_extended_MB_ND`.
* Case (A) of Theorem 4.1 (lines 181, 438–440): `caseA_minPerimeter`.
* Remark 4.3 on `2|MN|` bound (lines 552–555): `caseA_minPerimeter_lt_two_mul_dist`.

See [`README.md#formalization-notes`](README.md#formalization-notes) and `Witnesses.lean`
(`caseA_errata_counterexample`) for formalization notes on Case 3 wording and strict triangle
inequalities in Cases 3–4 (lines 395, 404, 418).
-/

public section

namespace Papers.arxiv_2601_11552

open EuclideanGeometry
open scoped Real EuclideanGeometry RealInnerProductSpace

section CaseA

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-! ### Private Helpers -/

private lemma perpOnRayAB_vsub_eq (A B C : P) :
    perpOnRayAB A B C -ᵥ A = (‖C -ᵥ A‖ ^ 2 / ⟪B -ᵥ A, C -ᵥ A⟫) • (B -ᵥ A) := by
  rw [perpOnRayAB_def, AffineMap.lineMap_apply, vadd_vsub]

private lemma perpOnRayAD_eq_perpOnRayAB (A D C : P) :
    perpOnRayAD A D C = perpOnRayAB A D C := by
  rw [perpOnRayAD_def, perpOnRayAB_def]

private lemma line_AM_eq_line_AB {A B C D : P} (h : IsNonconvexAcuteQuadrangle A B C D) :
    line[ℝ, A, perpOnRayAB A B C] = line[ℝ, A, B] := by
  set M := perpOnRayAB A B C
  let α : ℝ := ‖C -ᵥ A‖ ^ 2 / ⟪B -ᵥ A, C -ᵥ A⟫
  have hnum : 0 < ‖C -ᵥ A‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (vsub_ne_zero.mpr h.ne_ac.symm))
  have hα : α ≠ 0 := (div_pos hnum h.inner_ab_ac_pos).ne'
  have hB_mem : B ∈ line[ℝ, A, M] := by
    have hBM : B = AffineMap.lineMap A M α⁻¹ := by
      apply vsub_left_cancel (p := A)
      rw [AffineMap.lineMap_apply, vadd_vsub, perpOnRayAB_vsub_eq, smul_smul,
        inv_mul_cancel₀ hα, one_smul]
    rw [hBM]
    exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
  exact le_antisymm
    (affineSpan_pair_le_of_mem_of_mem (left_mem_affineSpan_pair ℝ A B) (perpOnRayAB_mem_line A B C))
    (affineSpan_pair_le_of_mem_of_mem (left_mem_affineSpan_pair ℝ A M) hB_mem)

private lemma line_AN_eq_line_AD {A B C D : P} (h : IsNonconvexAcuteQuadrangle A B C D) :
    line[ℝ, A, perpOnRayAD A D C] = line[ℝ, A, D] := by
  rw [perpOnRayAD_eq_perpOnRayAB]
  exact line_AM_eq_line_AB h.symm

private lemma inner_perpOnRayAB_vsub_A_C {A B C D : P}
    (h : IsNonconvexAcuteQuadrangle A B C D) :
    ⟪perpOnRayAB A B C -ᵥ A, C -ᵥ A⟫ = ‖C -ᵥ A‖ ^ 2 := by
  rw [show perpOnRayAB A B C -ᵥ A = (perpOnRayAB A B C -ᵥ C) + (C -ᵥ A) from
      (vsub_add_vsub_cancel _ C A).symm,
    inner_add_left, h.inner_perpOnRayAB_vsub_eq_zero, zero_add, real_inner_self_eq_norm_sq]

private lemma inner_perpOnRayAD_vsub_A_C {A B C D : P}
    (h : IsNonconvexAcuteQuadrangle A B C D) :
    ⟪perpOnRayAD A D C -ᵥ A, C -ᵥ A⟫ = ‖C -ᵥ A‖ ^ 2 := by
  rw [perpOnRayAD_eq_perpOnRayAB]
  exact inner_perpOnRayAB_vsub_A_C h.symm

private def innerAffine (A C : P) : P →ᵃ[ℝ] ℝ where
  toFun P' := ⟪P' -ᵥ A, C -ᵥ A⟫
  linear :=
    { toFun := fun v ↦ ⟪v, C -ᵥ A⟫
      map_add' := fun u v ↦ inner_add_left u v (C -ᵥ A)
      map_smul' := fun r v ↦ real_inner_smul_left v (C -ᵥ A) r }
  map_vadd' := fun p v ↦ by
    rw [vadd_vsub_assoc, inner_add_left]
    rfl

private lemma innerAffine_apply (A C P' : P) : innerAffine A C P' = ⟪P' -ᵥ A, C -ᵥ A⟫ :=
  rfl

private lemma wbtw_of_vsub_cone_eq {A M N L : P} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hsum : a + b = 1) (hL : L -ᵥ A = a • (M -ᵥ A) + b • (N -ᵥ A)) :
    Wbtw ℝ M L N := by
  refine ⟨b, ⟨hb, by linarith⟩, ?_⟩
  apply vsub_left_cancel (p := A)
  rw [AffineMap.lineMap_apply, vadd_vsub_assoc,
    show N -ᵥ M = (N -ᵥ A) - (M -ᵥ A) from (vsub_sub_vsub_cancel_right N M A).symm,
    hL, show a = 1 - b by linarith]
  module

private lemma exists_wbtw_MN_on_segment {A B C D P' Q' : P}
    (h : IsNonconvexAcuteQuadrangle A B C D)
    {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁) (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂)
    (hP' : P' -ᵥ A = a₁ • (perpOnRayAB A B C -ᵥ A) + b₁ • (perpOnRayAD A D C -ᵥ A))
    (hQ' : Q' -ᵥ A = a₂ • (perpOnRayAB A B C -ᵥ A) + b₂ • (perpOnRayAD A D C -ᵥ A))
    (hsum1 : a₁ + b₁ ≤ 1) (hsum2 : 1 ≤ a₂ + b₂) :
    ∃ L : P, Wbtw ℝ P' L Q' ∧ Wbtw ℝ (perpOnRayAB A B C) L (perpOnRayAD A D C) := by
  set M := perpOnRayAB A B C
  set N := perpOnRayAD A D C
  set c : ℝ := ‖C -ᵥ A‖ ^ 2
  have hc_pos : 0 < c := sq_pos_of_pos (norm_pos_iff.mpr (vsub_ne_zero.mpr h.ne_ac.symm))
  have hf_val : ∀ (R : P) (a b : ℝ),
      R -ᵥ A = a • (M -ᵥ A) + b • (N -ᵥ A) → innerAffine A C R = (a + b) * c := by
    intro R a b hR
    rw [innerAffine_apply, hR, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      inner_perpOnRayAB_vsub_A_C h, inner_perpOnRayAD_vsub_A_C h]
    ring
  have hfP' : innerAffine A C P' ≤ c := by
    rw [hf_val P' a₁ b₁ hP']
    nlinarith
  have hfQ' : c ≤ innerAffine A C Q' := by
    rw [hf_val Q' a₂ b₂ hQ']
    nlinarith
  obtain ⟨L, hPLQ, hfL⟩ := exists_wbtw_affine_eq (innerAffine A C) hfP' hfQ'
  obtain ⟨w, ⟨hw0, hw1⟩, hwEq⟩ := hPLQ
  let aL : ℝ := (1 - w) * a₁ + w * a₂
  let bL : ℝ := (1 - w) * b₁ + w * b₂
  have hw0' : 0 ≤ 1 - w := sub_nonneg.mpr hw1
  have haL : 0 ≤ aL := add_nonneg (mul_nonneg hw0' ha₁) (mul_nonneg hw0 ha₂)
  have hbL : 0 ≤ bL := add_nonneg (mul_nonneg hw0' hb₁) (mul_nonneg hw0 hb₂)
  have hL_vec : L -ᵥ A = aL • (M -ᵥ A) + bL • (N -ᵥ A) := by
    have hcomb : L -ᵥ A = (1 - w) • (P' -ᵥ A) + w • (Q' -ᵥ A) := by
      rw [← hwEq, AffineMap.lineMap_apply, vadd_vsub_assoc,
        ← vsub_sub_vsub_cancel_right Q' P' A]
      module
    rw [hcomb, hP', hQ']
    dsimp only [aL, bL]
    module
  have hsumL : aL + bL = 1 := by
    have heq : (aL + bL) * c = 1 * c := by
      rw [← hf_val L aL bL hL_vec, hfL, one_mul]
    exact mul_right_cancel₀ hc_pos.ne' heq
  exact ⟨L, ⟨w, ⟨hw0, hw1⟩, hwEq⟩, wbtw_of_vsub_cone_eq haL hbL hsumL hL_vec⟩

private lemma exists_cone_rep_of_wbtw_ray {A R P' : P} (hAR : A ≠ R) (h : Wbtw ℝ A R P') :
    ∃ k : ℝ, 1 ≤ k ∧ P' -ᵥ A = k • (R -ᵥ A) := by
  obtain ⟨t, ⟨ht0, ht1⟩, htEq⟩ := h
  have ht_ne : t ≠ 0 := by
    rintro rfl
    simp only [AffineMap.lineMap_apply_zero] at htEq
    exact hAR htEq
  have ht_pos : 0 < t := lt_of_le_of_ne ht0 ht_ne.symm
  refine ⟨t⁻¹, (one_le_inv₀ ht_pos).mpr ht1, ?_⟩
  have hR : R -ᵥ A = t • (P' -ᵥ A) := by
    rw [← htEq, AffineMap.lineMap_apply, vadd_vsub]
  rw [hR, smul_smul, inv_mul_cancel₀ ht_ne, one_smul]

private lemma wbtw_or_sbtw_of_wbtw_of_ne {A M X B : P} (hAM : A ≠ M)
    (hM : Wbtw ℝ A M B) (hX : Wbtw ℝ A X B) :
    Wbtw ℝ A X M ∨ Sbtw ℝ A M X := by
  obtain ⟨r, ⟨hr0, _⟩, hrEq⟩ := hM
  obtain ⟨t, ⟨ht0, _⟩, htEq⟩ := hX
  have hr_ne : r ≠ 0 := by
    rintro rfl
    simp only [AffineMap.lineMap_apply_zero] at hrEq
    exact hAM hrEq
  have hr_pos : 0 < r := lt_of_le_of_ne hr0 hr_ne.symm
  rcases le_or_gt t r with htr | hrt
  · left
    refine ⟨t / r, ⟨div_nonneg ht0 hr_pos.le, (div_le_one hr_pos).mpr htr⟩, ?_⟩
    apply vsub_left_cancel (p := A)
    rw [AffineMap.lineMap_apply, vadd_vsub, ← hrEq, AffineMap.lineMap_apply, vadd_vsub,
      smul_smul, div_mul_cancel₀ _ hr_ne, ← htEq, AffineMap.lineMap_apply, vadd_vsub]
  · right
    have ht_pos : 0 < t := hr_pos.trans hrt
    have hAB : A ≠ B := by
      rintro rfl
      simp only [AffineMap.lineMap_same] at hrEq
      exact hAM hrEq
    have hAX : A ≠ X := by
      intro hEq
      have h0 : t • (B -ᵥ A) = 0 := by
        have hsub := congrArg (· -ᵥ A) hEq
        rw [vsub_self, ← htEq, AffineMap.lineMap_apply, vadd_vsub] at hsub
        exact hsub.symm
      rcases smul_eq_zero.mp h0 with ht0' | hBA
      · exact ht_pos.ne' ht0'
      · exact hAB (vsub_eq_zero_iff_eq.mp hBA).symm
    have hM_line : M = AffineMap.lineMap A X (r / t) := by
      apply vsub_left_cancel (p := A)
      rw [AffineMap.lineMap_apply, vadd_vsub, ← htEq, AffineMap.lineMap_apply, vadd_vsub,
        smul_smul, div_mul_cancel₀ _ ht_pos.ne', ← hrEq, AffineMap.lineMap_apply, vadd_vsub]
    rw [hM_line, sbtw_lineMap_iff]
    exact ⟨hAX, div_pos hr_pos ht_pos, (div_lt_one ht_pos).mpr hrt⟩

/-! ### Case 1: `Z = C` Fixed via Reflection Principle -/

/-- Reflection perimeter formula on `line[ℝ, A, B]` and `line[ℝ, A, D]`: for `X` on `AB` and
`Y` on `AD`, `trianglePerimeter C Y X` equals
`dist (reflection line[ℝ, A, B] C) X + dist X Y + dist Y (reflection line[ℝ, A, D] C)`. -/
theorem caseA_reflection_perimeter_eq {A B C D X Y : P}
    (hX : Wbtw ℝ A X B) (hY : Wbtw ℝ A Y D) :
    trianglePerimeter C Y X =
      dist (reflection line[ℝ, A, B] C) X + dist X Y + dist Y (reflection line[ℝ, A, D] C) := by
  have hXC : dist X C = dist (reflection line[ℝ, A, B] C) X := by
    rw [dist_comm (reflection line[ℝ, A, B] C) X]
    exact (dist_reflection_eq_of_mem line[ℝ, A, B] hX.mem_affineSpan C).symm
  have hYC : dist Y C = dist Y (reflection line[ℝ, A, D] C) :=
    (dist_reflection_eq_of_mem line[ℝ, A, D] hY.mem_affineSpan C).symm
  rw [trianglePerimeter_def, dist_comm C Y, hYC, dist_comm Y X, hXC]
  ring

/-- In a nonconvex acute quadrangle `ABCD`, the distance between the reflections of `C` across
`line[ℝ, A, B]` and `line[ℝ, A, D]` equals the perimeter of the orthic triangle of
`△(A, perpOnRayAB A B C, perpOnRayAD A D C)`. -/
theorem caseA_reflection_dist_eq_perimeter {A B C D : P}
    (h : IsNonconvexAcuteQuadrangle A B C D) :
    dist (reflection line[ℝ, A, B] C) (reflection line[ℝ, A, D] C) =
      trianglePerimeter C
        (orthicFoot (perpOnRayAB A B C) A (perpOnRayAD A D C))
        (orthicFoot (perpOnRayAD A D C) A (perpOnRayAB A B C)) := by
  have hper := orthic_reflection_dist_eq_perimeter (caseA_isAcuteTriangle h)
  simp only [caseA_orthicFoot_eq_C h, line_AM_eq_line_AB h, line_AN_eq_line_AD h,
    orthicFoot_comm (perpOnRayAB A B C) (perpOnRayAD A D C) A] at hper
  exact hper

/-- Case 1 (`Z = C` fixed): for any `X` on `AB` and `Y` on `AD`, the orthic perimeter of
`△(A, perpOnRayAB A B C, perpOnRayAD A D C)` is at most `trianglePerimeter C Y X`, with equality
if and only if `Y = orthicFoot (perpOnRayAB A B C) A (perpOnRayAD A D C)` and
`X = orthicFoot (perpOnRayAD A D C) A (perpOnRayAB A B C)`. -/
theorem caseA_case1_fixed_C {A B C D X Y : P}
    (h : IsNonconvexAcuteQuadrangle A B C D)
    (hX : Wbtw ℝ A X B) (hY : Wbtw ℝ A Y D) :
    trianglePerimeter C
        (orthicFoot (perpOnRayAB A B C) A (perpOnRayAD A D C))
        (orthicFoot (perpOnRayAD A D C) A (perpOnRayAB A B C)) ≤
      trianglePerimeter C Y X ∧
    (trianglePerimeter C
        (orthicFoot (perpOnRayAB A B C) A (perpOnRayAD A D C))
        (orthicFoot (perpOnRayAD A D C) A (perpOnRayAB A B C)) =
      trianglePerimeter C Y X ↔
      Y = orthicFoot (perpOnRayAB A B C) A (perpOnRayAD A D C) ∧
        X = orthicFoot (perpOnRayAD A D C) A (perpOnRayAB A B C)) := by
  set M := perpOnRayAB A B C
  set N := perpOnRayAD A D C
  set C' := reflection line[ℝ, A, B] C
  set C'' := reflection line[ℝ, A, D] C
  have hle : trianglePerimeter C (orthicFoot M A N) (orthicFoot N A M) ≤
      trianglePerimeter C Y X := by
    calc
      trianglePerimeter C (orthicFoot M A N) (orthicFoot N A M)
          = dist C' C'' := (caseA_reflection_dist_eq_perimeter h).symm
      _ ≤ dist C' X + dist X C'' := dist_triangle C' X C''
      _ ≤ dist C' X + (dist X Y + dist Y C'') := add_le_add le_rfl (dist_triangle X Y C'')
      _ = trianglePerimeter C Y X := by
          rw [caseA_reflection_perimeter_eq hX hY]
          ring
  have hX_AM : X ∈ line[ℝ, A, M] := by
    rw [line_AM_eq_line_AB h]
    exact hX.mem_affineSpan
  have hY_AN : Y ∈ line[ℝ, A, N] := by
    rw [line_AN_eq_line_AD h]
    exact hY.mem_affineSpan
  have hbase := classicalFagnano_fixed_base (caseA_isAcuteTriangle h) hX_AM hY_AN
  rw [caseA_orthicFoot_eq_C h, orthicFoot_comm M N A] at hbase
  exact ⟨hle, hbase.2⟩

/-! ### Case 2: `X ∈ AM`, `Y ∈ AN`, and `Z ∈ BC ∪ CD` with `Z ≠ C` -/

/-- Case 2: if `M = perpOnRayAB A B C` lies on `AB`, `N = perpOnRayAD A D C` lies on `AD`, `X`
lies on `AM`, `Y` lies on `AN`, and `Z` lies on `BC` or `CD` with `Z ≠ C`, then the orthic
perimeter of `△AMN` is strictly less than `trianglePerimeter Z Y X`. -/
theorem caseA_case2_interior_AM_AN {A B C D X Y Z : P}
    (h : IsNonconvexAcuteQuadrangle A B C D)
    (hM : Wbtw ℝ A (perpOnRayAB A B C) B)
    (hN : Wbtw ℝ A (perpOnRayAD A D C) D)
    (hX : Wbtw ℝ A X (perpOnRayAB A B C))
    (hY : Wbtw ℝ A Y (perpOnRayAD A D C))
    (hZ : Wbtw ℝ B Z C ∨ Wbtw ℝ C Z D) (hZC : Z ≠ C) :
    trianglePerimeter C
        (orthicFoot (perpOnRayAB A B C) A (perpOnRayAD A D C))
        (orthicFoot (perpOnRayAD A D C) A (perpOnRayAB A B C)) <
      trianglePerimeter Z Y X := by
  set M := perpOnRayAB A B C
  set N := perpOnRayAD A D C
  set P₀ := orthicFoot N A M
  set Q₀ := orthicFoot M A N
  have hAMN := caseA_isAcuteTriangle h
  have hX' := hX
  obtain ⟨tX, ⟨htX0, htX1⟩, htXEq⟩ := hX'
  have hX_rep : X -ᵥ A = tX • (M -ᵥ A) + (0 : ℝ) • (N -ᵥ A) := by
    rw [← htXEq, AffineMap.lineMap_apply, vadd_vsub, zero_smul, add_zero]
  obtain ⟨s, ⟨hs0, hs1⟩, hsEq⟩ := (caseA_sbtw_M_C_N h).wbtw
  have hC_rep : C -ᵥ A = (1 - s) • (M -ᵥ A) + s • (N -ᵥ A) := by
    rw [← hsEq, AffineMap.lineMap_apply, vadd_vsub_assoc,
      show N -ᵥ M = (N -ᵥ A) - (M -ᵥ A) from (vsub_sub_vsub_cancel_right N M A).symm]
    module
  have hs0' : 0 ≤ 1 - s := sub_nonneg.mpr hs1
  obtain ⟨kB, hkB, hB_rep⟩ := exists_cone_rep_of_wbtw_ray hAMN.ne_ab hM
  obtain ⟨kD, hkD, hD_rep⟩ := exists_cone_rep_of_wbtw_ray hAMN.ne_ca.symm hN
  have hZ_rep : ∃ aZ bZ : ℝ, 0 ≤ aZ ∧ 0 ≤ bZ ∧ 1 ≤ aZ + bZ ∧
      Z -ᵥ A = aZ • (M -ᵥ A) + bZ • (N -ᵥ A) := by
    rcases hZ with hBZC | hCZD
    · obtain ⟨u, ⟨hu0, hu1⟩, huEq⟩ := hBZC
      refine ⟨(1 - u) * kB + u * (1 - s), u * s,
        add_nonneg (mul_nonneg (sub_nonneg.mpr hu1) (by linarith)) (mul_nonneg hu0 hs0'),
        mul_nonneg hu0 hs0, ?_, ?_⟩
      · nlinarith
      · have hZ_comb : Z -ᵥ A = (1 - u) • (B -ᵥ A) + u • (C -ᵥ A) := by
          rw [← huEq, AffineMap.lineMap_apply, vadd_vsub_assoc,
            ← vsub_sub_vsub_cancel_right C B A]
          module
        rw [hZ_comb, hB_rep, hC_rep]
        module
    · obtain ⟨u, ⟨hu0, hu1⟩, huEq⟩ := hCZD
      refine ⟨(1 - u) * (1 - s), (1 - u) * s + u * kD,
        mul_nonneg (sub_nonneg.mpr hu1) hs0',
        add_nonneg (mul_nonneg (sub_nonneg.mpr hu1) hs0) (mul_nonneg hu0 (by linarith)), ?_, ?_⟩
      · nlinarith
      · have hZ_comb : Z -ᵥ A = (1 - u) • (C -ᵥ A) + u • (D -ᵥ A) := by
          rw [← huEq, AffineMap.lineMap_apply, vadd_vsub_assoc,
            ← vsub_sub_vsub_cancel_right D C A]
          module
        rw [hZ_comb, hC_rep, hD_rep]
        module
  obtain ⟨aZ, bZ, haZ, hbZ, hsumZ, hZ_eq⟩ := hZ_rep
  obtain ⟨L, hXLZ, hMLN⟩ := exists_wbtw_MN_on_segment h htX0 le_rfl haZ hbZ hX_rep hZ_eq
    (by linarith) hsumZ
  have hins : IsInscribedInTriangle A M N L Y X :=
    isInscribedInTriangle_iff.mpr ⟨hMLN, hY.symm, hX⟩
  have hfag := classicalFagnanoTheorem hAMN hins
  rw [caseA_orthicFoot_eq_C h, orthicFoot_comm M N A] at hfag
  have hper_le : trianglePerimeter L Y X ≤ trianglePerimeter Z Y X := by
    rw [trianglePerimeter_rev L Y X, trianglePerimeter_rev Z Y X]
    exact trianglePerimeter_le_of_wbtw hXLZ
  by_cases hopt : L = C ∧ Y = Q₀ ∧ X = P₀
  · rcases hopt with ⟨hLC, hYQ, hXP⟩
    have hP₀CZ : Wbtw ℝ P₀ C Z := by
      simpa only [hLC, hXP] using hXLZ
    have hnotcol : ¬ Collinear ℝ ({P₀, Q₀, Z} : Set P) := by
      intro hcol
      have horth_nc : ¬ Collinear ℝ ({C, Q₀, P₀} : Set P) := by
        have hnc := (affineIndependent_iff_not_collinear_set (k := ℝ)).mp
          hAMN.orthic_affineIndependent
        rwa [caseA_orthicFoot_eq_C h, orthicFoot_comm M N A] at hnc
      have hP₀C : P₀ ≠ C := by
        intro hEq
        apply horth_nc
        rw [hEq]
        exact collinear_triple_of_mem_affineSpan_pair (left_mem_affineSpan_pair ℝ C Q₀)
          (right_mem_affineSpan_pair ℝ C Q₀) (left_mem_affineSpan_pair ℝ C Q₀)
      have hP₀Z : P₀ ≠ Z := by
        intro hEq
        have hPC : Wbtw ℝ P₀ C P₀ := by simpa only [← hEq] using hP₀CZ
        exact hP₀C ((wbtw_self_iff ℝ).mp hPC).symm
      have hQ₀_mem : Q₀ ∈ line[ℝ, P₀, Z] :=
        hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hP₀Z
      have hC_mem : C ∈ line[ℝ, P₀, Z] := hP₀CZ.mem_affineSpan
      have hP₀_mem : P₀ ∈ line[ℝ, P₀, Z] := left_mem_affineSpan_pair ℝ P₀ Z
      exact horth_nc (collinear_triple_of_mem_affineSpan_pair hC_mem hQ₀_mem hP₀_mem)
    have hlt := trianglePerimeter_lt_of_wbtw_not_collinear hP₀CZ hZC.symm hnotcol
    rw [trianglePerimeter_rev C Q₀ P₀, trianglePerimeter_rev Z Y X, hYQ, hXP]
    exact hlt
  · have hlt : trianglePerimeter C Q₀ P₀ < trianglePerimeter L Y X :=
      lt_of_le_of_ne hfag.1 (mt hfag.2.mp hopt)
    exact lt_of_lt_of_le hlt hper_le

/-! ### Case 3: Mixed Configurations (`Sbtw ℝ A M X` / `Y ∈ AN` and `Sbtw ℝ A N Y` / `X ∈ AM`) -/

/-- Case 3 (left branch): if `Sbtw ℝ A (perpOnRayAB A B C) X` and `Wbtw ℝ A Y (perpOnRayAD A D C)`,
then for any `Z`, `trianglePerimeter C Q₀ P₀ < trianglePerimeter Z Y X`. -/
theorem caseA_case3_mixed_left {A B C D X Y Z : P}
    (h : IsNonconvexAcuteQuadrangle A B C D)
    (hX : Sbtw ℝ A (perpOnRayAB A B C) X)
    (hY : Wbtw ℝ A Y (perpOnRayAD A D C)) :
    trianglePerimeter C
        (orthicFoot (perpOnRayAB A B C) A (perpOnRayAD A D C))
        (orthicFoot (perpOnRayAD A D C) A (perpOnRayAB A B C)) <
      trianglePerimeter Z Y X := by
  set M := perpOnRayAB A B C
  set N := perpOnRayAD A D C
  set P₀ := orthicFoot N A M
  set Q₀ := orthicFoot M A N
  have hAMN := caseA_isAcuteTriangle h
  obtain ⟨t, ⟨ht0, ht1⟩, htEq⟩ := hX.wbtw
  have ht_ne : t ≠ 0 := by
    rintro rfl
    simp only [AffineMap.lineMap_apply_zero] at htEq
    exact hAMN.ne_ab htEq
  have ht_pos : 0 < t := lt_of_le_of_ne ht0 ht_ne.symm
  have ht_lt : t < 1 := by
    refine lt_of_le_of_ne ht1 ?_
    rintro rfl
    simp only [AffineMap.lineMap_apply_one] at htEq
    exact hX.ne_right htEq.symm
  let k : ℝ := t⁻¹
  have hk_gt : 1 < k := (one_lt_inv₀ ht_pos).mpr ht_lt
  have hX_rep : X -ᵥ A = k • (M -ᵥ A) + (0 : ℝ) • (N -ᵥ A) := by
    have hMA : M -ᵥ A = t • (X -ᵥ A) := by
      rw [← htEq, AffineMap.lineMap_apply, vadd_vsub]
    rw [zero_smul, add_zero, hMA, smul_smul, inv_mul_cancel₀ ht_ne, one_smul]
  have hY' := hY
  obtain ⟨s, ⟨hs0, hs1⟩, hsEq⟩ := hY'
  have hY_rep : Y -ᵥ A = (0 : ℝ) • (M -ᵥ A) + s • (N -ᵥ A) := by
    rw [← hsEq, AffineMap.lineMap_apply, vadd_vsub, zero_smul, zero_add]
  obtain ⟨T, hYTX, hMTN⟩ := exists_wbtw_MN_on_segment h le_rfl hs0 (by linarith) le_rfl
    hY_rep hX_rep (by linarith) (by linarith)
  have hins : IsInscribedInTriangle A M N T Y M :=
    isInscribedInTriangle_iff.mpr ⟨hMTN, hY.symm, wbtw_self_right ℝ A M⟩
  have hfag := classicalFagnanoTheorem hAMN hins
  rw [caseA_orthicFoot_eq_C h, orthicFoot_comm M N A] at hfag
  have hM_ne_P₀ : M ≠ P₀ := hAMN.rotate.rotate.sbtw_orthicFoot.right_ne
  have hlt_fag : trianglePerimeter C Q₀ P₀ < trianglePerimeter T Y M :=
    lt_of_le_of_ne hfag.1 (mt hfag.2.mp (fun hopt ↦ hM_ne_P₀ hopt.2.2))
  have hXM_vec : X -ᵥ M = (-(k - 1)) • (A -ᵥ M) := by
    rw [← vsub_sub_vsub_cancel_right X M A, hX_rep, zero_smul, add_zero,
      ← neg_vsub_eq_vsub_rev M A]
    module
  have hinner_M : 0 < ⟪N -ᵥ M, A -ᵥ M⟫ := by
    rw [real_inner_comm]
    exact (isAcuteTriangle_iff_inner_pos.mp hAMN).2.1
  have hAM_sq : 0 < ‖A -ᵥ M‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (vsub_ne_zero.mpr hAMN.ne_ab))
  have hYM_AM : 0 < ⟪Y -ᵥ M, A -ᵥ M⟫ := by
    have hYM_vec : Y -ᵥ M = (1 - s) • (A -ᵥ M) + s • (N -ᵥ M) := by
      rw [← vsub_sub_vsub_cancel_right Y M A, hY_rep, zero_smul, zero_add,
        show A -ᵥ M = -(M -ᵥ A) from (neg_vsub_eq_vsub_rev M A).symm,
        show N -ᵥ M = (N -ᵥ A) - (M -ᵥ A) from (vsub_sub_vsub_cancel_right N M A).symm]
      module
    rw [hYM_vec, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    let m : ℝ := min (‖A -ᵥ M‖ ^ 2) ⟪N -ᵥ M, A -ᵥ M⟫
    have hm_pos : 0 < m := lt_min hAM_sq hinner_M
    have h1 : (1 - s) * m ≤ (1 - s) * ‖A -ᵥ M‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (sub_nonneg.mpr hs1)
    have h2 : s * m ≤ s * ⟪N -ᵥ M, A -ᵥ M⟫ :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hs0
    linarith
  have hYM_XM : ⟪Y -ᵥ M, X -ᵥ M⟫ < 0 := by
    rw [hXM_vec, inner_smul_right]
    nlinarith
  have hYM_lt : dist Y M < dist Y X := dist_lt_of_inner_neg hYM_XM
  obtain ⟨u, ⟨hu0, _⟩, huEq⟩ := hMTN
  have hTM_XM : ⟪T -ᵥ M, X -ᵥ M⟫ ≤ 0 := by
    have hTM_vec : T -ᵥ M = u • (N -ᵥ M) := by
      rw [← huEq, AffineMap.lineMap_apply, vadd_vsub]
    rw [hTM_vec, hXM_vec, real_inner_smul_left, inner_smul_right]
    have hmul : 0 ≤ u * ((k - 1) * ⟪N -ᵥ M, A -ᵥ M⟫) := by positivity
    linarith
  have hTM_lt : dist T M < dist T X := dist_lt_of_inner_nonpos hTM_XM hX.right_ne
  have hdist_YTX : dist T Y + dist T X = dist Y X := by
    rw [dist_comm T Y]
    exact (dist_eq_add_dist_iff_wbtw.mpr hYTX).symm
  have hper_TMY : trianglePerimeter T Y M < 2 * dist Y X := by
    rw [trianglePerimeter_def, dist_comm M T]
    linarith
  have htri : dist Y X ≤ dist Z Y + dist X Z := by
    rw [dist_comm Z Y, dist_comm X Z]
    exact dist_triangle Y Z X
  have hper_ZYX : 2 * dist Y X ≤ trianglePerimeter Z Y X := by
    rw [trianglePerimeter_def]
    linarith
  linarith

/-- Case 3 (right branch): if `Wbtw ℝ A X (perpOnRayAB A B C)` and
`Sbtw ℝ A (perpOnRayAD A D C) Y`, then for any `Z`,
`trianglePerimeter C Q₀ P₀ < trianglePerimeter Z Y X`. -/
theorem caseA_case3_mixed_right {A B C D X Y Z : P}
    (h : IsNonconvexAcuteQuadrangle A B C D)
    (hX : Wbtw ℝ A X (perpOnRayAB A B C))
    (hY : Sbtw ℝ A (perpOnRayAD A D C) Y) :
    trianglePerimeter C
        (orthicFoot (perpOnRayAB A B C) A (perpOnRayAD A D C))
        (orthicFoot (perpOnRayAD A D C) A (perpOnRayAB A B C)) <
      trianglePerimeter Z Y X := by
  have hlt := caseA_case3_mixed_left (Z := Z) h.symm
    (by rwa [← perpOnRayAD_eq_perpOnRayAB])
    (by rwa [perpOnRayAD_eq_perpOnRayAB])
  rw [perpOnRayAD_eq_perpOnRayAB A B C, ← perpOnRayAD_eq_perpOnRayAB A D C,
    trianglePerimeter_comm_right C, trianglePerimeter_comm_right Z] at hlt
  exact hlt

/-! ### Case 4: `Sbtw ℝ A M X` and `Sbtw ℝ A N Y` -/

/-- Case 4: if `Sbtw ℝ A (perpOnRayAB A B C) X` and `Sbtw ℝ A (perpOnRayAD A D C) Y`, then for
any `Z`, `trianglePerimeter C Q₀ P₀ < trianglePerimeter Z Y X`. -/
theorem caseA_case4_extended_MB_ND {A B C D X Y Z : P}
    (h : IsNonconvexAcuteQuadrangle A B C D)
    (hX : Sbtw ℝ A (perpOnRayAB A B C) X)
    (hY : Sbtw ℝ A (perpOnRayAD A D C) Y) :
    trianglePerimeter C
        (orthicFoot (perpOnRayAB A B C) A (perpOnRayAD A D C))
        (orthicFoot (perpOnRayAD A D C) A (perpOnRayAB A B C)) <
      trianglePerimeter Z Y X := by
  set M := perpOnRayAB A B C
  set N := perpOnRayAD A D C
  have hAMN := caseA_isAcuteTriangle h
  have hMN_lt : dist M N < dist X Y :=
    fact_one_extend_side_dist_lt hAMN hX.wbtw hY.wbtw (Or.inl hX.right_ne)
  have hper_lt : trianglePerimeter C (orthicFoot M A N) (orthicFoot N A M) < 2 * dist M N := by
    have hside := (orthic_perimeter_lt_two_mul_sides hAMN).2.1
    rwa [caseA_orthicFoot_eq_C h, orthicFoot_comm M N A] at hside
  have htri : dist X Y ≤ dist X Z + dist Z Y := dist_triangle X Z Y
  have hper_ZYX : 2 * dist X Y ≤ trianglePerimeter Z Y X := by
    rw [trianglePerimeter_def, dist_comm Y X]
    linarith
  linarith

/-! ### Combined Case (A) Theorem and Upper-Bound Remark -/

/-- **Case (A) of the Generalized Fagnano Theorem**: when `M = perpOnRayAB A B C` lies on `AB` and
`N = perpOnRayAD A D C` lies on `AD`, the orthic triangle `(P₀, Q₀, C)` of `△AMN`—where
`P₀ = orthicFoot N A M` and `Q₀ = orthicFoot M A N`—is the unique minimal-perimeter admissible
triangle for `ABCD`. -/
theorem caseA_minPerimeter {A B C D X Y Z : P}
    (h : IsNonconvexAcuteQuadrangle A B C D)
    (hM : Wbtw ℝ A (perpOnRayAB A B C) B)
    (hN : Wbtw ℝ A (perpOnRayAD A D C) D)
    (hadm : IsAdmissibleGenFagnano A B C D X Y Z) :
    trianglePerimeter
        (orthicFoot (perpOnRayAD A D C) A (perpOnRayAB A B C))
        (orthicFoot (perpOnRayAB A B C) A (perpOnRayAD A D C)) C ≤
      trianglePerimeter X Y Z ∧
    (trianglePerimeter
        (orthicFoot (perpOnRayAD A D C) A (perpOnRayAB A B C))
        (orthicFoot (perpOnRayAB A B C) A (perpOnRayAD A D C)) C =
      trianglePerimeter X Y Z ↔
      X = orthicFoot (perpOnRayAD A D C) A (perpOnRayAB A B C) ∧
        Y = orthicFoot (perpOnRayAB A B C) A (perpOnRayAD A D C) ∧ Z = C) := by
  set M := perpOnRayAB A B C
  set N := perpOnRayAD A D C
  set P₀ := orthicFoot N A M
  set Q₀ := orthicFoot M A N
  obtain ⟨hAXB, hAYD, hZ⟩ := isAdmissibleGenFagnano_iff.mp hadm
  rw [trianglePerimeter_rev P₀ Q₀ C, trianglePerimeter_rev X Y Z]
  by_cases hZC : Z = C
  · subst hZC
    have hcase1 := caseA_case1_fixed_C h hAXB hAYD
    refine ⟨hcase1.1, hcase1.2.trans ?_⟩
    tauto
  · have hAMN := caseA_isAcuteTriangle h
    have hlt : trianglePerimeter C Q₀ P₀ < trianglePerimeter Z Y X := by
      rcases wbtw_or_sbtw_of_wbtw_of_ne hAMN.ne_ab hM hAXB with hXM | hMX
      · rcases wbtw_or_sbtw_of_wbtw_of_ne hAMN.ne_ca.symm hN hAYD with hYN | hNY
        · exact caseA_case2_interior_AM_AN h hM hN hXM hYN hZ hZC
        · exact caseA_case3_mixed_right h hXM hNY
      · rcases wbtw_or_sbtw_of_wbtw_of_ne hAMN.ne_ca.symm hN hAYD with hYN | hNY
        · exact caseA_case3_mixed_left h hMX hYN
        · exact caseA_case4_extended_MB_ND h hMX hNY
    refine ⟨hlt.le, ⟨fun heq ↦ (hlt.ne heq).elim, ?_⟩⟩
    rintro ⟨_, _, rfl⟩
    exact (hZC rfl).elim

/-- Upper-bound Remark for Case (A): the minimal orthic perimeter of `△AMN` is strictly less than
`2 * dist (perpOnRayAB A B C) (perpOnRayAD A D C)`. -/
theorem caseA_minPerimeter_lt_two_mul_dist {A B C D : P}
    (h : IsNonconvexAcuteQuadrangle A B C D) :
    trianglePerimeter
        (orthicFoot (perpOnRayAD A D C) A (perpOnRayAB A B C))
        (orthicFoot (perpOnRayAB A B C) A (perpOnRayAD A D C)) C <
      2 * dist (perpOnRayAB A B C) (perpOnRayAD A D C) := by
  have hper := (orthic_perimeter_lt_two_mul_sides (caseA_isAcuteTriangle h)).2.1
  rwa [caseA_orthicFoot_eq_C h, orthicFoot_comm (perpOnRayAB A B C) (perpOnRayAD A D C) A,
    ← trianglePerimeter_rev] at hper

end CaseA

end Papers.arxiv_2601_11552
