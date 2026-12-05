module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Triloki Nath and Manohar Choudhary, "Minimal Perimeter Triangle in Nonconvex Quadrangle:
Generalized Fagnano Problem", arXiv:2601.11552, https://arxiv.org/abs/2601.11552. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2601_11552/README.md. -/

public import Papers.arxiv_2601_11552.ClassicalFagnano
public import Papers.arxiv_2601_11552.QuadrangleGeometry

import Papers.arxiv_2601_11552.TriangleInequalities

/-!
# Case (B) of the Generalized Fagnano Problem (`arXiv:2601.11552`)

Formalization of Case (B) of Theorem `\label{maintheorem}` and its upper-bound Remark in general
real inner-product affine spaces (without finite-dimensionality assumptions), following Triloki Nath
and Manohar Choudhary, *Minimal Perimeter Triangle in Nonconvex Quadrangle: Generalized Fagnano
Problem* (`FNC_Final_Draft.tex`):

* **Crossing helper on `BW`**: `exists_wbtw_BW_of_XZ` constructs, for any `X ∈ AB` and `Z ∈ CD`
  with `Z ≠ C`, the crossing point `S` of segment `XZ` with `BW` using the affine coordinates
  `Q' -ᵥ B = x₁ • (A -ᵥ B) + x₂ • (W -ᵥ B)` and orthogonal affine functional `g Q' = ⟪Q' -ᵥ B, n⟫`,
  proving `Wbtw ℝ X S Z`, `Wbtw ℝ B S W`, `S ≠ Z`, and `∀ Y, Wbtw ℝ A Y W → ¬ Wbtw ℝ S Z Y`.
* **Subcases 5.1–5.4**: `caseB_subcase51`, `caseB_subcase52`, `caseB_subcase53`, and
  `caseB_subcase54` prove minimality and uniqueness (in Subcase 5.1) and strict suboptimality (in
  Subcases 5.2–5.4) of the orthic triangle of `△(A, B, extBCtoAD h)` when `perpOnRayAB A B C`
  misses segment `AB`.
* **Unified Case (B) and symmetric Case (B)**: `caseB_minPerimeter` and `caseB_symm_minPerimeter`
  establish global minimality and uniqueness over all `IsAdmissibleGenFagnano A B C D X Y Z` when
  either perpendicular ray misses its side.
* **Upper-bound Remark**: `caseB_minPerimeter_lt_two_mul_dist` and
  `caseB_symm_minPerimeter_lt_two_mul_dist` show the Case (B) minimal perimeter is strictly less
  than `2 * dist B (extBCtoAD h)` (respectively `2 * dist D (extBCtoAD h.symm)`).

## Main declarations

* `Papers.arxiv_2601_11552.exists_wbtw_BW_of_XZ`
* `Papers.arxiv_2601_11552.caseB_subcase51`, `Papers.arxiv_2601_11552.caseB_subcase52`,
  `Papers.arxiv_2601_11552.caseB_subcase53`, `Papers.arxiv_2601_11552.caseB_subcase54`
* `Papers.arxiv_2601_11552.caseB_minPerimeter`,
  `Papers.arxiv_2601_11552.caseB_symm_minPerimeter`
* `Papers.arxiv_2601_11552.caseB_minPerimeter_lt_two_mul_dist`,
  `Papers.arxiv_2601_11552.caseB_symm_minPerimeter_lt_two_mul_dist`

## Source correspondence

Formalizes Case (B) of Theorem `\label{maintheorem}` and the concluding Remark of
`FNC_Final_Draft.tex` (Section 4):
* Theorem `\label{maintheorem}` Case (B) statement (line 183) and proof setup (lines 445–456):
  `caseB_minPerimeter`, `caseB_symm_minPerimeter`.
* Subcase 5.1 (lines 460–464): `caseB_subcase51`.
* Subcase 5.2 (lines 473–483): `caseB_subcase52`.
* Crossing intersection of `XZ` with `BW` (used in Subcases 5.3–5.4, lines 498–527):
  `exists_wbtw_BW_of_XZ`.
* Subcase 5.3 (lines 497–500): `caseB_subcase53`.
* Subcase 5.4 (lines 512–527): `caseB_subcase54`.
* Remark on the $2|BW|$ upper bound (lines 552–555): `caseB_minPerimeter_lt_two_mul_dist`,
  `caseB_symm_minPerimeter_lt_two_mul_dist`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_11552

open EuclideanGeometry
open scoped Real EuclideanGeometry RealInnerProductSpace

section CaseB

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-! ### Private Helpers -/

private lemma eq_zero_of_smul_vsub_add_smul_vsub_caseB {A B D : P}
    (h : AffineIndependent ℝ ![A, B, D]) {c₁ c₂ : ℝ}
    (hc : c₁ • (B -ᵥ A) + c₂ • (D -ᵥ A) = 0) : c₁ = 0 ∧ c₂ = 0 := by
  let w : Fin 3 → ℝ := ![-(c₁ + c₂), c₁, c₂]
  have hwsum : ∑ i : Fin 3, w i = 0 := by simp [w, Fin.sum_univ_three]
  have hcomb : Finset.univ.weightedVSub ![A, B, D] w = 0 := by
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hwsum A,
      Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three]
    simpa [w] using hc
  have h0 := h Finset.univ w hwsum hcomb
  exact ⟨h0 1 (Finset.mem_univ _), h0 2 (Finset.mem_univ _)⟩

private lemma linear_indep_vsub_base_B {A B C D : P}
    (h : IsNonconvexAcuteQuadrangle A B C D) {a b : ℝ}
    (hab : a • (A -ᵥ B) + b • (extBCtoAD h -ᵥ B) = 0) : a = 0 ∧ b = 0 := by
  obtain ⟨t, ht, hWt⟩ := (extBCtoAD_sbtw_ad h).mem_image_Ioo
  rw [Set.mem_Ioo] at ht
  have hWA : extBCtoAD h -ᵥ A = t • (D -ᵥ A) := by
    rw [← hWt, AffineMap.lineMap_apply, vadd_vsub]
  have hWB : extBCtoAD h -ᵥ B = t • (D -ᵥ A) - (B -ᵥ A) := by
    rw [← vsub_sub_vsub_cancel_right (extBCtoAD h) B A, hWA]
  have hcomb : (-(a + b)) • (B -ᵥ A) + (b * t) • (D -ᵥ A) = 0 := by
    rw [← neg_vsub_eq_vsub_rev B A, hWB] at hab
    calc
      (-(a + b)) • (B -ᵥ A) + (b * t) • (D -ᵥ A)
          = a • (-(B -ᵥ A)) + b • (t • (D -ᵥ A) - (B -ᵥ A)) := by module
      _ = 0 := hab
  obtain ⟨hc1, hc2⟩ := eq_zero_of_smul_vsub_add_smul_vsub_caseB h.affineIndependent hcomb
  have hb : b = 0 := (mul_eq_zero.mp hc2).resolve_right ht.1.ne'
  exact ⟨by linarith, hb⟩

private lemma wbtw_split_of_sbtw {A W D Y : P} (hAWD : Sbtw ℝ A W D) (hAYD : Wbtw ℝ A Y D) :
    Wbtw ℝ A Y W ∨ (Wbtw ℝ W Y D ∧ Y ≠ W) := by
  obtain ⟨t₀, ht₀, hWt₀⟩ := hAWD.mem_image_Ioo
  rw [Set.mem_Ioo] at ht₀
  obtain ⟨t, ht, hYt⟩ := hAYD
  rcases le_or_gt t t₀ with htt₀ | ht₀t
  · left
    refine ⟨t / t₀, ⟨div_nonneg ht.1 ht₀.1.le, (div_le_one ht₀.1).mpr htt₀⟩, ?_⟩
    rw [← hYt, ← hWt₀, AffineMap.lineMap_apply, AffineMap.lineMap_apply,
      AffineMap.lineMap_apply, vadd_vsub, smul_smul, div_mul_cancel₀ _ ht₀.1.ne']
  · right
    have h1mt₀ : 0 < 1 - t₀ := sub_pos.mpr ht₀.2
    refine ⟨⟨(t - t₀) / (1 - t₀),
      ⟨div_nonneg (sub_nonneg.mpr ht₀t.le) h1mt₀.le,
        (div_le_one h1mt₀).mpr (sub_le_sub_right ht.2 t₀)⟩, ?_⟩, ?_⟩
    · apply vsub_left_cancel (p := A)
      rw [← hYt, ← hWt₀, AffineMap.lineMap_apply, AffineMap.lineMap_apply,
        AffineMap.lineMap_apply, vadd_vsub_assoc, vadd_vsub, vsub_vadd_eq_vsub_sub,
        show D -ᵥ A - t₀ • (D -ᵥ A) = (1 - t₀) • (D -ᵥ A) by module,
        smul_smul, div_mul_cancel₀ _ h1mt₀.ne', ← add_smul, sub_add_cancel, vadd_vsub]
    · intro hYW
      have hsub : (t - t₀) • (D -ᵥ A) = 0 := by
        have h1 : t • (D -ᵥ A) = t₀ • (D -ᵥ A) := by
          have h := congrArg (· -ᵥ A) hYW
          rwa [← hYt, ← hWt₀, AffineMap.lineMap_apply, vadd_vsub,
            AffineMap.lineMap_apply, vadd_vsub] at h
        rw [sub_smul, h1, sub_self]
      rcases smul_eq_zero.mp hsub with h0 | hDA
      · linarith
      · exact hAWD.left_ne_right (vsub_eq_zero_iff_eq.mp hDA).symm

private lemma vsub_eq_neg_smul_of_sbtw_of_wbtw {A W D Y : P} (hAWD : Sbtw ℝ A W D)
    (hY : Wbtw ℝ W Y D) (hYW : Y ≠ W) :
    ∃ c : ℝ, 0 < c ∧ Y -ᵥ W = (-c) • (A -ᵥ W) := by
  obtain ⟨t, ht, hWt⟩ := hAWD.mem_image_Ioo
  rw [Set.mem_Ioo] at ht
  obtain ⟨s, hs, hYs⟩ := hY
  have hs_pos : 0 < s := by
    refine lt_of_le_of_ne hs.1 fun h0 ↦ hYW ?_
    rw [← hYs, ← h0, AffineMap.lineMap_apply_zero]
  have hDA : D -ᵥ A = t⁻¹ • (W -ᵥ A) := by
    rw [← hWt, AffineMap.lineMap_apply, vadd_vsub, smul_smul, inv_mul_cancel₀ ht.1.ne', one_smul]
  have hDW : D -ᵥ W = (-(t⁻¹ - 1)) • (A -ᵥ W) := by
    rw [← vsub_sub_vsub_cancel_right D W A, hDA, ← neg_vsub_eq_vsub_rev A W]
    module
  have htin : 1 < t⁻¹ := (one_lt_inv₀ ht.1).mpr ht.2
  refine ⟨s * (t⁻¹ - 1), mul_pos hs_pos (sub_pos.mpr htin), ?_⟩
  rw [← hYs, AffineMap.lineMap_apply, vadd_vsub, hDW, smul_smul]
  ring_nf

private lemma dist_lt_of_wbtw_AB_of_wbtw_WD {A B C D X Y : P}
    (h : IsNonconvexAcuteQuadrangle A B C D) (hM : ¬ Wbtw ℝ A (perpOnRayAB A B C) B)
    (hX : Wbtw ℝ A X B) (hY : Wbtw ℝ (extBCtoAD h) Y D) (hYW : Y ≠ extBCtoAD h) :
    dist X (extBCtoAD h) < dist X Y := by
  set W : P := extBCtoAD h
  have hABW := caseB_isAcuteTriangle h hM
  obtain ⟨c, hc_pos, hYW_eq⟩ := vsub_eq_neg_smul_of_sbtw_of_wbtw (extBCtoAD_sbtw_ad h) hY hYW
  obtain ⟨r, hr, hXr⟩ := hX
  have hXW_eq : X -ᵥ W = (1 - r) • (A -ᵥ W) + r • (B -ᵥ W) := by
    rw [← hXr, AffineMap.lineMap_apply, vadd_vsub_assoc,
      show B -ᵥ A = (B -ᵥ W) - (A -ᵥ W) from (vsub_sub_vsub_cancel_right B A W).symm]
    module
  have hAW_pos : 0 < ‖A -ᵥ W‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (vsub_ne_zero.mpr hABW.ne_ca.symm))
  have hABW_W : 0 < ⟪B -ᵥ W, A -ᵥ W⟫ := by
    rw [real_inner_comm]
    exact (isAcuteTriangle_iff_inner_pos.mp hABW).2.2
  have hXWAW_pos : 0 < ⟪X -ᵥ W, A -ᵥ W⟫ := by
    rw [hXW_eq, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
    · simpa using hAW_pos
    · have h1 : 0 ≤ (1 - r) * ‖A -ᵥ W‖ ^ 2 := mul_nonneg (sub_nonneg.mpr hr.2) hAW_pos.le
      have h2 : 0 < r * ⟪B -ᵥ W, A -ᵥ W⟫ := mul_pos hr_pos hABW_W
      linarith
  have hinner_neg : ⟪X -ᵥ W, Y -ᵥ W⟫ < 0 := by
    rw [hYW_eq, real_inner_smul_right]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos hc_pos) hXWAW_pos
  exact dist_lt_of_inner_neg hinner_neg

private lemma dist_lt_of_wbtw_BW_of_wbtw_WD {A B C D Q Y : P}
    (h : IsNonconvexAcuteQuadrangle A B C D) (hM : ¬ Wbtw ℝ A (perpOnRayAB A B C) B)
    (hQ : Wbtw ℝ B Q (extBCtoAD h)) (hY : Wbtw ℝ (extBCtoAD h) Y D) (hYW : Y ≠ extBCtoAD h) :
    dist Q (extBCtoAD h) < dist Q Y := by
  set W : P := extBCtoAD h
  have hABW := caseB_isAcuteTriangle h hM
  obtain ⟨c, hc_pos, hYW_eq⟩ := vsub_eq_neg_smul_of_sbtw_of_wbtw (extBCtoAD_sbtw_ad h) hY hYW
  obtain ⟨u, hu, hQu⟩ := hQ.symm
  have hQW_eq : Q -ᵥ W = u • (B -ᵥ W) := by
    rw [← hQu, AffineMap.lineMap_apply, vadd_vsub]
  have hABW_W : 0 < ⟪B -ᵥ W, A -ᵥ W⟫ := by
    rw [real_inner_comm]
    exact (isAcuteTriangle_iff_inner_pos.mp hABW).2.2
  have hinner_nonpos : ⟪Q -ᵥ W, Y -ᵥ W⟫ ≤ 0 := by
    rw [hQW_eq, hYW_eq, real_inner_smul_left, real_inner_smul_right]
    have h1 : 0 ≤ u * c * ⟪B -ᵥ W, A -ᵥ W⟫ := mul_nonneg (mul_nonneg hu.1 hc_pos.le) hABW_W.le
    dsimp only [W] at h1
    linarith
  exact dist_lt_of_inner_nonpos hinner_nonpos hYW

private lemma caseB_per_lt_of_wbtw_AB_BW {A B C D X Q : P}
    (h : IsNonconvexAcuteQuadrangle A B C D) (hM : ¬ Wbtw ℝ A (perpOnRayAB A B C) B)
    (hX : Wbtw ℝ A X B) (hQ : Wbtw ℝ B Q (extBCtoAD h)) :
    trianglePerimeter (orthicFoot (extBCtoAD h) A B) (orthicFoot B (extBCtoAD h) A)
        (orthicFoot A B (extBCtoAD h)) <
      trianglePerimeter X (extBCtoAD h) Q := by
  set W : P := extBCtoAD h
  have hABW := caseB_isAcuteTriangle h hM
  have hins : IsInscribedInTriangle A B W Q W X :=
    isInscribedInTriangle_iff.mpr ⟨hQ, wbtw_self_left ℝ W A, hX⟩
  obtain ⟨hle, heq_iff⟩ := classicalFagnanoTheorem hABW hins
  have hne : ¬ (Q = orthicFoot A B W ∧ W = orthicFoot B W A ∧ X = orthicFoot W A B) := by
    rintro ⟨_, hW, _⟩
    exact hABW.rotate.sbtw_orthicFoot.ne_left hW.symm
  have hlt : trianglePerimeter (orthicFoot A B W) (orthicFoot B W A) (orthicFoot W A B) <
      trianglePerimeter Q W X :=
    lt_of_le_of_ne hle fun heq ↦ hne (heq_iff.mp heq)
  have hper_eq : trianglePerimeter Q W X = trianglePerimeter X W Q := by
    simp only [trianglePerimeter_def, dist_comm]
    ring
  rw [trianglePerimeter_rev (orthicFoot A B W), hper_eq] at hlt
  exact hlt

private lemma perpOnRayAD_eq_perpOnRayAB_caseB (A D C : P) :
    perpOnRayAD A D C = perpOnRayAB A D C := by
  rw [perpOnRayAD_def, perpOnRayAB_def]

/-! ### Crossing Helper on `BW` -/

/-- For any points `X` on segment `AB` and `Z` on segment `CD` with `Z ≠ C` in a nonconvex acute
quadrangle `ABCD`, the segment `XZ` meets segment `B (extBCtoAD h)` at a point `S ≠ Z` such that
`¬ Wbtw ℝ S Z Y` for every `Y` on segment `A (extBCtoAD h)`. -/
theorem exists_wbtw_BW_of_XZ {A B C D X Z : P}
    (h : IsNonconvexAcuteQuadrangle A B C D)
    (hX : Wbtw ℝ A X B) (hZ : Wbtw ℝ C Z D) (hZC : Z ≠ C) :
    ∃ S : P, Wbtw ℝ X S Z ∧ Wbtw ℝ B S (extBCtoAD h) ∧ S ≠ Z ∧
      ∀ Y : P, Wbtw ℝ A Y (extBCtoAD h) → ¬ Wbtw ℝ S Z Y := by
  set W : P := extBCtoAD h
  have hAWD : Sbtw ℝ A W D := extBCtoAD_sbtw_ad h
  have hBCW : Sbtw ℝ B C W := extBCtoAD_sbtw_bc h
  set u : V := W -ᵥ B
  set v : V := A -ᵥ B
  set n : V := v - (⟪v, u⟫ / ‖u‖ ^ 2) • u
  have hu_ne : u ≠ 0 := vsub_ne_zero.mpr hBCW.left_ne_right.symm
  have hu_sq : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu_ne)
  have hun : ⟪u, n⟫ = 0 := by
    dsimp only [n]
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ hu_sq.ne', real_inner_comm, sub_self]
  have hn_ne : n ≠ 0 := by
    intro hn0
    have hzero : (1 : ℝ) • v + (-(⟪v, u⟫ / ‖u‖ ^ 2)) • u = 0 := by
      rw [one_smul, neg_smul, ← sub_eq_add_neg]
      exact hn0
    exact one_ne_zero (linear_indep_vsub_base_B h hzero).1
  have hvn_pos : 0 < ⟪v, n⟫ := by
    have hv_split : v = n + (⟪v, u⟫ / ‖u‖ ^ 2) • u := by dsimp only [n]; module
    rw [hv_split, inner_add_left, real_inner_smul_left, hun, mul_zero, add_zero,
      real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hn_ne)
  let g : P →ᵃ[ℝ] ℝ :=
    { toFun := fun Q' ↦ ⟪Q' -ᵥ B, n⟫
      linear :=
        { toFun := fun w ↦ ⟪w, n⟫
          map_add' := fun x y ↦ inner_add_left x y n
          map_smul' := fun r x ↦ by simp [real_inner_smul_left] }
      map_vadd' := fun p w ↦ by
        change ⟪(w +ᵥ p) -ᵥ B, n⟫ = ⟪w, n⟫ + ⟪p -ᵥ B, n⟫
        rw [vadd_vsub_assoc, inner_add_left] }
  have hgW : g W = 0 := by change ⟪u, n⟫ = 0; exact hun
  have hgA : g A = ⟪v, n⟫ := rfl
  obtain ⟨s, hs, hCs⟩ := hBCW.mem_image_Ioo
  rw [Set.mem_Ioo] at hs
  have hCB : C -ᵥ B = s • u := by rw [← hCs, AffineMap.lineMap_apply, vadd_vsub]
  obtain ⟨t, ht, hWt⟩ := hAWD.mem_image_Ioo
  rw [Set.mem_Ioo] at ht
  have hWA : W -ᵥ A = t • (D -ᵥ A) := by rw [← hWt, AffineMap.lineMap_apply, vadd_vsub]
  have hDA : D -ᵥ A = t⁻¹ • (u - v) := by
    have huv : W -ᵥ A = u - v := (vsub_sub_vsub_cancel_right W A B).symm
    rw [← huv, hWA, smul_smul, inv_mul_cancel₀ ht.1.ne', one_smul]
  have hDB : D -ᵥ B = (1 - t⁻¹) • v + t⁻¹ • u := by
    rw [← vsub_add_vsub_cancel D A B, hDA]
    change t⁻¹ • (u - v) + v = (1 - t⁻¹) • v + t⁻¹ • u
    module
  have h1_sub_neg : 1 - t⁻¹ < 0 := sub_neg.mpr ((one_lt_inv₀ ht.1).mpr ht.2)
  obtain ⟨r₁, hr₁, hXr₁⟩ := hX.symm
  have hXB : X -ᵥ B = r₁ • v := by rw [← hXr₁, AffineMap.lineMap_apply, vadd_vsub]
  have hgX : 0 ≤ g X := by
    change 0 ≤ ⟪X -ᵥ B, n⟫
    rw [hXB, real_inner_smul_left]
    exact mul_nonneg hr₁.1 hvn_pos.le
  obtain ⟨r₂, hr₂, hZr₂⟩ := hZ
  have hr₂_pos : 0 < r₂ := by
    refine lt_of_le_of_ne hr₂.1 fun h0 ↦ hZC ?_
    rw [← hZr₂, ← h0, AffineMap.lineMap_apply_zero]
  have hZB : Z -ᵥ B = (r₂ * (1 - t⁻¹)) • v + ((1 - r₂) * s + r₂ * t⁻¹) • u := by
    have h1 : Z -ᵥ B = r₂ • (D -ᵥ C) + (C -ᵥ B) := by
      rw [← hZr₂, AffineMap.lineMap_apply, vadd_vsub_assoc]
    rw [show D -ᵥ C = (D -ᵥ B) - (C -ᵥ B) from (vsub_sub_vsub_cancel_right D C B).symm,
      hDB, hCB] at h1
    rw [h1]
    module
  have hgZ : g Z < 0 := by
    change ⟪Z -ᵥ B, n⟫ < 0
    rw [hZB, inner_add_left, real_inner_smul_left, real_inner_smul_left, hun, mul_zero, add_zero]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hr₂_pos h1_sub_neg) hvn_pos
  obtain ⟨S, hZSX, hgS⟩ := exists_wbtw_affine_eq g hgZ.le hgX
  have hXSZ : Wbtw ℝ X S Z := hZSX.symm
  have ⟨lam, hlam, hSlam⟩ := hXSZ
  have hSB : S -ᵥ B = ((1 - lam) * r₁ + lam * (r₂ * (1 - t⁻¹))) • v +
      (lam * ((1 - r₂) * s + r₂ * t⁻¹)) • u := by
    have h1 : S -ᵥ B = lam • (Z -ᵥ X) + (X -ᵥ B) := by
      rw [← hSlam, AffineMap.lineMap_apply, vadd_vsub_assoc]
    rw [show Z -ᵥ X = (Z -ᵥ B) - (X -ᵥ B) from (vsub_sub_vsub_cancel_right Z X B).symm,
      hZB, hXB] at h1
    rw [h1]
    module
  have hx₁_zero : (1 - lam) * r₁ + lam * (r₂ * (1 - t⁻¹)) = 0 := by
    have h0 : ((1 - lam) * r₁ + lam * (r₂ * (1 - t⁻¹))) * ⟪v, n⟫ = 0 := by
      have hgs : g S = 0 := hgS
      change ⟪S -ᵥ B, n⟫ = 0 at hgs
      rwa [hSB, inner_add_left, real_inner_smul_left, real_inner_smul_left, hun, mul_zero,
        add_zero] at hgs
    exact (mul_eq_zero.mp h0).resolve_right hvn_pos.ne'
  let x₂ : ℝ := lam * ((1 - r₂) * s + r₂ * t⁻¹)
  have hx₂_eq : x₂ = lam * (1 - r₂) * s + (1 - lam) * r₁ + lam * r₂ := by
    dsimp only [x₂]
    linarith
  have hx₂_nonneg : 0 ≤ x₂ := by
    rw [hx₂_eq]
    have h1 : 0 ≤ lam * (1 - r₂) * s :=
      mul_nonneg (mul_nonneg hlam.1 (sub_nonneg.mpr hr₂.2)) hs.1.le
    have h2 : 0 ≤ (1 - lam) * r₁ := mul_nonneg (sub_nonneg.mpr hlam.2) hr₁.1
    have h3 : 0 ≤ lam * r₂ := mul_nonneg hlam.1 hr₂.1
    linarith
  have hx₂_le_one : x₂ ≤ 1 := by
    rw [hx₂_eq]
    have h1 : lam * (1 - r₂) * s ≤ lam * (1 - r₂) :=
      mul_le_of_le_one_right (mul_nonneg hlam.1 (sub_nonneg.mpr hr₂.2)) hs.2.le
    have h2 : (1 - lam) * r₁ ≤ 1 - lam :=
      mul_le_of_le_one_right (sub_nonneg.mpr hlam.2) hr₁.2
    linarith
  have hBSW : Wbtw ℝ B S W := by
    refine ⟨x₂, ⟨hx₂_nonneg, hx₂_le_one⟩, ?_⟩
    apply vsub_left_cancel (p := B)
    rw [AffineMap.lineMap_apply, vadd_vsub, hSB, hx₁_zero, zero_smul, zero_add]
  have hSZ : S ≠ Z := by
    rintro rfl
    linarith
  have hnot : ∀ Y : P, Wbtw ℝ A Y W → ¬ Wbtw ℝ S Z Y := by
    intro Y ⟨y, hy, hYy⟩ ⟨μ, hμ, hZμ⟩
    have hgY : 0 ≤ g Y := by
      rw [← hYy, AffineMap.apply_lineMap, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
        smul_eq_mul, hgW, hgA]
      nlinarith [sub_nonneg.mpr hy.2, hvn_pos]
    have hgZ_nonneg : 0 ≤ g Z := by
      rw [← hZμ, AffineMap.apply_lineMap, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
        smul_eq_mul, hgS]
      nlinarith [hμ.1, hgY]
    linarith
  exact ⟨S, hXSZ, hBSW, hSZ, hnot⟩

/-! ### Subcases 5.1–5.4 -/

/-- **Subcase 5.1** of Case (B): if `X` lies on `AB`, `Y` lies on `A (extBCtoAD h)`, and `Z` lies
on `BC`, then the orthic triangle of `△(A, B, extBCtoAD h)` has perimeter at most
`trianglePerimeter X Y Z`, with equality if and only if `(X, Y, Z)` coincides with that orthic
triangle. -/
theorem caseB_subcase51 {A B C D X Y Z : P}
    (h : IsNonconvexAcuteQuadrangle A B C D) (hM : ¬ Wbtw ℝ A (perpOnRayAB A B C) B)
    (hX : Wbtw ℝ A X B) (hY : Wbtw ℝ A Y (extBCtoAD h)) (hZ : Wbtw ℝ B Z C) :
    trianglePerimeter (orthicFoot (extBCtoAD h) A B) (orthicFoot B (extBCtoAD h) A)
        (orthicFoot A B (extBCtoAD h)) ≤ trianglePerimeter X Y Z ∧
      (trianglePerimeter (orthicFoot (extBCtoAD h) A B) (orthicFoot B (extBCtoAD h) A)
          (orthicFoot A B (extBCtoAD h)) = trianglePerimeter X Y Z ↔
        X = orthicFoot (extBCtoAD h) A B ∧ Y = orthicFoot B (extBCtoAD h) A ∧
          Z = orthicFoot A B (extBCtoAD h)) := by
  set W : P := extBCtoAD h
  have hBZW : Wbtw ℝ B Z W := (extBCtoAD_sbtw_bc h).wbtw.trans_left hZ
  have hins : IsInscribedInTriangle A B W Z Y X :=
    isInscribedInTriangle_iff.mpr ⟨hBZW, hY.symm, hX⟩
  obtain ⟨hle, heq⟩ := classicalFagnanoTheorem (caseB_isAcuteTriangle h hM) hins
  rw [trianglePerimeter_rev (orthicFoot W A B), trianglePerimeter_rev X Y Z]
  exact ⟨hle, heq.trans (by tauto)⟩

/-- **Subcase 5.2** of Case (B): if `X` lies on `AB`, `Y` lies on `(extBCtoAD h) D` with
`Y ≠ extBCtoAD h`, and `Z` lies on `BC`, then `trianglePerimeter X Y Z` strictly exceeds the
orthic perimeter of `△(A, B, extBCtoAD h)`. -/
theorem caseB_subcase52 {A B C D X Y Z : P}
    (h : IsNonconvexAcuteQuadrangle A B C D) (hM : ¬ Wbtw ℝ A (perpOnRayAB A B C) B)
    (hX : Wbtw ℝ A X B) (hY : Wbtw ℝ (extBCtoAD h) Y D) (hYW : Y ≠ extBCtoAD h)
    (hZ : Wbtw ℝ B Z C) :
    trianglePerimeter (orthicFoot (extBCtoAD h) A B) (orthicFoot B (extBCtoAD h) A)
        (orthicFoot A B (extBCtoAD h)) < trianglePerimeter X Y Z := by
  set W : P := extBCtoAD h
  have hBZW : Wbtw ℝ B Z W := (extBCtoAD_sbtw_bc h).wbtw.trans_left hZ
  have hper := caseB_per_lt_of_wbtw_AB_BW h hM hX hBZW
  have hXW := dist_lt_of_wbtw_AB_of_wbtw_WD h hM hX hY hYW
  have hZW := dist_lt_of_wbtw_BW_of_wbtw_WD h hM hBZW hY hYW
  rw [trianglePerimeter_def, trianglePerimeter_def] at hper ⊢
  rw [dist_comm W Z] at hper
  rw [dist_comm Y Z, dist_comm Z X, dist_comm X Z]
  linarith

/-- **Subcase 5.3** of Case (B): if `X` lies on `AB`, `Y` lies on `A (extBCtoAD h)`, and `Z` lies
on `CD` with `Z ≠ C`, then `trianglePerimeter X Y Z` strictly exceeds the orthic perimeter of
`△(A, B, extBCtoAD h)`. -/
theorem caseB_subcase53 {A B C D X Y Z : P}
    (h : IsNonconvexAcuteQuadrangle A B C D) (hM : ¬ Wbtw ℝ A (perpOnRayAB A B C) B)
    (hX : Wbtw ℝ A X B) (hY : Wbtw ℝ A Y (extBCtoAD h))
    (hZ : Wbtw ℝ C Z D) (hZC : Z ≠ C) :
    trianglePerimeter (orthicFoot (extBCtoAD h) A B) (orthicFoot B (extBCtoAD h) A)
        (orthicFoot A B (extBCtoAD h)) < trianglePerimeter X Y Z := by
  set W : P := extBCtoAD h
  obtain ⟨S, hXSZ, hBSW, _, hnot⟩ := exists_wbtw_BW_of_XZ h hX hZ hZC
  have hins : IsInscribedInTriangle A B W S Y X :=
    isInscribedInTriangle_iff.mpr ⟨hBSW, hY.symm, hX⟩
  obtain ⟨hle, _⟩ := classicalFagnanoTheorem (caseB_isAcuteTriangle h hM) hins
  have hlt : trianglePerimeter X Y S < trianglePerimeter X Y Z :=
    trianglePerimeter_lt_of_wbtw_not_wbtw hXSZ (hnot Y hY)
  rw [trianglePerimeter_rev (orthicFoot W A B)]
  rw [trianglePerimeter_rev X Y S] at hlt
  linarith

/-- **Subcase 5.4** of Case (B): if `X` lies on `AB`, `Y` lies on `(extBCtoAD h) D` with
`Y ≠ extBCtoAD h`, and `Z` lies on `CD` with `Z ≠ C`, then `trianglePerimeter X Y Z` strictly
exceeds the orthic perimeter of `△(A, B, extBCtoAD h)`. -/
theorem caseB_subcase54 {A B C D X Y Z : P}
    (h : IsNonconvexAcuteQuadrangle A B C D) (hM : ¬ Wbtw ℝ A (perpOnRayAB A B C) B)
    (hX : Wbtw ℝ A X B) (hY : Wbtw ℝ (extBCtoAD h) Y D) (hYW : Y ≠ extBCtoAD h)
    (hZ : Wbtw ℝ C Z D) (hZC : Z ≠ C) :
    trianglePerimeter (orthicFoot (extBCtoAD h) A B) (orthicFoot B (extBCtoAD h) A)
        (orthicFoot A B (extBCtoAD h)) < trianglePerimeter X Y Z := by
  set W : P := extBCtoAD h
  obtain ⟨S, hXSZ, hBSW, _, _⟩ := exists_wbtw_BW_of_XZ h hX hZ hZC
  have hper := caseB_per_lt_of_wbtw_AB_BW h hM hX hBSW
  have hSW := dist_lt_of_wbtw_BW_of_wbtw_WD h hM hBSW hY hYW
  have hXW := dist_lt_of_wbtw_AB_of_wbtw_WD h hM hX hY hYW
  have hSY : dist S Y ≤ dist S Z + dist Z Y := dist_triangle S Z Y
  have hXZ : dist X Z = dist X S + dist S Z := dist_eq_add_dist_iff_wbtw.mpr hXSZ
  rw [trianglePerimeter_def, trianglePerimeter_def] at hper ⊢
  rw [dist_comm (extBCtoAD h) S, dist_comm S X] at hper
  rw [dist_comm Y Z, dist_comm Z X]
  linarith

/-! ### Global Case (B), Symmetric Case (B), and Upper Bounds -/

/-- **Case (B) minimal perimeter**: when the perpendicular to `AC` through `C` misses segment `AB`,
for every admissible triangle `(X, Y, Z)` on `ABCD`, the orthic triangle of `△(A, B, extBCtoAD h)`
achieves the unique minimal perimeter. -/
theorem caseB_minPerimeter {A B C D X Y Z : P}
    (h : IsNonconvexAcuteQuadrangle A B C D) (hM : ¬ Wbtw ℝ A (perpOnRayAB A B C) B)
    (hadm : IsAdmissibleGenFagnano A B C D X Y Z) :
    trianglePerimeter (orthicFoot (extBCtoAD h) A B) (orthicFoot B (extBCtoAD h) A)
        (orthicFoot A B (extBCtoAD h)) ≤ trianglePerimeter X Y Z ∧
      (trianglePerimeter (orthicFoot (extBCtoAD h) A B) (orthicFoot B (extBCtoAD h) A)
          (orthicFoot A B (extBCtoAD h)) = trianglePerimeter X Y Z ↔
        X = orthicFoot (extBCtoAD h) A B ∧ Y = orthicFoot B (extBCtoAD h) A ∧
          Z = orthicFoot A B (extBCtoAD h)) := by
  set W : P := extBCtoAD h
  set R₀ : P := orthicFoot W A B
  set Q₀ : P := orthicFoot B W A
  set P₀ : P := orthicFoot A B W
  obtain ⟨hX, hY, hZ⟩ := isAdmissibleGenFagnano_iff.mp hadm
  have hnot_Y : ¬ (Wbtw ℝ W Q₀ D) := by
    intro hWQ₀D
    have hAWD := extBCtoAD_sbtw_ad h
    have hsbtwQ₀ := (caseB_isAcuteTriangle h hM).rotate.sbtw_orthicFoot
    have h1 : dist A D = dist A W + dist W D := dist_eq_add_dist_iff_wbtw.mpr hAWD.wbtw
    have h2 : dist A W = dist A Q₀ + dist Q₀ W := dist_eq_add_dist_iff_wbtw.mpr hsbtwQ₀.symm.wbtw
    have h3 : dist W D = dist W Q₀ + dist Q₀ D := dist_eq_add_dist_iff_wbtw.mpr hWQ₀D
    have h4 : dist A D ≤ dist A Q₀ + dist Q₀ D := dist_triangle A Q₀ D
    have hd : dist W Q₀ = 0 := by linarith [dist_comm Q₀ W, dist_nonneg (x := W) (y := Q₀)]
    exact hsbtwQ₀.ne_left (dist_eq_zero.mp hd).symm
  have hnot_Z : ¬ (Wbtw ℝ C P₀ D) := by
    intro hCP₀D
    have hsbtwP₀ := caseB_orthicFoot_sbtw_BC h hM
    have hB_mem : B ∈ line[ℝ, C, D] :=
      AffineSubspace.right_mem_of_wbtw hsbtwP₀.symm.wbtw (left_mem_affineSpan_pair ℝ C D)
        hCP₀D.mem_affineSpan hsbtwP₀.ne_right.symm
    exact h.not_collinear_bcd (collinear_insert_of_mem_affineSpan_pair hB_mem)
  rcases wbtw_split_of_sbtw (extBCtoAD_sbtw_ad h) hY with hAYW | ⟨hWYD, hYW⟩
  · rcases hZ with hBZC | hCZD
    · exact caseB_subcase51 h hM hX hAYW hBZC
    · by_cases hZC : Z = C
      · have hBZC : Wbtw ℝ B Z C := by rw [hZC]; exact wbtw_self_right ℝ B C
        exact caseB_subcase51 h hM hX hAYW hBZC
      · have hlt := caseB_subcase53 h hM hX hAYW hCZD hZC
        refine ⟨hlt.le, ⟨fun heq ↦ absurd heq hlt.ne, ?_⟩⟩
        rintro ⟨_, _, rfl⟩
        exact absurd hCZD hnot_Z
  · rcases hZ with hBZC | hCZD
    · have hlt := caseB_subcase52 h hM hX hWYD hYW hBZC
      refine ⟨hlt.le, ⟨fun heq ↦ absurd heq hlt.ne, ?_⟩⟩
      rintro ⟨_, rfl, _⟩
      exact absurd hWYD hnot_Y
    · by_cases hZC : Z = C
      · have hBZC : Wbtw ℝ B Z C := by rw [hZC]; exact wbtw_self_right ℝ B C
        have hlt := caseB_subcase52 h hM hX hWYD hYW hBZC
        refine ⟨hlt.le, ⟨fun heq ↦ absurd heq hlt.ne, ?_⟩⟩
        rintro ⟨_, rfl, _⟩
        exact absurd hWYD hnot_Y
      · have hlt := caseB_subcase54 h hM hX hWYD hYW hCZD hZC
        refine ⟨hlt.le, ⟨fun heq ↦ absurd heq hlt.ne, ?_⟩⟩
        rintro ⟨_, rfl, _⟩
        exact absurd hWYD hnot_Y

/-- **Symmetric Case (B) minimal perimeter**: when the perpendicular to `AC` through `C` misses
segment `AD`, for every admissible triangle `(X, Y, Z)` on `ABCD`, the orthic triangle of
`△(A, D, extBCtoAD h.symm)` (with vertices on `AB`, `AD`, and `CD` respectively) achieves the
unique minimal perimeter. -/
theorem caseB_symm_minPerimeter {A B C D X Y Z : P}
    (h : IsNonconvexAcuteQuadrangle A B C D) (hN : ¬ Wbtw ℝ A (perpOnRayAD A D C) D)
    (hadm : IsAdmissibleGenFagnano A B C D X Y Z) :
    trianglePerimeter (orthicFoot D (extBCtoAD h.symm) A) (orthicFoot (extBCtoAD h.symm) A D)
        (orthicFoot A D (extBCtoAD h.symm)) ≤ trianglePerimeter X Y Z ∧
      (trianglePerimeter (orthicFoot D (extBCtoAD h.symm) A) (orthicFoot (extBCtoAD h.symm) A D)
          (orthicFoot A D (extBCtoAD h.symm)) = trianglePerimeter X Y Z ↔
        X = orthicFoot D (extBCtoAD h.symm) A ∧ Y = orthicFoot (extBCtoAD h.symm) A D ∧
          Z = orthicFoot A D (extBCtoAD h.symm)) := by
  have hN' : ¬ Wbtw ℝ A (perpOnRayAB A D C) D := by
    rwa [← perpOnRayAD_eq_perpOnRayAB_caseB]
  obtain ⟨hle, heq⟩ := caseB_minPerimeter h.symm hN' hadm.symm
  rw [trianglePerimeter_comm_left (orthicFoot D (extBCtoAD h.symm) A),
    trianglePerimeter_comm_left X Y Z] at hle heq
  exact ⟨hle, heq.trans (by tauto)⟩

/-- Remark for Case (B): the minimal perimeter of the orthic triangle of `△(A, B, extBCtoAD h)` is
strictly less than `2 * dist B (extBCtoAD h)`. -/
theorem caseB_minPerimeter_lt_two_mul_dist {A B C D : P}
    (h : IsNonconvexAcuteQuadrangle A B C D) (hM : ¬ Wbtw ℝ A (perpOnRayAB A B C) B) :
    trianglePerimeter (orthicFoot (extBCtoAD h) A B) (orthicFoot B (extBCtoAD h) A)
        (orthicFoot A B (extBCtoAD h)) < 2 * dist B (extBCtoAD h) := by
  have hlt := (orthic_perimeter_lt_two_mul_sides (caseB_isAcuteTriangle h hM)).2.1
  rwa [trianglePerimeter_rev (orthicFoot (extBCtoAD h) A B)]

/-- Remark for symmetric Case (B): the minimal perimeter of the orthic triangle of
`△(A, D, extBCtoAD h.symm)` is strictly less than `2 * dist D (extBCtoAD h.symm)`. -/
theorem caseB_symm_minPerimeter_lt_two_mul_dist {A B C D : P}
    (h : IsNonconvexAcuteQuadrangle A B C D) (hN : ¬ Wbtw ℝ A (perpOnRayAD A D C) D) :
    trianglePerimeter (orthicFoot D (extBCtoAD h.symm) A) (orthicFoot (extBCtoAD h.symm) A D)
        (orthicFoot A D (extBCtoAD h.symm)) < 2 * dist D (extBCtoAD h.symm) := by
  have hN' : ¬ Wbtw ℝ A (perpOnRayAB A D C) D := by
    rwa [← perpOnRayAD_eq_perpOnRayAB_caseB]
  rw [trianglePerimeter_comm_left]
  exact caseB_minPerimeter_lt_two_mul_dist h.symm hN'

end CaseB

end Papers.arxiv_2601_11552
