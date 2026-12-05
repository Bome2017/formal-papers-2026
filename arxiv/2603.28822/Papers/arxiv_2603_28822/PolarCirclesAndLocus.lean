module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Hassan Murad, "A Symmetric
   Polynomial Approach to Poncelet Triangles Inscribed in a circle and circumscribed about
   Central Conics", arXiv:2603.28822 (v1), https://arxiv.org/abs/2603.28822v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_28822.AngleAndOrthicInvariants
public import Papers.arxiv_2603_28822.CircumscribedProperties

/-!
# Orthocenter Distance Products, Orthic Area Ratios, Orthic Locus, and Polar Circles

Formalizes the remainder of Section 5.1 and the Polar Circles subsection of `arXiv:2603.28822v1`
directly under standard Lean axioms on `Affine.Triangle ℝ Plane`, `CentralConic`, and
`EuclideanGeometry.Sphere Plane`:

* Orthocenter vertex-distance product invariance and closed forms.
* Triangle-to-orthic area ratio invariance and closed forms.
* Parametric locus of the vertices of the orthic triangles in concentric ellipse Poncelet families
  (`\label{prop:locus-orthic}`, repaired for the obtuse exterior-arc domain).
* Polar circle radius vertex independence, congruence invariance, circle invariance, and closed
  forms (`\label{def:5.1}` remark).

## Source correspondence & errata

* `main.tex` (`arXiv:2603.28822v1`): Section 5.1 (`thm:5.4`,
  `cor:5.12`--`cor:5.15`, `thm:5.7`, `prop:locus-orthic`) and Polar Circles (`def:5.1`, `thm:5.5`,
  `cor:5.16`, `thm:5.6`, `cor:5.17`).
* Erratum for `prop:locus-orthic` (`main.tex:1017-1026`): "whose center" refers to the
  circumcenter of `△ABC`; in the acute regime `c < R` every `θ ∈ [0, 2π)` yields a Poncelet
  triangle vertex `pt (R cos θ) (R sin θ)`, whereas in the obtuse regime `R < c` only angles with
  `pt (R cos θ) (R sin θ) ∈ D.exteriorRegion \ D.pedalCurve 0` arise (points inside `D`, such as
  `θ = 0`, do not).
-/

public section

namespace Papers.arxiv_2603_28822

open Matrix EuclideanGeometry InnerProductSpace Complex Real
open scoped RealInnerProductSpace

section OrthocenterDistanceProducts

/-- Theorem `thm:5.4`: the product `|AH| * |BH| * |CH|` is invariant across `P(S, D)` if and only
if `S.center = D.center` or `D.IsFocus S.center`. -/
theorem poncelet_prod_dist_orthocenter_invariant_iff {D : CentralConic}
    {S : EuclideanGeometry.Sphere Plane} (hPair : IsThreePonceletPair S D) :
    (∀ T₁ T₂ : Affine.Triangle ℝ Plane, IsInPonceletFamily S D T₁ →
        IsInPonceletFamily S D T₂ →
        dist (T₁.points 0) T₁.orthocenter * dist (T₁.points 1) T₁.orthocenter *
            dist (T₁.points 2) T₁.orthocenter =
          dist (T₂.points 0) T₂.orthocenter * dist (T₂.points 1) T₂.orthocenter *
            dist (T₂.points 2) T₂.orthocenter) ↔
      (S.center = D.center ∨ D.IsFocus S.center) := by
  constructor
  · intro hinv; by_contra hnot; push Not at hnot
    obtain ⟨T, T₀, _, _, hT, hT₀, hne1, hne2⟩ :=
      poncelet_avoid_two_radii_oblique hPair hnot.1 hnot.2 2
    have heq := hinv T T₀ hT hT₀
    rw [prod_dist_orthocenter T, prod_dist_orthocenter T₀,
      poncelet_circumcenter_eq hT, poncelet_circumcenter_eq hT₀,
      poncelet_circumradius_eq hT, poncelet_circumradius_eq hT₀] at heq
    have hR : 0 < S.radius := by rw [← poncelet_circumradius_eq hT]; exact circumradius_pos T
    have habs := mul_left_cancel₀ hR.ne' heq
    rcases abs_eq_abs.mp habs with h | h
    · exact hne1 (by
        nlinarith [dist_nonneg (x := S.center) (y := T.orthocenter),
          dist_nonneg (x := S.center) (y := T₀.orthocenter)])
    · exact hne2 (by linarith)
  · intro hor T₁ T₂ hT₁ hT₂
    rw [prod_dist_orthocenter T₁, prod_dist_orthocenter T₂,
      poncelet_circumcenter_eq hT₁, poncelet_circumcenter_eq hT₂,
      poncelet_circumradius_eq hT₁, poncelet_circumradius_eq hT₂,
      (poncelet_dist_OH_invariant_iff hPair).mpr hor T₁ T₂ hT₁ hT₂]

/-- Corollary `cor:5.12` (acute): when `T.circumcenter = D.center` and `T` is acute,
`|AH| * |BH| * |CH| = 4 * a * b * (a + b)`. -/
theorem prod_dist_orthocenter_of_center_acute {D : CentralConic} {T : Affine.Triangle ℝ Plane}
    (hT : IsCircumscribed T D) (hOD : T.circumcenter = D.center) (ha : IsAcuteTriangle T) :
    dist (T.points 0) T.orthocenter * dist (T.points 1) T.orthocenter *
        dist (T.points 2) T.orthocenter =
      4 * D.semiMajor * D.semiMinor * (D.semiMajor + D.semiMinor) := by
  have hmem := isInPonceletFamily_self hT
  have hcen : T.circumsphere.center = D.center := by
    simpa [Affine.Simplex.circumsphere_center] using hOD
  obtain ⟨hR, hOH⟩ := circumradius_and_dist_OH_of_center_acute hmem hcen ha
  simp only [Affine.Simplex.circumsphere_radius, Affine.Simplex.circumsphere_center] at hR hOH
  rw [prod_dist_orthocenter T, hR, hOH,
    show (D.semiMajor + D.semiMinor) ^ 2 - (D.semiMajor - D.semiMinor) ^ 2 =
      4 * D.semiMajor * D.semiMinor by ring,
    abs_of_pos (mul_pos (mul_pos (by norm_num) D.semiMajor_pos) D.semiMinor_pos)]
  ring

/-- Corollary `cor:5.12` (obtuse): when `T.circumcenter = D.center` and `T` is obtuse,
`|AH| * |BH| * |CH| = 4 * a * b * (a - b)`. -/
theorem prod_dist_orthocenter_of_center_obtuse {D : CentralConic} {T : Affine.Triangle ℝ Plane}
    (hT : IsCircumscribed T D) (hOD : T.circumcenter = D.center) (ho : IsObtuseTriangle T) :
    dist (T.points 0) T.orthocenter * dist (T.points 1) T.orthocenter *
        dist (T.points 2) T.orthocenter =
      4 * D.semiMajor * D.semiMinor * (D.semiMajor - D.semiMinor) := by
  have hmem := isInPonceletFamily_self hT
  have hcen : T.circumsphere.center = D.center := by
    simpa [Affine.Simplex.circumsphere_center] using hOD
  obtain ⟨hR, hOH⟩ := circumradius_and_dist_OH_of_center_obtuse hmem hcen ho
  simp only [Affine.Simplex.circumsphere_radius, Affine.Simplex.circumsphere_center] at hR hOH
  rw [prod_dist_orthocenter T, hR, hOH,
    show (D.semiMajor - D.semiMinor) ^ 2 - (D.semiMajor + D.semiMinor) ^ 2 =
      -(4 * D.semiMajor * D.semiMinor) by ring,
    abs_neg, abs_of_pos (mul_pos (mul_pos (by norm_num) D.semiMajor_pos) D.semiMinor_pos)]
  ring

/-- Corollary `cor:5.13`: when `D.IsFocus T.circumcenter`,
`|AH| * |BH| * |CH| = 8 * a * b^2`. -/
theorem prod_dist_orthocenter_of_focus {D : CentralConic} {T : Affine.Triangle ℝ Plane}
    (hT : IsCircumscribed T D) (hOF : D.IsFocus T.circumcenter) :
    dist (T.points 0) T.orthocenter * dist (T.points 1) T.orthocenter *
        dist (T.points 2) T.orthocenter =
      8 * D.semiMajor * D.semiMinor ^ 2 := by
  obtain ⟨hR, hb, _⟩ := semiAxes_of_circumscribed_focus hT hOF
  have hOH := dist_circumcenter_orthocenter_of_focus hT hOF
  have hdiff : T.circumradius ^ 2 - dist T.circumcenter T.orthocenter ^ 2 =
      4 * (D.conicSign * D.semiMinor ^ 2) := by
    rw [hR, hOH, hb]; ring
  have h4b : 0 < 4 * D.semiMinor ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos D.semiMinor_pos)
  have habs : |4 * (D.conicSign * D.semiMinor ^ 2)| = 4 * D.semiMinor ^ 2 := by
    rcases D.isEllipse_or_isHyperbola with he | hh
    · rw [CentralConic.conicSign_of_isEllipse he, one_mul, abs_of_pos h4b]
    · rw [CentralConic.conicSign_of_isHyperbola hh, neg_one_mul, mul_neg, abs_neg, abs_of_pos h4b]
  rw [prod_dist_orthocenter T, hdiff, habs, hR]; ring

end OrthocenterDistanceProducts

section OrthicAreaRatios

/-- Theorem `thm:5.7`: the area ratio `volume(T) / volume(orthicTriangle hob)` across oblique
triangles in `P(S, D)` is invariant if and only if `S.center = D.center` or
`D.IsFocus S.center`. -/
theorem poncelet_area_div_orthic_area_invariant_iff {D : CentralConic}
    {S : EuclideanGeometry.Sphere Plane} (hPair : IsThreePonceletPair S D) :
    (∀ T₁ T₂ : Affine.Triangle ℝ Plane, IsInPonceletFamily S D T₁ →
        IsInPonceletFamily S D T₂ →
        ∀ (hob₁ : IsObliqueTriangle T₁) (hob₂ : IsObliqueTriangle T₂),
          T₁.volume / (orthicTriangle hob₁).volume =
            T₂.volume / (orthicTriangle hob₂).volume) ↔
      (S.center = D.center ∨ D.IsFocus S.center) := by
  constructor
  · intro hinv; by_contra hnot; push Not at hnot
    obtain ⟨T, T₀, hob, hob₀, hT, hT₀, hne1, hne2⟩ :=
      poncelet_avoid_two_radii_oblique hPair hnot.1 hnot.2 2
    have heq := hinv T T₀ hT hT₀ hob hob₀
    rw [area_div_orthic_area_repaired hob, area_div_orthic_area_repaired hob₀,
      poncelet_circumcenter_eq hT, poncelet_circumcenter_eq hT₀,
      poncelet_circumradius_eq hT, poncelet_circumradius_eq hT₀] at heq
    have hR : 0 < S.radius := by rw [← poncelet_circumradius_eq hT]; exact circumradius_pos T
    have hden1 : |S.radius ^ 2 - dist S.center T.orthocenter ^ 2| ≠ 0 := by
      have hnr : dist S.center T.orthocenter ≠ S.radius := fun hEq ↦
        (isObliqueTriangle_iff_not_isRightTriangle T).mp hob
          ((isRightTriangle_iff_dist_orthocenter T).mpr
            (by rwa [poncelet_circumcenter_eq hT, poncelet_circumradius_eq hT]))
      exact abs_ne_zero.mpr fun h0 ↦ hnr (by
        nlinarith [dist_nonneg (x := S.center) (y := T.orthocenter), hR])
    have hden2 : |S.radius ^ 2 - dist S.center T₀.orthocenter ^ 2| ≠ 0 := by
      have hnr : dist S.center T₀.orthocenter ≠ S.radius := fun hEq ↦
        (isObliqueTriangle_iff_not_isRightTriangle T₀).mp hob₀
          ((isRightTriangle_iff_dist_orthocenter T₀).mpr
            (by rwa [poncelet_circumcenter_eq hT₀, poncelet_circumradius_eq hT₀]))
      exact abs_ne_zero.mpr fun h0 ↦ hnr (by
        nlinarith [dist_nonneg (x := S.center) (y := T₀.orthocenter), hR])
    have habs : |S.radius ^ 2 - dist S.center T.orthocenter ^ 2| =
        |S.radius ^ 2 - dist S.center T₀.orthocenter ^ 2| := by
      field_simp [hden1, hden2] at heq
      exact heq.symm
    rcases abs_eq_abs.mp habs with h | h
    · exact hne1 (by
        nlinarith [dist_nonneg (x := S.center) (y := T.orthocenter),
          dist_nonneg (x := S.center) (y := T₀.orthocenter)])
    · exact hne2 (by linarith)
  · intro hor T₁ T₂ hT₁ hT₂ hob₁ hob₂
    rw [area_div_orthic_area_repaired hob₁, area_div_orthic_area_repaired hob₂,
      poncelet_circumcenter_eq hT₁, poncelet_circumcenter_eq hT₂,
      poncelet_circumradius_eq hT₁, poncelet_circumradius_eq hT₂,
      (poncelet_dist_OH_invariant_iff hPair).mpr hor T₁ T₂ hT₁ hT₂]

/-- Corollary `cor:5.14`: when `T.circumcenter = D.center`, the ratio of areas of `T` and its
orthic triangle equals the ratio `(4 R^2) / (4 a b)` of the bounding square of the circumcircle
to the bounding rectangle of `D`, and equivalently `(π R^2) / (π a b)` (circumcircle area to
ellipse area). -/
theorem area_div_orthic_area_of_center {D : CentralConic} {T : Affine.Triangle ℝ Plane}
    (hT : IsCircumscribed T D) (hOD : T.circumcenter = D.center)
    (hob : IsObliqueTriangle T := isOblique_of_circumscribed_center hT hOD) :
    T.volume / (orthicTriangle hob).volume =
        4 * T.circumradius ^ 2 / (4 * D.semiMajor * D.semiMinor) ∧
      T.volume / (orthicTriangle hob).volume =
        (Real.pi * T.circumradius ^ 2) / (Real.pi * D.semiMajor * D.semiMinor) := by
  have hmem := isInPonceletFamily_self hT
  have hcen : T.circumsphere.center = D.center := by
    simpa [Affine.Simplex.circumsphere_center] using hOD
  have h4ab : 0 < 4 * D.semiMajor * D.semiMinor :=
    mul_pos (mul_pos (by norm_num) D.semiMajor_pos) D.semiMinor_pos
  have habs : |T.circumradius ^ 2 - dist T.circumcenter T.orthocenter ^ 2| =
      4 * D.semiMajor * D.semiMinor := by
    rcases hob.acute_or_obtuse with ha | ho
    · obtain ⟨hR, hOH⟩ := circumradius_and_dist_OH_of_center_acute hmem hcen ha
      simp only [Affine.Simplex.circumsphere_radius, Affine.Simplex.circumsphere_center] at hR hOH
      rw [hR, hOH, show (D.semiMajor + D.semiMinor) ^ 2 - (D.semiMajor - D.semiMinor) ^ 2 =
        4 * D.semiMajor * D.semiMinor by ring, abs_of_pos h4ab]
    · obtain ⟨hR, hOH⟩ := circumradius_and_dist_OH_of_center_obtuse hmem hcen ho
      simp only [Affine.Simplex.circumsphere_radius, Affine.Simplex.circumsphere_center] at hR hOH
      rw [hR, hOH, show (D.semiMajor - D.semiMinor) ^ 2 - (D.semiMajor + D.semiMinor) ^ 2 =
        -(4 * D.semiMajor * D.semiMinor) by ring, abs_neg, abs_of_pos h4ab]
  have hbase : T.volume / (orthicTriangle hob).volume =
      4 * T.circumradius ^ 2 / (4 * D.semiMajor * D.semiMinor) := by
    rw [area_div_orthic_area_repaired hob, habs]
  refine ⟨hbase, ?_⟩
  rw [hbase]
  field_simp [D.semiMajor_pos.ne', D.semiMinor_pos.ne', Real.pi_pos.ne']

/-- Corollary `cor:5.15`: when `D.IsFocus T.circumcenter`,
`volume(T) / volume(orthicTriangle hob) = 4 * a^2 / b^2`. -/
theorem area_div_orthic_area_of_focus {D : CentralConic} {T : Affine.Triangle ℝ Plane}
    (hT : IsCircumscribed T D) (hOF : D.IsFocus T.circumcenter)
    (hob : IsObliqueTriangle T := isOblique_of_circumscribed_focus hT hOF) :
    T.volume / (orthicTriangle hob).volume = 4 * D.semiMajor ^ 2 / D.semiMinor ^ 2 := by
  obtain ⟨hR, hb, _⟩ := semiAxes_of_circumscribed_focus hT hOF
  have hOH := dist_circumcenter_orthocenter_of_focus hT hOF
  have hdiff : T.circumradius ^ 2 - dist T.circumcenter T.orthocenter ^ 2 =
      4 * (D.conicSign * D.semiMinor ^ 2) := by
    rw [hR, hOH, hb]; ring
  have h4b : 0 < 4 * D.semiMinor ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos D.semiMinor_pos)
  have habs : |4 * (D.conicSign * D.semiMinor ^ 2)| = 4 * D.semiMinor ^ 2 := by
    rcases D.isEllipse_or_isHyperbola with he | hh
    · rw [CentralConic.conicSign_of_isEllipse he, one_mul, abs_of_pos h4b]
    · rw [CentralConic.conicSign_of_isHyperbola hh, neg_one_mul, mul_neg, abs_neg, abs_of_pos h4b]
  rw [area_div_orthic_area_repaired hob, hdiff, habs, hR]
  field_simp [D.semiMinor_pos.ne']; ring

end OrthicAreaRatios

section OrthicVertexLocus

/-- Horizontal coordinate `f(θ)` of the orthic vertex locus. -/
noncomputable def orthicLocusX (R c θ : ℝ) : ℝ :=
  -(R * Real.cos θ * (R ^ 2 + c ^ 2) *
      ((R ^ 2 - c ^ 2) ^ 2 - 4 * R ^ 2 * c ^ 2 * Real.sin θ ^ 2)) /
    (2 * R ^ 2 * ((R ^ 2 + c ^ 2) ^ 2 - 4 * R ^ 2 * c ^ 2 * Real.cos θ ^ 2))

/-- Vertical coordinate `g(θ)` of the orthic vertex locus. -/
noncomputable def orthicLocusY (R c θ : ℝ) : ℝ :=
  -(R * Real.sin θ * (R ^ 2 - c ^ 2) *
      ((R ^ 2 + c ^ 2) ^ 2 + 4 * R ^ 2 * c ^ 2 * Real.cos θ ^ 2)) /
    (2 * R ^ 2 * ((R ^ 2 + c ^ 2) ^ 2 - 4 * R ^ 2 * c ^ 2 * Real.cos θ ^ 2))

theorem orthicLocusX_def (R c θ : ℝ) :
    orthicLocusX R c θ =
      -(R * Real.cos θ * (R ^ 2 + c ^ 2) *
          ((R ^ 2 - c ^ 2) ^ 2 - 4 * R ^ 2 * c ^ 2 * Real.sin θ ^ 2)) /
        (2 * R ^ 2 * ((R ^ 2 + c ^ 2) ^ 2 - 4 * R ^ 2 * c ^ 2 * Real.cos θ ^ 2)) := by rfl

theorem orthicLocusY_def (R c θ : ℝ) :
    orthicLocusY R c θ =
      -(R * Real.sin θ * (R ^ 2 - c ^ 2) *
          ((R ^ 2 + c ^ 2) ^ 2 + 4 * R ^ 2 * c ^ 2 * Real.cos θ ^ 2)) /
        (2 * R ^ 2 * ((R ^ 2 + c ^ 2) ^ 2 - 4 * R ^ 2 * c ^ 2 * Real.cos θ ^ 2)) := by rfl

private lemma altitudeFoot_eq_of_mem_of_ortho_locus {T : Affine.Triangle ℝ Plane}
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {P : Plane}
    (hmem : P ∈ line[ℝ, T.points j, T.points k])
    (horth : ⟪T.points i - P, T.points j - T.points k⟫ = 0) :
    T.altitudeFoot i = P := by
  have hfoot : T.altitudeFoot i ∈ line[ℝ, T.points j, T.points k] := by
    have hm := T.altitudeFoot_mem_affineSpan_faceOpposite i
    rwa [faceOpposite_span_eq_line hij hik hjk] at hm
  have hperp_foot : ⟪T.points i - T.altitudeFoot i, T.points j - T.points k⟫ = 0 := by
    have hj := T.inner_vsub_altitudeFoot_vsub_altitudeFoot_eq_zero hij
    have hk := T.inner_vsub_altitudeFoot_vsub_altitudeFoot_eq_zero hik
    simp only [vsub_eq_sub] at hj hk
    rw [show T.points j - T.points k =
      (T.points j - T.altitudeFoot i) - (T.points k - T.altitudeFoot i) by abel,
      inner_sub_right, real_inner_comm _ (T.points i - T.altitudeFoot i), hj,
      real_inner_comm _ (T.points i - T.altitudeFoot i), hk, sub_zero]
  obtain ⟨a, ha⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hfoot
  obtain ⟨b, hb⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hmem
  have hdiff : T.altitudeFoot i - P = (b - a) • (T.points j - T.points k) := by
    rw [← ha, ← hb, AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module]
    ext m; simp [smul_eq_mul]; ring
  have h0 : ⟪T.altitudeFoot i - P, T.points j - T.points k⟫ = 0 := by
    rw [show T.altitudeFoot i - P = (T.points i - P) - (T.points i - T.altitudeFoot i) by abel,
      inner_sub_left, horth, hperp_foot, sub_zero]
  rw [hdiff, inner_smul_left, starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq] at h0
  have hba : b - a = 0 := (mul_eq_zero.mp h0).resolve_right
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (vertices_ne T hjk))))
  exact sub_eq_zero.mp (by rw [hdiff, hba, zero_smul])

private lemma toC_altitudeFoot_zero_of_origin {T : Affine.Triangle ℝ Plane}
    (hO : T.circumcenter = 0) :
    let u := toC (T.points 0)
    let w₁ := toC (T.points 1)
    let w₂ := toC (T.points 2)
    let R := T.circumradius
    toC (T.altitudeFoot 0) = (u + w₁ + w₂ - w₁ * w₂ * star u / (R : ℂ) ^ 2) / 2 := by
  intro u w₁ w₂ R
  have hR : 0 < R := circumradius_pos T
  have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hmul (m : Fin 3) : toC (T.points m) * star (toC (T.points m)) = (R : ℂ) ^ 2 := by
    have hd := T.dist_circumcenter_eq_circumradius m
    rw [hO, dist_zero_right] at hd
    rw [toC_mul_star, hd]
  have hu : u * star u = (R : ℂ) ^ 2 := hmul 0
  have hw1 : w₁ * star w₁ = (R : ℂ) ^ 2 := hmul 1
  have hw2 : w₂ * star w₂ = (R : ℂ) ^ 2 := hmul 2
  have hu0 : u ≠ 0 := fun e ↦ by rw [e, zero_mul] at hu; exact hRc (sq_eq_zero_iff.mp hu.symm)
  have hw10 : w₁ ≠ 0 := fun e ↦ by rw [e, zero_mul] at hw1; exact hRc (sq_eq_zero_iff.mp hw1.symm)
  have hw20 : w₂ ≠ 0 := fun e ↦ by rw [e, zero_mul] at hw2; exact hRc (sq_eq_zero_iff.mp hw2.symm)
  have hsu : star u = (R : ℂ) ^ 2 / u := eq_div_of_mul_eq hu0 (by rw [mul_comm, hu])
  have hsw1 : star w₁ = (R : ℂ) ^ 2 / w₁ := eq_div_of_mul_eq hw10 (by rw [mul_comm, hw1])
  have hsw2 : star w₂ = (R : ℂ) ^ 2 / w₂ := eq_div_of_mul_eq hw20 (by rw [mul_comm, hw2])
  have hw12 : w₂ - w₁ ≠ 0 := sub_ne_zero.mpr fun e ↦
    vertices_ne T (by decide : (1 : Fin 3) ≠ 2) (toC_inj e.symm)
  let z := (u + w₁ + w₂ - w₁ * w₂ * star u / (R : ℂ) ^ 2) / 2
  let P := pt z.re z.im
  have hP : toC P = z := ofC_toC z
  have hfoot : T.altitudeFoot 0 = P := by
    refine altitudeFoot_eq_of_mem_of_ortho_locus (i := 0) (j := 1) (k := 2)
      (by decide) (by decide) (by decide) ?_ ?_
    · let t := (z - w₁) / (w₂ - w₁)
      have hw21 : w₁ - w₂ ≠ 0 := fun e ↦ hw12 (by linear_combination -e)
      have hst : star t = t := by
        dsimp [t, z]
        simp only [map_div₀, map_sub, map_add, map_mul, map_pow, map_ofNat,
          Complex.conj_ofReal, Complex.conj_conj]
        rw [show (starRingEnd ℂ) u = star u from rfl,
          show (starRingEnd ℂ) w₁ = star w₁ from rfl,
          show (starRingEnd ℂ) w₂ = star w₂ from rfl, hsu, hsw1, hsw2]
        field_simp [hu0, hw10, hw20, hRc, hw12, hw21]; ring
      have ht_re : (t.re : ℂ) = t := Complex.ext rfl <| by
        have := congr_arg Complex.im hst
        simp only [Complex.star_def, Complex.conj_im] at this
        simp only [Complex.ofReal_im]; linarith
      rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
      refine ⟨t.re, sub_left_inj.mp (toC_inj (by
        have heq : AffineMap.lineMap (T.points 1) (T.points 2) t.re - T.points 1 =
            t.re • (T.points 2 - T.points 1) := by
          rw [AffineMap.lineMap_apply_module]; ext m; simp [smul_eq_mul]; ring
        rw [heq, toC_smul, ht_re, toC_sub, toC_sub, hP]
        dsimp [t]; exact div_mul_cancel₀ (z - w₁) hw12))⟩
    · let q := star (toC (T.points 0 - P)) * toC (T.points 1 - T.points 2)
      have hsq : star q = -q := by
        dsimp [q]; rw [toC_sub, toC_sub, hP]
        change star (star (u - z) * (w₁ - w₂)) = -(star (u - z) * (w₁ - w₂))
        dsimp [z]
        simp only [map_mul, map_sub, map_add, map_div₀, map_pow, map_ofNat,
          Complex.conj_ofReal, Complex.conj_conj]
        rw [show (starRingEnd ℂ) u = star u from rfl,
          show (starRingEnd ℂ) w₁ = star w₁ from rfl,
          show (starRingEnd ℂ) w₂ = star w₂ from rfl, hsu, hsw1, hsw2]
        field_simp [hu0, hw10, hw20, hRc]; ring
      rw [show ⟪T.points 0 - P, T.points 1 - T.points 2⟫ = q.re by
        dsimp [q]; rw [inner_plane_eq]; simp [Complex.mul_re]; ring]
      have := congr_arg Complex.re hsq
      simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at this; linarith
  rw [hfoot, hP]

private lemma reindex_isInPoncelet_and_altitudeFoot {D : CentralConic}
    {S : EuclideanGeometry.Sphere Plane} {T : Affine.Triangle ℝ Plane}
    (hT : IsInPonceletFamily S D T) (i : Fin 3) :
    let σ := Equiv.swap (0 : Fin 3) i
    IsInPonceletFamily S D (T.reindex σ) ∧
      (T.reindex σ).points 0 = T.points i ∧
      (T.reindex σ).altitudeFoot 0 = T.altitudeFoot i := by
  intro σ
  have hσ_symm : σ.symm = σ := Equiv.symm_swap _ _
  have hT' : IsInPonceletFamily S D (T.reindex σ) := by
    rw [isInPonceletFamily_iff] at hT ⊢
    refine ⟨by rw [Affine.Simplex.circumsphere_reindex]; exact hT.1, ?_⟩
    rw [isCircumscribed_iff]; intro m
    have hsid : sideline (T.reindex σ) m = sideline T (σ.symm m) := by
      rw [sideline_def, sideline_def]; congr 1; ext p
      simp only [Affine.Simplex.reindex_points, Function.comp_apply, Set.mem_image,
        Set.mem_compl_iff, Set.mem_singleton_iff]
      exact ⟨fun ⟨j, hj, hp⟩ ↦ ⟨σ.symm j, fun e ↦ hj (σ.symm.injective e), hp⟩,
        fun ⟨j, hj, hp⟩ ↦ ⟨σ j, fun e ↦ hj (by rw [← e, Equiv.symm_apply_apply]),
          by simpa using hp⟩⟩
    rw [hsid]; exact (isCircumscribed_iff T D).mp hT.2 (σ.symm m)
  refine ⟨hT', by simp [σ], ?_⟩
  have h1 := σ.injective.ne (by decide : (0 : Fin 3) ≠ 1)
  have h2 := σ.injective.ne (by decide : (0 : Fin 3) ≠ 2)
  have h12 := σ.injective.ne (by decide : (1 : Fin 3) ≠ 2)
  have hmem : T.altitudeFoot i ∈ line[ℝ, (T.reindex σ).points 1, (T.reindex σ).points 2] := by
    simp only [Affine.Simplex.reindex_points, Function.comp_apply, hσ_symm]
    have hm := T.altitudeFoot_mem_affineSpan_faceOpposite i
    have hσ0 : σ 0 = i := by simp [σ]
    rwa [← hσ0, faceOpposite_span_eq_line h1 h2 h12] at hm
  have horth : ⟪(T.reindex σ).points 0 - T.altitudeFoot i,
      (T.reindex σ).points 1 - (T.reindex σ).points 2⟫ = 0 := by
    simp only [Affine.Simplex.reindex_points, Function.comp_apply, hσ_symm]
    have hσ0 : σ 0 = i := by simp [σ]
    rw [hσ0]
    have hj := T.inner_vsub_altitudeFoot_vsub_altitudeFoot_eq_zero (hσ0 ▸ h1)
    have hk := T.inner_vsub_altitudeFoot_vsub_altitudeFoot_eq_zero (hσ0 ▸ h2)
    simp only [vsub_eq_sub] at hj hk
    rw [show T.points (σ 1) - T.points (σ 2) =
        (T.points (σ 1) - T.altitudeFoot i) - (T.points (σ 2) - T.altitudeFoot i) by abel,
      inner_sub_right, real_inner_comm _ (T.points i - T.altitudeFoot i), hj,
      real_inner_comm _ (T.points i - T.altitudeFoot i), hk, sub_zero]
  exact altitudeFoot_eq_of_mem_of_ortho_locus (i := 0) (j := 1) (k := 2)
    (by decide) (by decide) (by decide) hmem horth

private lemma standardConic_eq_conicAt_of_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    CentralConic.standardConic α β hα hβ.ne' = CentralConic.conicAt 0 α β hα hβ.ne' := by
  let D₁ := CentralConic.standardConic α β hα hβ.ne'
  let D₂ := CentralConic.conicAt 0 α β hα hβ.ne'
  have hc1 : D₁.center = 0 := CentralConic.standardConic_center α β hα hβ.ne'
  have hc2 : D₂.center = 0 := CentralConic.conicAt_center 0 α β hα hβ.ne'
  have hloc (p : Plane) : D₁.quadForm 0 0 * p 0 ^ 2 + 2 * D₁.quadForm 0 1 * p 0 * p 1 +
      D₁.quadForm 1 1 * p 1 ^ 2 = 1 ↔ p 0 ^ 2 / α + p 1 ^ 2 / β = 1 := by
    have h1 := D₁.mem_locus_coords p
    rw [hc1] at h1; simp only [PiLp.zero_apply, sub_zero] at h1
    rw [← h1]; exact CentralConic.mem_standardConic_locus_iff hα hβ.ne' p
  have h00 : D₁.quadForm 0 0 = α⁻¹ := by
    have h := (hloc (pt (Real.sqrt α) 0)).mpr (by simp [Real.sq_sqrt hα.le, div_self hα.ne'])
    simp only [pt_apply_zero, pt_apply_one, mul_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero,
      Real.sq_sqrt hα.le] at h
    exact eq_inv_of_mul_eq_one_left h
  have h11 : D₁.quadForm 1 1 = β⁻¹ := by
    have h := (hloc (pt 0 (Real.sqrt β))).mpr (by simp [Real.sq_sqrt hβ.le, div_self hβ.ne'])
    simp only [pt_apply_zero, pt_apply_one, mul_zero, zero_mul, zero_pow (by norm_num : 2 ≠ 0),
      zero_add, Real.sq_sqrt hβ.le] at h
    exact eq_inv_of_mul_eq_one_left h
  have h01 : D₁.quadForm 0 1 = 0 := by
    have h := (hloc (pt (Real.sqrt (α / 2)) (Real.sqrt (β / 2)))).mpr (by
      simp only [pt_apply_zero, pt_apply_one, Real.sq_sqrt (half_pos hα).le,
        Real.sq_sqrt (half_pos hβ).le]
      field_simp [hα.ne', hβ.ne']; ring)
    simp only [pt_apply_zero, pt_apply_one, Real.sq_sqrt (half_pos hα).le,
      Real.sq_sqrt (half_pos hβ).le, h00, h11] at h
    have hsum : α⁻¹ * (α / 2) + β⁻¹ * (β / 2) = 1 := by field_simp [hα.ne', hβ.ne']; ring
    have hpos : 0 < 2 * Real.sqrt (α / 2) * Real.sqrt (β / 2) :=
      mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr (half_pos hα)))
        (Real.sqrt_pos.mpr (half_pos hβ))
    have hmul : D₁.quadForm 0 1 * (2 * Real.sqrt (α / 2) * Real.sqrt (β / 2)) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_right hpos.ne'
  have hquad : D₁.quadForm = D₂.quadForm := by
    have hinv : D₂.invQuadForm = Matrix.of ![![α, 0], ![0, β]] :=
      CentralConic.conicAt_invQuadForm 0 hα hβ.ne'
    have hD2 : D₂.quadForm = Matrix.of ![![α⁻¹, 0], ![0, β⁻¹]] := by
      have hB : D₂.invQuadForm⁻¹ = D₂.quadForm := by
        rw [CentralConic.invQuadForm_def, Matrix.nonsing_inv_nonsing_inv]
        exact isUnit_iff_ne_zero.mpr D₂.det_ne_zero
      rw [← hB, hinv, Matrix.inv_def, Ring.inverse_eq_inv']
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [det_fin_two, adjugate_fin_two] <;> field_simp [hα.ne', hβ.ne']
    rw [hD2]; ext i j; fin_cases i <;> fin_cases j
    · exact h00
    · exact h01
    · change D₁.quadForm 1 0 = 0; rw [D₁.quadForm_symm_entry]; exact h01
    · exact h11
  exact CentralConic.ext (hc1.trans hc2.symm) hquad

private lemma standardConic_focus_pt {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hβα : β ≤ α) :
    let D := CentralConic.standardConic α β hα hβ.ne'
    D.IsFocus (pt D.linearEccentricity 0) := by
  intro D
  have hEq : D = CentralConic.conicAt 0 α β hα hβ.ne' := standardConic_eq_conicAt_of_pos hα hβ
  have hinv : D.invQuadForm = Matrix.of ![![α, 0], ![0, β]] := by
    rw [hEq]; exact CentralConic.conicAt_invQuadForm 0 hα hβ.ne'
  have hαD : D.alpha = α := by rw [hEq]; exact CentralConic.conicAt_alpha 0 hα hβ.ne' hβα
  have hβD : D.beta = β := by rw [hEq]; exact CentralConic.conicAt_beta 0 hα hβ.ne' hβα
  rw [CentralConic.isFocus_iff, CentralConic.standardConic_center, hinv]
  simp [PiLp.zero_apply, sub_zero, pt_apply_zero, pt_apply_one, D.linearEccentricity_sq, hαD, hβD]

/-- Proposition `prop:locus-orthic` (forward): for a standard-form ellipse `x^2/α + y^2/β = 1`
(`0 < β ≤ α`) and a Poncelet triangle `T ∈ P(S, D)` with `S = { center := 0, radius := R }`, if
vertex `T.points i = pt (R cos θ) (R sin θ)`, then the altitude foot `T.altitudeFoot i` equals
`pt (orthicLocusX R c θ) (orthicLocusY R c θ)`. -/
theorem poncelet_orthic_vertex_locus_forward {α β R : ℝ} (hα : 0 < α) (hβ : 0 < β) (hβα : β ≤ α)
    {T : Affine.Triangle ℝ Plane}
    (hT : IsInPonceletFamily { center := 0, radius := R }
      (CentralConic.standardConic α β hα hβ.ne') T)
    (i : Fin 3) (θ : ℝ) (hpt : T.points i = pt (R * Real.cos θ) (R * Real.sin θ)) :
    let c := (CentralConic.standardConic α β hα hβ.ne').linearEccentricity
    T.altitudeFoot i = pt (orthicLocusX R c θ) (orthicLocusY R c θ) := by
  intro c
  let D := CentralConic.standardConic α β hα hβ.ne'
  let S : EuclideanGeometry.Sphere Plane := { center := 0, radius := R }
  obtain ⟨hT', hpt0, hfoot0⟩ := reindex_isInPoncelet_and_altitudeFoot hT i
  rw [← hfoot0]; rw [← hpt0] at hpt
  let T' := T.reindex (Equiv.swap (0 : Fin 3) i)
  have hF : D.IsFocus (pt c 0) := standardConic_focus_pt hα hβ hβα
  have hO' : T'.circumcenter = 0 := poncelet_circumcenter_eq hT'
  have hR' : T'.circumradius = R := poncelet_circumradius_eq hT'
  have hR : 0 < R := hR' ▸ circumradius_pos T'
  have hT'_sub := ((isInPonceletFamily_iff S D T').mp hT').2
  have hD_eq : D = CentralConic.conicAt 0 α β hα hβ.ne' := standardConic_eq_conicAt_of_pos hα hβ
  have hβ_val : D.beta = (R ^ 2 - c ^ 2) ^ 2 / (4 * R ^ 2) := by
    obtain ⟨_, hb, _, _⟩ := semiAxes_of_circumscribed_center hT'_sub
      (hO'.trans (CentralConic.standardConic_center α β hα hβ.ne').symm)
    have hEll : D.IsEllipse := (D.isEllipse_iff).mpr (by
      rw [hD_eq, CentralConic.conicAt_beta 0 hα hβ.ne' hβα]; exact hβ)
    rw [← D.conicSign_mul_semiMinor_sq, CentralConic.conicSign_of_isEllipse hEll, one_mul, hb, hR',
      div_pow, sq_abs]; ring
  let u := toC (T'.points 0); let w₁ := toC (T'.points 1); let w₂ := toC (T'.points 2)
  have hm : toC (D.center - S.center) = 0 := by simp [D, S]
  have hf₀ : toC (pt c 0 - D.center) = (c : ℂ) := by
    simp only [D, CentralConic.standardConic_center, sub_zero, toC_pt]; apply Complex.ext <;> simp
  have hA_val : ponceletA R (toC (D.center - S.center)) (toC (pt c 0 - D.center)) u =
      (c : ℂ) ^ 2 * u ^ 2 - (R : ℂ) ^ 4 := by
    rw [ponceletA_def, hm, hf₀]; simp only [star_zero, add_zero, sub_zero, Complex.star_def,
      Complex.conj_ofReal]; ring
  have hB_val : ponceletB D.beta R (toC (D.center - S.center)) (toC (pt c 0 - D.center)) u =
      u * ((c : ℂ) ^ 4 - (R : ℂ) ^ 4) := by
    rw [ponceletB_def, hm, hf₀, hβ_val]
    simp only [star_zero, mul_zero, zero_mul, zero_add, sub_zero, Complex.star_def,
      Complex.conj_ofReal]
    have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
    push_cast; field_simp [hRc]; ring
  have hC_val : ponceletC R (toC (D.center - S.center)) (toC (pt c 0 - D.center)) u =
      -(R : ℂ) ^ 4 * (u ^ 2 - (c : ℂ) ^ 2) := by
    rw [ponceletC_def, hm, hf₀]; ring
  have hA_and_H := poncelet_orthocenter_complex_formula hF hT'
  have hA : ponceletA R (toC (D.center - S.center)) (toC (pt c 0 - D.center)) u ≠ 0 := by
    have h1 := hA_and_H.1
    change ponceletA R (toC (D.center - S.center)) (toC (pt c 0 - D.center))
      (toC (T'.points 0 - S.center)) ≠ 0 at h1
    rwa [show T'.points 0 - S.center = T'.points 0 from sub_zero _] at h1
  have hdist_pt (m : Fin 3) : dist (T'.points m) 0 = R := by
    rw [← hO', ← hR']; exact T'.dist_circumcenter_eq_circumradius m
  have hsub_t := (isCircumscribed_iff T' D).mp hT'_sub
  have hQ1 : ponceletQ D.beta R (toC (D.center - S.center)) (toC (pt c 0 - D.center)) u w₁ = 0 := by
    have ht := hsub_t 2; rw [sideline_two] at ht
    simpa [S, u, w₁] using ((isTangent_line_iff_ponceletQ hF hR (hdist_pt 0) (hdist_pt 1)
      (vertices_ne T' (by decide))).mp ht).1
  have hQ2 : ponceletQ D.beta R (toC (D.center - S.center)) (toC (pt c 0 - D.center)) u w₂ = 0 := by
    have ht := hsub_t 1; rw [sideline_one] at ht
    have h20 := ((isTangent_line_iff_ponceletQ hF hR (hdist_pt 2) (hdist_pt 0)
      (vertices_ne T' (by decide)).symm).mp ht).1
    rw [ponceletQ_symm] at h20; simpa [S, u, w₂] using h20
  rw [ponceletQ_eq_quadratic] at hQ1 hQ2
  have hw12 : w₁ - w₂ ≠ 0 := sub_ne_zero.mpr fun e ↦
    vertices_ne T' (by decide : (1 : Fin 3) ≠ 2) (toC_inj e)
  have hsum : ponceletA R (toC (D.center - S.center)) (toC (pt c 0 - D.center)) u * (w₁ + w₂) +
      ponceletB D.beta R (toC (D.center - S.center)) (toC (pt c 0 - D.center)) u = 0 :=
    (mul_eq_zero.mp (show (w₁ - w₂) *
      (ponceletA R (toC (D.center - S.center)) (toC (pt c 0 - D.center)) u * (w₁ + w₂) +
        ponceletB D.beta R (toC (D.center - S.center)) (toC (pt c 0 - D.center)) u) = 0 by
      linear_combination hQ1 - hQ2)).resolve_left hw12
  have hprod : ponceletA R (toC (D.center - S.center)) (toC (pt c 0 - D.center)) u * (w₁ * w₂) -
      ponceletC R (toC (D.center - S.center)) (toC (pt c 0 - D.center)) u = 0 :=
    (mul_eq_zero.mp (show (w₁ - w₂) *
      (ponceletA R (toC (D.center - S.center)) (toC (pt c 0 - D.center)) u * (w₁ * w₂) -
        ponceletC R (toC (D.center - S.center)) (toC (pt c 0 - D.center)) u) = 0 by
      linear_combination w₂ * hQ1 - w₁ * hQ2)).resolve_left hw12
  have hA0 : (c : ℂ) ^ 2 * u ^ 2 - (R : ℂ) ^ 4 ≠ 0 := by rwa [← hA_val]
  have hw_sum : w₁ + w₂ = -u * ((c : ℂ) ^ 4 - (R : ℂ) ^ 4) /
      ((c : ℂ) ^ 2 * u ^ 2 - (R : ℂ) ^ 4) := by
    rw [hA_val, hB_val] at hsum
    exact eq_div_of_mul_eq hA0 (by linear_combination hsum)
  have hw_prod : w₁ * w₂ = -(R : ℂ) ^ 4 * (u ^ 2 - (c : ℂ) ^ 2) /
      ((c : ℂ) ^ 2 * u ^ 2 - (R : ℂ) ^ 4) := by
    rw [hA_val, hC_val] at hprod
    exact eq_div_of_mul_eq hA0 (by linear_combination hprod)
  have hfoot_c : toC (T'.altitudeFoot 0) =
      (u ^ 2 - (c : ℂ) ^ 2) * ((c : ℂ) ^ 2 * u + (R : ℂ) ^ 2 * star u) /
        (2 * ((c : ℂ) ^ 2 * u ^ 2 - (R : ℂ) ^ 4)) := by
    have hft := toC_altitudeFoot_zero_of_origin hO'
    change toC (T'.altitudeFoot 0) =
      (u + w₁ + w₂ - w₁ * w₂ * star u / (T'.circumradius : ℂ) ^ 2) / 2 at hft
    rw [hft, hR', add_assoc]
    have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
    have hRc2 : (R : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hRc
    apply eq_div_of_mul_eq (mul_ne_zero (by norm_num) hA0)
    have h1 : (w₁ + w₂) * ((c : ℂ) ^ 2 * u ^ 2 - (R : ℂ) ^ 4) =
        -u * ((c : ℂ) ^ 4 - (R : ℂ) ^ 4) := by rw [hw_sum, div_mul_cancel₀ _ hA0]
    have h2 : (w₁ * w₂) * ((c : ℂ) ^ 2 * u ^ 2 - (R : ℂ) ^ 4) =
        -(R : ℂ) ^ 4 * (u ^ 2 - (c : ℂ) ^ 2) := by rw [hw_prod, div_mul_cancel₀ _ hA0]
    have h3 : (w₁ * w₂ * star u / (R : ℂ) ^ 2) * (R : ℂ) ^ 2 = w₁ * w₂ * star u :=
      div_mul_cancel₀ _ hRc2
    apply mul_right_cancel₀ hRc2
    linear_combination (R : ℂ) ^ 2 * h1 - star u * h2 - ((c : ℂ) ^ 2 * u ^ 2 - (R : ℂ) ^ 4) * h3
  let cs := Real.cos θ; let sn := Real.sin θ
  have htrig : cs ^ 2 + sn ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hu_eq : u = ⟨R * cs, R * sn⟩ := by dsimp [u]; rw [hpt, toC_pt]
  have hsu_eq : star u = ⟨R * cs, -(R * sn)⟩ := by
    rw [hu_eq]; apply Complex.ext <;> simp
  let den_c := (c : ℂ) ^ 2 * u ^ 2 - (R : ℂ) ^ 4
  have hden_real : den_c * star den_c =
      ((R ^ 4 * ((R ^ 2 + c ^ 2) ^ 2 - 4 * R ^ 2 * c ^ 2 * cs ^ 2) : ℝ) : ℂ) := by
    have hsc : star den_c = (c : ℂ) ^ 2 * star u ^ 2 - (R : ℂ) ^ 4 := by
      dsimp [den_c]; simp
    rw [hsc, show den_c = (c : ℂ) ^ 2 * u ^ 2 - (R : ℂ) ^ 4 from rfl, hsu_eq, hu_eq]
    apply Complex.ext
    · simp only [← Complex.ofReal_pow, Complex.mul_re, Complex.sub_re, Complex.sub_im,
        Complex.mul_im, sq, Complex.ofReal_re, Complex.ofReal_im]
      linear_combination (2 * R ^ 6 * c ^ 2 + R ^ 4 * c ^ 4 * (cs ^ 2 + sn ^ 2 + 1)) * htrig
    · simp only [← Complex.ofReal_pow, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, sq, Complex.ofReal_re, Complex.ofReal_im]; ring
  have hden_pos : 0 < (R ^ 2 + c ^ 2) ^ 2 - 4 * R ^ 2 * c ^ 2 * cs ^ 2 := by
    have hns : (Complex.normSq den_c : ℂ) = den_c * star den_c := complex_normSq_eq_mul_star den_c
    rw [hden_real] at hns
    have hre := Complex.ofReal_inj.mp hns
    have hpos : 0 < Complex.normSq den_c := Complex.normSq_pos.mpr hA0
    rw [hre] at hpos
    exact (mul_pos_iff_of_pos_left (pow_pos hR 4)).mp hpos
  have hnum_eq : (u ^ 2 - (c : ℂ) ^ 2) * ((c : ℂ) ^ 2 * u + (R : ℂ) ^ 2 * star u) * star den_c =
      ⟨-(R ^ 3 * cs * (R ^ 2 + c ^ 2) * ((R ^ 2 - c ^ 2) ^ 2 - 4 * R ^ 2 * c ^ 2 * sn ^ 2)),
       -(R ^ 3 * sn * (R ^ 2 - c ^ 2) * ((R ^ 2 + c ^ 2) ^ 2 + 4 * R ^ 2 * c ^ 2 * cs ^ 2))⟩ := by
    have hsc : star den_c = (c : ℂ) ^ 2 * star u ^ 2 - (R : ℂ) ^ 4 := by
      dsimp [den_c]; simp
    rw [hsc, hsu_eq, hu_eq]
    apply Complex.ext
    · simp only [← Complex.ofReal_pow, Complex.mul_re, Complex.mul_im, Complex.sub_re,
        Complex.sub_im, Complex.add_re, Complex.add_im, sq, Complex.ofReal_re, Complex.ofReal_im]
      linear_combination (-R ^ 3 * cs * (R ^ 2 + c ^ 2) *
        (R ^ 4 - R ^ 2 * c ^ 2 * (cs ^ 2 + sn ^ 2 + 1) + c ^ 4)) * htrig
    · simp only [← Complex.ofReal_pow, Complex.mul_re, Complex.mul_im, Complex.sub_re,
        Complex.sub_im, Complex.add_re, Complex.add_im, sq, Complex.ofReal_re, Complex.ofReal_im]
      linear_combination (R ^ 3 * sn * (c ^ 2 - R ^ 2) *
        (R ^ 4 + R ^ 2 * c ^ 2 * (cs ^ 2 + sn ^ 2 + 1) + c ^ 4)) * htrig
  have hfoot_rat : toC (T'.altitudeFoot 0) =
      ((u ^ 2 - (c : ℂ) ^ 2) * ((c : ℂ) ^ 2 * u + (R : ℂ) ^ 2 * star u) * star den_c) /
        ((2 * R ^ 4 * ((R ^ 2 + c ^ 2) ^ 2 - 4 * R ^ 2 * c ^ 2 * cs ^ 2) : ℝ) : ℂ) := by
    rw [hfoot_c]
    have hst0 : star den_c ≠ 0 := star_ne_zero.mpr hA0
    have h2den : ((2 * R ^ 4 * ((R ^ 2 + c ^ 2) ^ 2 - 4 * R ^ 2 * c ^ 2 * cs ^ 2) : ℝ) : ℂ) =
        2 * den_c * star den_c := by rw [mul_assoc (2 : ℂ), hden_real]; push_cast; ring
    rw [h2den, mul_div_mul_right _ _ hst0]
  apply plane_ext
  · have hre := congr_arg Complex.re hfoot_rat
    rw [toC_re, hnum_eq, Complex.div_ofReal_re] at hre
    rw [hre, pt_apply_zero, orthicLocusX_def]
    dsimp only [cs, sn]; field_simp [hR.ne', hden_pos.ne']
  · have him := congr_arg Complex.im hfoot_rat
    rw [toC_im, hnum_eq, Complex.div_ofReal_im] at him
    rw [him, pt_apply_one, orthicLocusY_def]
    dsimp only [cs, sn]; field_simp [hR.ne', hden_pos.ne']

/-- Proposition `prop:locus-orthic` (converse, acute regime `c < R`): every angle `θ : ℝ` yields a
triangle `T ∈ P(S, D)` with vertex `pt (R cos θ) (R sin θ)` whose altitude foot is
`pt (orthicLocusX R c θ) (orthicLocusY R c θ)`. -/
theorem poncelet_orthic_vertex_locus_converse_acute {α β R : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hβα : β ≤ α)
    (hPair : IsThreePonceletPair { center := 0, radius := R }
      (CentralConic.standardConic α β hα hβ.ne'))
    (hcR : (CentralConic.standardConic α β hα hβ.ne').linearEccentricity < R) (θ : ℝ) :
    let D := CentralConic.standardConic α β hα hβ.ne'
    ∃ T : Affine.Triangle ℝ Plane,
      IsInPonceletFamily { center := 0, radius := R } D T ∧
      T.points 0 = pt (R * Real.cos θ) (R * Real.sin θ) ∧
      T.altitudeFoot 0 = pt (orthicLocusX R D.linearEccentricity θ)
        (orthicLocusY R D.linearEccentricity θ) := by
  intro D
  have hR : 0 < R := lt_of_le_of_lt D.linearEccentricity_nonneg hcR
  have hpS : pt (R * Real.cos θ) (R * Real.sin θ) ∈
      ({ center := 0, radius := R } : EuclideanGeometry.Sphere Plane) := by
    rw [EuclideanGeometry.mem_sphere, dist_zero_right]
    have hsq : ‖pt (R * Real.cos θ) (R * Real.sin θ)‖ ^ 2 = R ^ 2 := by
      rw [norm_sq_plane_eq, pt_apply_zero, pt_apply_one]
      linear_combination R ^ 2 * Real.cos_sq_add_sin_sq θ
    nlinarith [norm_nonneg (pt (R * Real.cos θ) (R * Real.sin θ)), hR]
  obtain ⟨T, hT, hT0⟩ := poncelet_center_all_vertices_of_radius_lt hPair
    (CentralConic.standardConic_center _ _ _ _).symm hcR _ hpS
  exact ⟨T, hT, hT0, poncelet_orthic_vertex_locus_forward hα hβ hβα hT 0 θ hT0⟩

/-- Proposition `prop:locus-orthic` (converse, repaired obtuse regime `R < c`): an angle `θ : ℝ`
yields a triangle `T ∈ P(S, D)` with vertex `pt (R cos θ) (R sin θ)` (and altitude foot
`pt (orthicLocusX R c θ) (orthicLocusY R c θ)`) if and only if
`pt (R cos θ) (R sin θ) ∈ D.exteriorRegion \ D.pedalCurve 0`. -/
theorem poncelet_orthic_vertex_locus_converse_obtuse {α β R : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hβα : β ≤ α)
    (hPair : IsThreePonceletPair { center := 0, radius := R }
      (CentralConic.standardConic α β hα hβ.ne'))
    (hRc : R < (CentralConic.standardConic α β hα hβ.ne').linearEccentricity) (θ : ℝ) :
    let D := CentralConic.standardConic α β hα hβ.ne'
    let p := pt (R * Real.cos θ) (R * Real.sin θ)
    (p ∈ D.exteriorRegion ∧ p ∉ D.pedalCurve 0) ↔
      ∃ T : Affine.Triangle ℝ Plane,
        IsInPonceletFamily { center := 0, radius := R } D T ∧
        T.points 0 = p ∧
        T.altitudeFoot 0 = pt (orthicLocusX R D.linearEccentricity θ)
          (orthicLocusY R D.linearEccentricity θ) := by
  intro D p
  obtain ⟨T₀, hT₀⟩ := (isThreePonceletPair_iff _ _).mp hPair
  have hR : 0 < R := by
    change 0 < ({ center := 0, radius := R } : EuclideanGeometry.Sphere Plane).radius
    rw [← poncelet_circumradius_eq hT₀]; exact circumradius_pos T₀
  have hpS : p ∈ ({ center := 0, radius := R } : EuclideanGeometry.Sphere Plane) := by
    rw [EuclideanGeometry.mem_sphere, dist_zero_right]
    have hsq : ‖p‖ ^ 2 = R ^ 2 := by
      dsimp [p]; rw [norm_sq_plane_eq, pt_apply_zero, pt_apply_one]
      linear_combination R ^ 2 * Real.cos_sq_add_sin_sq θ
    nlinarith [norm_nonneg p, hR]
  have heqv := poncelet_center_exterior_arc_vertices_of_radius_gt hPair
    (CentralConic.standardConic_center _ _ _ _).symm hRc p hpS
  constructor
  · intro hp
    obtain ⟨T, hT, hT0⟩ := heqv.mpr hp
    exact ⟨T, hT, hT0, poncelet_orthic_vertex_locus_forward hα hβ hβα hT 0 θ hT0⟩
  · rintro ⟨T, hT, hT0, _⟩
    exact heqv.mp ⟨T, hT, hT0⟩

end OrthicVertexLocus

section PolarCircles

private lemma polarCircleRadius_nonneg (T : Affine.Triangle ℝ Plane) :
    0 ≤ polarCircleRadius T := by
  rw [polarCircleRadius_def]; exact Real.sqrt_nonneg _

/-- Remark after `def:5.1`: the product `|A_i H| * |H H_i|` is independent of `i : Fin 3` and
equals `(polarCircleRadius T) ^ 2`. -/
theorem polarCircleRadius_sq_eq_dist_mul (T : Affine.Triangle ℝ Plane) (i : Fin 3) :
    dist (T.points i) T.orthocenter * dist T.orthocenter (T.altitudeFoot i) =
      polarCircleRadius T ^ 2 := by
  rw [polarCircleRadius_def, Real.sq_sqrt (mul_nonneg dist_nonneg dist_nonneg),
    dist_orthocenter_altitudeFoot_mul T i, dist_orthocenter_altitudeFoot_mul T 0]

/-- For an obtuse triangle `T`, `polarCircleRadius T ^ 2 = (|OH|^2 - R^2) / 2`. -/
theorem polarCircleRadius_sq_of_obtuse {T : Affine.Triangle ℝ Plane} (hobt : IsObtuseTriangle T) :
    polarCircleRadius T ^ 2 =
      (dist T.circumcenter T.orthocenter ^ 2 - T.circumradius ^ 2) / 2 := by
  have hgt : T.circumradius < dist T.circumcenter T.orthocenter :=
    (isObtuseTriangle_iff_dist_orthocenter T).mp hobt
  have hR := circumradius_pos T
  rw [← polarCircleRadius_sq_eq_dist_mul T 0, dist_orthocenter_altitudeFoot_mul T 0,
    abs_of_neg (by nlinarith : T.circumradius ^ 2 - dist T.circumcenter T.orthocenter ^ 2 < 0)]
  ring

/-- For an obtuse triangle `T`, `polarCircleRadius T = √((|OH|^2 - R^2) / 2)`. -/
theorem polarCircleRadius_of_obtuse {T : Affine.Triangle ℝ Plane} (hobt : IsObtuseTriangle T) :
    polarCircleRadius T =
      Real.sqrt ((dist T.circumcenter T.orthocenter ^ 2 - T.circumradius ^ 2) / 2) := by
  rw [← polarCircleRadius_sq_of_obtuse hobt, Real.sqrt_sq (polarCircleRadius_nonneg T)]

/-- If `T₀ ∈ P(S, D)` is obtuse and `S.center = D.center ∨ D.IsFocus S.center`, then every
triangle in `P(S, D)` is obtuse. -/
theorem poncelet_all_obtuse_of_center_or_focus {D : CentralConic}
    {S : EuclideanGeometry.Sphere Plane} {T₀ : Affine.Triangle ℝ Plane}
    (hT₀ : IsInPonceletFamily S D T₀) (hobt₀ : IsObtuseTriangle T₀)
    (hor : S.center = D.center ∨ D.IsFocus S.center) :
    ∀ T : Affine.Triangle ℝ Plane, IsInPonceletFamily S D T → IsObtuseTriangle T := by
  intro T hT
  have hd := (poncelet_dist_OH_invariant_iff ((isThreePonceletPair_iff S D).mpr ⟨T₀, hT₀⟩)).mpr hor
    T T₀ hT hT₀
  rw [isObtuseTriangle_iff_dist_orthocenter, poncelet_circumcenter_eq hT,
    poncelet_circumradius_eq hT, hd, ← poncelet_circumcenter_eq hT₀,
    ← poncelet_circumradius_eq hT₀]
  exact (isObtuseTriangle_iff_dist_orthocenter T₀).mp hobt₀

/-- Theorem `thm:5.5`: for an obtuse triangle `T₀ ∈ P(S, D)`, the polar circles of all obtuse
triangles in `P(S, D)` are congruent (have equal radius) if and only if `S.center = D.center` or
`D.IsFocus S.center`. -/
theorem poncelet_polarCircleRadius_invariant_iff {D : CentralConic}
    {S : EuclideanGeometry.Sphere Plane} {T₀ : Affine.Triangle ℝ Plane}
    (hT₀ : IsInPonceletFamily S D T₀) (hobt₀ : IsObtuseTriangle T₀) :
    (∀ T₁ T₂ : Affine.Triangle ℝ Plane, IsInPonceletFamily S D T₁ →
        IsInPonceletFamily S D T₂ → IsObtuseTriangle T₁ → IsObtuseTriangle T₂ →
        polarCircleRadius T₁ = polarCircleRadius T₂) ↔
      (S.center = D.center ∨ D.IsFocus S.center) := by
  classical
  constructor
  · intro hinv; by_contra hnot; push Not at hnot; obtain ⟨hOc, hOF⟩ := hnot
    obtain ⟨F, hF⟩ := D.exists_focus
    let O := S.center; let R := S.radius; let r₁ := dist O T₀.orthocenter
    let r₂ := dist O F * dist O (Equiv.pointReflection D.center F) / R
    let H_bad :=
      (finite_two_circles_inter (poncelet_circle_pointReflection_ne hOc) {r₁} r₂).toFinset
    have hP₀ : R < dist O T₀.orthocenter := by
      change S.radius < dist S.center T₀.orthocenter
      rw [← poncelet_circumcenter_eq hT₀, ← poncelet_circumradius_eq hT₀]
      exact (isObtuseTriangle_iff_dist_orthocenter T₀).mp hobt₀
    obtain ⟨T, hT, hT_gt, hT_ne⟩ :=
      exists_poncelet_near_avoiding_orthocenters hT₀ hOF H_bad isOpen_Ioi hP₀
    have hobt : IsObtuseTriangle T := by
      rw [isObtuseTriangle_iff_dist_orthocenter, poncelet_circumcenter_eq hT,
        poncelet_circumradius_eq hT]; exact hT_gt
    have heq := congr_arg (· ^ 2) (hinv T T₀ hT hT₀ hobt hobt₀)
    rw [polarCircleRadius_sq_of_obtuse hobt, polarCircleRadius_sq_of_obtuse hobt₀,
      poncelet_circumcenter_eq hT, poncelet_circumcenter_eq hT₀,
      poncelet_circumradius_eq hT, poncelet_circumradius_eq hT₀] at heq
    have hsq : dist S.center T.orthocenter ^ 2 = r₁ ^ 2 := by dsimp [O, r₁]; linarith
    have hd_eq : dist T.orthocenter O = r₁ := by
      rw [dist_comm]; dsimp [O, r₁]
      nlinarith [dist_nonneg (x := S.center) (y := T.orthocenter),
        dist_nonneg (x := S.center) (y := T₀.orthocenter)]
    exact hT_ne ((Set.Finite.mem_toFinset _).mpr
      ⟨Finset.mem_singleton.mpr hd_eq, poncelet_orthocenter_dist hT hF⟩)
  · intro hor T₁ T₂ hT₁ hT₂ hobt₁ hobt₂
    rw [polarCircleRadius_of_obtuse hobt₁, polarCircleRadius_of_obtuse hobt₂,
      poncelet_circumcenter_eq hT₁, poncelet_circumcenter_eq hT₂,
      poncelet_circumradius_eq hT₁, poncelet_circumradius_eq hT₂,
      (poncelet_dist_OH_invariant_iff ((isThreePonceletPair_iff S D).mpr ⟨T₀, hT₀⟩)).mpr hor
        T₁ T₂ hT₁ hT₂]

/-- Corollary `cor:5.16`: for an obtuse triangle `T` circumscribed about `D` with
`T.circumcenter = D.center`, `D` is an ellipse, `polarCircleRadius T = √(2 a b)`, and the area of
the polar circle is twice the area of the ellipse (`π r_p^2 = 2 (π a b)`). -/
theorem polarCircleRadius_of_center_obtuse {D : CentralConic} {T : Affine.Triangle ℝ Plane}
    (hT : IsCircumscribed T D) (hOD : T.circumcenter = D.center) (hobt : IsObtuseTriangle T) :
    D.IsEllipse ∧
      polarCircleRadius T = Real.sqrt (2 * D.semiMajor * D.semiMinor) ∧
      Real.pi * polarCircleRadius T ^ 2 = 2 * (Real.pi * D.semiMajor * D.semiMinor) := by
  have hEll := isEllipse_of_circumscribed_center hT hOD
  have hmem := isInPonceletFamily_self hT
  have hcen : T.circumsphere.center = D.center := by
    simpa [Affine.Simplex.circumsphere_center] using hOD
  obtain ⟨hR, hOH⟩ := circumradius_and_dist_OH_of_center_obtuse hmem hcen hobt
  simp only [Affine.Simplex.circumsphere_radius, Affine.Simplex.circumsphere_center] at hR hOH
  have hsq : polarCircleRadius T ^ 2 = 2 * D.semiMajor * D.semiMinor := by
    rw [polarCircleRadius_sq_of_obtuse hobt, hR, hOH]; ring
  refine ⟨hEll, ?_, by rw [hsq]; ring⟩
  rw [← Real.sqrt_sq (polarCircleRadius_nonneg T), hsq]

/-- Theorem `thm:5.6`(a): for an obtuse triangle `T` circumscribed about `D`, the center of its
polar circle coincides with a focus of `D` distinct from `T.circumcenter` if and only if
`T.circumcenter` coincides with one of the foci of `D`. -/
theorem polarCircle_center_isFocus_iff {D : CentralConic} {T : Affine.Triangle ℝ Plane}
    (hT : IsCircumscribed T D) (hobt : IsObtuseTriangle T) :
    (∃ F : Plane, D.IsFocus F ∧ F ≠ T.circumcenter ∧ (polarCircle T).center = F) ↔
      D.IsFocus T.circumcenter := by
  have hR := circumradius_pos T
  have hOH_gt : T.circumradius < dist T.circumcenter T.orthocenter :=
    (isObtuseTriangle_iff_dist_orthocenter T).mp hobt
  constructor
  · rintro ⟨F, hF, _, hHF⟩
    simp only [polarCircle_center] at hHF
    let F' := Equiv.pointReflection D.center F
    let O := T.circumcenter
    let O' := Equiv.pointReflection D.center O
    have hdist_symm : dist F O' = dist O F' := by
      rw [dist_eq_norm, dist_eq_norm]
      have hsub : F - O' = O - F' := by
        dsimp [F', O']
        rw [Equiv.pointReflection_apply, Equiv.pointReflection_apply, vsub_eq_sub, vsub_eq_sub,
          vadd_eq_add, vadd_eq_add]; abel
      rw [hsub]
    have hd := poncelet_orthocenter_dist (isInPonceletFamily_self hT) hF
    change dist T.orthocenter O' = dist O F * dist O F' / T.circumradius at hd
    rw [hHF, hdist_symm] at hd
    have hmul : dist O F' * (T.circumradius - dist O F) = 0 := by
      have := (eq_div_iff hR.ne').mp hd; linarith
    have hne_R : T.circumradius - dist O F ≠ 0 := fun h0 ↦ by
      have hOF_R : dist O F = T.circumradius := by linarith
      have hce := poncelet_chapple_euler_forward (isInPonceletFamily_self hT) hF
      change (T.circumradius ^ 2 - dist O F ^ 2) * (T.circumradius ^ 2 - dist O F' ^ 2) =
        4 * D.conicSign * D.semiMinor ^ 2 * T.circumradius ^ 2 at hce
      rw [hOF_R, sub_self, zero_mul] at hce
      rcases D.isEllipse_or_isHyperbola with he | hh
      · rw [CentralConic.conicSign_of_isEllipse he] at hce
        nlinarith [sq_pos_of_pos D.semiMinor_pos, sq_pos_of_pos hR]
      · rw [CentralConic.conicSign_of_isHyperbola hh] at hce
        nlinarith [sq_pos_of_pos D.semiMinor_pos, sq_pos_of_pos hR]
    have hOF' : O = F' := dist_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hne_R)
    change D.IsFocus O; rw [hOF']
    exact CentralConic.isFocus_pointReflection_center hF
  · intro hOF
    refine ⟨Equiv.pointReflection D.center T.circumcenter,
      CentralConic.isFocus_pointReflection_center hOF, ?_, ?_⟩
    · intro heq
      have hH := poncelet_orthocenter_eq_other_focus (isInPonceletFamily_self hT) hOF rfl
      change T.orthocenter = Equiv.pointReflection D.center T.circumcenter at hH
      rw [hH, heq, dist_self] at hOH_gt; linarith
    · simp only [polarCircle_center]
      exact poncelet_orthocenter_eq_other_focus (isInPonceletFamily_self hT) hOF rfl

/-- Theorem `thm:5.6`(b): for an obtuse triangle `T₀ ∈ P(S, D)`, the polar circle is completely
invariant across obtuse triangles in `P(S, D)` if and only if `D.IsFocus S.center`. -/
theorem poncelet_polarCircle_invariant_iff {D : CentralConic}
    {S : EuclideanGeometry.Sphere Plane} {T₀ : Affine.Triangle ℝ Plane}
    (hT₀ : IsInPonceletFamily S D T₀) (hobt₀ : IsObtuseTriangle T₀) :
    (∀ T : Affine.Triangle ℝ Plane, IsInPonceletFamily S D T → IsObtuseTriangle T →
        polarCircle T = polarCircle T₀) ↔
      D.IsFocus S.center := by
  classical
  constructor
  · intro hinv; by_contra hOF
    have hP₀ : S.radius < dist S.center T₀.orthocenter := by
      rw [← poncelet_circumcenter_eq hT₀, ← poncelet_circumradius_eq hT₀]
      exact (isObtuseTriangle_iff_dist_orthocenter T₀).mp hobt₀
    obtain ⟨T, hT, hT_gt, hT_ne⟩ :=
      exists_poncelet_near_avoiding_orthocenters hT₀ hOF {T₀.orthocenter} isOpen_Ioi hP₀
    have hobt : IsObtuseTriangle T := by
      rw [isObtuseTriangle_iff_dist_orthocenter, poncelet_circumcenter_eq hT,
        poncelet_circumradius_eq hT]; exact hT_gt
    have hc := congr_arg EuclideanGeometry.Sphere.center (hinv T hT hobt)
    simp only [polarCircle_center] at hc
    exact hT_ne (Finset.mem_singleton.mpr hc)
  · intro hOF T hT hobt
    ext
    · simp only [polarCircle_center]
      rw [poncelet_orthocenter_eq_other_focus hT hOF rfl,
        poncelet_orthocenter_eq_other_focus hT₀ hOF rfl]
    · simp only [polarCircle_radius]
      exact (poncelet_polarCircleRadius_invariant_iff hT₀ hobt₀).mpr (Or.inr hOF)
        T T₀ hT hT₀ hobt hobt₀

/-- "Moreover" clause of Theorem `thm:5.6`: when `T₀ ∈ P(S, D)` is obtuse and `D.IsFocus S.center`,
`D` is a hyperbola and every `T ∈ P(S, D)` is obtuse with polar circle centered at the other focus
and equal to `polarCircle T₀`. -/
theorem poncelet_polarCircle_invariant_of_focus {D : CentralConic}
    {S : EuclideanGeometry.Sphere Plane} {T₀ : Affine.Triangle ℝ Plane}
    (hT₀ : IsInPonceletFamily S D T₀) (hobt₀ : IsObtuseTriangle T₀) (hOF : D.IsFocus S.center) :
    D.IsHyperbola ∧
      ∀ T : Affine.Triangle ℝ Plane, IsInPonceletFamily S D T →
        IsObtuseTriangle T ∧
          (polarCircle T).center = Equiv.pointReflection D.center S.center ∧
          polarCircle T = polarCircle T₀ := by
  have hOF₀ : D.IsFocus T₀.circumcenter := by rwa [poncelet_circumcenter_eq hT₀]
  have hHyp := ((semiAxes_of_circumscribed_focus ((isInPonceletFamily_iff S D T₀).mp hT₀).2
    hOF₀).2.2.2).mp hobt₀
  refine ⟨hHyp, fun T hT ↦ ?_⟩
  have hobt := poncelet_all_obtuse_of_center_or_focus hT₀ hobt₀ (Or.inr hOF) T hT
  exact ⟨hobt, by simp only [polarCircle_center]
                  exact poncelet_orthocenter_eq_other_focus hT hOF rfl,
    (poncelet_polarCircle_invariant_iff hT₀ hobt₀).mpr hOF T hT hobt⟩

/-- Corollary `cor:5.17`: for an obtuse triangle `T` circumscribed about `D` with
`D.IsFocus T.circumcenter`, `D` is a hyperbola, `polarCircleRadius T = √2 * b`, and the area of
the polar circle is twice the area of the minor auxiliary circle (`π r_p^2 = 2 (π b^2)`). -/
theorem polarCircleRadius_of_focus_obtuse {D : CentralConic} {T : Affine.Triangle ℝ Plane}
    (hT : IsCircumscribed T D) (hOF : D.IsFocus T.circumcenter) (hobt : IsObtuseTriangle T) :
    D.IsHyperbola ∧
      polarCircleRadius T = Real.sqrt 2 * D.semiMinor ∧
      Real.pi * polarCircleRadius T ^ 2 = 2 * (Real.pi * D.semiMinor ^ 2) := by
  obtain ⟨hR, hb, _, hHyp_iff⟩ := semiAxes_of_circumscribed_focus hT hOF
  have hHyp := hHyp_iff.mp hobt
  have hOH := dist_circumcenter_orthocenter_of_focus hT hOF
  rw [CentralConic.conicSign_of_isHyperbola hHyp] at hb
  have hsq : polarCircleRadius T ^ 2 = 2 * D.semiMinor ^ 2 := by
    rw [polarCircleRadius_sq_of_obtuse hobt, hR, hOH]; linarith
  refine ⟨hHyp, ?_, by rw [hsq]; ring⟩
  have hr2 : (Real.sqrt 2 * D.semiMinor) ^ 2 = 2 * D.semiMinor ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have hnn1 : 0 ≤ polarCircleRadius T := polarCircleRadius_nonneg T
  have hnn2 : 0 ≤ Real.sqrt 2 * D.semiMinor := mul_nonneg (Real.sqrt_nonneg _) D.semiMinor_pos.le
  nlinarith

end PolarCircles

end Papers.arxiv_2603_28822
