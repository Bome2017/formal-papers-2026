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

public import Papers.arxiv_2603_28822.PonceletInvariance
import Papers.arxiv_2603_28822.OrthicFoundations

/-!
# Inellipse Constructions

Formalizes Section 3 of `arXiv:2603.28822v1` under standard Lean axioms:
* `\label{prop:3.1}`: `circumcenterInellipse`, `existsUnique_circumscribed_conic_center_eq`.
* `\label{prop:3.2}` (repaired): `circumcenterOrthocenterConic`,
  `existsUnique_circumscribed_conic_foci_eq`, `existsUnique_acute_circumscribed_conic_foci_eq`,
  `exists_oblique_triangle_no_circumscribed_conic_foci_eq`.
* `\label{prop:3.3}`: `steinerMatrix`, `steinerMatrixInv`, `steinerInellipse`,
  `steinerCircumellipse`, `existsUnique_steiner_inellipse`, `existsUnique_steiner_circumellipse`.

## Source correspondence
* `main.tex` (`arXiv:2603.28822v1`): Section 3.

## Formalization Notes
* `\label{prop:3.2}`: fails on obtuse triangles whose nine-point center lies on a sideline.
-/

public section

namespace Papers.arxiv_2603_28822

open Matrix EuclideanGeometry InnerProductSpace Complex
open scoped RealInnerProductSpace

section GeneralConicHelpers

private lemma invQuadForm_inv_eq (D : CentralConic) : D.invQuadForm⁻¹ = D.quadForm :=
  CentralConic.invQuadForm_def D ▸
    Matrix.nonsing_inv_nonsing_inv D.quadForm (isUnit_iff_ne_zero.mpr D.det_ne_zero)

private lemma centralConic_eq_of_center_invQuadForm {D₁ D₂ : CentralConic}
    (hc : D₁.center = D₂.center) (hi : D₁.invQuadForm = D₂.invQuadForm) : D₁ = D₂ := by
  apply CentralConic.ext hc; rw [← invQuadForm_inv_eq D₁, ← invQuadForm_inv_eq D₂, hi]

private lemma isEllipse_iff_quadForm_det_pos (D : CentralConic) :
    D.IsEllipse ↔ 0 < D.quadForm.det := by
  rw [CentralConic.isEllipse_iff]
  have hmul : D.alpha * D.beta = D.quadForm.det⁻¹ := by
    rw [D.alpha_mul_beta, CentralConic.invQuadForm_def, det_nonsing_inv, Ring.inverse_eq_inv']
  exact ⟨fun hβ ↦ inv_pos.mp (hmul ▸ mul_pos D.alpha_pos hβ),
    fun hdet ↦ (mul_pos_iff_of_pos_left D.alpha_pos).mp (hmul.symm ▸ inv_pos.mpr hdet)⟩

private noncomputable def focusMatrix (β : ℝ) (f₀ : Plane) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![β + f₀ 0 ^ 2, f₀ 0 * f₀ 1], ![f₀ 0 * f₀ 1, β + f₀ 1 ^ 2]]

private lemma focusMatrix_det (β : ℝ) (f₀ : Plane) :
    (focusMatrix β f₀).det = β * (β + (f₀ 0 ^ 2 + f₀ 1 ^ 2)) := by
  rw [det_fin_two]
  simp only [focusMatrix, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one]; ring

private noncomputable def conicOfCenterFocusBeta (center f₀ : Plane) {β : ℝ} (hβ : β ≠ 0)
    (hα : 0 < β + (f₀ 0 ^ 2 + f₀ 1 ^ 2)) : CentralConic :=
  have hB_ne : (focusMatrix β f₀).det ≠ 0 := focusMatrix_det β f₀ ▸ mul_ne_zero hβ hα.ne'
  { center := center, quadForm := (focusMatrix β f₀)⁻¹
    isSymm := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [focusMatrix, Matrix.inv_def, adjugate_fin_two]
    det_ne_zero := by rw [det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero hB_ne
    exists_pos := by
      by_cases hf : f₀ 0 ^ 2 + f₀ 1 ^ 2 = 0
      · have ⟨hf0, hf1⟩ : f₀ 0 = 0 ∧ f₀ 1 = 0 := ⟨by nlinarith, by nlinarith⟩
        have hβp : 0 < β := by linarith
        refine ⟨![1, 0], ?_⟩
        suffices 0 < β⁻¹ * β⁻¹ * β by
          simpa [quadEval2_apply, Matrix.inv_def, Ring.inverse_eq_inv', focusMatrix, hf0, hf1,
            det_fin_two, adjugate_fin_two] using this
        positivity
      · refine ⟨(focusMatrix β f₀).mulVec ![f₀ 0, f₀ 1], ?_⟩
        rw [quadEval2_def, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hB_ne),
          one_mulVec]
        have hv : dotProduct ((focusMatrix β f₀).mulVec ![f₀ 0, f₀ 1]) ![f₀ 0, f₀ 1] =
            (β + (f₀ 0 ^ 2 + f₀ 1 ^ 2)) * (f₀ 0 ^ 2 + f₀ 1 ^ 2) := by
          simp [focusMatrix, mulVec, dotProduct, Fin.sum_univ_two]; ring
        rw [hv]; exact mul_pos hα (lt_of_le_of_ne (by positivity) (Ne.symm hf)) }

private lemma conicOfCenterFocusBeta_center (center f₀ : Plane) {β : ℝ} (hβ : β ≠ 0)
    (hα : 0 < β + (f₀ 0 ^ 2 + f₀ 1 ^ 2)) :
    (conicOfCenterFocusBeta center f₀ hβ hα).center = center := rfl

private lemma conicOfCenterFocusBeta_invQuadForm (center f₀ : Plane) {β : ℝ} (hβ : β ≠ 0)
    (hα : 0 < β + (f₀ 0 ^ 2 + f₀ 1 ^ 2)) :
    (conicOfCenterFocusBeta center f₀ hβ hα).invQuadForm = focusMatrix β f₀ :=
  CentralConic.invQuadForm_def _ ▸ Matrix.nonsing_inv_nonsing_inv (focusMatrix β f₀)
    (isUnit_iff_ne_zero.mpr (focusMatrix_det β f₀ ▸ mul_ne_zero hβ hα.ne'))

private lemma conicOfCenterFocusBeta_isFocus (center f₀ : Plane) {β : ℝ} (hβ : β ≠ 0)
    (hα : 0 < β + (f₀ 0 ^ 2 + f₀ 1 ^ 2)) :
    (conicOfCenterFocusBeta center f₀ hβ hα).IsFocus (center + f₀) := by
  rw [CentralConic.isFocus_iff, show (conicOfCenterFocusBeta center f₀ hβ hα).center = center
    from rfl, conicOfCenterFocusBeta_invQuadForm]
  simp only [focusMatrix, PiLp.add_apply, add_sub_cancel_left, Matrix.of_apply, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one]; exact ⟨by ring, by ring⟩

private lemma focusMatrix_sqrt_discrim (β : ℝ) (f₀ : Plane) :
    Real.sqrt ((focusMatrix β f₀ 0 0 - focusMatrix β f₀ 1 1) ^ 2 +
      4 * focusMatrix β f₀ 0 1 ^ 2) = f₀ 0 ^ 2 + f₀ 1 ^ 2 := by
  simp only [focusMatrix, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show (β + f₀ 0 ^ 2 - (β + f₀ 1 ^ 2)) ^ 2 + 4 * (f₀ 0 * f₀ 1) ^ 2 =
    (f₀ 0 ^ 2 + f₀ 1 ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]

private lemma conicOfCenterFocusBeta_alpha (center f₀ : Plane) {β : ℝ} (hβ : β ≠ 0)
    (hα : 0 < β + (f₀ 0 ^ 2 + f₀ 1 ^ 2)) :
    (conicOfCenterFocusBeta center f₀ hβ hα).alpha = β + (f₀ 0 ^ 2 + f₀ 1 ^ 2) := by
  rw [CentralConic.alpha_def, conicOfCenterFocusBeta_invQuadForm, focusMatrix_sqrt_discrim]
  simp [focusMatrix]; ring

private lemma conicOfCenterFocusBeta_beta (center f₀ : Plane) {β : ℝ} (hβ : β ≠ 0)
    (hα : 0 < β + (f₀ 0 ^ 2 + f₀ 1 ^ 2)) :
    (conicOfCenterFocusBeta center f₀ hβ hα).beta = β := by
  rw [CentralConic.beta_def, conicOfCenterFocusBeta_invQuadForm, focusMatrix_sqrt_discrim]
  simp [focusMatrix]; ring

private lemma complex_ne_zero_of_circle {z : ℂ} {R : ℝ} (hR : 0 < R)
    (hz : z * star z = (R : ℂ) ^ 2) : z ≠ 0 := by
  intro h; rw [h, zero_mul] at hz
  have hre := congr_arg Complex.re hz
  rw [Complex.zero_re, show ((R : ℂ) ^ 2).re = R ^ 2 by simp [sq]] at hre
  nlinarith [sq_pos_of_pos hR]

private lemma ponceletNF_ne_zero_of_pos {β R : ℝ} (hβ : 0 < β) (hR : 0 < R) (f₀ u v : ℂ)
    (hu : u * star u = (R : ℂ) ^ 2) (hv : v * star v = (R : ℂ) ^ 2) :
    ponceletNF β R f₀ u v ≠ 0 := by
  have hRstar : star (R : ℂ) = (R : ℂ) := by rw [Complex.star_def, Complex.conj_ofReal]
  let ζ : ℂ := (R : ℂ) ^ 2 * f₀ + star f₀ * u * v
  have hζ_conj : u * v * star ζ = (R : ℂ) ^ 2 * ζ := by
    rw [show star ζ = (R : ℂ) ^ 2 * star f₀ + f₀ * star u * star v by
      simp only [ζ, star_add, star_mul, star_pow, hRstar, star_star]; ring]
    linear_combination f₀ * v * star v * hu + f₀ * (R : ℂ) ^ 2 * hv
  have hNF_mul : (R : ℂ) ^ 2 * ponceletNF β R f₀ u v =
      u * v * ((4 * β * R ^ 4 + Complex.normSq ζ : ℝ) : ℂ) := by
    have hζ_sq : (R : ℂ) ^ 2 * ζ ^ 2 = u * v * ((Complex.normSq ζ : ℝ) : ℂ) := by
      rw [show ((Complex.normSq ζ : ℝ) : ℂ) = ζ * star ζ by
        rw [show star ζ = (starRingEnd ℂ) ζ from rfl, Complex.mul_conj]]
      calc (R : ℂ) ^ 2 * ζ ^ 2 = ζ * ((R : ℂ) ^ 2 * ζ) := by ring
        _ = u * v * (ζ * star ζ) := by rw [← hζ_conj]; ring
    rw [ponceletNF_def, mul_add, ← mul_assoc, hζ_sq]; push_cast; ring
  have hpos : 0 < 4 * β * R ^ 4 + Complex.normSq ζ := by
    have := Complex.normSq_nonneg ζ; positivity
  intro h0; rw [h0, mul_zero] at hNF_mul
  exact mul_ne_zero (mul_ne_zero (complex_ne_zero_of_circle hR hu)
    (complex_ne_zero_of_circle hR hv)) (Complex.ofReal_ne_zero.mpr hpos.ne') hNF_mul.symm

private lemma ponceletL_ne_zero_of_not_mem_line {O : Plane} {R : ℝ} (hR : 0 < R)
    {p q : Plane} (hp : dist p O = R) (hq : dist q O = R) (hpq : p ≠ q)
    {M₀ : Plane} (hM : M₀ ∉ line[ℝ, p, q]) :
    (R : ℂ) ^ 2 * (toC (p - O) + toC (q - O)) - (R : ℂ) ^ 2 * toC (M₀ - O) -
      star (toC (M₀ - O)) * toC (p - O) * toC (q - O) ≠ 0 := by
  let u := toC (p - O); let v := toC (q - O); let m := toC (M₀ - O)
  let d : ℝ := (p 1 - q 1) * (M₀ 0 - p 0) + (q 0 - p 0) * (M₀ 1 - p 1)
  have hd_ne : d ≠ 0 := fun hd ↦ hM <| mem_affineSpan_pair_iff_exists_lineMap_eq.mpr <| by
    have hden : (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 ≠ 0 := fun h0 ↦ hpq <|
      plane_ext (by nlinarith) (by nlinarith)
    refine ⟨((M₀ 0 - p 0) * (q 0 - p 0) + (M₀ 1 - p 1) * (q 1 - p 1)) /
        ((q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2), plane_ext ?_ ?_⟩ <;>
      rw [AffineMap.lineMap_apply_module] <;> simp only [PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul] <;> field_simp [hden]
    · linear_combination (q 1 - p 1) * hd
    · linear_combination -(q 0 - p 0) * hd
  have hu : u * star u = (R : ℂ) ^ 2 := by rw [toC_mul_star, ← dist_eq_norm, hp]
  have hv : v * star v = (R : ℂ) ^ 2 := by rw [toC_mul_star, ← dist_eq_norm, hq]
  have hre (z : ℂ) : (z.re : ℂ) = (z + star z) / 2 := by
    rw [Complex.star_def, Complex.add_conj]; push_cast; ring
  have him (z : ℂ) : (z.im : ℂ) = (z - star z) / (2 * Complex.I) := by
    rw [show z - star z = 2 * Complex.I * (z.im : ℂ) by
        rw [Complex.star_def, Complex.sub_conj]; push_cast; ring,
      mul_div_cancel_left₀ _ (mul_ne_zero (by norm_num) Complex.I_ne_zero)]
  have hid : 2 * Complex.I * (d : ℂ) =
      (v - u) / (u * v) * ((R : ℂ) ^ 2 * (u + v) - (R : ℂ) ^ 2 * m - star m * u * v) := by
    rw [show (d : ℂ) = ((u.im : ℂ) - v.im) * ((m.re : ℂ) - u.re) +
        ((v.re : ℂ) - u.re) * ((m.im : ℂ) - u.im) by dsimp [d, u, v, m]; simp,
      hre m, hre u, hre v, him m, him u, him v,
      star_eq_sq_div_of_norm hR hu, star_eq_sq_div_of_norm hR hv]
    field_simp [complex_ne_zero_of_circle hR hu, complex_ne_zero_of_circle hR hv,
      Complex.I_ne_zero]; ring
  intro hL0; rw [hL0, mul_zero] at hid
  exact mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.mpr hd_ne) hid

private lemma dist_eq_one_of_sq {p c : Plane} (h : (p 0 - c 0) ^ 2 + (p 1 - c 1) ^ 2 = 1) :
    dist p c = 1 := by nlinarith [dist_sq_plane_eq p c, dist_nonneg (x := p) (y := c)]

private noncomputable def unitCircleTriangle (c p₀ p₁ p₂ : Plane)
    (hp₀ : (p₀ 0 - c 0) ^ 2 + (p₀ 1 - c 1) ^ 2 = 1)
    (hp₁ : (p₁ 0 - c 0) ^ 2 + (p₁ 1 - c 1) ^ 2 = 1)
    (hp₂ : (p₂ 0 - c 0) ^ 2 + (p₂ 1 - c 1) ^ 2 = 1)
    (h01 : p₀ ≠ p₁) (h02 : p₀ ≠ p₂) (h12 : p₁ ≠ p₂) : Affine.Triangle ℝ Plane :=
  ⟨![p₀, p₁, p₂], affineIndependent_iff_not_collinear_set.mpr
    (circle_three_points_not_collinear (dist_eq_one_of_sq hp₀) (dist_eq_one_of_sq hp₁)
      (dist_eq_one_of_sq hp₂) h01 h02 h12)⟩

private lemma unitCircleTriangle_circumsphere (c p₀ p₁ p₂ : Plane)
    (hp₀ : (p₀ 0 - c 0) ^ 2 + (p₀ 1 - c 1) ^ 2 = 1)
    (hp₁ : (p₁ 0 - c 0) ^ 2 + (p₁ 1 - c 1) ^ 2 = 1)
    (hp₂ : (p₂ 0 - c 0) ^ 2 + (p₂ 1 - c 1) ^ 2 = 1)
    (h01 : p₀ ≠ p₁) (h02 : p₀ ≠ p₂) (h12 : p₁ ≠ p₂) :
    let T := unitCircleTriangle c p₀ p₁ p₂ hp₀ hp₁ hp₂ h01 h02 h12
    T.circumcenter = c ∧ T.circumradius = 1 := by
  intro T; let S : EuclideanGeometry.Sphere Plane := ⟨c, 1⟩
  have hsub : Set.range T.points ⊆ (S : Set Plane) := by
    rintro x ⟨i, rfl⟩
    fin_cases i <;> exact EuclideanGeometry.mem_sphere.mpr (dist_eq_one_of_sq (by assumption))
  have hmem : S.center ∈ affineSpan ℝ (Set.range T.points) := by
    rw [T.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
      (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])]
    exact AffineSubspace.mem_top ℝ Plane S.center
  have hcirc := (T.circumsphere_unique_dist_eq.2 S ⟨hmem, fun _ hx ↦ hsub hx⟩).symm
  exact ⟨by simpa [Affine.Simplex.circumsphere_center] using congr_arg Sphere.center hcirc,
    by simpa [Affine.Simplex.circumsphere_radius] using congr_arg Sphere.radius hcirc⟩

private lemma circle_pt_mul_star (T : Affine.Triangle ℝ Plane) (i : Fin 3) :
    toC (T.points i - T.circumcenter) * star (toC (T.points i - T.circumcenter)) =
      (T.circumradius : ℂ) ^ 2 := by
  rw [toC_mul_star, ← dist_eq_norm, T.dist_circumcenter_eq_circumradius i]

private lemma orthocenter_sub_toC (T : Affine.Triangle ℝ Plane) :
    toC (T.orthocenter - T.circumcenter) = toC (T.points 0 - T.circumcenter) +
      toC (T.points 1 - T.circumcenter) + toC (T.points 2 - T.circumcenter) := by
  rw [orthocenter_sub_circumcenter_eq T, toC_add, toC_add]

private lemma star_orthocenter_sub_toC (T : Affine.Triangle ℝ Plane) :
    star (toC (T.orthocenter - T.circumcenter)) = (T.circumradius : ℂ) ^ 2 *
      (toC (T.points 0 - T.circumcenter) * toC (T.points 1 - T.circumcenter) +
        toC (T.points 1 - T.circumcenter) * toC (T.points 2 - T.circumcenter) +
        toC (T.points 2 - T.circumcenter) * toC (T.points 0 - T.circumcenter)) /
      (toC (T.points 0 - T.circumcenter) * toC (T.points 1 - T.circumcenter) *
        toC (T.points 2 - T.circumcenter)) := by
  have hR := circumradius_pos T
  have hu := circle_pt_mul_star T 0; have hw1 := circle_pt_mul_star T 1
  have hw2 := circle_pt_mul_star T 2
  refine eq_div_of_mul_eq (mul_ne_zero (mul_ne_zero (complex_ne_zero_of_circle hR hu)
    (complex_ne_zero_of_circle hR hw1)) (complex_ne_zero_of_circle hR hw2)) ?_
  rw [orthocenter_sub_toC T, star_add, star_add]
  linear_combination toC (T.points 1 - T.circumcenter) * toC (T.points 2 - T.circumcenter) * hu +
    toC (T.points 0 - T.circumcenter) * toC (T.points 2 - T.circumcenter) * hw1 +
    toC (T.points 0 - T.circumcenter) * toC (T.points 1 - T.circumcenter) * hw2

private lemma orthocenter_toC_mul_star (T : Affine.Triangle ℝ Plane) :
    toC (T.orthocenter - T.circumcenter) * star (toC (T.orthocenter - T.circumcenter)) =
      ((dist T.circumcenter T.orthocenter ^ 2 : ℝ) : ℂ) := by
  rw [toC_mul_star, ← dist_eq_norm, dist_comm T.circumcenter T.orthocenter]; push_cast; ring

end GeneralConicHelpers

section CircumcenterInellipse

private lemma ponceletQ_circumcenter_zero {R : ℝ} (hR : 0 < R) {x y z f₀ : ℂ}
    (hx : x * star x = (R : ℂ) ^ 2) (hy : y * star y = (R : ℂ) ^ 2)
    (hz : z * star z = (R : ℂ) ^ 2) (hf : f₀ ^ 2 = -(x * y + y * z + z * x))
    {c₂ : ℝ} (hc₂ : (c₂ : ℂ) = f₀ * star f₀) :
    ponceletQ ((R ^ 2 - c₂) ^ 2 / (4 * R ^ 2)) R 0 f₀ x y = 0 := by
  have hx0 := complex_ne_zero_of_circle hR hx; have hy0 := complex_ne_zero_of_circle hR hy
  have hz0 := complex_ne_zero_of_circle hR hz
  have hsf_sq : star f₀ ^ 2 = -(R : ℂ) ^ 4 * (x + y + z) / (x * y * z) := by
    have hs := congr_arg star hf; simp only [star_pow, star_neg, star_add, star_mul] at hs
    rw [hs, star_eq_sq_div_of_norm hR hx, star_eq_sq_div_of_norm hR hy,
      star_eq_sq_div_of_norm hR hz]; field_simp [hx0, hy0, hz0]; ring
  have hc2_sq : (c₂ : ℂ) ^ 2 =
      (R : ℂ) ^ 4 * (x + y + z) * (x * y + y * z + z * x) / (x * y * z) := by
    rw [hc₂, mul_pow, hf, hsf_sq]; ring
  have h4β : 4 * (((R ^ 2 - c₂) ^ 2 / (4 * R ^ 2) : ℝ) : ℂ) * (R : ℂ) ^ 2 =
      ((R : ℂ) ^ 2 - (c₂ : ℂ)) ^ 2 := by
    exact_mod_cast show 4 * ((R ^ 2 - c₂) ^ 2 / (4 * R ^ 2)) * R ^ 2 = (R ^ 2 - c₂) ^ 2 by
      field_simp [hR.ne']
  rw [ponceletQ_def, ponceletNF_def]; simp only [star_zero, mul_zero, sub_zero, zero_mul]
  calc 4 * (((R ^ 2 - c₂) ^ 2 / (4 * R ^ 2) : ℝ) : ℂ) * (R : ℂ) ^ 2 * x * y +
        ((R : ℂ) ^ 2 * f₀ + star f₀ * x * y) ^ 2 - ((R : ℂ) ^ 2 * (x + y)) ^ 2
      = ((R : ℂ) ^ 4 + (c₂ : ℂ) ^ 2) * x * y + (R : ℂ) ^ 4 * f₀ ^ 2 +
          star f₀ ^ 2 * x ^ 2 * y ^ 2 - ((R : ℂ) ^ 2 * (x + y)) ^ 2 := by
        rw [h4β, hc₂]; ring
    _ = 0 := by rw [hf, hc2_sq, hsf_sq]; field_simp [hx0, hy0, hz0]; ring

private noncomputable def circumcenterInellipseFocus (T : Affine.Triangle ℝ Plane) : ℂ :=
  let O := T.circumcenter
  Classical.choose (Complex.isSquare (-(toC (T.points 0 - O) * toC (T.points 1 - O) +
    toC (T.points 1 - O) * toC (T.points 2 - O) + toC (T.points 2 - O) * toC (T.points 0 - O))))

private lemma circumcenter_inellipse_params (T : Affine.Triangle ℝ Plane)
    (hob : IsObliqueTriangle T) :
    0 < (T.circumradius ^ 2 - T.circumradius * dist T.circumcenter T.orthocenter) ^ 2 /
        (4 * T.circumradius ^ 2) ∧
      (circumcenterInellipseFocus T) ^ 2 =
        -(toC (T.points 0 - T.circumcenter) * toC (T.points 1 - T.circumcenter) +
          toC (T.points 1 - T.circumcenter) * toC (T.points 2 - T.circumcenter) +
          toC (T.points 2 - T.circumcenter) * toC (T.points 0 - T.circumcenter)) ∧
      (circumcenterInellipseFocus T).re ^ 2 + (circumcenterInellipseFocus T).im ^ 2 =
        T.circumradius * dist T.circumcenter T.orthocenter ∧
      circumcenterInellipseFocus T * star (circumcenterInellipseFocus T) =
        ((T.circumradius * dist T.circumcenter T.orthocenter : ℝ) : ℂ) := by
  have hR := circumradius_pos T
  have hR2_c2 : T.circumradius ^ 2 - T.circumradius * dist T.circumcenter T.orthocenter ≠ 0 :=
    fun h0 ↦ (isObliqueTriangle_iff_not_isRightTriangle T).mp hob <|
      (isRightTriangle_iff_dist_orthocenter T).mpr <| by
        linarith [(mul_eq_zero.mp (by linear_combination h0 :
          T.circumradius * (T.circumradius - dist T.circumcenter T.orthocenter) = 0)).resolve_left
          hR.ne']
  refine ⟨div_pos (sq_pos_of_ne_zero hR2_c2) (by positivity), ?_⟩
  have hu := circle_pt_mul_star T 0; have hw1 := circle_pt_mul_star T 1
  have hw2 := circle_pt_mul_star T 2
  set O := T.circumcenter; set R := T.circumradius
  set u := toC (T.points 0 - O); set w₁ := toC (T.points 1 - O); set w₂ := toC (T.points 2 - O)
  set F_sq := -(u * w₁ + w₁ * w₂ + w₂ * u); set c₂ := R * dist O T.orthocenter
  set f₀ := circumcenterInellipseFocus T
  have hf_sq : f₀ ^ 2 = F_sq := by
    simpa [sq, f₀, circumcenterInellipseFocus, F_sq, u, w₁, w₂, O] using
      (Classical.choose_spec (Complex.isSquare F_sq)).symm
  have hsF : star F_sq = -(R : ℂ) ^ 4 * (u + w₁ + w₂) / (u * w₁ * w₂) := by
    simp only [F_sq, star_neg, star_add, star_mul, star_eq_sq_div_of_norm hR hu,
      star_eq_sq_div_of_norm hR hw1, star_eq_sq_div_of_norm hR hw2]
    field_simp [complex_ne_zero_of_circle hR hu, complex_ne_zero_of_circle hR hw1,
      complex_ne_zero_of_circle hR hw2]; ring
  have hF_norm : F_sq * star F_sq = (c₂ : ℂ) ^ 2 := by
    rw [hsF, ← orthocenter_sub_toC T]
    calc F_sq * (-(R : ℂ) ^ 4 * toC (T.orthocenter - O) / (u * w₁ * w₂))
        = (R : ℂ) ^ 2 * (toC (T.orthocenter - O) * star (toC (T.orthocenter - O))) := by
          rw [star_orthocenter_sub_toC T]; dsimp [F_sq]; ring
      _ = (c₂ : ℂ) ^ 2 := by rw [orthocenter_toC_mul_star T]; dsimp [c₂]; push_cast; ring
  have hfs : f₀ * star f₀ = ((f₀.re ^ 2 + f₀.im ^ 2 : ℝ) : ℂ) := by
    rw [show star f₀ = (starRingEnd ℂ) f₀ from rfl, Complex.mul_conj, Complex.normSq_apply]
    push_cast; ring
  have hmod_sq : (f₀.re ^ 2 + f₀.im ^ 2) ^ 2 = c₂ ^ 2 := Complex.ofReal_inj.mp <| by
    have h1 : (f₀ * star f₀) ^ 2 = ((c₂ ^ 2 : ℝ) : ℂ) := by
      calc (f₀ * star f₀) ^ 2 = f₀ ^ 2 * star (f₀ ^ 2) := by rw [star_pow]; ring
        _ = ((c₂ ^ 2 : ℝ) : ℂ) := by rw [hf_sq, hF_norm]; push_cast; rfl
    rwa [hfs, ← Complex.ofReal_pow] at h1
  have hmod : f₀.re ^ 2 + f₀.im ^ 2 = c₂ := by
    nlinarith [sq_nonneg f₀.re, sq_nonneg f₀.im,
      mul_nonneg hR.le (dist_nonneg (x := O) (y := T.orthocenter))]
  exact ⟨hf_sq, hmod, by rw [hfs, hmod]⟩

private lemma circumcenterInellipse_alpha_pos (T : Affine.Triangle ℝ Plane)
    (hob : IsObliqueTriangle T) :
    let f₀ := circumcenterInellipseFocus T
    0 < (T.circumradius ^ 2 - T.circumradius * dist T.circumcenter T.orthocenter) ^ 2 /
        (4 * T.circumradius ^ 2) + ((pt f₀.re f₀.im) 0 ^ 2 + (pt f₀.re f₀.im) 1 ^ 2) := by
  have hp := circumcenter_inellipse_params T hob; simp only [pt_apply_zero, pt_apply_one]
  linarith [hp.1, sq_nonneg (circumcenterInellipseFocus T).re,
    sq_nonneg (circumcenterInellipseFocus T).im]

/-- Explicit inscribed ellipse of an oblique triangle `T` centered at `T.circumcenter`. -/
noncomputable def circumcenterInellipse (T : Affine.Triangle ℝ Plane)
    (hob : IsObliqueTriangle T) : CentralConic :=
  let f₀ := circumcenterInellipseFocus T
  conicOfCenterFocusBeta T.circumcenter (pt f₀.re f₀.im)
    (circumcenter_inellipse_params T hob).1.ne' (circumcenterInellipse_alpha_pos T hob)

theorem circumcenterInellipse_center (T : Affine.Triangle ℝ Plane) (hob : IsObliqueTriangle T) :
    (circumcenterInellipse T hob).center = T.circumcenter := by
  dsimp [circumcenterInellipse]; exact conicOfCenterFocusBeta_center ..

theorem circumcenterInellipse_isEllipse (T : Affine.Triangle ℝ Plane) (hob : IsObliqueTriangle T) :
    (circumcenterInellipse T hob).IsEllipse := by
  rw [CentralConic.isEllipse_iff]; dsimp [circumcenterInellipse]; rw [conicOfCenterFocusBeta_beta]
  exact (circumcenter_inellipse_params T hob).1

theorem circumcenterInellipse_linearEccentricity (T : Affine.Triangle ℝ Plane)
    (hob : IsObliqueTriangle T) :
    (circumcenterInellipse T hob).linearEccentricity =
      Real.sqrt (T.circumradius * dist T.circumcenter T.orthocenter) := by
  rw [CentralConic.linearEccentricity_def]; dsimp [circumcenterInellipse]
  rw [conicOfCenterFocusBeta_alpha, conicOfCenterFocusBeta_beta]
  simp only [pt_apply_zero, pt_apply_one, add_sub_cancel_left]
  exact congr_arg Real.sqrt (circumcenter_inellipse_params T hob).2.2.1

theorem circumcenterInellipse_semiMajor (T : Affine.Triangle ℝ Plane) (hob : IsObliqueTriangle T) :
    (circumcenterInellipse T hob).semiMajor =
      (T.circumradius + dist T.circumcenter T.orthocenter) / 2 := by
  rw [CentralConic.semiMajor_def]; dsimp [circumcenterInellipse]; rw [conicOfCenterFocusBeta_alpha]
  simp only [pt_apply_zero, pt_apply_one, (circumcenter_inellipse_params T hob).2.2.1]
  have hR := circumradius_pos T
  rw [show (T.circumradius ^ 2 - T.circumradius * dist T.circumcenter T.orthocenter) ^ 2 /
      (4 * T.circumradius ^ 2) + T.circumradius * dist T.circumcenter T.orthocenter =
      ((T.circumradius + dist T.circumcenter T.orthocenter) / 2) ^ 2 by field_simp [hR.ne']; ring,
    Real.sqrt_sq (by linarith [hR, dist_nonneg (x := T.circumcenter) (y := T.orthocenter)])]

theorem circumcenterInellipse_semiMinor (T : Affine.Triangle ℝ Plane) (hob : IsObliqueTriangle T) :
    (circumcenterInellipse T hob).semiMinor =
      |T.circumradius - dist T.circumcenter T.orthocenter| / 2 := by
  rw [CentralConic.semiMinor_def]; dsimp [circumcenterInellipse]; rw [conicOfCenterFocusBeta_beta]
  rw [abs_of_pos (circumcenter_inellipse_params T hob).1]
  have hR := circumradius_pos T
  rw [show (T.circumradius ^ 2 - T.circumradius * dist T.circumcenter T.orthocenter) ^ 2 /
      (4 * T.circumradius ^ 2) = (|T.circumradius - dist T.circumcenter T.orthocenter| / 2) ^ 2 by
      rw [div_pow, sq_abs]; field_simp [hR.ne']; ring,
    Real.sqrt_sq (div_nonneg (abs_nonneg _) (by norm_num))]

theorem circumcenterInellipse_isCircumscribed (T : Affine.Triangle ℝ Plane)
    (hob : IsObliqueTriangle T) :
    IsCircumscribed T (circumcenterInellipse T hob) := by
  set O := T.circumcenter; set R := T.circumradius
  set f₀ := circumcenterInellipseFocus T; set D := circumcenterInellipse T hob
  have hp := circumcenter_inellipse_params T hob; have hR := circumradius_pos T
  have hF : D.IsFocus (O + pt f₀.re f₀.im) := conicOfCenterFocusBeta_isFocus O (pt f₀.re f₀.im)
    hp.1.ne' (circumcenterInellipse_alpha_pos T hob)
  have hβ : D.beta = (R ^ 2 - R * dist O T.orthocenter) ^ 2 / (4 * R ^ 2) :=
    conicOfCenterFocusBeta_beta O (pt f₀.re f₀.im) hp.1.ne' (circumcenterInellipse_alpha_pos T hob)
  have tang {j k l : Fin 3} (hjk : j ≠ k)
      (hf : f₀ ^ 2 = -(toC (T.points j - O) * toC (T.points k - O) +
        toC (T.points k - O) * toC (T.points l - O) +
        toC (T.points l - O) * toC (T.points j - O))) :
      D.IsTangent (line[ℝ, T.points j, T.points k]) := by
    refine (isTangent_line_iff_ponceletQ hF hR (T.dist_circumcenter_eq_circumradius j)
      (T.dist_circumcenter_eq_circumradius k) (vertices_ne T hjk)).mpr ?_
    rw [circumcenterInellipse_center, sub_self, toC_zero, add_sub_cancel_left, ofC_toC]
    exact ⟨hβ ▸ ponceletQ_circumcenter_zero hR (circle_pt_mul_star T j) (circle_pt_mul_star T k)
      (circle_pt_mul_star T l) hf hp.2.2.2.symm, ponceletNF_ne_zero_of_pos (hβ ▸ hp.1) hR f₀ _ _
      (circle_pt_mul_star T j) (circle_pt_mul_star T k)⟩
  rw [isCircumscribed_iff]; intro i
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> simp) with rfl | rfl | rfl
  · exact sideline_zero T ▸ tang (l := 0) (by decide) (by rw [hp.2.1]; dsimp only [O]; ring)
  · exact sideline_one T ▸ tang (l := 1) (by decide) (by rw [hp.2.1]; dsimp only [O]; ring)
  · exact sideline_two T ▸ tang (l := 2) (by decide) hp.2.1

/-- Existence and uniqueness of a central conic circumscribed about an oblique triangle `T` with
center `T.circumcenter`, together with its ellipse property, linear eccentricity, and semi-axes. -/
theorem existsUnique_circumscribed_conic_center_eq {T : Affine.Triangle ℝ Plane}
    (hob : IsObliqueTriangle T) :
    (∃! D : CentralConic, D.center = T.circumcenter ∧ IsCircumscribed T D) ∧
      ∀ D : CentralConic, D.center = T.circumcenter → IsCircumscribed T D →
        D.IsEllipse ∧
        D.linearEccentricity = Real.sqrt (T.circumradius * dist T.circumcenter T.orthocenter) ∧
        D.semiMajor = (T.circumradius + dist T.circumcenter T.orthocenter) / 2 ∧
        D.semiMinor = |T.circumradius - dist T.circumcenter T.orthocenter| / 2 := by
  have hex : ∀ D : CentralConic, D.center = T.circumcenter → IsCircumscribed T D →
      D = circumcenterInellipse T hob := by
    intro D hDc hsub; have hR := circumradius_pos T
    have hT : IsInPonceletFamily T.circumsphere D T :=
      (isInPonceletFamily_iff T.circumsphere D T).mpr ⟨rfl, hsub⟩
    obtain ⟨F, hF⟩ := D.exists_focus
    have hd_orth := poncelet_orthocenter_dist hT hF
    have hce := poncelet_chapple_euler_forward hT hF
    simp only [Affine.Simplex.circumsphere_center, Affine.Simplex.circumsphere_radius]
      at hd_orth hce
    have hu := circle_pt_mul_star T 0; have hw1 := circle_pt_mul_star T 1
    have hw2 := circle_pt_mul_star T 2; have hp_ref := circumcenter_inellipse_params T hob
    set O := T.circumcenter; set R := T.circumradius; set H := T.orthocenter
    set u := toC (T.points 0 - O); set w₁ := toC (T.points 1 - O); set w₂ := toC (T.points 2 - O)
    set f₀ := toC (F - O); set c₂ := R * dist O H
    have hrefl : dist O (Equiv.pointReflection O F) = dist O F := by
      rw [dist_comm O _, Equiv.pointReflection_apply, vsub_eq_sub, vadd_eq_add, dist_eq_norm,
        dist_eq_norm, show O - F + O - O = -(F - O) by abel, show O - F = -(F - O) by abel]
    have hc_dist : dist O F ^ 2 = c₂ := by
      rw [hDc, Equiv.pointReflection_self, hrefl, dist_comm H O] at hd_orth
      exact (show c₂ = dist O F ^ 2 by dsimp [c₂]; field_simp [hR.ne'] at hd_orth; linarith).symm
    rw [hDc, hrefl, mul_assoc 4 D.conicSign, D.conicSign_mul_semiMinor_sq] at hce
    have hβ_eq : D.beta = (R ^ 2 - c₂) ^ 2 / (4 * R ^ 2) := by
      have hsq : (R ^ 2 - c₂) ^ 2 = 4 * D.beta * R ^ 2 := by rw [← hc_dist]; linarith
      rw [eq_div_iff (by positivity : 4 * R ^ 2 ≠ 0)]; linarith
    have hu0 := complex_ne_zero_of_circle hR hu; have hw10 := complex_ne_zero_of_circle hR hw1
    have hw20 := complex_ne_zero_of_circle hR hw2
    have hd (i : Fin 3) : dist (T.points i) O = R := T.dist_circumcenter_eq_circumradius i
    rw [isCircumscribed_iff] at hsub
    have hQ01 : ponceletQ D.beta R 0 f₀ u w₁ = 0 := by
      have h := (isTangent_line_iff_ponceletQ hF hR (hd 0) (hd 1) (vertices_ne T (by decide))).mp
        (sideline_two T ▸ hsub 2); rw [hDc, sub_self, toC_zero] at h; exact h.1
    have hQ02 : ponceletQ D.beta R 0 f₀ u w₂ = 0 := by
      have h := (isTangent_line_iff_ponceletQ hF hR (hd 2) (hd 0) (vertices_ne T (by decide))).mp
        (sideline_one T ▸ hsub 1); rw [hDc, sub_self, toC_zero, ponceletQ_symm] at h; exact h.1
    rw [ponceletQ_eq_quadratic] at hQ01 hQ02
    have hsum : ponceletA R 0 f₀ u * (w₁ + w₂) + ponceletB D.beta R 0 f₀ u = 0 :=
      (mul_eq_zero.mp (by linear_combination hQ01 - hQ02 :
        (w₁ - w₂) * (ponceletA R 0 f₀ u * (w₁ + w₂) + ponceletB D.beta R 0 f₀ u) = 0)).resolve_left
        fun h0 ↦ vertices_ne T (by decide) (sub_left_inj.mp (toC_inj (sub_eq_zero.mp h0)))
    have hfs : f₀ * star f₀ = (c₂ : ℂ) := by
      rw [toC_mul_star, ← dist_eq_norm, dist_comm F O]; exact_mod_cast hc_dist
    have hB_eq : ponceletB D.beta R 0 f₀ u = u * ((c₂ : ℂ) ^ 2 - (R : ℂ) ^ 4) := by
      rw [ponceletB_def, star_zero, hβ_eq, hfs]
      push_cast; field_simp [Complex.ofReal_ne_zero.mpr hR.ne']; ring
    set h := toC (H - O)
    have hstar_h : star h = (R : ℂ) ^ 2 * (u * w₁ + w₁ * w₂ + w₂ * u) / (u * w₁ * w₂) :=
      star_orthocenter_sub_toC T
    have hw12_eq : w₁ + w₂ = h - u := by
      have hh := orthocenter_sub_toC T; change h = u + w₁ + w₂ at hh; linear_combination -hh
    have hc2_sq : (c₂ : ℂ) ^ 2 = (R : ℂ) ^ 4 * h * (w₁ * w₂ + u * (h - u)) / (u * w₁ * w₂) := by
      have hsh1 : star h = (R : ℂ) ^ 2 * (w₁ * w₂ + u * (h - u)) / (u * w₁ * w₂) := by
        rw [hstar_h, ← hw12_eq]; ring_nf
      calc (c₂ : ℂ) ^ 2 = (R : ℂ) ^ 2 * (h * star h) := by
            rw [orthocenter_toC_mul_star T]; dsimp [c₂]; push_cast; ring
        _ = _ := by rw [hsh1]; ring
    have hcomb : u ^ 2 * (h - u) * (star f₀ ^ 2 * u * w₁ * w₂ + (R : ℂ) ^ 4 * h) = 0 := by
      rw [ponceletA_def, star_zero, add_zero, sub_zero, hB_eq, hw12_eq] at hsum
      have hid : (((-(R : ℂ) ^ 2 + star f₀ * u) * ((R : ℂ) ^ 2 + star f₀ * u)) * (h - u) +
          u * ((c₂ : ℂ) ^ 2 - (R : ℂ) ^ 4)) * (u * w₁ * w₂) =
          u ^ 2 * (h - u) * (star f₀ ^ 2 * u * w₁ * w₂ + (R : ℂ) ^ 4 * h) := by
        rw [hc2_sq]; field_simp [hu0, hw10, hw20]; ring
      rw [← hid, hsum, zero_mul]
    have hhu_ne : h - u ≠ 0 := fun h0 ↦ orthocenter_ne_vertex_of_oblique hob 0 <| by
      have hc0 : toC (H - T.points 0) = 0 := by
        rw [show H - T.points 0 = (H - O) - (T.points 0 - O) by abel, toC_sub]; exact h0
      exact sub_eq_zero.mp (toC_inj (hc0.trans toC_zero.symm))
    have hstar_f : star f₀ ^ 2 * u * w₁ * w₂ = -(R : ℂ) ^ 4 * h := by
      linear_combination
        (mul_eq_zero.mp hcomb).resolve_left (mul_ne_zero (pow_ne_zero 2 hu0) hhu_ne)
    have hf0_sq : f₀ ^ 2 = -(u * w₁ + w₁ * w₂ + w₂ * u) := by
      have hs := congr_arg star hstar_f
      have hRstar : star (R : ℂ) = (R : ℂ) := by rw [Complex.star_def, Complex.conj_ofReal]
      simp only [star_mul, star_pow, star_neg, star_star, hRstar] at hs
      rw [star_eq_sq_div_of_norm hR hu, star_eq_sq_div_of_norm hR hw1,
        star_eq_sq_div_of_norm hR hw2, hstar_h] at hs
      have hmul := congr_arg (· * (u * w₁ * w₂)) hs; field_simp [hu0, hw10, hw20] at hmul
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp (show (R : ℂ) ^ 6 *
        (f₀ ^ 2 + (u * w₁ + w₁ * w₂ + w₂ * u)) = 0 by linear_combination hmul)).resolve_left
        (pow_ne_zero 6 (Complex.ofReal_ne_zero.mpr hR.ne')))
    let f_ref := circumcenterInellipseFocus T
    have hsq_eq : f₀ ^ 2 = f_ref ^ 2 := hf0_sq.trans hp_ref.2.1.symm
    have hre_eq : (F 0 - O 0) ^ 2 - (F 1 - O 1) ^ 2 = f_ref.re ^ 2 - f_ref.im ^ 2 := by
      simpa only [f₀, sq, Complex.mul_re, toC_re, toC_im, PiLp.sub_apply] using
        congr_arg Complex.re hsq_eq
    have him_eq : 2 * (F 0 - O 0) * (F 1 - O 1) = 2 * f_ref.re * f_ref.im := by
      have h := congr_arg Complex.im hsq_eq
      simp only [f₀, sq, Complex.mul_im, toC_re, toC_im, PiLp.sub_apply] at h; linarith
    have hf_sum : (F 0 - O 0) ^ 2 + (F 1 - O 1) ^ 2 = f_ref.re ^ 2 + f_ref.im ^ 2 := by
      rw [← dist_sq_plane_eq, dist_comm F O, hc_dist]; exact hp_ref.2.2.1.symm
    apply centralConic_eq_of_center_invQuadForm
      (hDc.trans (circumcenterInellipse_center T hob).symm)
    rw [D.invQuadForm_eq_of_focus hF, hDc, hβ_eq]; dsimp [circumcenterInellipse]
    rw [conicOfCenterFocusBeta_invQuadForm]; simp only [focusMatrix, pt_apply_zero, pt_apply_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> linarith [hre_eq, him_eq, hf_sum]
  refine ⟨⟨circumcenterInellipse T hob,
    ⟨circumcenterInellipse_center T hob, circumcenterInellipse_isCircumscribed T hob⟩,
    fun D ⟨hc, hsub⟩ ↦ hex D hc hsub⟩, fun D hDc hsub ↦ ?_⟩
  rw [hex D hDc hsub]
  exact ⟨circumcenterInellipse_isEllipse T hob, circumcenterInellipse_linearEccentricity T hob,
    circumcenterInellipse_semiMajor T hob, circumcenterInellipse_semiMinor T hob⟩

end CircumcenterInellipse

section CircumcenterOrthocenterConic

private lemma ponceletQ_foci_OH_zero {R : ℝ} (hR : 0 < R) {x y z : ℂ}
    (hx : x * star x = (R : ℂ) ^ 2) (hy : y * star y = (R : ℂ) ^ 2)
    (hz : z * star z = (R : ℂ) ^ 2) :
    let h := x + y + z; let m := h / 2; let βc : ℂ := ((R : ℂ) ^ 2 - h * star h) / 4
    ponceletNF (0 : ℝ) R (-m) x y + 4 * βc * (R : ℂ) ^ 2 * x * y -
      ((R : ℂ) ^ 2 * (x + y) - (R : ℂ) ^ 2 * m - star m * x * y) ^ 2 = 0 := by
  intro h m βc
  have hsh : star h = (R : ℂ) ^ 2 * (x * y + y * z + z * x) / (x * y * z) := by
    change star (x + y + z) = _
    rw [star_add, star_add, star_eq_sq_div_of_norm hR hx, star_eq_sq_div_of_norm hR hy,
      star_eq_sq_div_of_norm hR hz]
    field_simp [complex_ne_zero_of_circle hR hx, complex_ne_zero_of_circle hR hy,
      complex_ne_zero_of_circle hR hz]; ring
  rw [ponceletNF_def, show star (-m) = -star h / 2 by
      change star (-(h / 2)) = _; rw [star_neg, star_div₀, star_ofNat, neg_div],
    show star m = star h / 2 by change star (h / 2) = _; rw [star_div₀, star_ofNat],
    show βc = ((R : ℂ) ^ 2 - h * star h) / 4 from rfl, hsh]
  dsimp [m]; simp only [mul_zero, zero_mul, zero_add]
  field_simp [complex_ne_zero_of_circle hR hx, complex_ne_zero_of_circle hR hy,
    complex_ne_zero_of_circle hR hz]; ring

private lemma circumcenter_orthocenter_conic_params (T : Affine.Triangle ℝ Plane)
    (hob : IsObliqueTriangle T) :
    let O := T.circumcenter; let R := T.circumradius; let N := ninePointCenter T
    let β := (R ^ 2 - dist O T.orthocenter ^ 2) / 4
    β ≠ 0 ∧ 0 < β + ((O 0 - N 0) ^ 2 + (O 1 - N 1) ^ 2) := by
  intro O R N β; have hR := circumradius_pos T
  have hβ_ne : β ≠ 0 := fun h0 ↦ (isObliqueTriangle_iff_not_isRightTriangle T).mp hob <|
    (isRightTriangle_iff_dist_orthocenter T).mpr <| by
      have hsq : dist O T.orthocenter ^ 2 = R ^ 2 := by dsimp [β] at h0; linarith
      nlinarith [dist_nonneg (x := O) (y := T.orthocenter), hR]
  have hON : (O 0 - N 0) ^ 2 + (O 1 - N 1) ^ 2 = dist O T.orthocenter ^ 2 / 4 := by
    rw [show N = midpoint ℝ O T.orthocenter from ninePointCenter_def T, midpoint_eq_smul_add,
      dist_sq_plane_eq]; simp [invOf_eq_inv]; ring
  refine ⟨hβ_ne, ?_⟩
  rw [hON, show β + dist O T.orthocenter ^ 2 / 4 = R ^ 2 / 4 by dsimp [β]; ring]; positivity

/-- Explicit central conic with foci at `T.circumcenter` and `T.orthocenter` (and center at
`ninePointCenter T`) for an oblique triangle `T`. -/
noncomputable def circumcenterOrthocenterConic (T : Affine.Triangle ℝ Plane)
    (hob : IsObliqueTriangle T) : CentralConic :=
  let O := T.circumcenter; let N := ninePointCenter T
  let hp := circumcenter_orthocenter_conic_params T hob
  conicOfCenterFocusBeta N (O - N) hp.1 (by simpa only [PiLp.sub_apply] using hp.2)

theorem circumcenterOrthocenterConic_center (T : Affine.Triangle ℝ Plane)
    (hob : IsObliqueTriangle T) :
    (circumcenterOrthocenterConic T hob).center = ninePointCenter T := by
  dsimp [circumcenterOrthocenterConic]; exact conicOfCenterFocusBeta_center ..

theorem circumcenterOrthocenterConic_isFocus_circumcenter (T : Affine.Triangle ℝ Plane)
    (hob : IsObliqueTriangle T) :
    (circumcenterOrthocenterConic T hob).IsFocus T.circumcenter := by
  have hp := circumcenter_orthocenter_conic_params T hob
  have h := conicOfCenterFocusBeta_isFocus (ninePointCenter T)
    (T.circumcenter - ninePointCenter T) hp.1 (by simpa only [PiLp.sub_apply] using hp.2)
  have hpt : ninePointCenter T + (T.circumcenter - ninePointCenter T) = T.circumcenter := by abel
  simpa only [circumcenterOrthocenterConic, hpt] using h

theorem circumcenterOrthocenterConic_isFocus_orthocenter (T : Affine.Triangle ℝ Plane)
    (hob : IsObliqueTriangle T) :
    (circumcenterOrthocenterConic T hob).IsFocus T.orthocenter := by
  have hrefl : Equiv.pointReflection (circumcenterOrthocenterConic T hob).center T.circumcenter =
      T.orthocenter := by
    rw [circumcenterOrthocenterConic_center, ninePointCenter_def, Equiv.pointReflection_apply,
      midpoint_eq_smul_add]
    ext i; simp [vsub_eq_sub, vadd_eq_add, invOf_eq_inv]; ring
  exact hrefl ▸ CentralConic.isFocus_pointReflection_center
    (circumcenterOrthocenterConic_isFocus_circumcenter T hob)

theorem circumcenterOrthocenterConic_beta (T : Affine.Triangle ℝ Plane)
    (hob : IsObliqueTriangle T) :
    (circumcenterOrthocenterConic T hob).beta =
      (T.circumradius ^ 2 - dist T.circumcenter T.orthocenter ^ 2) / 4 := by
  dsimp [circumcenterOrthocenterConic]; exact conicOfCenterFocusBeta_beta _ _ _ _

theorem circumcenterOrthocenterConic_isEllipse_iff (T : Affine.Triangle ℝ Plane)
    (hob : IsObliqueTriangle T) :
    (circumcenterOrthocenterConic T hob).IsEllipse ↔ IsAcuteTriangle T := by
  rw [CentralConic.isEllipse_iff, circumcenterOrthocenterConic_beta,
    isAcuteTriangle_iff_dist_orthocenter]
  have hR := circumradius_pos T; have hd := dist_nonneg (x := T.circumcenter) (y := T.orthocenter)
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

theorem circumcenterOrthocenterConic_isHyperbola_iff (T : Affine.Triangle ℝ Plane)
    (hob : IsObliqueTriangle T) :
    (circumcenterOrthocenterConic T hob).IsHyperbola ↔ IsObtuseTriangle T := by
  rw [CentralConic.isHyperbola_iff, circumcenterOrthocenterConic_beta,
    isObtuseTriangle_iff_dist_orthocenter]
  have hR := circumradius_pos T; have hd := dist_nonneg (x := T.circumcenter) (y := T.orthocenter)
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

private lemma circumcenterOrthocenterConic_ponceletQ_zero (T : Affine.Triangle ℝ Plane)
    (hob : IsObliqueTriangle T) :
    let D := circumcenterOrthocenterConic T hob; let O := T.circumcenter; let R := T.circumradius
    let u := toC (T.points 0 - O); let w₁ := toC (T.points 1 - O); let w₂ := toC (T.points 2 - O)
    let m := toC (D.center - O); let f₀ := toC (O - D.center)
    ponceletQ D.beta R m f₀ u w₁ = 0 ∧
      ponceletQ D.beta R m f₀ w₁ w₂ = 0 ∧ ponceletQ D.beta R m f₀ w₂ u = 0 := by
  have hu := circle_pt_mul_star T 0; have hw1 := circle_pt_mul_star T 1
  have hw2 := circle_pt_mul_star T 2
  set D := circumcenterOrthocenterConic T hob; set O := T.circumcenter; set R := T.circumradius
  set u := toC (T.points 0 - O); set w₁ := toC (T.points 1 - O); set w₂ := toC (T.points 2 - O)
  set m := toC (D.center - O); set f₀ := toC (O - D.center); have hR := circumradius_pos T
  have hm_eq : m = (u + w₁ + w₂) / 2 := by
    have hNO : D.center - O = (1 / 2 : ℝ) • (T.orthocenter - O) := by
      rw [circumcenterOrthocenterConic_center, ninePointCenter_def, midpoint_eq_smul_add]
      ext i; simp [invOf_eq_inv]; ring
    dsimp [m]; rw [hNO, toC_smul, orthocenter_sub_circumcenter_eq T, toC_add, toC_add]
    push_cast; ring
  have hf_eq : f₀ = -m := by dsimp [f₀, m]; rw [← toC_neg, neg_sub]
  have hβ_c : (D.beta : ℂ) = ((R : ℂ) ^ 2 - (u + w₁ + w₂) * star (u + w₁ + w₂)) / 4 := by
    rw [circumcenterOrthocenterConic_beta, ← orthocenter_sub_toC T, orthocenter_toC_mul_star T]
    push_cast; ring
  have eval_pair (x y z : ℂ) (hx : x * star x = (R : ℂ) ^ 2) (hy : y * star y = (R : ℂ) ^ 2)
      (hz : z * star z = (R : ℂ) ^ 2) (hxyz : x + y + z = u + w₁ + w₂) :
      ponceletQ D.beta R m f₀ x y = 0 := by
    have h0 := ponceletQ_foci_OH_zero hR hx hy hz; dsimp only at h0
    rw [hxyz, ← hm_eq, ← hf_eq, ← hβ_c, ponceletNF_def] at h0
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_add] at h0
    rw [ponceletQ_def, ponceletNF_def]; linear_combination h0
  exact ⟨eval_pair u w₁ w₂ hu hw1 hw2 rfl, eval_pair w₁ w₂ u hw1 hw2 hu (by ring),
    eval_pair w₂ u w₁ hw2 hu hw1 (by ring)⟩

private lemma circumcenterOrthocenterConic_tang {T : Affine.Triangle ℝ Plane}
    (hob : IsObliqueTriangle T) (i : Fin 3)
    (hNF : ∀ {j k : Fin 3}, j ≠ k → sideline T i = line[ℝ, T.points j, T.points k] →
      ponceletQ (circumcenterOrthocenterConic T hob).beta T.circumradius
        (toC ((circumcenterOrthocenterConic T hob).center - T.circumcenter))
        (toC (T.circumcenter - (circumcenterOrthocenterConic T hob).center))
        (toC (T.points j - T.circumcenter)) (toC (T.points k - T.circumcenter)) = 0 →
      ponceletNF (circumcenterOrthocenterConic T hob).beta T.circumradius
        (toC (T.circumcenter - (circumcenterOrthocenterConic T hob).center))
        (toC (T.points j - T.circumcenter)) (toC (T.points k - T.circumcenter)) ≠ 0) :
    (circumcenterOrthocenterConic T hob).IsTangent (sideline T i) := by
  let D := circumcenterOrthocenterConic T hob; let O := T.circumcenter; let R := T.circumradius
  have hR := circumradius_pos T; have hF := circumcenterOrthocenterConic_isFocus_circumcenter T hob
  obtain ⟨hQ01, hQ12, hQ20⟩ := circumcenterOrthocenterConic_ponceletQ_zero T hob
  have go {j k : Fin 3} (hjk : j ≠ k) (hs : sideline T i = line[ℝ, T.points j, T.points k])
      (hQ : ponceletQ D.beta R (toC (D.center - O)) (toC (O - D.center))
        (toC (T.points j - O)) (toC (T.points k - O)) = 0) :
      D.IsTangent (sideline T i) :=
    hs ▸ (isTangent_line_iff_ponceletQ hF hR (T.dist_circumcenter_eq_circumradius j)
      (T.dist_circumcenter_eq_circumradius k) (vertices_ne T hjk)).mpr ⟨hQ, hNF hjk hs hQ⟩
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> simp) with rfl | rfl | rfl
  · exact go (by decide) (sideline_zero T) hQ12
  · exact go (by decide) (sideline_one T) hQ20
  · exact go (by decide) (sideline_two T) hQ01

theorem circumcenterOrthocenterConic_isCircumscribed {T : Affine.Triangle ℝ Plane}
    (hob : IsObliqueTriangle T) (hN : ∀ i : Fin 3, ninePointCenter T ∉ sideline T i) :
    IsCircumscribed T (circumcenterOrthocenterConic T hob) := by
  rw [isCircumscribed_iff]; intro i
  refine circumcenterOrthocenterConic_tang hob i fun {j k} hjk hs hQ hnf ↦ ?_
  rw [ponceletQ_def, hnf, zero_sub, neg_eq_zero, sq_eq_zero_iff] at hQ
  exact ponceletL_ne_zero_of_not_mem_line (circumradius_pos T)
    (T.dist_circumcenter_eq_circumradius j) (T.dist_circumcenter_eq_circumradius k)
    (vertices_ne T hjk) (by simpa [circumcenterOrthocenterConic_center, ← hs] using hN i) hQ

/-- For every acute triangle `T`, `ninePointCenter T` lies strictly off all three sidelines. -/
theorem ninePointCenter_not_mem_sideline_of_isAcute {T : Affine.Triangle ℝ Plane}
    (hacute : IsAcuteTriangle T) (i : Fin 3) :
    ninePointCenter T ∉ sideline T i := by
  let hob := hacute.isOblique
  have hβ : 0 < (circumcenterOrthocenterConic T hob).beta :=
    (CentralConic.isEllipse_iff _).mp
      ((circumcenterOrthocenterConic_isEllipse_iff T hob).mpr hacute)
  exact circumcenterOrthocenterConic_center T hob ▸
    center_not_mem_of_isTangent (circumcenterOrthocenterConic_tang hob i fun {j k} _ _ _ ↦
      ponceletNF_ne_zero_of_pos hβ (circumradius_pos T) _ _ _
        (circle_pt_mul_star T j) (circle_pt_mul_star T k))

private lemma center_eq_ninePointCenter_of_focus_circumcenter {T : Affine.Triangle ℝ Plane}
    {D : CentralConic} (hO : D.IsFocus T.circumcenter) (hsub : IsCircumscribed T D) :
    D.center = ninePointCenter T := by
  have hrefl : Equiv.pointReflection D.center T.circumcenter = T.orthocenter :=
    (poncelet_orthocenter_eq_other_focus
      ((isInPonceletFamily_iff T.circumsphere D T).mpr ⟨rfl, hsub⟩) hO rfl).symm
  rw [Equiv.pointReflection_apply, vsub_eq_sub, vadd_eq_add] at hrefl
  rw [ninePointCenter_def, midpoint_eq_smul_add]
  ext i; have hi := congr_arg (fun p : Plane ↦ p i) hrefl
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, invOf_eq_inv] at hi ⊢
  linarith

private lemma unique_circumscribed_conic_foci_eq {T : Affine.Triangle ℝ Plane}
    (hob : IsObliqueTriangle T) {D : CentralConic} (hO : D.IsFocus T.circumcenter)
    (hsub : IsCircumscribed T D) : D = circumcenterOrthocenterConic T hob := by
  have hR := circumradius_pos T
  have hT : IsInPonceletFamily T.circumsphere D T :=
    (isInPonceletFamily_iff T.circumsphere D T).mpr ⟨rfl, hsub⟩
  have hDc := center_eq_ninePointCenter_of_focus_circumcenter hO hsub
  have hrefl : Equiv.pointReflection D.center T.circumcenter = T.orthocenter :=
    (poncelet_orthocenter_eq_other_focus hT hO rfl).symm
  have hce := poncelet_chapple_euler_forward hT hO
  simp only [Affine.Simplex.circumsphere_center, Affine.Simplex.circumsphere_radius] at hce hrefl
  rw [dist_self, zero_pow (by norm_num), sub_zero, hrefl, mul_assoc 4 D.conicSign,
    D.conicSign_mul_semiMinor_sq] at hce
  have hβ_eq : D.beta = (T.circumradius ^ 2 - dist T.circumcenter T.orthocenter ^ 2) / 4 := by
    have hce' : T.circumradius ^ 2 - dist T.circumcenter T.orthocenter ^ 2 = 4 * D.beta :=
      mul_left_cancel₀ (pow_ne_zero 2 hR.ne') (by linear_combination hce)
    linarith
  apply centralConic_eq_of_center_invQuadForm
    (hDc.trans (circumcenterOrthocenterConic_center T hob).symm)
  rw [D.invQuadForm_eq_of_focus hO, hDc, hβ_eq]
  dsimp [circumcenterOrthocenterConic]; rw [conicOfCenterFocusBeta_invQuadForm]
  simp only [focusMatrix, PiLp.sub_apply]

/-- Repaired existence and uniqueness of a central conic circumscribed about an oblique triangle
`T` with foci `T.circumcenter` and `T.orthocenter`, under the necessary hypothesis that
`ninePointCenter T` avoids all three sidelines. -/
theorem existsUnique_circumscribed_conic_foci_eq {T : Affine.Triangle ℝ Plane}
    (hob : IsObliqueTriangle T) (hN : ∀ i : Fin 3, ninePointCenter T ∉ sideline T i) :
    (∃! D : CentralConic,
      D.IsFocus T.circumcenter ∧ D.IsFocus T.orthocenter ∧ IsCircumscribed T D) ∧
    ∀ D : CentralConic,
      D.IsFocus T.circumcenter → D.IsFocus T.orthocenter → IsCircumscribed T D →
        (D.IsEllipse ↔ IsAcuteTriangle T) ∧ (D.IsHyperbola ↔ IsObtuseTriangle T) := by
  refine ⟨⟨circumcenterOrthocenterConic T hob,
    ⟨circumcenterOrthocenterConic_isFocus_circumcenter T hob,
      circumcenterOrthocenterConic_isFocus_orthocenter T hob,
      circumcenterOrthocenterConic_isCircumscribed hob hN⟩,
    fun D ⟨hO, _, hsub⟩ ↦ unique_circumscribed_conic_foci_eq hob hO hsub⟩, fun D hO _ hsub ↦ ?_⟩
  rw [unique_circumscribed_conic_foci_eq hob hO hsub]
  exact ⟨circumcenterOrthocenterConic_isEllipse_iff T hob,
    circumcenterOrthocenterConic_isHyperbola_iff T hob⟩

/-- Unconditional existence and uniqueness of an inscribed ellipse with foci `T.circumcenter` and
`T.orthocenter` for every acute triangle `T`. -/
theorem existsUnique_acute_circumscribed_conic_foci_eq {T : Affine.Triangle ℝ Plane}
    (hacute : IsAcuteTriangle T) :
    (∃! D : CentralConic,
      D.IsFocus T.circumcenter ∧ D.IsFocus T.orthocenter ∧ IsCircumscribed T D) ∧
    ∀ D : CentralConic,
      D.IsFocus T.circumcenter → D.IsFocus T.orthocenter → IsCircumscribed T D → D.IsEllipse := by
  obtain ⟨hu, hp⟩ := existsUnique_circumscribed_conic_foci_eq hacute.isOblique
    (ninePointCenter_not_mem_sideline_of_isAcute hacute)
  exact ⟨hu, fun D hO hH hsub ↦ (hp D hO hH hsub).1.mpr hacute⟩

/-- Whenever `ninePointCenter T` lies on some sideline of `T`, no central conic with foci
`T.circumcenter` and `T.orthocenter` can be circumscribed about `T`. -/
theorem not_exists_circumscribed_conic_foci_eq_of_ninePointCenter_mem_sideline
    {T : Affine.Triangle ℝ Plane} {i : Fin 3} (hmem : ninePointCenter T ∈ sideline T i) :
    ¬ ∃ D : CentralConic,
      D.IsFocus T.circumcenter ∧ D.IsFocus T.orthocenter ∧ IsCircumscribed T D := by
  rintro ⟨D, hO, _, hsub⟩
  have hDc := center_eq_ninePointCenter_of_focus_circumcenter hO hsub
  rw [isCircumscribed_iff] at hsub; exact center_not_mem_of_isTangent (hsub i) (hDc ▸ hmem)

/-- Concrete rational oblique (obtuse) triangle `(3/5, 4/5), (-3/5, 4/5), (1, 0)` whose
nine-point center `(1/2, 4/5)` lies on sideline `AB`, refuting the unguarded claim for arbitrary
oblique triangles. -/
theorem exists_oblique_triangle_no_circumscribed_conic_foci_eq :
    ∃ T : Affine.Triangle ℝ Plane, IsObliqueTriangle T ∧
      ¬ ∃ D : CentralConic,
        D.IsFocus T.circumcenter ∧ D.IsFocus T.orthocenter ∧ IsCircumscribed T D := by
  let p₀ := pt (3 / 5) (4 / 5); let p₁ := pt (-3 / 5) (4 / 5); let p₂ := pt 1 0
  let T := unitCircleTriangle 0 p₀ p₁ p₂ (by simp [p₀]; norm_num) (by simp [p₁]; norm_num)
    (by simp [p₂]) (fun h ↦ by have := congr_arg (· 0) h; simp [p₀, p₁] at this; norm_num at this)
    (fun h ↦ by have := congr_arg (· 0) h; simp [p₀, p₂] at this; norm_num at this)
    (fun h ↦ by have := congr_arg (· 0) h; simp [p₁, p₂] at this; norm_num at this)
  obtain ⟨hO, hR⟩ := unitCircleTriangle_circumsphere 0 p₀ p₁ p₂ _ _ _ _ _ _
  have hH : T.orthocenter = pt 1 (8 / 5) := by
    have hs := orthocenter_sub_circumcenter_eq T; rw [hO] at hs
    ext i; have hi := congr_arg (fun p : Plane ↦ p i) hs
    change T.orthocenter i - 0 = (T.points 0 i - 0) + (T.points 1 i - 0) + (T.points 2 i - 0) at hi
    fin_cases i <;> simp [T, unitCircleTriangle, p₀, p₁, p₂] at hi ⊢ <;> linarith
  have hob : IsObliqueTriangle T := by
    rw [isObliqueTriangle_iff_not_isRightTriangle, isRightTriangle_iff_dist_orthocenter, hO, hH, hR]
    intro heq; have hsq := congr_arg (· ^ 2) heq; rw [dist_sq_plane_eq] at hsq
    simp only [PiLp.zero_apply, pt_apply_zero, pt_apply_one] at hsq; norm_num at hsq
  have hN : ninePointCenter T ∈ sideline T 2 := by
    rw [sideline_two, mem_affineSpan_pair_iff_exists_lineMap_eq]; refine ⟨1 / 12, ?_⟩
    rw [AffineMap.lineMap_apply_module, ninePointCenter_def, midpoint_eq_smul_add, hO, hH]
    ext i; fin_cases i <;>
      simp [T, unitCircleTriangle, p₀, p₁, smul_eq_mul, invOf_eq_inv] <;> norm_num
  exact ⟨T, hob, not_exists_circumscribed_conic_foci_eq_of_ninePointCenter_mem_sideline hN⟩

end CircumcenterOrthocenterConic

section SteinerEllipses

private lemma steiner_det_ne_zero (T : Affine.Triangle ℝ Plane) :
    (T.points 1 0 - T.points 0 0) * (T.points 2 1 - T.points 0 1) -
      (T.points 1 1 - T.points 0 1) * (T.points 2 0 - T.points 0 0) ≠ 0 := by
  have hcol :=
    not_collinear_triple T (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
  rwa [← affineToProj_det_eq_zero_iff_collinear, det_affineToProj] at hcol

private lemma centroid_coords (T : Affine.Triangle ℝ Plane) :
    T.centroid 0 = (T.points 0 0 + T.points 1 0 + T.points 2 0) / 3 ∧
      T.centroid 1 = (T.points 0 1 + T.points 1 1 + T.points 2 1) / 3 := by
  have hG := centroid_eq_add_div_three T
  have h0 := congr_arg (· 0) hG; have h1 := congr_arg (· 1) hG
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul] at h0 h1
  exact ⟨by linarith, by linarith⟩

/-- Explicit $2 \times 2$ linear matrix $M$ mapping
$(T.\mathrm{points}\; i - T.\mathrm{points}\; 0)$ to $(0,0)$, $(1,0)$, and $(1/2, \sqrt{3}/2)$. -/
noncomputable def steinerMatrix (T : Affine.Triangle ℝ Plane) : Matrix (Fin 2) (Fin 2) ℝ :=
  let A := T.points 0; let B := T.points 1; let C := T.points 2; let G := T.centroid
  let D := (B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0)
  Matrix.of
    ![![-(3 / 2) * (G 1 - C 1) / D, (3 / 2) * (G 0 - C 0) / D],
      ![(Real.sqrt 3 / 2) * (A 1 - B 1) / D, -(Real.sqrt 3 / 2) * (A 0 - B 0) / D]]

/-- Explicit inverse $M^{-1}$ of `steinerMatrix T`. -/
noncomputable def steinerMatrixInv (T : Affine.Triangle ℝ Plane) : Matrix (Fin 2) (Fin 2) ℝ :=
  let A := T.points 0; let B := T.points 1; let C := T.points 2; let G := T.centroid
  Matrix.of
    ![![-A 0 + B 0, -Real.sqrt 3 * (G 0 - C 0)],
      ![-A 1 + B 1, -Real.sqrt 3 * (G 1 - C 1)]]

theorem steinerMatrix_mul_inv (T : Affine.Triangle ℝ Plane) :
    steinerMatrix T * steinerMatrixInv T = 1 := by
  have hD := steiner_det_ne_zero T; obtain ⟨hG0, hG1⟩ := centroid_coords T
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ext i j
  rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 by fin_cases j <;> simp) with rfl | rfl <;>
    simp only [steinerMatrix, steinerMatrixInv, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), hG0, hG1]
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_one_iff_eq hD]; ring
  · ring
  · ring
  · field_simp [hD]; ring_nf; rw [hsq]; ring

theorem steinerMatrixInv_mul (T : Affine.Triangle ℝ Plane) :
    steinerMatrixInv T * steinerMatrix T = 1 :=
  mul_eq_one_comm.mpr (steinerMatrix_mul_inv T)

theorem steinerMatrix_det_ne_zero (T : Affine.Triangle ℝ Plane) :
    (steinerMatrix T).det ≠ 0 := fun h0 ↦ by
  have hdet := congr_arg Matrix.det (steinerMatrix_mul_inv T)
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at hdet; norm_num at hdet

theorem steinerMatrixInv_det_ne_zero (T : Affine.Triangle ℝ Plane) :
    (steinerMatrixInv T).det ≠ 0 := fun h0 ↦ by
  have hdet := congr_arg Matrix.det (steinerMatrix_mul_inv T)
  rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at hdet; norm_num at hdet

private noncomputable def affineEquivOfMatrix (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : M.det ≠ 0)
    (A₀ : Plane) : Plane ≃ᵃ[ℝ] Plane :=
  let uM : IsUnit M.det := isUnit_iff_ne_zero.mpr hM
  let L : Plane ≃ₗ[ℝ] Plane :=
    { toFun := fun v ↦ WithLp.toLp 2 (M.mulVec (WithLp.ofLp v))
      invFun := fun v ↦ WithLp.toLp 2 (M⁻¹.mulVec (WithLp.ofLp v))
      left_inv := fun v ↦ by
        dsimp; rw [WithLp.ofLp_toLp, mulVec_mulVec, nonsing_inv_mul _ uM, one_mulVec,
          WithLp.toLp_ofLp]
      right_inv := fun v ↦ by
        dsimp; rw [WithLp.ofLp_toLp, mulVec_mulVec, mul_nonsing_inv _ uM, one_mulVec,
          WithLp.toLp_ofLp]
      map_add' := fun u v ↦ by rw [WithLp.ofLp_add, mulVec_add, WithLp.toLp_add]
      map_smul' := fun r u ↦ by rw [WithLp.ofLp_smul, mulVec_smul, WithLp.toLp_smul]; rfl }
  { toFun := fun p ↦ L (p - A₀), invFun := fun q ↦ A₀ + L.symm q
    left_inv := fun p ↦ by dsimp; rw [L.symm_apply_apply]; abel
    right_inv := fun q ↦ by dsimp; rw [add_sub_cancel_left, L.apply_symm_apply]
    linear := L, map_vadd' := fun p v ↦ by dsimp; rw [add_sub_assoc, map_add] }

private noncomputable def steinerToEquilateral (T : Affine.Triangle ℝ Plane) :
    Plane ≃ᵃ[ℝ] Plane :=
  affineEquivOfMatrix (steinerMatrix T) (steinerMatrix_det_ne_zero T) (T.points 0)

private noncomputable def equilateralRef : Affine.Triangle ℝ Plane :=
  ⟨![pt 0 0, pt 1 0, pt (1 / 2) (Real.sqrt 3 / 2)], by
    rw [affineIndependent_iff_not_collinear_set, ← affineToProj_det_eq_zero_iff_collinear,
      det_affineToProj]; simp only [pt_apply_zero, pt_apply_one]
    intro h; exact (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 3)) (by linarith)⟩

private lemma equilateralRef_p0 : equilateralRef.points 0 = pt 0 0 := rfl
private lemma equilateralRef_p1 : equilateralRef.points 1 = pt 1 0 := rfl
private lemma equilateralRef_p2 : equilateralRef.points 2 = pt (1 / 2) (Real.sqrt 3 / 2) := rfl

private lemma steinerToEquilateral_vertex (T : Affine.Triangle ℝ Plane) (i : Fin 3) :
    steinerToEquilateral T (T.points i) = equilateralRef.points i := by
  have hD := steiner_det_ne_zero T; obtain ⟨hG0, hG1⟩ := centroid_coords T
  change WithLp.toLp 2 ((steinerMatrix T).mulVec (WithLp.ofLp (T.points i - T.points 0))) = _
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> simp) with rfl | rfl | rfl <;>
    [rw [equilateralRef_p0]; rw [equilateralRef_p1]; rw [equilateralRef_p2]] <;>
    · ext j; rcases (show j = 0 ∨ j = 1 by fin_cases j <;> simp) with rfl | rfl <;>
        simp only [steinerMatrix, mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, WithLp.ofLp_sub,
          Pi.sub_apply, pt_apply_zero, pt_apply_one, hG0, hG1] <;>
        · field_simp [hD]; ring

private lemma steinerToEquilateral_centroid (T : Affine.Triangle ℝ Plane) :
    steinerToEquilateral T T.centroid = pt (1 / 2) (Real.sqrt 3 / 6) := by
  have hG : T.centroid - T.points 0 =
      (1 / 3 : ℝ) • ((T.points 1 - T.points 0) + (T.points 2 - T.points 0)) := by
    rw [centroid_eq_add_div_three T]; ext i; simp [smul_eq_mul]; ring
  have h1 := congr_arg WithLp.ofLp (steinerToEquilateral_vertex T 1)
  have h2 := congr_arg WithLp.ofLp (steinerToEquilateral_vertex T 2)
  change (steinerMatrix T).mulVec (WithLp.ofLp (T.points 1 - T.points 0)) = _ at h1
  change (steinerMatrix T).mulVec (WithLp.ofLp (T.points 2 - T.points 0)) = _ at h2
  change WithLp.toLp 2 ((steinerMatrix T).mulVec (WithLp.ofLp (T.centroid - T.points 0))) = _
  rw [hG, WithLp.ofLp_smul, WithLp.ofLp_add, mulVec_smul, mulVec_add, h1, h2]
  ext i; fin_cases i <;> simp [equilateralRef_p1, equilateralRef_p2] <;> ring

private noncomputable def conjConic (K : Matrix (Fin 2) (Fin 2) ℝ) (hK : K.det ≠ 0)
    (c : Plane) (D : CentralConic) : CentralConic where
  center := c; quadForm := Kᵀ * D.quadForm * K
  isSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, transpose_transpose,
      D.isSymm.eq, Matrix.mul_assoc]
  det_ne_zero := by
    simp only [Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero hK D.det_ne_zero) hK
  exists_pos := by
    obtain ⟨v, hv⟩ := D.exists_pos; refine ⟨K⁻¹.mulVec v, ?_⟩
    rw [quadEval2_def] at hv ⊢
    rw [Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← mulVec_mulVec,
      mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hK), one_mulVec]
    exact hv

private noncomputable def pullbackConicAffine (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : M.det ≠ 0)
    (A₀ : Plane) (D' : CentralConic) : CentralConic :=
  conjConic M hM (A₀ + WithLp.toLp 2 (M⁻¹.mulVec (WithLp.ofLp D'.center))) D'

private noncomputable def pushforwardConicAffine (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : M.det ≠ 0)
    (A₀ : Plane) (D : CentralConic) : CentralConic :=
  conjConic M⁻¹ (by rw [det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero hM)
    (WithLp.toLp 2 (M.mulVec (WithLp.ofLp (D.center - A₀)))) D

private lemma pullback_pushforwardConicAffine (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : M.det ≠ 0)
    (A₀ : Plane) (D : CentralConic) :
    pullbackConicAffine M hM A₀ (pushforwardConicAffine M hM A₀ D) = D := by
  apply CentralConic.ext
  · change A₀ + WithLp.toLp 2 (M⁻¹.mulVec (M.mulVec (WithLp.ofLp (D.center - A₀)))) = D.center
    rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hM), one_mulVec, WithLp.toLp_ofLp]
    abel
  · change Mᵀ * ((M⁻¹)ᵀ * D.quadForm * M⁻¹) * M = D.quadForm
    have hMM : M⁻¹ * M = 1 := nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hM)
    rw [show Mᵀ * ((M⁻¹)ᵀ * D.quadForm * M⁻¹) * M = (M⁻¹ * M)ᵀ * D.quadForm * (M⁻¹ * M) by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc], hMM, Matrix.transpose_one,
      Matrix.one_mul, Matrix.mul_one]

private lemma pullbackConicAffine_sub_mv (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : M.det ≠ 0)
    (A₀ : Plane) (D' : CentralConic) (p : Plane) :
    M.mulVec (WithLp.ofLp (p - (pullbackConicAffine M hM A₀ D').center)) =
      WithLp.ofLp (affineEquivOfMatrix M hM A₀ p - D'.center) := by
  have hc : WithLp.ofLp (p - (pullbackConicAffine M hM A₀ D').center) =
      WithLp.ofLp (p - A₀) - M⁻¹.mulVec (WithLp.ofLp D'.center) := by
    change WithLp.ofLp (p - (A₀ + WithLp.toLp 2 (M⁻¹.mulVec (WithLp.ofLp D'.center)))) = _
    ext i; simp; ring
  rw [hc, mulVec_sub, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM), one_mulVec]; rfl

private lemma pullbackConicAffine_mem_locus_iff (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : M.det ≠ 0)
    (A₀ : Plane) (D' : CentralConic) (p : Plane) :
    p ∈ (pullbackConicAffine M hM A₀ D').locus ↔ affineEquivOfMatrix M hM A₀ p ∈ D'.locus := by
  rw [CentralConic.mem_locus_iff, CentralConic.mem_locus_iff, quadEval2_def, quadEval2_def]
  change dotProduct _ ((Mᵀ * D'.quadForm * M).mulVec _) = 1 ↔ _
  rw [Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← mulVec_mulVec,
    pullbackConicAffine_sub_mv]

private lemma pullbackConicAffine_isEllipse_iff (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : M.det ≠ 0)
    (A₀ : Plane) (D' : CentralConic) :
    (pullbackConicAffine M hM A₀ D').IsEllipse ↔ D'.IsEllipse := by
  rw [isEllipse_iff_quadForm_det_pos, isEllipse_iff_quadForm_det_pos]
  change 0 < (Mᵀ * D'.quadForm * M).det ↔ 0 < D'.quadForm.det
  simp only [Matrix.det_mul, Matrix.det_transpose]
  have hsq : 0 < M.det ^ 2 := sq_pos_of_ne_zero hM
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

private lemma pullbackConicAffine_isTangentAt_iff (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : M.det ≠ 0)
    (A₀ : Plane) (D' : CentralConic) (p : Plane) (L : AffineSubspace ℝ Plane) :
    (pullbackConicAffine M hM A₀ D').IsTangentAt p L ↔
      D'.IsTangentAt (affineEquivOfMatrix M hM A₀ p)
        (L.map (affineEquivOfMatrix M hM A₀).toAffineMap) := by
  let e := affineEquivOfMatrix M hM A₀; change _ ↔ D'.IsTangentAt (e p) (L.map e.toAffineMap)
  rw [CentralConic.isTangentAt_def, CentralConic.isTangentAt_def]
  have he_mem : e p ∈ L.map e.toAffineMap ↔ p ∈ L :=
    ⟨fun ⟨x, hx, hxp⟩ ↦ e.injective hxp ▸ hx, fun h ↦ ⟨p, h, rfl⟩⟩
  have he_fin :
      Module.finrank ℝ (L.map e.toAffineMap).direction = Module.finrank ℝ L.direction := by
    rw [AffineSubspace.map_direction]; exact LinearEquiv.finrank_map_eq e.linear L.direction
  have hloc := pullbackConicAffine_mem_locus_iff M hM A₀ D' p
  have hdiff (x : Plane) :
      dotProduct (WithLp.ofLp (x - p)) ((pullbackConicAffine M hM A₀ D').quadForm.mulVec
        (WithLp.ofLp (p - (pullbackConicAffine M hM A₀ D').center))) =
      dotProduct (WithLp.ofLp (e x - e p))
        (D'.quadForm.mulVec (WithLp.ofLp (e p - D'.center))) := by
    have h1 : M.mulVec (WithLp.ofLp (x - p)) = WithLp.ofLp (e x - e p) := by
      rw [show x - p = (x - A₀) - (p - A₀) by abel, WithLp.ofLp_sub, mulVec_sub]; rfl
    change dotProduct (WithLp.ofLp (x - p)) ((Mᵀ * D'.quadForm * M).mulVec _) = _
    rw [Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← mulVec_mulVec,
      h1, pullbackConicAffine_sub_mv]
  refine ⟨fun ⟨hpL, hpinL, hfin, horth⟩ ↦ ⟨hloc.mp hpL, he_mem.mpr hpinL, he_fin.trans hfin,
      fun y ⟨x, hxL, hy⟩ ↦ by
        rw [← hy]; change dotProduct (WithLp.ofLp (e x - e p)) _ = 0
        rw [← hdiff x]; exact horth x hxL⟩,
    fun ⟨hpL, hpinL, hfin, horth⟩ ↦ ⟨hloc.mpr hpL, he_mem.mp hpinL, he_fin.symm.trans hfin,
      fun x hxL ↦ by rw [hdiff x]; exact horth (e x) ⟨x, hxL, rfl⟩⟩⟩

private lemma conicAt_quadForm (C₀ : Plane) {α β : ℝ} (hα : 0 < α) (hβ : β ≠ 0) :
    (CentralConic.conicAt C₀ α β hα hβ).quadForm = Matrix.of ![![α⁻¹, 0], ![0, β⁻¹]] := by
  rw [← invQuadForm_inv_eq, CentralConic.conicAt_invQuadForm]
  refine Matrix.inv_eq_right_inv ?_; ext i j; fin_cases i <;> fin_cases j <;> simp [hα.ne', hβ]

private noncomputable def steinerPullback (T : Affine.Triangle ℝ Plane) (r : ℝ)
    (hr : 0 < r) : CentralConic :=
  pullbackConicAffine (steinerMatrix T) (steinerMatrix_det_ne_zero T) (T.points 0)
    (CentralConic.conicAt (pt (1 / 2) (Real.sqrt 3 / 6)) r r hr hr.ne')

private lemma steinerPullback_center (T : Affine.Triangle ℝ Plane) {r : ℝ} (hr : 0 < r) :
    (steinerPullback T r hr).center = T.centroid := by
  have h := congr_arg (steinerToEquilateral T).symm (steinerToEquilateral_centroid T)
  rw [(steinerToEquilateral T).symm_apply_apply] at h
  dsimp [steinerPullback, pullbackConicAffine, conjConic]
  rw [CentralConic.conicAt_center]; exact h.symm

private lemma steinerPullback_isEllipse (T : Affine.Triangle ℝ Plane) {r : ℝ} (hr : 0 < r) :
    (steinerPullback T r hr).IsEllipse := by
  dsimp [steinerPullback]
  rw [pullbackConicAffine_isEllipse_iff, CentralConic.isEllipse_iff,
    CentralConic.conicAt_beta _ hr hr.ne' le_rfl]; exact hr

/-- The Steiner inellipse of `T`: the unique inscribed ellipse tangent to the side midpoints. -/
noncomputable def steinerInellipse (T : Affine.Triangle ℝ Plane) : CentralConic :=
  steinerPullback T (1 / 12) (by norm_num)

/-- The Steiner circumellipse of `T`: the unique circumscribed ellipse centered at `T.centroid`. -/
noncomputable def steinerCircumellipse (T : Affine.Triangle ℝ Plane) : CentralConic :=
  steinerPullback T (1 / 3) (by norm_num)

theorem steinerInellipse_center (T : Affine.Triangle ℝ Plane) :
    (steinerInellipse T).center = T.centroid := steinerPullback_center T (by norm_num)

theorem steinerCircumellipse_center (T : Affine.Triangle ℝ Plane) :
    (steinerCircumellipse T).center = T.centroid := steinerPullback_center T (by norm_num)

theorem steinerInellipse_isEllipse (T : Affine.Triangle ℝ Plane) :
    (steinerInellipse T).IsEllipse := steinerPullback_isEllipse T (by norm_num)

theorem steinerCircumellipse_isEllipse (T : Affine.Triangle ℝ Plane) :
    (steinerCircumellipse T).IsEllipse := steinerPullback_isEllipse T (by norm_num)

private lemma medialTriangle_points_eq_midpoint (T : Affine.Triangle ℝ Plane) (i : Fin 3) :
    let j : Fin 3 := match i with | 0 => 1 | 1 => 2 | 2 => 0
    let k : Fin 3 := match i with | 0 => 2 | 1 => 0 | 2 => 1
    (medialTriangle T).points i = midpoint ℝ (T.points j) (T.points k) := by
  rw [medialTriangle_points, AffineMap.homothety_apply, centroid_eq_add_div_three T,
    vadd_eq_add, vsub_eq_sub]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> simp) with rfl | rfl | rfl <;>
    · dsimp only; simp only [midpoint_eq_smul_add, invOf_eq_inv]
      ext m; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

private lemma midpoint_coord (a b : Plane) (i : Fin 2) : midpoint ℝ a b i = (a i + b i) / 2 := by
  rw [midpoint_eq_smul_add]; simp [invOf_eq_inv]; ring

private lemma equilateralRef_inellipse_isTangentAt (i : Fin 3) :
    (CentralConic.conicAt (pt (1 / 2) (Real.sqrt 3 / 6)) (1 / 12) (1 / 12)
      (by norm_num) (by norm_num)).IsTangentAt
        ((medialTriangle equilateralRef).points i) (sideline equilateralRef i) := by
  let I' := pt (1 / 2) (Real.sqrt 3 / 6)
  let C₀ := CentralConic.conicAt I' (1 / 12) (1 / 12) (by norm_num) (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have tan_mid {a b : Plane} (hab : a ≠ b)
      (hloc : ((midpoint ℝ a b 0 - 1 / 2) ^ 2 +
        (midpoint ℝ a b 1 - Real.sqrt 3 / 6) ^ 2) * 12 = 1)
      (ho : (a 0 - b 0) * (midpoint ℝ a b 0 - 1 / 2) +
        (a 1 - b 1) * (midpoint ℝ a b 1 - Real.sqrt 3 / 6) = 0) :
      C₀.IsTangentAt (midpoint ℝ a b) (line[ℝ, a, b]) := by
    rw [CentralConic.isTangentAt_def, CentralConic.mem_conicAt_locus_iff]
    refine ⟨by simp only [I', pt_apply_zero, pt_apply_one]; linarith, ?_, ?_, ?_⟩
    · rw [mem_affineSpan_pair_iff_exists_lineMap_eq]; refine ⟨1 / 2, ?_⟩
      rw [AffineMap.lineMap_apply_module]
      exact plane_ext (by simp [midpoint_coord]; ring) (by simp [midpoint_coord]; ring)
    · rw [direction_affineSpan, vectorSpan_pair, vsub_eq_sub,
        finrank_span_singleton (sub_ne_zero.mpr hab)]
    · rintro x hx; rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hx; rcases hx with ⟨t, rfl⟩
      rw [AffineMap.lineMap_apply_module, CentralConic.conicAt_center, conicAt_quadForm]
      simp only [mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, WithLp.ofLp_sub, Pi.sub_apply, I',
        pt_apply_zero, pt_apply_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [midpoint_coord a b 0, midpoint_coord a b 1] at ho ⊢
      linear_combination (1 - 2 * t) * 6 * ho
  have hm := medialTriangle_points_eq_midpoint equilateralRef i
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> simp) with rfl | rfl | rfl <;>
    dsimp at hm <;> [rw [hm, sideline_zero]; rw [hm, sideline_one]; rw [hm, sideline_two]] <;>
    refine tan_mid (vertices_ne equilateralRef (by decide)) ?_ ?_ <;>
    · rw [midpoint_coord, midpoint_coord]
      first | rw [equilateralRef_p1, equilateralRef_p2] |
        rw [equilateralRef_p2, equilateralRef_p0] | rw [equilateralRef_p0, equilateralRef_p1]
      simp only [pt_apply_zero, pt_apply_one]; nlinarith [hsq3]

private lemma equilateralRef_inellipse_unique_eq {D : CentralConic}
    (hD : ∀ i : Fin 3, D.IsTangentAt ((medialTriangle equilateralRef).points i)
      (sideline equilateralRef i)) :
    D = CentralConic.conicAt (pt (1 / 2) (Real.sqrt 3 / 6)) (1 / 12) (1 / 12)
      (by norm_num) (by norm_num) := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  let cx := D.center 0; let cy := D.center 1; let B := D.invQuadForm
  let p := B 0 0; let q := B 0 1; let r := B 1 1
  have midpoint_extract_inv {a b : Plane} (hd0 : a 0 - b 0 ≠ 0) (n₀ n₁ : ℝ) (hn1 : n₁ ≠ 0)
      (htan : D.IsTangentAt (midpoint ℝ a b) (line[ℝ, a, b]))
      (hdir : (a 0 - b 0) * n₀ + (a 1 - b 1) * n₁ = 0) :
      let dx := midpoint ℝ a b 0 - cx; let dy := midpoint ℝ a b 1 - cy
      n₀ * p + n₁ * q = (n₀ * dx + n₁ * dy) * dx ∧
        n₀ * q + n₁ * r = (n₀ * dx + n₁ * dy) * dy := by
    intro dx dy; let M := midpoint ℝ a b; let w := D.quadForm.mulVec (WithLp.ofLp (M - D.center))
    rw [CentralConic.isTangentAt_def] at htan
    have hloc : dx * w 0 + dy * w 1 = 1 := by
      have h1 := htan.1; rw [CentralConic.mem_locus_iff, quadEval2_def] at h1
      simpa [dotProduct, Fin.sum_univ_two, w, dx, dy, cx, cy, M] using h1
    have horth : (a 0 - b 0) * w 0 + (a 1 - b 1) * w 1 = 0 := by
      have ho := htan.2.2.2 a (left_mem_affineSpan_pair _ _ _)
      have hs : a - M = (1 / 2 : ℝ) • (a - b) := by
        dsimp [M]; rw [midpoint_eq_smul_add]; ext k; simp [smul_eq_mul, invOf_eq_inv]; ring
      rw [hs, WithLp.ofLp_smul, smul_dotProduct, smul_eq_mul] at ho
      simpa [w, dotProduct, Fin.sum_univ_two] using (mul_eq_zero.mp ho).resolve_left (by norm_num)
    have hw0 : w 0 = (w 1 / n₁) * n₀ := by
      have hdet := (mul_eq_zero.mp (by linear_combination n₁ * horth - w 1 * hdir :
        (a 0 - b 0) * (w 0 * n₁ - w 1 * n₀) = 0)).resolve_left hd0
      field_simp [hn1]; linear_combination hdet
    let s := n₀ * dx + n₁ * dy
    have hwt : (w 1 / n₁) * s = 1 := by
      rw [hw0] at hloc; dsimp [s]; field_simp [hn1] at hloc ⊢; linarith
    have hmul : B.mulVec w = WithLp.ofLp (M - D.center) := by
      dsimp [B, w]; rw [mulVec_mulVec, D.invQuadForm_mul, one_mulVec]
    have h0 : dx = p * w 0 + q * w 1 := by
      have hc := congr_fun hmul 0
      simpa [B, p, q, mulVec, dotProduct, Fin.sum_univ_two, dx, cx, M] using hc.symm
    have h1 : dy = q * w 0 + r * w 1 := by
      have hc := congr_fun hmul 1
      simpa [B, q, r, mulVec, dotProduct, Fin.sum_univ_two, D.invQuadForm_symm_entry,
        dy, cy, M] using hc.symm
    have h0' : dx = (w 1 / n₁) * (n₀ * p + n₁ * q) := by
      rw [hw0] at h0; field_simp [hn1] at h0 ⊢; linarith
    have h1' : dy = (w 1 / n₁) * (n₀ * q + n₁ * r) := by
      rw [hw0] at h1; field_simp [hn1] at h1 ⊢; linarith
    exact ⟨by calc n₀ * p + n₁ * q = (w 1 / n₁ * s) * (n₀ * p + n₁ * q) := by rw [hwt, one_mul]
        _ = s * dx := by rw [h0']; ring,
      by calc n₀ * q + n₁ * r = (w 1 / n₁ * s) * (n₀ * q + n₁ * r) := by rw [hwt, one_mul]
        _ = s * dy := by rw [h1']; ring⟩
  have hD2 := hD 2; rw [medialTriangle_points_eq_midpoint equilateralRef 2, sideline_two] at hD2
  have hD1 := hD 1; rw [medialTriangle_points_eq_midpoint equilateralRef 1, sideline_one] at hD1
  have hD0 := hD 0; rw [medialTriangle_points_eq_midpoint equilateralRef 0, sideline_zero] at hD0
  have hinv2 := midpoint_extract_inv (by rw [equilateralRef_p0, equilateralRef_p1]; norm_num) 0 1
    one_ne_zero hD2 (by rw [equilateralRef_p0, equilateralRef_p1]; simp)
  have hinv1 := midpoint_extract_inv (by rw [equilateralRef_p2, equilateralRef_p0]; norm_num)
    (Real.sqrt 3) (-1) (by norm_num) hD1 (by rw [equilateralRef_p2, equilateralRef_p0]; simp; ring)
  have hinv0 := midpoint_extract_inv (by rw [equilateralRef_p1, equilateralRef_p2]; norm_num)
    (Real.sqrt 3) 1 one_ne_zero hD0 (by rw [equilateralRef_p1, equilateralRef_p2]; simp; ring)
  simp only [midpoint_coord, equilateralRef_p0, equilateralRef_p1, equilateralRef_p2,
    pt_apply_zero, pt_apply_one] at hinv2 hinv1 hinv0
  have hcx : cx = 1 / 2 := by
    have hlin : (1 - 2 * cx) * Real.sqrt 3 ^ 2 = 0 := by
      linear_combination -4 * hinv1.2 - 4 * hinv0.2 + 8 * Real.sqrt 3 * hinv2.1
    rw [hsq3] at hlin; linarith
  have hq : q = 0 := by linear_combination hinv2.1 + cy * hcx
  have hcy : cy = Real.sqrt 3 / 6 := by
    have h1 : 6 * Real.sqrt 3 * cy = Real.sqrt 3 ^ 2 := by
      have h11 := hinv1.2; rw [hcx, hq] at h11; linear_combination -8 * h11 - 8 * hinv2.2
    calc cy = (6 * Real.sqrt 3 * cy) * Real.sqrt 3 / (6 * Real.sqrt 3 ^ 2) := by field_simp [hs3]
      _ = Real.sqrt 3 / 6 := by rw [h1, hsq3]; ring
  have hr : r = 1 / 12 := by
    have h22 := hinv2.2; rw [hcy] at h22
    calc r = (Real.sqrt 3 / 6) ^ 2 := by linear_combination h22
      _ = 1 / 12 := by rw [div_pow, hsq3]; norm_num
  have hp : p = 1 / 12 := by
    have h10 := hinv1.1; rw [hcx, hcy, hq] at h10
    exact mul_left_cancel₀ hs3
      (by linear_combination h10 : Real.sqrt 3 * p = Real.sqrt 3 * (1 / 12))
  apply centralConic_eq_of_center_invQuadForm
  · rw [CentralConic.conicAt_center]
    exact plane_ext (by simpa [cx] using hcx) (by simpa [cy] using hcy)
  · rw [CentralConic.conicAt_invQuadForm]; ext i j
    rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl <;>
      rcases (show j = 0 ∨ j = 1 by fin_cases j <;> simp) with rfl | rfl <;>
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    · exact hp
    · exact hq
    · rw [D.invQuadForm_symm_entry]; exact hq
    · exact hr

private lemma equilateralRef_circumellipse_unique_eq {D : CentralConic}
    (hDc : D.center = pt (1 / 2) (Real.sqrt 3 / 6)) (hDins : IsInscribedIn equilateralRef D) :
    D = CentralConic.conicAt (pt (1 / 2) (Real.sqrt 3 / 6)) (1 / 3) (1 / 3)
      (by norm_num) (by norm_num) := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [isInscribedIn_iff] at hDins
  have hp0 := hDins 0; have hp1 := hDins 1; have hp2 := hDins 2
  rw [equilateralRef_p0] at hp0; rw [equilateralRef_p1] at hp1; rw [equilateralRef_p2] at hp2
  rw [CentralConic.mem_locus_coords, hDc] at hp0 hp1 hp2
  simp only [pt_apply_zero, pt_apply_one] at hp0 hp1 hp2
  have h01 : D.quadForm 0 1 = 0 :=
    (mul_eq_zero.mp (by linarith : D.quadForm 0 1 * (Real.sqrt 3 / 3) = 0)).resolve_right
      (div_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 3)) (by norm_num))
  have h11 : D.quadForm 1 1 = 3 := by
    have h1 : D.quadForm 1 1 * (Real.sqrt 3 ^ 2 / 9) = 1 := by linear_combination hp2
    rw [hsq3] at h1; linarith
  have h00 : D.quadForm 0 0 = 3 := by
    rw [h01, h11] at hp0
    have h2 : D.quadForm 0 0 * (1 / 4) + 3 * (Real.sqrt 3 ^ 2 / 36) = 1 := by linear_combination hp0
    rw [hsq3] at h2; linarith
  apply CentralConic.ext (hDc.trans (CentralConic.conicAt_center _ _ _ _ _).symm)
  rw [conicAt_quadForm]; ext i j
  rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 by fin_cases j <;> simp) with rfl | rfl <;>
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  · rw [h00]; norm_num
  · rw [h01]
  · rw [D.quadForm_symm_entry, h01]
  · rw [h11]; norm_num

private lemma steinerToEquilateral_sideline (T : Affine.Triangle ℝ Plane) (i : Fin 3) :
    (sideline T i).map (steinerToEquilateral T).toAffineMap = sideline equilateralRef i := by
  rw [sideline_def, AffineSubspace.map_span, sideline_def, Set.image_image]
  congr 1; ext q
  simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff, AffineEquiv.coe_toAffineMap]
  exact ⟨fun ⟨j, hj, h⟩ ↦ ⟨j, hj, h ▸ (steinerToEquilateral_vertex T j).symm⟩,
    fun ⟨j, hj, h⟩ ↦ ⟨j, hj, h ▸ steinerToEquilateral_vertex T j⟩⟩

private lemma steinerToEquilateral_midpoint (T : Affine.Triangle ℝ Plane) (i : Fin 3) :
    steinerToEquilateral T ((medialTriangle T).points i) =
      (medialTriangle equilateralRef).points i := by
  have hm := medialTriangle_points_eq_midpoint T i
  have hmeq := medialTriangle_points_eq_midpoint equilateralRef i
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> simp) with rfl | rfl | rfl <;>
    · dsimp at hm hmeq
      rw [hm, hmeq, AffineEquiv.map_midpoint, steinerToEquilateral_vertex,
        steinerToEquilateral_vertex]

theorem steinerInellipse_isTangentAt_midpoint (T : Affine.Triangle ℝ Plane) (i : Fin 3) :
    (steinerInellipse T).IsTangentAt ((medialTriangle T).points i) (sideline T i) := by
  dsimp [steinerInellipse, steinerPullback]; rw [pullbackConicAffine_isTangentAt_iff]
  change (CentralConic.conicAt (pt (1 / 2) (Real.sqrt 3 / 6)) (1 / 12) (1 / 12) _ _).IsTangentAt
    (steinerToEquilateral T ((medialTriangle T).points i))
    ((sideline T i).map (steinerToEquilateral T).toAffineMap)
  rw [steinerToEquilateral_midpoint, steinerToEquilateral_sideline]
  exact equilateralRef_inellipse_isTangentAt i

theorem steinerInellipse_isCircumscribed (T : Affine.Triangle ℝ Plane) :
    IsCircumscribed T (steinerInellipse T) := by
  rw [isCircumscribed_iff]
  exact fun i ↦ (CentralConic.isTangent_iff _ _).mpr ⟨_, steinerInellipse_isTangentAt_midpoint T i⟩

/-- Existence and uniqueness of the Steiner inellipse of a nondegenerate triangle `T`, tangent to
all three sidelines at their midpoints and centered at `T.centroid`. -/
theorem existsUnique_steiner_inellipse (T : Affine.Triangle ℝ Plane) :
    (∃! D : CentralConic,
      ∀ i : Fin 3, D.IsTangentAt ((medialTriangle T).points i) (sideline T i)) ∧
    ∀ D : CentralConic,
      (∀ i : Fin 3, D.IsTangentAt ((medialTriangle T).points i) (sideline T i)) →
        D.IsEllipse ∧ D.center = T.centroid := by
  have hex : ∀ D : CentralConic,
      (∀ i : Fin 3, D.IsTangentAt ((medialTriangle T).points i) (sideline T i)) →
        D = steinerInellipse T := by
    intro D hD
    let D' := pushforwardConicAffine (steinerMatrix T) (steinerMatrix_det_ne_zero T) (T.points 0) D
    have hD_pull : D = pullbackConicAffine (steinerMatrix T) (steinerMatrix_det_ne_zero T)
        (T.points 0) D' := (pullback_pushforwardConicAffine _ _ _ _).symm
    have hD' : ∀ i : Fin 3,
        D'.IsTangentAt ((medialTriangle equilateralRef).points i) (sideline equilateralRef i) := by
      intro i; have hi := hD i
      rw [hD_pull, pullbackConicAffine_isTangentAt_iff] at hi
      change D'.IsTangentAt (steinerToEquilateral T ((medialTriangle T).points i))
        ((sideline T i).map (steinerToEquilateral T).toAffineMap) at hi
      rwa [steinerToEquilateral_midpoint, steinerToEquilateral_sideline] at hi
    rw [hD_pull, equilateralRef_inellipse_unique_eq hD']; rfl
  refine ⟨⟨steinerInellipse T, steinerInellipse_isTangentAt_midpoint T, hex⟩, fun D hD ↦ ?_⟩
  rw [hex D hD]; exact ⟨steinerInellipse_isEllipse T, steinerInellipse_center T⟩

theorem steinerCircumellipse_isInscribedIn (T : Affine.Triangle ℝ Plane) :
    IsInscribedIn T (steinerCircumellipse T) := by
  rw [isInscribedIn_iff]; intro i
  dsimp [steinerCircumellipse, steinerPullback]; rw [pullbackConicAffine_mem_locus_iff]
  change steinerToEquilateral T (T.points i) ∈
    (CentralConic.conicAt (pt (1 / 2) (Real.sqrt 3 / 6)) (1 / 3) (1 / 3)
      (by norm_num) (by norm_num)).locus
  rw [steinerToEquilateral_vertex, CentralConic.mem_conicAt_locus_iff]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> simp) with rfl | rfl | rfl <;>
    [rw [equilateralRef_p0]; rw [equilateralRef_p1]; rw [equilateralRef_p2]] <;>
    · simp only [pt_apply_zero, pt_apply_one]; nlinarith [hsq3]

/-- Existence and uniqueness of the Steiner circumellipse of a nondegenerate triangle `T`,
centered at `T.centroid` and passing through all three vertices. -/
theorem existsUnique_steiner_circumellipse (T : Affine.Triangle ℝ Plane) :
    (∃! D : CentralConic, D.center = T.centroid ∧ IsInscribedIn T D) ∧
    ∀ D : CentralConic, D.center = T.centroid → IsInscribedIn T D → D.IsEllipse := by
  have hex : ∀ D : CentralConic, D.center = T.centroid → IsInscribedIn T D →
      D = steinerCircumellipse T := by
    intro D hDc hDins
    let D' := pushforwardConicAffine (steinerMatrix T) (steinerMatrix_det_ne_zero T) (T.points 0) D
    have hD_pull : D = pullbackConicAffine (steinerMatrix T) (steinerMatrix_det_ne_zero T)
        (T.points 0) D' := (pullback_pushforwardConicAffine _ _ _ _).symm
    have hD'c : D'.center = pt (1 / 2) (Real.sqrt 3 / 6) := by
      change steinerToEquilateral T D.center = _; rw [hDc, steinerToEquilateral_centroid]
    have hD'ins : IsInscribedIn equilateralRef D' := by
      rw [isInscribedIn_iff] at hDins ⊢; intro i; have hi := hDins i
      rw [hD_pull, pullbackConicAffine_mem_locus_iff] at hi
      change steinerToEquilateral T (T.points i) ∈ D'.locus at hi
      rwa [steinerToEquilateral_vertex] at hi
    rw [hD_pull, equilateralRef_circumellipse_unique_eq hD'c hD'ins]; rfl
  refine ⟨⟨steinerCircumellipse T,
    ⟨steinerCircumellipse_center T, steinerCircumellipse_isInscribedIn T⟩,
    fun D ⟨hDc, hDins⟩ ↦ hex D hDc hDins⟩, fun D hDc hDins ↦ ?_⟩
  rw [hex D hDc hDins]; exact steinerCircumellipse_isEllipse T

end SteinerEllipses

end Papers.arxiv_2603_28822
