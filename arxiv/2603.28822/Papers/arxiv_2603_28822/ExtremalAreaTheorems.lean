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

public import Papers.arxiv_2603_28822.ExtremalAreas

/-!
# Section 7: Focus-Centered Extremal Area Theorems for Poncelet Triangles

Formalizes Theorem `thm:7.1` (`eq:7.1`, `eq:7.2`) of `arXiv:2603.28822v1` under standard Lean
axioms (`thm_7_1_max_of_focus`, `thm_7_1_max_attained_of_focus`,
`thm_7_1_max_not_attained_at_eccentricity_two`, `thm_7_1_min_of_focus_ellipse`,
`thm_7_1_min_attained_of_focus_ellipse`, `thm_7_1_min_fails_for_hyperbola`), together with exact
repairs and genuine-carrier counterexamples for the unrepaired claims. Theorem `thm:7.2` and
Corollary `cor:7.1` are formalized in `Papers/arxiv_2603_28822/CenterExtremalAreaTheorems.lean`.

## Source correspondence & errata

* `main.tex` (`arXiv:2603.28822v1`): Section 7 (`thm:7.1`,
  `eq:7.1`, `eq:7.2`).
* Errata repaired in this module:
  * `thm:7.1`(b): the minimal area formula `a^2 √(1 - e) (3 + e)^(3/2)` holds only when the
    inscribed conic is an ellipse (`0 < e < 1`). For a hyperbola (`1 < e < 3`), the area
    approaches `0` near the pedal-circle intersection and no positive minimum exists
    (`thm_7_1_min_fails_for_hyperbola`). Moreover, for a hyperbola with eccentricity `e = 2`
    (`S.radius = D.linearEccentricity`), the unique vertex closest to the second focus coincides
    with `D.center` (whose lines to the other vertices are asymptotes), so the supremum
    `a^2 √(1 + e) (3 - e)^(3/2)` is never attained
    (`thm_7_1_max_not_attained_at_eccentricity_two`).
-/

public section

namespace Papers.arxiv_2603_28822

open Matrix EuclideanGeometry InnerProductSpace Complex
open scoped RealInnerProductSpace

section OrthonormalFrameHelpers

private noncomputable def perpVec (u : Plane) : Plane := pt (-u 1) (u 0)

private lemma perpVec_apply_zero (u : Plane) : perpVec u 0 = -u 1 := by simp [perpVec]

private lemma perpVec_apply_one (u : Plane) : perpVec u 1 = u 0 := by simp [perpVec]

private noncomputable def mkTri' {S : EuclideanGeometry.Sphere Plane} {p q r : Plane}
    (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    Affine.Triangle ℝ Plane where
  points := ![p, q, r]
  independent := affineIndependent_iff_not_collinear_set.mpr
    (circle_three_points_not_collinear (EuclideanGeometry.mem_sphere.mp hp)
      (EuclideanGeometry.mem_sphere.mp hq) (EuclideanGeometry.mem_sphere.mp hr) hpq hpr hqr)

private lemma mkTri'_circumsphere {S : EuclideanGeometry.Sphere Plane} {p q r : Plane}
    (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    (mkTri' hp hq hr hpq hpr hqr).circumsphere = S := by
  let T := mkTri' hp hq hr hpq hpr hqr
  have hmem : S.center ∈ affineSpan ℝ (Set.range T.points) := by
    rw [T.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
      (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])]
    exact AffineSubspace.mem_top _ _ _
  exact (T.circumsphere_unique_dist_eq.2 S ⟨hmem, fun _ ⟨i, e⟩ ↦
    e ▸ by fin_cases i <;> [exact hp; exact hq; exact hr]⟩).symm

private lemma poncelet_sphere_params'' {S : EuclideanGeometry.Sphere Plane} {D : CentralConic}
    {T : Affine.Triangle ℝ Plane} (hT : IsInPonceletFamily S D T) :
    T.circumcenter = S.center ∧ T.circumradius = S.radius ∧ 0 < S.radius := by
  have h := (isInPonceletFamily_iff S D T).mp hT
  have hR : T.circumradius = S.radius := by
    simpa [Affine.Simplex.circumsphere_radius] using congr_arg EuclideanGeometry.Sphere.radius h.1
  exact ⟨by simpa [Affine.Simplex.circumsphere_center] using
    congr_arg EuclideanGeometry.Sphere.center h.1, hR, hR ▸ circumradius_pos T⟩

private lemma unit_vec_of_focus {D : CentralConic} {F : Plane} (hF : D.IsFocus F)
    (hc : 0 < D.linearEccentricity) :
    let u : Plane := D.linearEccentricity⁻¹ • (F - D.center)
    u 0 ^ 2 + u 1 ^ 2 = 1 ∧ F - D.center = D.linearEccentricity • u := by
  intro u
  have hd2 : (F 0 - D.center 0) ^ 2 + (F 1 - D.center 1) ^ 2 = D.linearEccentricity ^ 2 := by
    rw [← dist_sq_plane_eq, D.dist_focus_center hF]
  refine ⟨?_, ?_⟩
  · simp only [u, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
    field_simp [hc.ne']; linarith
  · simp [u, smul_smul, mul_inv_cancel₀ hc.ne']

private lemma frame_coords_sum_sq {u : Plane} (hu : u 0 ^ 2 + u 1 ^ 2 = 1) (v : Plane) :
    ⟪v, u⟫ ^ 2 + ⟪v, perpVec u⟫ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [inner_plane_eq, inner_plane_eq, perpVec_apply_zero, perpVec_apply_one]
  linear_combination (v 0 ^ 2 + v 1 ^ 2) * hu

private lemma frame_inner_eq {u : Plane} (hu : u 0 ^ 2 + u 1 ^ 2 = 1) (v w : Plane) :
    ⟪v, w⟫ = ⟪v, u⟫ * ⟪w, u⟫ + ⟪v, perpVec u⟫ * ⟪w, perpVec u⟫ := by
  simp only [inner_plane_eq, perpVec_apply_zero, perpVec_apply_one]
  linear_combination -(v 0 * w 0 + v 1 * w 1) * hu

private lemma frame_dist_sq_sub {u : Plane} (hu : u 0 ^ 2 + u 1 ^ 2 = 1)
    (q M₀ : Plane) (c : ℝ) :
    dist q (M₀ + c • u) ^ 2 = (⟪q - M₀, u⟫ - c) ^ 2 + ⟪q - M₀, perpVec u⟫ ^ 2 := by
  have h1 : q - (M₀ + c • u) = (q - M₀) - c • u := by abel
  have huu : ⟪u, u⟫ = 1 := by rw [inner_plane_eq]; linear_combination hu
  have huup : ⟪u, perpVec u⟫ = 0 := by
    rw [inner_plane_eq, perpVec_apply_zero, perpVec_apply_one]; ring
  have hx : ⟪q - (M₀ + c • u), u⟫ = ⟪q - M₀, u⟫ - c := by
    rw [h1, inner_sub_left, inner_smul_left, huu]
    simp only [starRingEnd_apply, star_trivial, mul_one]
  have hy : ⟪q - (M₀ + c • u), perpVec u⟫ = ⟪q - M₀, perpVec u⟫ := by
    rw [h1, inner_sub_left, inner_smul_left, huup]
    simp only [starRingEnd_apply, star_trivial, mul_zero, sub_zero]
  have h := frame_coords_sum_sq hu (q - (M₀ + c • u))
  rw [hx, hy] at h
  simp only [PiLp.sub_apply] at h
  rw [dist_sq_plane_eq]; exact h.symm

private lemma frame_reconstruct {u : Plane} (hu : u 0 ^ 2 + u 1 ^ 2 = 1) (v : Plane) :
    ⟪v, u⟫ • u + ⟪v, perpVec u⟫ • perpVec u = v := by
  apply plane_ext
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, perpVec_apply_zero, inner_plane_eq,
      perpVec_apply_one]
    linear_combination v 0 * hu
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, perpVec_apply_zero, inner_plane_eq,
      perpVec_apply_one]
    linear_combination v 1 * hu

private lemma frame_inner_comb {u : Plane} (hu : u 0 ^ 2 + u 1 ^ 2 = 1) (x y : ℝ) :
    ⟪x • u + y • perpVec u, u⟫ = x ∧ ⟪x • u + y • perpVec u, perpVec u⟫ = y := by
  rw [inner_plane_eq, inner_plane_eq]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, perpVec_apply_zero, perpVec_apply_one]
  exact ⟨by linear_combination x * hu, by linear_combination y * hu⟩

private lemma frame_point_eq_iff {u : Plane} (hu : u 0 ^ 2 + u 1 ^ 2 = 1) (M₀ p q : Plane) :
    p = q ↔ ⟪p - M₀, u⟫ = ⟪q - M₀, u⟫ ∧ ⟪p - M₀, perpVec u⟫ = ⟪q - M₀, perpVec u⟫ := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨hx, hy⟩
    have h := (frame_reconstruct hu (p - M₀)).symm.trans (by
      rw [hx, hy, frame_reconstruct hu (q - M₀)])
    exact sub_left_inj.mp h

private lemma frame_quadEval2_invQuadForm {D : CentralConic} {F : Plane} (hF : D.IsFocus F)
    (hc : 0 < D.linearEccentricity) (v : Plane) :
    let u := D.linearEccentricity⁻¹ • (F - D.center)
    quadEval2 D.invQuadForm (WithLp.ofLp v) =
      D.alpha * ⟪v, u⟫ ^ 2 + D.beta * ⟪v, perpVec u⟫ ^ 2 := by
  intro u
  obtain ⟨hu, hFu⟩ := unit_vec_of_focus hF hc
  rw [quadEval2_apply, D.invQuadForm_eq_of_focus hF]
  have h1 : v 0 * ((D.beta + (F 0 - D.center 0) ^ 2) * v 0 +
      (F 0 - D.center 0) * (F 1 - D.center 1) * v 1) +
      v 1 * ((F 0 - D.center 0) * (F 1 - D.center 1) * v 0 +
        (D.beta + (F 1 - D.center 1) ^ 2) * v 1) =
      D.beta * (v 0 ^ 2 + v 1 ^ 2) + ⟪v, F - D.center⟫ ^ 2 := by
    rw [inner_plane_eq]; simp only [PiLp.sub_apply]; ring
  have h2 : ⟪v, F - D.center⟫ = D.linearEccentricity * ⟪v, u⟫ := by
    rw [hFu, inner_smul_right]
  have h3 : D.beta + D.linearEccentricity ^ 2 = D.alpha := by
    linarith [D.alpha_eq_beta_add_linearEccentricity_sq]
  change v 0 * ((D.beta + (F 0 - D.center 0) ^ 2) * v 0 +
      (F 0 - D.center 0) * (F 1 - D.center 1) * v 1) +
      v 1 * ((F 0 - D.center 0) * (F 1 - D.center 1) * v 0 +
        (D.beta + (F 1 - D.center 1) ^ 2) * v 1) = _
  rw [h1, h2, ← frame_coords_sum_sq hu v]
  linear_combination ⟪v, u⟫ ^ 2 * h3

private lemma frame_quadEval2_quadForm {D : CentralConic} {F : Plane} (hF : D.IsFocus F)
    (hc : 0 < D.linearEccentricity) (v : Plane) :
    let u := D.linearEccentricity⁻¹ • (F - D.center)
    D.beta * (quadEval2 D.quadForm (WithLp.ofLp v) - 1) =
      D.beta / D.alpha * ⟪v, u⟫ ^ 2 + ⟪v, perpVec u⟫ ^ 2 - D.beta := by
  intro u
  have hQ : D.quadForm = D.invQuadForm⁻¹ := by
    rw [CentralConic.invQuadForm_def, Matrix.nonsing_inv_nonsing_inv]
    exact isUnit_iff_ne_zero.mpr D.det_ne_zero
  have hsym : D.invQuadForm 1 0 = D.invQuadForm 0 1 := D.invQuadForm_symm_entry
  have hdet : D.invQuadForm.det = D.alpha * D.beta := D.alpha_mul_beta.symm
  have hq_adj : quadEval2 D.quadForm (WithLp.ofLp v) =
      quadEval2 D.invQuadForm (WithLp.ofLp (perpVec v)) / (D.alpha * D.beta) := by
    rw [hQ, Matrix.inv_def, Ring.inverse_eq_inv', hdet, quadEval2_apply, quadEval2_apply]
    simp only [Matrix.smul_apply, smul_eq_mul, adjugate_fin_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, perpVec_apply_zero, perpVec_apply_one, hsym]
    field_simp [D.alpha_ne_zero, D.beta_ne_zero]; ring
  have hp1 : ⟪perpVec v, u⟫ = -⟪v, perpVec u⟫ := by
    rw [inner_plane_eq, inner_plane_eq, perpVec_apply_zero, perpVec_apply_one,
      perpVec_apply_zero, perpVec_apply_one]; ring
  have hp2 : ⟪perpVec v, perpVec u⟫ = ⟪v, u⟫ := by
    rw [inner_plane_eq, inner_plane_eq, perpVec_apply_zero, perpVec_apply_one,
      perpVec_apply_zero, perpVec_apply_one]; ring
  rw [hq_adj, frame_quadEval2_invQuadForm hF hc (perpVec v), hp1, hp2, neg_sq]
  field_simp [D.alpha_ne_zero, D.beta_ne_zero]; ring

private lemma not_isTangent_of_center_mem {D : CentralConic} {L : AffineSubspace ℝ Plane}
    (hT : D.IsTangent L) : D.center ∉ L := by
  intro hmem
  obtain ⟨p, hp⟩ := (D.isTangent_iff L).mp hT
  rw [D.isTangentAt_def] at hp
  obtain ⟨hpD, _, _, horth⟩ := hp
  have h0 := horth D.center hmem
  rw [CentralConic.mem_locus_iff, quadEval2_def] at hpD
  have heq : dotProduct (WithLp.ofLp (D.center - p))
      (D.quadForm.mulVec (WithLp.ofLp (p - D.center))) =
      -dotProduct (WithLp.ofLp (p - D.center))
        (D.quadForm.mulVec (WithLp.ofLp (p - D.center))) := by
    simp only [dotProduct, Fin.sum_univ_two, WithLp.ofLp_sub, PiLp.sub_apply]
    ring
  rw [heq, hpD] at h0; norm_num at h0

private lemma involution_fixed_point_of_fin3 {r : Plane → Plane} (hr : ∀ p, r (r p) = p)
    {T : Affine.Triangle ℝ Plane} (hsym : r '' Set.range T.points = Set.range T.points) :
    ∃ i : Fin 3, r (T.points i) = T.points i := by
  have hmem (i : Fin 3) : ∃ j : Fin 3, r (T.points i) = T.points j := by
    have h : r (T.points i) ∈ Set.range T.points := hsym ▸ Set.mem_image_of_mem r ⟨i, rfl⟩
    rcases h with ⟨j, hj⟩; exact ⟨j, hj.symm⟩
  obtain ⟨k, hk⟩ := hmem 0
  fin_cases k
  · exact ⟨0, hk⟩
  · change r (T.points 0) = T.points 1 at hk
    have h1 : r (T.points 1) = T.points 0 := by rw [← hk, hr]
    obtain ⟨m, hm⟩ := hmem 2
    fin_cases m
    · change r (T.points 2) = T.points 0 at hm
      exfalso
      exact vertices_ne T (by decide : (2 : Fin 3) ≠ 1) (by rw [← hr (T.points 2), hm, ← h1, hr])
    · change r (T.points 2) = T.points 1 at hm
      exfalso
      exact vertices_ne T (by decide : (2 : Fin 3) ≠ 0) (by rw [← hr (T.points 2), hm, ← hk, hr])
    · exact ⟨2, hm⟩
  · change r (T.points 0) = T.points 2 at hk
    have h2 : r (T.points 2) = T.points 0 := by rw [← hk, hr]
    obtain ⟨m, hm⟩ := hmem 1
    fin_cases m
    · change r (T.points 1) = T.points 0 at hm
      exfalso
      exact vertices_ne T (by decide : (1 : Fin 3) ≠ 2) (by rw [← hr (T.points 1), hm, ← h2, hr])
    · exact ⟨1, hm⟩
    · change r (T.points 1) = T.points 2 at hm
      exfalso
      exact vertices_ne T (by decide : (1 : Fin 3) ≠ 0) (by rw [← hr (T.points 1), hm, ← hk, hr])

private lemma reflectAcrossAxis_neg (M₀ v p : Plane) :
    reflectAcrossAxis M₀ (-v) p = reflectAcrossAxis M₀ v p := by
  rw [reflectAcrossAxis_def, reflectAcrossAxis_def, inner_neg_right, norm_neg]
  simp only [mul_neg, neg_div, neg_smul, smul_neg, neg_neg]

private lemma reflectAcrossAxis_focal_coords {D : CentralConic} {F : Plane} (hF : D.IsFocus F)
    (hc : 0 < D.linearEccentricity) (p : Plane) :
    let u := D.linearEccentricity⁻¹ • (F - D.center)
    let r := reflectAcrossAxis D.center (F - D.center)
    ⟪r p - D.center, u⟫ = ⟪p - D.center, u⟫ ∧
      ⟪r p - D.center, perpVec u⟫ = -⟪p - D.center, perpVec u⟫ := by
  intro u r
  obtain ⟨hu, hFu⟩ := unit_vec_of_focus hF hc
  have hnorm : ‖F - D.center‖ ^ 2 = D.linearEccentricity ^ 2 := by
    rw [← dist_eq_norm, D.dist_focus_center hF]
  have hr_eq : r p - D.center = (2 * ⟪p - D.center, u⟫) • u - (p - D.center) := by
    dsimp [r]
    rw [reflectAcrossAxis_def, add_sub_cancel_left, hnorm, hFu, inner_smul_right, smul_smul]
    have hcoeff : 2 * (D.linearEccentricity * ⟪p - D.center, u⟫) / D.linearEccentricity ^ 2 *
        D.linearEccentricity = 2 * ⟪p - D.center, u⟫ := by
      field_simp [hc.ne']
    rw [hcoeff]
  have h1 : ⟪u, u⟫ = 1 := by rw [inner_plane_eq]; linear_combination hu
  have h2 : ⟪u, perpVec u⟫ = 0 := by
    rw [inner_plane_eq, perpVec_apply_zero, perpVec_apply_one]; ring
  simp only [hr_eq, inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial, h1, h2]
  exact ⟨by ring, by ring⟩

private lemma reflectAcrossAxis_focal_invol {D : CentralConic} {F : Plane} (hF : D.IsFocus F)
    (hc : 0 < D.linearEccentricity) (p : Plane) :
    reflectAcrossAxis D.center (F - D.center)
      (reflectAcrossAxis D.center (F - D.center) p) = p := by
  obtain ⟨hu, _⟩ := unit_vec_of_focus hF hc
  rw [frame_point_eq_iff hu D.center]
  have h1 := reflectAcrossAxis_focal_coords hF hc (reflectAcrossAxis D.center (F - D.center) p)
  have h2 := reflectAcrossAxis_focal_coords hF hc p
  dsimp only at h1 h2; exact ⟨h1.1.trans h2.1, by linarith [h1.2, h2.2]⟩

private lemma isSymmetricWrtFocalAxis_iff_of_focus {D : CentralConic} {F : Plane} (hF : D.IsFocus F)
    (hc : 0 < D.linearEccentricity) (T : Affine.Triangle ℝ Plane) :
    IsSymmetricWrtFocalAxis D T ↔
      reflectAcrossAxis D.center (F - D.center) '' Set.range T.points = Set.range T.points := by
  have hFne : F ≠ D.center := fun h ↦ by
    have hd := D.dist_focus_center hF; rw [h, dist_self] at hd; linarith
  rw [isSymmetricWrtFocalAxis_iff]
  constructor
  · rintro ⟨F', hF', _, hsym⟩
    rcases (D.isFocus_iff_eq_or_pointReflection hF).mp hF' with rfl | rfl
    · exact hsym
    · have hsub : Equiv.pointReflection D.center F - D.center = -(F - D.center) := by
        rw [Equiv.pointReflection_apply, vsub_eq_sub, vadd_eq_add]; abel
      rw [hsub] at hsym
      have heq : reflectAcrossAxis D.center (-(F - D.center)) =
          reflectAcrossAxis D.center (F - D.center) := funext (reflectAcrossAxis_neg _ _)
      rwa [heq] at hsym
  · intro hsym; exact ⟨F, hF, hFne, hsym⟩

private lemma frame_line_isTangent_iff {D : CentralConic} {F : Plane} (hF : D.IsFocus F)
    (hc : 0 < D.linearEccentricity) {p q : Plane} (hpq : p ≠ q) :
    let u := D.linearEccentricity⁻¹ • (F - D.center)
    let px := ⟪p - D.center, u⟫; let py := ⟪p - D.center, perpVec u⟫
    let qx := ⟪q - D.center, u⟫; let qy := ⟪q - D.center, perpVec u⟫
    let nx := py - qy; let ny := qx - px
    D.IsTangent line[ℝ, p, q] ↔
      D.alpha * nx ^ 2 + D.beta * ny ^ 2 = (nx * px + ny * py) ^ 2 ∧
        D.alpha * nx ^ 2 + D.beta * ny ^ 2 ≠ 0 := by
  intro u px py qx qy nx ny
  obtain ⟨hu, _⟩ := unit_vec_of_focus hF hc
  let nVec : Plane := nx • u + ny • perpVec u
  let n : Fin 2 → ℝ := WithLp.ofLp nVec
  have hnu : ⟪nVec, u⟫ = nx := (frame_inner_comb hu nx ny).1
  have hnup : ⟪nVec, perpVec u⟫ = ny := (frame_inner_comb hu nx ny).2
  have hn_sq : n 0 ^ 2 + n 1 ^ 2 = nx ^ 2 + ny ^ 2 := by
    have h := frame_coords_sum_sq hu nVec; rw [hnu, hnup] at h; exact h.symm
  have hnxny : nx ^ 2 + ny ^ 2 ≠ 0 := fun h0 ↦ hpq ((frame_point_eq_iff hu D.center p q).mpr
    ⟨by dsimp [nx, ny] at h0; nlinarith, by dsimp [nx, ny] at h0; nlinarith⟩)
  have hn_ne : n ≠ 0 := fun h0 ↦ hnxny (by rw [← hn_sq, h0]; simp)
  have hfin : Module.finrank ℝ (line[ℝ, p, q]).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair]; exact finrank_span_singleton (sub_ne_zero.mpr hpq)
  have hdot_eq (w : Plane) : dotProduct n (WithLp.ofLp w) =
      nx * ⟪w, u⟫ + ny * ⟪w, perpVec u⟫ := by
    have h1 : dotProduct n (WithLp.ofLp w) = ⟪nVec, w⟫ := by
      rw [inner_plane_eq]; simp [dotProduct, Fin.sum_univ_two, n]
    have h2 : ⟪nVec, w⟫ = nx * ⟪w, u⟫ + ny * ⟪w, perpVec u⟫ := by
      dsimp [nVec]
      simp only [inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial]
      rw [real_inner_comm u w, real_inner_comm (perpVec u) w]
    exact h1.trans h2
  have hL (x : Plane) : x ∈ line[ℝ, p, q] ↔ dotProduct n (WithLp.ofLp (x - p)) = 0 := by
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq, hdot_eq]
    have hxu : ⟪x - p, u⟫ = ⟪x - D.center, u⟫ - px := by
      rw [show x - p = (x - D.center) - (p - D.center) by abel, inner_sub_left]
    have hxy : ⟪x - p, perpVec u⟫ = ⟪x - D.center, perpVec u⟫ - py := by
      rw [show x - p = (x - D.center) - (p - D.center) by abel, inner_sub_left]
    constructor
    · rintro ⟨t, rfl⟩
      rw [AffineMap.lineMap_apply_module]
      have hsub : (1 - t) • p + t • q - p = t • ((q - D.center) - (p - D.center)) := by
        module
      have h1 : ⟪t • ((q - D.center) - (p - D.center)), u⟫ = t * (qx - px) := by
        rw [inner_smul_left, inner_sub_left]
        simp only [starRingEnd_apply, star_trivial]; rfl
      have h2 : ⟪t • ((q - D.center) - (p - D.center)), perpVec u⟫ = t * (qy - py) := by
        rw [inner_smul_left, inner_sub_left]
        simp only [starRingEnd_apply, star_trivial]; rfl
      rw [hsub, h1, h2]; dsimp [nx, ny]; ring
    · intro hd
      rw [hxu, hxy] at hd
      set t := (ny * (⟪x - D.center, u⟫ - px) - nx * (⟪x - D.center, perpVec u⟫ - py)) /
        (nx ^ 2 + ny ^ 2)
      refine ⟨t, ?_⟩
      rw [AffineMap.lineMap_apply_module, frame_point_eq_iff hu D.center]
      have hsub : (1 - t) • p + t • q - D.center =
          (1 - t) • (p - D.center) + t • (q - D.center) := by module
      have h1 : ⟪(1 - t) • (p - D.center) + t • (q - D.center), u⟫ = (1 - t) * px + t * qx := by
        rw [inner_add_left, inner_smul_left, inner_smul_left]
        simp only [starRingEnd_apply, star_trivial]; rfl
      have h2 : ⟪(1 - t) • (p - D.center) + t • (q - D.center), perpVec u⟫ =
          (1 - t) * py + t * qy := by
        rw [inner_add_left, inner_smul_left, inner_smul_left]
        simp only [starRingEnd_apply, star_trivial]; rfl
      have htm : t * (nx ^ 2 + ny ^ 2) =
          ny * (⟪x - D.center, u⟫ - px) - nx * (⟪x - D.center, perpVec u⟫ - py) :=
        div_mul_cancel₀ _ hnxny
      have ht1 : (1 - t) * px + t * qx = ⟪x - D.center, u⟫ := by
        apply mul_left_cancel₀ hnxny
        dsimp only [nx, ny] at htm hd ⊢
        linear_combination (qx - px) * htm - (py - qy) * hd
      have ht2 : (1 - t) * py + t * qy = ⟪x - D.center, perpVec u⟫ := by
        apply mul_left_cancel₀ hnxny
        dsimp only [nx, ny] at htm hd ⊢
        linear_combination (qy - py) * htm - (qx - px) * hd
      rw [hsub, h1, h2]
      exact ⟨ht1, ht2⟩
  rw [isTangent_of_normal_iff D hfin hn_ne hL, frame_quadEval2_invQuadForm hF hc nVec, hnu, hnup,
    hdot_eq]
  have hneg : ⟪D.center - p, u⟫ = -px ∧ ⟪D.center - p, perpVec u⟫ = -py := by
    rw [show D.center - p = -(p - D.center) by abel, inner_neg_left, inner_neg_left]
    exact ⟨rfl, rfl⟩
  rw [hneg.1, hneg.2]
  have hsq : (nx * -px + ny * -py) ^ 2 = (nx * px + ny * py) ^ 2 := by ring
  rw [hsq]

end OrthonormalFrameHelpers

section Theorem71

private lemma poncelet_focus_area_formula_frame {S : EuclideanGeometry.Sphere Plane}
    {D : CentralConic} {T : Affine.Triangle ℝ Plane} (hT : IsInPonceletFamily S D T)
    (hF : D.IsFocus S.center) (hc : 0 < D.linearEccentricity) (i : Fin 3) :
    let R := S.radius
    let c := D.linearEccentricity
    let a := D.semiMajor
    let e := D.eccentricity
    let u := c⁻¹ • (S.center - D.center)
    let x := ⟪T.points i - D.center, u⟫
    let y := ⟪T.points i - D.center, perpVec u⟫
    (x - c) ^ 2 + y ^ 2 = R ^ 2 ∧
      0 < a + e * x ∧ 0 < 3 * a - e * x ∧
      T.volume = a * |(3 - e ^ 2) * a + 2 * e * x| *
        Real.sqrt ((3 * a - e * x) / (a + e * x)) := by
  intro R c a e u x y
  obtain ⟨_, _, hR⟩ := poncelet_sphere_params'' hT
  obtain ⟨hu, hFu⟩ := unit_vec_of_focus hF hc
  obtain ⟨ha_eq, _⟩ := axes_of_poncelet_focus hT hF
  have ha_pos : 0 < a := D.semiMajor_pos
  have hR_eq : R = 2 * a := by linarith [ha_eq]
  have he_eq : c = a * e := by
    have h1 : e = c / a := D.eccentricity_def
    rw [h1]; field_simp [ha_pos.ne']
  have hα : D.alpha = a ^ 2 := D.semiMajor_sq.symm
  have hβ : D.beta = a ^ 2 - c ^ 2 := by
    linarith [D.alpha_eq_beta_add_linearEccentricity_sq, hα]
  let p := T.points i
  let F' := Equiv.pointReflection D.center S.center
  have hpS_dist : dist p S.center = R := by
    have hm := T.mem_circumsphere i
    rwa [((isInPonceletFamily_iff S D T).mp hT).1, EuclideanGeometry.mem_sphere] at hm
  have hpO_coords : ⟪p - S.center, u⟫ = x - c ∧ ⟪p - S.center, perpVec u⟫ = y := by
    have h1 : p - S.center = (p - D.center) - c • u := by rw [← hFu]; abel
    have huu : ⟪u, u⟫ = 1 := by rw [inner_plane_eq]; linear_combination hu
    have huup : ⟪u, perpVec u⟫ = 0 := by
      rw [inner_plane_eq, perpVec_apply_zero, perpVec_apply_one]; ring
    constructor
    · rw [h1, inner_sub_left, inner_smul_left, huu]
      simp only [starRingEnd_apply, star_trivial]; change x - c * 1 = x - c; ring
    · rw [h1, inner_sub_left, inner_smul_left, huup]
      simp only [starRingEnd_apply, star_trivial]; change y - c * 0 = y; ring
  have hpS : (x - c) ^ 2 + y ^ 2 = R ^ 2 := by
    have hSc : S.center = D.center + c • u := by rw [← hFu]; abel
    have h := frame_dist_sq_sub hu p D.center c
    rw [← hSc, hpS_dist] at h; exact h.symm
  have hd1 : dist p S.center ^ 2 = 4 * a ^ 2 := by rw [hpS_dist, hR_eq]; ring
  have hd2 : dist p F' ^ 2 = 4 * a * (a + e * x) := by
    have hF'c : F' = D.center + (-c) • u := by
      dsimp [F']
      rw [Equiv.pointReflection_apply, vsub_eq_sub, vadd_eq_add, neg_smul, ← hFu]
      abel
    have h := frame_dist_sq_sub hu p D.center (-c)
    rw [← hF'c] at h
    have h1 : (x - -c) ^ 2 + y ^ 2 = (x - c) ^ 2 + y ^ 2 + 4 * c * x := by ring
    rw [h, h1, hpS, hR_eq, he_eq]; ring
  have haex_pos : 0 < a + e * x := by
    have hp_ne : p ≠ F' := fun heq ↦ by
      have hsub := (isCircumscribed_iff T D).mp ((isInPonceletFamily_iff S D T).mp hT).2
      have hF'_is : D.IsFocus F' := CentralConic.isFocus_pointReflection_center hF
      fin_cases i
      · exact focus_not_mem_of_isTangent hF'_is (sideline_two T ▸ hsub 2)
          (heq ▸ left_mem_affineSpan_pair _ _ _)
      · exact focus_not_mem_of_isTangent hF'_is (sideline_two T ▸ hsub 2)
          (heq ▸ right_mem_affineSpan_pair _ _ _)
      · exact focus_not_mem_of_isTangent hF'_is (sideline_one T ▸ hsub 1)
          (heq ▸ left_mem_affineSpan_pair _ _ _)
    have hpos : 0 < dist p F' ^ 2 := sq_pos_of_pos (dist_pos.mpr hp_ne)
    rw [hd2] at hpos; nlinarith
  have hE : D.beta * (quadEval2 D.quadForm (WithLp.ofLp (p - D.center)) - 1) =
      (3 * a - e * x) * (a + e * x) := by
    rw [frame_quadEval2_quadForm hF hc (p - D.center), hα, hβ]
    have hy2 : y ^ 2 = R ^ 2 - (x - c) ^ 2 := by linarith
    change (a ^ 2 - c ^ 2) / a ^ 2 * x ^ 2 + y ^ 2 - (a ^ 2 - c ^ 2) = _
    rw [hy2, hR_eq, he_eq]; field_simp [ha_pos.ne']; ring
  have hE_pos : 0 < (3 * a - e * x) * (a + e * x) := by
    rw [← hE]
    exact (CentralConic.mem_exteriorRegion_iff D p).mp (poncelet_triangle_vertex_properties hT i).1
  have h3a_pos : 0 < 3 * a - e * x := by nlinarith
  have hP : quadEval2 D.invQuadForm (WithLp.ofLp (p - S.center)) -
      (dotProduct (WithLp.ofLp (p - S.center)) (WithLp.ofLp (D.center - p))) ^ 2 =
      -4 * a ^ 3 * ((3 - e ^ 2) * a + 2 * e * x) := by
    rw [frame_quadEval2_invQuadForm hF hc (p - S.center), hpO_coords.1, hpO_coords.2, hα, hβ]
    have hdot : dotProduct (WithLp.ofLp (p - S.center)) (WithLp.ofLp (D.center - p)) =
        -((x - c) * x + y ^ 2) := by
      have h1 : dotProduct (WithLp.ofLp (p - S.center)) (WithLp.ofLp (D.center - p)) =
          -⟪p - S.center, p - D.center⟫ := by
        rw [inner_plane_eq]
        simp only [dotProduct, Fin.sum_univ_two, PiLp.sub_apply]
        ring
      have h2 : ⟪p - S.center, p - D.center⟫ = (x - c) * x + y ^ 2 := by
        rw [frame_inner_eq hu (p - S.center) (p - D.center), hpO_coords.1, hpO_coords.2]
        dsimp [x, y]; ring
      rw [h1, h2]
    rw [hdot, neg_sq]
    have hy2 : y ^ 2 = R ^ 2 - (x - c) ^ 2 := by linarith
    rw [hy2, hR_eq, he_eq]; ring
  have hsqrt : Real.sqrt ((3 * a - e * x) * (a + e * x)) / (a + e * x) =
      Real.sqrt ((3 * a - e * x) / (a + e * x)) := by
    rw [Real.sqrt_mul h3a_pos.le, Real.sqrt_div h3a_pos.le]
    have hsq : Real.sqrt (a + e * x) ≠ 0 := (Real.sqrt_pos.mpr haex_pos).ne'
    field_simp [haex_pos.ne', hsq]; rw [Real.sq_sqrt haex_pos.le]
  have huniv := poncelet_volume_universal hT hF i
  dsimp only at huniv
  have habs4 : |-4 * a ^ 3| = 4 * a ^ 3 := by
    rw [show (-4 : ℝ) * a ^ 3 = -(4 * a ^ 3) by ring, abs_neg, abs_of_pos (by positivity)]
  refine ⟨hpS, haex_pos, h3a_pos, ?_⟩
  rw [huniv, hP, hE, hd1, hd2, ← hsqrt, abs_mul, habs4]
  dsimp [a]; field_simp [ha_pos.ne', haex_pos.ne']

private lemma eccentricity_pos_of_focus {D : CentralConic} (hc : 0 < D.linearEccentricity) :
    0 < D.eccentricity := by
  rw [D.eccentricity_def]; exact div_pos hc D.semiMajor_pos

/-- Exact polynomial identity for the maximal area when `D.IsFocus S.center`. -/
private lemma focus_max_sq_sub_vol_sq {S : EuclideanGeometry.Sphere Plane} {D : CentralConic}
    {T : Affine.Triangle ℝ Plane} (hT : IsInPonceletFamily S D T)
    (hF : D.IsFocus S.center) (hc : 0 < D.linearEccentricity) (i : Fin 3) :
    let a := D.semiMajor
    let e := D.eccentricity
    let M := a ^ 2 * Real.sqrt (1 + e) * (3 - e) ^ (3 / 2 : ℝ)
    let u := D.linearEccentricity⁻¹ • (S.center - D.center)
    let x := ⟪T.points i - D.center, u⟫
    M ^ 2 - T.volume ^ 2 =
      4 * a ^ 2 * e ^ 3 * (x - a) ^ 2 * (x - (D.linearEccentricity - S.radius)) / (a + e * x) := by
  intro a e M u x
  obtain ⟨_, haex, h3a, hvol⟩ := poncelet_focus_area_formula_frame hT hF hc i
  obtain ⟨ha_eq, _⟩ := axes_of_poncelet_focus hT hF
  have ha_pos : 0 < a := D.semiMajor_pos
  have he_pos : 0 < e := eccentricity_pos_of_focus hc
  have he_lt3 : e < 3 := by
    have h2c3 := poncelet_focus_circumradius_ineq hT hF
    dsimp [e]; rw [D.eccentricity_def, div_lt_iff₀ ha_pos]; linarith [ha_eq]
  have hM_sq : M ^ 2 = a ^ 4 * (1 + e) * (3 - e) ^ 3 := by
    dsimp [M]
    rw [rpow_three_halves (by linarith : (0 : ℝ) ≤ 3 - e)]
    have h1 : (a ^ 2 * Real.sqrt (1 + e) * ((3 - e) * Real.sqrt (3 - e))) ^ 2 =
        a ^ 4 * (Real.sqrt (1 + e)) ^ 2 * (3 - e) ^ 2 * (Real.sqrt (3 - e)) ^ 2 := by ring
    rw [h1, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]; ring
  have hV_sq : T.volume ^ 2 =
      a ^ 2 * ((3 - e ^ 2) * a + 2 * e * x) ^ 2 * (3 * a - e * x) / (a + e * x) := by
    rw [hvol, mul_pow, mul_pow, sq_abs, Real.sq_sqrt (div_nonneg h3a.le haex.le)]; ring
  have hc_eq : D.linearEccentricity = a * e := by
    have h1 : e = D.linearEccentricity / a := D.eccentricity_def
    rw [h1]; field_simp [ha_pos.ne']
  have hR_eq : S.radius = 2 * a := by linarith [ha_eq]
  have haex' : a + e * x ≠ 0 := haex.ne'
  rw [hM_sq, hV_sq, hc_eq, hR_eq]; field_simp [haex']; ring

/-- Exact polynomial identity for the minimal area when `D.IsFocus S.center` and `D.IsEllipse`. -/
private lemma focus_vol_sq_sub_min_sq {S : EuclideanGeometry.Sphere Plane} {D : CentralConic}
    {T : Affine.Triangle ℝ Plane} (hT : IsInPonceletFamily S D T)
    (hF : D.IsFocus S.center) (hc : 0 < D.linearEccentricity) (hEll : D.IsEllipse) (i : Fin 3) :
    let a := D.semiMajor
    let e := D.eccentricity
    let m := a ^ 2 * Real.sqrt (1 - e) * (3 + e) ^ (3 / 2 : ℝ)
    let u := D.linearEccentricity⁻¹ • (S.center - D.center)
    let x := ⟪T.points i - D.center, u⟫
    T.volume ^ 2 - m ^ 2 =
      4 * a ^ 2 * e ^ 3 * (x + a) ^ 2 * ((D.linearEccentricity + S.radius) - x) / (a + e * x) := by
  intro a e m u x
  obtain ⟨_, haex, h3a, hvol⟩ := poncelet_focus_area_formula_frame hT hF hc i
  obtain ⟨ha_eq, _⟩ := axes_of_poncelet_focus hT hF
  have ha_pos : 0 < a := D.semiMajor_pos
  have he_pos : 0 < e := eccentricity_pos_of_focus hc
  have he_lt1 : e < 1 := by
    have hβ : 0 < D.beta := (D.isEllipse_iff).mp hEll
    have hc2 : D.linearEccentricity ^ 2 < a ^ 2 := by
      linarith [D.alpha_eq_beta_add_linearEccentricity_sq, D.semiMajor_sq]
    dsimp [e]; rw [D.eccentricity_def, div_lt_one ha_pos]; nlinarith [hc, ha_pos]
  have hm_sq : m ^ 2 = a ^ 4 * (1 - e) * (3 + e) ^ 3 := by
    dsimp [m]
    rw [rpow_three_halves (by linarith : (0 : ℝ) ≤ 3 + e)]
    have h1 : (a ^ 2 * Real.sqrt (1 - e) * ((3 + e) * Real.sqrt (3 + e))) ^ 2 =
        a ^ 4 * (Real.sqrt (1 - e)) ^ 2 * (3 + e) ^ 2 * (Real.sqrt (3 + e)) ^ 2 := by ring
    rw [h1, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]; ring
  have hV_sq : T.volume ^ 2 =
      a ^ 2 * ((3 - e ^ 2) * a + 2 * e * x) ^ 2 * (3 * a - e * x) / (a + e * x) := by
    rw [hvol, mul_pow, mul_pow, sq_abs, Real.sq_sqrt (div_nonneg h3a.le haex.le)]; ring
  have hc_eq : D.linearEccentricity = a * e := by
    have h1 : e = D.linearEccentricity / a := D.eccentricity_def
    rw [h1]; field_simp [ha_pos.ne']
  have hR_eq : S.radius = 2 * a := by linarith [ha_eq]
  have haex' : a + e * x ≠ 0 := haex.ne'
  rw [hm_sq, hV_sq, hc_eq, hR_eq]; field_simp [haex']; ring

/-- Coordinate-free maximal area theorem when the circumcenter coincides with a focus of `D`
(holds for both ellipses and hyperbolas). -/
theorem thm_7_1_max_of_focus {S : EuclideanGeometry.Sphere Plane} {D : CentralConic}
    {T : Affine.Triangle ℝ Plane} (hT : IsInPonceletFamily S D T)
    (hF : D.IsFocus S.center) (hc : 0 < D.linearEccentricity) :
    let a := D.semiMajor
    let e := D.eccentricity
    let F' := Equiv.pointReflection D.center S.center
    let M := a ^ 2 * Real.sqrt (1 + e) * (3 - e) ^ (3 / 2 : ℝ)
    T.volume ≤ M ∧
      (T.volume = M ↔ ∃ i : Fin 3, ∀ p ∈ S, dist (T.points i) F' ≤ dist p F') ∧
      (T.volume = M ↔
        IsSymmetricWrtFocalAxis D T ∧ ∃ i : Fin 3, ∀ p ∈ S, dist (T.points i) F' ≤ dist p F') ∧
      (D.IsHyperbola → (T.volume = M ↔ IsSymmetricWrtFocalAxis D T)) := by
  intro a e F' M
  obtain ⟨_, _, hR⟩ := poncelet_sphere_params'' hT
  obtain ⟨ha_eq, _⟩ := axes_of_poncelet_focus hT hF
  obtain ⟨hu, hFu⟩ := unit_vec_of_focus hF hc
  let c := D.linearEccentricity; let R := S.radius
  let u := c⁻¹ • (S.center - D.center)
  have ha_pos : 0 < a := D.semiMajor_pos
  have he_pos : 0 < e := eccentricity_pos_of_focus hc
  have he_lt3 : e < 3 := by
    have h2c3 := poncelet_focus_circumradius_ineq hT hF
    dsimp [e]; rw [D.eccentricity_def, div_lt_iff₀ ha_pos]; linarith [ha_eq]
  have hM_pos : 0 < M := by
    dsimp [M]; rw [rpow_three_halves (by linarith : (0 : ℝ) ≤ 3 - e)]; positivity
  have hSc : S.center = D.center + c • u := by rw [← hFu]; abel
  have hF'c : F' = D.center + (-c) • u := by
    dsimp [F']; rw [Equiv.pointReflection_apply, vsub_eq_sub, vadd_eq_add, neg_smul, ← hFu]; abel
  have hclosest (p : Plane) (hpS : p ∈ S) :
      (∀ q ∈ S, dist p F' ≤ dist q F') ↔ ⟪p - D.center, u⟫ = c - R := by
    have hdist_sq (q : Plane) (hqS : q ∈ S) : dist q F' ^ 2 =
        R ^ 2 + 4 * c * ⟪q - D.center, u⟫ := by
      have hqR : dist q S.center = R := EuclideanGeometry.mem_sphere.mp hqS
      have hc1 : (⟪q - D.center, u⟫ - c) ^ 2 + ⟪q - D.center, perpVec u⟫ ^ 2 = R ^ 2 := by
        rw [← frame_dist_sq_sub hu q D.center c, ← hSc, hqR]
      have hc2 : (⟪q - D.center, u⟫ + c) ^ 2 + ⟪q - D.center, perpVec u⟫ ^ 2 = dist q F' ^ 2 := by
        have h := frame_dist_sq_sub hu q D.center (-c)
        rw [← hF'c] at h; linarith
      linarith
    have hp_ge (q : Plane) (hqS : q ∈ S) : c - R ≤ ⟪q - D.center, u⟫ := by
      have hqR : dist q S.center = R := EuclideanGeometry.mem_sphere.mp hqS
      have hc1 : (⟪q - D.center, u⟫ - c) ^ 2 + ⟪q - D.center, perpVec u⟫ ^ 2 = R ^ 2 := by
        rw [← frame_dist_sq_sub hu q D.center c, ← hSc, hqR]
      nlinarith [sq_nonneg ⟪q - D.center, perpVec u⟫]
    let p₀ : Plane := D.center + (c - R) • u
    have hp₀S : p₀ ∈ S := by
      rw [EuclideanGeometry.mem_sphere, dist_eq_norm]
      have hsub : p₀ - S.center = (-R) • u := by
        have h1 : S.center = D.center + c • u := by rw [← hFu]; abel
        rw [h1]; dsimp [p₀]; module
      have hnu : ‖u‖ = 1 := by
        have hsq : ‖u‖ ^ 2 = 1 := by rw [norm_sq_plane_eq]; exact hu
        nlinarith only [hsq, norm_nonneg u]
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hR, hnu, mul_one]
    have hp₀x : ⟪p₀ - D.center, u⟫ = c - R := by
      rw [show p₀ - D.center = (c - R) • u + (0 : ℝ) • perpVec u by dsimp [p₀]; simp]
      exact (frame_inner_comb hu (c - R) 0).1
    constructor
    · intro hmin
      have hsq : dist p F' ^ 2 ≤ dist p₀ F' ^ 2 :=
        (sq_le_sq₀ dist_nonneg dist_nonneg).mpr (hmin p₀ hp₀S)
      rw [hdist_sq p hpS, hdist_sq p₀ hp₀S, hp₀x] at hsq; nlinarith only [hsq, hp_ge p hpS, hc]
    · intro hx q hqS
      exact (sq_le_sq₀ dist_nonneg dist_nonneg).mp
        (by rw [hdist_sq p hpS, hdist_sq q hqS, hx]; nlinarith only [hp_ge q hqS, hc])
  have hle : T.volume ≤ M := by
    obtain ⟨hpS, haex, _, _⟩ := poncelet_focus_area_formula_frame hT hF hc 0
    have hid := focus_max_sq_sub_vol_sq hT hF hc 0
    dsimp only at hid
    have hx_ge : c - R ≤ ⟪T.points 0 - D.center, u⟫ := by
      nlinarith [sq_nonneg ⟪T.points 0 - D.center, perpVec u⟫]
    have hnn : 0 ≤ M ^ 2 - T.volume ^ 2 := by
      rw [hid]
      exact div_nonneg (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (by linarith)) haex.le
    exact (sq_le_sq₀ (triangle_volume_pos T).le hM_pos.le).mp (sub_nonneg.mp hnn)
  have heq_iff_x (i : Fin 3) :
      T.volume = M ↔ ⟪T.points i - D.center, u⟫ = a ∨ ⟪T.points i - D.center, u⟫ = c - R := by
    obtain ⟨hpS, haex, _, _⟩ := poncelet_focus_area_formula_frame hT hF hc i
    have hid := focus_max_sq_sub_vol_sq hT hF hc i
    dsimp only at hid
    constructor
    · intro hEq
      rw [hEq, sub_self] at hid
      have hnum : 4 * a ^ 2 * e ^ 3 * (⟪T.points i - D.center, u⟫ - a) ^ 2 *
          (⟪T.points i - D.center, u⟫ - (c - R)) = 0 :=
        (div_eq_zero_iff.mp hid.symm).resolve_right haex.ne'
      rcases mul_eq_zero.mp hnum with h1 | h2
      · rcases mul_eq_zero.mp h1 with hpos | hsq
        · exfalso; linarith [show (0 : ℝ) < 4 * a ^ 2 * e ^ 3 by positivity]
        · exact Or.inl (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq))
      · exact Or.inr (sub_eq_zero.mp h2)
    · rintro (h | h)
      · have h0 : M ^ 2 - T.volume ^ 2 = 0 := by rw [hid, h]; ring
        exact (sq_eq_sq₀ (triangle_volume_pos T).le hM_pos.le).mp (sub_eq_zero.mp h0).symm
      · have h0 : M ^ 2 - T.volume ^ 2 = 0 := by rw [hid, h]; ring
        exact (sq_eq_sq₀ (triangle_volume_pos T).le hM_pos.le).mp (sub_eq_zero.mp h0).symm
  have hmemS (i : Fin 3) : T.points i ∈ S := by
    have hm := T.mem_circumsphere i
    rwa [((isInPonceletFamily_iff S D T).mp hT).1] at hm
  have heq_imp_closest_sym (hEq : T.volume = M) :
      IsSymmetricWrtFocalAxis D T ∧ ∃ i : Fin 3, ∀ p ∈ S, dist (T.points i) F' ≤ dist p F' := by
    have hall (i : Fin 3) := (heq_iff_x i).mp hEq
    have hnot_all_a : ¬ ∀ i : Fin 3, ⟪T.points i - D.center, u⟫ = a := by
      intro ha_all
      have hy_sq (i : Fin 3) : ⟪T.points i - D.center, perpVec u⟫ ^ 2 = R ^ 2 - (a - c) ^ 2 := by
        have h := (poncelet_focus_area_formula_frame hT hF hc i).1
        rw [ha_all i] at h; linarith
      have hy01 := sq_eq_sq_iff_eq_or_eq_neg.mp ((hy_sq 0).trans (hy_sq 1).symm)
      have hy02 := sq_eq_sq_iff_eq_or_eq_neg.mp ((hy_sq 0).trans (hy_sq 2).symm)
      rcases hy01 with h01 | h01
      · exact vertices_ne T (by decide : (0 : Fin 3) ≠ 1)
          ((frame_point_eq_iff hu D.center _ _).mpr ⟨(ha_all 0).trans (ha_all 1).symm, h01⟩)
      · rcases hy02 with h02 | h02
        · exact vertices_ne T (by decide : (0 : Fin 3) ≠ 2)
            ((frame_point_eq_iff hu D.center _ _).mpr ⟨(ha_all 0).trans (ha_all 2).symm, h02⟩)
        · exact vertices_ne T (by decide : (1 : Fin 3) ≠ 2)
            ((frame_point_eq_iff hu D.center _ _).mpr
              ⟨(ha_all 1).trans (ha_all 2).symm, by linarith only [h01, h02]⟩)
    have hex_min : ∃ i : Fin 3, ⟪T.points i - D.center, u⟫ = c - R := by
      by_contra hno; push Not at hno
      exact hnot_all_a (fun i ↦ (hall i).resolve_right (hno i))
    obtain ⟨i₀, hi₀⟩ := hex_min
    have hclosest_i₀ : ∀ p ∈ S, dist (T.points i₀) F' ≤ dist p F' :=
      (hclosest (T.points i₀) (hmemS i₀)).mpr hi₀
    have hy_i₀ : ⟪T.points i₀ - D.center, perpVec u⟫ = 0 := by
      have h := (poncelet_focus_area_formula_frame hT hF hc i₀).1
      rw [hi₀] at h; nlinarith
    have hother_a {j : Fin 3} (hj : j ≠ i₀) : ⟪T.points j - D.center, u⟫ = a := by
      rcases hall j with h | h
      · exact h
      · exfalso
        have hy_j : ⟪T.points j - D.center, perpVec u⟫ = 0 := by
          have h1 := (poncelet_focus_area_formula_frame hT hF hc j).1
          rw [h] at h1; nlinarith
        exact vertices_ne T hj ((frame_point_eq_iff hu D.center _ _).mpr
          ⟨h.trans hi₀.symm, hy_j.trans hy_i₀.symm⟩)
    rw [isSymmetricWrtFocalAxis_iff_of_focus hF hc]
    let r := reflectAcrossAxis D.center (S.center - D.center)
    have hr_i₀ : r (T.points i₀) = T.points i₀ := by
      rw [frame_point_eq_iff hu D.center]
      have hr := reflectAcrossAxis_focal_coords hF hc (T.points i₀)
      dsimp only at hr; exact ⟨hr.1, by rw [hr.2, hy_i₀, neg_zero]⟩
    have hr_pair {j k : Fin 3} (hji : j ≠ i₀) (hki : k ≠ i₀) (hjk : j ≠ k) :
        r (T.points j) = T.points k := by
      have hxj := hother_a hji; have hxk := hother_a hki
      have hyj := (poncelet_focus_area_formula_frame hT hF hc j).1
      have hyk := (poncelet_focus_area_formula_frame hT hF hc k).1
      rw [hxj] at hyj; rw [hxk] at hyk
      have hysq : ⟪T.points j - D.center, perpVec u⟫ ^ 2 =
          ⟪T.points k - D.center, perpVec u⟫ ^ 2 := by linarith only [hyj, hyk]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hysq with h | h
      · exfalso; exact vertices_ne T hjk ((frame_point_eq_iff hu D.center _ _).mpr
          ⟨hxj.trans hxk.symm, h⟩)
      · rw [frame_point_eq_iff hu D.center]
        have hr := reflectAcrossAxis_focal_coords hF hc (T.points j)
        dsimp only at hr; exact ⟨hr.1.trans (hxj.trans hxk.symm), by linarith only [hr.2, h]⟩
    have hmap (j : Fin 3) : ∃ k : Fin 3, r (T.points j) = T.points k := by
      by_cases hj : j = i₀
      · exact ⟨i₀, hj ▸ hr_i₀⟩
      · obtain ⟨k, hki, hjk⟩ : ∃ k : Fin 3, k ≠ i₀ ∧ j ≠ k := by
          fin_cases i₀ <;> fin_cases j <;>
            first | exact absurd rfl hj | exact ⟨0, by decide⟩ |
              exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩
        exact ⟨k, hr_pair hj hki hjk⟩
    refine ⟨?_, ⟨i₀, hclosest_i₀⟩⟩
    ext q; simp only [Set.mem_image, Set.mem_range]; constructor
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
      obtain ⟨k, hk⟩ := hmap j; exact ⟨k, hk.symm⟩
    · rintro ⟨j, rfl⟩
      obtain ⟨k, hk⟩ := hmap j
      exact ⟨T.points k, ⟨k, rfl⟩, by rw [← hk, reflectAcrossAxis_focal_invol hF hc]⟩
  have hclosest_imp_eq :
      (∃ i : Fin 3, ∀ p ∈ S, dist (T.points i) F' ≤ dist p F') → T.volume = M := by
    rintro ⟨i, hi⟩
    exact (heq_iff_x i).mpr (Or.inr ((hclosest (T.points i) (hmemS i)).mp hi))
  refine ⟨hle, ⟨fun h ↦ (heq_imp_closest_sym h).2, hclosest_imp_eq⟩,
    ⟨heq_imp_closest_sym, fun h ↦ hclosest_imp_eq h.2⟩, fun hHyp ↦ ?_⟩
  constructor
  · intro hEq; exact (heq_imp_closest_sym hEq).1
  · intro hSym
    rw [isSymmetricWrtFocalAxis_iff_of_focus hF hc] at hSym
    obtain ⟨i, hi⟩ := involution_fixed_point_of_fin3 (reflectAcrossAxis_focal_invol hF hc) hSym
    have hy0 : ⟪T.points i - D.center, perpVec u⟫ = 0 := by
      have hr := (reflectAcrossAxis_focal_coords hF hc (T.points i)).2
      rw [hi] at hr; linarith only [hr]
    obtain ⟨hpS, _, h3a, _⟩ := poncelet_focus_area_formula_frame hT hF hc i
    rw [hy0] at hpS
    have hsq : (⟪T.points i - D.center, u⟫ - c) ^ 2 = R ^ 2 := by linarith only [hpS]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · exfalso
      have hx : ⟪T.points i - D.center, u⟫ = c + R := by linarith only [h]
      have he_gt1 : 1 < e := by
        have hβ : D.beta < 0 := (D.isHyperbola_iff).mp hHyp
        have hc2 : a ^ 2 < c ^ 2 := by
          linarith only [D.alpha_eq_beta_add_linearEccentricity_sq, D.semiMajor_sq, hβ]
        have hca : a < c := by nlinarith only [hc2, hc, ha_pos]
        change 1 < D.eccentricity; rw [D.eccentricity_def, one_lt_div ha_pos]; exact hca
      have hc_eq : c = a * e := by
        change D.linearEccentricity = D.semiMajor * D.eccentricity
        rw [D.eccentricity_def, mul_div_cancel₀ _ ha_pos.ne']
      have hR_eq : R = 2 * a := by linarith only [ha_eq]
      rw [hx, hc_eq, hR_eq] at h3a
      have hneg : 3 * a - e * (a * e + 2 * a) = a * (1 - e) * (3 + e) := by ring
      rw [hneg] at h3a
      have hlt0 : a * (1 - e) * (3 + e) < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ha_pos (sub_neg.mpr he_gt1))
          (by linarith only [he_gt1])
      linarith only [h3a, hlt0]
    · exact (heq_iff_x i).mpr (Or.inr (by linarith only [h]))

/-- Attainment of the maximal area when `D.IsFocus S.center`, provided
`S.radius ≠ D.linearEccentricity` (automatic for every ellipse; excludes only hyperbolas of
eccentricity `2`, where `D.center ∈ S`). -/
theorem thm_7_1_max_attained_of_focus {S : EuclideanGeometry.Sphere Plane} {D : CentralConic}
    (hPair : IsThreePonceletPair S D) (hF : D.IsFocus S.center)
    (hc : 0 < D.linearEccentricity) (hRc : S.radius ≠ D.linearEccentricity) :
    ∃ T : Affine.Triangle ℝ Plane, IsInPonceletFamily S D T ∧ IsSymmetricWrtFocalAxis D T ∧
      T.volume = D.semiMajor ^ 2 * Real.sqrt (1 + D.eccentricity) *
        (3 - D.eccentricity) ^ (3 / 2 : ℝ) := by
  obtain ⟨T₀, hT₀⟩ := (isThreePonceletPair_iff S D).mp hPair
  obtain ⟨_, _, hR⟩ := poncelet_sphere_params'' hT₀
  obtain ⟨ha_eq, _⟩ := axes_of_poncelet_focus hT₀ hF
  obtain ⟨hu, hFu⟩ := unit_vec_of_focus hF hc
  let c := D.linearEccentricity; let R := S.radius; let a := D.semiMajor
  let u := c⁻¹ • (S.center - D.center)
  have h2c3 : 2 * c < 3 * R := poncelet_focus_circumradius_ineq hT₀ hF
  have hα : D.alpha = R ^ 2 / 4 := by rw [← D.semiMajor_sq, ha_eq]; ring
  have hβ : D.beta = R ^ 2 / 4 - c ^ 2 := by
    linarith [D.alpha_eq_beta_add_linearEccentricity_sq, hα]
  let yB := Real.sqrt ((R + 2 * c) * (3 * R - 2 * c)) / 2
  have hyB_pos : 0 < yB := by
    dsimp [yB]; exact div_pos (Real.sqrt_pos.mpr (mul_pos (by linarith) (by linarith)))
      (by norm_num)
  have hyB_sq : yB ^ 2 = (R + 2 * c) * (3 * R - 2 * c) / 4 := by
    dsimp [yB]; rw [div_pow, Real.sq_sqrt (mul_nonneg (by linarith) (by linarith))]; ring
  let pA := D.center + (c - R) • u
  let pB := D.center + (R / 2) • u + yB • perpVec u
  let pC := D.center + (R / 2) • u + (-yB) • perpVec u
  have hcA : ⟪pA - D.center, u⟫ = c - R ∧ ⟪pA - D.center, perpVec u⟫ = 0 := by
    rw [show pA - D.center = (c - R) • u + (0 : ℝ) • perpVec u by dsimp [pA]; simp]
    exact frame_inner_comb hu (c - R) 0
  have hcB : ⟪pB - D.center, u⟫ = R / 2 ∧ ⟪pB - D.center, perpVec u⟫ = yB := by
    rw [show pB - D.center = (R / 2) • u + yB • perpVec u by dsimp [pB]; abel]
    exact frame_inner_comb hu (R / 2) yB
  have hcC : ⟪pC - D.center, u⟫ = R / 2 ∧ ⟪pC - D.center, perpVec u⟫ = -yB := by
    rw [show pC - D.center = (R / 2) • u + (-yB) • perpVec u by dsimp [pC]; abel]
    exact frame_inner_comb hu (R / 2) (-yB)
  have hmem (q : Plane) (hq : (⟪q - D.center, u⟫ - c) ^ 2 + ⟪q - D.center, perpVec u⟫ ^ 2 = R ^ 2) :
      q ∈ S := by
    rw [EuclideanGeometry.mem_sphere]
    have hsq : dist q S.center ^ 2 = R ^ 2 := by
      have hSc : S.center = D.center + c • u := by rw [← hFu]; abel
      rw [hSc, frame_dist_sq_sub hu q D.center c]; exact hq
    exact (sq_eq_sq₀ dist_nonneg hR.le).mp hsq
  have hpAS : pA ∈ S := hmem pA (by rw [hcA.1, hcA.2]; ring)
  have hpBS : pB ∈ S := hmem pB (by rw [hcB.1, hcB.2, hyB_sq]; ring)
  have hpCS : pC ∈ S := hmem pC (by rw [hcC.1, hcC.2, neg_sq, hyB_sq]; ring)
  have hAB : pA ≠ pB := fun h ↦ by
    have h0 := (frame_point_eq_iff hu D.center _ _).mp h |>.1
    rw [hcA.1, hcB.1] at h0; linarith
  have hAC : pA ≠ pC := fun h ↦ by
    have h0 := (frame_point_eq_iff hu D.center _ _).mp h |>.1
    rw [hcA.1, hcC.1] at h0; linarith
  have hBC : pB ≠ pC := fun h ↦ by
    have h1 := (frame_point_eq_iff hu D.center _ _).mp h |>.2
    rw [hcB.2, hcC.2] at h1; linarith
  let T := mkTri' hpAS hpBS hpCS hAB hAC hBC
  have hT_fam : IsInPonceletFamily S D T := by
    rw [isInPonceletFamily_iff]
    refine ⟨mkTri'_circumsphere hpAS hpBS hpCS hAB hAC hBC, (isCircumscribed_iff T D).mpr ?_⟩
    intro i; fin_cases i
    · change D.IsTangent (sideline T 0); rw [sideline_zero]; dsimp [T, mkTri']
      refine (frame_line_isTangent_iff hF hc hBC).mpr ?_
      rw [hcB.1, hcB.2, hcC.1, hcC.2, hα, hβ]
      have heq : R ^ 2 / 4 * (yB - -yB) ^ 2 + (R ^ 2 / 4 - c ^ 2) * (R / 2 - R / 2) ^ 2 =
          ((yB - -yB) * (R / 2) + (R / 2 - R / 2) * yB) ^ 2 := by ring
      have hsq : ((yB - -yB) * (R / 2) + (R / 2 - R / 2) * yB) ^ 2 = (yB * R) ^ 2 := by ring
      exact ⟨heq, by rw [heq, hsq]; exact pow_ne_zero 2 (mul_ne_zero hyB_pos.ne' hR.ne')⟩
    · change D.IsTangent (sideline T 1); rw [sideline_one]; dsimp [T, mkTri']
      refine (frame_line_isTangent_iff hF hc hAC.symm).mpr ?_
      rw [hcC.1, hcC.2, hcA.1, hcA.2, hα, hβ]
      have heq : R ^ 2 / 4 * (-yB - 0) ^ 2 + (R ^ 2 / 4 - c ^ 2) * (c - R - R / 2) ^ 2 =
          ((-yB - 0) * (R / 2) + (c - R - R / 2) * -yB) ^ 2 := by
        rw [show (-yB - 0) ^ 2 = yB ^ 2 by ring,
          show ((-yB - 0) * (R / 2) + (c - R - R / 2) * -yB) ^ 2 = yB ^ 2 * (R - c) ^ 2 by ring,
          hyB_sq]
        ring
      have hne : R - c ≠ 0 := sub_ne_zero.mpr hRc
      refine ⟨heq, ?_⟩
      rw [heq,
        show ((-yB - 0) * (R / 2) + (c - R - R / 2) * -yB) ^ 2 = yB ^ 2 * (R - c) ^ 2 by ring]
      exact mul_ne_zero (pow_ne_zero 2 hyB_pos.ne') (pow_ne_zero 2 hne)
    · change D.IsTangent (sideline T 2); rw [sideline_two]; dsimp [T, mkTri']
      refine (frame_line_isTangent_iff hF hc hAB).mpr ?_
      rw [hcA.1, hcA.2, hcB.1, hcB.2, hα, hβ]
      have heq : R ^ 2 / 4 * (0 - yB) ^ 2 + (R ^ 2 / 4 - c ^ 2) * (R / 2 - (c - R)) ^ 2 =
          ((0 - yB) * (c - R) + (R / 2 - (c - R)) * 0) ^ 2 := by
        rw [show (0 - yB) ^ 2 = yB ^ 2 by ring,
          show ((0 - yB) * (c - R) + (R / 2 - (c - R)) * 0) ^ 2 = yB ^ 2 * (R - c) ^ 2 by ring,
          hyB_sq]
        ring
      have hne : R - c ≠ 0 := sub_ne_zero.mpr hRc
      refine ⟨heq, ?_⟩
      rw [heq,
        show ((0 - yB) * (c - R) + (R / 2 - (c - R)) * 0) ^ 2 = yB ^ 2 * (R - c) ^ 2 by ring]
      exact mul_ne_zero (pow_ne_zero 2 hyB_pos.ne') (pow_ne_zero 2 hne)
  have hM_eq : T.volume =
      D.semiMajor ^ 2 * Real.sqrt (1 + D.eccentricity) * (3 - D.eccentricity) ^ (3 / 2 : ℝ) := by
    have hid := focus_max_sq_sub_vol_sq hT_fam hF hc 0
    have hp0 : T.points 0 = pA := rfl
    have hu_eq : D.linearEccentricity⁻¹ • (S.center - D.center) = u := rfl
    rw [hp0, hu_eq] at hid
    dsimp only at hid
    rw [hcA.1] at hid
    have hsub0 : (D.semiMajor ^ 2 * Real.sqrt (1 + D.eccentricity) *
        (3 - D.eccentricity) ^ (3 / 2 : ℝ)) ^ 2 - T.volume ^ 2 = 0 := by
      rw [hid]; ring
    have he_lt3 : D.eccentricity < 3 := by
      rw [D.eccentricity_def, div_lt_iff₀ D.semiMajor_pos]; linarith [ha_eq]
    have hM_nn : 0 ≤ D.semiMajor ^ 2 * Real.sqrt (1 + D.eccentricity) *
        (3 - D.eccentricity) ^ (3 / 2 : ℝ) := by
      rw [rpow_three_halves (by linarith : (0 : ℝ) ≤ 3 - D.eccentricity)]; positivity
    exact (sq_eq_sq₀ (triangle_volume_pos T).le hM_nn).mp (sub_eq_zero.mp hsub0).symm
  exact ⟨T, hT_fam, ((thm_7_1_max_of_focus hT_fam hF hc).2.2.1.mp hM_eq).1, hM_eq⟩

/-- When `D.IsFocus S.center` and `S.radius = D.linearEccentricity` (a hyperbola of eccentricity
`2`, so `D.center ∈ S`), no triangle in `P(S, D)` attains the maximal area supremum or is
symmetric with respect to the focal axis. -/
theorem thm_7_1_max_not_attained_at_eccentricity_two {S : EuclideanGeometry.Sphere Plane}
    {D : CentralConic} {T : Affine.Triangle ℝ Plane} (hT : IsInPonceletFamily S D T)
    (hF : D.IsFocus S.center) (hRc : S.radius = D.linearEccentricity) :
    T.volume < D.semiMajor ^ 2 * Real.sqrt (1 + D.eccentricity) *
        (3 - D.eccentricity) ^ (3 / 2 : ℝ) ∧ ¬ IsSymmetricWrtFocalAxis D T := by
  obtain ⟨_, _, hR⟩ := poncelet_sphere_params'' hT
  have hc : 0 < D.linearEccentricity := hRc ▸ hR
  obtain ⟨ha_eq, _⟩ := axes_of_poncelet_focus hT hF
  have hHyp : D.IsHyperbola := by
    rw [D.isHyperbola_iff]
    have hα : D.alpha = (D.linearEccentricity / 2) ^ 2 := by rw [← D.semiMajor_sq, ha_eq, hRc]
    have hβ : D.beta = -3 / 4 * D.linearEccentricity ^ 2 := by
      linarith [D.alpha_eq_beta_add_linearEccentricity_sq, hα]
    rw [hβ]; nlinarith [sq_pos_of_pos hc]
  have h71 := thm_7_1_max_of_focus hT hF hc
  dsimp only at h71
  have hne : T.volume ≠ D.semiMajor ^ 2 * Real.sqrt (1 + D.eccentricity) *
      (3 - D.eccentricity) ^ (3 / 2 : ℝ) := by
    intro hEq
    obtain ⟨i, hi⟩ := h71.2.1.mp hEq
    have hD_mem : D.center ∈ S := by
      rw [EuclideanGeometry.mem_sphere, dist_comm, D.dist_focus_center hF, hRc]
    have hle := hi D.center hD_mem
    obtain ⟨hu, hFu⟩ := unit_vec_of_focus hF hc
    let u := D.linearEccentricity⁻¹ • (S.center - D.center)
    let F' := Equiv.pointReflection D.center S.center
    have hF'c : dist D.center F' = D.linearEccentricity := by
      rw [dist_comm, D.dist_focus_center (CentralConic.isFocus_pointReflection_center hF)]
    have hpi : T.points i = D.center := by
      have hx : ⟪T.points i - D.center, u⟫ = 0 := by
        have h1 := (poncelet_focus_area_formula_frame hT hF hc i).1
        have h2 : dist (T.points i) F' ^ 2 ≤ dist D.center F' ^ 2 :=
          (sq_le_sq₀ dist_nonneg dist_nonneg).mpr hle
        have hF'p : dist (T.points i) F' ^ 2 =
            S.radius ^ 2 + 4 * D.linearEccentricity * ⟪T.points i - D.center, u⟫ := by
          have hF'c : F' = D.center + (-D.linearEccentricity) • u := by
            dsimp [F']
            rw [Equiv.pointReflection_apply, vsub_eq_sub, vadd_eq_add, neg_smul, ← hFu]; abel
          have hc1 : (⟪T.points i - D.center, u⟫ - D.linearEccentricity) ^ 2 +
              ⟪T.points i - D.center, perpVec u⟫ ^ 2 = S.radius ^ 2 := h1
          have hc2 := frame_dist_sq_sub hu (T.points i) D.center (-D.linearEccentricity)
          rw [← hF'c] at hc2
          linarith
        rw [hF'p, hF'c, hRc] at h2
        have h2cx : 0 ≤ 2 * D.linearEccentricity * ⟪T.points i - D.center, u⟫ := by
          rw [hRc] at h1
          nlinarith [sq_nonneg ⟪T.points i - D.center, u⟫,
            sq_nonneg ⟪T.points i - D.center, perpVec u⟫]
        nlinarith [hc]
      have hy : ⟪T.points i - D.center, perpVec u⟫ = 0 := by
        have h1 := (poncelet_focus_area_formula_frame hT hF hc i).1
        rw [hx, hRc] at h1; nlinarith
      exact (frame_point_eq_iff hu D.center _ _).mpr
        ⟨by rw [hx, sub_self, inner_zero_left], by rw [hy, sub_self, inner_zero_left]⟩
    have hsub := (isCircumscribed_iff T D).mp ((isInPonceletFamily_iff S D T).mp hT).2
    fin_cases i
    · exact not_isTangent_of_center_mem (sideline_two T ▸ hsub 2)
        (hpi ▸ left_mem_affineSpan_pair _ _ _)
    · exact not_isTangent_of_center_mem (sideline_two T ▸ hsub 2)
        (hpi ▸ right_mem_affineSpan_pair _ _ _)
    · exact not_isTangent_of_center_mem (sideline_one T ▸ hsub 1)
        (hpi ▸ left_mem_affineSpan_pair _ _ _)
  exact ⟨lt_of_le_of_ne h71.1 hne, fun hSym ↦ hne ((h71.2.2.2 hHyp).mpr hSym)⟩

private lemma focus_farthest_iff_coord {S : EuclideanGeometry.Sphere Plane} {D : CentralConic}
    (hF : D.IsFocus S.center) (hc : 0 < D.linearEccentricity) (hR : 0 < S.radius)
    {p : Plane} (hpS : p ∈ S) :
    let u := D.linearEccentricity⁻¹ • (S.center - D.center)
    let F' := Equiv.pointReflection D.center S.center
    (∀ q ∈ S, dist q F' ≤ dist p F') ↔
      ⟪p - D.center, u⟫ = D.linearEccentricity + S.radius := by
  intro u F'
  obtain ⟨hu, hFu⟩ := unit_vec_of_focus hF hc
  let c := D.linearEccentricity; let R := S.radius
  have hSc : S.center = D.center + c • u := by rw [← hFu]; abel
  have hF'c : F' = D.center + (-c) • u := by
    dsimp [F']; rw [Equiv.pointReflection_apply, vsub_eq_sub, vadd_eq_add, neg_smul, ← hFu]; abel
  have hdist_sq (q : Plane) (hqS : q ∈ S) : dist q F' ^ 2 = R ^ 2 + 4 * c * ⟪q - D.center, u⟫ := by
    have hqR : dist q S.center = R := EuclideanGeometry.mem_sphere.mp hqS
    have hc1 : (⟪q - D.center, u⟫ - c) ^ 2 + ⟪q - D.center, perpVec u⟫ ^ 2 = R ^ 2 := by
      rw [← frame_dist_sq_sub hu q D.center c, ← hSc, hqR]
    have hc2 : (⟪q - D.center, u⟫ + c) ^ 2 + ⟪q - D.center, perpVec u⟫ ^ 2 = dist q F' ^ 2 := by
      have h := frame_dist_sq_sub hu q D.center (-c)
      rw [← hF'c] at h; linarith only [h]
    linarith only [hc1, hc2]
  have hp_le (q : Plane) (hqS : q ∈ S) : ⟪q - D.center, u⟫ ≤ c + R := by
    have hqR : dist q S.center = R := EuclideanGeometry.mem_sphere.mp hqS
    have hc1 : (⟪q - D.center, u⟫ - c) ^ 2 + ⟪q - D.center, perpVec u⟫ ^ 2 = R ^ 2 := by
      rw [← frame_dist_sq_sub hu q D.center c, ← hSc, hqR]
    have hsq_le : (⟪q - D.center, u⟫ - c) ^ 2 ≤ R ^ 2 := by
      linarith only [hc1, sq_nonneg ⟪q - D.center, perpVec u⟫]
    linarith only [(abs_le_of_sq_le_sq' hsq_le hR.le).2]
  let p₀ : Plane := D.center + (c + R) • u
  have hp₀S : p₀ ∈ S := by
    rw [EuclideanGeometry.mem_sphere, dist_eq_norm]
    have hsub : p₀ - S.center = R • u := by rw [hSc]; dsimp [p₀]; module
    have hnu : ‖u‖ = 1 := by
      have hsq : ‖u‖ ^ 2 = 1 := by rw [norm_sq_plane_eq]; exact hu
      nlinarith only [hsq, norm_nonneg u]
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hR, hnu, mul_one]
  have hp₀x : ⟪p₀ - D.center, u⟫ = c + R := by
    rw [show p₀ - D.center = (c + R) • u + (0 : ℝ) • perpVec u by dsimp [p₀]; simp]
    exact (frame_inner_comb hu (c + R) 0).1
  constructor
  · intro hmax
    have hsq : dist p₀ F' ^ 2 ≤ dist p F' ^ 2 :=
      (sq_le_sq₀ dist_nonneg dist_nonneg).mpr (hmax p₀ hp₀S)
    rw [hdist_sq p hpS, hdist_sq p₀ hp₀S, hp₀x] at hsq
    nlinarith only [hsq, hp_le p hpS, hc]
  · intro hx q hqS
    exact (sq_le_sq₀ dist_nonneg dist_nonneg).mp
      (by rw [hdist_sq p hpS, hdist_sq q hqS, hx]; nlinarith only [hp_le q hqS, hc])

private lemma focus_min_eq_iff_x {S : EuclideanGeometry.Sphere Plane} {D : CentralConic}
    {T : Affine.Triangle ℝ Plane} (hT : IsInPonceletFamily S D T)
    (hF : D.IsFocus S.center) (hc : 0 < D.linearEccentricity) (hEll : D.IsEllipse) (i : Fin 3) :
    let u := D.linearEccentricity⁻¹ • (S.center - D.center)
    let m := D.semiMajor ^ 2 * Real.sqrt (1 - D.eccentricity) *
      (3 + D.eccentricity) ^ (3 / 2 : ℝ)
    T.volume = m ↔ ⟪T.points i - D.center, u⟫ = -D.semiMajor ∨
      ⟪T.points i - D.center, u⟫ = D.linearEccentricity + S.radius := by
  intro u m
  let a := D.semiMajor; let e := D.eccentricity
  let c := D.linearEccentricity; let R := S.radius
  have ha_pos : 0 < a := D.semiMajor_pos
  have he_pos : 0 < e := eccentricity_pos_of_focus hc
  have h3e : 0 ≤ 3 + e := by linarith only [he_pos]
  have hm_nn : 0 ≤ m := by
    dsimp [m]; rw [rpow_three_halves h3e]
    exact mul_nonneg (mul_nonneg (sq_nonneg a) (Real.sqrt_nonneg _))
      (mul_nonneg h3e (Real.sqrt_nonneg _))
  obtain ⟨_, haex, _, _⟩ := poncelet_focus_area_formula_frame hT hF hc i
  have hid := focus_vol_sq_sub_min_sq hT hF hc hEll i
  dsimp only at hid
  constructor
  · intro hEq
    rw [hEq, sub_self] at hid
    have hnum : 4 * a ^ 2 * e ^ 3 * (⟪T.points i - D.center, u⟫ + a) ^ 2 *
        ((c + R) - ⟪T.points i - D.center, u⟫) = 0 :=
      (div_eq_zero_iff.mp hid.symm).resolve_right haex.ne'
    rcases mul_eq_zero.mp hnum with h1 | h2
    · rcases mul_eq_zero.mp h1 with hpos | hsq
      · exfalso
        have hpos' : 0 < 4 * a ^ 2 * e ^ 3 :=
          mul_pos (mul_pos (by norm_num) (sq_pos_of_pos ha_pos)) (pow_pos he_pos 3)
        linarith only [hpos, hpos']
      · exact Or.inl (by linarith only [sq_eq_zero_iff.mp hsq])
    · exact Or.inr (by linarith only [h2])
  · rintro (h | h)
    · have h0 : T.volume ^ 2 - m ^ 2 = 0 := by rw [hid, h]; ring
      exact (sq_eq_sq₀ (triangle_volume_pos T).le hm_nn).mp (sub_eq_zero.mp h0)
    · have h0 : T.volume ^ 2 - m ^ 2 = 0 := by rw [hid, h]; ring
      exact (sq_eq_sq₀ (triangle_volume_pos T).le hm_nn).mp (sub_eq_zero.mp h0)

private lemma focus_min_eq_imp_far_sym {S : EuclideanGeometry.Sphere Plane} {D : CentralConic}
    {T : Affine.Triangle ℝ Plane} (hT : IsInPonceletFamily S D T)
    (hF : D.IsFocus S.center) (hc : 0 < D.linearEccentricity) (hEll : D.IsEllipse)
    (hEq : T.volume = D.semiMajor ^ 2 * Real.sqrt (1 - D.eccentricity) *
      (3 + D.eccentricity) ^ (3 / 2 : ℝ)) :
    let F' := Equiv.pointReflection D.center S.center
    IsSymmetricWrtFocalAxis D T ∧ ∃ i : Fin 3, ∀ p ∈ S, dist p F' ≤ dist (T.points i) F' := by
  intro F'
  obtain ⟨_, _, hR⟩ := poncelet_sphere_params'' hT
  obtain ⟨hu, _⟩ := unit_vec_of_focus hF hc
  let c := D.linearEccentricity; let R := S.radius; let a := D.semiMajor
  let u := c⁻¹ • (S.center - D.center)
  have hmemS (i : Fin 3) : T.points i ∈ S := by
    have hm := T.mem_circumsphere i
    rwa [((isInPonceletFamily_iff S D T).mp hT).1] at hm
  have hall (i : Fin 3) := (focus_min_eq_iff_x hT hF hc hEll i).mp hEq
  have hnot_all_na : ¬ ∀ i : Fin 3, ⟪T.points i - D.center, u⟫ = -a := by
    intro hna_all
    have hy_sq (i : Fin 3) : ⟪T.points i - D.center, perpVec u⟫ ^ 2 = R ^ 2 - (-a - c) ^ 2 := by
      have h := (poncelet_focus_area_formula_frame hT hF hc i).1
      rw [hna_all i] at h; linarith only [h]
    have hy01 := sq_eq_sq_iff_eq_or_eq_neg.mp ((hy_sq 0).trans (hy_sq 1).symm)
    have hy02 := sq_eq_sq_iff_eq_or_eq_neg.mp ((hy_sq 0).trans (hy_sq 2).symm)
    rcases hy01 with h01 | h01
    · exact vertices_ne T (by decide : (0 : Fin 3) ≠ 1)
        ((frame_point_eq_iff hu D.center _ _).mpr ⟨(hna_all 0).trans (hna_all 1).symm, h01⟩)
    · rcases hy02 with h02 | h02
      · exact vertices_ne T (by decide : (0 : Fin 3) ≠ 2)
          ((frame_point_eq_iff hu D.center _ _).mpr ⟨(hna_all 0).trans (hna_all 2).symm, h02⟩)
      · exact vertices_ne T (by decide : (1 : Fin 3) ≠ 2)
          ((frame_point_eq_iff hu D.center _ _).mpr
            ⟨(hna_all 1).trans (hna_all 2).symm, by linarith only [h01, h02]⟩)
  have hex_max : ∃ i : Fin 3, ⟪T.points i - D.center, u⟫ = c + R := by
    by_contra hno; push Not at hno
    exact hnot_all_na (fun i ↦ (hall i).resolve_right (hno i))
  obtain ⟨i₀, hi₀⟩ := hex_max
  have hfar_i₀ : ∀ p ∈ S, dist p F' ≤ dist (T.points i₀) F' :=
    (focus_farthest_iff_coord hF hc hR (hmemS i₀)).mpr hi₀
  have hy_i₀ : ⟪T.points i₀ - D.center, perpVec u⟫ = 0 := by
    have h := (poncelet_focus_area_formula_frame hT hF hc i₀).1
    rw [hi₀] at h; nlinarith only [h]
  have hother_na {j : Fin 3} (hj : j ≠ i₀) : ⟪T.points j - D.center, u⟫ = -a := by
    rcases hall j with h | h
    · exact h
    · exfalso
      have hy_j : ⟪T.points j - D.center, perpVec u⟫ = 0 := by
        have h1 := (poncelet_focus_area_formula_frame hT hF hc j).1
        rw [h] at h1; nlinarith only [h1]
      exact vertices_ne T hj ((frame_point_eq_iff hu D.center _ _).mpr
        ⟨h.trans hi₀.symm, hy_j.trans hy_i₀.symm⟩)
  rw [isSymmetricWrtFocalAxis_iff_of_focus hF hc]
  let r := reflectAcrossAxis D.center (S.center - D.center)
  have hr_i₀ : r (T.points i₀) = T.points i₀ := by
    rw [frame_point_eq_iff hu D.center]
    have hr := reflectAcrossAxis_focal_coords hF hc (T.points i₀)
    dsimp only at hr; exact ⟨hr.1, by rw [hr.2, hy_i₀, neg_zero]⟩
  have hr_pair {j k : Fin 3} (hji : j ≠ i₀) (hki : k ≠ i₀) (hjk : j ≠ k) :
      r (T.points j) = T.points k := by
    have hxj := hother_na hji; have hxk := hother_na hki
    have hyj := (poncelet_focus_area_formula_frame hT hF hc j).1
    have hyk := (poncelet_focus_area_formula_frame hT hF hc k).1
    rw [hxj] at hyj; rw [hxk] at hyk
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith only [hyj, hyk] :
        ⟪T.points j - D.center, perpVec u⟫ ^ 2 =
          ⟪T.points k - D.center, perpVec u⟫ ^ 2) with h | h
    · exfalso; exact vertices_ne T hjk ((frame_point_eq_iff hu D.center _ _).mpr
        ⟨hxj.trans hxk.symm, h⟩)
    · rw [frame_point_eq_iff hu D.center]
      have hr := reflectAcrossAxis_focal_coords hF hc (T.points j)
      dsimp only at hr; exact ⟨hr.1.trans (hxj.trans hxk.symm), by linarith only [hr.2, h]⟩
  have hmap (j : Fin 3) : ∃ k : Fin 3, r (T.points j) = T.points k := by
    by_cases hj : j = i₀
    · exact ⟨i₀, hj ▸ hr_i₀⟩
    · obtain ⟨k, hki, hjk⟩ : ∃ k : Fin 3, k ≠ i₀ ∧ j ≠ k := by
        fin_cases i₀ <;> fin_cases j <;>
          first | exact absurd rfl hj | exact ⟨0, by decide⟩ |
            exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩
      exact ⟨k, hr_pair hj hki hjk⟩
  refine ⟨?_, ⟨i₀, hfar_i₀⟩⟩
  ext q; simp only [Set.mem_image, Set.mem_range]; constructor
  · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
    obtain ⟨k, hk⟩ := hmap j; exact ⟨k, hk.symm⟩
  · rintro ⟨j, rfl⟩
    obtain ⟨k, hk⟩ := hmap j
    exact ⟨T.points k, ⟨k, rfl⟩, by rw [← hk, reflectAcrossAxis_focal_invol hF hc]⟩

/-- Coordinate-free minimal area theorem (repaired: ellipse case only) when the circumcenter
coincides with a focus of an ellipse `D`. -/
theorem thm_7_1_min_of_focus_ellipse {S : EuclideanGeometry.Sphere Plane} {D : CentralConic}
    {T : Affine.Triangle ℝ Plane} (hT : IsInPonceletFamily S D T)
    (hF : D.IsFocus S.center) (hc : 0 < D.linearEccentricity) (hEll : D.IsEllipse) :
    let a := D.semiMajor
    let e := D.eccentricity
    let F' := Equiv.pointReflection D.center S.center
    let M := a ^ 2 * Real.sqrt (1 + e) * (3 - e) ^ (3 / 2 : ℝ)
    let m := a ^ 2 * Real.sqrt (1 - e) * (3 + e) ^ (3 / 2 : ℝ)
    m ≤ T.volume ∧
      (T.volume = m ↔ ∃ i : Fin 3, ∀ p ∈ S, dist p F' ≤ dist (T.points i) F') ∧
      (T.volume = m ↔
        IsSymmetricWrtFocalAxis D T ∧ ∃ i : Fin 3, ∀ p ∈ S, dist p F' ≤ dist (T.points i) F') ∧
      (IsSymmetricWrtFocalAxis D T ↔ T.volume = M ∨ T.volume = m) := by
  intro a e F' M m
  obtain ⟨_, _, hR⟩ := poncelet_sphere_params'' hT
  let c := D.linearEccentricity; let R := S.radius
  let u := c⁻¹ • (S.center - D.center)
  have ha_pos : 0 < a := D.semiMajor_pos
  have he_pos : 0 < e := eccentricity_pos_of_focus hc
  have he_lt1 : e < 1 := by
    have hβ : 0 < D.beta := (D.isEllipse_iff).mp hEll
    have hc2 : c ^ 2 < a ^ 2 := by
      linarith only [D.alpha_eq_beta_add_linearEccentricity_sq, D.semiMajor_sq, hβ]
    change D.eccentricity < 1
    rw [D.eccentricity_def, div_lt_one ha_pos]; nlinarith only [hc2, hc, ha_pos]
  have h3e_p : 0 ≤ 3 + e := by linarith only [he_pos]
  have hm_nn : 0 ≤ m := by
    dsimp [m]; rw [rpow_three_halves h3e_p]
    exact mul_nonneg (mul_nonneg (sq_nonneg a) (Real.sqrt_nonneg _))
      (mul_nonneg h3e_p (Real.sqrt_nonneg _))
  have hge : m ≤ T.volume := by
    obtain ⟨hpS, haex, _, _⟩ := poncelet_focus_area_formula_frame hT hF hc 0
    have hid := focus_vol_sq_sub_min_sq hT hF hc hEll 0
    dsimp only at hid
    change (⟪T.points 0 - D.center, u⟫ - c) ^ 2 +
      ⟪T.points 0 - D.center, perpVec u⟫ ^ 2 = R ^ 2 at hpS
    have hsq_le : (⟪T.points 0 - D.center, u⟫ - c) ^ 2 ≤ R ^ 2 := by
      linarith only [hpS, sq_nonneg ⟪T.points 0 - D.center, perpVec u⟫]
    have hx_le : ⟪T.points 0 - D.center, u⟫ ≤ c + R :=
      by linarith only [(abs_le_of_sq_le_sq' hsq_le hR.le).2]
    have hnum_nn : 0 ≤ 4 * a ^ 2 * e ^ 3 * (⟪T.points 0 - D.center, u⟫ + a) ^ 2 *
        ((c + R) - ⟪T.points 0 - D.center, u⟫) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg a))
        (pow_nonneg he_pos.le 3)) (sq_nonneg _)) (sub_nonneg.mpr hx_le)
    have hnn : 0 ≤ T.volume ^ 2 - m ^ 2 := by
      dsimp only [m, a, e, c, R, u]; rw [hid]; exact div_nonneg hnum_nn haex.le
    exact (sq_le_sq₀ hm_nn (triangle_volume_pos T).le).mp (sub_nonneg.mp hnn)
  have hmemS (i : Fin 3) : T.points i ∈ S := by
    have hm := T.mem_circumsphere i
    rwa [((isInPonceletFamily_iff S D T).mp hT).1] at hm
  have hfar_imp_eq :
      (∃ i : Fin 3, ∀ p ∈ S, dist p F' ≤ dist (T.points i) F') → T.volume = m := by
    rintro ⟨i, hi⟩
    exact (focus_min_eq_iff_x hT hF hc hEll i).mpr
      (Or.inr ((focus_farthest_iff_coord hF hc hR (hmemS i)).mp hi))
  refine ⟨hge, ⟨fun h ↦ (focus_min_eq_imp_far_sym hT hF hc hEll h).2, hfar_imp_eq⟩,
    ⟨focus_min_eq_imp_far_sym hT hF hc hEll, fun h ↦ hfar_imp_eq h.2⟩, ?_⟩
  constructor
  · intro hSym
    rw [isSymmetricWrtFocalAxis_iff_of_focus hF hc] at hSym
    obtain ⟨i, hi⟩ := involution_fixed_point_of_fin3 (reflectAcrossAxis_focal_invol hF hc) hSym
    have hy0 : ⟪T.points i - D.center, perpVec u⟫ = 0 := by
      have hr := (reflectAcrossAxis_focal_coords hF hc (T.points i)).2
      rw [hi] at hr; linarith only [hr]
    have hpS := (poncelet_focus_area_formula_frame hT hF hc i).1
    rw [hy0] at hpS
    have hsq : (⟪T.points i - D.center, u⟫ - c) ^ 2 = R ^ 2 := by linarith only [hpS]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · right
      have hx : ⟪T.points i - D.center, u⟫ = c + R := by linarith only [h]
      exact (focus_min_eq_iff_x hT hF hc hEll i).mpr (Or.inr hx)
    · left
      have hid := focus_max_sq_sub_vol_sq hT hF hc i
      dsimp only at hid
      have hx : ⟪T.points i - D.center, u⟫ = c - R := by linarith only [h]
      rw [hx] at hid
      have h0 : M ^ 2 - T.volume ^ 2 = 0 := by rw [hid]; ring
      have h3e : 0 ≤ 3 - e := sub_nonneg.mpr (le_trans he_lt1.le (by norm_num))
      have hM_nn : 0 ≤ M := by
        dsimp [M]; rw [rpow_three_halves h3e]
        exact mul_nonneg (mul_nonneg (sq_nonneg a) (Real.sqrt_nonneg _))
          (mul_nonneg h3e (Real.sqrt_nonneg _))
      exact (sq_eq_sq₀ (triangle_volume_pos T).le hM_nn).mp (sub_eq_zero.mp h0).symm
  · rintro (hEqM | hEqm)
    · exact ((thm_7_1_max_of_focus hT hF hc).2.2.1.mp hEqM).1
    · exact (focus_min_eq_imp_far_sym hT hF hc hEll hEqm).1

/-- Attainment of the minimal area when `D.IsFocus S.center` and `D` is an ellipse. -/
theorem thm_7_1_min_attained_of_focus_ellipse {S : EuclideanGeometry.Sphere Plane}
    {D : CentralConic} (hPair : IsThreePonceletPair S D) (hF : D.IsFocus S.center)
    (hc : 0 < D.linearEccentricity) (hEll : D.IsEllipse) :
    ∃ T : Affine.Triangle ℝ Plane, IsInPonceletFamily S D T ∧ IsSymmetricWrtFocalAxis D T ∧
      T.volume = D.semiMajor ^ 2 * Real.sqrt (1 - D.eccentricity) *
        (3 + D.eccentricity) ^ (3 / 2 : ℝ) := by
  obtain ⟨T₀, hT₀⟩ := (isThreePonceletPair_iff S D).mp hPair
  obtain ⟨_, _, hR⟩ := poncelet_sphere_params'' hT₀
  obtain ⟨hu, hFu⟩ := unit_vec_of_focus hF hc
  let c := D.linearEccentricity; let R := S.radius
  let u := c⁻¹ • (S.center - D.center)
  let pA := D.center + (c + R) • u
  have hpAS : pA ∈ S := by
    rw [EuclideanGeometry.mem_sphere, dist_eq_norm]
    have hsub : pA - S.center = R • u := by
      have h1 : S.center = D.center + c • u := by rw [← hFu]; abel
      rw [h1]; dsimp [pA]; module
    have hnu : ‖u‖ = 1 := by
      have hsq : ‖u‖ ^ 2 = 1 := by rw [norm_sq_plane_eq]; exact hu
      nlinarith only [hsq, norm_nonneg u]
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hR, hnu, mul_one]
  obtain ⟨T, hT, hT0⟩ := poncelet_focus_ellipse_all_vertices hPair hF hEll pA hpAS
  have hid := focus_vol_sq_sub_min_sq hT hF hc hEll 0
  dsimp only at hid
  have hx0 : ⟪T.points 0 - D.center, u⟫ = c + R := by
    rw [hT0, show pA - D.center = (c + R) • u + (0 : ℝ) • perpVec u by dsimp [pA]; simp]
    exact (frame_inner_comb hu (c + R) 0).1
  rw [hx0] at hid
  have h0 : T.volume ^ 2 - (D.semiMajor ^ 2 * Real.sqrt (1 - D.eccentricity) *
      (3 + D.eccentricity) ^ (3 / 2 : ℝ)) ^ 2 = 0 := by rw [hid]; ring
  have he_lt1 : D.eccentricity < 1 := by
    have hβ : 0 < D.beta := (D.isEllipse_iff).mp hEll
    have hc2 : c ^ 2 < D.semiMajor ^ 2 := by
      linarith only [D.alpha_eq_beta_add_linearEccentricity_sq, D.semiMajor_sq, hβ]
    rw [D.eccentricity_def, div_lt_one D.semiMajor_pos]
    nlinarith only [hc2, hc, D.semiMajor_pos]
  have he_pos : 0 < D.eccentricity := D.eccentricity_def ▸ div_pos hc D.semiMajor_pos
  have h3e : 0 ≤ 3 + D.eccentricity := by linarith only [he_pos]
  have hm_nn : 0 ≤ D.semiMajor ^ 2 * Real.sqrt (1 - D.eccentricity) *
      (3 + D.eccentricity) ^ (3 / 2 : ℝ) := by
    rw [rpow_three_halves h3e]
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))
      (mul_nonneg h3e (Real.sqrt_nonneg _))
  have hm_eq : T.volume = D.semiMajor ^ 2 * Real.sqrt (1 - D.eccentricity) *
      (3 + D.eccentricity) ^ (3 / 2 : ℝ) :=
    (sq_eq_sq₀ (triangle_volume_pos T).le hm_nn).mp (sub_eq_zero.mp h0)
  exact ⟨T, hT, ((thm_7_1_min_of_focus_ellipse hT hF hc hEll).2.2.1.mp hm_eq).1, hm_eq⟩

/-- Counterexample to the unrepaired minimal-area claim for hyperbolas when `D.IsFocus S.center`:
at `R = 3/2, c = 1` (`e = 4/3`), the Poncelet family `P(S, D)` is nonempty and contains triangles
of arbitrarily small positive area, so no triangle achieves a minimum area. -/
theorem thm_7_1_min_fails_for_hyperbola :
    let R : ℝ := 3 / 2
    let c : ℝ := 1
    let S : EuclideanGeometry.Sphere Plane := { center := pt c 0, radius := R }
    let D := CentralConic.standardConic (R ^ 2 / 4) (R ^ 2 / 4 - c ^ 2)
      (by norm_num) (by norm_num)
    D.IsHyperbola ∧ D.IsFocus S.center ∧ 0 < D.linearEccentricity ∧
      IsThreePonceletPair S D ∧
      (∀ ε : ℝ, 0 < ε → ∃ T : Affine.Triangle ℝ Plane, IsInPonceletFamily S D T ∧ T.volume < ε) ∧
      (∀ T : Affine.Triangle ℝ Plane, IsInPonceletFamily S D T →
        ∃ T' : Affine.Triangle ℝ Plane, IsInPonceletFamily S D T' ∧ T'.volume < T.volume) := by
  intro R c S D
  have hα : (0 : ℝ) < R ^ 2 / 4 := by dsimp [R]; norm_num
  have hβ : R ^ 2 / 4 - c ^ 2 ≠ 0 := by dsimp [R, c]; norm_num
  have hβα : R ^ 2 / 4 - c ^ 2 ≤ R ^ 2 / 4 := by dsimp [R, c]; norm_num
  have hD_α : D.alpha = 9 / 16 := by rw [standardConic_alpha hα hβ hβα]; dsimp [R]; norm_num
  have hD_β : D.beta = -7 / 16 := by rw [standardConic_beta hα hβ hβα]; dsimp [R, c]; norm_num
  have hD_c : D.center = 0 := CentralConic.standardConic_center _ _ _ _
  have hHyp : D.IsHyperbola := by rw [D.isHyperbola_iff, hD_β]; norm_num
  have hF : D.IsFocus S.center := standardConic_isFocus hα hβ (by ring)
  have hc_val : D.linearEccentricity = 1 := by
    have hsq := D.linearEccentricity_sq; rw [hD_α, hD_β] at hsq
    nlinarith only [hsq, D.linearEccentricity_nonneg]
  have hc_pos : 0 < D.linearEccentricity := by linarith only [hc_val]
  let yB := Real.sqrt 35 / 4
  have hyB_pos : 0 < yB := by dsimp [yB]; positivity
  have hyB_sq : yB ^ 2 = 35 / 16 := by
    dsimp [yB]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  let pA := pt (-1 / 2) 0
  let pB := pt (3 / 4) yB
  let pC := pt (3 / 4) (-yB)
  have hmemS (p : Plane) (hp : (p 0 - 1) ^ 2 + p 1 ^ 2 = 9 / 4) : p ∈ S := by
    rw [EuclideanGeometry.mem_sphere]
    have hsq : dist p S.center ^ 2 = (3 / 2) ^ 2 := by
      rw [dist_sq_plane_eq]; simp only [S, c, pt_apply_zero, pt_apply_one, sub_zero]; linarith
    exact (sq_eq_sq₀ dist_nonneg (by norm_num)).mp hsq
  have hpAS : pA ∈ S := hmemS pA (by dsimp [pA]; norm_num)
  have hpBS : pB ∈ S :=
    hmemS pB (by dsimp [pB]; rw [pt_apply_zero, pt_apply_one, hyB_sq]; norm_num)
  have hpCS : pC ∈ S :=
    hmemS pC (by dsimp [pC]; rw [pt_apply_zero, pt_apply_one, neg_sq, hyB_sq]; norm_num)
  have hAB : pA ≠ pB := fun h ↦ by
    have h0 := congr_arg (· 0) h; simp [pA, pB] at h0; norm_num at h0
  have hAC : pA ≠ pC := fun h ↦ by
    have h0 := congr_arg (· 0) h; simp [pA, pC] at h0; norm_num at h0
  have hBC : pB ≠ pC := fun h ↦ by
    have h1 := congr_arg (· 1) h; simp [pB, pC] at h1; linarith
  let T₀ := mkTri' hpAS hpBS hpCS hAB hAC hBC
  have hPair : IsThreePonceletPair S D := by
    rw [isThreePonceletPair_iff]; refine ⟨T₀, (isInPonceletFamily_iff S D T₀).mpr ?_⟩
    refine ⟨mkTri'_circumsphere hpAS hpBS hpCS hAB hAC hBC, (isCircumscribed_iff T₀ D).mpr ?_⟩
    have hu_eq : D.linearEccentricity⁻¹ • (S.center - D.center) = pt 1 0 := by
      rw [hc_val, hD_c, sub_zero]; apply plane_ext <;> simp [S, c]
    have hperp_eq : perpVec (pt 1 0) = pt 0 1 := by apply plane_ext <;> simp [perpVec]
    have hcoord (p : Plane) :
        ⟪p - D.center, D.linearEccentricity⁻¹ • (S.center - D.center)⟫ = p 0 ∧
        ⟪p - D.center, perpVec (D.linearEccentricity⁻¹ • (S.center - D.center))⟫ = p 1 := by
      rw [hu_eq, hperp_eq, hD_c, sub_zero, inner_plane_eq, inner_plane_eq]
      simp only [pt_apply_zero, pt_apply_one]; exact ⟨by ring, by ring⟩
    intro i; fin_cases i
    · change D.IsTangent (sideline T₀ 0); rw [sideline_zero]; dsimp [T₀, mkTri']
      refine (frame_line_isTangent_iff hF hc_pos hBC).mpr ?_
      rw [(hcoord pB).1, (hcoord pB).2, (hcoord pC).1, (hcoord pC).2, hD_α, hD_β]
      simp only [pB, pC, pt_apply_zero, pt_apply_one]
      have heq : 9 / 16 * (yB - -yB) ^ 2 + -7 / 16 * (3 / 4 - 3 / 4) ^ 2 =
          ((yB - -yB) * (3 / 4) + (3 / 4 - 3 / 4) * yB) ^ 2 := by ring
      have hsq : ((yB - -yB) * (3 / 4) + (3 / 4 - 3 / 4) * yB) ^ 2 = (3 / 2 * yB) ^ 2 := by ring
      exact ⟨heq, by rw [heq, hsq]; exact pow_ne_zero 2 (mul_ne_zero (by norm_num) hyB_pos.ne')⟩
    · change D.IsTangent (sideline T₀ 1); rw [sideline_one]; dsimp [T₀, mkTri']
      refine (frame_line_isTangent_iff hF hc_pos hAC.symm).mpr ?_
      rw [(hcoord pC).1, (hcoord pC).2, (hcoord pA).1, (hcoord pA).2, hD_α, hD_β]
      simp only [pA, pC, pt_apply_zero, pt_apply_one]
      have heq : 9 / 16 * (-yB - 0) ^ 2 + -7 / 16 * (-1 / 2 - 3 / 4) ^ 2 =
          ((-yB - 0) * (3 / 4) + (-1 / 2 - 3 / 4) * -yB) ^ 2 := by
        rw [show (-yB - 0) ^ 2 = yB ^ 2 by ring,
          show ((-yB - 0) * (3 / 4) + (-1 / 2 - 3 / 4) * -yB) ^ 2 = yB ^ 2 / 4 by ring, hyB_sq]
        norm_num
      have hsq : ((-yB - 0) * (3 / 4) + (-1 / 2 - 3 / 4) * -yB) ^ 2 = (yB / 2) ^ 2 := by ring
      exact ⟨heq, by rw [heq, hsq]; exact pow_ne_zero 2 (div_ne_zero hyB_pos.ne' (by norm_num))⟩
    · change D.IsTangent (sideline T₀ 2); rw [sideline_two]; dsimp [T₀, mkTri']
      refine (frame_line_isTangent_iff hF hc_pos hAB).mpr ?_
      rw [(hcoord pA).1, (hcoord pA).2, (hcoord pB).1, (hcoord pB).2, hD_α, hD_β]
      simp only [pA, pB, pt_apply_zero, pt_apply_one]
      have heq : 9 / 16 * (0 - yB) ^ 2 + -7 / 16 * (3 / 4 - -1 / 2) ^ 2 =
          ((0 - yB) * (-1 / 2) + (3 / 4 - -1 / 2) * 0) ^ 2 := by
        rw [show (0 - yB) ^ 2 = yB ^ 2 by ring,
          show ((0 - yB) * (-1 / 2) + (3 / 4 - -1 / 2) * 0) ^ 2 = yB ^ 2 / 4 by ring, hyB_sq]
        norm_num
      have hsq : ((0 - yB) * (-1 / 2) + (3 / 4 - -1 / 2) * 0) ^ 2 = (yB / 2) ^ 2 := by ring
      exact ⟨heq, by rw [heq, hsq]; exact pow_ne_zero 2 (div_ne_zero hyB_pos.ne' (by norm_num))⟩
  have hsmall : ∀ ε : ℝ, 0 < ε →
      ∃ T : Affine.Triangle ℝ Plane, IsInPonceletFamily S D T ∧ T.volume < ε := by
    intro ε hε
    obtain ⟨E, hE_fin, _, hE_comp⟩ := poncelet_focus_hyperbola_exterior_arc_vertices hPair hF hHyp
    let x₀ : ℝ := -11 / 32
    let δ : ℝ := min (1 / 16) (ε / 16)
    have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
    let γ : ℝ → Plane := fun x ↦ pt x (Real.sqrt (9 / 4 - (x - 1) ^ 2))
    have hγ_inj : Function.Injective γ := fun x₁ x₂ h ↦ by
      have h0 := congr_arg (· 0) h; simpa [γ] using h0
    have hinf : (γ '' Set.Ioo (x₀ - δ) (x₀ + δ)).Infinite :=
      (Set.Ioo_infinite (by linarith)).image (fun _ _ _ _ h ↦ hγ_inj h)
    obtain ⟨p, ⟨x, hxI, rfl⟩, hpE_not⟩ := (hinf.sdiff hE_fin).nonempty
    have hx1 : -11 / 32 - δ < x := hxI.1
    have hx2 : x < -11 / 32 + δ := hxI.2
    have hδ1 : δ ≤ 1 / 16 := min_le_left _ _
    have hδε : δ ≤ ε / 16 := min_le_right _ _
    have hx_lo : -13 / 32 < x := by linarith only [hx1, hδ1]
    have hx_hi : -9 / 32 < 0 ∧ x < -9 / 32 := ⟨by norm_num, by linarith only [hx2, hδ1]⟩
    have hrad : 0 ≤ 9 / 4 - (x - 1) ^ 2 := by nlinarith only [hx_lo, hx_hi.2]
    have hpS : γ x ∈ S := hmemS (γ x) (by
      dsimp [γ]; rw [pt_apply_zero, pt_apply_one, Real.sq_sqrt hrad]; ring)
    have hpExt : γ x ∈ D.exteriorRegion := by
      rw [CentralConic.mem_exteriorRegion_iff, hD_β, standardConic_quadForm hα hβ, hD_c, sub_zero,
        quadEval2_apply]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, γ, pt_apply_zero,
        pt_apply_one, R, c, zero_mul, add_zero, zero_add]
      have hsq : Real.sqrt (9 / 4 - (x - 1) ^ 2) * (((3 / 2 : ℝ) ^ 2 / 4 - 1 ^ 2)⁻¹ *
          Real.sqrt (9 / 4 - (x - 1) ^ 2)) = -(16 / 7) * (9 / 4 - (x - 1) ^ 2) := by
        rw [show ((3 / 2 : ℝ) ^ 2 / 4 - 1 ^ 2)⁻¹ = -(16 / 7 : ℝ) by norm_num,
          show Real.sqrt (9 / 4 - (x - 1) ^ 2) * (-(16 / 7 : ℝ) * Real.sqrt (9 / 4 - (x - 1) ^ 2)) =
            -(16 / 7) * (Real.sqrt (9 / 4 - (x - 1) ^ 2)) ^ 2 by ring, Real.sq_sqrt hrad]
      rw [hsq, show (-7 / 16 : ℝ) * (x * (((3 / 2) ^ 2 / 4)⁻¹ * x) +
          -(16 / 7) * (9 / 4 - (x - 1) ^ 2) - 1) =
            (9 / 4 - 4 / 3 * x) * (3 / 4 + 4 / 3 * x) by ring]
      exact mul_pos (by linarith only [hx_hi.2]) (by linarith only [hx_lo])
    obtain ⟨T, hT, hT0⟩ := hE_comp (γ x) hpS hpExt hpE_not
    have hvol :=
      poncelet_focus_area_formula (R := 3 / 2) (c := 1) (by norm_num) (by norm_num) hβ hT 0
    dsimp only at hvol
    have hTx : T.points 0 0 = x := by rw [hT0]; simp [γ]
    rw [hTx] at hvol
    have habs : |(3 - (1 / (3 / 2 / 2)) ^ 2) * (3 / 2 / 2) + 2 * (1 / (3 / 2 / 2)) * x| =
        8 / 3 * |x - x₀| := by
      rw [show (3 - (1 / (3 / 2 / 2)) ^ 2) * (3 / 2 / 2) + 2 * (1 / (3 / 2 / 2)) * x =
        8 / 3 * (x - x₀) by dsimp [x₀]; ring, abs_mul, abs_of_pos (by norm_num)]
    have hdx : |x - x₀| < ε / 16 := by
      change |x - (-11 / 32)| < ε / 16
      rw [abs_lt]; constructor <;> linarith only [hx1, hx2, hδε]
    have hrad_le : 3 - 4 * (1 / (3 / 2 / 2)) * x / (3 / 2 / 2 + 1 / (3 / 2 / 2) * x) ≤ 64 := by
      have hden1 : (3 / 2 / 2 + 1 / (3 / 2 / 2) * x : ℝ) ≠ 0 := by linarith only [hx_lo]
      have hden2 : (0 : ℝ) < 9 + x * 16 := by linarith only [hx_lo]
      have h1 : 3 - 4 * (1 / (3 / 2 / 2)) * x / (3 / 2 / 2 + 1 / (3 / 2 / 2) * x) =
          (27 - 16 * x) / (9 + x * 16) := by
        calc 3 - 4 * (1 / (3 / 2 / 2)) * x / (3 / 2 / 2 + 1 / (3 / 2 / 2) * x)
            = 3 * (3 / 2 / 2 + 1 / (3 / 2 / 2) * x) / (3 / 2 / 2 + 1 / (3 / 2 / 2) * x) -
                4 * (1 / (3 / 2 / 2)) * x / (3 / 2 / 2 + 1 / (3 / 2 / 2) * x) := by
              rw [mul_div_cancel_right₀ _ hden1]
          _ = (3 * (3 / 2 / 2 + 1 / (3 / 2 / 2) * x) - 4 * (1 / (3 / 2 / 2)) * x) /
                (3 / 2 / 2 + 1 / (3 / 2 / 2) * x) := (sub_div _ _ _).symm
          _ = (27 - 16 * x) / (9 + x * 16) := by rw [div_eq_div_iff hden1 hden2.ne']; ring
      rw [h1, div_le_iff₀ hden2]; linarith only [hx_lo]
    have hsq_le : Real.sqrt (3 - 4 * (1 / (3 / 2 / 2)) * x / (3 / 2 / 2 + 1 / (3 / 2 / 2) * x)) ≤
        8 :=
      calc Real.sqrt _ ≤ Real.sqrt 64 := Real.sqrt_le_sqrt hrad_le
        _ = 8 := by rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    refine ⟨T, hT, ?_⟩
    rw [hvol, habs]
    have h1 : 3 / 2 / 2 * (8 / 3 * |x - x₀|) *
        Real.sqrt (3 - 4 * (1 / (3 / 2 / 2)) * x / (3 / 2 / 2 + 1 / (3 / 2 / 2) * x)) ≤
        3 / 2 / 2 * (8 / 3 * |x - x₀|) * 8 := mul_le_mul_of_nonneg_left hsq_le (by positivity)
    linarith only [h1, hdx]
  exact ⟨hHyp, hF, hc_pos, hPair, hsmall, fun T _ ↦ hsmall T.volume (triangle_volume_pos T)⟩

end Theorem71

end Papers.arxiv_2603_28822
