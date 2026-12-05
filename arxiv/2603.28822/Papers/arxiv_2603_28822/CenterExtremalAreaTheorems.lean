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
# Section 7: Center-Circumscribed Extremal Area Theorems and Corollary 7.1

Formalizes Theorem `thm:7.2` (`eq:7.4`, `eq:7.5`) and Corollary `cor:7.1` of `arXiv:2603.28822v1`
under standard Lean axioms, together with explicit repairs and genuine-carrier counterexamples.
-/

public section

namespace Papers.arxiv_2603_28822

open Matrix EuclideanGeometry InnerProductSpace
open scoped RealInnerProductSpace

section OrthonormalFrameAndSymmetry

private noncomputable def perpVec (u : Plane) : Plane := pt (-u 1) (u 0)

@[simp] private lemma perpVec_apply_zero (u : Plane) : perpVec u 0 = -u 1 := by simp [perpVec]
@[simp] private lemma perpVec_apply_one (u : Plane) : perpVec u 1 = u 0 := by simp [perpVec]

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
  exact (T.circumsphere_unique_dist_eq.2 S ⟨by
    rw [T.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
      (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])]
    exact AffineSubspace.mem_top _ _ _,
    fun _ ⟨i, e⟩ ↦ e ▸ by fin_cases i <;> [exact hp; exact hq; exact hr]⟩).symm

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
  refine ⟨?_, by simp [u, smul_smul, mul_inv_cancel₀ hc.ne']⟩
  simp only [u, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]; field_simp [hc.ne']; linarith

private lemma frame_coords_sum_sq {u : Plane} (hu : u 0 ^ 2 + u 1 ^ 2 = 1) (v : Plane) :
    ⟪v, u⟫ ^ 2 + ⟪v, perpVec u⟫ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [inner_plane_eq, inner_plane_eq, perpVec_apply_zero, perpVec_apply_one]
  linear_combination (v 0 ^ 2 + v 1 ^ 2) * hu

private lemma frame_reconstruct {u : Plane} (hu : u 0 ^ 2 + u 1 ^ 2 = 1) (v : Plane) :
    ⟪v, u⟫ • u + ⟪v, perpVec u⟫ • perpVec u = v := by
  apply plane_ext <;>
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, perpVec_apply_zero, inner_plane_eq,
      perpVec_apply_one]
    first | linear_combination v 0 * hu | linear_combination v 1 * hu

private lemma frame_inner_comb {u : Plane} (hu : u 0 ^ 2 + u 1 ^ 2 = 1) (x y : ℝ) :
    ⟪x • u + y • perpVec u, u⟫ = x ∧ ⟪x • u + y • perpVec u, perpVec u⟫ = y := by
  rw [inner_plane_eq, inner_plane_eq]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, perpVec_apply_zero, perpVec_apply_one]
  exact ⟨by linear_combination x * hu, by linear_combination y * hu⟩

private lemma frame_point_eq_iff {u : Plane} (hu : u 0 ^ 2 + u 1 ^ 2 = 1) (M₀ p q : Plane) :
    p = q ↔ ⟪p - M₀, u⟫ = ⟪q - M₀, u⟫ ∧ ⟪p - M₀, perpVec u⟫ = ⟪q - M₀, perpVec u⟫ :=
  ⟨by rintro rfl; exact ⟨rfl, rfl⟩, fun ⟨hx, hy⟩ ↦ sub_left_inj.mp
    ((frame_reconstruct hu (p - M₀)).symm.trans (by rw [hx, hy, frame_reconstruct hu (q - M₀)]))⟩

private lemma frame_quadEval2_invQuadForm {D : CentralConic} {F : Plane} (hF : D.IsFocus F)
    (hc : 0 < D.linearEccentricity) (v : Plane) :
    let u := D.linearEccentricity⁻¹ • (F - D.center)
    quadEval2 D.invQuadForm (WithLp.ofLp v) =
      D.alpha * ⟪v, u⟫ ^ 2 + D.beta * ⟪v, perpVec u⟫ ^ 2 := by
  intro u; obtain ⟨hu, hFu⟩ := unit_vec_of_focus hF hc
  rw [show quadEval2 D.invQuadForm (WithLp.ofLp v) =
      D.beta * (v 0 ^ 2 + v 1 ^ 2) + ⟪v, F - D.center⟫ ^ 2 by
      rw [quadEval2_apply, D.invQuadForm_eq_of_focus hF, inner_plane_eq]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.sub_apply]; ring,
    show ⟪v, F - D.center⟫ = D.linearEccentricity * ⟪v, u⟫ by rw [hFu, inner_smul_right],
    ← frame_coords_sum_sq hu v]
  linear_combination ⟪v, u⟫ ^ 2 *
    (by linarith [D.alpha_eq_beta_add_linearEccentricity_sq] : D.beta + D.linearEccentricity ^ 2 =
      D.alpha)

private lemma frame_quadEval2_quadForm {D : CentralConic} {F : Plane} (hF : D.IsFocus F)
    (hc : 0 < D.linearEccentricity) (v : Plane) :
    let u := D.linearEccentricity⁻¹ • (F - D.center)
    D.beta * (quadEval2 D.quadForm (WithLp.ofLp v) - 1) =
      D.beta / D.alpha * ⟪v, u⟫ ^ 2 + ⟪v, perpVec u⟫ ^ 2 - D.beta := by
  intro u
  have hQ : D.quadForm = D.invQuadForm⁻¹ := by
    rw [CentralConic.invQuadForm_def, Matrix.nonsing_inv_nonsing_inv]
    exact isUnit_iff_ne_zero.mpr D.det_ne_zero
  have hq_adj : quadEval2 D.quadForm (WithLp.ofLp v) =
      quadEval2 D.invQuadForm (WithLp.ofLp (perpVec v)) / (D.alpha * D.beta) := by
    rw [hQ, Matrix.inv_def, Ring.inverse_eq_inv', D.alpha_mul_beta.symm,
      quadEval2_apply, quadEval2_apply]
    simp only [Matrix.smul_apply, smul_eq_mul, adjugate_fin_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, perpVec_apply_zero, perpVec_apply_one,
      D.invQuadForm_symm_entry]
    field_simp [D.alpha_ne_zero, D.beta_ne_zero]; ring
  rw [hq_adj, frame_quadEval2_invQuadForm hF hc (perpVec v),
    show ⟪perpVec v, u⟫ = -⟪v, perpVec u⟫ by
      simp only [inner_plane_eq, perpVec_apply_zero, perpVec_apply_one]; ring,
    show ⟪perpVec v, perpVec u⟫ = ⟪v, u⟫ by
      simp only [inner_plane_eq, perpVec_apply_zero, perpVec_apply_one]; ring, neg_sq]
  field_simp [D.alpha_ne_zero, D.beta_ne_zero]; ring

private lemma frame_line_isTangent_iff {D : CentralConic} {F : Plane} (hF : D.IsFocus F)
    (hc : 0 < D.linearEccentricity) {p q : Plane} (hpq : p ≠ q) :
    let u := D.linearEccentricity⁻¹ • (F - D.center)
    let px := ⟪p - D.center, u⟫; let py := ⟪p - D.center, perpVec u⟫
    let qx := ⟪q - D.center, u⟫; let qy := ⟪q - D.center, perpVec u⟫
    let nx := py - qy; let ny := qx - px
    D.IsTangent line[ℝ, p, q] ↔
      D.alpha * nx ^ 2 + D.beta * ny ^ 2 = (nx * px + ny * py) ^ 2 ∧
        D.alpha * nx ^ 2 + D.beta * ny ^ 2 ≠ 0 := by
  intro u px py qx qy nx ny; obtain ⟨hu, _⟩ := unit_vec_of_focus hF hc
  let nVec : Plane := nx • u + ny • perpVec u; let n : Fin 2 → ℝ := WithLp.ofLp nVec
  have hnu : ⟪nVec, u⟫ = nx := (frame_inner_comb hu nx ny).1
  have hnup : ⟪nVec, perpVec u⟫ = ny := (frame_inner_comb hu nx ny).2
  have hnxny : nx ^ 2 + ny ^ 2 ≠ 0 := fun h0 ↦ hpq ((frame_point_eq_iff hu D.center p q).mpr
    ⟨by dsimp [nx, ny] at h0; nlinarith, by dsimp [nx, ny] at h0; nlinarith⟩)
  have hn_ne : n ≠ 0 := fun h0 ↦ hnxny (by
    have h := frame_coords_sum_sq hu nVec; rw [hnu, hnup] at h
    have h0' : n 0 ^ 2 + n 1 ^ 2 = 0 := by simp [h0]
    exact h.trans h0')
  have hfin : Module.finrank ℝ (line[ℝ, p, q]).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair]; exact finrank_span_singleton (sub_ne_zero.mpr hpq)
  have hdot_eq (w : Plane) : dotProduct n (WithLp.ofLp w) = nx * ⟪w, u⟫ + ny * ⟪w, perpVec u⟫ := by
    rw [show dotProduct n (WithLp.ofLp w) = ⟪nVec, w⟫ by
      rw [inner_plane_eq]; simp [dotProduct, Fin.sum_univ_two, n]]
    dsimp [nVec]; simp only [inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial]
    rw [real_inner_comm u w, real_inner_comm (perpVec u) w]
  have hL (x : Plane) : x ∈ line[ℝ, p, q] ↔ dotProduct n (WithLp.ofLp (x - p)) = 0 := by
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq, hdot_eq]
    constructor
    · rintro ⟨t, rfl⟩
      rw [AffineMap.lineMap_apply_module,
        show (1 - t) • p + t • q - p = t • ((q - D.center) - (p - D.center)) by module]
      simp only [inner_smul_left, inner_sub_left, starRingEnd_apply, star_trivial]
      dsimp only [nx, ny, px, py, qx, qy]; simp only [inner_sub_left]; ring
    · intro hd
      have hxu : ⟪x - p, u⟫ = ⟪x - D.center, u⟫ - px := by
        rw [show x - p = (x - D.center) - (p - D.center) by abel, inner_sub_left]
      have hxy : ⟪x - p, perpVec u⟫ = ⟪x - D.center, perpVec u⟫ - py := by
        rw [show x - p = (x - D.center) - (p - D.center) by abel, inner_sub_left]
      rw [hxu, hxy] at hd
      set t := (ny * (⟪x - D.center, u⟫ - px) - nx * (⟪x - D.center, perpVec u⟫ - py)) /
        (nx ^ 2 + ny ^ 2)
      refine ⟨t, ?_⟩
      rw [AffineMap.lineMap_apply_module, frame_point_eq_iff hu D.center,
        show (1 - t) • p + t • q - D.center =
          (1 - t) • (p - D.center) + t • (q - D.center) by module]
      simp only [inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial]
      have htm : t * (nx ^ 2 + ny ^ 2) =
          ny * (⟪x - D.center, u⟫ - px) - nx * (⟪x - D.center, perpVec u⟫ - py) :=
        div_mul_cancel₀ _ hnxny
      change (1 - t) * px + t * qx = _ ∧ (1 - t) * py + t * qy = _
      refine ⟨mul_left_cancel₀ hnxny ?_, mul_left_cancel₀ hnxny ?_⟩ <;>
        dsimp only [nx, ny] at htm hd ⊢ <;>
        first | linear_combination (qx - px) * htm - (py - qy) * hd |
          linear_combination (qy - py) * htm - (qx - px) * hd
  rw [isTangent_of_normal_iff D hfin hn_ne hL, frame_quadEval2_invQuadForm hF hc nVec, hnu, hnup,
    hdot_eq, show ⟪D.center - p, u⟫ = -px by rw [show D.center - p = -(p - D.center) by abel,
      inner_neg_left],
    show ⟪D.center - p, perpVec u⟫ = -py by rw [show D.center - p = -(p - D.center) by abel,
      inner_neg_left],
    show (nx * -px + ny * -py) ^ 2 = (nx * px + ny * py) ^ 2 by ring]

private lemma involution_fixed_point_of_fin3 {r : Plane → Plane} (hr : ∀ p, r (r p) = p)
    {T : Affine.Triangle ℝ Plane} (hsym : r '' Set.range T.points = Set.range T.points) :
    ∃ i : Fin 3, r (T.points i) = T.points i := by
  have hmem (i : Fin 3) : ∃ j : Fin 3, r (T.points i) = T.points j :=
    let ⟨j, hj⟩ := hsym ▸ Set.mem_image_of_mem r (Set.mem_range_self i); ⟨j, hj.symm⟩
  obtain ⟨k, hk⟩ := hmem 0
  rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
  · exact ⟨0, hk⟩
  · obtain ⟨m, hm⟩ := hmem 2
    rcases (by fin_cases m <;> simp : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl
    · exact absurd (T.independent.injective (by rw [← hr (T.points 2), hm, hk]))
        (by decide : (2 : Fin 3) ≠ 1)
    · exact absurd (T.independent.injective (by rw [← hr (T.points 2), hm, ← hk, hr]))
        (by decide : (2 : Fin 3) ≠ 0)
    · exact ⟨2, hm⟩
  · obtain ⟨m, hm⟩ := hmem 1
    rcases (by fin_cases m <;> simp : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl
    · exact absurd (T.independent.injective (by rw [← hr (T.points 1), hm, hk]))
        (by decide : (1 : Fin 3) ≠ 2)
    · exact ⟨1, hm⟩
    · exact absurd (T.independent.injective (by rw [← hr (T.points 1), hm, ← hk, hr]))
        (by decide : (1 : Fin 3) ≠ 0)

private lemma reflectAcrossAxis_neg (M₀ v p : Plane) :
    reflectAcrossAxis M₀ (-v) p = reflectAcrossAxis M₀ v p := by
  rw [reflectAcrossAxis_def, reflectAcrossAxis_def, inner_neg_right, norm_neg]
  simp only [mul_neg, neg_div, neg_smul, smul_neg, neg_neg]

private lemma reflectAcrossAxis_axis_coords {D : CentralConic} {F : Plane} (hF : D.IsFocus F)
    (hc : 0 < D.linearEccentricity) (p : Plane) :
    let u := D.linearEccentricity⁻¹ • (F - D.center)
    let rf := reflectAcrossAxis D.center (F - D.center)
    let rm := reflectAcrossAxis D.center (pt (-(F 1 - D.center 1)) (F 0 - D.center 0))
    (⟪rf p - D.center, u⟫ = ⟪p - D.center, u⟫ ∧
      ⟪rf p - D.center, perpVec u⟫ = -⟪p - D.center, perpVec u⟫) ∧
    (⟪rm p - D.center, u⟫ = -⟪p - D.center, u⟫ ∧
      ⟪rm p - D.center, perpVec u⟫ = ⟪p - D.center, perpVec u⟫) := by
  intro u rf rm; obtain ⟨hu, hFu⟩ := unit_vec_of_focus hF hc
  let v := pt (-(F 1 - D.center 1)) (F 0 - D.center 0)
  have hv_eq : v = D.linearEccentricity • perpVec u := by
    apply plane_ext <;> simp [v, u, perpVec, mul_inv_cancel_left₀ hc.ne']
  have hnorm_f : ‖F - D.center‖ ^ 2 = D.linearEccentricity ^ 2 := by
    rw [← dist_eq_norm, D.dist_focus_center hF]
  have hnorm_m : ‖v‖ ^ 2 = D.linearEccentricity ^ 2 := by
    have hd : dist F D.center ^ 2 = D.linearEccentricity ^ 2 := by rw [D.dist_focus_center hF]
    rw [norm_sq_plane_eq]; rw [dist_sq_plane_eq] at hd
    simp only [v, pt_apply_zero, pt_apply_one]; linarith
  have hrf_eq : rf p - D.center = (2 * ⟪p - D.center, u⟫) • u - (p - D.center) := by
    dsimp [rf]; rw [reflectAcrossAxis_def, add_sub_cancel_left, hnorm_f, hFu, inner_smul_right,
      smul_smul, show 2 * (D.linearEccentricity * ⟪p - D.center, u⟫) / D.linearEccentricity ^ 2 *
        D.linearEccentricity = 2 * ⟪p - D.center, u⟫ by field_simp [hc.ne']]
  have hrm_eq : rm p - D.center = (2 * ⟪p - D.center, perpVec u⟫) • perpVec u - (p - D.center) := by
    change reflectAcrossAxis D.center v p - D.center = _
    rw [reflectAcrossAxis_def, add_sub_cancel_left, hnorm_m, hv_eq, inner_smul_right, smul_smul,
      show 2 * (D.linearEccentricity * ⟪p - D.center, perpVec u⟫) / D.linearEccentricity ^ 2 *
        D.linearEccentricity = 2 * ⟪p - D.center, perpVec u⟫ by field_simp [hc.ne']]
  have h1 : ⟪u, u⟫ = 1 := by rw [inner_plane_eq]; linear_combination hu
  have h2 : ⟪u, perpVec u⟫ = 0 := by
    rw [inner_plane_eq, perpVec_apply_zero, perpVec_apply_one]; ring
  have h2' : ⟪perpVec u, u⟫ = 0 := by rw [real_inner_comm, h2]
  have h3 : ⟪perpVec u, perpVec u⟫ = 1 := by
    rw [inner_plane_eq, perpVec_apply_zero, perpVec_apply_one]; linear_combination hu
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    simp only [hrf_eq, hrm_eq, inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial,
      h1, h2, h2', h3] <;> ring

private lemma frame_involution_of_coords {u : Plane} (hu : u 0 ^ 2 + u 1 ^ 2 = 1) (M₀ : Plane)
    {r : Plane → Plane} {sx sy : ℝ} (hsx : sx ^ 2 = 1) (hsy : sy ^ 2 = 1)
    (hrc : ∀ p, ⟪r p - M₀, u⟫ = sx * ⟪p - M₀, u⟫ ∧
      ⟪r p - M₀, perpVec u⟫ = sy * ⟪p - M₀, perpVec u⟫) (p : Plane) : r (r p) = p := by
  rw [frame_point_eq_iff hu M₀]
  exact ⟨by rw [(hrc (r p)).1, (hrc p).1, ← mul_assoc, ← sq, hsx, one_mul],
    by rw [(hrc (r p)).2, (hrc p).2, ← mul_assoc, ← sq, hsy, one_mul]⟩

private lemma frame_reflection_symm_of_fixed_vertex {S : EuclideanGeometry.Sphere Plane}
    {D : CentralConic} {T : Affine.Triangle ℝ Plane} {F : Plane}
    (hT : IsInPonceletFamily S D T) (hCenter : S.center = D.center)
    (hF : D.IsFocus F) (hc : 0 < D.linearEccentricity)
    {r : Plane → Plane} {sx sy : ℝ} (hsx : sx ^ 2 = 1) (hsy : sy ^ 2 = 1)
    (hrc : ∀ p, ⟪r p - D.center, D.linearEccentricity⁻¹ • (F - D.center)⟫ =
        sx * ⟪p - D.center, D.linearEccentricity⁻¹ • (F - D.center)⟫ ∧
      ⟪r p - D.center, perpVec (D.linearEccentricity⁻¹ • (F - D.center))⟫ =
        sy * ⟪p - D.center, perpVec (D.linearEccentricity⁻¹ • (F - D.center))⟫)
    {i₀ : Fin 3} (hfix : r (T.points i₀) = T.points i₀) :
    r '' Set.range T.points = Set.range T.points := by
  obtain ⟨_, _, hR⟩ := poncelet_sphere_params'' hT; obtain ⟨hu, _⟩ := unit_vec_of_focus hF hc
  let u := D.linearEccentricity⁻¹ • (F - D.center)
  have hinv := frame_involution_of_coords hu D.center hsx hsy hrc
  have hTeq := (isInPonceletFamily_iff S D T).mp hT
  have hrS (i : Fin 3) : r (T.points i) ∈ S := by
    have hm : T.points i ∈ S := hTeq.1 ▸ T.mem_circumsphere i
    rw [EuclideanGeometry.mem_sphere, hCenter] at hm ⊢
    have hs1 := (frame_coords_sum_sq hu (r (T.points i) - D.center)).symm
    have hs2 := (frame_coords_sum_sq hu (T.points i - D.center)).symm
    simp only [PiLp.sub_apply] at hs1 hs2; obtain ⟨h1, h2⟩ := hrc (T.points i)
    have hd2 : dist (r (T.points i)) D.center ^ 2 = dist (T.points i) D.center ^ 2 := by
      rw [dist_sq_plane_eq, dist_sq_plane_eq, hs1, hs2, h1, h2, mul_pow, mul_pow, hsx, hsy,
        one_mul, one_mul]
    exact ((sq_eq_sq₀ dist_nonneg dist_nonneg).mp hd2).trans hm
  have hne (i j : Fin 3) (hij : i ≠ j) : r (T.points i) ≠ r (T.points j) := fun heq ↦
    vertices_ne T hij (by simpa [hinv] using congr_arg r heq)
  let T' := mkTri' (hrS 0) (hrS 1) (hrS 2)
    (hne 0 1 (by decide)) (hne 0 2 (by decide)) (hne 1 2 (by decide))
  have hr_tan {p q : Plane} (hpq : p ≠ q) (htan : D.IsTangent line[ℝ, p, q]) :
      D.IsTangent line[ℝ, r p, r q] := by
    have hrpq : r p ≠ r q := fun heq ↦ hpq (by simpa [hinv] using congr_arg r heq)
    have htan' := (frame_line_isTangent_iff hF hc hpq).mp htan
    refine (frame_line_isTangent_iff hF hc hrpq).mpr ?_
    obtain ⟨hpx, hpy⟩ := hrc p; obtain ⟨hqx, hqy⟩ := hrc q; rw [hpx, hpy, hqx, hqy]
    set px := ⟪p - D.center, u⟫; set py := ⟪p - D.center, perpVec u⟫
    set qx := ⟪q - D.center, u⟫; set qy := ⟪q - D.center, perpVec u⟫
    rw [show D.alpha * (sy * py - sy * qy) ^ 2 + D.beta * (sx * qx - sx * px) ^ 2 =
        sy ^ 2 * (D.alpha * (py - qy) ^ 2) + sx ^ 2 * (D.beta * (qx - px) ^ 2) by ring,
      show ((sy * py - sy * qy) * (sx * px) + (sx * qx - sx * px) * (sy * py)) ^ 2 =
        sx ^ 2 * sy ^ 2 * ((py - qy) * px + (qx - px) * py) ^ 2 by ring, hsx, hsy]
    simpa only [one_mul] using htan'
  have hT' : IsInPonceletFamily S D T' := by
    rw [isInPonceletFamily_iff]
    refine ⟨mkTri'_circumsphere _ _ _ _ _ _, (isCircumscribed_iff T' D).mpr ?_⟩
    have hcirc := (isCircumscribed_iff T D).mp hTeq.2
    intro i; fin_cases i <;> dsimp [T', mkTri']
    · rw [sideline_zero]; exact hr_tan (vertices_ne T (by decide)) (sideline_zero T ▸ hcirc 0)
    · rw [sideline_one]; exact hr_tan (vertices_ne T (by decide)) (sideline_one T ▸ hcirc 1)
    · rw [sideline_two]; exact hr_tan (vertices_ne T (by decide)) (sideline_two T ▸ hcirc 2)
  have hmem' : T.points i₀ ∈ Set.range T'.points := ⟨i₀,
    (show T'.points i₀ = r (T.points i₀) by fin_cases i₀ <;> rfl).trans hfix⟩
  have hrange := poncelet_unique_triangle_at_vertex hT' hT hmem' ⟨i₀, rfl⟩
  conv_rhs => rw [← hrange]
  ext p; simp only [Set.mem_image, Set.mem_range]; constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, by fin_cases i <;> rfl⟩
  · rintro ⟨i, rfl⟩; exact ⟨T.points i, ⟨i, rfl⟩, by fin_cases i <;> rfl⟩

private lemma isSymmetricWrtAxis_iff_coord {S : EuclideanGeometry.Sphere Plane}
    {D : CentralConic} {T : Affine.Triangle ℝ Plane} {F : Plane}
    (hT : IsInPonceletFamily S D T) (hCenter : S.center = D.center)
    (hF : D.IsFocus F) (hc : 0 < D.linearEccentricity)
    {r : Plane → Plane} {sx sy : ℝ} (hsx : sx ^ 2 = 1) (hsy : sy ^ 2 = 1)
    (hrc : ∀ p, ⟪r p - D.center, D.linearEccentricity⁻¹ • (F - D.center)⟫ =
        sx * ⟪p - D.center, D.linearEccentricity⁻¹ • (F - D.center)⟫ ∧
      ⟪r p - D.center, perpVec (D.linearEccentricity⁻¹ • (F - D.center))⟫ =
        sy * ⟪p - D.center, perpVec (D.linearEccentricity⁻¹ • (F - D.center))⟫)
    (coord : Plane → ℝ)
    (hfix_iff : ∀ i : Fin 3, r (T.points i) = T.points i ↔ coord (T.points i) = 0) :
    r '' Set.range T.points = Set.range T.points ↔ ∃ i : Fin 3, coord (T.points i) = 0 := by
  have hinv := frame_involution_of_coords (unit_vec_of_focus hF hc).1 D.center hsx hsy hrc
  exact ⟨fun hSym ↦ let ⟨i₀, hi₀⟩ := involution_fixed_point_of_fin3 hinv hSym
      ⟨i₀, (hfix_iff i₀).mp hi₀⟩,
    fun ⟨i₀, h0⟩ ↦ frame_reflection_symm_of_fixed_vertex hT hCenter hF hc hsx hsy hrc
      ((hfix_iff i₀).mpr h0)⟩

private lemma isSymmetricWrtMinorAxis_iff_exists_x_zero {S : EuclideanGeometry.Sphere Plane}
    {D : CentralConic} {T : Affine.Triangle ℝ Plane} {F : Plane}
    (hT : IsInPonceletFamily S D T) (hCenter : S.center = D.center)
    (hF : D.IsFocus F) (hc : 0 < D.linearEccentricity) :
    IsSymmetricWrtMinorAxis D T ↔
      ∃ i : Fin 3, ⟪T.points i - D.center, D.linearEccentricity⁻¹ • (F - D.center)⟫ = 0 := by
  have hFne : F ≠ D.center := fun h ↦ by
    have hd := D.dist_focus_center hF; rw [h, dist_self] at hd; linarith
  let u := D.linearEccentricity⁻¹ • (F - D.center)
  let rm := reflectAcrossAxis D.center (pt (-(F 1 - D.center 1)) (F 0 - D.center 0))
  have hrc (p : Plane) : ⟪rm p - D.center, u⟫ = (-1) * ⟪p - D.center, u⟫ ∧
      ⟪rm p - D.center, perpVec u⟫ = 1 * ⟪p - D.center, perpVec u⟫ :=
    ⟨by linarith [(reflectAcrossAxis_axis_coords hF hc p).2.1],
      by linarith [(reflectAcrossAxis_axis_coords hF hc p).2.2]⟩
  rw [← isSymmetricWrtAxis_iff_coord hT hCenter hF hc (by norm_num) (by norm_num) hrc
    (fun p ↦ ⟪p - D.center, u⟫) (fun i ↦ by
      rw [frame_point_eq_iff (unit_vec_of_focus hF hc).1 D.center]
      exact ⟨fun h ↦ by linarith [h.1, (hrc (T.points i)).1],
        fun hx ↦ ⟨by linarith [(hrc (T.points i)).1], by linarith [(hrc (T.points i)).2]⟩⟩),
    isSymmetricWrtMinorAxis_iff]
  refine ⟨fun ⟨F', hF', _, hsym⟩ ↦ ?_, fun hsym ↦ ⟨F, hF, hFne, hsym⟩⟩
  rcases (D.isFocus_iff_eq_or_pointReflection hF).mp hF' with rfl | rfl
  · exact hsym
  · rw [show pt (-((Equiv.pointReflection D.center F) 1 - D.center 1))
        ((Equiv.pointReflection D.center F) 0 - D.center 0) =
        -pt (-(F 1 - D.center 1)) (F 0 - D.center 0) by
      apply plane_ext <;> simp [Equiv.pointReflection_apply]] at hsym
    simpa only [reflectAcrossAxis_neg] using hsym

private lemma isSymmetricWrtFocalAxis_iff_exists_y_zero {S : EuclideanGeometry.Sphere Plane}
    {D : CentralConic} {T : Affine.Triangle ℝ Plane} {F : Plane}
    (hT : IsInPonceletFamily S D T) (hCenter : S.center = D.center)
    (hF : D.IsFocus F) (hc : 0 < D.linearEccentricity) :
    IsSymmetricWrtFocalAxis D T ↔
      ∃ i : Fin 3,
        ⟪T.points i - D.center, perpVec (D.linearEccentricity⁻¹ • (F - D.center))⟫ = 0 := by
  have hFne : F ≠ D.center := fun h ↦ by
    have hd := D.dist_focus_center hF; rw [h, dist_self] at hd; linarith
  let u := D.linearEccentricity⁻¹ • (F - D.center)
  let rf := reflectAcrossAxis D.center (F - D.center)
  have hrc (p : Plane) : ⟪rf p - D.center, u⟫ = 1 * ⟪p - D.center, u⟫ ∧
      ⟪rf p - D.center, perpVec u⟫ = (-1) * ⟪p - D.center, perpVec u⟫ :=
    ⟨by linarith [(reflectAcrossAxis_axis_coords hF hc p).1.1],
      by linarith [(reflectAcrossAxis_axis_coords hF hc p).1.2]⟩
  rw [← isSymmetricWrtAxis_iff_coord hT hCenter hF hc (by norm_num) (by norm_num) hrc
    (fun p ↦ ⟪p - D.center, perpVec u⟫) (fun i ↦ by
      rw [frame_point_eq_iff (unit_vec_of_focus hF hc).1 D.center]
      exact ⟨fun h ↦ by linarith [h.2, (hrc (T.points i)).2],
        fun hy ↦ ⟨by linarith [(hrc (T.points i)).1], by linarith [(hrc (T.points i)).2]⟩⟩),
    isSymmetricWrtFocalAxis_iff]
  refine ⟨fun ⟨F', hF', _, hsym⟩ ↦ ?_, fun hsym ↦ ⟨F, hF, hFne, hsym⟩⟩
  rcases (D.isFocus_iff_eq_or_pointReflection hF).mp hF' with rfl | rfl
  · exact hsym
  · rw [show Equiv.pointReflection D.center F - D.center = -(F - D.center) by
      rw [Equiv.pointReflection_apply, vsub_eq_sub, vadd_eq_add]; abel] at hsym
    simpa only [reflectAcrossAxis_neg] using hsym

end OrthonormalFrameAndSymmetry

section CenterAreaIdentities

private lemma frame_dist_sq_sub {u : Plane} (hu : u 0 ^ 2 + u 1 ^ 2 = 1) (q M₀ : Plane) (t : ℝ) :
    dist q (M₀ + t • u) ^ 2 = (⟪q - M₀, u⟫ - t) ^ 2 + ⟪q - M₀, perpVec u⟫ ^ 2 := by
  have h1 : q - (M₀ + t • u) = (q - M₀) - t • u := by abel
  have huu : ⟪u, u⟫ = 1 := by rw [inner_plane_eq]; linear_combination hu
  have huup : ⟪u, perpVec u⟫ = 0 := by
    rw [inner_plane_eq, perpVec_apply_zero, perpVec_apply_one]; ring
  have h := frame_coords_sum_sq hu (q - (M₀ + t • u))
  rw [show ⟪q - (M₀ + t • u), u⟫ = ⟪q - M₀, u⟫ - t by
      rw [h1, inner_sub_left, inner_smul_left, huu, starRingEnd_apply, star_trivial, mul_one],
    show ⟪q - (M₀ + t • u), perpVec u⟫ = ⟪q - M₀, perpVec u⟫ by
      rw [h1, inner_sub_left, inner_smul_left, huup, starRingEnd_apply, star_trivial, mul_zero,
        sub_zero]] at h
  simp only [PiLp.sub_apply] at h; rw [dist_sq_plane_eq]; exact h.symm

private lemma center_alpha_beta_eq {S : EuclideanGeometry.Sphere Plane} {D : CentralConic}
    {T : Affine.Triangle ℝ Plane} (hT : IsInPonceletFamily S D T)
    (hCenter : S.center = D.center) :
    D.alpha = (S.radius ^ 2 + D.linearEccentricity ^ 2) ^ 2 / (4 * S.radius ^ 2) ∧
      D.beta = (S.radius ^ 2 - D.linearEccentricity ^ 2) ^ 2 / (4 * S.radius ^ 2) := by
  obtain ⟨hEll, ha, hb⟩ := isEllipse_and_axes_of_poncelet_center hT hCenter
  refine ⟨by rw [← D.semiMajor_sq, ha]; ring, ?_⟩
  have h1 : D.beta = |D.beta| := (abs_of_pos ((D.isEllipse_iff).mp hEll)).symm
  rw [h1, ← D.semiMinor_sq, hb, div_pow, sq_abs]; ring

private lemma poncelet_center_area_formula_frame {S : EuclideanGeometry.Sphere Plane}
    {D : CentralConic} {T : Affine.Triangle ℝ Plane} (hT : IsInPonceletFamily S D T)
    (hCenter : S.center = D.center) {F : Plane} (hF : D.IsFocus F)
    (hc : 0 < D.linearEccentricity) (i : Fin 3) :
    let R := S.radius; let c := D.linearEccentricity; let u := c⁻¹ • (F - D.center)
    let x := ⟪T.points i - D.center, u⟫; let y := ⟪T.points i - D.center, perpVec u⟫
    x ^ 2 + y ^ 2 = R ^ 2 ∧ 0 < (R ^ 2 + c ^ 2) ^ 2 - 4 * c ^ 2 * x ^ 2 ∧
      0 < (R ^ 2 + c ^ 2) ^ 3 * (3 * R ^ 2 - c ^ 2) - 16 * R ^ 4 * c ^ 2 * x ^ 2 ∧
      T.volume = |(R ^ 2 - c ^ 2) ^ 2 - 4 * (R ^ 4 - c ^ 2 * x ^ 2)| *
          Real.sqrt ((R ^ 2 + c ^ 2) ^ 3 * (3 * R ^ 2 - c ^ 2) - 16 * R ^ 4 * c ^ 2 * x ^ 2) /
          (4 * R ^ 2 * ((R ^ 2 + c ^ 2) ^ 2 - 4 * c ^ 2 * x ^ 2)) := by
  intro R c u x y; obtain ⟨_, _, hR⟩ := poncelet_sphere_params'' hT; have hR_ne : R ≠ 0 := hR.ne'
  obtain ⟨_, ha, _⟩ := isEllipse_and_axes_of_poncelet_center hT hCenter
  obtain ⟨hα, hβ⟩ := center_alpha_beta_eq hT hCenter; obtain ⟨hu, hFu⟩ := unit_vec_of_focus hF hc
  have hRc : R ≠ c := fun e ↦ D.beta_ne_zero (by
    rw [hβ]; change (R ^ 2 - c ^ 2) ^ 2 / (4 * R ^ 2) = 0; rw [e]; ring)
  let p := T.points i
  have hxy : x ^ 2 + y ^ 2 = R ^ 2 := by
    have hm := T.mem_circumsphere i
    rw [((isInPonceletFamily_iff S D T).mp hT).1, EuclideanGeometry.mem_sphere, hCenter] at hm
    have hs := (frame_coords_sum_sq hu (p - D.center)).symm; simp only [PiLp.sub_apply] at hs
    rw [← hs, ← dist_sq_plane_eq]; exact congr_arg (· ^ 2) hm
  have hden_pos : 0 < (R ^ 2 + c ^ 2) ^ 2 - 4 * c ^ 2 * x ^ 2 := by
    have h1 : 4 * c ^ 2 * x ^ 2 ≤ 4 * c ^ 2 * R ^ 2 :=
      mul_le_mul_of_nonneg_left (by linarith [sq_nonneg y]) (by positivity)
    linarith [sq_pos_of_ne_zero (fun e ↦ hRc (by nlinarith) : R ^ 2 - c ^ 2 ≠ 0)]
  let F' := Equiv.pointReflection D.center F
  have hd_prod : dist p F ^ 2 * dist p F' ^ 2 = (R ^ 2 + c ^ 2) ^ 2 - 4 * c ^ 2 * x ^ 2 := by
    have hd1 := frame_dist_sq_sub hu p D.center c
    have hd2 := frame_dist_sq_sub hu p D.center (-c)
    rw [← show F = D.center + c • u by rw [← hFu]; abel] at hd1
    rw [← show F' = D.center + (-c) • u by
      dsimp [F']; rw [Equiv.pointReflection_apply, vsub_eq_sub, vadd_eq_add, neg_smul, ← hFu]
      abel] at hd2
    change dist p F ^ 2 = (x - c) ^ 2 + y ^ 2 at hd1
    change dist p F' ^ 2 = (x - -c) ^ 2 + y ^ 2 at hd2
    rw [hd1, hd2, show y ^ 2 = R ^ 2 - x ^ 2 by linarith]; ring
  have hP : quadEval2 D.invQuadForm (WithLp.ofLp (p - S.center)) -
      (dotProduct (WithLp.ofLp (p - S.center)) (WithLp.ofLp (D.center - p))) ^ 2 =
      ((R ^ 2 - c ^ 2) ^ 2 - 4 * (R ^ 4 - c ^ 2 * x ^ 2)) / 4 := by
    rw [hCenter, frame_quadEval2_invQuadForm hF hc (p - D.center)]
    have hdot : dotProduct (WithLp.ofLp (p - D.center)) (WithLp.ofLp (D.center - p)) = -R ^ 2 := by
      have hs := frame_coords_sum_sq hu (p - D.center)
      simp only [dotProduct, Fin.sum_univ_two, WithLp.ofLp_sub, Pi.sub_apply]
      simp only [PiLp.sub_apply] at hs
      change x ^ 2 + y ^ 2 = (p 0 - D.center 0) ^ 2 + (p 1 - D.center 1) ^ 2 at hs; linarith
    rw [hdot, neg_sq, hα, hβ]
    change (R ^ 2 + c ^ 2) ^ 2 / (4 * R ^ 2) * x ^ 2 +
        (R ^ 2 - c ^ 2) ^ 2 / (4 * R ^ 2) * y ^ 2 - (R ^ 2) ^ 2 = _
    rw [show y ^ 2 = R ^ 2 - x ^ 2 by linarith]; field_simp [hR_ne]; ring
  have hE : D.beta * (quadEval2 D.quadForm (WithLp.ofLp (p - D.center)) - 1) =
      ((R ^ 2 + c ^ 2) ^ 3 * (3 * R ^ 2 - c ^ 2) - 16 * R ^ 4 * c ^ 2 * x ^ 2) /
        (4 * R ^ 2 * (R ^ 2 + c ^ 2) ^ 2) := by
    rw [frame_quadEval2_quadForm hF hc (p - D.center), hα, hβ]
    change (R ^ 2 - c ^ 2) ^ 2 / (4 * R ^ 2) / ((R ^ 2 + c ^ 2) ^ 2 / (4 * R ^ 2)) * x ^ 2 +
        y ^ 2 - (R ^ 2 - c ^ 2) ^ 2 / (4 * R ^ 2) = _
    rw [show y ^ 2 = R ^ 2 - x ^ 2 by linarith]
    field_simp [hR_ne, show R ^ 2 + c ^ 2 ≠ 0 by positivity]; ring
  have hrad_pos : 0 < (R ^ 2 + c ^ 2) ^ 3 * (3 * R ^ 2 - c ^ 2) - 16 * R ^ 4 * c ^ 2 * x ^ 2 :=
    (div_pos_iff_of_pos_right (by positivity)).mp (hE ▸
      (CentralConic.mem_exteriorRegion_iff D p).mp (poncelet_triangle_vertex_properties hT i).1)
  have hsqrt : Real.sqrt (D.beta * (quadEval2 D.quadForm (WithLp.ofLp (p - D.center)) - 1)) =
      Real.sqrt ((R ^ 2 + c ^ 2) ^ 3 * (3 * R ^ 2 - c ^ 2) - 16 * R ^ 4 * c ^ 2 * x ^ 2) /
        (2 * R * (R ^ 2 + c ^ 2)) := by
    rw [hE, Real.sqrt_div hrad_pos.le,
      show 4 * R ^ 2 * (R ^ 2 + c ^ 2) ^ 2 = (2 * R * (R ^ 2 + c ^ 2)) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  have huniv := poncelet_volume_universal hT hF i; dsimp only at huniv
  refine ⟨hxy, hden_pos, hrad_pos, ?_⟩
  rw [huniv, ha, hP, hsqrt, hd_prod, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  field_simp [hR_ne, show R ^ 2 + c ^ 2 ≠ 0 by positivity]; ring

private lemma poncelet_center_vol_sq {S : EuclideanGeometry.Sphere Plane} {D : CentralConic}
    {T : Affine.Triangle ℝ Plane} (hT : IsInPonceletFamily S D T)
    (hCenter : S.center = D.center) {F : Plane} (hF : D.IsFocus F)
    (hc : 0 < D.linearEccentricity) (i : Fin 3) :
    let R := S.radius; let c := D.linearEccentricity
    let x := ⟪T.points i - D.center, c⁻¹ • (F - D.center)⟫
    T.volume ^ 2 = ((R ^ 2 - c ^ 2) ^ 2 - 4 * (R ^ 4 - c ^ 2 * x ^ 2)) ^ 2 *
      ((R ^ 2 + c ^ 2) ^ 3 * (3 * R ^ 2 - c ^ 2) - 16 * R ^ 4 * c ^ 2 * x ^ 2) /
      (16 * R ^ 4 * ((R ^ 2 + c ^ 2) ^ 2 - 4 * c ^ 2 * x ^ 2) ^ 2) := by
  obtain ⟨_, _, hrad, hvol⟩ := poncelet_center_area_formula_frame hT hCenter hF hc i
  rw [hvol, div_pow, mul_pow, sq_abs, Real.sq_sqrt hrad.le]; ring

private lemma center_max_sq_sub_vol_sq {S : EuclideanGeometry.Sphere Plane} {D : CentralConic}
    {T : Affine.Triangle ℝ Plane} (hT : IsInPonceletFamily S D T)
    (hCenter : S.center = D.center) {F : Plane} (hF : D.IsFocus F)
    (hc : 0 < D.linearEccentricity) (i : Fin 3) :
    let R := S.radius; let c := D.linearEccentricity
    let M := (3 * R ^ 2 - c ^ 2) ^ (3 / 2 : ℝ) * Real.sqrt (R ^ 2 + c ^ 2) / (4 * R ^ 2)
    let x := ⟪T.points i - D.center, c⁻¹ • (F - D.center)⟫
    M ^ 2 - T.volume ^ 2 =
      c ^ 6 * x ^ 2 * (4 * R ^ 2 * x ^ 2 - (R ^ 2 + c ^ 2) * (3 * R ^ 2 - c ^ 2)) ^ 2 /
        (R ^ 4 * ((R ^ 2 + c ^ 2) ^ 2 - 4 * c ^ 2 * x ^ 2) ^ 2) := by
  intro R c M x; obtain ⟨_, _, hR⟩ := poncelet_sphere_params'' hT
  have hden := (poncelet_center_area_formula_frame hT hCenter hF hc i).2.1
  have hc3 : c ^ 2 < 3 * R ^ 2 := poncelet_center_circumradius_ineq hT hCenter
  have hM_sq : M ^ 2 = (3 * R ^ 2 - c ^ 2) ^ 3 * (R ^ 2 + c ^ 2) / (16 * R ^ 4) := by
    dsimp [M]; rw [div_pow, mul_pow, rpow_three_halves (by linarith : (0 : ℝ) ≤ 3 * R ^ 2 - c ^ 2),
      mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by positivity)]; ring
  rw [hM_sq, poncelet_center_vol_sq hT hCenter hF hc i,
    div_sub_div _ _ (by positivity) (by positivity)]
  rw [show ((3 * R ^ 2 - c ^ 2) ^ 3 * (R ^ 2 + c ^ 2) * (16 * R ^ 4 *
        ((R ^ 2 + c ^ 2) ^ 2 - 4 * c ^ 2 * x ^ 2) ^ 2) - 16 * R ^ 4 *
        (((R ^ 2 - c ^ 2) ^ 2 - 4 * (R ^ 4 - c ^ 2 * x ^ 2)) ^ 2 * ((R ^ 2 + c ^ 2) ^ 3 *
        (3 * R ^ 2 - c ^ 2) - 16 * R ^ 4 * c ^ 2 * x ^ 2))) = 256 * R ^ 4 * (c ^ 6 * x ^ 2 *
        (4 * R ^ 2 * x ^ 2 - (R ^ 2 + c ^ 2) * (3 * R ^ 2 - c ^ 2)) ^ 2) by ring,
    show 16 * R ^ 4 * (16 * R ^ 4 * ((R ^ 2 + c ^ 2) ^ 2 - 4 * c ^ 2 * x ^ 2) ^ 2) =
      256 * R ^ 4 * (R ^ 4 * ((R ^ 2 + c ^ 2) ^ 2 - 4 * c ^ 2 * x ^ 2) ^ 2) by ring,
    mul_div_mul_left _ _ (by positivity)]

private lemma center_vol_sq_sub_min_sq_acute {S : EuclideanGeometry.Sphere Plane} {D : CentralConic}
    {T : Affine.Triangle ℝ Plane} (hT : IsInPonceletFamily S D T)
    (hCenter : S.center = D.center) (hAc : IsAcuteTriangle T)
    {F : Plane} (hF : D.IsFocus F) (hc : 0 < D.linearEccentricity) (i : Fin 3) :
    let R := S.radius; let c := D.linearEccentricity
    let m := (3 * R ^ 2 + c ^ 2) ^ (3 / 2 : ℝ) * Real.sqrt |R ^ 2 - c ^ 2| / (4 * R ^ 2)
    let x := ⟪T.points i - D.center, c⁻¹ • (F - D.center)⟫
    T.volume ^ 2 - m ^ 2 =
      c ^ 6 * (R - x) * (R + x) * (R ^ 2 - 2 * R * x + c ^ 2) ^ 2 *
        (R ^ 2 + 2 * R * x + c ^ 2) ^ 2 /
        (R ^ 4 * ((R ^ 2 + c ^ 2) ^ 2 - 4 * c ^ 2 * x ^ 2) ^ 2) := by
  intro R c m x; obtain ⟨_, _, hR⟩ := poncelet_sphere_params'' hT
  have hden := (poncelet_center_area_formula_frame hT hCenter hF hc i).2.1
  have hcR : c < R := (isAcuteTriangle_iff_linearEccentricity_lt_of_center hT hCenter).mp hAc
  have hm_sq : m ^ 2 = (3 * R ^ 2 + c ^ 2) ^ 3 * (R ^ 2 - c ^ 2) / (16 * R ^ 4) := by
    dsimp [m]; rw [div_pow, mul_pow, rpow_three_halves (by positivity), mul_pow,
      Real.sq_sqrt (by positivity), Real.sq_sqrt (abs_nonneg _),
      abs_of_pos (sub_pos.mpr (sq_lt_sq' (by linarith) hcR))]; ring
  rw [poncelet_center_vol_sq hT hCenter hF hc i, hm_sq,
    div_sub_div _ _ (by positivity) (by positivity)]
  rw [show (((R ^ 2 - c ^ 2) ^ 2 - 4 * (R ^ 4 - c ^ 2 * x ^ 2)) ^ 2 * ((R ^ 2 + c ^ 2) ^ 3 *
        (3 * R ^ 2 - c ^ 2) - 16 * R ^ 4 * c ^ 2 * x ^ 2) * (16 * R ^ 4) - 16 * R ^ 4 *
        ((R ^ 2 + c ^ 2) ^ 2 - 4 * c ^ 2 * x ^ 2) ^ 2 * ((3 * R ^ 2 + c ^ 2) ^ 3 *
        (R ^ 2 - c ^ 2))) = 256 * R ^ 4 * (c ^ 6 * (R - x) * (R + x) *
        (R ^ 2 - 2 * R * x + c ^ 2) ^ 2 * (R ^ 2 + 2 * R * x + c ^ 2) ^ 2) by ring,
    show 16 * R ^ 4 * ((R ^ 2 + c ^ 2) ^ 2 - 4 * c ^ 2 * x ^ 2) ^ 2 * (16 * R ^ 4) =
      256 * R ^ 4 * (R ^ 4 * ((R ^ 2 + c ^ 2) ^ 2 - 4 * c ^ 2 * x ^ 2) ^ 2) by ring,
    mul_div_mul_left _ _ (by positivity)]

private lemma fin3_pigeonhole_pm {f g : Fin 3 → ℝ} {s R : ℝ}
    (hf : ∀ i, f i ^ 2 = s ^ 2) (hg : ∀ i, f i ^ 2 + g i ^ 2 = R ^ 2)
    (hinj : Function.Injective (fun i ↦ (f i, g i))) :
    ∃ a b : Fin 3, a ≠ b ∧ f a = f b ∧ g a = -g b := by
  have hpair (a b : Fin 3) (hab : a ≠ b) (hfab : f a = f b) : a ≠ b ∧ f a = f b ∧ g a = -g b := by
    have hgsq : g a ^ 2 = g b ^ 2 := by have ha := hg a; have hb := hg b; rw [hfab] at ha; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hgsq with hg_eq | hg_neg
    · exact absurd (hinj (Prod.ext hfab hg_eq)) hab
    · exact ⟨hab, hfab, hg_neg⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((hf 0).trans (hf 1).symm) with h01 | h01
  · exact ⟨0, 1, hpair 0 1 (by decide) h01⟩
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((hf 0).trans (hf 2).symm) with h02 | h02
    · exact ⟨0, 2, hpair 0 2 (by decide) h02⟩
    · exact ⟨1, 2, hpair 1 2 (by decide) (by linarith)⟩

private lemma center_frame_pt_props {S : EuclideanGeometry.Sphere Plane} {D : CentralConic}
    (hCenter : S.center = D.center) {F : Plane} (hF : D.IsFocus F)
    (hc : 0 < D.linearEccentricity) (hR : 0 < S.radius) (x y : ℝ) :
    let u := D.linearEccentricity⁻¹ • (F - D.center)
    let q := D.center + x • u + y • perpVec u
    ⟪q - D.center, u⟫ = x ∧ ⟪q - D.center, perpVec u⟫ = y ∧
      (x ^ 2 + y ^ 2 = S.radius ^ 2 → q ∈ S) := by
  intro u q; obtain ⟨hu, _⟩ := unit_vec_of_focus hF hc
  have hxy : ⟪q - D.center, u⟫ = x ∧ ⟪q - D.center, perpVec u⟫ = y := by
    rw [show q - D.center = x • u + y • perpVec u by dsimp [q]; abel]; exact frame_inner_comb hu x y
  refine ⟨hxy.1, hxy.2, fun hsq_eq ↦ (EuclideanGeometry.mem_sphere).mpr ?_⟩; rw [hCenter]
  have hs := (frame_coords_sum_sq hu (q - D.center)).symm; simp only [PiLp.sub_apply] at hs
  exact (sq_eq_sq₀ dist_nonneg hR.le).mp (by rw [dist_sq_plane_eq, hs, hxy.1, hxy.2, hsq_eq])

private lemma isCircumscribed_tangent_line' {D : CentralConic} {T : Affine.Triangle ℝ Plane}
    (hCirc : IsCircumscribed T D) {a b : Fin 3} (hab : a ≠ b) :
    D.IsTangent line[ℝ, T.points a, T.points b] := by
  have hsub := (isCircumscribed_iff T D).mp hCirc
  have h0 := hsub 0; rw [sideline_zero] at h0; have h1 := hsub 1; rw [sideline_one] at h1
  have h2 := hsub 2; rw [sideline_two] at h2
  fin_cases a <;> fin_cases b <;>
    first | exact absurd rfl hab | exact h0 | exact h1 | exact h2 |
      (rw [AffineSubspace.affineSpan_pair_comm]; first | exact h0 | exact h1 | exact h2)

private lemma mkTri_center_frame {S : EuclideanGeometry.Sphere Plane} {D : CentralConic}
    (hCenter : S.center = D.center) {F : Plane} (hF : D.IsFocus F)
    (hc : 0 < D.linearEccentricity) (hR : 0 < S.radius) {xA yA xB yB xC yC : ℝ}
    (hA : xA ^ 2 + yA ^ 2 = S.radius ^ 2) (hB : xB ^ 2 + yB ^ 2 = S.radius ^ 2)
    (hC : xC ^ 2 + yC ^ 2 = S.radius ^ 2)
    (hAB : xA ≠ xB ∨ yA ≠ yB) (hAC : xA ≠ xC ∨ yA ≠ yC) (hBC : xB ≠ xC ∨ yB ≠ yC)
    (htan0 : D.alpha * (yB - yC) ^ 2 + D.beta * (xC - xB) ^ 2 =
      ((yB - yC) * xB + (xC - xB) * yB) ^ 2 ∧
      D.alpha * (yB - yC) ^ 2 + D.beta * (xC - xB) ^ 2 ≠ 0)
    (htan1 : D.alpha * (yC - yA) ^ 2 + D.beta * (xA - xC) ^ 2 =
      ((yC - yA) * xC + (xA - xC) * yC) ^ 2 ∧
      D.alpha * (yC - yA) ^ 2 + D.beta * (xA - xC) ^ 2 ≠ 0)
    (htan2 : D.alpha * (yA - yB) ^ 2 + D.beta * (xB - xA) ^ 2 =
      ((yA - yB) * xA + (xB - xA) * yA) ^ 2 ∧
      D.alpha * (yA - yB) ^ 2 + D.beta * (xB - xA) ^ 2 ≠ 0) :
    ∃ T : Affine.Triangle ℝ Plane, IsInPonceletFamily S D T ∧
      ⟪T.points 0 - D.center, D.linearEccentricity⁻¹ • (F - D.center)⟫ = xA := by
  obtain ⟨hu, _⟩ := unit_vec_of_focus hF hc
  obtain ⟨hxA, hyA, hpAS⟩ := center_frame_pt_props hCenter hF hc hR xA yA
  obtain ⟨hxB, hyB, hpBS⟩ := center_frame_pt_props hCenter hF hc hR xB yB
  obtain ⟨hxC, hyC, hpCS⟩ := center_frame_pt_props hCenter hF hc hR xC yC
  have hpne {x1 y1 x2 y2 : ℝ} (h : x1 ≠ x2 ∨ y1 ≠ y2) :
      D.center + x1 • (D.linearEccentricity⁻¹ • (F - D.center)) +
        y1 • perpVec (D.linearEccentricity⁻¹ • (F - D.center)) ≠
      D.center + x2 • (D.linearEccentricity⁻¹ • (F - D.center)) +
        y2 • perpVec (D.linearEccentricity⁻¹ • (F - D.center)) := fun heq ↦ by
    have hd := (frame_point_eq_iff hu D.center _ _).mp heq
    rw [(center_frame_pt_props hCenter hF hc hR x1 y1).1,
      (center_frame_pt_props hCenter hF hc hR x2 y2).1,
      (center_frame_pt_props hCenter hF hc hR x1 y1).2.1,
      (center_frame_pt_props hCenter hF hc hR x2 y2).2.1] at hd
    exact h.elim (fun h0 ↦ h0 hd.1) (fun h1 ↦ h1 hd.2)
  let T := mkTri' (hpAS hA) (hpBS hB) (hpCS hC) (hpne hAB) (hpne hAC) (hpne hBC)
  refine ⟨T, (isInPonceletFamily_iff S D T).mpr
    ⟨mkTri'_circumsphere _ _ _ _ _ _, (isCircumscribed_iff T D).mpr fun i ↦ ?_⟩, hxA⟩
  fin_cases i
  · change D.IsTangent (sideline T 0); rw [sideline_zero]; dsimp [T, mkTri']
    refine (frame_line_isTangent_iff hF hc (hpne hBC)).mpr ?_
    rw [hxB, hyB, hxC, hyC]; exact htan0
  · change D.IsTangent (sideline T 1); rw [sideline_one]; dsimp [T, mkTri']
    refine (frame_line_isTangent_iff hF hc (hpne hAC).symm).mpr ?_
    rw [hxC, hyC, hxA, hyA]; exact htan1
  · change D.IsTangent (sideline T 2); rw [sideline_two]; dsimp [T, mkTri']
    refine (frame_line_isTangent_iff hF hc (hpne hAB)).mpr ?_
    rw [hxA, hyA, hxB, hyB]; exact htan2

private lemma mkTri_minor_symm {S : EuclideanGeometry.Sphere Plane} {D : CentralConic}
    (hCenter : S.center = D.center) {F : Plane} (hF : D.IsFocus F)
    (hc : 0 < D.linearEccentricity) (hR : 0 < S.radius)
    (hα : D.alpha = (S.radius ^ 2 + D.linearEccentricity ^ 2) ^ 2 / (4 * S.radius ^ 2))
    (hβ : D.beta = (S.radius ^ 2 - D.linearEccentricity ^ 2) ^ 2 / (4 * S.radius ^ 2))
    (hc3 : D.linearEccentricity ^ 2 < 3 * S.radius ^ 2) :
    ∃ T : Affine.Triangle ℝ Plane, IsInPonceletFamily S D T ∧
      ⟪T.points 0 - D.center, D.linearEccentricity⁻¹ • (F - D.center)⟫ = 0 := by
  set R := S.radius; set c := D.linearEccentricity; have hR_ne : R ≠ 0 := hR.ne'
  have hc3_pos : 0 < 3 * R ^ 2 - c ^ 2 := by linarith
  let xB := Real.sqrt ((R ^ 2 + c ^ 2) * (3 * R ^ 2 - c ^ 2)) / (2 * R)
  let yB := -(R ^ 2 - c ^ 2) / (2 * R)
  have hxB_pos : 0 < xB := div_pos (Real.sqrt_pos.mpr (mul_pos (by positivity) hc3_pos))
    (by positivity)
  have hxB2 : xB ^ 2 = (R ^ 2 + c ^ 2) * (3 * R ^ 2 - c ^ 2) / (4 * R ^ 2) := by
    dsimp [xB]; rw [div_pow, Real.sq_sqrt (mul_nonneg (by positivity) hc3_pos.le)]; ring
  have hyB2 : yB ^ 2 = (R ^ 2 - c ^ 2) ^ 2 / (4 * R ^ 2) := by dsimp [yB]; ring
  have hxyB : xB ^ 2 + yB ^ 2 = R ^ 2 := by rw [hxB2, hyB2]; field_simp [hR_ne]; ring
  have hid0 : D.alpha * (yB - yB) ^ 2 + D.beta * (xB - -xB) ^ 2 = 4 * D.beta * xB ^ 2 := by ring
  have hid1 : D.alpha * (yB - R) ^ 2 + D.beta * (0 - xB) ^ 2 = R ^ 2 * xB ^ 2 := by
    rw [hα, hβ, zero_sub, neg_sq, hxB2]; dsimp [yB]; field_simp [hR_ne]; ring
  exact mkTri_center_frame hCenter hF hc hR (xA := 0) (yA := R) (xB := -xB) (yB := yB)
    (xC := xB) (yC := yB) (by ring) (by rw [neg_sq, hxyB]) hxyB
    (Or.inl (by linarith)) (Or.inl (by linarith)) (Or.inl (by linarith))
    ⟨by rw [hid0, hβ, ← hyB2]; ring, hid0 ▸ by simp [D.beta_ne_zero, hxB_pos.ne']⟩
    ⟨by rw [hid1]; ring, hid1 ▸ by simp [hR_ne, hxB_pos.ne']⟩
    ⟨by linear_combination hid1, (by linear_combination hid1 :
      D.alpha * (R - yB) ^ 2 + D.beta * (-xB - 0) ^ 2 = R ^ 2 * xB ^ 2) ▸
        by simp [hR_ne, hxB_pos.ne']⟩

private lemma mkTri_focal_symm {S : EuclideanGeometry.Sphere Plane} {D : CentralConic}
    (hCenter : S.center = D.center) {F : Plane} (hF : D.IsFocus F)
    (hc : 0 < D.linearEccentricity) (hR : 0 < S.radius) (hcR : D.linearEccentricity < S.radius)
    (hα : D.alpha = (S.radius ^ 2 + D.linearEccentricity ^ 2) ^ 2 / (4 * S.radius ^ 2))
    (hβ : D.beta = (S.radius ^ 2 - D.linearEccentricity ^ 2) ^ 2 / (4 * S.radius ^ 2)) :
    ∃ T : Affine.Triangle ℝ Plane, IsInPonceletFamily S D T ∧
      ⟪T.points 0 - D.center, D.linearEccentricity⁻¹ • (F - D.center)⟫ = -S.radius := by
  set R := S.radius; set c := D.linearEccentricity; have hR_ne : R ≠ 0 := hR.ne'
  have hdiff_pos : 0 < R ^ 2 - c ^ 2 := sub_pos.mpr (sq_lt_sq' (by linarith) hcR)
  let xB := (R ^ 2 + c ^ 2) / (2 * R)
  let yB := Real.sqrt ((R ^ 2 - c ^ 2) * (3 * R ^ 2 + c ^ 2)) / (2 * R)
  have hyB_pos : 0 < yB := div_pos (Real.sqrt_pos.mpr (mul_pos hdiff_pos (by positivity)))
    (by positivity)
  have hxB2 : xB ^ 2 = (R ^ 2 + c ^ 2) ^ 2 / (4 * R ^ 2) := by dsimp [xB]; ring
  have hyB2 : yB ^ 2 = (R ^ 2 - c ^ 2) * (3 * R ^ 2 + c ^ 2) / (4 * R ^ 2) := by
    dsimp [yB]; rw [div_pow, Real.sq_sqrt (mul_nonneg hdiff_pos.le (by positivity))]; ring
  have hxyB : xB ^ 2 + yB ^ 2 = R ^ 2 := by rw [hxB2, hyB2]; field_simp [hR_ne]; ring
  have hRxB : -R ≠ xB := by dsimp [xB]; intro h; nlinarith [mul_self_pos.mpr hR_ne]
  have hid0 : D.alpha * (-yB - yB) ^ 2 + D.beta * (xB - xB) ^ 2 = 4 * D.alpha * yB ^ 2 := by ring
  have hid1 : D.alpha * (yB - 0) ^ 2 + D.beta * (-R - xB) ^ 2 = R ^ 2 * yB ^ 2 := by
    rw [hα, hβ, sub_zero, hyB2]; dsimp [xB]; field_simp [hR_ne]; ring
  exact mkTri_center_frame hCenter hF hc hR (xA := -R) (yA := 0) (xB := xB) (yB := -yB)
    (xC := xB) (yC := yB) (by ring) (by rw [neg_sq, hxyB]) hxyB
    (Or.inl hRxB) (Or.inl hRxB) (Or.inr (by linarith))
    ⟨by rw [hid0, hα, ← hxB2]; ring, hid0 ▸ by simp [D.alpha_ne_zero, hyB_pos.ne']⟩
    ⟨by rw [hid1]; ring, hid1 ▸ by simp [hR_ne, hyB_pos.ne']⟩
    ⟨by linear_combination hid1, (by linear_combination hid1 :
      D.alpha * (0 - -yB) ^ 2 + D.beta * (xB - -R) ^ 2 = R ^ 2 * yB ^ 2) ▸
        by simp [hR_ne, hyB_pos.ne']⟩

end CenterAreaIdentities

section Theorem72

private lemma center_extremal_dual_step {S : EuclideanGeometry.Sphere Plane}
    {D : CentralConic} {T : Affine.Triangle ℝ Plane} (hT : IsInPonceletFamily S D T)
    {F : Plane} (hF : D.IsFocus F) (hc : 0 < D.linearEccentricity) (a b : Fin 3) (hab : a ≠ b) :
    let u := D.linearEccentricity⁻¹ • (F - D.center); let xa := ⟪T.points a - D.center, u⟫
    let ya := ⟪T.points a - D.center, perpVec u⟫
    (⟪T.points b - D.center, u⟫ = xa → ⟪T.points b - D.center, perpVec u⟫ = -ya →
      ya ≠ 0 → D.alpha = xa ^ 2) ∧
    (⟪T.points b - D.center, perpVec u⟫ = ya → ⟪T.points b - D.center, u⟫ = -xa →
      xa ≠ 0 → D.beta = ya ^ 2) := by
  intro u xa ya
  have hdual := ((frame_line_isTangent_iff hF hc (vertices_ne T hab)).mp
    (isCircumscribed_tangent_line' ((isInPonceletFamily_iff S D T).mp hT).2 hab)).1
  change D.alpha * (ya - ⟪T.points b - D.center, perpVec u⟫) ^ 2 +
      D.beta * (⟪T.points b - D.center, u⟫ - xa) ^ 2 =
      ((ya - ⟪T.points b - D.center, perpVec u⟫) * xa +
        (⟪T.points b - D.center, u⟫ - xa) * ya) ^ 2 at hdual
  refine ⟨fun hxb hyb hya0 ↦ ?_, fun hyb hxb hxa0 ↦ ?_⟩
  · rw [hxb, hyb] at hdual; exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination hdual :
      (D.alpha - xa ^ 2) * (4 * ya ^ 2) = 0)).resolve_right
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 hya0)))
  · rw [hxb, hyb] at hdual; exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination hdual :
      (D.beta - ya ^ 2) * (4 * xa ^ 2) = 0)).resolve_right
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 hxa0)))

private lemma center_area_attained_from_coord {T : Affine.Triangle ℝ Plane} {E : ℝ}
    (hEnn : 0 ≤ E) (hid : E ^ 2 - T.volume ^ 2 = 0) : T.volume = E :=
  (sq_eq_sq₀ (triangle_volume_pos T).le hEnn).mp (sub_eq_zero.mp hid).symm

/-- Theorem `thm:7.2`(a): for any triangle `T ∈ P(S, D)` whose circumcenter coincides with the
center of `D`, `T.volume ≤ (3R^2 - c^2)^(3/2) √(R^2 + c^2) / (4R^2)`, with equality if and only
if `T` is symmetric with respect to the minor axis of `D` (uniformly for acute and obtuse
triangles). -/
theorem thm_7_2_max_of_center {S : EuclideanGeometry.Sphere Plane} {D : CentralConic}
    {T : Affine.Triangle ℝ Plane} (hT : IsInPonceletFamily S D T)
    (hCenter : S.center = D.center) (hc : 0 < D.linearEccentricity) :
    let R := S.radius; let c := D.linearEccentricity
    let M := (3 * R ^ 2 - c ^ 2) ^ (3 / 2 : ℝ) * Real.sqrt (R ^ 2 + c ^ 2) / (4 * R ^ 2)
    T.volume ≤ M ∧ (T.volume = M ↔ IsSymmetricWrtMinorAxis D T) := by
  intro R c M; obtain ⟨_, _, hR⟩ := poncelet_sphere_params'' hT; have hR_ne : R ≠ 0 := hR.ne'
  obtain ⟨F, hF⟩ := D.exists_focus; obtain ⟨hu, _⟩ := unit_vec_of_focus hF hc
  obtain ⟨hα, hβ⟩ := center_alpha_beta_eq hT hCenter
  have hc3 : c ^ 2 < 3 * R ^ 2 := poncelet_center_circumradius_ineq hT hCenter
  have hRc : R ≠ c := fun e ↦ D.beta_ne_zero (by
    rw [hβ]; change (R ^ 2 - c ^ 2) ^ 2 / (4 * R ^ 2) = 0; rw [e]; ring)
  have hM_nn : 0 ≤ M := by
    dsimp [M]; rw [rpow_three_halves (by linarith : (0 : ℝ) ≤ 3 * R ^ 2 - c ^ 2)]; positivity
  let u := c⁻¹ • (F - D.center)
  have hle : T.volume ≤ M := by
    have hid := center_max_sq_sub_vol_sq hT hCenter hF hc 0; change M ^ 2 - T.volume ^ 2 = _ at hid
    exact (sq_le_sq₀ (triangle_volume_pos T).le hM_nn).mp (sub_nonneg.mp (by rw [hid]; positivity))
  refine ⟨hle, ?_⟩; rw [isSymmetricWrtMinorAxis_iff_exists_x_zero hT hCenter hF hc]
  refine ⟨fun hEq ↦ ?_, fun ⟨i₀, hx0⟩ ↦ ?_⟩
  · have hx_or (i : Fin 3) : ⟪T.points i - D.center, u⟫ = 0 ∨
        ⟪T.points i - D.center, u⟫ ^ 2 = (R ^ 2 + c ^ 2) * (3 * R ^ 2 - c ^ 2) / (4 * R ^ 2) := by
      have hid := center_max_sq_sub_vol_sq hT hCenter hF hc i
      obtain ⟨_, hden, _, _⟩ := poncelet_center_area_formula_frame hT hCenter hF hc i
      dsimp only at hid hden; rw [hEq, sub_self] at hid
      rcases mul_eq_zero.mp ((div_eq_zero_iff.mp hid.symm).resolve_right (by positivity))
          with h1 | h2
      · exact Or.inl (sq_eq_zero_iff.mp ((mul_eq_zero.mp h1).resolve_left (pow_ne_zero 6 hc.ne')))
      · right; have hsub0 := sub_eq_zero.mp (sq_eq_zero_iff.mp h2); field_simp [hR_ne]; linarith
    by_contra hno; push Not at hno
    let s := Real.sqrt ((R ^ 2 + c ^ 2) * (3 * R ^ 2 - c ^ 2)) / (2 * R)
    have hs2 : s ^ 2 = (R ^ 2 + c ^ 2) * (3 * R ^ 2 - c ^ 2) / (4 * R ^ 2) := by
      dsimp [s]; rw [div_pow, Real.sq_sqrt (mul_nonneg (by positivity) (by linarith))]; ring
    have hxf (i : Fin 3) : ⟪T.points i - D.center, u⟫ ^ 2 = s ^ 2 :=
      ((hx_or i).resolve_left (hno i)).trans hs2.symm
    have hxyf (i : Fin 3) :
        ⟪T.points i - D.center, u⟫ ^ 2 + ⟪T.points i - D.center, perpVec u⟫ ^ 2 = R ^ 2 :=
      (poncelet_center_area_formula_frame hT hCenter hF hc i).1
    obtain ⟨a, b, hab, hxa, _⟩ := fin3_pigeonhole_pm hxf hxyf fun i j hij ↦
      T.independent.injective ((frame_point_eq_iff hu D.center _ _).mpr
        ⟨congr_arg Prod.fst hij, congr_arg Prod.snd hij⟩)
    set xa := ⟪T.points a - D.center, u⟫; set ya := ⟪T.points a - D.center, perpVec u⟫
    have hya2 : ya ^ 2 = D.beta := by
      have hsum := hxyf a; change xa ^ 2 + ya ^ 2 = R ^ 2 at hsum; rw [hxf a, hs2] at hsum; rw [hβ]
      rw [show ya ^ 2 = R ^ 2 - (R ^ 2 + c ^ 2) * (3 * R ^ 2 - c ^ 2) / (4 * R ^ 2) by linarith]
      field_simp [hR_ne]; ring
    have hya0 : ya ≠ 0 := fun h0 ↦ D.beta_ne_zero (hya2.symm.trans (by rw [h0]; norm_num))
    have hαeq := (center_extremal_dual_step hT hF hc a b hab).1 hxa.symm (by linarith) hya0
    rw [hα, hxf a, hs2] at hαeq
    change (R ^ 2 + c ^ 2) ^ 2 / (4 * R ^ 2) =
      (R ^ 2 + c ^ 2) * (3 * R ^ 2 - c ^ 2) / (4 * R ^ 2) at hαeq
    have h := congr_arg (· * (4 * R ^ 2)) hαeq; field_simp [hR_ne] at h
    exact hRc (by nlinarith [mul_self_pos.mpr hR_ne, mul_self_pos.mpr hc.ne'])
  · have hid := center_max_sq_sub_vol_sq hT hCenter hF hc i₀; dsimp only at hid; rw [hx0] at hid
    exact center_area_attained_from_coord hM_nn (by rw [hid]; ring)

/-- Attainment of the maximal area in Theorem `thm:7.2`(a) for any concentric 3-Poncelet pair
(both acute and obtuse). -/
theorem thm_7_2_max_attained_of_center {S : EuclideanGeometry.Sphere Plane} {D : CentralConic}
    (hPair : IsThreePonceletPair S D) (hCenter : S.center = D.center)
    (hc : 0 < D.linearEccentricity) :
    let R := S.radius; let c := D.linearEccentricity
    let M := (3 * R ^ 2 - c ^ 2) ^ (3 / 2 : ℝ) * Real.sqrt (R ^ 2 + c ^ 2) / (4 * R ^ 2)
    ∃ T : Affine.Triangle ℝ Plane, IsInPonceletFamily S D T ∧ IsSymmetricWrtMinorAxis D T ∧
      T.volume = M := by
  intro R c M; obtain ⟨T₀, hT₀⟩ := (isThreePonceletPair_iff S D).mp hPair
  obtain ⟨_, _, hR⟩ := poncelet_sphere_params'' hT₀; obtain ⟨F, hF⟩ := D.exists_focus
  obtain ⟨hα, hβ⟩ := center_alpha_beta_eq hT₀ hCenter
  have hc3 := poncelet_center_circumradius_ineq hT₀ hCenter
  obtain ⟨T, hT, hx0⟩ := mkTri_minor_symm hCenter hF hc hR hα hβ hc3
  have hM_nn : 0 ≤ M := by
    change 0 ≤ (3 * R ^ 2 - c ^ 2) ^ (3 / 2 : ℝ) * Real.sqrt (R ^ 2 + c ^ 2) / (4 * R ^ 2)
    rw [rpow_three_halves (by linarith : (0 : ℝ) ≤ 3 * R ^ 2 - c ^ 2)]; positivity
  have hid := center_max_sq_sub_vol_sq hT hCenter hF hc 0; change M ^ 2 - T.volume ^ 2 = _ at hid
  rw [hx0] at hid; have hM_eq := center_area_attained_from_coord hM_nn (by rw [hid]; ring)
  exact ⟨T, hT, (thm_7_2_max_of_center hT hCenter hc).2.mp hM_eq, hM_eq⟩

/-- Theorem `thm:7.2`(b) (repaired: acute case): for any acute triangle `T ∈ P(S, D)` whose
circumcenter coincides with the center of `D`,
`(3R^2 + c^2)^(3/2) √|R^2 - c^2| / (4R^2) ≤ T.volume`, with equality if and only if `T` is
symmetric with respect to the focal axis of `D`. -/
theorem thm_7_2_min_of_center_acute {S : EuclideanGeometry.Sphere Plane} {D : CentralConic}
    {T : Affine.Triangle ℝ Plane} (hT : IsInPonceletFamily S D T)
    (hCenter : S.center = D.center) (hc : 0 < D.linearEccentricity) (hAc : IsAcuteTriangle T) :
    let R := S.radius; let c := D.linearEccentricity
    let m := (3 * R ^ 2 + c ^ 2) ^ (3 / 2 : ℝ) * Real.sqrt |R ^ 2 - c ^ 2| / (4 * R ^ 2)
    m ≤ T.volume ∧ (T.volume = m ↔ IsSymmetricWrtFocalAxis D T) := by
  intro R c m; obtain ⟨_, _, hR⟩ := poncelet_sphere_params'' hT; have hR_ne : R ≠ 0 := hR.ne'
  obtain ⟨F, hF⟩ := D.exists_focus; obtain ⟨hu, _⟩ := unit_vec_of_focus hF hc
  obtain ⟨_, hβ⟩ := center_alpha_beta_eq hT hCenter
  have hcR : c < R := (isAcuteTriangle_iff_linearEccentricity_lt_of_center hT hCenter).mp hAc
  have hdiff_pos : 0 < R ^ 2 - c ^ 2 := sub_pos.mpr (sq_lt_sq' (by linarith) hcR)
  have hm_nn : 0 ≤ m := by dsimp [m]; rw [rpow_three_halves (by positivity)]; positivity
  let u := c⁻¹ • (F - D.center)
  have hge : m ≤ T.volume := by
    have hid := center_vol_sq_sub_min_sq_acute hT hCenter hAc hF hc 0
    have hxy := (poncelet_center_area_formula_frame hT hCenter hF hc 0).1; dsimp only at hid hxy
    have hfac_nn : 0 ≤ (R - ⟪T.points 0 - D.center, u⟫) * (R + ⟪T.points 0 - D.center, u⟫) := by
      rw [show (R - ⟪T.points 0 - D.center, u⟫) * (R + ⟪T.points 0 - D.center, u⟫) =
        ⟪T.points 0 - D.center, perpVec u⟫ ^ 2 by linear_combination -hxy]; exact sq_nonneg _
    exact (sq_le_sq₀ hm_nn (triangle_volume_pos T).le).mp
      (sub_nonneg.mp (by rw [hid, mul_assoc (c ^ 6)]; positivity))
  refine ⟨hge, ?_⟩; rw [isSymmetricWrtFocalAxis_iff_exists_y_zero hT hCenter hF hc]
  refine ⟨fun hEq ↦ ?_, fun ⟨i₀, hy0⟩ ↦ ?_⟩
  · have hy_or (i : Fin 3) : ⟪T.points i - D.center, perpVec u⟫ = 0 ∨
        ⟪T.points i - D.center, perpVec u⟫ ^ 2 =
          (R ^ 2 - c ^ 2) * (3 * R ^ 2 + c ^ 2) / (4 * R ^ 2) := by
      have hid := center_vol_sq_sub_min_sq_acute hT hCenter hAc hF hc i
      obtain ⟨hxy, hden, _, _⟩ := poncelet_center_area_formula_frame hT hCenter hF hc i
      set xi := ⟪T.points i - D.center, u⟫; set yi := ⟪T.points i - D.center, perpVec u⟫
      change T.volume ^ 2 - m ^ 2 = _ at hid; change xi ^ 2 + yi ^ 2 = R ^ 2 at hxy
      rw [hEq, sub_self] at hid
      have hnum := (div_eq_zero_iff.mp hid.symm).resolve_right (by positivity)
      have hprod : c ^ 6 * yi ^ 2 *
          ((R ^ 2 - 2 * R * xi + c ^ 2) * (R ^ 2 + 2 * R * xi + c ^ 2)) ^ 2 = 0 := by
        rw [show yi ^ 2 = (R - xi) * (R + xi) by linarith]; linear_combination hnum
      rcases mul_eq_zero.mp hprod with h1 | h2
      · exact Or.inl (sq_eq_zero_iff.mp ((mul_eq_zero.mp h1).resolve_left (pow_ne_zero 6 hc.ne')))
      · right; have hsub0 : (R ^ 2 + c ^ 2) ^ 2 - 4 * R ^ 2 * xi ^ 2 = 0 := by
          linear_combination sq_eq_zero_iff.mp h2
        have hx2 : xi ^ 2 = (R ^ 2 + c ^ 2) ^ 2 / (4 * R ^ 2) := by field_simp [hR_ne]; linarith
        rw [show yi ^ 2 = R ^ 2 - xi ^ 2 by linarith, hx2]; field_simp [hR_ne]; ring
    by_contra hno; push Not at hno
    let sy := Real.sqrt ((R ^ 2 - c ^ 2) * (3 * R ^ 2 + c ^ 2)) / (2 * R)
    have hsy2 : sy ^ 2 = (R ^ 2 - c ^ 2) * (3 * R ^ 2 + c ^ 2) / (4 * R ^ 2) := by
      dsimp [sy]; rw [div_pow, Real.sq_sqrt (mul_nonneg hdiff_pos.le (by positivity))]; ring
    have hyf (i : Fin 3) : ⟪T.points i - D.center, perpVec u⟫ ^ 2 = sy ^ 2 :=
      ((hy_or i).resolve_left (hno i)).trans hsy2.symm
    have hyxf (i : Fin 3) :
        ⟪T.points i - D.center, perpVec u⟫ ^ 2 + ⟪T.points i - D.center, u⟫ ^ 2 = R ^ 2 := by
      linarith [(poncelet_center_area_formula_frame hT hCenter hF hc i).1]
    obtain ⟨a, b, hab, hya, _⟩ := fin3_pigeonhole_pm hyf hyxf fun i j hij ↦
      T.independent.injective ((frame_point_eq_iff hu D.center _ _).mpr
        ⟨congr_arg Prod.snd hij, congr_arg Prod.fst hij⟩)
    set xa := ⟪T.points a - D.center, u⟫; set ya := ⟪T.points a - D.center, perpVec u⟫
    have hxa2 : xa ^ 2 = (R ^ 2 + c ^ 2) ^ 2 / (4 * R ^ 2) := by
      have hsum := hyxf a; change ya ^ 2 + xa ^ 2 = R ^ 2 at hsum; rw [hyf a, hsy2] at hsum
      rw [show xa ^ 2 = R ^ 2 - (R ^ 2 - c ^ 2) * (3 * R ^ 2 + c ^ 2) / (4 * R ^ 2) by linarith]
      field_simp [hR_ne]; ring
    have hxa0 : xa ≠ 0 := fun h0 ↦ by
      have hpos : (0 : ℝ) < (R ^ 2 + c ^ 2) ^ 2 / (4 * R ^ 2) := by positivity
      rw [← hxa2, h0, zero_pow (by norm_num)] at hpos; exact lt_irrefl 0 hpos
    have hβeq := (center_extremal_dual_step hT hF hc a b hab).2 hya.symm (by linarith) hxa0
    rw [hβ, hyf a, hsy2] at hβeq
    change (R ^ 2 - c ^ 2) ^ 2 / (4 * R ^ 2) =
      (R ^ 2 - c ^ 2) * (3 * R ^ 2 + c ^ 2) / (4 * R ^ 2) at hβeq
    have h := congr_arg (· * (4 * R ^ 2)) hβeq; field_simp [hR_ne] at h
    nlinarith [mul_self_pos.mpr hR_ne, mul_self_pos.mpr hc.ne']
  · have hxy := (poncelet_center_area_formula_frame hT hCenter hF hc i₀).1
    have hid := center_vol_sq_sub_min_sq_acute hT hCenter hAc hF hc i₀; dsimp only at hxy hid
    have hfac0 : (R - ⟪T.points i₀ - D.center, u⟫) * (R + ⟪T.points i₀ - D.center, u⟫) = 0 := by
      linear_combination -hxy + (by rw [hy0]; ring : ⟪T.points i₀ - D.center, perpVec u⟫ ^ 2 = 0)
    exact center_area_attained_from_coord hm_nn (by
      rw [show m ^ 2 - T.volume ^ 2 = -(T.volume ^ 2 - m ^ 2) by ring, hid, mul_assoc (c ^ 6),
        hfac0]; ring)

/-- Attainment of the minimal area in Theorem `thm:7.2`(b) in the acute concentric regime
(`c < R`). -/
theorem thm_7_2_min_attained_of_center_acute {S : EuclideanGeometry.Sphere Plane}
    {D : CentralConic} (hPair : IsThreePonceletPair S D) (hCenter : S.center = D.center)
    (hc : 0 < D.linearEccentricity) (hcR : D.linearEccentricity < S.radius) :
    let R := S.radius; let c := D.linearEccentricity
    let m := (3 * R ^ 2 + c ^ 2) ^ (3 / 2 : ℝ) * Real.sqrt |R ^ 2 - c ^ 2| / (4 * R ^ 2)
    ∃ T : Affine.Triangle ℝ Plane, IsInPonceletFamily S D T ∧ IsAcuteTriangle T ∧
      IsSymmetricWrtFocalAxis D T ∧ T.volume = m := by
  intro R c m; obtain ⟨T₀, hT₀⟩ := (isThreePonceletPair_iff S D).mp hPair
  obtain ⟨_, _, hR⟩ := poncelet_sphere_params'' hT₀; obtain ⟨F, hF⟩ := D.exists_focus
  obtain ⟨hα, hβ⟩ := center_alpha_beta_eq hT₀ hCenter
  obtain ⟨T, hT, hx0⟩ := mkTri_focal_symm hCenter hF hc hR hcR hα hβ
  have hAc := (isAcuteTriangle_iff_linearEccentricity_lt_of_center hT hCenter).mpr hcR
  have hm_nn : 0 ≤ m := by dsimp [m]; rw [rpow_three_halves (by positivity)]; positivity
  have hid := center_vol_sq_sub_min_sq_acute hT hCenter hAc hF hc 0
  change T.volume ^ 2 - m ^ 2 = _ at hid; rw [hx0] at hid
  have hm_eq := center_area_attained_from_coord hm_nn
    (by rw [show m ^ 2 - T.volume ^ 2 = -(T.volume ^ 2 - m ^ 2) by ring, hid]; ring)
  exact ⟨T, hT, hAc, (thm_7_2_min_of_center_acute hT hCenter hc hAc).2.mp hm_eq, hm_eq⟩

/-- When `S.center = D.center` and `T ∈ P(S, D)` is obtuse (`R < c`), `T` cannot be symmetric
with respect to the focal axis of `D` (since `(±R, 0)` lies strictly inside `D`). -/
theorem not_isSymmetricWrtFocalAxis_of_center_obtuse {S : EuclideanGeometry.Sphere Plane}
    {D : CentralConic} {T : Affine.Triangle ℝ Plane} (hT : IsInPonceletFamily S D T)
    (hCenter : S.center = D.center) (hOb : IsObtuseTriangle T) : ¬ IsSymmetricWrtFocalAxis D T := by
  intro hSym; obtain ⟨_, _, hR⟩ := poncelet_sphere_params'' hT
  have hRc := (isObtuseTriangle_iff_lt_linearEccentricity_of_center hT hCenter).mp hOb
  have hc : 0 < D.linearEccentricity := lt_trans hR hRc; obtain ⟨F, hF⟩ := D.exists_focus
  obtain ⟨i₀, hy0⟩ := (isSymmetricWrtFocalAxis_iff_exists_y_zero hT hCenter hF hc).mp hSym
  obtain ⟨hxy, _, hrad, _⟩ := poncelet_center_area_formula_frame hT hCenter hF hc i₀
  rw [hy0, zero_pow (by norm_num), add_zero] at hxy
  rw [hxy, show (S.radius ^ 2 + D.linearEccentricity ^ 2) ^ 3 *
    (3 * S.radius ^ 2 - D.linearEccentricity ^ 2) -
    16 * S.radius ^ 4 * D.linearEccentricity ^ 2 * S.radius ^ 2 =
    (S.radius ^ 2 - D.linearEccentricity ^ 2) ^ 3 *
      (3 * S.radius ^ 2 + D.linearEccentricity ^ 2) by ring] at hrad
  linarith [mul_neg_of_neg_of_pos
    (Odd.pow_neg (by decide : Odd 3) (by nlinarith [sq_lt_sq' (by linarith) hRc] :
      S.radius ^ 2 - D.linearEccentricity ^ 2 < 0))
    (by positivity : 0 < 3 * S.radius ^ 2 + D.linearEccentricity ^ 2)]

/-- Counterexample witness to the unrepaired minimal-area claim in Theorem `thm:7.2`(b) for obtuse
concentric Poncelet triangles: at `R = 5, c = 7`, every triangle in `P(S, D)` is obtuse, `P(S, D)`
contains triangles of arbitrarily small positive area, and no triangle attains a minimum area. -/
theorem thm_7_2_min_fails_for_obtuse :
    let R : ℝ := 5; let c : ℝ := 7
    let S : EuclideanGeometry.Sphere Plane := { center := 0, radius := R }
    let D := CentralConic.standardConic ((R ^ 2 + c ^ 2) ^ 2 / (4 * R ^ 2))
      ((R ^ 2 - c ^ 2) ^ 2 / (4 * R ^ 2)) (by norm_num) (by norm_num)
    D.IsEllipse ∧ S.center = D.center ∧ 0 < D.linearEccentricity ∧
      S.radius < D.linearEccentricity ∧ IsThreePonceletPair S D ∧
      (∀ T : Affine.Triangle ℝ Plane, IsInPonceletFamily S D T → IsObtuseTriangle T) ∧
      (∀ ε : ℝ, 0 < ε → ∃ T : Affine.Triangle ℝ Plane, IsInPonceletFamily S D T ∧ T.volume < ε) ∧
      (∀ T : Affine.Triangle ℝ Plane, IsInPonceletFamily S D T →
        ∃ T' : Affine.Triangle ℝ Plane, IsInPonceletFamily S D T' ∧ T'.volume < T.volume) := by
  intro R c S D
  have hD_α : D.alpha = 1369 / 25 := by
    rw [standardConic_alpha (by norm_num) (by norm_num) (by norm_num)]; norm_num
  have hD_β : D.beta = 144 / 25 := by
    rw [standardConic_beta (by norm_num) (by norm_num) (by norm_num)]; norm_num
  have hCenter : S.center = D.center := (CentralConic.standardConic_center _ _ _ _).symm
  have hc_val : D.linearEccentricity = 7 := by
    have hsq := D.linearEccentricity_sq; rw [hD_α, hD_β] at hsq
    nlinarith [D.linearEccentricity_nonneg]
  have hPair : IsThreePonceletPair S D := by
    obtain ⟨T₀, hT₀, _⟩ := mkTri_minor_symm hCenter
      (standardConic_isFocus (by norm_num) (by norm_num) (by norm_num : (7 : ℝ) ^ 2 = _))
      (by linarith) (by norm_num : (0 : ℝ) < S.radius) (by rw [hD_α, hc_val]; norm_num)
      (by rw [hD_β, hc_val]; norm_num) (by rw [hc_val]; norm_num)
    exact (isThreePonceletPair_iff S D).mpr ⟨T₀, hT₀⟩
  have hsmall : ∀ ε : ℝ, 0 < ε →
      ∃ T : Affine.Triangle ℝ Plane, IsInPonceletFamily S D T ∧ T.volume < ε := by
    intro ε hε; let x₀ : ℝ := Real.sqrt ((5 ^ 2 + 7 ^ 2) * (3 * 5 ^ 2 - 7 ^ 2)) / (2 * 7)
    have hx0_sq : x₀ ^ 2 = 481 / 49 := by
      dsimp [x₀]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hx0_bds : 3 < x₀ ∧ x₀ < 5 :=
      ⟨by nlinarith [show 0 < x₀ by dsimp [x₀]; positivity], by nlinarith⟩
    let δ : ℝ := min (1 / 2) (ε / 200)
    obtain ⟨x, hx1, hx2⟩ := exists_between
      (max_lt hx0_bds.1 (sub_lt_self x₀ (lt_min (by norm_num) (by positivity) : 0 < δ)))
    have hx_gt3 : 3 < x := lt_of_le_of_lt (le_max_left _ _) hx1
    have hx_lt5 : x < 5 := lt_trans hx2 hx0_bds.2
    have hdx : x₀ - x < ε / 200 := by
      linarith [lt_of_le_of_lt (le_max_right _ _) hx1, min_le_right (1 / 2 : ℝ) (ε / 200)]
    have hrad : 0 ≤ 25 - x ^ 2 := by nlinarith
    let p : Plane := pt x (Real.sqrt (25 - x ^ 2))
    have hpS : p ∈ S := (EuclideanGeometry.mem_sphere).mpr ((sq_eq_sq₀ dist_nonneg (by norm_num)).mp
      (by rw [dist_sq_plane_eq]; simp only [S, p, pt_apply_zero, pt_apply_one, PiLp.zero_apply,
        sub_zero, Real.sq_sqrt hrad]; ring : dist p S.center ^ 2 = 5 ^ 2))
    have hpExt : p ∈ D.exteriorRegion := by
      rw [CentralConic.mem_exteriorRegion_iff, hD_β, standardConic_quadForm,
        CentralConic.standardConic_center, sub_zero, quadEval2_apply]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, p, pt_apply_zero,
        pt_apply_one, zero_mul, add_zero, zero_add]
      rw [show Real.sqrt (25 - x ^ 2) * (((5 ^ 2 - 7 ^ 2 : ℝ) ^ 2 / (4 * 5 ^ 2))⁻¹ *
          Real.sqrt (25 - x ^ 2)) = 25 / 144 * Real.sqrt (25 - x ^ 2) ^ 2 by ring,
        Real.sq_sqrt hrad, show (144 / 25 : ℝ) * (x * (((5 ^ 2 + 7 ^ 2) ^ 2 / (4 * 5 ^ 2))⁻¹ * x) +
        25 / 144 * (25 - x ^ 2) - 1) = (658489 - 30625 * x ^ 2) / 34225 by ring]; nlinarith
    have hpPed : p ∉ D.pedalCurve S.center := by
      rw [hCenter, CentralConic.standardConic_center]; intro hped
      have hmem : p ∈ Metric.sphere (0 : Plane) 5 ∩ D.pedalCurve 0 :=
        ⟨by simpa [S, EuclideanGeometry.mem_sphere] using hpS, hped⟩
      rw [pedal_inter_circumsphere_center_coords (R := 5) (c := 7)
        (by norm_num) (by norm_num) (by norm_num)] at hmem
      have hs : (Real.sqrt ((5 ^ 2 + 7 ^ 2) * (3 * 5 ^ 2 - 7 ^ 2)) / (2 * 7)) ^ 2 =
          481 / 49 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      have hpx_sq : p 0 ^ 2 = 481 / 49 := by
        rcases hmem with h | h | h | h <;> rw [h] <;> simp only [pt_apply_zero, neg_sq, hs]
      rw [pt_apply_zero] at hpx_sq; nlinarith
    obtain ⟨T, hT, hT0⟩ := (poncelet_center_exterior_arc_vertices_of_radius_gt hPair hCenter
      (by change 5 < D.linearEccentricity; linarith) p hpS).mpr ⟨hpExt, hpPed⟩
    have hvol := poncelet_center_area_formula (R := 5) (c := 7)
      (by norm_num) (by norm_num) (by norm_num) hT 0
    dsimp only at hvol; rw [show T.points 0 0 = x by rw [hT0]; exact pt_apply_zero _ _] at hvol
    have habs : |(5 ^ 2 - 7 ^ 2) ^ 2 - 4 * (5 ^ 4 - 7 ^ 2 * x ^ 2)| = 196 * (x₀ ^ 2 - x ^ 2) := by
      rw [show (5 ^ 2 - 7 ^ 2 : ℝ) ^ 2 - 4 * (5 ^ 4 - 7 ^ 2 * x ^ 2) =
        -(196 * (x₀ ^ 2 - x ^ 2)) by rw [hx0_sq]; ring, abs_neg, abs_of_nonneg (by nlinarith)]
    have h1 : 196 * (x₀ ^ 2 - x ^ 2) * Real.sqrt ((5 ^ 2 + 7 ^ 2) ^ 3 * (3 * 5 ^ 2 - 7 ^ 2) -
        16 * 5 ^ 4 * 7 ^ 2 * x ^ 2) ≤ (1960 * (x₀ - x)) * 4000 :=
      mul_le_mul (by nlinarith [show x₀ ^ 2 - x ^ 2 = (x₀ - x) * (x₀ + x) by ring])
        ((Real.sqrt_le_sqrt (by nlinarith [sq_nonneg x])).trans_eq (Real.sqrt_sq (by norm_num)))
        (Real.sqrt_nonneg _) (by positivity)
    have h2 : (1960 * (x₀ - x)) * 4000 / (4 * 5 ^ 2 * ((5 ^ 2 + 7 ^ 2) ^ 2 - 4 * 7 ^ 2 * x ^ 2)) ≤
        (1960 * (x₀ - x)) * 4000 / 57600 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) (by nlinarith)
    refine ⟨T, hT, ?_⟩; rw [hvol, habs]
    have h3 := (div_le_div_of_nonneg_right h1 (by nlinarith)).trans h2; linarith
  exact ⟨by rw [D.isEllipse_iff, hD_β]; norm_num, hCenter, by linarith,
    by change 5 < D.linearEccentricity; linarith, hPair,
    fun T hT ↦ (isObtuseTriangle_iff_lt_linearEccentricity_of_center hT hCenter).mpr
      (by change 5 < D.linearEccentricity; linarith), hsmall,
    fun T _ ↦ hsmall T.volume (triangle_volume_pos T)⟩

end Theorem72

section Corollary71

private lemma rpow_three_halves_mul_sqrt_div {X Y R : ℝ} (hX : 0 < X) (hY : 0 ≤ Y) (hR : 0 < R) :
    X ^ (3 / 2 : ℝ) * Real.sqrt Y / (4 * R ^ 2) =
      (X / (2 * R)) * Real.sqrt ((Y / (2 * R)) * (X / (2 * R))) := by
  rw [rpow_three_halves hX.le,
    show (Y / (2 * R)) * (X / (2 * R)) = (Y * X) / (2 * R) ^ 2 by ring,
    Real.sqrt_div (mul_nonneg hY hX.le), Real.sqrt_sq (by positivity), Real.sqrt_mul hY]; ring

private lemma center_semiMajor_sub_semiMinor_eq {S : EuclideanGeometry.Sphere Plane}
    {D : CentralConic} {T : Affine.Triangle ℝ Plane} (hT : IsInPonceletFamily S D T)
    (hCenter : S.center = D.center) :
    D.semiMajor = (S.radius ^ 2 + D.linearEccentricity ^ 2) / (2 * S.radius) ∧
      D.semiMinor = |S.radius ^ 2 - D.linearEccentricity ^ 2| / (2 * S.radius) ∧
      0 < S.radius ∧ D.linearEccentricity ^ 2 < 3 * S.radius ^ 2 := by
  obtain ⟨_, _, hR⟩ := poncelet_sphere_params'' hT
  obtain ⟨_, ha, hb⟩ := isEllipse_and_axes_of_poncelet_center hT hCenter
  exact ⟨ha, hb, hR, poncelet_center_circumradius_ineq hT hCenter⟩

/-- Corollary `cor:7.1`(a) (acute case): when `S.center = D.center` and `T ∈ P(S, D)` is acute,
`T.volume ≤ (a + 2b) √(a(a + 2b))`, with equality if and only if `T` is symmetric with respect to
the minor axis of `D`. -/
theorem cor_7_1_max_acute {S : EuclideanGeometry.Sphere Plane} {D : CentralConic}
    {T : Affine.Triangle ℝ Plane} (hT : IsInPonceletFamily S D T)
    (hCenter : S.center = D.center) (hc : 0 < D.linearEccentricity) (hAc : IsAcuteTriangle T) :
    let a := D.semiMajor; let b := D.semiMinor
    T.volume ≤ (a + 2 * b) * Real.sqrt (a * (a + 2 * b)) ∧
      (T.volume = (a + 2 * b) * Real.sqrt (a * (a + 2 * b)) ↔ IsSymmetricWrtMinorAxis D T) := by
  intro a b; obtain ⟨ha, hb, hR, _⟩ := center_semiMajor_sub_semiMinor_eq hT hCenter
  have hcR := (isAcuteTriangle_iff_linearEccentricity_lt_of_center hT hCenter).mp hAc
  have ha2b : a + 2 * b = (3 * S.radius ^ 2 - D.linearEccentricity ^ 2) / (2 * S.radius) := by
    dsimp [a, b]; rw [ha, hb, abs_of_pos (by nlinarith [hc])]; field_simp [hR.ne']; ring
  rw [← show (3 * S.radius ^ 2 - D.linearEccentricity ^ 2) ^ (3 / 2 : ℝ) *
      Real.sqrt (S.radius ^ 2 + D.linearEccentricity ^ 2) / (4 * S.radius ^ 2) =
      (a + 2 * b) * Real.sqrt (a * (a + 2 * b)) by
    rw [rpow_three_halves_mul_sqrt_div (by linarith) (by positivity) hR, ← ha, ← ha2b]]
  exact thm_7_2_max_of_center hT hCenter hc

/-- Corollary `cor:7.1`(a) (obtuse case): when `S.center = D.center` and `T ∈ P(S, D)` is obtuse,
`0 < a - 2b` and `T.volume ≤ (a - 2b) √(a(a - 2b))`, with equality if and only if `T` is symmetric
with respect to the minor axis of `D`. -/
theorem cor_7_1_max_obtuse {S : EuclideanGeometry.Sphere Plane} {D : CentralConic}
    {T : Affine.Triangle ℝ Plane} (hT : IsInPonceletFamily S D T)
    (hCenter : S.center = D.center) (hc : 0 < D.linearEccentricity) (hOb : IsObtuseTriangle T) :
    let a := D.semiMajor; let b := D.semiMinor
    0 < a - 2 * b ∧ T.volume ≤ (a - 2 * b) * Real.sqrt (a * (a - 2 * b)) ∧
      (T.volume = (a - 2 * b) * Real.sqrt (a * (a - 2 * b)) ↔ IsSymmetricWrtMinorAxis D T) := by
  intro a b; obtain ⟨ha, hb, hR, hc3⟩ := center_semiMajor_sub_semiMinor_eq hT hCenter
  have hRc := (isObtuseTriangle_iff_lt_linearEccentricity_of_center hT hCenter).mp hOb
  have ha2b : a - 2 * b = (3 * S.radius ^ 2 - D.linearEccentricity ^ 2) / (2 * S.radius) := by
    dsimp [a, b]; rw [ha, hb, abs_of_neg (by nlinarith [hR])]; field_simp [hR.ne']; ring
  rw [← show (3 * S.radius ^ 2 - D.linearEccentricity ^ 2) ^ (3 / 2 : ℝ) *
      Real.sqrt (S.radius ^ 2 + D.linearEccentricity ^ 2) / (4 * S.radius ^ 2) =
      (a - 2 * b) * Real.sqrt (a * (a - 2 * b)) by
    rw [rpow_three_halves_mul_sqrt_div (by linarith) (by positivity) hR, ← ha, ← ha2b]]
  exact ⟨by rw [ha2b]; positivity, thm_7_2_max_of_center hT hCenter hc⟩

/-- Corollary `cor:7.1`(b) (repaired acute minimal area): when `S.center = D.center` and
`T ∈ P(S, D)` is acute, `(2a + b) √(b(2a + b)) ≤ T.volume`, with equality if and only if `T` is
symmetric with respect to the focal axis of `D`. -/
theorem cor_7_1_min_acute_repaired {S : EuclideanGeometry.Sphere Plane} {D : CentralConic}
    {T : Affine.Triangle ℝ Plane} (hT : IsInPonceletFamily S D T)
    (hCenter : S.center = D.center) (hc : 0 < D.linearEccentricity) (hAc : IsAcuteTriangle T) :
    let a := D.semiMajor; let b := D.semiMinor
    (2 * a + b) * Real.sqrt (b * (2 * a + b)) ≤ T.volume ∧
      (T.volume = (2 * a + b) * Real.sqrt (b * (2 * a + b)) ↔ IsSymmetricWrtFocalAxis D T) := by
  intro a b; obtain ⟨ha, hb, hR, _⟩ := center_semiMajor_sub_semiMinor_eq hT hCenter
  have hcR := (isAcuteTriangle_iff_linearEccentricity_lt_of_center hT hCenter).mp hAc
  have hdiff_pos : 0 < S.radius ^ 2 - D.linearEccentricity ^ 2 := by nlinarith [hc]
  have hb_eq : b = (S.radius ^ 2 - D.linearEccentricity ^ 2) / (2 * S.radius) := by
    dsimp [b]; rw [hb, abs_of_pos hdiff_pos]
  have h2ab : 2 * a + b = (3 * S.radius ^ 2 + D.linearEccentricity ^ 2) / (2 * S.radius) := by
    dsimp [a]; rw [ha, hb_eq]; field_simp [hR.ne']; ring
  rw [← show (3 * S.radius ^ 2 + D.linearEccentricity ^ 2) ^ (3 / 2 : ℝ) *
      Real.sqrt |S.radius ^ 2 - D.linearEccentricity ^ 2| / (4 * S.radius ^ 2) =
      (2 * a + b) * Real.sqrt (b * (2 * a + b)) by
    rw [abs_of_pos hdiff_pos,
      rpow_three_halves_mul_sqrt_div (by positivity) hdiff_pos.le hR, ← hb_eq, ← h2ab]]
  exact thm_7_2_min_of_center_acute hT hCenter hc hAc

/-- Counterexample witness refuting the `-` sign in Corollary `cor:7.1`(b) (`main.tex` L1458): at
`R = 2, c = 1` (`a = 5/4, b = 3/4`), every triangle in `P(S, D)` is acute with area strictly
greater than `(2a - b) √(b(2a - b)) = 7 √21 / 16`, and the minimal triangle attains the true
minimum `(2a + b) √(b(2a + b)) = 13 √39 / 16`. -/
theorem cor_7_1_min_sign_counterexample :
    let S : EuclideanGeometry.Sphere Plane := { center := 0, radius := 2 }
    let D := CentralConic.standardConic (25 / 16) (9 / 16) (by norm_num) (by norm_num)
    D.IsEllipse ∧ S.center = D.center ∧ 0 < D.linearEccentricity ∧
      D.semiMajor = 5 / 4 ∧ D.semiMinor = 3 / 4 ∧ IsThreePonceletPair S D ∧
      (∀ T : Affine.Triangle ℝ Plane, IsInPonceletFamily S D T → IsAcuteTriangle T ∧
        (2 * D.semiMajor + D.semiMinor) *
          Real.sqrt (D.semiMinor * (2 * D.semiMajor + D.semiMinor)) ≤ T.volume ∧
        (2 * D.semiMajor - D.semiMinor) *
          Real.sqrt (D.semiMinor * (2 * D.semiMajor - D.semiMinor)) < T.volume) ∧
      (∃ T : Affine.Triangle ℝ Plane, IsInPonceletFamily S D T ∧
        IsAcuteTriangle T ∧ IsSymmetricWrtFocalAxis D T ∧
        T.volume = (2 * D.semiMajor + D.semiMinor) *
          Real.sqrt (D.semiMinor * (2 * D.semiMajor + D.semiMinor)) ∧
        T.volume ≠ (2 * D.semiMajor - D.semiMinor) *
          Real.sqrt (D.semiMinor * (2 * D.semiMajor - D.semiMinor))) := by
  intro S D
  have hD_α : D.alpha = 25 / 16 := standardConic_alpha (by norm_num) (by norm_num) (by norm_num)
  have hD_β : D.beta = 9 / 16 := standardConic_beta (by norm_num) (by norm_num) (by norm_num)
  have hCenter : S.center = D.center := (CentralConic.standardConic_center _ _ _ _).symm
  have hc_val : D.linearEccentricity = 1 := by
    have hsq := D.linearEccentricity_sq; rw [hD_α, hD_β] at hsq
    nlinarith [D.linearEccentricity_nonneg]
  have hc_pos : 0 < D.linearEccentricity := by linarith
  have hcR : D.linearEccentricity < S.radius := by change D.linearEccentricity < 2; linarith
  obtain ⟨T₀, hT₀, _⟩ := mkTri_focal_symm hCenter
    (standardConic_isFocus (by norm_num) (by norm_num) (by norm_num : (1 : ℝ) ^ 2 = _))
    hc_pos (by norm_num : (0 : ℝ) < S.radius) hcR (by rw [hD_α, hc_val]; norm_num)
    (by rw [hD_β, hc_val]; norm_num)
  have hPair : IsThreePonceletPair S D := (isThreePonceletPair_iff S D).mpr ⟨T₀, hT₀⟩
  obtain ⟨ha, hb, _, _⟩ := center_semiMajor_sub_semiMinor_eq hT₀ hCenter
  have ha_val : D.semiMajor = 5 / 4 := by rw [ha, hc_val]; norm_num
  have hb_val : D.semiMinor = 3 / 4 := by rw [hb, hc_val]; norm_num
  have hlt_min :
      (2 * D.semiMajor - D.semiMinor) * Real.sqrt (D.semiMinor * (2 * D.semiMajor - D.semiMinor)) <
        (2 * D.semiMajor + D.semiMinor) *
          Real.sqrt (D.semiMinor * (2 * D.semiMajor + D.semiMinor)) := by
    rw [ha_val, hb_val]; refine (sq_lt_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
  obtain ⟨T_min, hT_min, hAc_min, hSym_min, _⟩ :=
    thm_7_2_min_attained_of_center_acute hPair hCenter hc_pos hcR
  have hVol_eq := (cor_7_1_min_acute_repaired hT_min hCenter hc_pos hAc_min).2.mpr hSym_min
  refine ⟨by rw [D.isEllipse_iff, hD_β]; norm_num, hCenter, hc_pos, ha_val, hb_val, hPair,
    fun T hT ↦ ?_, ⟨T_min, hT_min, hAc_min, hSym_min, hVol_eq, by linarith⟩⟩
  have hAc := (isAcuteTriangle_iff_linearEccentricity_lt_of_center hT hCenter).mpr hcR
  have hge := (cor_7_1_min_acute_repaired hT hCenter hc_pos hAc).1
  exact ⟨hAc, hge, lt_of_lt_of_le hlt_min hge⟩

end Corollary71

end Papers.arxiv_2603_28822
