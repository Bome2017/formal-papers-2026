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

/-!
# Section 2: Properties of Triangles Circumscribed about Central Conics

Formalizes Section 2 (`prop:2.1`--`rem:2.2`, `eq:2.4`--`eq:2.10`) of `arXiv:2603.28822v1` under
standard Lean axioms: right triangles (`prop:2.1`), obliqueness (`prop:2.2`), circumradius bounds
(`lemm:2.1`), concentric ellipse axes, completion, and acute/obtuse criteria (`prop:2.3`, `cor:2.1`,
`cor:2.3`), focus-at-circumcenter criteria (`prop:2.4`, `cor:2.2`, `cor:2.4`, `cor:2.5`), congruent
orthocenter circles (`prop:2.5`), Cassini ovals (`rem:2.1`), and circumcenter loci (`rem:2.2`).

## Source correspondence & errata

* `main.tex` (`arXiv:2603.28822v1`): Section 2.
* Errata: `prop:2.3`(b) and `cor:2.3`(b) exclude `S ∩ D.pedalCurve S.center` inside
  `D.exteriorRegion` (degenerate doubled chords); `prop:2.4`(b) excludes a finite set
  `E ⊇ D.pedalCurve S.center ∩ S`.
-/

public section

namespace Papers.arxiv_2603_28822

open Matrix EuclideanGeometry InnerProductSpace Complex Polynomial
open scoped RealInnerProductSpace

section Helpers

private lemma poncelet_sphere_params {S : EuclideanGeometry.Sphere Plane} {D : CentralConic}
    {T : Affine.Triangle ℝ Plane} (hT : IsInPonceletFamily S D T) :
    T.circumcenter = S.center ∧ T.circumradius = S.radius ∧ 0 < S.radius := by
  have h := (isInPonceletFamily_iff S D T).mp hT
  have hR : T.circumradius = S.radius := by
    simpa [Affine.Simplex.circumsphere_radius] using congr_arg EuclideanGeometry.Sphere.radius h.1
  exact ⟨by simpa [Affine.Simplex.circumsphere_center] using
    congr_arg EuclideanGeometry.Sphere.center h.1, hR, hR ▸ circumradius_pos T⟩

private lemma four_conicSign_mul_ne_zero (D : CentralConic) {R : ℝ} (hR : 0 < R) :
    4 * D.conicSign * D.semiMinor ^ 2 * R ^ 2 ≠ 0 := by
  rw [mul_assoc 4, D.conicSign_mul_semiMinor_sq]
  exact mul_ne_zero (mul_ne_zero (by norm_num) D.beta_ne_zero) (pow_ne_zero 2 hR.ne')

private lemma complex_ne_zero_of_mul_star_R {z : ℂ} {R : ℝ} (hR : 0 < R)
    (hz : z * star z = (R : ℂ) ^ 2) : z ≠ 0 := fun h ↦ by
  rw [h, zero_mul] at hz; have hre := congr_arg Complex.re hz; simp [sq] at hre
  nlinarith [sq_pos_of_pos hR]

private lemma eq_of_pointReflection_eq_self {c p : Plane}
    (h : Equiv.pointReflection c p = p) : p = c := by
  rw [Equiv.pointReflection_apply, vsub_eq_sub, vadd_eq_add] at h
  exact plane_ext (by have := congr_arg (· 0) h; simp at this; linarith)
    (by have := congr_arg (· 1) h; simp at this; linarith)

private lemma dist_self_pointReflection (c p : Plane) :
    dist p (Equiv.pointReflection c p) = 2 * dist p c := by
  have hs : p - Equiv.pointReflection c p = (2 : ℝ) • (p - c) := by
    rw [Equiv.pointReflection_apply, vsub_eq_sub, vadd_eq_add]; ext i; simp; ring
  rw [dist_eq_norm, hs, norm_smul, Real.norm_of_nonneg (by norm_num), dist_eq_norm]

private lemma complex_circ_pt_props {O : Plane} {R : ℝ} (hR : 0 < R) {w : ℂ}
    (hw : w * star w = (R : ℂ) ^ 2) :
    toC (O + pt w.re w.im - O) = w ∧ dist (O + pt w.re w.im) O = R := by
  have hre := congr_arg Complex.re hw; simp [Complex.mul_re, sq] at hre
  have hsq : dist (O + pt w.re w.im) O ^ 2 = R ^ 2 := by
    rw [dist_sq_plane_eq]; simp only [PiLp.add_apply, pt_apply_zero, pt_apply_one]; linarith
  exact ⟨by rw [show O + pt w.re w.im - O = pt w.re w.im by abel, ofC_toC],
    by nlinarith [dist_nonneg (x := O + pt w.re w.im) (y := O), hR]⟩

private lemma complex_ne_focus_of_ne {D : CentralConic} {F O p : Plane}
    (h1 : p ≠ F) (h2 : p ≠ Equiv.pointReflection D.center F) :
    toC (p - O) ≠ toC (D.center - O) + toC (F - D.center) ∧
      toC (p - O) ≠ toC (D.center - O) - toC (F - D.center) :=
  ⟨fun h ↦ h1 ((sub_left_inj (a := O)).mp (toC_inj (by rw [h, ← toC_add]; congr 1; abel))),
   fun h ↦ h2 ((sub_left_inj (a := O)).mp (toC_inj (by
     rw [h, ← toC_sub, Equiv.pointReflection_apply, vsub_eq_sub, vadd_eq_add]; congr 1; abel)))⟩

private lemma two_circles_inter_subset_two_points {O₁ O₂ : Plane} (hne : O₁ ≠ O₂) (r₁ r₂ : ℝ) :
    ∃ h₁ h₂ : Plane, ∀ h : Plane, dist h O₁ = r₁ → dist h O₂ = r₂ → h = h₁ ∨ h = h₂ := by
  let v := O₂ - O₁; let d := v 0 ^ 2 + v 1 ^ 2
  have hd : d ≠ 0 := by
    change (O₂ 0 - O₁ 0) ^ 2 + (O₂ 1 - O₁ 1) ^ 2 ≠ 0
    rw [← dist_sq_plane_eq]; exact pow_ne_zero 2 (dist_pos.mpr hne.symm).ne'
  let C₁ := (r₁ ^ 2 - r₂ ^ 2 + d) / 2; let s := Real.sqrt (max 0 (r₁ ^ 2 * d - C₁ ^ 2))
  let mk (t : ℝ) : Plane := O₁ + pt ((C₁ * v 0 - t * v 1) / d) ((C₁ * v 1 + t * v 0) / d)
  refine ⟨mk s, mk (-s), fun h hr1 hr2 ↦ ?_⟩
  have hu1 : (h 0 - O₁ 0) ^ 2 + (h 1 - O₁ 1) ^ 2 = r₁ ^ 2 := by
    rw [← dist_sq_plane_eq]; exact congr_arg (· ^ 2) hr1
  have hu2 : (h 0 - O₁ 0 - v 0) ^ 2 + (h 1 - O₁ 1 - v 1) ^ 2 = r₂ ^ 2 := by
    simpa only [v, PiLp.sub_apply, sub_sub_sub_cancel_right] using
      by rw [← dist_sq_plane_eq]; exact congr_arg (· ^ 2) hr2
  have hC₁ : (h 0 - O₁ 0) * v 0 + (h 1 - O₁ 1) * v 1 = C₁ := by dsimp [C₁, d]; linarith
  let C₂ := -(h 0 - O₁ 0) * v 1 + (h 1 - O₁ 1) * v 0
  have hC₂ : C₂ ^ 2 = s ^ 2 := by
    have hnn : 0 ≤ r₁ ^ 2 * d - C₁ ^ 2 := by
      have : C₁ ^ 2 + C₂ ^ 2 = r₁ ^ 2 * d := by rw [← hC₁, ← hu1]; dsimp [C₂, d]; ring
      linarith [sq_nonneg C₂]
    dsimp [s]; rw [max_eq_right hnn, Real.sq_sqrt hnn, ← hC₁, ← hu1]; dsimp [C₂, d]; ring
  have hsolve (t : ℝ) (ht : C₂ = t) : h = mk t := by
    apply plane_ext <;> simp only [mk, PiLp.add_apply, pt_apply_zero, pt_apply_one] <;>
      field_simp [hd] <;> dsimp [d] <;>
      [linear_combination v 0 * hC₁ - v 1 * ht; linear_combination v 1 * hC₁ + v 0 * ht]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hC₂ with h | h <;> [left; right] <;> exact hsolve _ h

private noncomputable def mkTri {S : EuclideanGeometry.Sphere Plane} {p q r : Plane}
    (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    Affine.Triangle ℝ Plane where
  points := ![p, q, r]
  independent := affineIndependent_iff_not_collinear_set.mpr
    (circle_three_points_not_collinear (EuclideanGeometry.mem_sphere.mp hp)
      (EuclideanGeometry.mem_sphere.mp hq) (EuclideanGeometry.mem_sphere.mp hr) hpq hpr hqr)

private lemma mkTri_circumsphere {S : EuclideanGeometry.Sphere Plane} {p q r : Plane}
    (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    (mkTri hp hq hr hpq hpr hqr).circumsphere = S := by
  let T := mkTri hp hq hr hpq hpr hqr
  have hmem : S.center ∈ affineSpan ℝ (Set.range T.points) := by
    rw [T.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
      (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])]; exact AffineSubspace.mem_top _ _ _
  exact (T.circumsphere_unique_dist_eq.2 S ⟨hmem, fun _ ⟨i, e⟩ ↦
    e ▸ by fin_cases i <;> [exact hp; exact hq; exact hr]⟩).symm

private lemma focus_offset_sq {D : CentralConic} {F : Plane} (hF : D.IsFocus F) :
    (F 0 - D.center 0) ^ 2 + (F 1 - D.center 1) ^ 2 = D.alpha - D.beta := by
  have hd2 : dist F D.center ^ 2 = D.linearEccentricity ^ 2 := by rw [D.dist_focus_center hF]
  rwa [dist_sq_plane_eq, D.linearEccentricity_sq] at hd2

private lemma quadEval2_invQuadForm_of_focus {D : CentralConic} {F : Plane} (hF : D.IsFocus F)
    (n : Fin 2 → ℝ) : quadEval2 D.invQuadForm n = D.beta * (n 0 ^ 2 + n 1 ^ 2) +
      (n 0 * (F 0 - D.center 0) + n 1 * (F 1 - D.center 1)) ^ 2 := by
  rw [quadEval2_apply, D.invQuadForm_eq_of_focus hF]; simp; ring

private lemma quadEval2_quadForm_ge_of_isEllipse {D : CentralConic} (hEll : D.IsEllipse)
    (v : Plane) : (v 0 ^ 2 + v 1 ^ 2) / D.alpha ≤ quadEval2 D.quadForm (WithLp.ofLp v) := by
  obtain ⟨F, hF⟩ := D.exists_focus; have hβ : 0 < D.beta := (D.isEllipse_iff).mp hEll
  have hi : D.invQuadForm⁻¹ = D.quadForm := by
    rw [CentralConic.invQuadForm_def, Matrix.nonsing_inv_nonsing_inv]
    exact isUnit_iff_ne_zero.mpr D.det_ne_zero
  have hq : D.alpha * D.beta * quadEval2 D.quadForm (WithLp.ofLp v) = D.beta * (v 0 ^ 2 + v 1 ^ 2) +
      (v 0 * (F 1 - D.center 1) - v 1 * (F 0 - D.center 0)) ^ 2 := by
    rw [quadEval2_def, ← hi, Matrix.inv_def, Ring.inverse_eq_inv', ← D.alpha_mul_beta, smul_mulVec,
      dotProduct_smul, smul_eq_mul,
      mul_inv_cancel_left₀ (mul_ne_zero D.alpha_ne_zero D.beta_ne_zero)]
    simp only [dotProduct, mulVec, Fin.sum_univ_two, adjugate_fin_two, D.invQuadForm_eq_of_focus hF,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hge : D.beta * (v 0 ^ 2 + v 1 ^ 2) ≤
      D.beta * (D.alpha * quadEval2 D.quadForm (WithLp.ofLp v)) := by
    rw [← mul_assoc, mul_comm D.beta D.alpha, hq]
    linarith [sq_nonneg (v 0 * (F 1 - D.center 1) - v 1 * (F 0 - D.center 0))]
  exact (div_le_iff₀ D.alpha_pos).mpr (by rw [mul_comm]; exact le_of_mul_le_mul_left hge hβ)

private lemma invQuadForm_eq_sq_of_mem_pedalCurve {D : CentralConic} {P Q : Plane}
    (hQ : Q ∈ D.pedalCurve P) (hne : Q ≠ P) :
    quadEval2 D.invQuadForm (WithLp.ofLp (Q - P)) =
      (dotProduct (WithLp.ofLp (Q - P)) (WithLp.ofLp (D.center - Q))) ^ 2 := by
  obtain ⟨F, hF⟩ := D.exists_focus; have hR : 0 < dist Q P := dist_pos.mpr hne
  have h0 := ponceletQ_self_eq_zero_of_mem_pedalCurve hF hR rfl hQ
  rw [ponceletQ_self_eq_iff hF hR rfl] at h0
  have h4u : (4 * toC (Q - P) ^ 2 : ℂ) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2
    (complex_ne_zero_of_mul_star_R hR (by rw [toC_mul_star, ← dist_eq_norm])))
  exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left h4u))

private lemma mem_pedalCurve_of_invQuadForm_eq {D : CentralConic} (hEll : D.IsEllipse)
    {O p : Plane} (hpO : p ≠ O)
    (heq : quadEval2 D.invQuadForm (WithLp.ofLp (p - O)) =
      (dotProduct (WithLp.ofLp (p - O)) (WithLp.ofLp (D.center - p))) ^ 2) :
    p ∈ D.pedalCurve O := by
  let n : Fin 2 → ℝ := WithLp.ofLp (p - O); let q : Plane := p + pt (-n 1) (n 0)
  have hnorm : n 0 ^ 2 + n 1 ^ 2 ≠ 0 := by
    change (p 0 - O 0) ^ 2 + (p 1 - O 1) ^ 2 ≠ 0
    rw [← dist_sq_plane_eq]; exact pow_ne_zero 2 (dist_pos.mpr hpO).ne'
  have hpq : p ≠ q := fun h ↦ hpO (plane_ext
    (by have h1 := congr_arg (· 1) h; simp [q, n] at h1; linarith)
    (by have h0 := congr_arg (· 0) h; simp [q, n] at h0; linarith))
  have hL (x : Plane) : x ∈ line[ℝ, p, q] ↔ dotProduct n (WithLp.ofLp (x - p)) = 0 := by
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]; constructor
    · rintro ⟨t, rfl⟩; rw [AffineMap.lineMap_apply_module]; simp [q, dotProduct, Fin.sum_univ_two]
      ring
    · intro hd; simp only [dotProduct, Fin.sum_univ_two, WithLp.ofLp_sub, Pi.sub_apply] at hd
      refine ⟨(n 0 * (x 1 - p 1) - n 1 * (x 0 - p 0)) / (n 0 ^ 2 + n 1 ^ 2), ?_⟩
      rw [AffineMap.lineMap_apply_module]; apply plane_ext <;> simp [q] <;> field_simp [hnorm] <;>
        [linear_combination -n 0 * hd; linear_combination -n 1 * hd]
  have hpos : 0 < quadEval2 D.invQuadForm n := by
    obtain ⟨F, hF⟩ := D.exists_focus; rw [quadEval2_invQuadForm_of_focus hF]
    nlinarith [sq_nonneg (n 0 * (F 0 - D.center 0) + n 1 * (F 1 - D.center 1)),
      mul_pos ((D.isEllipse_iff).mp hEll) (lt_of_le_of_ne (by positivity) hnorm.symm)]
  have hfin : Module.finrank ℝ (line[ℝ, p, q]).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair]; exact finrank_span_singleton (sub_ne_zero.mpr hpq)
  rw [CentralConic.mem_pedalCurve_iff]
  refine ⟨line[ℝ, p, q], (isTangent_of_normal_iff D hfin (fun h0 ↦ hnorm (by simp [h0])) hL).mpr
    ⟨heq, hpos.ne'⟩, left_mem_affineSpan_pair _ _ _, fun x hx ↦ ?_⟩
  have h0 := (hL x).mp hx; simp only [dotProduct, Fin.sum_univ_two, WithLp.ofLp_sub, Pi.sub_apply,
    n] at h0; rw [vsub_eq_sub, vsub_eq_sub, inner_plane_eq]; simp only [PiLp.sub_apply]; linarith

private lemma poncelet_center_foci_dists {D : CentralConic} {F O : Plane} (hF : D.IsFocus F)
    (hc : O = D.center) : dist O F = D.linearEccentricity ∧
      dist O (Equiv.pointReflection D.center F) = D.linearEccentricity :=
  ⟨by rw [hc, dist_comm, D.dist_focus_center hF],
   by rw [hc, dist_comm, D.dist_focus_center (CentralConic.isFocus_pointReflection_center hF)]⟩

private lemma ellipse_linearEccentricity_sq {D : CentralConic} (hEll : D.IsEllipse) :
    D.linearEccentricity ^ 2 = D.semiMajor ^ 2 - D.semiMinor ^ 2 := by
  rw [D.linearEccentricity_sq, D.semiMajor_sq, D.semiMinor_sq,
    abs_of_pos ((D.isEllipse_iff).mp hEll)]

private lemma ce_of_threePair {S : EuclideanGeometry.Sphere Plane} {D : CentralConic}
    (hPair : IsThreePonceletPair S D) : ∃ T₀, IsInPonceletFamily S D T₀ ∧ 0 < S.radius ∧
      ∀ F, D.IsFocus F →
        ponceletCE D.beta S.radius (toC (D.center - S.center)) (toC (F - D.center)) = 0 := by
  rcases (isThreePonceletPair_iff S D).mp hPair with ⟨T₀, hT₀⟩
  exact ⟨T₀, hT₀, (poncelet_sphere_params hT₀).2.2, fun F hF ↦
    (ponceletCE_eq_zero_iff D hF S.center S.radius).mpr (poncelet_chapple_euler_forward hT₀ hF)⟩

end Helpers

section RightTrianglesAndObliqueness

private lemma poncelet_triangle_other_roots {D : CentralConic} {F : Plane} (hF : D.IsFocus F)
    {S : EuclideanGeometry.Sphere Plane} {T : Affine.Triangle ℝ Plane}
    (hT : IsInPonceletFamily S D T) :
    let O := S.center; let R := S.radius; let u := toC (T.points 0 - O)
    let w₁ := toC (T.points 1 - O); let w₂ := toC (T.points 2 - O)
    let m := toC (D.center - O); let f₀ := toC (F - D.center)
    ponceletA R m f₀ u ≠ 0 ∧ w₁ ≠ w₂ ∧
      ponceletQ D.beta R m f₀ u w₁ = 0 ∧ ponceletQ D.beta R m f₀ u w₂ = 0 := by
  intro O R u w₁ w₂ m f₀; obtain ⟨_, _, hR⟩ := poncelet_sphere_params hT
  have hTeq := (isInPonceletFamily_iff S D T).mp hT
  have hsub := (isCircumscribed_iff T D).mp hTeq.2
  have dp (i : Fin 3) : dist (T.points i) O = R := by
    have hm := T.mem_circumsphere i; rwa [hTeq.1, EuclideanGeometry.mem_sphere] at hm
  have ht2 := hsub 2; rw [sideline_two] at ht2; have ht1 := hsub 1; rw [sideline_one] at ht1
  obtain ⟨hup, hum⟩ := complex_ne_focus_of_ne (D := D) (F := F) (O := O)
    (fun e ↦ focus_not_mem_of_isTangent hF ht2 (e ▸ left_mem_affineSpan_pair _ _ _))
    (fun e ↦ focus_not_mem_of_isTangent (CentralConic.isFocus_pointReflection_center hF)
      ht2 (e ▸ left_mem_affineSpan_pair _ _ _))
  exact ⟨ponceletA_ne_zero_of_ne_focus hR (by rw [toC_mul_star, ← dist_eq_norm, dp 0]) hup hum,
    fun e ↦ vertices_ne T (by decide) (sub_left_inj.mp (toC_inj e)),
    ((isTangent_line_iff_ponceletQ hF hR (dp 0) (dp 1) (vertices_ne T (by decide))).mp ht2).1,
    by rw [ponceletQ_symm]; exact ((isTangent_line_iff_ponceletQ hF hR (dp 2) (dp 0)
      (vertices_ne T (by decide)).symm).mp ht1).1⟩

private lemma reindex_isInPonceletFamily {S : EuclideanGeometry.Sphere Plane} {D : CentralConic}
    {T : Affine.Triangle ℝ Plane} (hT : IsInPonceletFamily S D T) (σ : Equiv.Perm (Fin 3)) :
    IsInPonceletFamily S D (T.reindex σ) := by
  rw [isInPonceletFamily_iff] at hT ⊢
  refine ⟨by rw [Affine.Simplex.circumsphere_reindex]; exact hT.1, (isCircumscribed_iff _ D).mpr ?_⟩
  have hsub := (isCircumscribed_iff T D).mp hT.2
  have h0 := hsub 0; rw [sideline_zero] at h0; have h1 := hsub 1; rw [sideline_one] at h1
  have h2 := hsub 2; rw [sideline_two] at h2
  have hline (a b : Fin 3) (hab : a ≠ b) : D.IsTangent line[ℝ, T.points a, T.points b] := by
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | exact h0 | exact h1 | exact h2 |
      (rw [AffineSubspace.affineSpan_pair_comm]; first | exact h0 | exact h1 | exact h2)
  intro i; fin_cases i <;> dsimp <;> [rw [sideline_zero]; rw [sideline_one]; rw [sideline_two]] <;>
    exact hline _ _ (σ.symm.injective.ne (by decide))

/-- At most one triangle (up to vertex permutation) in `P(S, D)` has a given vertex `p`. -/
theorem poncelet_unique_triangle_at_vertex {S : EuclideanGeometry.Sphere Plane}
    {D : CentralConic} {T₁ T₂ : Affine.Triangle ℝ Plane}
    (h1 : IsInPonceletFamily S D T₁) (h2 : IsInPonceletFamily S D T₂) {p : Plane}
    (hp1 : p ∈ Set.range T₁.points) (hp2 : p ∈ Set.range T₂.points) :
    Set.range T₁.points = Set.range T₂.points := by
  rcases hp1 with ⟨i₁, hi₁⟩; rcases hp2 with ⟨i₂, hi₂⟩
  let T₁' := T₁.reindex (Equiv.swap 0 i₁); let T₂' := T₂.reindex (Equiv.swap 0 i₂)
  have hp1' : T₁'.points 0 = p := by simpa [T₁'] using hi₁
  have hp2' : T₂'.points 0 = p := by simpa [T₂'] using hi₂
  obtain ⟨F, hF⟩ := D.exists_focus
  obtain ⟨hA, hw12, hQ1, hQ2⟩ :=
    poncelet_triangle_other_roots hF (reindex_isInPonceletFamily h1 (Equiv.swap 0 i₁))
  obtain ⟨_, _, hQ1', hQ2'⟩ :=
    poncelet_triangle_other_roots hF (reindex_isInPonceletFamily h2 (Equiv.swap 0 i₂))
  let O := S.center; let R := S.radius; let m := toC (D.center - O); let f₀ := toC (F - D.center)
  let u := toC (p - O); let w₁ := toC (T₁'.points 1 - O); let w₂ := toC (T₁'.points 2 - O)
  rw [hp1'] at hA hQ1 hQ2; rw [hp2'] at hQ1' hQ2'; rw [ponceletQ_eq_quadratic] at hQ1 hQ2 hQ1' hQ2'
  have hsum : ponceletA R m f₀ u * (w₁ + w₂) + ponceletB D.beta R m f₀ u = 0 :=
    (mul_eq_zero.mp (by linear_combination ponceletA R m f₀ u * (hQ1 - hQ2) :
      ponceletA R m f₀ u * (w₁ - w₂) * _ = 0)).resolve_left (mul_ne_zero hA (sub_ne_zero.mpr hw12))
  have hpt {x : Plane} (hx : ponceletA R m f₀ u * toC (x - O) ^ 2 +
      ponceletB D.beta R m f₀ u * toC (x - O) + ponceletC R m f₀ u = 0) :
      x = T₁'.points 1 ∨ x = T₁'.points 2 := by
    rcases mul_eq_zero.mp (by linear_combination hx - hQ1 - (toC (x - O) - w₁) * hsum :
        ponceletA R m f₀ u * (toC (x - O) - w₁) * (toC (x - O) - w₂) = 0) with h0 | h0
    · exact Or.inl ((sub_left_inj (a := O)).mp (toC_inj (sub_eq_zero.mp
        ((mul_eq_zero.mp h0).resolve_left hA))))
    · exact Or.inr ((sub_left_inj (a := O)).mp (toC_inj (sub_eq_zero.mp h0)))
  have hrng (T : Affine.Triangle ℝ Plane) (σ : Equiv.Perm (Fin 3)) :
      Set.range T.points = Set.range (T.reindex σ).points := Set.ext fun _ ↦
    ⟨fun ⟨j, hj⟩ ↦ ⟨σ j, by simpa [Affine.Simplex.reindex] using hj⟩, fun ⟨j, hj⟩ ↦ ⟨σ.symm j, hj⟩⟩
  rw [hrng T₁ (Equiv.swap 0 i₁), hrng T₂ (Equiv.swap 0 i₂)]
  refine (Set.eq_of_subset_of_ncard_le ?_
    (by rw [Set.ncard_range_of_injective T₁'.independent.injective,
      Set.ncard_range_of_injective T₂'.independent.injective]) (Set.toFinite _)).symm
  rintro x ⟨j, rfl⟩; fin_cases j
  · exact ⟨0, by change T₁'.points 0 = T₂'.points 0; rw [hp1', hp2']⟩
  · rcases hpt hQ1' with h | h <;> [exact ⟨1, h.symm⟩; exact ⟨2, h.symm⟩]
  · rcases hpt hQ2' with h | h <;> [exact ⟨1, h.symm⟩; exact ⟨2, h.symm⟩]

private lemma poncelet_center_orthocenter_dist {S : EuclideanGeometry.Sphere Plane}
    {D : CentralConic} {T : Affine.Triangle ℝ Plane}
    (hT : IsInPonceletFamily S D T) (hc : S.center = D.center) :
    dist S.center T.orthocenter = D.linearEccentricity ^ 2 / S.radius := by
  obtain ⟨F, hF⟩ := D.exists_focus; have hd := poncelet_orthocenter_dist hT hF
  rw [hc, Equiv.pointReflection_self, dist_comm T.orthocenter D.center] at hd
  obtain ⟨hd1, hd2⟩ := poncelet_center_foci_dists hF hc; rw [hc] at hd1 hd2; rw [hc, hd, hd1, hd2]
  ring

private lemma poncelet_center_ce {S : EuclideanGeometry.Sphere Plane} {D : CentralConic}
    {T : Affine.Triangle ℝ Plane} (hT : IsInPonceletFamily S D T) (hc : S.center = D.center) :
    (S.radius ^ 2 - D.linearEccentricity ^ 2) ^ 2 = 4 * D.beta * S.radius ^ 2 := by
  obtain ⟨F, hF⟩ := D.exists_focus; have hce := poncelet_chapple_euler_forward hT hF
  obtain ⟨hd1, hd2⟩ := poncelet_center_foci_dists hF hc
  rw [hd1, hd2, mul_assoc 4, D.conicSign_mul_semiMinor_sq] at hce; linarith

private lemma center_dist_OH_ne_radius {S : EuclideanGeometry.Sphere Plane} {D : CentralConic}
    {T : Affine.Triangle ℝ Plane} (hT : IsInPonceletFamily S D T) (hc : S.center = D.center) :
    dist S.center T.orthocenter ≠ S.radius := fun hOH ↦ by
  obtain ⟨_, _, hR⟩ := poncelet_sphere_params hT; have hce := poncelet_center_ce hT hc
  have hd := poncelet_center_orthocenter_dist hT hc; rw [hOH] at hd
  have hRc2 : S.radius ^ 2 = D.linearEccentricity ^ 2 := by
    have hm := congr_arg (· * S.radius) hd; rw [div_mul_cancel₀ _ hR.ne'] at hm; linarith
  exact mul_ne_zero (mul_ne_zero (by norm_num) D.beta_ne_zero) (pow_ne_zero 2 hR.ne')
    (show 4 * D.beta * S.radius ^ 2 = 0 by rw [← hce, hRc2]; ring)

/-- Proposition `prop:2.1` (orthocenter formulation): in any Poncelet family `P(S, D)`, the
orthocenters of all right triangles lie among at most two points. -/
theorem poncelet_right_orthocenter_at_most_two (S : EuclideanGeometry.Sphere Plane)
    (D : CentralConic) :
    ∃ h₁ h₂ : Plane, ∀ T : Affine.Triangle ℝ Plane,
      IsInPonceletFamily S D T → IsRightTriangle T → T.orthocenter = h₁ ∨ T.orthocenter = h₂ := by
  by_cases hOO : S.center = Equiv.pointReflection D.center S.center
  · refine ⟨0, 0, fun T hT hrt ↦ False.elim ?_⟩
    obtain ⟨hO_eq, hR_eq, _⟩ := poncelet_sphere_params hT
    have hd := (isRightTriangle_iff_dist_orthocenter T).mp hrt; rw [hO_eq, hR_eq] at hd
    exact center_dist_OH_ne_radius hT (eq_of_pointReflection_eq_self hOO.symm) hd
  · obtain ⟨F, hF⟩ := D.exists_focus
    obtain ⟨h₁, h₂, hh⟩ := two_circles_inter_subset_two_points hOO S.radius
      (dist S.center F * dist S.center (Equiv.pointReflection D.center F) / S.radius)
    refine ⟨h₁, h₂, fun T hT hrt ↦ ?_⟩
    obtain ⟨hO_eq, hR_eq, _⟩ := poncelet_sphere_params hT
    exact hh T.orthocenter (by rw [dist_comm, ← hO_eq, ← hR_eq]; exact
      (isRightTriangle_iff_dist_orthocenter T).mp hrt) (poncelet_orthocenter_dist hT hF)

/-- Proposition `prop:2.1`: `P(S, D)` contains at most two right triangles (up to permutation). -/
theorem poncelet_right_triangles_at_most_two (S : EuclideanGeometry.Sphere Plane)
    (D : CentralConic) :
    ∃ T₁ T₂ : Affine.Triangle ℝ Plane, ∀ T : Affine.Triangle ℝ Plane,
      IsInPonceletFamily S D T → IsRightTriangle T →
      Set.range T.points = Set.range T₁.points ∨ Set.range T.points = Set.range T₂.points := by
  classical
  have hm (x y : ℝ) (h : x ^ 2 + y ^ 2 = 1) :
      pt x y ∈ (⟨0, 1⟩ : EuclideanGeometry.Sphere Plane) := EuclideanGeometry.mem_sphere.mpr
    (by nlinarith [show dist (pt x y) 0 ^ 2 = 1 by rw [dist_sq_plane_eq]; simp [h],
      dist_nonneg (x := pt x y) (y := 0)])
  let T₀ := mkTri (hm 1 0 (by norm_num)) (hm (-1) 0 (by norm_num)) (hm 0 1 (by norm_num))
    (fun h ↦ by have := congr_arg (· 0) h; simp at this; norm_num at this)
    (fun h ↦ by have := congr_arg (· 0) h; simp at this)
    (fun h ↦ by have := congr_arg (· 0) h; simp at this)
  have horth {T : Affine.Triangle ℝ Plane} (hrt : IsRightTriangle T) :
      T.orthocenter ∈ Set.range T.points := by
    rcases (isRightTriangle_iff T).mp hrt with ⟨i, hi⟩; have hd := dist_vertex_orthocenter_eq T i
    rw [hi, Real.cos_pi_div_two, abs_zero, mul_zero] at hd; exact ⟨i, dist_eq_zero.mp hd⟩
  obtain ⟨h₁, h₂, hh⟩ := poncelet_right_orthocenter_at_most_two S D
  let pick (h : Plane) := if hp : ∃ T, IsInPonceletFamily S D T ∧ IsRightTriangle T ∧
    T.orthocenter = h then Classical.choose hp else T₀
  have hmem {T} (hT : IsInPonceletFamily S D T) (hrt : IsRightTriangle T) {h}
      (e : T.orthocenter = h) : Set.range T.points = Set.range (pick h).points := by
    dsimp only [pick]; split_ifs with hp
    · obtain ⟨hT', hrt', he'⟩ := Classical.choose_spec hp
      exact poncelet_unique_triangle_at_vertex hT hT' (e ▸ horth hrt)
        ((congrArg (· ∈ Set.range (Classical.choose hp).points) he').mp (horth hrt'))
    · exact absurd ⟨T, hT, hrt, e⟩ hp
  exact ⟨pick h₁, pick h₂, fun T hT hrt ↦
    (hh T hT hrt).elim (fun e ↦ Or.inl (hmem hT hrt e)) (fun e ↦ Or.inr (hmem hT hrt e))⟩

/-- Proposition `prop:2.2`: if a triangle is circumscribed about a central conic whose center or
one of its foci coincides with the circumcenter, then the triangle is oblique. -/
theorem oblique_of_poncelet_center_or_focus {S : EuclideanGeometry.Sphere Plane} {D : CentralConic}
    {T : Affine.Triangle ℝ Plane} (hT : IsInPonceletFamily S D T)
    (hcf : S.center = D.center ∨ D.IsFocus S.center) : IsObliqueTriangle T := by
  rw [isObliqueTriangle_iff_not_isRightTriangle, isRightTriangle_iff_dist_orthocenter]
  obtain ⟨hO_eq, hR_eq, hR⟩ := poncelet_sphere_params hT; rw [hO_eq, hR_eq]
  rcases hcf with hc | hF
  · exact center_dist_OH_ne_radius hT hc
  · intro hOH; have hce := poncelet_chapple_euler_forward hT hF
    rw [poncelet_orthocenter_eq_other_focus hT hF rfl] at hOH
    rw [dist_self, zero_pow (by norm_num), sub_zero, hOH, sub_self, mul_zero] at hce
    exact four_conicSign_mul_ne_zero D hR hce.symm

/-- Lemma `lemm:2.1`(a): if `S.center = D.center`, then `c^2 < 3 R^2`. -/
theorem poncelet_center_circumradius_ineq {S : EuclideanGeometry.Sphere Plane} {D : CentralConic}
    {T : Affine.Triangle ℝ Plane} (hT : IsInPonceletFamily S D T) (hc : S.center = D.center) :
    D.linearEccentricity ^ 2 < 3 * S.radius ^ 2 := by
  obtain ⟨hO_eq, hR_eq, hR⟩ := poncelet_sphere_params hT
  have hlt := dist_circumcenter_orthocenter_lt_three_mul T
  rw [hO_eq, hR_eq, poncelet_center_orthocenter_dist hT hc] at hlt
  have hm := mul_lt_mul_of_pos_right hlt hR; rw [div_mul_cancel₀ _ hR.ne'] at hm; linarith

/-- Lemma `lemm:2.1`(b): if `D.IsFocus S.center`, then `2 c < 3 R`. -/
theorem poncelet_focus_circumradius_ineq {S : EuclideanGeometry.Sphere Plane} {D : CentralConic}
    {T : Affine.Triangle ℝ Plane} (hT : IsInPonceletFamily S D T) (hF : D.IsFocus S.center) :
    2 * D.linearEccentricity < 3 * S.radius := by
  obtain ⟨hO_eq, hR_eq, _⟩ := poncelet_sphere_params hT
  have hlt := dist_circumcenter_orthocenter_lt_three_mul T
  rwa [hO_eq, hR_eq, poncelet_orthocenter_eq_other_focus hT hF rfl,
    dist_self_pointReflection, D.dist_focus_center hF] at hlt

end RightTrianglesAndObliqueness

section ConcentricConfiguration

/-- Proposition `prop:2.3` (conic type and semi-axes): if `S.center = D.center`, then `D` is an
ellipse with semi-axes `a = (R^2 + c^2) / (2R)` and `b = |R^2 - c^2| / (2R)` (`eq:2.5`). -/
theorem isEllipse_and_axes_of_poncelet_center {S : EuclideanGeometry.Sphere Plane}
    {D : CentralConic} {T : Affine.Triangle ℝ Plane}
    (hT : IsInPonceletFamily S D T) (hc : S.center = D.center) :
    D.IsEllipse ∧ D.semiMajor = (S.radius ^ 2 + D.linearEccentricity ^ 2) / (2 * S.radius) ∧
      D.semiMinor = |S.radius ^ 2 - D.linearEccentricity ^ 2| / (2 * S.radius) := by
  obtain ⟨_, _, hR⟩ := poncelet_sphere_params hT; have hce := poncelet_center_ce hT hc
  have hne : S.radius ^ 2 - D.linearEccentricity ^ 2 ≠ 0 := fun h0 ↦
    mul_ne_zero (mul_ne_zero (by norm_num) D.beta_ne_zero) (pow_ne_zero 2 hR.ne')
      (show 4 * D.beta * S.radius ^ 2 = 0 by rw [← hce, h0, zero_pow (by norm_num)])
  have hβ : D.beta = (S.radius ^ 2 - D.linearEccentricity ^ 2) ^ 2 / (4 * S.radius ^ 2) := by
    field_simp [show 4 * S.radius ^ 2 ≠ 0 by positivity]; linarith
  have hα : D.alpha = ((S.radius ^ 2 + D.linearEccentricity ^ 2) / (2 * S.radius)) ^ 2 := by
    rw [D.alpha_eq_beta_add_linearEccentricity_sq, hβ]; field_simp [hR.ne']; ring
  have hβ2 : |D.beta| = (|S.radius ^ 2 - D.linearEccentricity ^ 2| / (2 * S.radius)) ^ 2 := by
    rw [hβ, abs_of_pos (div_pos (sq_pos_of_ne_zero hne) (by positivity)), div_pow, sq_abs]; ring
  exact ⟨(CentralConic.isEllipse_iff _).mpr (hβ ▸ div_pos (sq_pos_of_ne_zero hne) (by positivity)),
    by rw [D.semiMajor_def, hα, Real.sqrt_sq (by positivity)],
    by rw [D.semiMinor_def, hβ2, Real.sqrt_sq (by positivity)]⟩

/-- For any ellipse (`0 < β`) and distinct points `u ≠ v` on `|u| = |v| = R > 0`, the complex
tangency normal-form factor `ponceletNF β R f₀ u v` is nonzero. -/
theorem ponceletNF_ne_zero_of_isEllipse {β R : ℝ} (hβ : 0 < β) (hR : 0 < R) (f₀ u v : ℂ)
    (hu : u * star u = (R : ℂ) ^ 2) (hv : v * star v = (R : ℂ) ^ 2) (huv : u ≠ v) :
    ponceletNF β R f₀ u v ≠ 0 := by
  have hu0 := complex_ne_zero_of_mul_star_R hR hu; have hv0 := complex_ne_zero_of_mul_star_R hR hv
  have hsu : (starRingEnd ℂ) u = (R : ℂ) ^ 2 / u := star_eq_sq_div_of_norm hR hu
  have hsv : (starRingEnd ℂ) v = (R : ℂ) ^ 2 / v := star_eq_sq_div_of_norm hR hv
  let z : ℂ := (v - u) * star f₀
  have hsq_z : ((z.im : ℝ) : ℂ) ^ 2 = -(z - star z) ^ 2 / 4 := by
    have h1 : z - star z = 2 * Complex.I * ((z.im : ℝ) : ℂ) := by apply Complex.ext <;> simp; ring
    rw [show (z - star z) ^ 2 = -4 * ((z.im : ℝ) : ℂ) ^ 2 by
      rw [h1]; linear_combination 4 * ((z.im : ℝ) : ℂ) ^ 2 * Complex.I_sq]; ring
  have hid : -(v - u) ^ 2 / (4 * u ^ 2 * v ^ 2) * ponceletNF β R f₀ u v =
      ((β * Complex.normSq (v - u) + z.im ^ 2 : ℝ) : ℂ) := by
    have hnorm : ((Complex.normSq (v - u) : ℝ) : ℂ) = (v - u) * (star v - star u) := by
      rw [← Complex.mul_conj]; simp only [starRingEnd_apply, star_sub]
    push_cast; rw [hsq_z, hnorm, ponceletNF_def, show star z = (star v - star u) * f₀ by
      dsimp [z]; simp]; dsimp [z]; rw [hsu, hsv]; field_simp [hu0, hv0]; ring
  intro hnf; rw [hnf, mul_zero] at hid; have hre := Complex.ofReal_eq_zero.mp hid.symm
  linarith [mul_pos hβ (Complex.normSq_pos.mpr (sub_ne_zero.mpr huv.symm)), sq_nonneg z.im]

/-- Every point `p ∈ (S ∩ D.exteriorRegion) \ D.pedalCurve S.center` for an ellipse `D`
satisfying Chapple--Euler completes to a triangle in `P(S, D)` with `T.points 0 = p`. -/
theorem poncelet_vertex_completion_of_isEllipse {D : CentralConic} (hEll : D.IsEllipse)
    {F : Plane} (hF : D.IsFocus F) {S : EuclideanGeometry.Sphere Plane} (hR : 0 < S.radius)
    (hCE : ponceletCE D.beta S.radius (toC (D.center - S.center)) (toC (F - D.center)) = 0)
    {p : Plane} (hpS : p ∈ S) (hpE : p ∈ D.exteriorRegion)
    (hpPed : p ∉ D.pedalCurve S.center) :
    ∃ T : Affine.Triangle ℝ Plane, IsInPonceletFamily S D T ∧ T.points 0 = p := by
  let O := S.center; let R := S.radius
  let u := toC (p - O); let m := toC (D.center - O); let f₀ := toC (F - D.center)
  have hp_dist : dist p O = R := EuclideanGeometry.mem_sphere.mp hpS
  have hu : u * star u = (R : ℂ) ^ 2 := by rw [toC_mul_star, ← dist_eq_norm, hp_dist]
  have hpF1 : p ≠ F := fun e ↦ focus_not_mem_exteriorRegion hF (e ▸ hpE)
  have hpF2 : p ≠ Equiv.pointReflection D.center F :=
    fun e ↦ focus_not_mem_exteriorRegion (CentralConic.isFocus_pointReflection_center hF) (e ▸ hpE)
  obtain ⟨hup, hum⟩ := complex_ne_focus_of_ne (O := O) hpF1 hpF2
  let A := ponceletA R m f₀ u; let B := ponceletB D.beta R m f₀ u; let C := ponceletC R m f₀ u
  have hA : A ≠ 0 := ponceletA_ne_zero_of_ne_focus hR hu hup hum
  obtain ⟨s, hs⟩ := Complex.isSquare (discrim A B C); have hq := quadratic_eq_zero_iff hA hs
  let w₁ := (-B + s) / (2 * A); let w₂ := (-B - s) / (2 * A)
  have hs2 : s ^ 2 = B ^ 2 - 4 * A * C := by rw [sq, ← hs]; rfl
  have hsum : A * (w₁ + w₂) + B = 0 := by dsimp [w₁, w₂]; field_simp [hA]; ring
  have hprod : A * (w₁ * w₂) - C = 0 := by dsimp [w₁, w₂]; field_simp [hA]; linear_combination -hs2
  have hQ_of (k : ℂ) (hk : k = w₁ ∨ k = w₂) : ponceletQ D.beta R m f₀ u k = 0 := by
    rw [ponceletQ_eq_quadratic]; simpa [sq] using (hq k).mpr hk
  have hw1_Q := hQ_of w₁ (Or.inl rfl); have hw2_Q := hQ_of w₂ (Or.inr rfl)
  have hw12 : w₁ ≠ w₂ := fun e ↦ by
    have hdiff : (w₁ - w₂) ^ 2 = (B ^ 2 - 4 * A * C) / A ^ 2 := by
      dsimp [w₁, w₂]; field_simp [hA]; linear_combination 4 * hs2
    have hdisc : B ^ 2 - 4 * A * C ≠ 0 := by
      dsimp [A, B, C]; rw [poncelet_discriminant_eq hF hR hp_dist]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
        (pow_ne_zero 4 (Complex.ofReal_ne_zero.mpr hR.ne')))
        (pow_ne_zero 2 (complex_ne_zero_of_mul_star_R hR hu)))
        (Complex.ofReal_ne_zero.mpr D.alpha_ne_zero))
        (Complex.ofReal_ne_zero.mpr ((CentralConic.mem_exteriorRegion_iff D p).mp hpE).ne')
    rw [e, sub_self, zero_pow (by norm_num)] at hdiff
    exact hdisc ((div_eq_zero_iff.mp hdiff.symm).resolve_right (pow_ne_zero 2 hA))
  obtain ⟨hw1_circ, hw2_circ⟩ :=
    (poncelet_roots_on_circle hF hR hp_dist hpF1 hpF2 hw12 hw1_Q hw2_Q).mpr hpE
  have hQuu_ne : ponceletQ D.beta R m f₀ u u ≠ 0 := fun h0 ↦ hpPed (by
    rw [ponceletQ_self_eq_iff hF hR hp_dist] at h0
    have h4u : (4 * u ^ 2 : ℂ) ≠ 0 :=
      mul_ne_zero (by norm_num) (pow_ne_zero 2 (complex_ne_zero_of_mul_star_R hR hu))
    exact mem_pedalCurve_of_invQuadForm_eq hEll (fun h ↦ by rw [h, dist_self] at hp_dist; linarith)
      (sub_eq_zero.mp (Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left h4u))))
  have huw1 : u ≠ w₁ := fun e ↦ hQuu_ne (e ▸ hw1_Q)
  have huw2 : u ≠ w₂ := fun e ↦ hQuu_ne (e ▸ hw2_Q)
  have hQ12 : ponceletQ D.beta R m f₀ w₁ w₂ = 0 := by
    have hdiv := poncelet_vieta_Q_division D.beta R m f₀ u w₁ w₂ hsum hprod
    change A ^ 2 * ponceletQ D.beta R m f₀ w₁ w₂ =
      (R : ℂ) ^ 4 * ponceletCE D.beta R m f₀ * ponceletQ D.beta R m f₀ u u at hdiv
    rw [hCE, mul_zero, zero_mul] at hdiv
    exact (mul_eq_zero.mp hdiv).resolve_left (pow_ne_zero 2 hA)
  have hβ : 0 < D.beta := (D.isEllipse_iff).mp hEll
  let q := O + pt w₁.re w₁.im; let r := O + pt w₂.re w₂.im
  obtain ⟨hqC, hq_dist⟩ := complex_circ_pt_props hR hw1_circ
  obtain ⟨hrC, hr_dist⟩ := complex_circ_pt_props hR hw2_circ
  change toC (q - O) = w₁ at hqC; change toC (r - O) = w₂ at hrC
  have hpq : p ≠ q := fun e ↦ huw1 (by dsimp [u]; rw [e, hqC])
  have hpr : p ≠ r := fun e ↦ huw2 (by dsimp [u]; rw [e, hrC])
  have hqr : q ≠ r := fun e ↦ hw12 (by rw [← hqC, ← hrC, e])
  refine ⟨mkTri hpS (EuclideanGeometry.mem_sphere.mpr hq_dist)
    (EuclideanGeometry.mem_sphere.mpr hr_dist) hpq hpr hqr, (isInPonceletFamily_iff S D _).mpr
    ⟨mkTri_circumsphere _ _ _ hpq hpr hqr, (isCircumscribed_iff _ D).mpr fun i ↦ ?_⟩, rfl⟩
  fin_cases i <;> dsimp
  · rw [sideline_zero]; exact (isTangent_line_iff_ponceletQ hF hR hq_dist hr_dist hqr).mpr (by
      rw [hqC, hrC]; exact ⟨hQ12, ponceletNF_ne_zero_of_isEllipse hβ hR f₀ w₁ w₂
        hw1_circ hw2_circ hw12⟩)
  · rw [sideline_one]; refine (isTangent_line_iff_ponceletQ hF hR hr_dist hp_dist hpr.symm).mpr ?_
    change ponceletQ D.beta R m f₀ (toC (r - O)) u = 0 ∧ ponceletNF D.beta R f₀ (toC (r - O)) u ≠ 0
    rw [hrC, ponceletQ_symm]
    exact ⟨hw2_Q, ponceletNF_ne_zero_of_isEllipse hβ hR f₀ w₂ u hw2_circ hu huw2.symm⟩
  · rw [sideline_two]; exact (isTangent_line_iff_ponceletQ hF hR hp_dist hq_dist hpq).mpr
      (by rw [hqC]; exact ⟨hw1_Q, ponceletNF_ne_zero_of_isEllipse hβ hR f₀ u w₁ hu hw1_circ huw1⟩)

/-- Every point on `D.pedalCurve D.center` lies within distance `D.semiMajor` of `D.center`. -/
theorem dist_le_semiMajor_of_mem_pedalCurve_center {D : CentralConic} {Q : Plane}
    (hQ : Q ∈ D.pedalCurve D.center) : dist Q D.center ≤ D.semiMajor := by
  by_cases hQC : Q = D.center
  · rw [hQC, dist_self]; exact D.semiMajor_pos.le
  · have hnorm := invQuadForm_eq_sq_of_mem_pedalCurve hQ hQC; obtain ⟨F, hF⟩ := D.exists_focus
    let n : Fin 2 → ℝ := WithLp.ofLp (Q - D.center)
    have hnn : 0 < n 0 ^ 2 + n 1 ^ 2 := by
      change 0 < (Q 0 - D.center 0) ^ 2 + (Q 1 - D.center 1) ^ 2
      rw [← dist_sq_plane_eq]; exact sq_pos_of_pos (dist_pos.mpr hQC)
    have hcs : (n 0 * (F 0 - D.center 0) + n 1 * (F 1 - D.center 1)) ^ 2 ≤
        (n 0 ^ 2 + n 1 ^ 2) * (D.alpha - D.beta) := by
      rw [← focus_offset_sq hF]
      nlinarith [sq_nonneg (n 0 * (F 1 - D.center 1) - n 1 * (F 0 - D.center 0))]
    have hrhs : (dotProduct n (WithLp.ofLp (D.center - Q))) ^ 2 = (n 0 ^ 2 + n 1 ^ 2) ^ 2 := by
      rw [show dotProduct n (WithLp.ofLp (D.center - Q)) = -(n 0 ^ 2 + n 1 ^ 2) by
        simp only [dotProduct, Fin.sum_univ_two, WithLp.ofLp_sub, Pi.sub_apply, n]; ring, neg_sq]
    change quadEval2 D.invQuadForm n = _ at hnorm
    rw [quadEval2_invQuadForm_of_focus hF, hrhs] at hnorm
    have hsq : dist Q D.center ^ 2 ≤ D.semiMajor ^ 2 := by
      rw [dist_sq_plane_eq, D.semiMajor_sq]
      exact le_of_mul_le_mul_left (by nlinarith : (n 0 ^ 2 + n 1 ^ 2) * (n 0 ^ 2 + n 1 ^ 2) ≤
        (n 0 ^ 2 + n 1 ^ 2) * D.alpha) hnn
    nlinarith [dist_nonneg (x := Q) (y := D.center), D.semiMajor_pos]

private lemma mem_exteriorRegion_of_isEllipse_of_semiMajor_lt {D : CentralConic}
    (hEll : D.IsEllipse) {p : Plane} (hp : D.semiMajor < dist p D.center) :
    p ∈ D.exteriorRegion := by
  rw [CentralConic.mem_exteriorRegion_iff]
  have hsq : D.semiMajor ^ 2 < dist p D.center ^ 2 := sq_lt_sq' (by linarith [D.semiMajor_pos]) hp
  rw [D.semiMajor_sq, dist_sq_plane_eq] at hsq
  exact mul_pos ((D.isEllipse_iff).mp hEll) (sub_pos.mpr (lt_of_lt_of_le
    ((one_lt_div D.alpha_pos).mpr hsq) (quadEval2_quadForm_ge_of_isEllipse hEll (p - D.center))))

/-- Proposition `prop:2.3`(a): if `S.center = D.center` and `D.linearEccentricity < S.radius`,
every point on `S` is a vertex of a triangle in `P(S, D)`. -/
theorem poncelet_center_all_vertices_of_radius_lt {S : EuclideanGeometry.Sphere Plane}
    {D : CentralConic} (hPair : IsThreePonceletPair S D) (hc : S.center = D.center)
    (hcR : D.linearEccentricity < S.radius) :
    ∀ p ∈ S, ∃ T : Affine.Triangle ℝ Plane, IsInPonceletFamily S D T ∧ T.points 0 = p := by
  obtain ⟨T₀, hT₀, hR, hCE_of⟩ := ce_of_threePair hPair; obtain ⟨F, hF⟩ := D.exists_focus
  obtain ⟨hEll, ha, _⟩ := isEllipse_and_axes_of_poncelet_center hT₀ hc
  have haR : D.semiMajor < S.radius := by
    rw [ha, div_lt_iff₀ (by positivity)]
    nlinarith [sq_lt_sq' (by linarith [D.linearEccentricity_nonneg]) hcR]
  exact fun p hpS ↦ poncelet_vertex_completion_of_isEllipse hEll hF hR (hCE_of F hF) hpS
    (mem_exteriorRegion_of_isEllipse_of_semiMajor_lt hEll
      (by rwa [← hc, EuclideanGeometry.mem_sphere.mp hpS]))
    (fun hped ↦ by have hpD := EuclideanGeometry.mem_sphere.mp hpS; rw [hc] at hped hpD
                   linarith [dist_le_semiMajor_of_mem_pedalCurve_center hped])

/-- Proposition `prop:2.3`(b) (repaired): if `S.center = D.center` and
`S.radius < D.linearEccentricity`, `p ∈ S` is a vertex of a triangle in `P(S, D)` iff
`p ∈ D.exteriorRegion \ D.pedalCurve S.center`. -/
theorem poncelet_center_exterior_arc_vertices_of_radius_gt {S : EuclideanGeometry.Sphere Plane}
    {D : CentralConic} (hPair : IsThreePonceletPair S D) (hc : S.center = D.center)
    (_hRc : S.radius < D.linearEccentricity) :
    ∀ p ∈ S, (∃ T : Affine.Triangle ℝ Plane, IsInPonceletFamily S D T ∧ T.points 0 = p) ↔
      p ∈ D.exteriorRegion ∧ p ∉ D.pedalCurve S.center := by
  obtain ⟨T₀, hT₀, hR, hCE_of⟩ := ce_of_threePair hPair; obtain ⟨F, hF⟩ := D.exists_focus
  obtain ⟨hEll, _, _⟩ := isEllipse_and_axes_of_poncelet_center hT₀ hc
  exact fun p hpS ↦ ⟨fun ⟨T, hT, hT0⟩ ↦ hT0 ▸ poncelet_triangle_vertex_properties hT 0,
    fun ⟨hpE, hpP⟩ ↦ poncelet_vertex_completion_of_isEllipse hEll hF hR (hCE_of F hF) hpS hpE hpP⟩

/-- Corollary `cor:2.1` (acute): when `S.center = D.center`, `T ∈ P(S, D)` is acute iff
`D.linearEccentricity < S.radius`. -/
theorem isAcuteTriangle_iff_linearEccentricity_lt_of_center
    {S : EuclideanGeometry.Sphere Plane} {D : CentralConic} {T : Affine.Triangle ℝ Plane}
    (hT : IsInPonceletFamily S D T) (hc : S.center = D.center) :
    IsAcuteTriangle T ↔ D.linearEccentricity < S.radius := by
  obtain ⟨hO_eq, hR_eq, hR⟩ := poncelet_sphere_params hT
  rw [isAcuteTriangle_iff_dist_orthocenter, hO_eq, hR_eq, poncelet_center_orthocenter_dist hT hc,
    div_lt_iff₀ hR]; constructor <;> intro h <;> nlinarith [D.linearEccentricity_nonneg, hR]

/-- Corollary `cor:2.1` (obtuse): when `S.center = D.center`, `T ∈ P(S, D)` is obtuse iff
`S.radius < D.linearEccentricity`. -/
theorem isObtuseTriangle_iff_lt_linearEccentricity_of_center
    {S : EuclideanGeometry.Sphere Plane} {D : CentralConic} {T : Affine.Triangle ℝ Plane}
    (hT : IsInPonceletFamily S D T) (hc : S.center = D.center) :
    IsObtuseTriangle T ↔ S.radius < D.linearEccentricity := by
  obtain ⟨hO_eq, hR_eq, hR⟩ := poncelet_sphere_params hT
  rw [isObtuseTriangle_iff_dist_orthocenter, hO_eq, hR_eq, poncelet_center_orthocenter_dist hT hc,
    lt_div_iff₀ hR]; constructor <;> intro h <;> nlinarith [D.linearEccentricity_nonneg, hR]

/-- Corollary `cor:2.3` (acute): if `S.center = D.center` and `T ∈ P(S, D)` is acute,
`R = a + b` and `dist O H = a - b`. -/
theorem circumradius_and_dist_OH_of_center_acute {S : EuclideanGeometry.Sphere Plane}
    {D : CentralConic} {T : Affine.Triangle ℝ Plane}
    (hT : IsInPonceletFamily S D T) (hc : S.center = D.center) (hAc : IsAcuteTriangle T) :
    S.radius = D.semiMajor + D.semiMinor ∧
      dist S.center T.orthocenter = D.semiMajor - D.semiMinor := by
  obtain ⟨_, ha, hb⟩ := isEllipse_and_axes_of_poncelet_center hT hc; obtain ⟨_, _, hR⟩ :=
    poncelet_sphere_params hT
  have hlt := (isAcuteTriangle_iff_linearEccentricity_lt_of_center hT hc).mp hAc
  rw [abs_of_pos (by nlinarith [D.linearEccentricity_nonneg, hR])] at hb
  rw [poncelet_center_orthocenter_dist hT hc, ha, hb]; constructor <;> field_simp [hR.ne'] <;> ring

/-- Corollary `cor:2.3` (obtuse): if `S.center = D.center` and `T ∈ P(S, D)` is obtuse,
`R = a - b` and `dist O H = a + b`. -/
theorem circumradius_and_dist_OH_of_center_obtuse {S : EuclideanGeometry.Sphere Plane}
    {D : CentralConic} {T : Affine.Triangle ℝ Plane}
    (hT : IsInPonceletFamily S D T) (hc : S.center = D.center) (hOb : IsObtuseTriangle T) :
    S.radius = D.semiMajor - D.semiMinor ∧
      dist S.center T.orthocenter = D.semiMajor + D.semiMinor := by
  obtain ⟨_, ha, hb⟩ := isEllipse_and_axes_of_poncelet_center hT hc; obtain ⟨_, _, hR⟩ :=
    poncelet_sphere_params hT
  have hgt := (isObtuseTriangle_iff_lt_linearEccentricity_of_center hT hc).mp hOb
  rw [abs_of_neg (by nlinarith [D.linearEccentricity_nonneg, hR])] at hb
  rw [poncelet_center_orthocenter_dist hT hc, ha, hb]; constructor <;> field_simp [hR.ne'] <;> ring

/-- Corollary `cor:2.3`(a) (converse): if `D` is an ellipse, `S.center = D.center`, and
`S.radius = a + b`, every point on `S` is a vertex of an acute triangle in `P(S, D)`. -/
theorem converse_acute_of_center_radius_add {S : EuclideanGeometry.Sphere Plane}
    {D : CentralConic} (hEll : D.IsEllipse) (hc : S.center = D.center)
    (hR : S.radius = D.semiMajor + D.semiMinor) :
    ∀ p ∈ S, ∃ T : Affine.Triangle ℝ Plane,
      IsInPonceletFamily S D T ∧ IsAcuteTriangle T ∧ T.points 0 = p := by
  have hR_pos : 0 < S.radius := by rw [hR]; exact add_pos D.semiMajor_pos D.semiMinor_pos
  have hc2 := ellipse_linearEccentricity_sq hEll
  have hcR : D.linearEccentricity < S.radius := by
    nlinarith [show D.linearEccentricity ^ 2 < S.radius ^ 2 by
      rw [hc2, hR]; nlinarith [D.semiMajor_pos, D.semiMinor_pos], D.linearEccentricity_nonneg]
  obtain ⟨F, hF⟩ := D.exists_focus; obtain ⟨hd1, hd2⟩ := poncelet_center_foci_dists hF hc
  have hnorm : ‖pt S.radius 0‖ = S.radius := by
    nlinarith [show ‖pt S.radius 0‖ ^ 2 = S.radius ^ 2 by
      rw [norm_sq_plane_eq, pt_apply_zero, pt_apply_one]; ring, norm_nonneg (pt S.radius 0)]
  have hPair : IsThreePonceletPair S D := (poncelet_chapple_euler_iff hR_pos hF).mpr
    ⟨by rw [hd1, hd2, D.conicSign_of_isEllipse hEll, hc2, hR]; ring, S.center + pt S.radius 0,
      by rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, hnorm],
      mem_exteriorRegion_of_isEllipse_of_semiMajor_lt hEll
        (by rw [← hc, dist_eq_norm, add_sub_cancel_left, hnorm, hR]; linarith [D.semiMinor_pos])⟩
  exact fun p hpS ↦ let ⟨T, hT, hT0⟩ := poncelet_center_all_vertices_of_radius_lt hPair hc hcR p hpS
    ⟨T, hT, (isAcuteTriangle_iff_linearEccentricity_lt_of_center hT hc).mpr hcR, hT0⟩

private lemma isOpen_exteriorRegion (D : CentralConic) : IsOpen D.exteriorRegion := by
  have hc0 : Continuous fun p : Plane ↦ p 0 - D.center 0 :=
    (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).comp (Continuous.sub continuous_id continuous_const)
  have hc1 : Continuous fun p : Plane ↦ p 1 - D.center 1 :=
    (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).comp (Continuous.sub continuous_id continuous_const)
  let φ : Plane → ℝ := fun p ↦ D.beta * ((p 0 - D.center 0) * (D.quadForm 0 0 * (p 0 - D.center 0) +
      D.quadForm 0 1 * (p 1 - D.center 1)) + (p 1 - D.center 1) *
      (D.quadForm 1 0 * (p 0 - D.center 0) + D.quadForm 1 1 * (p 1 - D.center 1)) - 1)
  have hφ : D.exteriorRegion = φ ⁻¹' Set.Ioi 0 := by
    ext p; rw [CentralConic.mem_exteriorRegion_iff, quadEval2_apply]; rfl
  rw [hφ]; exact isOpen_Ioi.preimage (by dsimp [φ]; fun_prop)

/-- Corollary `cor:2.3`(b) (converse, repaired for `S ∩ D.pedalCurve S.center`): when
`S.center = D.center` and `S.radius = a - b`, `p ∈ S` is a vertex of an obtuse triangle in
`P(S, D)` iff `p ∈ D.exteriorRegion \ D.pedalCurve S.center`; moreover, two disjoint open circular
arcs on `S` consist entirely of vertices of obtuse triangles in `P(S, D)`. -/
theorem converse_obtuse_of_center_radius_sub {S : EuclideanGeometry.Sphere Plane}
    {D : CentralConic} (hPair : IsThreePonceletPair S D) (hc : S.center = D.center)
    (hR : S.radius = D.semiMajor - D.semiMinor) :
    (∀ p ∈ S, (∃ T : Affine.Triangle ℝ Plane,
        IsInPonceletFamily S D T ∧ IsObtuseTriangle T ∧ T.points 0 = p) ↔
        p ∈ D.exteriorRegion ∧ p ∉ D.pedalCurve S.center) ∧
      ∃ p₁ p₂ : Plane, ∃ δ > 0, Disjoint (Metric.ball p₁ δ) (Metric.ball p₂ δ) ∧
        p₁ ∈ S ∧ p₂ ∈ S ∧ (∀ p ∈ S, p ∈ Metric.ball p₁ δ ∪ Metric.ball p₂ δ →
          ∃ T : Affine.Triangle ℝ Plane,
            IsInPonceletFamily S D T ∧ IsObtuseTriangle T ∧ T.points 0 = p) := by
  obtain ⟨T₀, hT₀, hR_pos, hCE_of⟩ := ce_of_threePair hPair
  obtain ⟨hEll, _, _⟩ := isEllipse_and_axes_of_poncelet_center hT₀ hc
  have hRc : S.radius < D.linearEccentricity := by
    nlinarith [show S.radius ^ 2 < D.linearEccentricity ^ 2 by
      rw [ellipse_linearEccentricity_sq hEll, hR]; nlinarith [D.semiMinor_pos],
      D.linearEccentricity_nonneg]
  refine ⟨fun p hpS ↦ ?_, ?_⟩
  · have heqv := poncelet_center_exterior_arc_vertices_of_radius_gt hPair hc hRc p hpS
    exact ⟨fun ⟨T, hT, _, hT0⟩ ↦ heqv.mp ⟨T, hT, hT0⟩, fun hcnd ↦ let ⟨T, hT, hT0⟩ := heqv.mpr hcnd
      ⟨T, hT, (isObtuseTriangle_iff_lt_linearEccentricity_of_center hT hc).mpr hRc, hT0⟩⟩
  · obtain ⟨F, hF⟩ := D.exists_focus; have hCE := hCE_of F hF
    let B := ponceletExceptionSet D F S ∪
      (Equiv.pointReflection D.center) '' (ponceletExceptionSet D F S)
    have hB : B.Finite := (ponceletExceptionSet_finite hF hR_pos hCE).union
      ((ponceletExceptionSet_finite hF hR_pos hCE).image _)
    have hp₀S : T₀.points 0 ∈ S :=
      ((isInPonceletFamily_iff S D T₀).mp hT₀).1 ▸ T₀.mem_circumsphere 0
    obtain ⟨p₁, ⟨⟨hp₁S, hp₁E⟩, hp₁_nB⟩⟩ := (infinite_exterior_circle_arc_sdiff hR_pos hp₀S
      (poncelet_triangle_vertex_properties hT₀ 0).1 B hB).nonempty
    let p₂ := Equiv.pointReflection D.center p₁
    have hp₂S : p₂ ∈ S := EuclideanGeometry.mem_sphere.mpr (by
      have h1 := EuclideanGeometry.mem_sphere.mp hp₁S; rw [hc, dist_eq_norm] at h1
      dsimp [p₂]; rw [hc, dist_eq_norm, Equiv.pointReflection_apply, vsub_eq_sub, vadd_eq_add,
        show D.center - p₁ + D.center - D.center = -(p₁ - D.center) by abel, norm_neg]; exact h1)
    have hp₁₂ : p₁ ≠ p₂ := fun heq ↦ by
      have hd := EuclideanGeometry.mem_sphere.mp hp₁S
      rw [eq_of_pointReflection_eq_self heq.symm, hc, dist_self] at hd; linarith
    obtain ⟨δ₀, hδ₀, hball⟩ := Metric.isOpen_iff.mp
      ((isOpen_exteriorRegion D).inter hB.isClosed.isOpen_compl) p₁ ⟨hp₁E, hp₁_nB⟩
    refine ⟨p₁, p₂, min δ₀ (dist p₁ p₂ / 2), lt_min hδ₀ (half_pos (dist_pos.mpr hp₁₂)), ?_,
      hp₁S, hp₂S, fun p hpS hpU ↦ ?_⟩
    · rw [Set.disjoint_left]; intro x hx1 hx2; rw [Metric.mem_ball] at hx1 hx2
      linarith [dist_triangle p₁ x p₂, dist_comm x p₁, min_le_right δ₀ (dist p₁ p₂ / 2)]
    · have hgood : p ∈ D.exteriorRegion ∧ p ∉ ponceletExceptionSet D F S := by
        rcases hpU with hp_b1 | hp_b2
        · obtain ⟨hpE, hp_nB⟩ := hball (lt_of_lt_of_le (Metric.mem_ball.mp hp_b1) (min_le_left _ _))
          exact ⟨hpE, fun h ↦ hp_nB (Or.inl h)⟩
        · let q := Equiv.pointReflection D.center p
          have hqp₁ : dist q p₁ < min δ₀ (dist p₁ p₂ / 2) := by
            have hsub : q - p₁ = -(p - p₂) := by
              simp only [q, p₂, Equiv.pointReflection_apply, vsub_eq_sub, vadd_eq_add]; abel
            rw [dist_eq_norm, hsub, norm_neg, ← dist_eq_norm]; exact Metric.mem_ball.mp hp_b2
          obtain ⟨hqE, hq_nB⟩ := hball (lt_of_lt_of_le hqp₁ (min_le_left _ _))
          refine ⟨?_, fun h ↦ hq_nB (Or.inr ⟨p, h, rfl⟩)⟩
          rw [CentralConic.mem_exteriorRegion_iff] at hqE ⊢
          have hq_sub : q - D.center = -(p - D.center) := by
            simp only [q, Equiv.pointReflection_apply, vsub_eq_sub, vadd_eq_add]; abel
          rwa [hq_sub, WithLp.ofLp_neg, show quadEval2 D.quadForm (-WithLp.ofLp (p - D.center)) =
            quadEval2 D.quadForm (WithLp.ofLp (p - D.center)) by
            simp only [quadEval2_apply, Pi.neg_apply]; ring] at hqE
      obtain ⟨T, hT, hT0⟩ := poncelet_vertex_completion hF hR_pos hCE hpS hgood.1 hgood.2
      exact ⟨T, hT, (isObtuseTriangle_iff_lt_linearEccentricity_of_center hT hc).mpr hRc, hT0⟩

end ConcentricConfiguration

section FocusConfigurationAndLoci

private lemma poncelet_focus_beta {S : EuclideanGeometry.Sphere Plane} {D : CentralConic}
    {T : Affine.Triangle ℝ Plane} (hT : IsInPonceletFamily S D T) (hF : D.IsFocus S.center) :
    D.beta = S.radius ^ 2 / 4 - D.linearEccentricity ^ 2 := by
  obtain ⟨_, _, hR⟩ := poncelet_sphere_params hT; have hce := poncelet_chapple_euler_forward hT hF
  rw [dist_self, zero_pow (by norm_num), sub_zero, dist_self_pointReflection,
    D.dist_focus_center hF, mul_assoc 4, D.conicSign_mul_semiMinor_sq] at hce
  linarith [mul_right_cancel₀ (pow_ne_zero 2 hR.ne') (by rw [← hce]; ring :
    4 * D.beta * S.radius ^ 2 = (S.radius ^ 2 - (2 * D.linearEccentricity) ^ 2) * S.radius ^ 2)]

private lemma poncelet_focus_dist_OH {S : EuclideanGeometry.Sphere Plane} {D : CentralConic}
    {T : Affine.Triangle ℝ Plane} (hT : IsInPonceletFamily S D T) (hF : D.IsFocus S.center) :
    dist S.center T.orthocenter = 2 * D.linearEccentricity := by
  rw [poncelet_orthocenter_eq_other_focus hT hF rfl, dist_self_pointReflection,
    D.dist_focus_center hF]

/-- Proposition `prop:2.4` (semi-axes): if a focus of `D` coincides with `S.center`, then
`a = R / 2` and `b = √|R^2 / 4 - c^2|` (`eq:2.7`). -/
theorem axes_of_poncelet_focus {S : EuclideanGeometry.Sphere Plane} {D : CentralConic}
    {T : Affine.Triangle ℝ Plane} (hT : IsInPonceletFamily S D T) (hF : D.IsFocus S.center) :
    D.semiMajor = S.radius / 2 ∧
      D.semiMinor = Real.sqrt |S.radius ^ 2 / 4 - D.linearEccentricity ^ 2| := by
  obtain ⟨_, _, hR⟩ := poncelet_sphere_params hT; have hβ := poncelet_focus_beta hT hF
  have hα : D.alpha = (S.radius / 2) ^ 2 := by
    rw [D.alpha_eq_beta_add_linearEccentricity_sq, hβ]; ring
  exact ⟨by rw [D.semiMajor_def, hα, Real.sqrt_sq (by linarith)], by rw [D.semiMinor_def, hβ]⟩

/-- The pedal curve of a central conic with respect to a focus `F` lies on the auxiliary circle
centered at `D.center` of radius `D.semiMajor`. -/
theorem dist_eq_semiMajor_of_mem_pedalCurve_focus {D : CentralConic} {F Q : Plane}
    (hF : D.IsFocus F) (hQ : Q ∈ D.pedalCurve F) : dist Q D.center = D.semiMajor := by
  have hQF : Q ≠ F := fun h ↦ by
    subst h; obtain ⟨L, hLT, hFL, _⟩ := (CentralConic.mem_pedalCurve_iff D Q Q).mp hQ
    exact focus_not_mem_of_isTangent hF hLT hFL
  have hnorm := invQuadForm_eq_sq_of_mem_pedalCurve hQ hQF; let n : Fin 2 → ℝ := WithLp.ofLp (Q - F)
  have hnn : 0 < n 0 ^ 2 + n 1 ^ 2 := by
    change 0 < (Q 0 - F 0) ^ 2 + (Q 1 - F 1) ^ 2
    rw [← dist_sq_plane_eq]; exact sq_pos_of_pos (dist_pos.mpr hQF)
  have hrhs : dotProduct n (WithLp.ofLp (D.center - Q)) =
      -(n 0 ^ 2 + n 1 ^ 2 + (n 0 * (F 0 - D.center 0) + n 1 * (F 1 - D.center 1))) := by
    simp only [dotProduct, Fin.sum_univ_two, WithLp.ofLp_sub, Pi.sub_apply, n]; ring
  change quadEval2 D.invQuadForm n = _ at hnorm
  rw [quadEval2_invQuadForm_of_focus hF n, hrhs, neg_sq] at hnorm
  have hrel := sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination -hnorm : (n 0 ^ 2 + n 1 ^ 2) *
    (n 0 ^ 2 + n 1 ^ 2 + 2 * (n 0 * (F 0 - D.center 0) + n 1 * (F 1 - D.center 1)) - D.beta)
    = 0)).resolve_left hnn.ne')
  have hsq : dist Q D.center ^ 2 = D.semiMajor ^ 2 := by
    rw [dist_sq_plane_eq, D.semiMajor_sq, show Q 0 - D.center 0 = n 0 + (F 0 - D.center 0) by
      simp [n], show Q 1 - D.center 1 = n 1 + (F 1 - D.center 1) by simp [n]]
    linear_combination hrel + focus_offset_sq hF
  nlinarith [dist_nonneg (x := Q) (y := D.center), D.semiMajor_pos]

/-- For a hyperbola, the center `D.center` lies in `D.exteriorRegion` (between the two branches). -/
theorem center_mem_exteriorRegion_of_isHyperbola {D : CentralConic} (hHyp : D.IsHyperbola) :
    D.center ∈ D.exteriorRegion := by
  rw [CentralConic.mem_exteriorRegion_iff, sub_self, WithLp.ofLp_zero, quadEval2_apply]
  simp only [Pi.zero_apply, mul_zero, add_zero, zero_sub, mul_neg, mul_one]
  exact neg_pos.mpr ((D.isHyperbola_iff).mp hHyp)

/-- Proposition `prop:2.4`(a): if a focus of an ellipse `D` coincides with `S.center`, every point
on `S` is a vertex of a triangle in `P(S, D)`. -/
theorem poncelet_focus_ellipse_all_vertices {S : EuclideanGeometry.Sphere Plane} {D : CentralConic}
    (hPair : IsThreePonceletPair S D) (hF : D.IsFocus S.center) (hEll : D.IsEllipse) :
    ∀ p ∈ S, ∃ T : Affine.Triangle ℝ Plane, IsInPonceletFamily S D T ∧ T.points 0 = p := by
  obtain ⟨T₀, hT₀, hR, hCE_of⟩ := ce_of_threePair hPair
  obtain ⟨ha, _⟩ := axes_of_poncelet_focus hT₀ hF
  have hcR : 2 * D.linearEccentricity < S.radius := by
    nlinarith [show (2 * D.linearEccentricity) ^ 2 < S.radius ^ 2 by
      linarith [poncelet_focus_beta hT₀ hF, (D.isEllipse_iff).mp hEll], D.linearEccentricity_nonneg]
  intro p hpS
  have ha_lt : D.semiMajor < dist p D.center := by
    have hpS_dist := EuclideanGeometry.mem_sphere.mp hpS
    have hc_dist := (dist_comm D.center S.center).trans (D.dist_focus_center hF)
    rw [ha]; linarith [dist_triangle p D.center S.center]
  exact poncelet_vertex_completion_of_isEllipse hEll hF hR (hCE_of S.center hF) hpS
    (mem_exteriorRegion_of_isEllipse_of_semiMajor_lt hEll ha_lt)
    (fun hped ↦ by linarith [dist_eq_semiMajor_of_mem_pedalCurve_focus hF hped])

/-- Proposition `prop:2.4`(b): if a focus of a hyperbola `D` coincides with `S.center`, there is a
finite exception set `E` containing `D.pedalCurve S.center ∩ S` such that every point `p` on the
exterior arc `S ∩ D.exteriorRegion` outside `E` is a vertex of a triangle in `P(S, D)`. -/
theorem poncelet_focus_hyperbola_exterior_arc_vertices {S : EuclideanGeometry.Sphere Plane}
    {D : CentralConic} (hPair : IsThreePonceletPair S D) (hF : D.IsFocus S.center)
    (hHyp : D.IsHyperbola) :
    ∃ E : Set Plane, E.Finite ∧ D.pedalCurve S.center ∩ (S : Set Plane) ⊆ E ∧
      ∀ p ∈ S, p ∈ D.exteriorRegion → p ∉ E →
        ∃ T : Affine.Triangle ℝ Plane, IsInPonceletFamily S D T ∧ T.points 0 = p := by
  obtain ⟨_, _, hR, hCE_of⟩ := ce_of_threePair hPair; have hCE := hCE_of S.center hF
  have hSD_ne : S.center ≠ D.center := fun he ↦ by
    have hc0 : D.linearEccentricity = 0 := by rw [← D.dist_focus_center hF, he, dist_self]
    have hc2 := D.linearEccentricity_sq; rw [hc0, zero_pow (by norm_num)] at hc2
    linarith [D.alpha_pos, (D.isHyperbola_iff).mp hHyp]
  obtain ⟨q₁, q₂, hq_mem⟩ := two_circles_inter_subset_two_points hSD_ne S.radius D.semiMajor
  have hped_sub : D.pedalCurve S.center ∩ (S : Set Plane) ⊆ ({q₁, q₂} : Set Plane) := by
    rintro q ⟨hqPed, hqS⟩
    rcases hq_mem q (EuclideanGeometry.mem_sphere.mp hqS)
      (dist_eq_semiMajor_of_mem_pedalCurve_focus hF hqPed) with rfl | rfl <;> simp
  refine ⟨ponceletExceptionSet D S.center S ∪ (D.pedalCurve S.center ∩ (S : Set Plane)),
    (ponceletExceptionSet_finite hF hR hCE).union
      ((Set.Finite.insert q₁ (Set.finite_singleton q₂)).subset hped_sub), Set.subset_union_right,
    fun p hpS hpE hpNot ↦ poncelet_vertex_completion hF hR hCE hpS hpE (fun h ↦ hpNot (Or.inl h))⟩

/-- Forward direction of `prop:2.3`/`prop:2.4`: every vertex of a triangle in `P(S, D)` lies in
`D.exteriorRegion` and outside `D.pedalCurve S.center`. -/
theorem poncelet_vertex_mem_exteriorRegion_and_not_pedalCurve
    {S : EuclideanGeometry.Sphere Plane} {D : CentralConic} {T : Affine.Triangle ℝ Plane}
    (hT : IsInPonceletFamily S D T) (i : Fin 3) :
    T.points i ∈ D.exteriorRegion ∧ T.points i ∉ D.pedalCurve S.center :=
  poncelet_triangle_vertex_properties hT i

/-- Corollary `cor:2.2` (acute): when a focus of `D` coincides with `S.center`, `T ∈ P(S, D)` is
acute iff `D` is an ellipse. -/
theorem isAcuteTriangle_iff_isEllipse_of_focus {S : EuclideanGeometry.Sphere Plane}
    {D : CentralConic} {T : Affine.Triangle ℝ Plane}
    (hT : IsInPonceletFamily S D T) (hF : D.IsFocus S.center) :
    IsAcuteTriangle T ↔ D.IsEllipse := by
  obtain ⟨hO_eq, hR_eq, hR⟩ := poncelet_sphere_params hT
  rw [isAcuteTriangle_iff_dist_orthocenter, hO_eq, poncelet_focus_dist_OH hT hF, hR_eq,
    CentralConic.isEllipse_iff, poncelet_focus_beta hT hF]
  constructor <;> intro h <;> nlinarith [D.linearEccentricity_nonneg, hR]

/-- Corollary `cor:2.2` (obtuse): when a focus of `D` coincides with `S.center`, `T ∈ P(S, D)` is
obtuse iff `D` is a hyperbola. -/
theorem isObtuseTriangle_iff_isHyperbola_of_focus {S : EuclideanGeometry.Sphere Plane}
    {D : CentralConic} {T : Affine.Triangle ℝ Plane}
    (hT : IsInPonceletFamily S D T) (hF : D.IsFocus S.center) :
    IsObtuseTriangle T ↔ D.IsHyperbola := by
  obtain ⟨hO_eq, hR_eq, hR⟩ := poncelet_sphere_params hT
  rw [isObtuseTriangle_iff_dist_orthocenter, hO_eq, poncelet_focus_dist_OH hT hF, hR_eq,
    CentralConic.isHyperbola_iff, poncelet_focus_beta hT hF]
  constructor <;> intro h <;> nlinarith [D.linearEccentricity_nonneg, hR]

/-- Corollary `cor:2.4`: if a focus of `D` coincides with `S.center`, then `R = 2 a` and
`dist O H = 2 c = 2 √(a^2 ∓ b^2)` (`eq:2.10`). -/
theorem circumradius_eq_two_mul_semiMajor_of_focus {S : EuclideanGeometry.Sphere Plane}
    {D : CentralConic} {T : Affine.Triangle ℝ Plane}
    (hT : IsInPonceletFamily S D T) (hF : D.IsFocus S.center) :
    S.radius = 2 * D.semiMajor ∧ dist S.center T.orthocenter = 2 * D.linearEccentricity ∧
      (D.IsEllipse →
        dist S.center T.orthocenter = 2 * Real.sqrt (D.semiMajor ^ 2 - D.semiMinor ^ 2)) ∧
      (D.IsHyperbola →
        dist S.center T.orthocenter = 2 * Real.sqrt (D.semiMajor ^ 2 + D.semiMinor ^ 2)) := by
  obtain ⟨ha, _⟩ := axes_of_poncelet_focus hT hF; have hOH := poncelet_focus_dist_OH hT hF
  refine ⟨by linarith, hOH, fun hEll ↦ ?_, fun hHyp ↦ ?_⟩
  · rw [hOH, ← ellipse_linearEccentricity_sq hEll, Real.sqrt_sq D.linearEccentricity_nonneg]
  · have hc2 : D.linearEccentricity ^ 2 = D.semiMajor ^ 2 + D.semiMinor ^ 2 := by
      rw [D.linearEccentricity_sq, D.semiMajor_sq, D.semiMinor_sq,
        abs_of_neg ((D.isHyperbola_iff).mp hHyp)]; ring
    rw [hOH, ← hc2, Real.sqrt_sq D.linearEccentricity_nonneg]

/-- Corollary `cor:2.5`: if a focus of a hyperbola `D` coincides with `S.center`, its eccentricity
satisfies `1 < D.eccentricity < 3`. -/
theorem eccentricity_bounds_of_hyperbola_focus {S : EuclideanGeometry.Sphere Plane}
    {D : CentralConic} {T : Affine.Triangle ℝ Plane}
    (hT : IsInPonceletFamily S D T) (hF : D.IsFocus S.center) (hHyp : D.IsHyperbola) :
    1 < D.eccentricity ∧ D.eccentricity < 3 := by
  rw [D.eccentricity_def]; have ha := D.semiMajor_pos
  refine ⟨(one_lt_div ha).mpr ?_, (div_lt_iff₀ ha).mpr
    (by linarith [poncelet_focus_circumradius_ineq hT hF, (axes_of_poncelet_focus hT hF).1])⟩
  have hsq : D.semiMajor ^ 2 < D.linearEccentricity ^ 2 := by
    rw [D.semiMajor_sq, D.linearEccentricity_sq]; linarith [(D.isHyperbola_iff).mp hHyp]
  nlinarith [D.linearEccentricity_nonneg]

/-- Proposition `prop:2.5`: if the circumcircle `C(O, R)` and orthocenter circle `C(O_hat, R_hat)`
are congruent (`d₊ d₋ / R = R`), then the central conic is necessarily a hyperbola. -/
theorem isHyperbola_of_congruent_orthocenter_circle {S : EuclideanGeometry.Sphere Plane}
    {D : CentralConic} {T : Affine.Triangle ℝ Plane} (hT : IsInPonceletFamily S D T)
    {F : Plane} (hF : D.IsFocus F)
    (hcong : dist S.center F * dist S.center (Equiv.pointReflection D.center F) / S.radius =
      S.radius) : D.IsHyperbola := by
  obtain ⟨_, _, hR⟩ := poncelet_sphere_params hT
  let d₁ := dist S.center F; let d₂ := dist S.center (Equiv.pointReflection D.center F)
  have hd_prod : d₁ * d₂ = S.radius ^ 2 := by
    have h := congr_arg (· * S.radius) hcong; rw [div_mul_cancel₀ _ hR.ne'] at h; linarith
  have hce := poncelet_chapple_euler_forward hT hF
  have hd_ne : d₁ ≠ d₂ := fun e ↦ four_conicSign_mul_ne_zero D hR (by
    have hd1 : d₁ ^ 2 = S.radius ^ 2 := by rw [← e] at hd_prod; linarith [sq d₁]
    rw [← hce]; change (S.radius ^ 2 - d₁ ^ 2) * (S.radius ^ 2 - d₂ ^ 2) = 0
    rw [← e, hd1, sub_self, zero_mul])
  have hneg : 4 * D.conicSign * D.semiMinor ^ 2 * S.radius ^ 2 < 0 := by
    rw [← hce]; change (S.radius ^ 2 - d₁ ^ 2) * (S.radius ^ 2 - d₂ ^ 2) < 0
    rw [show (S.radius ^ 2 - d₁ ^ 2) * (S.radius ^ 2 - d₂ ^ 2) = -S.radius ^ 2 * (d₁ - d₂) ^ 2 by
      linear_combination (d₁ * d₂ - S.radius ^ 2) * hd_prod, neg_mul]
    exact neg_lt_zero.mpr (mul_pos (sq_pos_of_pos hR) (sq_pos_of_ne_zero (sub_ne_zero.mpr hd_ne)))
  exact D.isEllipse_or_isHyperbola.resolve_left fun he ↦ by
    rw [D.conicSign_of_isEllipse he] at hneg
    nlinarith [sq_pos_of_pos D.semiMinor_pos, sq_pos_of_pos hR]

private lemma dist_sq_focal_pt (O : Plane) (c : ℝ) :
    dist O (pt c 0) ^ 2 = (O 0 - c) ^ 2 + O 1 ^ 2 ∧
      dist O (pt (-c) 0) ^ 2 = (O 0 + c) ^ 2 + O 1 ^ 2 :=
  ⟨by rw [dist_sq_plane_eq, pt_apply_zero, pt_apply_one]; ring,
   by rw [dist_sq_plane_eq, pt_apply_zero, pt_apply_one]; ring⟩

/-- Remark `rem:2.1`: in the focal coordinate frame `(±c, 0)`, the Cassini oval equation
`dist O (pt c 0) * dist O (pt (-c) 0) = R^2` is equivalent to
`(x^2 + y^2)^2 = R^4 - c^4 + 2 c^2 (x^2 - y^2)`. -/
theorem cassini_oval_equation (O : Plane) (R c : ℝ) :
    dist O (pt c 0) * dist O (pt (-c) 0) = R ^ 2 ↔
      (O 0 ^ 2 + O 1 ^ 2) ^ 2 = R ^ 4 - c ^ 4 + 2 * c ^ 2 * (O 0 ^ 2 - O 1 ^ 2) := by
  obtain ⟨hd1, hd2⟩ := dist_sq_focal_pt O c
  rw [← sq_eq_sq₀ (mul_nonneg dist_nonneg dist_nonneg) (sq_nonneg R), mul_pow, hd1, hd2]
  constructor <;> intro h <;> linear_combination h

/-- Remark `rem:2.1` (Lemniscate of Bernoulli): when `R = c`, the Cassini oval reduces to
`(x^2 + y^2)^2 = 2 c^2 (x^2 - y^2)`. -/
theorem cassini_oval_bernoulli (O : Plane) (c : ℝ) :
    dist O (pt c 0) * dist O (pt (-c) 0) = c ^ 2 ↔
      (O 0 ^ 2 + O 1 ^ 2) ^ 2 = 2 * c ^ 2 * (O 0 ^ 2 - O 1 ^ 2) := by
  rw [cassini_oval_equation O c c]; constructor <;> intro h <;> linarith

/-- Remark `rem:2.2` (algebraic equivalence): in the focal frame `(±c, 0)`, the Chapple--Euler
equation for `R = 2a` (`β = R^2 / 4 - c^2`) is equivalent to
`(x^2 + y^2)^2 - 2 R^2 (x^2 + y^2) - 2 c^2 (x^2 - y^2) + 2 R^2 c^2 + c^4 = 0`. -/
theorem circumcenter_locus_major_axis_equation (O : Plane) (R c : ℝ) :
    (R ^ 2 - dist O (pt c 0) ^ 2) * (R ^ 2 - dist O (pt (-c) 0) ^ 2) =
        4 * (R ^ 2 / 4 - c ^ 2) * R ^ 2 ↔
      (O 0 ^ 2 + O 1 ^ 2) ^ 2 - 2 * R ^ 2 * (O 0 ^ 2 + O 1 ^ 2) -
        2 * c ^ 2 * (O 0 ^ 2 - O 1 ^ 2) + 2 * R ^ 2 * c ^ 2 + c ^ 4 = 0 := by
  obtain ⟨hd1, hd2⟩ := dist_sq_focal_pt O c; rw [hd1, hd2]
  constructor <;> intro h <;> linear_combination h

/-- Remark `rem:2.2` (geometric locus): if `D` is centered at the origin with focus `(c, 0)` and
`T ∈ P(S, D)` has circumradius `S.radius = 2 * D.semiMajor`, then `S.center` lies on the quartic
curve `(x^2 + y^2)^2 - 2 R^2 (x^2 + y^2) - 2 c^2 (x^2 - y^2) + 2 R^2 c^2 + c^4 = 0`. -/
theorem circumcenter_locus_major_axis_of_poncelet {S : EuclideanGeometry.Sphere Plane}
    {D : CentralConic} {T : Affine.Triangle ℝ Plane} {c : ℝ}
    (hc0 : D.center = 0) (hF : D.IsFocus (pt c 0)) (hT : IsInPonceletFamily S D T)
    (hRa : S.radius = 2 * D.semiMajor) :
    (S.center 0 ^ 2 + S.center 1 ^ 2) ^ 2 - 2 * S.radius ^ 2 * (S.center 0 ^ 2 + S.center 1 ^ 2) -
      2 * c ^ 2 * (S.center 0 ^ 2 - S.center 1 ^ 2) + 2 * S.radius ^ 2 * c ^ 2 + c ^ 4 = 0 := by
  have hce := poncelet_chapple_euler_forward hT hF
  have hrefl : Equiv.pointReflection D.center (pt c 0) = pt (-c) 0 := by
    rw [Equiv.pointReflection_apply, hc0, vsub_eq_sub, vadd_eq_add]; ext i; fin_cases i <;> simp
  have hc2 : c ^ 2 = D.linearEccentricity ^ 2 := by
    have hd : dist (pt c 0) D.center ^ 2 = D.linearEccentricity ^ 2 :=
      by rw [D.dist_focus_center hF]
    rw [dist_sq_plane_eq] at hd; simpa [hc0] using hd
  have hβ : D.conicSign * D.semiMinor ^ 2 = S.radius ^ 2 / 4 - c ^ 2 := by
    rw [D.conicSign_mul_semiMinor_sq]
    linarith [D.linearEccentricity_sq, D.semiMajor_sq,
      show S.radius ^ 2 / 4 = D.semiMajor ^ 2 by rw [hRa]; ring]
  rw [hrefl, mul_assoc 4, hβ] at hce
  exact (circumcenter_locus_major_axis_equation S.center S.radius c).mp hce

end FocusConfigurationAndLoci

end Papers.arxiv_2603_28822
