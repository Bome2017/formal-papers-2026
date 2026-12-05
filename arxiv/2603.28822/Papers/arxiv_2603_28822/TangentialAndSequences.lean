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

public import Papers.arxiv_2603_28822.Defs
public import Papers.arxiv_2603_28822.TriangleIdentities
public import Papers.arxiv_2603_28822.OrthicFoundations
public import Papers.arxiv_2603_28822.PonceletComplex
public import Papers.arxiv_2603_28822.PonceletFoundations
public import Papers.arxiv_2603_28822.PonceletInvariance
public import Papers.arxiv_2603_28822.CircumscribedProperties
public import Papers.arxiv_2603_28822.InellipseConstructions

/-!
# Tangential Triangle API (Section 5.2)

Formalizes Definition `def:5.2` and the foundational Euclidean/complex geometry API of tangential
triangles of `arXiv:2603.28822v1` under standard Lean axioms (`0` megatheorems). The Poncelet
invariance theorems (`thm:5.8`--`thm:5.10`, `cor:5.18`--`cor:5.20`) live in
`Papers/arxiv_2603_28822/TangentialInvariants.lean`.

## Main declarations

* `tangentialTriangle`: the nondegenerate tangential triangle of any oblique triangle `T`,
  together with pole-polar (`tangentialPoints_polar_eq_sideline`,
  `tangentialPoints_eq_pole_sideline`), tangency (`tangentialTriangle_sideline_isTangentAt`,
  `tangentialTriangle_sideline_isTangent`), universal circumcenter/circumradius
  (`tangentialTriangle_circumcenter`, `tangentialTriangle_circumradius`), and acute incircle
  (`tangentialTriangle_insphere_of_acute`, `exists_acute_triangle_tangentialTriangle_eq`)
  characterizations.

## Source correspondence

* `main.tex` (`arXiv:2603.28822v1`), Section 5.2
  (`\label{def:5.2}`, lines 1108–1114) and surrounding tangential-triangle properties.
-/

public section

namespace Papers.arxiv_2603_28822

open scoped RealInnerProductSpace Affine EuclideanGeometry

section TangentialTriangleAPI

private def cycJ (i : Fin 3) : Fin 3 :=
  match i with | 0 => 1 | 1 => 2 | 2 => 0

private def cycK (i : Fin 3) : Fin 3 :=
  match i with | 0 => 2 | 1 => 0 | 2 => 1

private lemma sideline_eq_cycJK (T : Affine.Triangle ℝ Plane) (i : Fin 3) :
    sideline T i = line[ℝ, T.points (cycJ i), T.points (cycK i)] := by
  fin_cases i
  · exact sideline_zero T
  · exact sideline_one T
  · exact sideline_two T

private lemma cycJ_ne_cycK (i : Fin 3) : cycJ i ≠ cycK i := by
  fin_cases i <;> decide

private lemma cycJ_ne_self (i : Fin 3) : cycJ i ≠ i := by
  fin_cases i <;> decide

private lemma cycK_ne_self (i : Fin 3) : cycK i ≠ i := by
  fin_cases i <;> decide

private lemma mem_line_iff_det {p q x : Plane} (hpq : p ≠ q) :
    x ∈ line[ℝ, p, q] ↔ (p 1 - q 1) * (x 0 - p 0) + (q 0 - p 0) * (x 1 - p 1) = 0 := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    rw [AffineMap.lineMap_apply_module]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  · intro h
    by_cases hdx : q 0 - p 0 = 0
    · have hdy : q 1 - p 1 ≠ 0 := fun hdy ↦
        hpq (plane_ext (by linarith) (by linarith))
      refine ⟨(x 1 - p 1) / (q 1 - p 1), ?_⟩
      rw [AffineMap.lineMap_apply_module]
      have hx0 : x 0 = p 0 := by
        have h1 : (p 1 - q 1) * (x 0 - p 0) = 0 := by linear_combination h - (x 1 - p 1) * hdx
        have hpq1 : p 1 - q 1 ≠ 0 := by intro h0; apply hdy; linarith
        linarith [(mul_eq_zero.mp h1).resolve_left hpq1]
      apply plane_ext
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [hx0, show q 0 = p 0 by linarith]; ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [hdy]; ring
    · refine ⟨(x 0 - p 0) / (q 0 - p 0), ?_⟩
      rw [AffineMap.lineMap_apply_module]
      apply plane_ext
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [hdx]; ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [hdx]; linear_combination -h

private lemma mem_affineSpan_triangle (U : Affine.Triangle ℝ Plane) (p : Plane) :
    p ∈ affineSpan ℝ (Set.range U.points) := by
  have htop : affineSpan ℝ (Set.range U.points) = ⊤ :=
    U.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by
      rw [Fintype.card_fin, finrank_euclideanSpace_fin])
  rw [htop]
  exact AffineSubspace.mem_top ℝ Plane p

private lemma toC_circle_mul_star (T : Affine.Triangle ℝ Plane) (i : Fin 3) :
    toC (T.points i - T.circumcenter) * star (toC (T.points i - T.circumcenter)) =
      (T.circumradius : ℂ) ^ 2 := by
  rw [toC_mul_star, ← dist_eq_norm, T.dist_circumcenter_eq_circumradius i]

private lemma toC_circle_ne_zero (T : Affine.Triangle ℝ Plane) (i : Fin 3) :
    toC (T.points i - T.circumcenter) ≠ 0 := by
  intro h
  have h1 := toC_circle_mul_star T i
  rw [h, zero_mul] at h1
  have hR : (T.circumradius : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (circumradius_pos T).ne'
  exact pow_ne_zero 2 hR h1.symm

private lemma toC_sum_vertices_eq_orthocenter (T : Affine.Triangle ℝ Plane) :
    toC (T.points 0 - T.circumcenter) + toC (T.points 1 - T.circumcenter) +
      toC (T.points 2 - T.circumcenter) = toC (T.orthocenter - T.circumcenter) := by
  rw [orthocenter_sub_circumcenter_eq T, toC_add, toC_add]

private lemma cos_interiorAngle_eq_cycJK (T : Affine.Triangle ℝ Plane) (i : Fin 3) :
    Real.cos (interiorAngle T i) =
      ⟪T.points (cycJ i) - T.points i, T.points (cycK i) - T.points i⟫ /
        (dist (T.points (cycJ i)) (T.points i) * dist (T.points (cycK i)) (T.points i)) := by
  have hci := cos_interiorAngle_eq_inner T i
  fin_cases i <;> exact hci

private lemma chord_sum_ne_zero_of_oblique {T : Affine.Triangle ℝ Plane}
    (hob : IsObliqueTriangle T) (i : Fin 3) :
    (T.points (cycJ i) - T.circumcenter) + (T.points (cycK i) - T.circumcenter) ≠ 0 := by
  intro hsum
  have hcos := cos_interiorAngle_ne_zero_of_oblique hob i
  have hinner : ⟪T.points (cycJ i) - T.points i, T.points (cycK i) - T.points i⟫ = 0 := by
    set u := T.points (cycJ i) - T.circumcenter
    set v := T.points (cycK i) - T.circumcenter
    set w := T.points i - T.circumcenter
    have hv : v = -u := eq_neg_of_add_eq_zero_right hsum
    have h1 : T.points (cycJ i) - T.points i = u - w := by dsimp [u, w]; abel
    have h2 : T.points (cycK i) - T.points i = -(u + w) := by
      rw [show T.points (cycK i) - T.points i = v - w by dsimp [v, w]; abel, hv]; abel
    rw [h1, h2, inner_neg_right, inner_sub_left, inner_add_right, inner_add_right,
      real_inner_comm w u, inner_vertex_sub_circumcenter_self T (cycJ i),
      inner_vertex_sub_circumcenter_self T i]
    ring
  rw [cos_interiorAngle_eq_cycJK, hinner, zero_div] at hcos
  exact hcos rfl

private lemma toC_chord_sum_ne_zero_of_oblique {T : Affine.Triangle ℝ Plane}
    (hob : IsObliqueTriangle T) (i : Fin 3) :
    toC (T.points (cycJ i) - T.circumcenter) + toC (T.points (cycK i) - T.circumcenter) ≠ 0 := by
  rw [← toC_add]
  intro h
  exact chord_sum_ne_zero_of_oblique hob i (toC_inj (h.trans toC_zero.symm))

private lemma vertex_sub_sq_sum (T : Affine.Triangle ℝ Plane) (i : Fin 3) :
    (T.points i - T.circumcenter) 0 ^ 2 + (T.points i - T.circumcenter) 1 ^ 2 =
      T.circumradius ^ 2 := by
  have h := inner_vertex_sub_circumcenter_self T i
  rw [inner_plane_eq] at h
  nlinarith

private lemma tangential_det_ne_zero_of_oblique {T : Affine.Triangle ℝ Plane}
    (hob : IsObliqueTriangle T) (i : Fin 3) :
    let u := T.points (cycJ i) - T.circumcenter
    let v := T.points (cycK i) - T.circumcenter
    u 0 * v 1 - u 1 * v 0 ≠ 0 := by
  intro u v hd
  have hu2 : u 0 ^ 2 + u 1 ^ 2 = T.circumradius ^ 2 := vertex_sub_sq_sum T (cycJ i)
  have hv2 : v 0 ^ 2 + v 1 ^ 2 = T.circumradius ^ 2 := vertex_sub_sq_sum T (cycK i)
  have hlag : (u 0 * v 0 + u 1 * v 1) ^ 2 = (T.circumradius ^ 2) ^ 2 := by
    have h1 : (u 0 * v 0 + u 1 * v 1) ^ 2 + (u 0 * v 1 - u 1 * v 0) ^ 2 =
        (u 0 ^ 2 + u 1 ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by ring
    rw [hd, hu2, hv2] at h1
    linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hlag with hpos | hneg
  · have hsub : (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 = 0 := by linarith
    have huv : u = v := plane_ext
      (by nlinarith [sq_nonneg (u 0 - v 0), sq_nonneg (u 1 - v 1)])
      (by nlinarith [sq_nonneg (u 0 - v 0), sq_nonneg (u 1 - v 1)])
    exact vertices_ne T (cycJ_ne_cycK i) (by
      have := congr_arg (· + T.circumcenter) huv; simpa [u, v] using this)
  · have hadd : (u 0 + v 0) ^ 2 + (u 1 + v 1) ^ 2 = 0 := by linarith
    have h0 : u 0 + v 0 = 0 := by nlinarith [sq_nonneg (u 0 + v 0), sq_nonneg (u 1 + v 1)]
    have h1 : u 1 + v 1 = 0 := by nlinarith [sq_nonneg (u 0 + v 0), sq_nonneg (u 1 + v 1)]
    exact chord_sum_ne_zero_of_oblique hob i (plane_ext
      (by simpa only [PiLp.add_apply, PiLp.zero_apply] using h0)
      (by simpa only [PiLp.add_apply, PiLp.zero_apply] using h1))

private lemma tangentialPoints_sub_circumcenter_eq (T : Affine.Triangle ℝ Plane) (i : Fin 3) :
    let O := T.circumcenter
    let R := T.circumradius
    let u := T.points (cycJ i) - O
    let v := T.points (cycK i) - O
    let d := u 0 * v 1 - u 1 * v 0
    tangentialPoints T i - O = pt (R ^ 2 * (v 1 - u 1) / d) (R ^ 2 * (u 0 - v 0) / d) := by
  dsimp only
  rw [tangentialPoints_def]
  change (T.circumcenter + pt _ _) - T.circumcenter = pt _ _
  rw [add_sub_cancel_left]
  fin_cases i <;> rfl

private lemma inner_tangentialPoints_cycJ {T : Affine.Triangle ℝ Plane}
    (hob : IsObliqueTriangle T) (i : Fin 3) :
    ⟪T.points (cycJ i) - T.circumcenter, tangentialPoints T i - T.circumcenter⟫ =
      T.circumradius ^ 2 := by
  set u := T.points (cycJ i) - T.circumcenter
  set v := T.points (cycK i) - T.circumcenter
  have hd : u 0 * v 1 - u 1 * v 0 ≠ 0 := tangential_det_ne_zero_of_oblique hob i
  rw [tangentialPoints_sub_circumcenter_eq, inner_plane_eq, pt_apply_zero, pt_apply_one]
  change u 0 * (T.circumradius ^ 2 * (v 1 - u 1) / (u 0 * v 1 - u 1 * v 0)) +
    u 1 * (T.circumradius ^ 2 * (u 0 - v 0) / (u 0 * v 1 - u 1 * v 0)) = T.circumradius ^ 2
  calc u 0 * (T.circumradius ^ 2 * (v 1 - u 1) / (u 0 * v 1 - u 1 * v 0)) +
        u 1 * (T.circumradius ^ 2 * (u 0 - v 0) / (u 0 * v 1 - u 1 * v 0))
      = T.circumradius ^ 2 * (u 0 * v 1 - u 1 * v 0) / (u 0 * v 1 - u 1 * v 0) := by ring
    _ = T.circumradius ^ 2 := mul_div_cancel_right₀ _ hd

private lemma inner_tangentialPoints_cycK {T : Affine.Triangle ℝ Plane}
    (hob : IsObliqueTriangle T) (i : Fin 3) :
    ⟪T.points (cycK i) - T.circumcenter, tangentialPoints T i - T.circumcenter⟫ =
      T.circumradius ^ 2 := by
  set u := T.points (cycJ i) - T.circumcenter
  set v := T.points (cycK i) - T.circumcenter
  have hd : u 0 * v 1 - u 1 * v 0 ≠ 0 := tangential_det_ne_zero_of_oblique hob i
  rw [tangentialPoints_sub_circumcenter_eq, inner_plane_eq, pt_apply_zero, pt_apply_one]
  change v 0 * (T.circumradius ^ 2 * (v 1 - u 1) / (u 0 * v 1 - u 1 * v 0)) +
    v 1 * (T.circumradius ^ 2 * (u 0 - v 0) / (u 0 * v 1 - u 1 * v 0)) = T.circumradius ^ 2
  calc v 0 * (T.circumradius ^ 2 * (v 1 - u 1) / (u 0 * v 1 - u 1 * v 0)) +
        v 1 * (T.circumradius ^ 2 * (u 0 - v 0) / (u 0 * v 1 - u 1 * v 0))
      = T.circumradius ^ 2 * (u 0 * v 1 - u 1 * v 0) / (u 0 * v 1 - u 1 * v 0) := by ring
    _ = T.circumradius ^ 2 := mul_div_cancel_right₀ _ hd

private lemma inner_tangentialPoints_of_ne {T : Affine.Triangle ℝ Plane}
    (hob : IsObliqueTriangle T) {i j : Fin 3} (hji : j ≠ i) :
    ⟪T.points j - T.circumcenter, tangentialPoints T i - T.circumcenter⟫ =
      T.circumradius ^ 2 := by
  have hcases : j = cycJ i ∨ j = cycK i := by
    fin_cases i <;> fin_cases j <;> simp_all [cycJ, cycK]
  rcases hcases with rfl | rfl
  · exact inner_tangentialPoints_cycJ hob i
  · exact inner_tangentialPoints_cycK hob i

private lemma tangentialPoints_ne_circumcenter {T : Affine.Triangle ℝ Plane}
    (hob : IsObliqueTriangle T) (i : Fin 3) :
    tangentialPoints T i ≠ T.circumcenter := by
  intro h
  have hi := inner_tangentialPoints_cycJ hob i
  rw [h, sub_self, inner_zero_right] at hi
  exact (pow_pos (circumradius_pos T) 2).ne' hi.symm

/-- For every oblique triangle `T`, the vertex `tangentialPoints T i` has polar equal to
`sideline T i` with respect to `T.circumsphere`. -/
theorem tangentialPoints_polar_eq_sideline {T : Affine.Triangle ℝ Plane}
    (hob : IsObliqueTriangle T) (i : Fin 3) :
    T.circumsphere.polar (tangentialPoints T i) = sideline T i := by
  have hR := circumradius_pos T
  have hne := tangentialPoints_ne_circumcenter hob i
  set O := T.circumcenter
  set R := T.circumradius
  set u := T.points (cycJ i) - O
  set v := T.points (cycK i) - O
  have hd : u 0 * v 1 - u 1 * v 0 ≠ 0 := tangential_det_ne_zero_of_oblique hob i
  rw [sideline_eq_cycJK]
  ext p
  rw [EuclideanGeometry.Sphere.mem_polar_iff_inner, Affine.Simplex.circumsphere_radius,
    Affine.Simplex.circumsphere_center, mem_line_iff_det (vertices_ne T (cycJ_ne_cycK i))]
  simp only [vsub_eq_sub]
  rw [or_iff_right hR.ne', or_iff_right hne, tangentialPoints_sub_circumcenter_eq, inner_plane_eq,
    pt_apply_zero, pt_apply_one]
  change (p 0 - O 0) * (R ^ 2 * (v 1 - u 1) / (u 0 * v 1 - u 1 * v 0)) +
      (p 1 - O 1) * (R ^ 2 * (u 0 - v 0) / (u 0 * v 1 - u 1 * v 0)) = R ^ 2 ↔ _
  have hdet_eq : (T.points (cycJ i) 1 - T.points (cycK i) 1) * (p 0 - T.points (cycJ i) 0) +
      (T.points (cycK i) 0 - T.points (cycJ i) 0) * (p 1 - T.points (cycJ i) 1) =
      (u 1 - v 1) * (p 0 - O 0 - u 0) + (v 0 - u 0) * (p 1 - O 1 - u 1) := by
    simp only [u, v, PiLp.sub_apply]; ring
  rw [hdet_eq]
  have hR2 : R ^ 2 ≠ 0 := pow_ne_zero 2 hR.ne'
  constructor
  · intro h
    have hmul : (p 0 - O 0) * (R ^ 2 * (v 1 - u 1)) +
        (p 1 - O 1) * (R ^ 2 * (u 0 - v 0)) = R ^ 2 * (u 0 * v 1 - u 1 * v 0) := by
      have h1 := congr_arg (· * (u 0 * v 1 - u 1 * v 0)) h
      simp only [add_mul, mul_div_assoc', div_mul_cancel₀ _ hd] at h1
      linarith
    have h0 : R ^ 2 * ((u 1 - v 1) * (p 0 - O 0 - u 0) +
        (v 0 - u 0) * (p 1 - O 1 - u 1)) = 0 := by linear_combination -hmul
    exact (mul_eq_zero.mp h0).resolve_left hR2
  · intro h
    have hnum : (p 0 - O 0) * (R ^ 2 * (v 1 - u 1)) + (p 1 - O 1) * (R ^ 2 * (u 0 - v 0)) =
        R ^ 2 * (u 0 * v 1 - u 1 * v 0) := by linear_combination -R ^ 2 * h
    calc (p 0 - O 0) * (R ^ 2 * (v 1 - u 1) / (u 0 * v 1 - u 1 * v 0)) +
          (p 1 - O 1) * (R ^ 2 * (u 0 - v 0) / (u 0 * v 1 - u 1 * v 0))
        = ((p 0 - O 0) * (R ^ 2 * (v 1 - u 1)) +
            (p 1 - O 1) * (R ^ 2 * (u 0 - v 0))) / (u 0 * v 1 - u 1 * v 0) := by ring
      _ = (R ^ 2 * (u 0 * v 1 - u 1 * v 0)) / (u 0 * v 1 - u 1 * v 0) := by rw [hnum]
      _ = R ^ 2 := mul_div_cancel_right₀ _ hd

/-- For every oblique triangle `T`, `tangentialPoints T i` is the pole of `sideline T i` with
respect to `T.circumsphere`. -/
theorem tangentialPoints_eq_pole_sideline {T : Affine.Triangle ℝ Plane}
    (hob : IsObliqueTriangle T) (i : Fin 3) [Nonempty (sideline T i)] :
    T.circumsphere.pole (sideline T i) = tangentialPoints T i := by
  have hpol := tangentialPoints_polar_eq_sideline hob i
  have hR : T.circumsphere.radius ≠ 0 := by
    rw [Affine.Simplex.circumsphere_radius]; exact (circumradius_pos T).ne'
  have h1 := EuclideanGeometry.Sphere.pole_polar hR (tangentialPoints T i)
  convert h1 using 1
  rw [EuclideanGeometry.Sphere.pole, EuclideanGeometry.Sphere.pole]
  congr 1
  simp [hpol]

private lemma toC_tangentialPoints_sub_circumcenter {T : Affine.Triangle ℝ Plane}
    (hob : IsObliqueTriangle T) (i : Fin 3) :
    toC (tangentialPoints T i - T.circumcenter) =
      2 * toC (T.points (cycJ i) - T.circumcenter) * toC (T.points (cycK i) - T.circumcenter) /
        (toC (T.points (cycJ i) - T.circumcenter) + toC (T.points (cycK i) - T.circumcenter)) := by
  set O := T.circumcenter
  set R := T.circumradius
  set u := T.points (cycJ i) - O
  set v := T.points (cycK i) - O
  set d := u 0 * v 1 - u 1 * v 0
  have hd : d ≠ 0 := tangential_det_ne_zero_of_oblique hob i
  have hsum : toC u + toC v ≠ 0 := toC_chord_sum_ne_zero_of_oblique hob i
  have hu2 : u 0 ^ 2 + u 1 ^ 2 = R ^ 2 := vertex_sub_sq_sum T (cycJ i)
  have hv2 : v 0 ^ 2 + v 1 ^ 2 = R ^ 2 := vertex_sub_sq_sum T (cycK i)
  rw [eq_div_iff hsum, tangentialPoints_sub_circumcenter_eq]
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, toC_re, toC_im,
      pt_apply_zero, pt_apply_one, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, add_zero]
    change R ^ 2 * (v 1 - u 1) / d * (u 0 + v 0) - R ^ 2 * (u 0 - v 0) / d * (u 1 + v 1) =
      2 * u 0 * v 0 - 2 * u 1 * v 1
    apply mul_right_cancel₀ hd
    calc (R ^ 2 * (v 1 - u 1) / d * (u 0 + v 0) - R ^ 2 * (u 0 - v 0) / d * (u 1 + v 1)) * d
        = R ^ 2 * (v 1 - u 1) * (u 0 + v 0) - R ^ 2 * (u 0 - v 0) * (u 1 + v 1) := by
          rw [sub_mul, mul_right_comm _ (u 0 + v 0), div_mul_cancel₀ _ hd,
            mul_right_comm _ (u 1 + v 1), div_mul_cancel₀ _ hd]
      _ = (2 * u 0 * v 0 - 2 * u 1 * v 1) * d := by
          dsimp only [d]; linear_combination -2 * v 0 * v 1 * hu2 + 2 * u 0 * u 1 * hv2
  · simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, toC_re, toC_im,
      pt_apply_zero, pt_apply_one, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, add_zero]
    change R ^ 2 * (v 1 - u 1) / d * (u 1 + v 1) + R ^ 2 * (u 0 - v 0) / d * (u 0 + v 0) =
      2 * u 0 * v 1 + 2 * u 1 * v 0
    apply mul_right_cancel₀ hd
    calc (R ^ 2 * (v 1 - u 1) / d * (u 1 + v 1) + R ^ 2 * (u 0 - v 0) / d * (u 0 + v 0)) * d
        = R ^ 2 * (v 1 - u 1) * (u 1 + v 1) + R ^ 2 * (u 0 - v 0) * (u 0 + v 0) := by
          rw [add_mul, mul_right_comm _ (u 1 + v 1), div_mul_cancel₀ _ hd,
            mul_right_comm _ (u 0 + v 0), div_mul_cancel₀ _ hd]
      _ = (2 * u 0 * v 1 + 2 * u 1 * v 0) * d := by
          dsimp only [d]
          linear_combination -(u 0 ^ 2 - u 1 ^ 2) * hv2 - (v 1 ^ 2 - v 0 ^ 2) * hu2

private lemma star_toC_tangentialPoints_sub_circumcenter {T : Affine.Triangle ℝ Plane}
    (hob : IsObliqueTriangle T) (i : Fin 3) :
    star (toC (tangentialPoints T i - T.circumcenter)) =
      2 * (T.circumradius : ℂ) ^ 2 /
        (toC (T.points (cycJ i) - T.circumcenter) + toC (T.points (cycK i) - T.circumcenter)) := by
  set zj := toC (T.points (cycJ i) - T.circumcenter)
  set zk := toC (T.points (cycK i) - T.circumcenter)
  have hzj := toC_circle_mul_star T (cycJ i)
  have hzk := toC_circle_mul_star T (cycK i)
  have hzj0 : zj ≠ 0 := toC_circle_ne_zero T (cycJ i)
  have hzk0 : zk ≠ 0 := toC_circle_ne_zero T (cycK i)
  have hsum : zj + zk ≠ 0 := toC_chord_sum_ne_zero_of_oblique hob i
  have hssum : star zj + star zk ≠ 0 := by rw [← star_add]; exact star_ne_zero.mpr hsum
  rw [toC_tangentialPoints_sub_circumcenter hob i]
  simp only [star_div₀, star_mul', star_add, star_ofNat]
  rw [div_eq_div_iff hssum hsum]
  have h1 : star zj = (T.circumradius : ℂ) ^ 2 / zj :=
    eq_div_of_mul_eq hzj0 (by rw [mul_comm]; exact hzj)
  have h2 : star zk = (T.circumradius : ℂ) ^ 2 / zk :=
    eq_div_of_mul_eq hzk0 (by rw [mul_comm]; exact hzk)
  rw [h1, h2]
  field_simp [hzj0, hzk0]
  ring

private lemma tangentialPoints_sub_circumcenter_smul {T : Affine.Triangle ℝ Plane}
    (hob : IsObliqueTriangle T) (i : Fin 3) :
    let u := T.points (cycJ i) - T.circumcenter
    let v := T.points (cycK i) - T.circumcenter
    tangentialPoints T i - T.circumcenter = (2 * T.circumradius ^ 2 / ‖u + v‖ ^ 2) • (u + v) := by
  intro u v
  apply toC_inj
  have hsum_ne : u + v ≠ 0 := chord_sum_ne_zero_of_oblique hob i
  have hnorm_pos : 0 < ‖u + v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hsum_ne)
  have h1 := star_toC_tangentialPoints_sub_circumcenter hob i
  have h2 := congr_arg star h1
  rw [star_star] at h2
  simp only [star_div₀, star_mul', star_ofNat, star_pow, Complex.star_def,
    Complex.conj_ofReal] at h2
  rw [h2, toC_smul, toC_add]
  have hmul : (toC u + toC v) * (starRingEnd ℂ) (toC u + toC v) = (‖u + v‖ : ℂ) ^ 2 := by
    have := toC_mul_star (u + v); rwa [toC_add] at this
  have hcsum : (starRingEnd ℂ) (toC u + toC v) ≠ 0 :=
    star_ne_zero.mpr (toC_chord_sum_ne_zero_of_oblique hob i)
  have hcnorm : (‖u + v‖ : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hnorm_pos.ne'
  push_cast
  rw [div_eq_iff hcsum]
  calc 2 * (T.circumradius : ℂ) ^ 2
      = 2 * (T.circumradius : ℂ) ^ 2 / (‖u + v‖ : ℂ) ^ 2 * (‖u + v‖ : ℂ) ^ 2 :=
        (div_mul_cancel₀ _ hcnorm).symm
    _ = 2 * (T.circumradius : ℂ) ^ 2 / (‖u + v‖ : ℂ) ^ 2 *
          ((toC u + toC v) * (starRingEnd ℂ) (toC u + toC v)) := by rw [← hmul]
    _ = 2 * (T.circumradius : ℂ) ^ 2 / (‖u + v‖ : ℂ) ^ 2 * (toC u + toC v) *
          (starRingEnd ℂ) (toC u + toC v) := by ring

/-- For every oblique triangle `T`, the three tangential vertices are affinely independent. -/
theorem tangentialPoints_affineIndependent {T : Affine.Triangle ℝ Plane}
    (hob : IsObliqueTriangle T) : AffineIndependent ℝ (tangentialPoints T) := by
  set O := T.circumcenter
  set R := T.circumradius
  set z0 := toC (T.points 0 - O)
  set z1 := toC (T.points 1 - O)
  set z2 := toC (T.points 2 - O)
  set t0 := toC (tangentialPoints T 0 - O)
  set t1 := toC (tangentialPoints T 1 - O)
  set t2 := toC (tangentialPoints T 2 - O)
  have hz0 := toC_circle_mul_star T 0; have hz1 := toC_circle_mul_star T 1
  have hz2 := toC_circle_mul_star T 2
  have hz00 : z0 ≠ 0 := toC_circle_ne_zero T 0; have hz10 : z1 ≠ 0 := toC_circle_ne_zero T 1
  have hz20 : z2 ≠ 0 := toC_circle_ne_zero T 2
  have hs0 : z1 + z2 ≠ 0 := toC_chord_sum_ne_zero_of_oblique hob 0
  have hs1 : z2 + z0 ≠ 0 := toC_chord_sum_ne_zero_of_oblique hob 1
  have hs2 : z0 + z1 ≠ 0 := toC_chord_sum_ne_zero_of_oblique hob 2
  have hd01 : z0 - z1 ≠ 0 := sub_ne_zero.mpr (fun h ↦
    vertices_ne T (by decide : (0 : Fin 3) ≠ 1) ((sub_left_inj (a := O)).mp (toC_inj h)))
  have hd02 : z0 - z2 ≠ 0 := sub_ne_zero.mpr (fun h ↦
    vertices_ne T (by decide : (0 : Fin 3) ≠ 2) ((sub_left_inj (a := O)).mp (toC_inj h)))
  have hd21 : z2 - z1 ≠ 0 := sub_ne_zero.mpr (fun h ↦
    vertices_ne T (by decide : (2 : Fin 3) ≠ 1) ((sub_left_inj (a := O)).mp (toC_inj h)))
  have ht0 : t0 = 2 * z1 * z2 / (z1 + z2) := toC_tangentialPoints_sub_circumcenter hob 0
  have ht1 : t1 = 2 * z2 * z0 / (z2 + z0) := toC_tangentialPoints_sub_circumcenter hob 1
  have ht2 : t2 = 2 * z0 * z1 / (z0 + z1) := toC_tangentialPoints_sub_circumcenter hob 2
  have h10 : t1 - t0 = 2 * z2 ^ 2 * (z0 - z1) / ((z2 + z0) * (z1 + z2)) := by
    rw [ht1, ht0]; field_simp [hs0, hs1]; ring
  have h20 : t2 - t0 = 2 * z1 ^ 2 * (z0 - z2) / ((z0 + z1) * (z1 + z2)) := by
    rw [ht2, ht0]; field_simp [hs0, hs2]; ring
  have h20_ne : t2 - t0 ≠ 0 := by
    rw [h20]; exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hz10)) hd02)
      (mul_ne_zero hs2 hs0)
  have hsq2 : z0 ^ 2 - z2 ^ 2 ≠ 0 := by
    have : z0 ^ 2 - z2 ^ 2 = (z0 - z2) * (z2 + z0) := by ring
    rw [this]; exact mul_ne_zero hd02 hs1
  have hratio : (t1 - t0) / (t2 - t0) =
      z2 ^ 2 * (z0 ^ 2 - z1 ^ 2) / (z1 ^ 2 * (z0 ^ 2 - z2 ^ 2)) := by
    rw [h10, h20]; field_simp [hs0, hs1, hs2, hz10, hsq2]; ring
  have hnot_real : (t1 - t0) / (t2 - t0) ≠ star ((t1 - t0) / (t2 - t0)) := by
    have hs0' : star z0 = (R : ℂ) ^ 2 / z0 := eq_div_of_mul_eq hz00 (by rw [mul_comm]; exact hz0)
    have hs1' : star z1 = (R : ℂ) ^ 2 / z1 := eq_div_of_mul_eq hz10 (by rw [mul_comm]; exact hz1)
    have hs2' : star z2 = (R : ℂ) ^ 2 / z2 := eq_div_of_mul_eq hz20 (by rw [mul_comm]; exact hz2)
    have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (circumradius_pos T).ne'
    have hstar_ratio : star ((t1 - t0) / (t2 - t0)) = (z0 ^ 2 - z1 ^ 2) / (z0 ^ 2 - z2 ^ 2) := by
      rw [hratio]
      simp only [star_div₀, star_mul', star_sub, star_pow]
      rw [hs0', hs1', hs2']
      have hnum_eq : ((R : ℂ) ^ 2 / z2) ^ 2 * (((R : ℂ) ^ 2 / z0) ^ 2 - ((R : ℂ) ^ 2 / z1) ^ 2) =
          (R : ℂ) ^ 8 * (z1 ^ 2 - z0 ^ 2) / (z0 ^ 2 * z1 ^ 2 * z2 ^ 2) := by
        field_simp [hz00, hz10, hz20]
      have hden_eq : ((R : ℂ) ^ 2 / z1) ^ 2 * (((R : ℂ) ^ 2 / z0) ^ 2 - ((R : ℂ) ^ 2 / z2) ^ 2) =
          (R : ℂ) ^ 8 * (z2 ^ 2 - z0 ^ 2) / (z0 ^ 2 * z1 ^ 2 * z2 ^ 2) := by
        field_simp [hz00, hz10, hz20]
      rw [hnum_eq, hden_eq]
      have hne_z : z0 ^ 2 * z1 ^ 2 * z2 ^ 2 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hz00) (pow_ne_zero 2 hz10)) (pow_ne_zero 2 hz20)
      have hne_den : z2 ^ 2 - z0 ^ 2 ≠ 0 := by intro h0; apply hsq2; linear_combination -h0
      field_simp [hR0, hne_z, hne_den, hsq2]
      ring
    intro heq
    rw [hstar_ratio, hratio] at heq
    have hdiff : z2 ^ 2 * (z0 ^ 2 - z1 ^ 2) / (z1 ^ 2 * (z0 ^ 2 - z2 ^ 2)) -
        (z0 ^ 2 - z1 ^ 2) / (z0 ^ 2 - z2 ^ 2) = 0 := sub_eq_zero.mpr heq
    have hfac : z2 ^ 2 * (z0 ^ 2 - z1 ^ 2) / (z1 ^ 2 * (z0 ^ 2 - z2 ^ 2)) -
        (z0 ^ 2 - z1 ^ 2) / (z0 ^ 2 - z2 ^ 2) =
        (z0 - z1) * (z0 + z1) * (z2 - z1) * (z1 + z2) / (z1 ^ 2 * (z0 ^ 2 - z2 ^ 2)) := by
      field_simp [hz10, hsq2]; ring
    rw [hfac] at hdiff
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hd01 hs2) hd21) hs0)
      (mul_ne_zero (pow_ne_zero 2 hz10) hsq2) hdiff
  rw [affineIndependent_iff_linearIndependent_vsub ℝ (tangentialPoints T) 0]
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have hsum_v : g ⟨1, by decide⟩ • (tangentialPoints T 1 - tangentialPoints T 0) +
      g ⟨2, by decide⟩ • (tangentialPoints T 2 - tangentialPoints T 0) = 0 := by
    have hfin : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) =
        {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
    rw [hfin, Finset.sum_pair (by decide)] at hg
    simpa [vsub_eq_sub] using hg
  have hc_sum : (g ⟨1, by decide⟩ : ℂ) * (t1 - t0) + (g ⟨2, by decide⟩ : ℂ) * (t2 - t0) = 0 := by
    have h1 := congr_arg toC hsum_v
    rw [toC_add, toC_smul, toC_smul, toC_zero] at h1
    have ht10 : toC (tangentialPoints T 1 - tangentialPoints T 0) = t1 - t0 := by
      dsimp [t1, t0]; rw [← toC_sub]; congr 1; abel
    have ht20 : toC (tangentialPoints T 2 - tangentialPoints T 0) = t2 - t0 := by
      dsimp [t2, t0]; rw [← toC_sub]; congr 1; abel
    rwa [ht10, ht20] at h1
  have hg1 : g ⟨1, by decide⟩ = 0 := by
    by_contra h1
    have h1c : (g ⟨1, by decide⟩ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1
    have hrat : (t1 - t0) / (t2 - t0) = (-(g ⟨2, by decide⟩ / g ⟨1, by decide⟩) : ℝ) := by
      push_cast
      rw [div_eq_iff h20_ne]
      have hmul : (g ⟨1, by decide⟩ : ℂ) * (t1 - t0) = -((g ⟨2, by decide⟩ : ℂ) * (t2 - t0)) :=
        eq_neg_of_add_eq_zero_left hc_sum
      have hdiv := congr_arg (· / (g ⟨1, by decide⟩ : ℂ)) hmul
      rw [mul_div_cancel_left₀ _ h1c] at hdiv
      rw [hdiv]; ring
    exact hnot_real (by rw [hrat, Complex.star_def, Complex.conj_ofReal])
  have hg2 : g ⟨2, by decide⟩ = 0 := by
    rw [hg1, Complex.ofReal_zero, zero_mul, zero_add] at hc_sum
    exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hc_sum).resolve_right h20_ne)
  rcases j with ⟨k, hk⟩
  fin_cases k
  · exact absurd rfl hk
  · exact hg1
  · exact hg2

/-- The tangential triangle of an oblique triangle `T`. -/
noncomputable def tangentialTriangle {T : Affine.Triangle ℝ Plane}
    (hob : IsObliqueTriangle T) : Affine.Triangle ℝ Plane :=
  ⟨tangentialPoints T, tangentialPoints_affineIndependent hob⟩

@[simp]
theorem tangentialTriangle_points {T : Affine.Triangle ℝ Plane}
    (hob : IsObliqueTriangle T) (i : Fin 3) :
    (tangentialTriangle hob).points i = tangentialPoints T i := by rfl

/-- Each sideline of `tangentialTriangle hob` is tangent to `T.circumsphere` at `T.points i`. -/
theorem tangentialTriangle_sideline_isTangentAt {T : Affine.Triangle ℝ Plane}
    (hob : IsObliqueTriangle T) (i : Fin 3) :
    T.circumsphere.IsTangentAt (T.points i) (sideline (tangentialTriangle hob) i) := by
  set U := tangentialTriangle hob
  set O := T.circumcenter
  set R := T.circumradius
  have hmem_s : T.points i ∈ T.circumsphere := T.mem_circumsphere i
  have hj_orth : U.points (cycJ i) ∈ T.circumsphere.orthRadius (T.points i) := by
    rw [EuclideanGeometry.Sphere.mem_orthRadius_iff_inner_left,
      Affine.Simplex.circumsphere_center, vsub_eq_sub, vsub_eq_sub]
    have hsub : U.points (cycJ i) - T.points i =
        (tangentialPoints T (cycJ i) - O) - (T.points i - O) := by
      simp only [U, tangentialTriangle_points]; abel
    rw [hsub, inner_sub_left, real_inner_comm,
      inner_tangentialPoints_of_ne hob (cycJ_ne_self i).symm,
      inner_vertex_sub_circumcenter_self T i, sub_self]
  have hk_orth : U.points (cycK i) ∈ T.circumsphere.orthRadius (T.points i) := by
    rw [EuclideanGeometry.Sphere.mem_orthRadius_iff_inner_left,
      Affine.Simplex.circumsphere_center, vsub_eq_sub, vsub_eq_sub]
    have hsub : U.points (cycK i) - T.points i =
        (tangentialPoints T (cycK i) - O) - (T.points i - O) := by
      simp only [U, tangentialTriangle_points]; abel
    rw [hsub, inner_sub_left, real_inner_comm,
      inner_tangentialPoints_of_ne hob (cycK_ne_self i).symm,
      inner_vertex_sub_circumcenter_self T i, sub_self]
  have hle : sideline U i ≤ T.circumsphere.orthRadius (T.points i) := by
    rw [sideline_eq_cycJK]
    refine affineSpan_le.mpr ?_
    rintro x (rfl | rfl)
    · exact hj_orth
    · exact hk_orth
  have hmem_line : T.points i ∈ sideline U i := by
    rw [sideline_eq_cycJK, mem_line_iff_det (vertices_ne U (cycJ_ne_cycK i))]
    have hj_eq : ⟪U.points (cycJ i) - T.points i, T.points i - O⟫ = 0 :=
      EuclideanGeometry.Sphere.mem_orthRadius_iff_inner_left.mp hj_orth
    have hk_eq : ⟪U.points (cycK i) - T.points i, T.points i - O⟫ = 0 :=
      EuclideanGeometry.Sphere.mem_orthRadius_iff_inner_left.mp hk_orth
    rw [inner_plane_eq] at hj_eq hk_eq
    set a0 := (U.points (cycJ i) - T.points i) 0
    set a1 := (U.points (cycJ i) - T.points i) 1
    set b0 := (U.points (cycK i) - T.points i) 0
    set b1 := (U.points (cycK i) - T.points i) 1
    set n0 := (T.points i - O) 0
    set n1 := (T.points i - O) 1
    have hdet : a0 * b1 - a1 * b0 = 0 := by
      have hn : n0 ^ 2 + n1 ^ 2 = R ^ 2 := vertex_sub_sq_sum T i
      have hn0 : n0 ≠ 0 ∨ n1 ≠ 0 := by
        by_contra h; push Not at h
        have hR := circumradius_pos T; nlinarith [h.1, h.2]
      rcases hn0 with h0 | h1
      · exact mul_left_cancel₀ h0 (by linear_combination b1 * hj_eq - a1 * hk_eq)
      · exact mul_left_cancel₀ h1 (by linear_combination a0 * hk_eq - b0 * hj_eq)
    have hcalc : (U.points (cycJ i) 1 - U.points (cycK i) 1) *
        (T.points i 0 - U.points (cycJ i) 0) +
        (U.points (cycK i) 0 - U.points (cycJ i) 0) * (T.points i 1 - U.points (cycJ i) 1) =
        a0 * b1 - a1 * b0 := by
      simp only [a0, a1, b0, b1, PiLp.sub_apply]; ring
    rw [hcalc, hdet]
  exact ⟨hmem_s, hmem_line, hle⟩

/-- Each sideline of `tangentialTriangle hob` is tangent to `T.circumsphere`. -/
theorem tangentialTriangle_sideline_isTangent {T : Affine.Triangle ℝ Plane}
    (hob : IsObliqueTriangle T) (i : Fin 3) :
    T.circumsphere.IsTangent (sideline (tangentialTriangle hob) i) :=
  ⟨T.points i, tangentialTriangle_sideline_isTangentAt hob i⟩

private lemma dist_tangentialPoints_circumcenter_formula {T : Affine.Triangle ℝ Plane}
    (hob : IsObliqueTriangle T) (i : Fin 3) :
    let O := T.circumcenter
    let R := T.circumradius
    let H := T.orthocenter
    dist (tangentialPoints T i)
        (O - (2 * R ^ 2 / (R ^ 2 - dist O H ^ 2)) • (H - O)) =
      2 * R ^ 3 / |R ^ 2 - dist O H ^ 2| := by
  intro O R H
  have hR := circumradius_pos T
  have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hdenom_ne : R ^ 2 - dist O H ^ 2 ≠ 0 := by
    intro h0
    have hOH : dist O H = R := by nlinarith [dist_nonneg (x := O) (y := H), hR]
    exact (isObliqueTriangle_iff_not_isRightTriangle T).mp hob
      ((isRightTriangle_iff_dist_orthocenter T).mpr hOH)
  have hdenom_c : ((R : ℂ) ^ 2 - (dist O H : ℂ) ^ 2) ≠ 0 := by
    have : ((R : ℂ) ^ 2 - (dist O H : ℂ) ^ 2) =
        ((R ^ 2 - dist O H ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [this]; exact Complex.ofReal_ne_zero.mpr hdenom_ne
  set z_i := toC (T.points i - O)
  set z_j := toC (T.points (cycJ i) - O)
  set z_k := toC (T.points (cycK i) - O)
  set h := toC (H - O)
  have hzi := toC_circle_mul_star T i
  have hzj := toC_circle_mul_star T (cycJ i)
  have hzk := toC_circle_mul_star T (cycK i)
  have hzi0 : z_i ≠ 0 := toC_circle_ne_zero T i
  have hzj0 : z_j ≠ 0 := toC_circle_ne_zero T (cycJ i)
  have hzk0 : z_k ≠ 0 := toC_circle_ne_zero T (cycK i)
  have hjk0 : z_j + z_k ≠ 0 := toC_chord_sum_ne_zero_of_oblique hob i
  have hsum : z_i + z_j + z_k = h := by
    have hs := toC_sum_vertices_eq_orthocenter T
    fin_cases i <;> dsimp [z_i, z_j, z_k, cycJ, cycK, h] <;> linear_combination hs
  have hnorm_h : h * star h = (dist O H : ℂ) ^ 2 := by
    rw [toC_mul_star, ← dist_eq_norm, dist_comm]
  have hfactor : z_i * z_j * z_k * ((R : ℂ) ^ 2 - (dist O H : ℂ) ^ 2) =
      -(R : ℂ) ^ 2 * (z_i + z_j) * (z_j + z_k) * (z_k + z_i) := by
    rw [← hnorm_h, ← hsum, star_add, star_add]
    have hsi : star z_i = (R : ℂ) ^ 2 / z_i := eq_div_of_mul_eq hzi0 (by rw [mul_comm]; exact hzi)
    have hsj : star z_j = (R : ℂ) ^ 2 / z_j := eq_div_of_mul_eq hzj0 (by rw [mul_comm]; exact hzj)
    have hsk : star z_k = (R : ℂ) ^ 2 / z_k := eq_div_of_mul_eq hzk0 (by rw [mul_comm]; exact hzk)
    rw [hsi, hsj, hsk]
    field_simp [hzi0, hzj0, hzk0]
    ring
  have hdiff_c : toC (tangentialPoints T i -
      (O - (2 * R ^ 2 / (R ^ 2 - dist O H ^ 2)) • (H - O))) =
      -(2 * (R : ℂ) ^ 2 * z_j * z_k) / (z_i * ((R : ℂ) ^ 2 - (dist O H : ℂ) ^ 2)) := by
    have hsub : tangentialPoints T i - (O - (2 * R ^ 2 / (R ^ 2 - dist O H ^ 2)) • (H - O)) =
        (tangentialPoints T i - O) + (2 * R ^ 2 / (R ^ 2 - dist O H ^ 2)) • (H - O) := by abel
    rw [hsub, toC_add, toC_smul, toC_tangentialPoints_sub_circumcenter hob i]
    change 2 * z_j * z_k / (z_j + z_k) +
      ((2 * R ^ 2 / (R ^ 2 - dist O H ^ 2) : ℝ) : ℂ) * h = _
    rw [← hsum]
    push_cast
    rw [eq_div_iff (mul_ne_zero hzi0 hdenom_c)]
    field_simp [hjk0, hdenom_c]
    linear_combination hfactor
  have hnorm_sq : dist (tangentialPoints T i)
      (O - (2 * R ^ 2 / (R ^ 2 - dist O H ^ 2)) • (H - O)) ^ 2 =
      (2 * R ^ 3 / |R ^ 2 - dist O H ^ 2|) ^ 2 := by
    have hmul := toC_mul_star (tangentialPoints T i -
      (O - (2 * R ^ 2 / (R ^ 2 - dist O H ^ 2)) • (H - O)))
    rw [← dist_eq_norm, hdiff_c] at hmul
    simp only [star_div₀, star_neg, star_mul', star_ofNat, star_pow, star_sub, Complex.star_def,
      Complex.conj_ofReal] at hmul
    have hsi : star z_i = (R : ℂ) ^ 2 / z_i := eq_div_of_mul_eq hzi0 (by rw [mul_comm]; exact hzi)
    have hsj : star z_j = (R : ℂ) ^ 2 / z_j := eq_div_of_mul_eq hzj0 (by rw [mul_comm]; exact hzj)
    have hsk : star z_k = (R : ℂ) ^ 2 / z_k := eq_div_of_mul_eq hzk0 (by rw [mul_comm]; exact hzk)
    have hstar_eq : (-(2 * (R : ℂ) ^ 2 * z_j * z_k) / (z_i * ((R : ℂ) ^ 2 - (dist O H : ℂ) ^ 2))) *
        (-(2 * (R : ℂ) ^ 2 * (starRingEnd ℂ) z_j * (starRingEnd ℂ) z_k) /
          ((starRingEnd ℂ) z_i * ((R : ℂ) ^ 2 - (dist O H : ℂ) ^ 2))) =
        ((4 * R ^ 6 / (R ^ 2 - dist O H ^ 2) ^ 2 : ℝ) : ℂ) := by
      change _ * (-(2 * (R : ℂ) ^ 2 * star z_j * star z_k) /
        (star z_i * ((R : ℂ) ^ 2 - (dist O H : ℂ) ^ 2))) = _
      rw [hsi, hsj, hsk]
      push_cast
      field_simp [hzi0, hzj0, hzk0, hR0, hdenom_c]
      ring
    rw [hstar_eq] at hmul
    have hre := congr_arg Complex.re hmul
    simp only [Complex.ofReal_re, ← Complex.ofReal_pow] at hre
    rw [← hre, div_pow, sq_abs]
    ring
  have hrhs_pos : 0 ≤ 2 * R ^ 3 / |R ^ 2 - dist O H ^ 2| := by positivity
  nlinarith [dist_nonneg (x := tangentialPoints T i)
    (y := O - (2 * R ^ 2 / (R ^ 2 - dist O H ^ 2)) • (H - O)), hrhs_pos]

/-- Universal tangential circumcenter formula for every oblique triangle `T`. -/
theorem tangentialTriangle_circumcenter {T : Affine.Triangle ℝ Plane}
    (hob : IsObliqueTriangle T) :
    (tangentialTriangle hob).circumcenter =
      T.circumcenter -
        (2 * T.circumradius ^ 2 / (T.circumradius ^ 2 - dist T.circumcenter T.orthocenter ^ 2)) •
          (T.orthocenter - T.circumcenter) :=
  ((tangentialTriangle hob).eq_circumcenter_of_dist_eq
    (mem_affineSpan_triangle (tangentialTriangle hob) _)
    (fun i ↦ dist_tangentialPoints_circumcenter_formula hob i)).symm

/-- Universal tangential circumradius formula for every oblique triangle `T`. -/
theorem tangentialTriangle_circumradius {T : Affine.Triangle ℝ Plane}
    (hob : IsObliqueTriangle T) :
    (tangentialTriangle hob).circumradius =
      2 * T.circumradius ^ 3 / |T.circumradius ^ 2 - dist T.circumcenter T.orthocenter ^ 2| :=
  ((tangentialTriangle hob).eq_circumradius_of_dist_eq
    (mem_affineSpan_triangle (tangentialTriangle hob) _)
    (fun i ↦ dist_tangentialPoints_circumcenter_formula hob i)).symm

private lemma radius_sq_sub_inner_tangentialPoints {T : Affine.Triangle ℝ Plane}
    (hob : IsObliqueTriangle T) (i : Fin 3) :
    let O := T.circumcenter
    let R := T.circumradius
    let u := T.points (cycJ i) - O
    let v := T.points (cycK i) - O
    R ^ 2 - ⟪tangentialPoints T i - O, T.points i - O⟫ =
      (2 * R ^ 2 / ‖u + v‖ ^ 2) *
        ⟪T.points (cycJ i) - T.points i, T.points (cycK i) - T.points i⟫ := by
  intro O R u v
  have hsum_ne : u + v ≠ 0 := chord_sum_ne_zero_of_oblique hob i
  have hnorm_pos : 0 < ‖u + v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hsum_ne)
  rw [tangentialPoints_sub_circumcenter_smul hob i, real_inner_smul_left]
  set w := T.points i - O
  have hu2 : ⟪u, u⟫ = R ^ 2 := inner_vertex_sub_circumcenter_self T (cycJ i)
  have hv2 : ⟪v, v⟫ = R ^ 2 := inner_vertex_sub_circumcenter_self T (cycK i)
  have hw2 : ⟪w, w⟫ = R ^ 2 := inner_vertex_sub_circumcenter_self T i
  have hnorm_uv : ‖u + v‖ ^ 2 = 2 * R ^ 2 + 2 * ⟪u, v⟫ := by
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      hu2, hv2, real_inner_comm v u]
    ring
  have hsub1 : T.points (cycJ i) - T.points i = u - w := by dsimp [u, w]; abel
  have hsub2 : T.points (cycK i) - T.points i = v - w := by dsimp [v, w]; abel
  have hlhs : ⟪u + v, w⟫ = ⟪u, w⟫ + ⟪v, w⟫ := inner_add_left u v w
  have hrhs : ⟪u - w, v - w⟫ = ⟪u, v⟫ - ⟪u, w⟫ - ⟪v, w⟫ + R ^ 2 := by
    rw [inner_sub_left, inner_sub_right u v w, inner_sub_right w v w, hw2, real_inner_comm w v]
    ring
  change R ^ 2 - 2 * R ^ 2 / ‖u + v‖ ^ 2 * ⟪u + v, w⟫ =
    2 * R ^ 2 / ‖u + v‖ ^ 2 * ⟪T.points (cycJ i) - T.points i, T.points (cycK i) - T.points i⟫
  rw [hsub1, hsub2, hlhs, hrhs]
  field_simp [hnorm_pos.ne']
  rw [hnorm_uv]
  ring

private lemma sideline_eq_faceOpposite_span (U : Affine.Triangle ℝ Plane) (i : Fin 3) :
    sideline U i = affineSpan ℝ (Set.range (U.faceOpposite i).points) := by
  rw [sideline_def, Affine.Simplex.range_faceOpposite_points]

/-- Signed distance from sideline `i` of `tangentialTriangle hob` to `T.circumcenter` equals
`SignType.sign (R^2 - ⟪tangentialPoints T i - O, T.points i - O⟫) * R`. -/
private lemma tangentialTriangle_signedInfDist_circumcenter_eq {T : Affine.Triangle ℝ Plane}
    (hob : IsObliqueTriangle T) (i : Fin 3) :
    (tangentialTriangle hob).signedInfDist i T.circumcenter =
      SignType.sign (T.circumradius ^ 2 -
        ⟪tangentialPoints T i - T.circumcenter, T.points i - T.circumcenter⟫) * T.circumradius := by
  set U := tangentialTriangle hob
  set O := T.circumcenter
  set R := T.circumradius
  have hR := circumradius_pos T
  have htang := tangentialTriangle_sideline_isTangentAt hob i
  set s := affineSpan ℝ (Set.range (U.faceOpposite i).points)
  have hs_eq : sideline U i = s := sideline_eq_faceOpposite_span U i
  rw [hs_eq] at htang
  set q := (U.faceOpposite i).orthogonalProjectionSpan (U.points i)
  have hq_mem : (q : Plane) ∈ s := EuclideanGeometry.orthogonalProjection_mem (U.points i)
  have hq_sub : U.points i -ᵥ (q : Plane) ∈ s.directionᗮ :=
    EuclideanGeometry.vsub_orthogonalProjection_mem_direction_orthogonal s (U.points i)
  have hrad_orth : O -ᵥ T.points i ∈ s.directionᗮ := by
    intro w hw
    have hw_mem : w +ᵥ T.points i ∈ s :=
      AffineSubspace.vadd_mem_of_mem_direction hw htang.mem_space
    have h0 := htang.inner_right_eq_zero_of_mem hw_mem
    rw [vadd_vsub, Affine.Simplex.circumsphere_center] at h0
    rw [real_inner_comm, ← neg_vsub_eq_vsub_rev, inner_neg_left, neg_eq_zero]
    exact h0
  have h_proj_inner : ⟪(q : Plane) -ᵥ T.points i, O -ᵥ T.points i⟫ = 0 := by
    have h0 := htang.inner_left_eq_zero_of_mem hq_mem
    rw [Affine.Simplex.circumsphere_center] at h0
    rw [← neg_vsub_eq_vsub_rev (T.points i) O, inner_neg_right, neg_eq_zero]
    exact h0
  have hinner_uq_O : ⟪U.points i -ᵥ (q : Plane), O -ᵥ T.points i⟫ =
      R ^ 2 - ⟪tangentialPoints T i - O, T.points i - O⟫ := by
    have hsplit : U.points i -ᵥ (q : Plane) =
        (U.points i -ᵥ T.points i) - ((q : Plane) -ᵥ T.points i) := by
      simp [vsub_eq_sub]
    rw [hsplit, inner_sub_left, h_proj_inner, sub_zero]
    have h1 : U.points i -ᵥ T.points i = (tangentialPoints T i - O) - (T.points i - O) := by
      simp [U, vsub_eq_sub]
    have h2 : O -ᵥ T.points i = -(T.points i - O) := by simp [vsub_eq_sub]
    rw [h1, h2, inner_neg_right, inner_sub_left, inner_vertex_sub_circumcenter_self T i]
    ring
  set vq : Plane := U.points i -ᵥ (q : Plane)
  set vr : Plane := O -ᵥ T.points i
  have hcol : vq = ((R ^ 2 - ⟪tangentialPoints T i - O, T.points i - O⟫) / R ^ 2) • vr := by
    set dvec := U.points (cycJ i) -ᵥ U.points (cycK i)
    have hd_mem : dvec ∈ s.direction := by
      have hj : U.points (cycJ i) ∈ s := by
        rw [← hs_eq, sideline_eq_cycJK]; exact left_mem_affineSpan_pair ℝ _ _
      have hk : U.points (cycK i) ∈ s := by
        rw [← hs_eq, sideline_eq_cycJK]; exact right_mem_affineSpan_pair ℝ _ _
      exact AffineSubspace.vsub_mem_direction hj hk
    have hd_ne : dvec ≠ 0 := vsub_ne_zero.mpr (vertices_ne U (cycJ_ne_cycK i))
    have h1 : ⟪vq, dvec⟫ = 0 := by rw [real_inner_comm]; exact hq_sub dvec hd_mem
    have h2 : ⟪vr, dvec⟫ = 0 := by rw [real_inner_comm]; exact hrad_orth dvec hd_mem
    rw [inner_plane_eq] at h1 h2
    have hnormO : vr 0 * vr 0 + vr 1 * vr 1 = R ^ 2 := by
      have : ⟪vr, vr⟫ = R ^ 2 := by
        change ⟪O - T.points i, O - T.points i⟫ = R ^ 2
        rw [show O - T.points i = -(T.points i - O) by abel,
          inner_neg_left, inner_neg_right, neg_neg]
        exact inner_vertex_sub_circumcenter_self T i
      rwa [inner_plane_eq] at this
    have hinner_c : vq 0 * vr 0 + vq 1 * vr 1 =
        R ^ 2 - ⟪tangentialPoints T i - O, T.points i - O⟫ := by
      rw [← inner_plane_eq]; exact hinner_uq_O
    have hdet : vq 0 * vr 1 - vq 1 * vr 0 = 0 := by
      have hd0 : dvec 0 ≠ 0 ∨ dvec 1 ≠ 0 := by
        by_contra h; push Not at h; exact hd_ne (plane_ext h.1 h.2)
      rcases hd0 with h0 | h1'
      · exact mul_left_cancel₀ h0 (by linear_combination vr 1 * h1 - vq 1 * h2)
      · exact mul_left_cancel₀ h1' (by linear_combination vq 0 * h2 - vr 0 * h1)
    apply plane_ext
    · simp only [PiLp.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, eq_div_iff (pow_ne_zero 2 hR.ne')]
      linear_combination -vq 0 * hnormO + vr 0 * hinner_c + vr 1 * hdet
    · simp only [PiLp.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, eq_div_iff (pow_ne_zero 2 hR.ne')]
      linear_combination -vq 1 * hnormO + vr 1 * hinner_c - vr 0 * hdet
  dsimp only [Affine.Simplex.signedInfDist]
  simp only [← Affine.Simplex.range_faceOpposite_points]
  rw [AffineSubspace.signedInfDist_eq_signedDist_of_mem htang.mem_space]
  change signedDist vq (T.points i) O = _
  rw [hcol, signedDist_smul, signedDist_vsub_self,
    show dist (T.points i) O = R from T.dist_circumcenter_eq_circumradius i]
  have hsign : SignType.sign ((R ^ 2 - ⟪tangentialPoints T i - O, T.points i - O⟫) / R ^ 2) =
      SignType.sign (R ^ 2 - ⟪tangentialPoints T i - O, T.points i - O⟫) := by
    rw [div_eq_mul_inv, sign_mul, sign_pos (inv_pos.mpr (sq_pos_of_pos hR)), mul_one]
  rw [hsign]

/-- For every acute triangle `T`, the incircle of `tangentialTriangle ha.isOblique` coincides
with the circumcircle `T.circumsphere`. -/
theorem tangentialTriangle_insphere_of_acute {T : Affine.Triangle ℝ Plane}
    (ha : IsAcuteTriangle T) :
    (tangentialTriangle ha.isOblique).insphere = T.circumsphere := by
  set U := tangentialTriangle ha.isOblique
  have hR := circumradius_pos T
  have hsd : ∀ i : Fin 3, U.signedInfDist i T.circumcenter = T.circumradius := by
    intro i
    rw [tangentialTriangle_signedInfDist_circumcenter_eq ha.isOblique i]
    have hacc : interiorAngle T i < Real.pi / 2 := (isAcuteTriangle_iff T).mp ha i
    have hcos_pos : 0 < Real.cos (interiorAngle T i) :=
      (cos_pos_iff_lt_pi_div_two (interiorAngle_pos T i) (interiorAngle_lt_pi T i)).mpr hacc
    have hprod_pos : 0 < dist (T.points (cycJ i)) (T.points i) *
        dist (T.points (cycK i)) (T.points i) :=
      mul_pos (dist_pos.mpr (vertices_ne T (cycJ_ne_self i)))
        (dist_pos.mpr (vertices_ne T (cycK_ne_self i)))
    rw [cos_interiorAngle_eq_cycJK, div_pos_iff_of_pos_right hprod_pos] at hcos_pos
    have hpos_val : 0 < T.circumradius ^ 2 -
        ⟪tangentialPoints T i - T.circumcenter, T.points i - T.circumcenter⟫ := by
      rw [radius_sq_sub_inner_tangentialPoints ha.isOblique i]
      have hnorm_pos : 0 < ‖(T.points (cycJ i) - T.circumcenter) +
          (T.points (cycK i) - T.circumcenter)‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.mpr (chord_sum_ne_zero_of_oblique ha.isOblique i))
      exact mul_pos (div_pos (by positivity) hnorm_pos) hcos_pos
    rw [sign_pos hpos_val]
    simp
  have hinc : T.circumcenter = U.incenter :=
    (U.exists_forall_signedInfDist_eq_iff_eq_incenter
      (mem_affineSpan_triangle U T.circumcenter)).mp ⟨T.circumradius, hsd⟩
  have hrad : U.inradius = T.circumradius := by
    have h0 := U.signedInfDist_incenter 0
    rw [← hinc, hsd 0] at h0
    exact h0.symm
  ext
  · rw [Affine.Simplex.insphere_center, Affine.Simplex.circumsphere_center, hinc]
  · rw [Affine.Simplex.insphere_radius, Affine.Simplex.circumsphere_radius, hrad]

/-- Converse construction for Corollary `cor:5.18`: for any triangle `U` in `Plane`, its incircle
touchpoints `U.touchpoint ∅ i` form an acute triangle `T` with `T.circumsphere = U.insphere`
and `tangentialTriangle hAc.isOblique = U`. -/
theorem exists_acute_triangle_tangentialTriangle_eq (U : Affine.Triangle ℝ Plane) :
    ∃ (T : Affine.Triangle ℝ Plane) (hAc : IsAcuteTriangle T),
      T.circumsphere = U.insphere ∧ tangentialTriangle hAc.isOblique = U := by
  set S := U.insphere
  set p0 := U.touchpoint ∅ 0
  set p1 := U.touchpoint ∅ 1
  set p2 := U.touchpoint ∅ 2
  have hp0 : p0 ∈ S := U.touchpoint_mem_insphere 0
  have hp1 : p1 ∈ S := U.touchpoint_mem_insphere 1
  have hp2 : p2 ∈ S := U.touchpoint_mem_insphere 2
  have h01 : p0 ≠ p1 := U.touchpoint_empty_injective.ne (by decide)
  have h02 : p0 ≠ p2 := U.touchpoint_empty_injective.ne (by decide)
  have h12 : p1 ≠ p2 := U.touchpoint_empty_injective.ne (by decide)
  let T : Affine.Triangle ℝ Plane :=
    ⟨![p0, p1, p2], affineIndependent_iff_not_collinear_set.mpr
      (circle_three_points_not_collinear (EuclideanGeometry.mem_sphere.mp hp0)
        (EuclideanGeometry.mem_sphere.mp hp1) (EuclideanGeometry.mem_sphere.mp hp2) h01 h02 h12)⟩
  have hT_pts : ∀ i : Fin 3, T.points i = U.touchpoint ∅ i := by
    intro i; fin_cases i <;> rfl
  have hT_sphere : T.circumsphere = S := by
    have hsub : Set.range T.points ⊆ (S : Set Plane) := by
      rintro x ⟨i, rfl⟩; rw [hT_pts i]; exact U.touchpoint_mem_insphere i
    exact (T.circumsphere_unique_dist_eq.2 S ⟨mem_affineSpan_triangle T S.center,
      fun _ hx ↦ hsub hx⟩).symm
  have hO : T.circumcenter = S.center := by
    have := congr_arg EuclideanGeometry.Sphere.center hT_sphere
    simpa [Affine.Simplex.circumsphere_center] using this
  have hR : T.circumradius = S.radius := by
    have := congr_arg EuclideanGeometry.Sphere.radius hT_sphere
    simpa [Affine.Simplex.circumsphere_radius] using this
  have hR_pos : 0 < S.radius := by
    rw [Affine.Simplex.insphere_radius]; exact U.inradius_pos
  have hinner_U : ∀ {i j : Fin 3}, j ≠ i →
      ⟪T.points j - S.center, U.points i - S.center⟫ = S.radius ^ 2 := by
    intro i j hji
    have htang := U.isTangentAt_insphere_touchpoint j
    have hmem : U.points i ∈ affineSpan ℝ (Set.range (U.faceOpposite j).points) := by
      rw [← sideline_eq_faceOpposite_span, sideline_def]
      exact subset_affineSpan ℝ _ ⟨i, hji.symm, rfl⟩
    have h0 := htang.inner_left_eq_zero_of_mem hmem
    rw [← hT_pts j, vsub_eq_sub, vsub_eq_sub] at h0
    have hsplit : U.points i - T.points j = (U.points i - S.center) - (T.points j - S.center) := by
      abel
    rw [hsplit, inner_sub_left] at h0
    change ⟪U.points i - S.center, T.points j - S.center⟫ -
      ⟪T.points j - S.center, T.points j - S.center⟫ = 0 at h0
    rw [real_inner_comm (T.points j - S.center) (U.points i - S.center),
      show ⟪T.points j - S.center, T.points j - S.center⟫ = S.radius ^ 2 by
        rw [← hO, ← hR]; exact inner_vertex_sub_circumcenter_self T j] at h0
    linarith
  have hob : IsObliqueTriangle T := by
    rw [isObliqueTriangle_iff]
    intro i hright
    have hcos : Real.cos (interiorAngle T i) = 0 := by rw [hright, Real.cos_pi_div_two]
    have hprod_pos : 0 < dist (T.points (cycJ i)) (T.points i) *
        dist (T.points (cycK i)) (T.points i) :=
      mul_pos (dist_pos.mpr (vertices_ne T (cycJ_ne_self i)))
        (dist_pos.mpr (vertices_ne T (cycK_ne_self i)))
    rw [cos_interiorAngle_eq_cycJK, div_eq_zero_iff] at hcos
    have hinner0 : ⟪T.points (cycJ i) - T.points i, T.points (cycK i) - T.points i⟫ = 0 :=
      hcos.resolve_right hprod_pos.ne'
    have hsum0 : (T.points (cycJ i) - S.center) + (T.points (cycK i) - S.center) = 0 := by
      set z_i := toC (T.points i - S.center)
      set z_j := toC (T.points (cycJ i) - S.center)
      set z_k := toC (T.points (cycK i) - S.center)
      have hzi : z_i * star z_i = (S.radius : ℂ) ^ 2 := by
        dsimp only [z_i]; rw [← hO, ← hR]; exact toC_circle_mul_star T i
      have hzj : z_j * star z_j = (S.radius : ℂ) ^ 2 := by
        dsimp only [z_j]; rw [← hO, ← hR]; exact toC_circle_mul_star T (cycJ i)
      have hzk : z_k * star z_k = (S.radius : ℂ) ^ 2 := by
        dsimp only [z_k]; rw [← hO, ← hR]; exact toC_circle_mul_star T (cycK i)
      have hzi0 : z_i ≠ 0 := by dsimp only [z_i]; rw [← hO]; exact toC_circle_ne_zero T i
      have hzj0 : z_j ≠ 0 := by dsimp only [z_j]; rw [← hO]; exact toC_circle_ne_zero T (cycJ i)
      have hzk0 : z_k ≠ 0 := by dsimp only [z_k]; rw [← hO]; exact toC_circle_ne_zero T (cycK i)
      have hre0 : ((z_j - z_i) * star (z_k - z_i) + star (z_j - z_i) * (z_k - z_i)) = 0 := by
        have hre : 2 * ⟪T.points (cycJ i) - T.points i, T.points (cycK i) - T.points i⟫ =
            ((z_j - z_i) * star (z_k - z_i) + star (z_j - z_i) * (z_k - z_i)).re := by
          rw [inner_plane_eq]
          have hji_eq : T.points (cycJ i) - T.points i =
              (T.points (cycJ i) - S.center) - (T.points i - S.center) := by abel
          have hki_eq : T.points (cycK i) - T.points i =
              (T.points (cycK i) - S.center) - (T.points i - S.center) := by abel
          rw [hji_eq, hki_eq]
          simp [z_i, z_j, z_k, Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.sub_im,
            toC_re, toC_im]
          ring
        have him : ((z_j - z_i) * star (z_k - z_i) + star (z_j - z_i) * (z_k - z_i)).im = 0 := by
          simp; ring
        apply Complex.ext
        · rw [Complex.zero_re, ← hre, hinner0, mul_zero]
        · rw [Complex.zero_im, him]
      have hsi : star z_i = (S.radius : ℂ) ^ 2 / z_i :=
        eq_div_of_mul_eq hzi0 (by rw [mul_comm]; exact hzi)
      have hsj : star z_j = (S.radius : ℂ) ^ 2 / z_j :=
        eq_div_of_mul_eq hzj0 (by rw [mul_comm]; exact hzj)
      have hsk : star z_k = (S.radius : ℂ) ^ 2 / z_k :=
        eq_div_of_mul_eq hzk0 (by rw [mul_comm]; exact hzk)
      simp only [star_sub] at hre0
      rw [hsi, hsj, hsk] at hre0
      have hfac : (z_j - z_i) * ((S.radius : ℂ) ^ 2 / z_k - (S.radius : ℂ) ^ 2 / z_i) +
          ((S.radius : ℂ) ^ 2 / z_j - (S.radius : ℂ) ^ 2 / z_i) * (z_k - z_i) =
          -(S.radius : ℂ) ^ 2 * (z_j - z_i) * (z_k - z_i) * (z_j + z_k) /
            (z_i * z_j * z_k) := by
        field_simp [hzi0, hzj0, hzk0]; ring
      rw [hfac, div_eq_zero_iff] at hre0
      have hnum0 := hre0.resolve_right (mul_ne_zero (mul_ne_zero hzi0 hzj0) hzk0)
      have hji_ne : z_j - z_i ≠ 0 := sub_ne_zero.mpr (fun h ↦
        vertices_ne T (cycJ_ne_self i) ((sub_left_inj (a := S.center)).mp (toC_inj h)))
      have hki_ne : z_k - z_i ≠ 0 := sub_ne_zero.mpr (fun h ↦
        vertices_ne T (cycK_ne_self i) ((sub_left_inj (a := S.center)).mp (toC_inj h)))
      have hR0 : -(S.radius : ℂ) ^ 2 ≠ 0 :=
        neg_ne_zero.mpr (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hR_pos.ne'))
      have hzsum : z_j + z_k = 0 :=
        (mul_eq_zero.mp hnum0).resolve_left (mul_ne_zero (mul_ne_zero hR0 hji_ne) hki_ne)
      exact toC_inj (by rw [toC_add, toC_zero]; exact hzsum)
    have hadd := congr_arg (fun v : Plane ↦ ⟪v, U.points i - S.center⟫) hsum0
    rw [inner_add_left, inner_zero_left, hinner_U (cycJ_ne_self i),
      hinner_U (cycK_ne_self i)] at hadd
    nlinarith [sq_pos_of_pos hR_pos]
  have hpts_eq : ∀ i : Fin 3, tangentialPoints T i = U.points i := by
    intro i
    have hd := tangential_det_ne_zero_of_oblique hob i
    set u := T.points (cycJ i) - T.circumcenter
    set v := T.points (cycK i) - T.circumcenter
    set w := U.points i - T.circumcenter
    have hu_eq : ⟪u, w⟫ = T.circumradius ^ 2 := by
      dsimp [u, w]; rw [hO, hR]; exact hinner_U (cycJ_ne_self i)
    have hv_eq : ⟪v, w⟫ = T.circumradius ^ 2 := by
      dsimp [v, w]; rw [hO, hR]; exact hinner_U (cycK_ne_self i)
    have hu_t := inner_tangentialPoints_cycJ hob i
    have hv_t := inner_tangentialPoints_cycK hob i
    rw [inner_plane_eq] at hu_eq hv_eq hu_t hv_t
    set t := tangentialPoints T i - T.circumcenter
    have h0 : u 0 * (t 0 - w 0) + u 1 * (t 1 - w 1) = 0 := by linarith
    have h1 : v 0 * (t 0 - w 0) + v 1 * (t 1 - w 1) = 0 := by linarith
    have ht0 : t 0 = w 0 := sub_eq_zero.mp (mul_left_cancel₀ hd (by
      linear_combination v 1 * h0 - u 1 * h1))
    have ht1 : t 1 = w 1 := sub_eq_zero.mp (mul_left_cancel₀ hd (by
      linear_combination u 0 * h1 - v 0 * h0))
    exact (sub_left_inj (a := T.circumcenter)).mp (plane_ext ht0 ht1)
  have htri_eq : tangentialTriangle hob = U := by
    apply Affine.Simplex.ext
    intro i
    exact hpts_eq i
  have hAc : IsAcuteTriangle T := by
    have hTR := circumradius_pos T
    rw [isAcuteTriangle_iff]
    intro i
    by_contra hnot
    have hgt : Real.pi / 2 < interiorAngle T i :=
      lt_of_le_of_ne (not_lt.mp hnot) ((isObliqueTriangle_iff T).mp hob i).symm
    have hcos_neg : Real.cos (interiorAngle T i) < 0 :=
      (cos_neg_iff_pi_div_two_lt (interiorAngle_pos T i) (interiorAngle_lt_pi T i)).mpr hgt
    have hprod_pos : 0 < dist (T.points (cycJ i)) (T.points i) *
        dist (T.points (cycK i)) (T.points i) :=
      mul_pos (dist_pos.mpr (vertices_ne T (cycJ_ne_self i)))
        (dist_pos.mpr (vertices_ne T (cycK_ne_self i)))
    rw [cos_interiorAngle_eq_cycJK, div_lt_iff₀ hprod_pos, zero_mul] at hcos_neg
    have hneg_val : T.circumradius ^ 2 -
        ⟪tangentialPoints T i - T.circumcenter, T.points i - T.circumcenter⟫ < 0 := by
      rw [radius_sq_sub_inner_tangentialPoints hob i]
      have hnorm_pos : 0 < ‖(T.points (cycJ i) - T.circumcenter) +
          (T.points (cycK i) - T.circumcenter)‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.mpr (chord_sum_ne_zero_of_oblique hob i))
      exact mul_neg_of_pos_of_neg (div_pos (by positivity) hnorm_pos) hcos_neg
    have hsd_pos : 0 < U.signedInfDist i U.incenter := by
      rw [U.signedInfDist_incenter i]; exact U.inradius_pos
    have hsd_eq : U.signedInfDist i U.incenter = -T.circumradius := by
      have hinc : U.incenter = T.circumcenter := by
        rw [hO]; exact (Affine.Simplex.insphere_center U).symm
      rw [hinc, ← htri_eq, tangentialTriangle_signedInfDist_circumcenter_eq hob i,
        sign_neg hneg_val]
      simp
    linarith [hTR]
  exact ⟨T, hAc, hT_sphere, htri_eq⟩

end TangentialTriangleAPI

end Papers.arxiv_2603_28822
