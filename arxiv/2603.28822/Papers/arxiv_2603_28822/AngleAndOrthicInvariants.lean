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
public import Papers.arxiv_2603_28822.OrthicFoundations
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Angle-Sum, Cosine-Product, and Orthic Incircle Invariants in Poncelet Families

Formalizes the first part of Section 5.1 of `arXiv:2603.28822v1` directly under standard Lean
axioms on `Affine.Triangle ℝ Plane`, `CentralConic`, and `EuclideanGeometry.Sphere Plane`:

* Center- and focus-coincident Poncelet relations (`semiAxes_of_circumscribed_center`,
  `semiAxes_of_circumscribed_focus`, obliqueness, and orthocenter distance formulas).
* Angle-sum and cosine-product invariants (`\label{thm:5.1}`, `\label{cor:5.1}`--`\label{cor:5.4}`).
* Signed orthic cosine sum.
* Orthic incenter/incircle invariance and orthic inradius formulas.

## Source correspondence

* `main.tex` (`arXiv:2603.28822v1`): Section 5.1 through
  Corollary `cor:5.10` (`lemm:5.1`, `cor:5.5`, `cor:5.6` live in `OrthicFoundations.lean`;
  `cor:5.11` lives in `OrthicPolarInvariants.lean`; `thm:5.4`--`cor:5.17` live in
  `PolarCirclesAndLocus.lean`).
-/

public section

namespace Papers.arxiv_2603_28822

open Matrix EuclideanGeometry InnerProductSpace Complex Real Polynomial
open scoped RealInnerProductSpace

section CenterAndFocusRelations

theorem isInPonceletFamily_self {D : CentralConic} {T : Affine.Triangle ℝ Plane}
    (hT : IsCircumscribed T D) : IsInPonceletFamily T.circumsphere D T :=
  (isInPonceletFamily_iff T.circumsphere D T).mpr ⟨rfl, hT⟩

theorem poncelet_circumcenter_eq {D : CentralConic} {S : EuclideanGeometry.Sphere Plane}
    {T : Affine.Triangle ℝ Plane} (hT : IsInPonceletFamily S D T) :
    T.circumcenter = S.center := by
  simpa [Affine.Simplex.circumsphere_center] using
    congr_arg EuclideanGeometry.Sphere.center ((isInPonceletFamily_iff S D T).mp hT).1

theorem poncelet_circumradius_eq {D : CentralConic} {S : EuclideanGeometry.Sphere Plane}
    {T : Affine.Triangle ℝ Plane} (hT : IsInPonceletFamily S D T) :
    T.circumradius = S.radius := by
  simpa [Affine.Simplex.circumsphere_radius] using
    congr_arg EuclideanGeometry.Sphere.radius ((isInPonceletFamily_iff S D T).mp hT).1

private lemma ce_center_eq {D : CentralConic} {T : Affine.Triangle ℝ Plane}
    (hT : IsCircumscribed T D) (hOD : T.circumcenter = D.center) :
    (T.circumradius ^ 2 - D.linearEccentricity ^ 2) ^ 2 =
      4 * D.conicSign * D.semiMinor ^ 2 * T.circumradius ^ 2 := by
  obtain ⟨F, hF⟩ := D.exists_focus
  have hce := poncelet_chapple_euler_forward (isInPonceletFamily_self hT) hF
  change (T.circumradius ^ 2 - dist T.circumcenter F ^ 2) *
      (T.circumradius ^ 2 - dist T.circumcenter (Equiv.pointReflection D.center F) ^ 2) =
    4 * D.conicSign * D.semiMinor ^ 2 * T.circumradius ^ 2 at hce
  rwa [hOD, dist_comm D.center F, dist_comm D.center (Equiv.pointReflection D.center F),
    D.dist_focus_center hF, D.dist_focus_center (CentralConic.isFocus_pointReflection_center hF),
    ← sq] at hce

/-- A central conic inscribed in a triangle whose circumcenter equals the conic center is an
ellipse. -/
theorem isEllipse_of_circumscribed_center {D : CentralConic} {T : Affine.Triangle ℝ Plane}
    (hT : IsCircumscribed T D) (hOD : T.circumcenter = D.center) : D.IsEllipse := by
  have hce := ce_center_eq hT hOD
  rcases D.isEllipse_or_isHyperbola with he | hh
  · exact he
  · exfalso; rw [CentralConic.conicSign_of_isHyperbola hh] at hce
    have hpos := mul_pos (sq_pos_of_pos D.semiMinor_pos) (sq_pos_of_pos (circumradius_pos T))
    nlinarith [sq_nonneg (T.circumradius ^ 2 - D.linearEccentricity ^ 2)]

/-- Distance between the circumcenter and orthocenter when `T.circumcenter = D.center`. -/
theorem dist_circumcenter_orthocenter_of_center {D : CentralConic} {T : Affine.Triangle ℝ Plane}
    (hT : IsCircumscribed T D) (hOD : T.circumcenter = D.center) :
    dist T.circumcenter T.orthocenter = D.linearEccentricity ^ 2 / T.circumradius := by
  obtain ⟨F, hF⟩ := D.exists_focus
  have hd := poncelet_orthocenter_dist (isInPonceletFamily_self hT) hF
  change dist T.orthocenter (Equiv.pointReflection D.center T.circumcenter) =
      dist T.circumcenter F * dist T.circumcenter (Equiv.pointReflection D.center F) /
        T.circumradius at hd
  rw [hOD, Equiv.pointReflection_self, dist_comm D.center F,
    dist_comm D.center (Equiv.pointReflection D.center F), D.dist_focus_center hF,
    D.dist_focus_center (CentralConic.isFocus_pointReflection_center hF), ← sq,
    dist_comm T.orthocenter D.center] at hd
  rwa [hOD]

/-- Any triangle circumscribed about a central conic centered at its circumcenter is oblique. -/
theorem isOblique_of_circumscribed_center {D : CentralConic} {T : Affine.Triangle ℝ Plane}
    (hT : IsCircumscribed T D) (hOD : T.circumcenter = D.center) : IsObliqueTriangle T := by
  have hce := ce_center_eq hT hOD; have hR := circumradius_pos T; have hb := D.semiMinor_pos
  rw [CentralConic.conicSign_of_isEllipse (isEllipse_of_circumscribed_center hT hOD)] at hce
  rw [isObliqueTriangle_iff_not_isRightTriangle, isRightTriangle_iff_dist_orthocenter,
    dist_circumcenter_orthocenter_of_center hT hOD]
  intro hEq
  have h0 : T.circumradius ^ 2 - D.linearEccentricity ^ 2 = 0 := by
    field_simp [hR.ne'] at hEq; linarith
  rw [h0, zero_pow (by norm_num)] at hce; nlinarith [sq_pos_of_pos hb, sq_pos_of_pos hR]

/-- Semi-axes and acute/obtuse characterization when `T.circumcenter = D.center`. -/
theorem semiAxes_of_circumscribed_center {D : CentralConic} {T : Affine.Triangle ℝ Plane}
    (hT : IsCircumscribed T D) (hOD : T.circumcenter = D.center) :
    D.semiMajor = (T.circumradius ^ 2 + D.linearEccentricity ^ 2) / (2 * T.circumradius) ∧
    D.semiMinor = |T.circumradius ^ 2 - D.linearEccentricity ^ 2| / (2 * T.circumradius) ∧
    (IsAcuteTriangle T ↔ D.linearEccentricity < T.circumradius) ∧
    (IsObtuseTriangle T ↔ T.circumradius < D.linearEccentricity) := by
  have he := isEllipse_of_circumscribed_center hT hOD
  have hce := ce_center_eq hT hOD; have hR := circumradius_pos T
  have hc_nn := D.linearEccentricity_nonneg
  have hβ : D.beta = (T.circumradius ^ 2 - D.linearEccentricity ^ 2) ^ 2 /
      (4 * T.circumradius ^ 2) := by
    rw [← D.conicSign_mul_semiMinor_sq]; field_simp [hR.ne']; linarith
  have hα : D.alpha = (T.circumradius ^ 2 + D.linearEccentricity ^ 2) ^ 2 /
      (4 * T.circumradius ^ 2) := by
    rw [D.alpha_eq_beta_add_linearEccentricity_sq, hβ]; field_simp [hR.ne']; ring
  have ha : D.semiMajor = (T.circumradius ^ 2 + D.linearEccentricity ^ 2) /
      (2 * T.circumradius) := by
    rw [D.semiMajor_def, hα, show (T.circumradius ^ 2 + D.linearEccentricity ^ 2) ^ 2 /
      (4 * T.circumradius ^ 2) = ((T.circumradius ^ 2 + D.linearEccentricity ^ 2) /
      (2 * T.circumradius)) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hb : D.semiMinor = |T.circumradius ^ 2 - D.linearEccentricity ^ 2| /
      (2 * T.circumradius) := by
    rw [D.semiMinor_def, abs_of_pos ((D.isEllipse_iff).mp he), hβ,
      show (T.circumradius ^ 2 - D.linearEccentricity ^ 2) ^ 2 / (4 * T.circumradius ^ 2) =
        (|T.circumradius ^ 2 - D.linearEccentricity ^ 2| / (2 * T.circumradius)) ^ 2 by
        rw [div_pow, sq_abs]; ring, Real.sqrt_sq (by positivity)]
  have hd := dist_circumcenter_orthocenter_of_center hT hOD
  refine ⟨ha, hb, ?_, ?_⟩
  · rw [isAcuteTriangle_iff_dist_orthocenter, hd, div_lt_iff₀ hR]
    constructor <;> intro h <;> nlinarith
  · rw [isObtuseTriangle_iff_dist_orthocenter, hd, lt_div_iff₀ hR]
    constructor <;> intro h <;> nlinarith

/-- Orthocenter distance from the circumcenter equals `2 * c` when `D.IsFocus T.circumcenter`.
-/
theorem dist_circumcenter_orthocenter_of_focus {D : CentralConic} {T : Affine.Triangle ℝ Plane}
    (hT : IsCircumscribed T D) (hOF : D.IsFocus T.circumcenter) :
    dist T.circumcenter T.orthocenter = 2 * D.linearEccentricity := by
  have heq := poncelet_orthocenter_eq_other_focus (isInPonceletFamily_self hT) hOF rfl
  change T.orthocenter = Equiv.pointReflection D.center T.circumcenter at heq
  rw [heq, Equiv.pointReflection_apply, vsub_eq_sub, vadd_eq_add, dist_eq_norm]
  have hsub : T.circumcenter - (D.center - T.circumcenter + D.center) =
      (2 : ℝ) • (T.circumcenter - D.center) := by
    ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), ← dist_eq_norm,
    D.dist_focus_center hOF]

private lemma ce_focus_eq {D : CentralConic} {T : Affine.Triangle ℝ Plane}
    (hT : IsCircumscribed T D) (hOF : D.IsFocus T.circumcenter) :
    T.circumradius ^ 2 * (T.circumradius ^ 2 - (2 * D.linearEccentricity) ^ 2) =
      4 * D.conicSign * D.semiMinor ^ 2 * T.circumradius ^ 2 := by
  have hce := poncelet_chapple_euler_forward (isInPonceletFamily_self hT) hOF
  have heq := poncelet_orthocenter_eq_other_focus (isInPonceletFamily_self hT) hOF rfl
  change (T.circumradius ^ 2 - dist T.circumcenter T.circumcenter ^ 2) *
      (T.circumradius ^ 2 - dist T.circumcenter
        (Equiv.pointReflection D.center T.circumcenter) ^ 2) =
    4 * D.conicSign * D.semiMinor ^ 2 * T.circumradius ^ 2 at hce
  change T.orthocenter = Equiv.pointReflection D.center T.circumcenter at heq
  rwa [dist_self, zero_pow (by norm_num), sub_zero, ← heq,
    dist_circumcenter_orthocenter_of_focus hT hOF] at hce

/-- Any triangle circumscribed about a central conic with a focus at its circumcenter is oblique.
-/
theorem isOblique_of_circumscribed_focus {D : CentralConic} {T : Affine.Triangle ℝ Plane}
    (hT : IsCircumscribed T D) (hOF : D.IsFocus T.circumcenter) : IsObliqueTriangle T := by
  have hce := ce_focus_eq hT hOF; have hR := circumradius_pos T; have hb := D.semiMinor_pos
  rw [isObliqueTriangle_iff_not_isRightTriangle, isRightTriangle_iff_dist_orthocenter,
    dist_circumcenter_orthocenter_of_focus hT hOF]
  intro eq; rw [eq, sub_self, mul_zero] at hce
  rcases D.isEllipse_or_isHyperbola with he | hh <;>
    [rw [CentralConic.conicSign_of_isEllipse he] at hce;
     rw [CentralConic.conicSign_of_isHyperbola hh] at hce] <;>
    nlinarith [sq_pos_of_pos hb, sq_pos_of_pos hR]

/-- Semi-axes and acute/obtuse characterization when `D.IsFocus T.circumcenter`. -/
theorem semiAxes_of_circumscribed_focus {D : CentralConic} {T : Affine.Triangle ℝ Plane}
    (hT : IsCircumscribed T D) (hOF : D.IsFocus T.circumcenter) :
    T.circumradius = 2 * D.semiMajor ∧
    D.conicSign * D.semiMinor ^ 2 = D.semiMajor ^ 2 - D.linearEccentricity ^ 2 ∧
    (IsAcuteTriangle T ↔ D.IsEllipse) ∧
    (IsObtuseTriangle T ↔ D.IsHyperbola) := by
  have hce := ce_focus_eq hT hOF; have hR := circumradius_pos T
  have hβ : D.beta = T.circumradius ^ 2 / 4 - D.linearEccentricity ^ 2 := by
    have hmul : T.circumradius ^ 2 * (4 * D.beta) =
        T.circumradius ^ 2 * (T.circumradius ^ 2 - (2 * D.linearEccentricity) ^ 2) := by
      rw [← D.conicSign_mul_semiMinor_sq]; linarith
    linarith [mul_left_cancel₀ (pow_ne_zero 2 hR.ne') hmul]
  have hα : D.alpha = T.circumradius ^ 2 / 4 := by
    rw [D.alpha_eq_beta_add_linearEccentricity_sq, hβ]; ring
  have ha : T.circumradius = 2 * D.semiMajor := by
    rw [D.semiMajor_def, hα, show T.circumradius ^ 2 / 4 = (T.circumradius / 2) ^ 2 by ring,
      Real.sqrt_sq (by linarith)]; ring
  have hb : D.conicSign * D.semiMinor ^ 2 = D.semiMajor ^ 2 - D.linearEccentricity ^ 2 := by
    rw [D.conicSign_mul_semiMinor_sq, D.semiMajor_sq, hα, hβ]
  have hd := dist_circumcenter_orthocenter_of_focus hT hOF
  refine ⟨ha, hb, ?_, ?_⟩
  · rw [isAcuteTriangle_iff_dist_orthocenter, hd, D.isEllipse_iff, hβ]
    constructor <;> intro h <;> nlinarith [D.linearEccentricity_nonneg]
  · rw [isObtuseTriangle_iff_dist_orthocenter, hd, D.isHyperbola_iff, hβ]
    constructor <;> intro h <;> nlinarith [D.linearEccentricity_nonneg]

end CenterAndFocusRelations

section PonceletContinuity

theorem complex_normSq_eq_mul_star (z : ℂ) : (Complex.normSq z : ℂ) = z * star z :=
  (Complex.mul_conj z).symm

theorem star_inv_of_unit {z : ℂ} (hz : z * star z = 1) : star z = 1 / z :=
  eq_div_of_mul_eq (fun h0 ↦ by simp [h0] at hz) (by rw [mul_comm, hz])

theorem finite_two_circles_inter {O₁ O₂ : Plane} (hne : O₁ ≠ O₂)
    (R₁ : Finset ℝ) (r₂ : ℝ) : {h : Plane | dist h O₁ ∈ R₁ ∧ dist h O₂ = r₂}.Finite := by
  let d := toC (O₂ - O₁)
  have hd : d ≠ 0 := fun h ↦ hne.symm (sub_eq_zero.mp (toC_inj (h.trans toC_zero.symm)))
  have hinj : Function.Injective (fun h : Plane ↦ toC (h - O₁)) :=
    fun _ _ h ↦ sub_left_inj.mp (toC_inj h)
  have hsub (r₁ : ℝ) : {h : Plane | dist h O₁ = r₁ ∧ dist h O₂ = r₂}.Finite := by
    let P : Polynomial ℂ := C (star d) * X ^ 2 -
      C ((r₁ ^ 2 + Complex.normSq d - r₂ ^ 2 : ℝ) : ℂ) * X + C (d * (r₁ : ℂ) ^ 2)
    have hP : P ≠ 0 := fun h0 ↦ by
      have h1 := congr_arg (eval 1) h0; have hm1 := congr_arg (eval (-1)) h0
      have h0' := congr_arg (eval 0) h0
      simp only [P, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_zero] at h1 hm1 h0'
      exact star_ne_zero.mpr hd ((mul_eq_zero.mp (show 2 * star d = 0 by
        linear_combination h1 + hm1 - 2 * h0')).resolve_left (by norm_num))
    refine ((Polynomial.finite_setOfPred_isRoot hP).preimage hinj.injOn).subset ?_
    rintro h ⟨hr1, hr2⟩; let z := toC (h - O₁)
    have hz1 : z * star z = (r₁ : ℂ) ^ 2 := by rw [toC_mul_star, ← dist_eq_norm, hr1]
    have hz2 : (z - d) * (star z - star d) = (r₂ : ℂ) ^ 2 := by
      have hs : z - d = toC (h - O₂) := by dsimp [z, d]; rw [← toC_sub]; congr 1; abel
      rw [hs, show star z - star d = star (toC (h - O₂)) by rw [← star_sub, hs],
        toC_mul_star, ← dist_eq_norm, hr2]
    have hsub_eq : d * star z + star d * z = (r₁ : ℂ) ^ 2 + d * star d - (r₂ : ℂ) ^ 2 := by
      linear_combination hz1 - hz2
    rw [Set.mem_preimage, Set.mem_ofPred_eq, Polynomial.IsRoot.def]
    simp only [P, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X]
    change star d * z ^ 2 - ((r₁ ^ 2 + Complex.normSq d - r₂ ^ 2 : ℝ) : ℂ) * z +
      d * (r₁ : ℂ) ^ 2 = 0
    push_cast; rw [complex_normSq_eq_mul_star d]; linear_combination z * hsub_eq - d * hz1
  exact (R₁.finite_toSet.biUnion fun r₁ _ ↦ hsub r₁).subset fun _ ⟨h1, h2⟩ ↦
    Set.mem_biUnion (Finset.mem_coe.mpr h1) ⟨rfl, h2⟩

theorem poncelet_orthocenter_complex_formula {D : CentralConic} {F : Plane}
    (hF : D.IsFocus F) {S : EuclideanGeometry.Sphere Plane} {T : Affine.Triangle ℝ Plane}
    (hT : IsInPonceletFamily S D T) :
    let O := S.center; let R := S.radius
    let u := toC (T.points 0 - O); let m := toC (D.center - O); let f₀ := toC (F - D.center)
    ponceletA R m f₀ u ≠ 0 ∧
      toC (T.orthocenter - O) = u - ponceletB D.beta R m f₀ u / ponceletA R m f₀ u := by
  intro O R u m f₀
  have hT_eq := (isInPonceletFamily_iff S D T).mp hT
  have hR : 0 < R := by change 0 < S.radius; rw [← hT_eq.1]; exact circumradius_pos T
  have hsub := (isCircumscribed_iff T D).mp hT_eq.2
  have dist_pt (i : Fin 3) : dist (T.points i) O = R := by
    have hm := T.mem_circumsphere i; rwa [hT_eq.1, EuclideanGeometry.mem_sphere] at hm
  have hu : u * star u = (R : ℂ) ^ 2 := by rw [toC_mul_star, ← dist_eq_norm, dist_pt 0]
  have hup : u ≠ m + f₀ := fun h ↦ focus_not_mem_of_isTangent hF (hsub 2) <| by
    rw [sideline_two]
    have hc : toC (T.points 0 - O) = toC (F - O) := by
      rw [show F - O = (D.center - O) + (F - D.center) by abel, toC_add (D.center - O)]; exact h
    exact sub_left_inj.mp (toC_inj hc) ▸ left_mem_affineSpan_pair _ _ _
  have hum : u ≠ m - f₀ := fun h ↦
    focus_not_mem_of_isTangent (CentralConic.isFocus_pointReflection_center hF) (hsub 2) <| by
      rw [sideline_two]
      have he : Equiv.pointReflection D.center F - O = (D.center - O) - (F - D.center) := by
        rw [Equiv.pointReflection_apply, vsub_eq_sub, vadd_eq_add]; abel
      have hc : toC (T.points 0 - O) = toC (Equiv.pointReflection D.center F - O) := by
        rw [he, toC_sub (D.center - O)]; exact h
      exact sub_left_inj.mp (toC_inj hc) ▸ left_mem_affineSpan_pair _ _ _
  have hA : ponceletA R m f₀ u ≠ 0 := ponceletA_ne_zero_of_ne_focus hR hu hup hum
  let w₁ := toC (T.points 1 - O); let w₂ := toC (T.points 2 - O)
  have hw12 : w₁ ≠ w₂ := fun e ↦ vertices_ne T (by decide) (sub_left_inj.mp (toC_inj e))
  have hQ1 := ((isTangent_line_iff_ponceletQ hF hR (dist_pt 0) (dist_pt 1)
    (vertices_ne T (by decide))).mp (by simpa [sideline_two] using hsub 2)).1
  have hQ2 := ((isTangent_line_iff_ponceletQ hF hR (dist_pt 2) (dist_pt 0)
    (vertices_ne T (by decide)).symm).mp (by simpa [sideline_one] using hsub 1)).1
  rw [ponceletQ_symm] at hQ2; rw [ponceletQ_eq_quadratic] at hQ1 hQ2
  have hsum : ponceletA R m f₀ u * (w₁ + w₂) + ponceletB D.beta R m f₀ u = 0 :=
    (mul_eq_zero.mp (show ponceletA R m f₀ u * (w₁ - w₂) *
      (ponceletA R m f₀ u * (w₁ + w₂) + ponceletB D.beta R m f₀ u) = 0 by
      linear_combination ponceletA R m f₀ u * (hQ1 - hQ2))).resolve_left
      (mul_ne_zero hA (sub_ne_zero.mpr hw12))
  have hH_sum : toC (T.orthocenter - O) = u + w₁ + w₂ := by
    have hs := orthocenter_sub_circumcenter_eq T; rw [poncelet_circumcenter_eq hT] at hs
    rw [hs, toC_add, toC_add]
  have hw_eq : w₁ + w₂ = -ponceletB D.beta R m f₀ u / ponceletA R m f₀ u := by
    field_simp [hA]; linear_combination hsum
  exact ⟨hA, by rw [hH_sum, add_assoc, hw_eq, sub_eq_add_neg, neg_div]⟩

/-- Cubic polynomial `(X - h) * A(X) - B(X)` whose roots are the complex vertex offsets of
Poncelet triangles having orthocenter offset `h`. -/
noncomputable def orthRootPoly (β R : ℝ) (m f₀ h : ℂ) : Polynomial ℂ :=
  (X - C h) * ((C (-(R : ℂ) ^ 2) + C (star f₀ + star m) * X) *
      (C ((R : ℂ) ^ 2) + C (star f₀ - star m) * X)) -
    C (2 * (R : ℂ) ^ 2) * (C ((R : ℂ) ^ 2 * m) + C (star m) * X ^ 2 +
      C (-(R : ℂ) ^ 2 + 2 * (β : ℂ) + f₀ * star f₀ - m * star m) * X)

theorem orthRootPoly_def (β R : ℝ) (m f₀ h : ℂ) :
    orthRootPoly β R m f₀ h =
      (X - C h) * ((C (-(R : ℂ) ^ 2) + C (star f₀ + star m) * X) *
          (C ((R : ℂ) ^ 2) + C (star f₀ - star m) * X)) -
        C (2 * (R : ℂ) ^ 2) * (C ((R : ℂ) ^ 2 * m) + C (star m) * X ^ 2 +
          C (-(R : ℂ) ^ 2 + 2 * (β : ℂ) + f₀ * star f₀ - m * star m) * X) := by rfl

theorem orthRootPoly_eval (β R : ℝ) (m f₀ h u : ℂ) :
    (orthRootPoly β R m f₀ h).eval u =
      (u - h) * ponceletA R m f₀ u - ponceletB β R m f₀ u := by
  simp only [orthRootPoly, eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X]
  rw [ponceletA_def, ponceletB_def]; ring

theorem orthRootPoly_ne_zero {D : CentralConic} {F : Plane} (hF : D.IsFocus F)
    {O : Plane} (hOF : ¬ D.IsFocus O) (R : ℝ) (h : ℂ) :
    orthRootPoly D.beta R (toC (D.center - O)) (toC (F - D.center)) h ≠ 0 := by
  let m := toC (D.center - O); let f₀ := toC (F - D.center)
  change orthRootPoly D.beta R m f₀ h ≠ 0; intro h0
  have h1 := congr_arg (eval 1) h0; have hm1 := congr_arg (eval (-1)) h0
  have h2 := congr_arg (eval 2) h0; have hm2 := congr_arg (eval (-2)) h0
  rw [orthRootPoly_eval, ponceletA_def, ponceletB_def, eval_zero] at h1 hm1 h2 hm2
  have hfac : (star f₀ - star m) * (star f₀ + star m) = 0 := by
    have hlead : 12 * (star f₀ ^ 2 - star m ^ 2) = 0 := by
      linear_combination (h2 - hm2) - 2 * (h1 - hm1)
    linear_combination (mul_eq_zero.mp hlead).resolve_left (by norm_num)
  rcases mul_eq_zero.mp hfac with hm_eq | hm_eq
  · have hsub := toC_inj (star_injective (sub_eq_zero.mp hm_eq))
    have hO_eq : O = Equiv.pointReflection D.center F := by
      rw [Equiv.pointReflection_apply, vsub_eq_sub, vadd_eq_add]
      exact plane_ext
        (by have := congr_arg (fun p : Plane ↦ p 0) hsub; simp at this ⊢; linarith)
        (by have := congr_arg (fun p : Plane ↦ p 1) hsub; simp at this ⊢; linarith)
    exact hOF (hO_eq ▸ CentralConic.isFocus_pointReflection_center hF)
  · have hfm : f₀ = -m := star_injective (by rw [star_neg]; exact eq_neg_of_add_eq_zero_left hm_eq)
    have hsub := toC_inj (by rw [toC_neg]; exact hfm : toC (F - D.center) = toC (-(D.center - O)))
    exact hOF ((plane_ext
      (by have := congr_arg (fun p : Plane ↦ p 0) hsub; simp at this ⊢; linarith)
      (by have := congr_arg (fun p : Plane ↦ p 1) hsub; simp at this ⊢; linarith) : O = F) ▸ hF)

theorem exists_poncelet_near_avoiding_orthocenters {D : CentralConic}
    {S : EuclideanGeometry.Sphere Plane} {T₀ : Affine.Triangle ℝ Plane}
    (hT₀ : IsInPonceletFamily S D T₀) (hOF : ¬ D.IsFocus S.center)
    (H_bad : Finset Plane) {P : ℝ → Prop} (hP_open : IsOpen {r : ℝ | P r})
    (hP₀ : P (dist S.center T₀.orthocenter)) :
    ∃ T : Affine.Triangle ℝ Plane,
      IsInPonceletFamily S D T ∧ P (dist S.center T.orthocenter) ∧ T.orthocenter ∉ H_bad := by
  classical
  obtain ⟨F, hF⟩ := D.exists_focus
  let O := S.center; let R := S.radius; let p₀ := T₀.points 0
  have hR : 0 < R := by
    change 0 < S.radius; rw [← poncelet_circumradius_eq hT₀]; exact circumradius_pos T₀
  have hp₀S : p₀ ∈ S := by
    have hm := T₀.mem_circumsphere 0; rwa [((isInPonceletFamily_iff S D T₀).mp hT₀).1] at hm
  have hp₀E : p₀ ∈ D.exteriorRegion := (poncelet_triangle_vertex_properties hT₀ 0).1
  let v := p₀ - O; let vp := pt (-(p₀ 1 - O 1)) (p₀ 0 - O 0)
  let q : ℝ → Plane := fun θ ↦ O + Real.cos θ • v + Real.sin θ • vp
  have hcont : Continuous q := (continuous_const.add
    (Real.continuous_cos.smul continuous_const)).add (Real.continuous_sin.smul continuous_const)
  have hq0 : q 0 = p₀ := by dsimp [q, v]; simp
  have hzc (θ : ℝ) : toC (q θ - O) = ⟨Real.cos θ, Real.sin θ⟩ * toC v := by
    rw [show q θ - O = Real.cos θ • v + Real.sin θ • vp by dsimp [q]; abel, toC_add, toC_smul,
      toC_smul]
    apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, toC_re, toC_im, v, vp,
      pt_apply_zero, pt_apply_one, PiLp.sub_apply, zero_mul, sub_zero, add_zero]; ring
  have hdist (θ : ℝ) : dist (q θ) O = R := by
    have hp := EuclideanGeometry.mem_sphere.mp hp₀S
    have hsq : dist (q θ) O ^ 2 = R ^ 2 := by
      rw [dist_eq_norm, ← normSq_toC, hzc θ, map_mul, Complex.normSq_apply, ← sq, ← sq,
        Real.cos_sq_add_sin_sq, one_mul, normSq_toC]
      dsimp [v]; rw [← dist_eq_norm, hp]
    nlinarith [dist_nonneg (x := q θ) (y := O), hR]
  have hinjOn : Set.InjOn q (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) := fun θ₁ h1 θ₂ h2 hqt ↦ by
    have hz_ne : toC v ≠ 0 := fun h0 ↦ by
      have hp := EuclideanGeometry.mem_sphere.mp hp₀S
      rw [sub_eq_zero.mp (toC_inj (h0.trans toC_zero.symm)), dist_self] at hp; linarith
    have heq0 : toC (q θ₁ - O) = toC (q θ₂ - O) := by rw [hqt]
    rw [hzc θ₁, hzc θ₂] at heq0
    have hsin : Real.sin θ₁ = Real.sin θ₂ := congr_arg Complex.im (mul_right_cancel₀ hz_ne heq0)
    exact Real.strictMonoOn_sin.injOn (Set.Ioo_subset_Icc_self h1) (Set.Ioo_subset_Icc_self h2) hsin
  let m := toC (D.center - O); let f₀ := toC (F - D.center)
  let uOf : Plane → ℂ := fun p ↦ toC (p - O)
  have huOf_cont : Continuous (fun θ : ℝ ↦ uOf (q θ)) := by
    have hsub : Continuous (fun θ : ℝ ↦ q θ - O) := hcont.sub continuous_const
    rw [show (fun θ ↦ uOf (q θ)) = fun θ ↦ ((q θ - O) 0 : ℂ) + Complex.I * ((q θ - O) 1 : ℂ) from
      funext fun θ ↦ by apply Complex.ext <;> simp [uOf]]
    exact (Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).comp hsub)).add
      (continuous_const.mul (Complex.continuous_ofReal.comp
        ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).comp hsub)))
  let orthC : ℂ → ℂ := fun u ↦ u - ponceletB D.beta R m f₀ u / ponceletA R m f₀ u
  obtain ⟨hA₀, hH₀_c⟩ := poncelet_orthocenter_complex_formula hF hT₀
  have horth_cont : ContinuousAt (fun θ : ℝ ↦ ‖orthC (uOf (q θ))‖) 0 := by
    have hA_cont : Continuous (fun u ↦ ponceletA R m f₀ u) := by
      rw [show (fun u ↦ ponceletA R m f₀ u) = fun u ↦ (-(R : ℂ) ^ 2 + (star f₀ + star m) * u) *
          ((R : ℂ) ^ 2 + (star f₀ - star m) * u) from funext (ponceletA_def R m f₀)]; fun_prop
    have hB_cont : Continuous (fun u ↦ ponceletB D.beta R m f₀ u) := by
      rw [show (fun u ↦ ponceletB D.beta R m f₀ u) = fun u ↦ 2 * (R : ℂ) ^ 2 *
          ((R : ℂ) ^ 2 * m + star m * u ^ 2 +
            u * (-(R : ℂ) ^ 2 + 2 * (D.beta : ℂ) + f₀ * star f₀ - m * star m)) from
        funext (ponceletB_def D.beta R m f₀)]; fun_prop
    refine (huOf_cont.continuousAt.sub (ContinuousAt.div (hB_cont.continuousAt.comp
      huOf_cont.continuousAt) (hA_cont.continuousAt.comp huOf_cont.continuousAt) ?_)).norm
    dsimp only [Function.comp_def, uOf]; rw [hq0]; exact hA₀
  have norm_uOf (p : Plane) : ‖uOf p‖ = dist O p := by
    have hsq : ‖uOf p‖ ^ 2 = dist O p ^ 2 := by
      dsimp only [uOf]; rw [← Complex.normSq_eq_norm_sq, normSq_toC, dist_comm, dist_eq_norm]
    nlinarith [norm_nonneg (uOf p), dist_nonneg (x := O) (y := p)]
  have hg0 : ‖orthC (uOf (q 0))‖ = dist S.center T₀.orthocenter := by
    dsimp only [orthC, uOf]; rw [hq0, ← hH₀_c]; exact norm_uOf T₀.orthocenter
  have hev_P : ∀ᶠ θ in nhds (0 : ℝ), P (‖orthC (uOf (q θ))‖) :=
    horth_cont.eventually (hP_open.mem_nhds (show P (‖orthC (uOf (q 0))‖) from hg0.symm ▸ hP₀))
  let φ : Plane → ℝ := fun p ↦ D.beta * (quadEval2 D.quadForm (WithLp.ofLp (p - D.center)) - 1)
  have hφ_cont : Continuous φ := by
    have h0 : Continuous fun p : Plane ↦ p 0 - D.center 0 :=
      (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).comp (Continuous.sub continuous_id continuous_const)
    have h1 : Continuous fun p : Plane ↦ p 1 - D.center 1 :=
      (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).comp (Continuous.sub continuous_id continuous_const)
    rw [show φ = fun p ↦ D.beta * ((p 0 - D.center 0) * (D.quadForm 0 0 * (p 0 - D.center 0) +
        D.quadForm 0 1 * (p 1 - D.center 1)) + (p 1 - D.center 1) *
        (D.quadForm 1 0 * (p 0 - D.center 0) + D.quadForm 1 1 * (p 1 - D.center 1)) - 1) by
      ext p; dsimp [φ]; rw [quadEval2_apply]; rfl]; fun_prop
  have hev_E : ∀ᶠ θ in nhds (0 : ℝ), 0 < φ (q θ) :=
    (hφ_cont.comp hcont).continuousAt.eventually (isOpen_Ioi.mem_nhds
      (by dsimp only [Function.comp_def]; rw [hq0]
          exact (CentralConic.mem_exteriorRegion_iff D p₀).mp hp₀E))
  obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.mp (hev_P.and hev_E)
  have hce : ponceletCE D.beta R m f₀ = 0 :=
    (ponceletCE_eq_zero_iff D hF S.center S.radius).mpr (poncelet_chapple_euler_forward hT₀ hF)
  let Bad : Set Plane := ponceletExceptionSet D F S ∪
    ⋃ h ∈ (H_bad : Set Plane), {p : Plane | (orthRootPoly D.beta R m f₀ (uOf h)).IsRoot (uOf p)}
  have hBad_fin : Bad.Finite :=
    (ponceletExceptionSet_finite hF hR hce).union (H_bad.finite_toSet.biUnion fun h _ ↦
      (Polynomial.finite_setOfPred_isRoot (orthRootPoly_ne_zero hF hOF R (uOf h))).preimage
        fun _ _ _ _ e ↦ sub_left_inj.mp (toC_inj e))
  let δ' := min δ (Real.pi / 2)
  have hδ'_pos : 0 < δ' := lt_min hδpos (half_pos Real.pi_pos)
  have hinj' : Set.InjOn q (Set.Ioo (-δ') δ') :=
    hinjOn.mono (Set.Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _))
  obtain ⟨p, ⟨θ, hθ, rfl⟩, hpBad⟩ :=
    (((Set.Ioo_infinite (by linarith)).image hinj').sdiff hBad_fin).nonempty
  have hdθ : dist θ 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hθ.1,
      lt_of_lt_of_le hθ.2 (min_le_left _ _)⟩
  obtain ⟨T, hT, hT0⟩ := poncelet_vertex_completion hF hR hce
    (EuclideanGeometry.mem_sphere.mpr (hdist θ))
    ((CentralConic.mem_exteriorRegion_iff D (q θ)).mpr (hδ hdθ).2) (fun h ↦ hpBad (Or.inl h))
  obtain ⟨hAt, hHT_c⟩ := poncelet_orthocenter_complex_formula hF hT
  have hHT_norm : dist S.center T.orthocenter = ‖orthC (uOf (q θ))‖ := by
    rw [← norm_uOf T.orthocenter]; change ‖toC (T.orthocenter - S.center)‖ = _; rw [hHT_c, hT0]
  refine ⟨T, hT, hHT_norm.symm ▸ (hδ hdθ).1, fun hmem ↦ hpBad (Or.inr (Set.mem_biUnion hmem ?_))⟩
  change (orthRootPoly D.beta R m f₀ (uOf T.orthocenter)).eval (uOf (q θ)) = 0
  rw [orthRootPoly_eval]; change (uOf (q θ) - toC (T.orthocenter - S.center)) *
    ponceletA R m f₀ (uOf (q θ)) - ponceletB D.beta R m f₀ (uOf (q θ)) = 0
  rw [hHT_c, hT0]; rw [hT0] at hAt; field_simp [hAt]; ring

theorem poncelet_circle_pointReflection_ne {D : CentralConic} {O : Plane}
    (hOc : O ≠ D.center) : O ≠ Equiv.pointReflection D.center O := fun heq ↦ by
  apply hOc; rw [Equiv.pointReflection_apply, vsub_eq_sub, vadd_eq_add] at heq
  exact plane_ext
    (by have := congr_arg (fun p : Plane ↦ p 0) heq; simp at this; linarith)
    (by have := congr_arg (fun p : Plane ↦ p 1) heq; simp at this; linarith)

theorem poncelet_avoid_two_radii_oblique {D : CentralConic}
    {S : EuclideanGeometry.Sphere Plane} (hPair : IsThreePonceletPair S D)
    (hOc : S.center ≠ D.center) (hOF : ¬ D.IsFocus S.center) (k : ℝ) :
    ∃ T T₀ : Affine.Triangle ℝ Plane, IsObliqueTriangle T ∧ IsObliqueTriangle T₀ ∧
      IsInPonceletFamily S D T ∧ IsInPonceletFamily S D T₀ ∧
      dist S.center T.orthocenter ≠ dist S.center T₀.orthocenter ∧
      dist S.center T.orthocenter ^ 2 ≠ k * S.radius ^ 2 - dist S.center T₀.orthocenter ^ 2 := by
  classical
  rcases (isThreePonceletPair_iff S D).mp hPair with ⟨T_init, hT_init⟩
  obtain ⟨F, hF⟩ := D.exists_focus
  let O := S.center; let R := S.radius
  let r₂ := dist O F * dist O (Equiv.pointReflection D.center F) / R
  have hO_hat := poncelet_circle_pointReflection_ne hOc
  let H_R := (finite_two_circles_inter hO_hat {R} r₂).toFinset
  obtain ⟨T₀, hT₀, _, hT₀_ne⟩ := exists_poncelet_near_avoiding_orthocenters hT_init hOF
    H_R isOpen_univ trivial
  have make_oblique {T : Affine.Triangle ℝ Plane} (hT : IsInPonceletFamily S D T)
      (hne : dist T.orthocenter O ≠ R) : IsObliqueTriangle T := by
    rw [isObliqueTriangle_iff_not_isRightTriangle, isRightTriangle_iff_dist_orthocenter,
      poncelet_circumcenter_eq hT, poncelet_circumradius_eq hT, dist_comm]; exact hne
  have hob₀ := make_oblique hT₀ fun hd ↦ hT₀_ne <| (Set.Finite.mem_toFinset _).mpr
    ⟨Finset.mem_singleton.mpr hd, poncelet_orthocenter_dist hT₀ hF⟩
  let s₀ := dist O T₀.orthocenter; let s₁ := Real.sqrt (max 0 (k * R ^ 2 - s₀ ^ 2))
  let H_all := (finite_two_circles_inter hO_hat {R, s₀, s₁} r₂).toFinset
  obtain ⟨T, hT, _, hT_ne⟩ := exists_poncelet_near_avoiding_orthocenters hT_init hOF
    H_all isOpen_univ trivial
  have hnot_in (r : ℝ) (hr : r ∈ ({R, s₀, s₁} : Finset ℝ)) : dist T.orthocenter O ≠ r := fun hd ↦
    hT_ne <| (Set.Finite.mem_toFinset _).mpr ⟨hd.symm ▸ hr, poncelet_orthocenter_dist hT hF⟩
  refine ⟨T, T₀, make_oblique hT (hnot_in R (by simp)), hob₀, hT, hT₀, ?_, ?_⟩
  · rw [dist_comm S.center T.orthocenter]; exact hnot_in s₀ (by simp)
  · intro heq; have hnn : 0 ≤ k * R ^ 2 - s₀ ^ 2 := by rw [← heq]; positivity
    have hs₁ : dist T.orthocenter O = s₁ := by
      have hsq : dist T.orthocenter O ^ 2 = s₁ ^ 2 := by
        dsimp [s₁]; rw [max_eq_right hnn, Real.sq_sqrt hnn, dist_comm]; exact heq
      nlinarith [dist_nonneg (x := T.orthocenter) (y := O),
        Real.sqrt_nonneg (max 0 (k * R ^ 2 - s₀ ^ 2))]
    exact hnot_in s₁ (by simp) hs₁

end PonceletContinuity

section TrigonometricInvariants

private lemma dist_OH_eq_iff_sq_div {D : CentralConic} {S : EuclideanGeometry.Sphere Plane}
    {T₁ T₂ : Affine.Triangle ℝ Plane} (hT₁ : IsInPonceletFamily S D T₁)
    (hT₂ : IsInPonceletFamily S D T₂) {k : ℝ} (hk : k ≠ 0) :
    dist T₁.circumcenter T₁.orthocenter ^ 2 / (k * T₁.circumradius ^ 2) =
        dist T₂.circumcenter T₂.orthocenter ^ 2 / (k * T₂.circumradius ^ 2) ↔
      dist S.center T₁.orthocenter = dist S.center T₂.orthocenter := by
  rw [poncelet_circumcenter_eq hT₁, poncelet_circumcenter_eq hT₂,
    poncelet_circumradius_eq hT₁, poncelet_circumradius_eq hT₂]
  have hR : 0 < S.radius := by rw [← poncelet_circumradius_eq hT₁]; exact circumradius_pos T₁
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have hsq : dist S.center T₁.orthocenter ^ 2 = dist S.center T₂.orthocenter ^ 2 := by
    field_simp [hR.ne', hk] at h; exact h
  nlinarith [dist_nonneg (x := S.center) (y := T₁.orthocenter),
    dist_nonneg (x := S.center) (y := T₂.orthocenter)]

/-- A Poncelet family on `(S, D)` has constant `∑ sin^2(A_i)` iff `S.center = D.center` or
`D.IsFocus S.center`. -/
theorem poncelet_sum_sq_sin_invariant_iff {D : CentralConic}
    {S : EuclideanGeometry.Sphere Plane} (hPair : IsThreePonceletPair S D) :
    (∀ T₁ T₂ : Affine.Triangle ℝ Plane, IsInPonceletFamily S D T₁ →
        IsInPonceletFamily S D T₂ →
        Real.sin (interiorAngle T₁ 0) ^ 2 + Real.sin (interiorAngle T₁ 1) ^ 2 +
            Real.sin (interiorAngle T₁ 2) ^ 2 =
          Real.sin (interiorAngle T₂ 0) ^ 2 + Real.sin (interiorAngle T₂ 1) ^ 2 +
            Real.sin (interiorAngle T₂ 2) ^ 2) ↔
      (S.center = D.center ∨ D.IsFocus S.center) := by
  have heq (T₁ T₂) (hT₁ : IsInPonceletFamily S D T₁) (hT₂ : IsInPonceletFamily S D T₂) :
      (Real.sin (interiorAngle T₁ 0) ^ 2 + Real.sin (interiorAngle T₁ 1) ^ 2 +
          Real.sin (interiorAngle T₁ 2) ^ 2 =
        Real.sin (interiorAngle T₂ 0) ^ 2 + Real.sin (interiorAngle T₂ 1) ^ 2 +
          Real.sin (interiorAngle T₂ 2) ^ 2 ↔
        dist S.center T₁.orthocenter = dist S.center T₂.orthocenter) := by
    rw [sum_sq_sin_interiorAngle_eq T₁, sum_sq_sin_interiorAngle_eq T₂, sub_right_inj]
    exact dist_OH_eq_iff_sq_div hT₁ hT₂ (by norm_num)
  exact ⟨fun h ↦ (poncelet_dist_OH_invariant_iff hPair).mp
    (fun T₁ T₂ hT₁ hT₂ ↦ (heq T₁ T₂ hT₁ hT₂).mp (h T₁ T₂ hT₁ hT₂)),
    fun h T₁ T₂ hT₁ hT₂ ↦ (heq T₁ T₂ hT₁ hT₂).mpr
      ((poncelet_dist_OH_invariant_iff hPair).mpr h T₁ T₂ hT₁ hT₂)⟩

/-- Value of `∑ sin^2(A_i)` when the circumcenter coincides with the conic center. -/
theorem sum_sq_sin_of_poncelet_center {D : CentralConic} {T : Affine.Triangle ℝ Plane}
    (hT : IsCircumscribed T D) (hOD : T.circumcenter = D.center) :
    Real.sin (interiorAngle T 0) ^ 2 + Real.sin (interiorAngle T 1) ^ 2 +
        Real.sin (interiorAngle T 2) ^ 2 =
      9 / 4 - D.linearEccentricity ^ 4 / (4 * T.circumradius ^ 4) := by
  rw [sum_sq_sin_interiorAngle_eq T, dist_circumcenter_orthocenter_of_center hT hOD]
  field_simp [(circumradius_pos T).ne']

/-- Value of `∑ sin^2(A_i)` when the circumcenter coincides with a focus. -/
theorem sum_sq_sin_of_poncelet_focus {D : CentralConic} {T : Affine.Triangle ℝ Plane}
    (hT : IsCircumscribed T D) (hOF : D.IsFocus T.circumcenter) :
    Real.sin (interiorAngle T 0) ^ 2 + Real.sin (interiorAngle T 1) ^ 2 +
        Real.sin (interiorAngle T 2) ^ 2 =
      9 / 4 - D.linearEccentricity ^ 2 / T.circumradius ^ 2 := by
  rw [sum_sq_sin_interiorAngle_eq T, dist_circumcenter_orthocenter_of_focus hT hOF]
  field_simp [(circumradius_pos T).ne']; ring

/-- Value of `∑ sin^2(A_i)` in terms of eccentricity when `D.IsFocus T.circumcenter`. -/
theorem sum_sq_sin_of_poncelet_focus_eccentricity {D : CentralConic}
    {T : Affine.Triangle ℝ Plane} (hT : IsCircumscribed T D) (hOF : D.IsFocus T.circumcenter) :
    Real.sin (interiorAngle T 0) ^ 2 + Real.sin (interiorAngle T 1) ^ 2 +
        Real.sin (interiorAngle T 2) ^ 2 =
      (9 - D.eccentricity ^ 2) / 4 := by
  rw [sum_sq_sin_of_poncelet_focus hT hOF, D.eccentricity_def,
    (semiAxes_of_circumscribed_focus hT hOF).1]
  field_simp [D.semiMajor_pos.ne']; ring

/-- A Poncelet family on `(S, D)` has constant `∏ cos(A_i)` iff `S.center = D.center` or
`D.IsFocus S.center`. -/
theorem poncelet_prod_cos_invariant_iff {D : CentralConic}
    {S : EuclideanGeometry.Sphere Plane} (hPair : IsThreePonceletPair S D) :
    (∀ T₁ T₂ : Affine.Triangle ℝ Plane, IsInPonceletFamily S D T₁ →
        IsInPonceletFamily S D T₂ →
        Real.cos (interiorAngle T₁ 0) * Real.cos (interiorAngle T₁ 1) *
            Real.cos (interiorAngle T₁ 2) =
          Real.cos (interiorAngle T₂ 0) * Real.cos (interiorAngle T₂ 1) *
            Real.cos (interiorAngle T₂ 2)) ↔
      (S.center = D.center ∨ D.IsFocus S.center) := by
  have heq (T₁ T₂) (hT₁ : IsInPonceletFamily S D T₁) (hT₂ : IsInPonceletFamily S D T₂) :
      (Real.cos (interiorAngle T₁ 0) * Real.cos (interiorAngle T₁ 1) *
          Real.cos (interiorAngle T₁ 2) =
        Real.cos (interiorAngle T₂ 0) * Real.cos (interiorAngle T₂ 1) *
          Real.cos (interiorAngle T₂ 2) ↔
        dist S.center T₁.orthocenter = dist S.center T₂.orthocenter) := by
    rw [prod_cos_interiorAngle_eq T₁, prod_cos_interiorAngle_eq T₂, sub_right_inj]
    exact dist_OH_eq_iff_sq_div hT₁ hT₂ (by norm_num)
  exact ⟨fun h ↦ (poncelet_dist_OH_invariant_iff hPair).mp
    (fun T₁ T₂ hT₁ hT₂ ↦ (heq T₁ T₂ hT₁ hT₂).mp (h T₁ T₂ hT₁ hT₂)),
    fun h T₁ T₂ hT₁ hT₂ ↦ (heq T₁ T₂ hT₁ hT₂).mpr
      ((poncelet_dist_OH_invariant_iff hPair).mpr h T₁ T₂ hT₁ hT₂)⟩

end TrigonometricInvariants

section OrthicCosineSum

/-- Sign `+1` when `T` is acute and `-1` otherwise (`-1` when `T` is obtuse). -/
noncomputable def acuteSign (T : Affine.Triangle ℝ Plane) : ℝ := by
  classical exact if IsAcuteTriangle T then 1 else -1

theorem acuteSign_def (T : Affine.Triangle ℝ Plane) :
    acuteSign T = by classical exact if IsAcuteTriangle T then 1 else -1 := by rfl

theorem acuteSign_of_acute {T : Affine.Triangle ℝ Plane} (h : IsAcuteTriangle T) :
    acuteSign T = 1 := by classical simp only [acuteSign_def, eq_true h, ite_true]

theorem acuteSign_of_obtuse {T : Affine.Triangle ℝ Plane} (h : IsObtuseTriangle T) :
    acuteSign T = -1 := by
  rw [isObtuseTriangle_iff] at h; rcases h with ⟨i, hi⟩
  have hn : ¬ IsAcuteTriangle T := by rw [isAcuteTriangle_iff]; push Not; exact ⟨i, hi.le⟩
  classical simp only [acuteSign_def, eq_false hn, ite_false]

theorem acuteSign_sq (T : Affine.Triangle ℝ Plane) : acuteSign T ^ 2 = 1 := by
  classical rw [acuteSign_def]
  by_cases h : IsAcuteTriangle T <;> simp only [h, ite_true, ite_false] <;> norm_num

/-- Signed sum of cosines of the orthic triangle of an oblique triangle `T`: an obtuse vertex
(if any) receives `-1` and acute vertices receive `+1`. -/
noncomputable def orthicSignedSumCos {T : Affine.Triangle ℝ Plane} (hob : IsObliqueTriangle T) :
    ℝ :=
  ∑ i : Fin 3,
    (if Real.pi / 2 < interiorAngle T i then (-1 : ℝ) else 1) *
      Real.cos (interiorAngle (orthicTriangle hob) i)

theorem orthicSignedSumCos_def {T : Affine.Triangle ℝ Plane} (hob : IsObliqueTriangle T) :
    orthicSignedSumCos hob =
      ∑ i : Fin 3,
        (if Real.pi / 2 < interiorAngle T i then (-1 : ℝ) else 1) *
          Real.cos (interiorAngle (orthicTriangle hob) i) := by rfl

/-- In an acute triangle, `orthicSignedSumCos` equals `cos α_H + cos β_H + cos γ_H`. -/
theorem orthicSignedSumCos_of_acute {T : Affine.Triangle ℝ Plane} (hacute : IsAcuteTriangle T)
    (hob : IsObliqueTriangle T := hacute.isOblique) :
    orthicSignedSumCos hob =
      Real.cos (interiorAngle (orthicTriangle hob) 0) +
        Real.cos (interiorAngle (orthicTriangle hob) 1) +
        Real.cos (interiorAngle (orthicTriangle hob) 2) := by
  rw [orthicSignedSumCos_def, Fin.sum_univ_three]; rw [isAcuteTriangle_iff] at hacute
  simp only [eq_false (not_lt.mpr (hacute 0).le), eq_false (not_lt.mpr (hacute 1).le),
    eq_false (not_lt.mpr (hacute 2).le), ite_false, one_mul, add_assoc]

/-- In an obtuse triangle with obtuse angle at vertex `0`, `orthicSignedSumCos` equals
`-cos α_H + cos β_H + cos γ_H`. -/
theorem orthicSignedSumCos_of_obtuse_zero {T : Affine.Triangle ℝ Plane}
    (hobt : Real.pi / 2 < interiorAngle T 0) (hob : IsObliqueTriangle T) :
    orthicSignedSumCos hob =
      -Real.cos (interiorAngle (orthicTriangle hob) 0) +
        Real.cos (interiorAngle (orthicTriangle hob) 1) +
        Real.cos (interiorAngle (orthicTriangle hob) 2) := by
  rw [orthicSignedSumCos_def, Fin.sum_univ_three]
  have h1 := angle_lt_half_pi_of_other_ge (by decide : (0 : Fin 3) ≠ 1) hobt.le
  have h2 := angle_lt_half_pi_of_other_ge (by decide : (0 : Fin 3) ≠ 2) hobt.le
  simp only [eq_true hobt, eq_false (not_lt.mpr h1.le), eq_false (not_lt.mpr h2.le),
    ite_true, ite_false]; ring

/-- Exact formula for `orthicSignedSumCos` in terms of `T.circumradius` and
`dist T.circumcenter T.orthocenter`. -/
theorem orthicSignedSumCos_eq {T : Affine.Triangle ℝ Plane} (hob : IsObliqueTriangle T) :
    orthicSignedSumCos hob =
      acuteSign T *
        (3 / 2 - dist T.circumcenter T.orthocenter ^ 2 / (2 * T.circumradius ^ 2)) := by
  have hsum_sin := sum_sq_sin_interiorAngle_eq T
  have h0 := Real.sin_sq_add_cos_sq (interiorAngle T 0)
  have h1 := Real.sin_sq_add_cos_sq (interiorAngle T 1)
  have h2 := Real.sin_sq_add_cos_sq (interiorAngle T 2)
  rcases hob.acute_or_obtuse with hac | hobt
  · rw [orthicSignedSumCos_of_acute hac hob, acuteSign_of_acute hac, one_mul,
      orthic_interiorAngle_of_acute hac hob 0, orthic_interiorAngle_of_acute hac hob 1,
      orthic_interiorAngle_of_acute hac hob 2]
    simp only [Real.cos_pi_sub, Real.cos_two_mul']
    linear_combination 2 * hsum_sin - h0 - h1 - h2
  · rw [acuteSign_of_obtuse hobt, orthicSignedSumCos_def, Fin.sum_univ_three]
    rw [isObtuseTriangle_iff] at hobt; rcases hobt with ⟨i₀, hi₀⟩
    have hval (j : Fin 3) :
        (if Real.pi / 2 < interiorAngle T j then (-1 : ℝ) else 1) *
          Real.cos (interiorAngle (orthicTriangle hob) j) = Real.cos (2 * interiorAngle T j) := by
      rw [orthic_interiorAngle_of_obtuse hi₀ hob j]
      by_cases hj : j = i₀
      · subst hj; simp only [ite_true, eq_true hi₀]
        rw [show 2 * interiorAngle T j - Real.pi = -(Real.pi - 2 * interiorAngle T j) by ring,
          Real.cos_neg, Real.cos_pi_sub]; ring
      · have hlt := angle_lt_half_pi_of_other_ge (Ne.symm hj) hi₀.le
        simp only [eq_false hj, eq_false (not_lt.mpr hlt.le), ite_false, one_mul]
    rw [hval 0, hval 1, hval 2, Real.cos_two_mul', Real.cos_two_mul', Real.cos_two_mul']
    linear_combination -2 * hsum_sin + h0 + h1 + h2

/-- Signed orthic cosine sum is constant across oblique triangles in `P(S, D)` iff
`S.center = D.center` or `D.IsFocus S.center`. -/
theorem poncelet_orthic_sum_cos_invariant_iff {D : CentralConic}
    {S : EuclideanGeometry.Sphere Plane} (hPair : IsThreePonceletPair S D) :
    (∀ T₁ T₂ : Affine.Triangle ℝ Plane, IsInPonceletFamily S D T₁ →
        IsInPonceletFamily S D T₂ →
        ∀ (hob₁ : IsObliqueTriangle T₁) (hob₂ : IsObliqueTriangle T₂),
          orthicSignedSumCos hob₁ = orthicSignedSumCos hob₂) ↔
      (S.center = D.center ∨ D.IsFocus S.center) := by
  constructor
  · intro hinv; by_contra hnot; push Not at hnot
    obtain ⟨T, T₀, hob, hob₀, hT, hT₀, hne1, hne2⟩ :=
      poncelet_avoid_two_radii_oblique hPair hnot.1 hnot.2 6
    have heq := hinv T T₀ hT hT₀ hob hob₀
    rw [orthicSignedSumCos_eq hob, orthicSignedSumCos_eq hob₀,
      poncelet_circumcenter_eq hT, poncelet_circumcenter_eq hT₀,
      poncelet_circumradius_eq hT, poncelet_circumradius_eq hT₀] at heq
    have hR : S.radius ≠ 0 := by rw [← poncelet_circumradius_eq hT]; exact (circumradius_pos T).ne'
    have hsq := congr_arg (· ^ 2) heq
    rw [mul_pow, mul_pow, acuteSign_sq, acuteSign_sq, one_mul, one_mul] at hsq
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · have hdsq : dist S.center T.orthocenter ^ 2 = dist S.center T₀.orthocenter ^ 2 := by
        field_simp [hR] at h; linarith
      exact hne1 (by nlinarith [show 0 ≤ dist S.center T.orthocenter from dist_nonneg,
        show 0 ≤ dist S.center T₀.orthocenter from dist_nonneg])
    · apply hne2; field_simp [hR] at h; linarith
  · intro hor T₁ T₂ hT₁ hT₂ hob₁ hob₂
    have hdist := (poncelet_dist_OH_invariant_iff hPair).mpr hor T₁ T₂ hT₁ hT₂
    rw [orthicSignedSumCos_eq hob₁, orthicSignedSumCos_eq hob₂,
      poncelet_circumcenter_eq hT₁, poncelet_circumcenter_eq hT₂,
      poncelet_circumradius_eq hT₁, poncelet_circumradius_eq hT₂, hdist]
    have heq_ac : IsAcuteTriangle T₁ ↔ IsAcuteTriangle T₂ := by
      rw [isAcuteTriangle_iff_dist_orthocenter, isAcuteTriangle_iff_dist_orthocenter,
        poncelet_circumcenter_eq hT₁, poncelet_circumcenter_eq hT₂,
        poncelet_circumradius_eq hT₁, poncelet_circumradius_eq hT₂, hdist]
    rcases hob₁.acute_or_obtuse with h1 | h1 <;> rcases hob₂.acute_or_obtuse with h2 | h2
    · rw [acuteSign_of_acute h1, acuteSign_of_acute h2]
    · rw [isObtuseTriangle_iff] at h2; obtain ⟨i, hi⟩ := h2
      exact absurd ((isAcuteTriangle_iff T₂).mp (heq_ac.mp h1) i) (not_lt.mpr hi.le)
    · rw [isObtuseTriangle_iff] at h1; obtain ⟨i, hi⟩ := h1
      exact absurd ((isAcuteTriangle_iff T₁).mp (heq_ac.mpr h2) i) (not_lt.mpr hi.le)
    · rw [acuteSign_of_obtuse h1, acuteSign_of_obtuse h2]

/-- Signed orthic cosine sum when the circumcenter coincides with the conic center. -/
theorem orthicSignedSumCos_of_center {D : CentralConic} {T : Affine.Triangle ℝ Plane}
    (hT : IsCircumscribed T D) (hOD : T.circumcenter = D.center)
    (hob : IsObliqueTriangle T := isOblique_of_circumscribed_center hT hOD) :
    orthicSignedSumCos hob =
      acuteSign T * (3 / 2 - (D.linearEccentricity / T.circumradius) ^ 4 / 2) := by
  rw [orthicSignedSumCos_eq hob, dist_circumcenter_orthocenter_of_center hT hOD]
  congr 1; field_simp [(circumradius_pos T).ne']

/-- Signed orthic cosine sum when the circumcenter coincides with a conic focus. -/
theorem orthicSignedSumCos_of_focus {D : CentralConic} {T : Affine.Triangle ℝ Plane}
    (hT : IsCircumscribed T D) (hOF : D.IsFocus T.circumcenter)
    (hob : IsObliqueTriangle T := isOblique_of_circumscribed_focus hT hOF) :
    orthicSignedSumCos hob =
      acuteSign T * (3 / 2 - 2 * (D.linearEccentricity / T.circumradius) ^ 2) := by
  rw [orthicSignedSumCos_eq hob, dist_circumcenter_orthocenter_of_focus hT hOF]
  congr 1; field_simp [(circumradius_pos T).ne']

end OrthicCosineSum

section OrthicIncircleAndInverse

private lemma norm_sq_mul_sub_inner_sq (p q : Plane) :
    ‖p‖ ^ 2 * ‖q‖ ^ 2 - ⟪p, q⟫ ^ 2 = (star (toC p) * toC q).im ^ 2 := by
  have hre : (star (toC p) * toC q).re = ⟪p, q⟫ := by rw [inner_plane_eq]; simp [Complex.mul_re]
  have hns : Complex.normSq (star (toC p) * toC q) = ‖p‖ ^ 2 * ‖q‖ ^ 2 := by
    simp only [Complex.star_def, map_mul, Complex.normSq_conj, normSq_toC]
  rw [Complex.normSq_apply, ← sq, ← sq, hre] at hns; linarith

theorem faceOpposite_span_eq_line {T : Affine.Triangle ℝ Plane} {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    affineSpan ℝ (Set.range (T.faceOpposite i).points) = line[ℝ, T.points j, T.points k] := by
  rw [Affine.Simplex.range_faceOpposite_points]; congr 1; ext p
  simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_insert_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨m, hm, rfl⟩
    have hm_jk : m = j ∨ m = k := by
      fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;> simp_all
    rcases hm_jk with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]
  · rintro (rfl | rfl) <;> [exact ⟨j, hij.symm, rfl⟩; exact ⟨k, hik.symm, rfl⟩]

theorem insphere_of_inscribed_circumsphere_tangent {U : Affine.Triangle ℝ Plane}
    {N H : Plane} {ρ r : ℝ} (hρ : 0 < ρ) (hlt : dist H N + r < ρ)
    (hcirc : U.circumsphere = { center := N, radius := ρ })
    (htan : ∀ i : Fin 3, ({ center := H, radius := r } : EuclideanGeometry.Sphere Plane).IsTangent
      (sideline U i)) :
    U.incenter = H ∧ U.inradius = r := by
  have hdist (i : Fin 3) : dist H ((U.faceOpposite i).orthogonalProjectionSpan H) = r := by
    have ht := htan i; rw [sideline_def, ← Affine.Simplex.range_faceOpposite_points] at ht
    exact EuclideanGeometry.Sphere.dist_orthogonalProjection_eq_radius_iff_isTangent.mpr ht
  have hH_mem : H ∈ affineSpan ℝ (Set.range U.points) := by
    rw [U.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
      (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])]; trivial
  obtain ⟨signs, _, hH_ex⟩ :=
    (U.exists_forall_dist_eq_iff_exists_excenterExists_and_eq_excenter hH_mem).mp ⟨r, hdist⟩
  rcases U.excenter_eq_incenter_or_excenter_singleton signs with h | ⟨i, h⟩
  · refine ⟨(hH_ex.trans h).symm, ?_⟩
    rw [← hdist 0, ← (hH_ex.trans h).symm]
    simpa [Affine.Simplex.touchpoint] using (U.dist_incenter 0).symm
  · exfalso
    obtain ⟨j, k, hij, hik, hjk⟩ : ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
      fin_cases i <;> [exact ⟨1, 2, by decide, by decide, by decide⟩;
        exact ⟨2, 0, by decide, by decide, by decide⟩;
        exact ⟨0, 1, by decide, by decide, by decide⟩]
    let q := U.touchpoint {i} j
    have hq_dist_H : dist H q = r := by
      rw [← hdist j]; dsimp [q, Affine.Simplex.touchpoint]; rw [hH_ex.trans h]
    have hq_lt : dist q N < ρ :=
      lt_of_le_of_lt (dist_triangle _ H N) (by rw [dist_comm q H, hq_dist_H]; linarith)
    have hsbtw := U.touchpoint_singleton_sbtw hij hik hjk
    rw [sbtw_iff_right_ne_and_left_mem_image_Ioi] at hsbtw
    rcases hsbtw with ⟨hAB, t, ht, hq_line⟩
    let A := U.points i; let B := U.points k; let c := t - 1
    have hq_eq : q - N = (B - N) + c • (B - A) := by
      rw [show q = U.touchpoint {i} j from rfl, ← hq_line, AffineMap.lineMap_apply_module]
      ext m; simp [A, B, c, smul_eq_mul]; ring
    have hmemN (m : Fin 3) : ‖U.points m - N‖ ^ 2 = ρ ^ 2 := by
      have hm := U.mem_circumsphere m; rw [hcirc, EuclideanGeometry.mem_sphere, dist_eq_norm] at hm
      exact congr_arg (· ^ 2) hm
    have hA_N := hmemN i; have hB_N := hmemN k
    have hAB_ne : 0 < ‖B - A‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hAB.symm))
    have hdot : 2 * ⟪B - N, B - A⟫ = ‖B - A‖ ^ 2 := by
      have h1 := hA_N; rw [show A - N = (B - N) - (B - A) by abel, norm_sub_sq_real, hB_N] at h1
      linarith
    have hq_gt : ρ ^ 2 < dist q N ^ 2 := by
      rw [dist_eq_norm, hq_eq, norm_add_sq_real, hB_N, inner_smul_right, norm_smul,
        Real.norm_eq_abs, abs_of_pos (sub_pos.mpr ht), mul_pow]
      nlinarith [sub_pos.mpr ht]
    nlinarith [dist_nonneg (x := q) (y := N), hρ]

theorem dist_orthProj_faceOpposite_eq (U : Affine.Triangle ℝ Plane)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (P : Plane) :
    dist P ((U.faceOpposite i).orthogonalProjectionSpan P) =
      |(star (toC (U.points k - U.points j)) * toC (P - U.points j)).im| /
        dist (U.points k) (U.points j) := by
  have hspan := faceOpposite_span_eq_line (T := U) hij hik hjk
  have h12 : U.points j ≠ U.points k := vertices_ne U hjk
  let P₁ := U.points j; let P₂ := U.points k; let d := P₂ - P₁
  have hd : d ≠ 0 := sub_ne_zero.mpr h12.symm
  have hdn : ‖P₂ - P₁‖ ≠ 0 := norm_ne_zero_iff.mpr hd
  let Q := AffineMap.lineMap P₁ P₂ (⟪P - P₁, d⟫ / ‖d‖ ^ 2)
  have hPQ_eq : P - Q = (P - P₁) - (⟪P - P₁, d⟫ / ‖d‖ ^ 2) • d := by
    dsimp [Q]; rw [AffineMap.lineMap_apply_module]; ext m; simp [d, smul_eq_mul]; ring
  have hPQ : P - Q ∈ (affineSpan ℝ (Set.range (U.faceOpposite i).points)).directionᗮ := by
    rw [hspan, direction_affineSpan, vectorSpan_pair,
      Submodule.mem_orthogonal_singleton_iff_inner_right,
      show P₁ -ᵥ P₂ = -d by rw [vsub_eq_sub]; dsimp [d]; abel, inner_neg_left, hPQ_eq,
      inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm d (P - P₁)]
    dsimp [d]; field_simp [hdn]; ring
  have hproj : ((U.faceOpposite i).orthogonalProjectionSpan P : Plane) = Q := by
    rw [Affine.Simplex.orthogonalProjectionSpan]
    exact EuclideanGeometry.coe_orthogonalProjection_eq_iff_mem.mpr
      ⟨hspan.symm ▸ AffineMap.lineMap_mem_affineSpan_pair _ _ _, hPQ⟩
  have hPQ_norm : ‖P - Q‖ ^ 2 = ‖P - P₁‖ ^ 2 - ⟪P - P₁, d⟫ ^ 2 / ‖d‖ ^ 2 := by
    rw [hPQ_eq, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    dsimp [d]; field_simp [hdn]; ring
  have hsq : dist P Q ^ 2 * dist P₂ P₁ ^ 2 = (star (toC (P₂ - P₁)) * toC (P - P₁)).im ^ 2 := by
    rw [dist_eq_norm, dist_eq_norm, hPQ_norm, ← norm_sq_mul_sub_inner_sq (P₂ - P₁) (P - P₁),
      real_inner_comm (P₂ - P₁) (P - P₁)]
    dsimp [d]; field_simp [hdn]
  have hd_pos : 0 < dist P₂ P₁ := dist_pos.mpr h12.symm
  rw [hproj, ← sq_eq_sq₀ dist_nonneg (div_nonneg (abs_nonneg _) hd_pos.le), div_pow, sq_abs,
    ← hsq, mul_div_cancel_right₀ _ (pow_ne_zero 2 hd_pos.ne')]

private lemma orthocenter_sub_foot_eq_smul {T : Affine.Triangle ℝ Plane}
    (hob : IsObliqueTriangle T) (j : Fin 3) :
    T.orthocenter - T.altitudeFoot j =
      ((T.circumradius ^ 2 - dist T.circumcenter T.orthocenter ^ 2) /
        (2 * ‖T.points j - T.orthocenter‖ ^ 2)) • (T.points j - T.orthocenter) := by
  let A := T.points j; let H := T.orthocenter
  have hAH_ne : A - H ≠ 0 := sub_ne_zero.mpr (orthocenter_ne_vertex_of_oblique hob j).symm
  have hsp : Submodule.span ℝ {A - H} = (T.altitude j).direction :=
    Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr <| by
        simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction (T.mem_altitude j)
          T.orthocenter_mem_altitude))
      (by rw [T.finrank_direction_altitude j, finrank_span_singleton hAH_ne])
  have hmem : T.orthocenter - T.altitudeFoot j ∈ (T.altitude j).direction := by
    simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction T.orthocenter_mem_altitude
      (T.altitudeFoot_mem_altitude j)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hsp ▸ hmem)
  have hc_val : c * ‖A - H‖ ^ 2 =
      (T.circumradius ^ 2 - dist T.circumcenter T.orthocenter ^ 2) / 2 := by
    have hin := inner_vertex_sub_orthocenter_orthocenter_sub_foot T j
    rwa [real_inner_comm, ← hc, inner_smul_left, starRingEnd_apply, star_trivial,
      real_inner_self_eq_norm_sq] at hin
  have hAH_sq : ‖A - H‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hAH_ne)
  rw [← hc, show c = (T.circumradius ^ 2 - dist T.circumcenter T.orthocenter ^ 2) /
    (2 * ‖A - H‖ ^ 2) by field_simp [hAH_sq]; linarith]

private lemma inner_vertex_sub_orthocenter_pair {T : Affine.Triangle ℝ Plane}
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ⟪T.points j - T.orthocenter, T.points k - T.orthocenter⟫ =
      -4 * T.circumradius ^ 2 *
        (Real.cos (interiorAngle T 0) * Real.cos (interiorAngle T 1) *
          Real.cos (interiorAngle T 2)) := by
  have hid : Real.cos (interiorAngle T 0) ^ 2 + Real.cos (interiorAngle T 1) ^ 2 +
      Real.cos (interiorAngle T 2) ^ 2 +
      2 * Real.cos (interiorAngle T 0) * Real.cos (interiorAngle T 1) *
        Real.cos (interiorAngle T 2) = 1 := by
    rw [show interiorAngle T 2 = Real.pi - (interiorAngle T 0 + interiorAngle T 1) by
      linarith [sum_interiorAngle_eq_pi T], Real.cos_pi_sub, Real.cos_add]
    nlinarith [Real.sin_sq_add_cos_sq (interiorAngle T 0),
      Real.sin_sq_add_cos_sq (interiorAngle T 1)]
  have hside : dist (T.points j) (T.points k) =
      2 * T.circumradius * Real.sin (interiorAngle T i) := by
    have h := side_eq_two_mul_circumradius_mul_sin T i
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> simp) with rfl | rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by fin_cases j <;> simp) with rfl | rfl | rfl <;>
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by fin_cases k <;> simp) with rfl | rfl | rfl <;>
      first | exact absurd rfl hij | exact absurd rfl hik | exact absurd rfl hjk |
        exact h | (rw [dist_comm]; exact h)
  have hnorm : dist (T.points j) (T.points k) ^ 2 =
      ‖T.points j - T.orthocenter‖ ^ 2 -
        2 * ⟪T.points j - T.orthocenter, T.points k - T.orthocenter⟫ +
        ‖T.points k - T.orthocenter‖ ^ 2 := by
    rw [dist_eq_norm, show T.points j - T.points k =
      (T.points j - T.orthocenter) - (T.points k - T.orthocenter) by abel, norm_sub_sq_real]
  rw [hside, ← dist_eq_norm, dist_vertex_orthocenter_eq T j,
    ← dist_eq_norm, dist_vertex_orthocenter_eq T k] at hnorm
  have hsum_cos : Real.cos (interiorAngle T j) ^ 2 + Real.cos (interiorAngle T k) ^ 2 -
      Real.sin (interiorAngle T i) ^ 2 =
      -2 * Real.cos (interiorAngle T 0) * Real.cos (interiorAngle T 1) *
        Real.cos (interiorAngle T 2) := by
    have hsc := Real.sin_sq_add_cos_sq (interiorAngle T i); clear hnorm hside
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> simp) with rfl | rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by fin_cases j <;> simp) with rfl | rfl | rfl <;>
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by fin_cases k <;> simp) with rfl | rfl | rfl <;>
      first | exact absurd rfl hij | exact absurd rfl hik | exact absurd rfl hjk | linarith
  have heq : 2 * ⟪T.points j - T.orthocenter, T.points k - T.orthocenter⟫ =
      4 * T.circumradius ^ 2 * (Real.cos (interiorAngle T j) ^ 2 +
        Real.cos (interiorAngle T k) ^ 2 - Real.sin (interiorAngle T i) ^ 2) := by
    nlinarith [sq_abs (Real.cos (interiorAngle T j)), sq_abs (Real.cos (interiorAngle T k))]
  rw [hsum_cos] at heq; linarith

/-- In an acute triangle, the incenter of the orthic triangle coincides with the orthocenter. -/
theorem orthic_incenter_eq_orthocenter {T : Affine.Triangle ℝ Plane}
    (hacute : IsAcuteTriangle T) (hob : IsObliqueTriangle T := hacute.isOblique) :
    (orthicTriangle hob).incenter = T.orthocenter := by
  let U := orthicTriangle hob; let H := T.orthocenter; let O := T.circumcenter
  let R := T.circumradius; let N := ninePointCenter T
  let rH := (R ^ 2 - dist O H ^ 2) / (4 * R)
  have hR := circumradius_pos T; have hR0 : R ≠ 0 := hR.ne'
  have hOH : dist O H < R := (isAcuteTriangle_iff_dist_orthocenter T).mp hacute
  have hU_circ : U.circumsphere = { center := N, radius := R / 2 } := by
    ext <;> [rw [Affine.Simplex.circumsphere_center, orthic_circumcenter];
      rw [Affine.Simplex.circumsphere_radius, orthic_circumradius]]
  have hHN : dist H N = dist O H / 2 := by
    dsimp [N]; rw [ninePointCenter_def, dist_comm, dist_midpoint_right,
      Real.norm_of_nonneg (by norm_num)]; ring
  have hlt_ball : dist H N + rH < R / 2 := by
    rw [hHN, ← sub_pos, show R / 2 - (dist O H / 2 + rH) = (R - dist O H) ^ 2 / (4 * R) by
      dsimp [rH]; field_simp [hR0]; ring]
    exact div_pos (sq_pos_of_pos (sub_pos.mpr hOH)) (by positivity)
  have htan : ∀ i : Fin 3,
      ({ center := H, radius := rH } : EuclideanGeometry.Sphere Plane).IsTangent
        (sideline U i) := fun i ↦ by
    rw [sideline_def, ← Affine.Simplex.range_faceOpposite_points,
      ← EuclideanGeometry.Sphere.dist_orthogonalProjection_eq_radius_iff_isTangent]
    dsimp only
    let j : Fin 3 := match i with | 0 => 1 | 1 => 2 | 2 => 0
    let k : Fin 3 := match i with | 0 => 2 | 1 => 0 | 2 => 1
    have hij : i ≠ j := by fin_cases i <;> decide
    have hik : i ≠ k := by fin_cases i <;> decide
    have hjk : j ≠ k := by fin_cases i <;> decide
    have hne_jk : T.altitudeFoot j ≠ T.altitudeFoot k := by
      simpa [U] using U.independent.injective.ne hjk
    have hre_norm : ‖H - T.altitudeFoot j‖ ^ 2 * ‖H - T.altitudeFoot k‖ ^ 2 -
        ⟪H - T.altitudeFoot j, H - T.altitudeFoot k⟫ ^ 2 =
        (star (toC (T.altitudeFoot k - T.altitudeFoot j)) *
          toC (H - T.altitudeFoot j)).im ^ 2 := by
      rw [norm_sq_mul_sub_inner_sq, show T.altitudeFoot k - T.altitudeFoot j =
        (H - T.altitudeFoot j) - (H - T.altitudeFoot k) by abel, toC_sub, star_sub, sub_mul,
        Complex.sub_im]
      simp [Complex.mul_im]; ring
    have hc_pos (m : Fin 3) : 0 < Real.cos (interiorAngle T m) :=
      (cos_pos_iff_lt_pi_div_two (interiorAngle_pos T m) (interiorAngle_lt_pi T m)).mpr
        ((isAcuteTriangle_iff T).mp hacute m)
    have hside_jk : dist (T.altitudeFoot j) (T.altitudeFoot k) =
        2 * R * Real.sin (interiorAngle T i) * Real.cos (interiorAngle T i) := by
      have hs : dist (T.altitudeFoot j) (T.altitudeFoot k) =
          dist (T.points j) (T.points k) * |Real.cos (interiorAngle T i)| :=
        dist_orthic_side_eq T i
      have hsin : dist (T.points j) (T.points k) =
          2 * R * Real.sin (interiorAngle T i) :=
        side_eq_two_mul_circumradius_mul_sin T i
      rw [hs, hsin, abs_of_pos (hc_pos i)]
    have hj_sq : ‖T.points j - H‖ = 2 * R * Real.cos (interiorAngle T j) := by
      rw [← dist_eq_norm, dist_vertex_orthocenter_eq, abs_of_pos (hc_pos j)]
    have hk_sq : ‖T.points k - H‖ = 2 * R * Real.cos (interiorAngle T k) := by
      rw [← dist_eq_norm, dist_vertex_orthocenter_eq, abs_of_pos (hc_pos k)]
    have hprod_cos : R ^ 2 - dist O H ^ 2 =
        8 * R ^ 2 * (Real.cos (interiorAngle T 0) * Real.cos (interiorAngle T 1) *
          Real.cos (interiorAngle T 2)) := (eight_mul_circumradius_sq_mul_prod_cos T).symm
    have hdist_sq : dist H ((U.faceOpposite i).orthogonalProjectionSpan H) ^ 2 *
        dist (T.altitudeFoot j) (T.altitudeFoot k) ^ 2 =
        rH ^ 2 * dist (T.altitudeFoot j) (T.altitudeFoot k) ^ 2 := by
      rw [dist_orthProj_faceOpposite_eq U hij hik hjk H]
      simp only [U, orthicTriangle_points]
      rw [show dist (T.altitudeFoot k) (T.altitudeFoot j) =
          dist (T.altitudeFoot j) (T.altitudeFoot k) from dist_comm _ _, div_pow,
        div_mul_cancel₀ _ (pow_ne_zero 2 (dist_ne_zero.mpr hne_jk)), sq_abs, ← hre_norm,
        orthocenter_sub_foot_eq_smul hob j, orthocenter_sub_foot_eq_smul hob k,
        norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, inner_smul_left,
        inner_smul_right, starRingEnd_apply, star_trivial, hj_sq, hk_sq,
        inner_vertex_sub_orthocenter_pair hij hik hjk, hside_jk, hprod_cos]
      have hsc : Real.sin (interiorAngle T i) ^ 2 = 1 - Real.cos (interiorAngle T i) ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq (interiorAngle T i)]
      have h3 : Real.cos (interiorAngle T 0) * Real.cos (interiorAngle T 1) *
          Real.cos (interiorAngle T 2) = Real.cos (interiorAngle T i) *
          Real.cos (interiorAngle T j) * Real.cos (interiorAngle T k) := by
        clear hre_norm hside_jk hj_sq hk_sq hprod_cos hsc
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> simp) with rfl | rfl | rfl <;>
          dsimp [j, k] <;> ring
      dsimp only [rH, R] at hR0 ⊢
      rw [hprod_cos, h3]; simp only [mul_pow, sq_abs, hsc]
      field_simp [hR0, (hc_pos j).ne', (hc_pos k).ne', (hc_pos i).ne']; ring
    have hsq_eq := mul_right_cancel₀ (pow_ne_zero 2 (dist_ne_zero.mpr hne_jk)) hdist_sq
    have hrH_nn : 0 ≤ rH :=
      div_nonneg (by nlinarith [dist_nonneg (x := O) (y := H)]) (by positivity)
    change dist H ((U.faceOpposite i).orthogonalProjectionSpan H) = rH
    nlinarith [show 0 ≤ dist H ((U.faceOpposite i).orthogonalProjectionSpan H) from dist_nonneg,
      hrH_nn]
  exact (insphere_of_inscribed_circumsphere_tangent (half_pos hR) hlt_ball hU_circ htan).1

/-- The incircles of the orthic triangles of acute triangles in `P(S, D)` are congruent iff
`S.center = D.center` or `D.IsFocus S.center`. -/
theorem poncelet_orthic_inradius_invariant_iff {D : CentralConic}
    {S : EuclideanGeometry.Sphere Plane} {T₀ : Affine.Triangle ℝ Plane}
    (hT₀ : IsInPonceletFamily S D T₀) (hacute₀ : IsAcuteTriangle T₀) :
    (∀ T₁ T₂ : Affine.Triangle ℝ Plane, IsInPonceletFamily S D T₁ →
        IsInPonceletFamily S D T₂ →
        ∀ (ha₁ : IsAcuteTriangle T₁) (ha₂ : IsAcuteTriangle T₂),
          (orthicTriangle ha₁.isOblique).inradius =
            (orthicTriangle ha₂.isOblique).inradius) ↔
      (S.center = D.center ∨ D.IsFocus S.center) := by
  classical
  constructor
  · intro hinv; by_contra hnot; push Not at hnot; obtain ⟨hOc, hOF⟩ := hnot
    obtain ⟨F, hF⟩ := D.exists_focus
    let O := S.center; let R := S.radius; let r₁ := dist O T₀.orthocenter
    let r₂ := dist O F * dist O (Equiv.pointReflection D.center F) / R
    let H_bad :=
      (finite_two_circles_inter (poncelet_circle_pointReflection_ne hOc) {r₁} r₂).toFinset
    have hP₀ : dist O T₀.orthocenter < R := by
      change dist S.center T₀.orthocenter < S.radius
      rw [← poncelet_circumcenter_eq hT₀, ← poncelet_circumradius_eq hT₀]
      exact (isAcuteTriangle_iff_dist_orthocenter T₀).mp hacute₀
    obtain ⟨T, hT, hT_lt, hT_ne⟩ :=
      exists_poncelet_near_avoiding_orthocenters hT₀ hOF H_bad isOpen_Iio hP₀
    have ha : IsAcuteTriangle T := by
      rw [isAcuteTriangle_iff_dist_orthocenter, poncelet_circumcenter_eq hT,
        poncelet_circumradius_eq hT]; exact hT_lt
    have heq := hinv T T₀ hT hT₀ ha hacute₀
    rw [(orthic_inradius_acute ha).2, (orthic_inradius_acute hacute₀).2,
      poncelet_circumcenter_eq hT, poncelet_circumcenter_eq hT₀,
      poncelet_circumradius_eq hT, poncelet_circumradius_eq hT₀] at heq
    have hR : S.radius ≠ 0 := by rw [← poncelet_circumradius_eq hT]; exact (circumradius_pos T).ne'
    have hsq : dist S.center T.orthocenter ^ 2 = r₁ ^ 2 := by
      dsimp [O, r₁]; field_simp [hR] at heq; linarith
    have hd_eq : dist T.orthocenter O = r₁ := by
      rw [dist_comm]; dsimp [O, r₁]
      nlinarith [dist_nonneg (x := S.center) (y := T.orthocenter),
        dist_nonneg (x := S.center) (y := T₀.orthocenter)]
    exact hT_ne ((Set.Finite.mem_toFinset _).mpr
      ⟨Finset.mem_singleton.mpr hd_eq, poncelet_orthocenter_dist hT hF⟩)
  · intro hor T₁ T₂ hT₁ hT₂ ha₁ ha₂
    rw [(orthic_inradius_acute ha₁).2, (orthic_inradius_acute ha₂).2,
      poncelet_circumcenter_eq hT₁, poncelet_circumcenter_eq hT₂,
      poncelet_circumradius_eq hT₁, poncelet_circumradius_eq hT₂,
      (poncelet_dist_OH_invariant_iff ((isThreePonceletPair_iff S D).mpr ⟨T₀, hT₀⟩)).mpr hor
        T₁ T₂ hT₁ hT₂]

/-- When `T₀` is acute and `D.IsFocus S.center`, `D` is an ellipse and the orthic incircle is
completely invariant across `P(S, D)`. -/
theorem poncelet_orthic_incircle_invariant_of_focus {D : CentralConic}
    {S : EuclideanGeometry.Sphere Plane} {T₀ : Affine.Triangle ℝ Plane}
    (hT₀ : IsInPonceletFamily S D T₀) (hacute₀ : IsAcuteTriangle T₀)
    (hOF : D.IsFocus S.center) :
    D.IsEllipse ∧
    ∀ T : Affine.Triangle ℝ Plane, IsInPonceletFamily S D T →
      ∃ ha : IsAcuteTriangle T,
        (orthicTriangle ha.isOblique).insphere =
          { center := Equiv.pointReflection D.center S.center
            radius := (S.radius ^ 2 - 4 * D.linearEccentricity ^ 2) / (4 * S.radius) } := by
  have hOF₀ : D.IsFocus T₀.circumcenter := by rwa [poncelet_circumcenter_eq hT₀]
  have he := ((semiAxes_of_circumscribed_focus ((isInPonceletFamily_iff S D T₀).mp hT₀).2
    hOF₀).2.2.1).mp hacute₀
  refine ⟨he, fun T hT ↦ ?_⟩
  have hOF' : D.IsFocus T.circumcenter := by rwa [poncelet_circumcenter_eq hT]
  have ha : IsAcuteTriangle T :=
    ((semiAxes_of_circumscribed_focus ((isInPonceletFamily_iff S D T).mp hT).2 hOF').2.2.1).mpr he
  refine ⟨ha, ?_⟩
  ext
  · rw [Affine.Simplex.insphere_center, orthic_incenter_eq_orthocenter ha,
      poncelet_orthocenter_eq_other_focus hT hOF rfl]
  · have hd := dist_circumcenter_orthocenter_of_focus ((isInPonceletFamily_iff S D T).mp hT).2 hOF'
    rw [Affine.Simplex.insphere_radius, (orthic_inradius_acute ha).2, hd,
      poncelet_circumradius_eq hT]; ring

/-- When `T` is acute with `T.circumcenter = D.center`, `r_H = a b / (a + b)`. -/
theorem orthic_inradius_of_center {D : CentralConic} {T : Affine.Triangle ℝ Plane}
    (hT : IsCircumscribed T D) (hOD : T.circumcenter = D.center) (ha : IsAcuteTriangle T) :
    (orthicTriangle ha.isOblique).inradius =
      D.semiMajor * D.semiMinor / (D.semiMajor + D.semiMinor) := by
  obtain ⟨ha_eq, hb_eq, hac, _⟩ := semiAxes_of_circumscribed_center hT hOD
  have hcR := hac.mp ha; have hR := circumradius_pos T
  rw [abs_of_pos (by nlinarith [D.linearEccentricity_nonneg])] at hb_eq
  rw [(orthic_inradius_acute ha).2, dist_circumcenter_orthocenter_of_center hT hOD, ha_eq, hb_eq]
  have hden : (T.circumradius ^ 2 + D.linearEccentricity ^ 2) / (2 * T.circumradius) +
      (T.circumradius ^ 2 - D.linearEccentricity ^ 2) / (2 * T.circumradius) ≠ 0 := by
    rw [← add_div, show T.circumradius ^ 2 + D.linearEccentricity ^ 2 +
      (T.circumradius ^ 2 - D.linearEccentricity ^ 2) = 2 * T.circumradius ^ 2 by ring]
    positivity
  field_simp [hR.ne', hden]; ring

/-- When `T` is acute with `D.IsFocus T.circumcenter`, `r_H = b^2 / (2 a)`. -/
theorem orthic_inradius_of_focus {D : CentralConic} {T : Affine.Triangle ℝ Plane}
    (hT : IsCircumscribed T D) (hOF : D.IsFocus T.circumcenter) (ha : IsAcuteTriangle T) :
    (orthicTriangle ha.isOblique).inradius = D.semiMinor ^ 2 / (2 * D.semiMajor) := by
  obtain ⟨hR_eq, hb_eq, hac, _⟩ := semiAxes_of_circumscribed_focus hT hOF
  rw [CentralConic.conicSign_of_isEllipse (hac.mp ha)] at hb_eq
  rw [(orthic_inradius_acute ha).2, dist_circumcenter_orthocenter_of_focus hT hOF, hR_eq]
  field_simp [D.semiMajor_pos.ne']
  rw [show D.linearEccentricity ^ 2 = D.semiMajor ^ 2 - D.semiMinor ^ 2 by linarith]; ring


end OrthicIncircleAndInverse

end Papers.arxiv_2603_28822
