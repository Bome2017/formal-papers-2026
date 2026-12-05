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

public import Papers.arxiv_2603_28822.TangentialAndSequences
public import Papers.arxiv_2603_28822.AngleAndOrthicInvariants

/-!
# Tangential Triangle Invariants in Poncelet Families (Section 5.2 & Section 6.1)

Formalizes Theorems `thm:5.8`--`thm:5.10`, Corollaries `cor:5.18`--`cor:5.20` (with counterexamples
and repaired hypotheses for `cor:5.18` and `cor:5.20`), and the unnamed circumellipse semi-axis
corollary after `cor:6.1` of `arXiv:2603.28822v1` under standard Lean axioms (`0` megatheorems).

## Main declarations

* `tangentialPoints_sub_circumcenter_eq_smul_orthocenter_sub`: universal formula expressing each
  tangential vertex offset in terms of `T.orthocenter - T.points i`.
* `poncelet_tangential_circumsphere_invariant_of_focus` (`thm:5.8`),
  `tangentialPoints_standard_of_focus`, and `poncelet_tangential_circumsphere_standard_of_focus`
  (`eq:5.11`): invariance and explicit equation of the tangential circumcircle in the focus case.
* `tangential_circumcenter_of_focus`, `tangential_circumradius_of_focus`, and
  `tangential_circumcenter_standard_of_focus` (`cor:5.19`): semi-axis formulas for the tangential
  circumcenter and circumradius in the focus case.
* `poncelet_tangential_inverse_of_focus` (`cor:5.18`, repaired),
  `poncelet_tangential_inverse_fails_of_center`, and
  `poncelet_tangential_inverse_counterexample_exists`: inverse theorem in the focus case and
  disproof of the center-case source statement.
* `poncelet_tangential_circumradius_of_center`,
  `poncelet_tangential_circumcircles_congruent_of_center`, and `tangentialPoints_standard_of_center`
  (`thm:5.9`): congruence of tangential circumcircles in the center case.
* `tangentialCircumellipse`, `poncelet_tangential_circumellipse_of_center` (`thm:5.10`),
  `poncelet_tangential_circumellipse_standard_of_center` (`eq:5.12`),
  `tangential_circumellipse_semiAxes_of_center_acute`, and
  `tangential_circumellipse_semiAxes_of_center_obtuse` (unnamed corollary after `cor:6.1`):
  invariant concentric circumellipse of tangential triangles in the center case.
* `tangential_circumradius_of_center_acute`, `tangential_circumradius_of_center_obtuse`
  (`cor:5.20`, repaired), `tangential_circumradius_ne_cor_5_20_of_focus`, and
  `cor_5_20_fails_of_focus`: semi-axis tangential circumradius formula in the center case and
  counterexample under the literal focus-case hypothesis.

## Source correspondence

* `main.tex` (`arXiv:2603.28822v1`), Section 5.2
  (`\label{thm:5.8}`,
  lines 1116–1220) and Section 6.1 (unnamed corollary after `\label{cor:6.1}`, lines 1280–1285).
-/

public section

namespace Papers.arxiv_2603_28822

open scoped RealInnerProductSpace Affine EuclideanGeometry
open Polynomial

/-! ### Universal Tangential-Orthocenter Formulas & Auxiliary Geometry -/

section Helpers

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

private lemma orthocenter_sub_vertex_eq (T : Affine.Triangle ℝ Plane) (i : Fin 3) :
    T.orthocenter - T.points i =
      (T.points (cycJ i) - T.circumcenter) + (T.points (cycK i) - T.circumcenter) := by
  have hH := orthocenter_sub_circumcenter_eq T
  have hsplit : T.orthocenter - T.points i =
      (T.orthocenter - T.circumcenter) - (T.points i - T.circumcenter) := by abel
  rw [hsplit, hH]
  fin_cases i <;> dsimp [cycJ, cycK] <;> abel

private lemma standardConic_eq_conicAt' {α β : ℝ} (hα : 0 < α) (hβ : β ≠ 0) :
    CentralConic.standardConic α β hα hβ = CentralConic.conicAt 0 α β hα hβ :=
  CentralConic.ext_locus (by
    ext p
    rw [CentralConic.mem_standardConic_locus_iff, CentralConic.mem_conicAt_locus_iff]
    simp)

private lemma standardConic_invQuadForm' {α β : ℝ} (hα : 0 < α) (hβ : β ≠ 0) :
    (CentralConic.standardConic α β hα hβ).invQuadForm = Matrix.of ![![α, 0], ![0, β]] := by
  rw [standardConic_eq_conicAt']; exact CentralConic.conicAt_invQuadForm 0 hα hβ

private lemma standardConic_alpha' {α β : ℝ} (hα : 0 < α) (hβ : β ≠ 0) (hβα : β ≤ α) :
    (CentralConic.standardConic α β hα hβ).alpha = α := by
  rw [standardConic_eq_conicAt']; exact CentralConic.conicAt_alpha 0 hα hβ hβα

private lemma standardConic_beta' {α β : ℝ} (hα : 0 < α) (hβ : β ≠ 0) (hβα : β ≤ α) :
    (CentralConic.standardConic α β hα hβ).beta = β := by
  rw [standardConic_eq_conicAt']; exact CentralConic.conicAt_beta 0 hα hβ hβα

/-- Focus criterion for a standard-form central conic `CentralConic.standardConic α β`. -/
theorem tangential_standardConic_isFocus {α β c : ℝ} (hα : 0 < α) (hβ : β ≠ 0)
    (hc : c ^ 2 = α - β) :
    (CentralConic.standardConic α β hα hβ).IsFocus (pt c 0) := by
  rw [CentralConic.isFocus_iff, CentralConic.standardConic_center, standardConic_invQuadForm']
  simp [hc]

private lemma finrank_line_eq_one {p q : Plane} (hpq : p ≠ q) :
    Module.finrank ℝ line[ℝ, p, q].direction = 1 := by
  rw [direction_affineSpan, vectorSpan_pair]
  exact finrank_span_singleton (vsub_ne_zero.mpr hpq)

private lemma tangentialPoints_ne_circumcenter' {T : Affine.Triangle ℝ Plane}
    (hob : IsObliqueTriangle T) (i : Fin 3) :
    tangentialPoints T i ≠ T.circumcenter := by
  set O := T.circumcenter
  set R := T.circumradius
  set u := T.points (cycJ i) - O
  set v := T.points (cycK i) - O
  set d := u 0 * v 1 - u 1 * v 0
  have hu2 : u 0 ^ 2 + u 1 ^ 2 = R ^ 2 := by
    have h := inner_vertex_sub_circumcenter_self T (cycJ i)
    rw [inner_plane_eq] at h; nlinarith
  have hv2 : v 0 ^ 2 + v 1 ^ 2 = R ^ 2 := by
    have h := inner_vertex_sub_circumcenter_self T (cycK i)
    rw [inner_plane_eq] at h; nlinarith
  have hd : d ≠ 0 := by
    intro hd0
    have hlag : (u 0 * v 0 + u 1 * v 1) ^ 2 = (R ^ 2) ^ 2 := by
      have h1 : (u 0 * v 0 + u 1 * v 1) ^ 2 + d ^ 2 =
          (u 0 ^ 2 + u 1 ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by dsimp [d]; ring
      rw [hd0, hu2, hv2] at h1; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hlag with hpos | hneg
    · have hsub : (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 = 0 := by linarith
      have huv : u = v := plane_ext
        (by nlinarith [sq_nonneg (u 0 - v 0), sq_nonneg (u 1 - v 1)])
        (by nlinarith [sq_nonneg (u 0 - v 0), sq_nonneg (u 1 - v 1)])
      exact vertices_ne T (cycJ_ne_cycK i) (sub_left_inj.mp huv)
    · have hadd : (u 0 + v 0) ^ 2 + (u 1 + v 1) ^ 2 = 0 := by linarith
      have huv : v = -u := plane_ext
        (by simp only [PiLp.neg_apply]; nlinarith [sq_nonneg (u 0 + v 0), sq_nonneg (u 1 + v 1)])
        (by simp only [PiLp.neg_apply]; nlinarith [sq_nonneg (u 0 + v 0), sq_nonneg (u 1 + v 1)])
      set w := T.points i - O
      have hinner : ⟪T.points (cycJ i) - T.points i, T.points (cycK i) - T.points i⟫ = 0 := by
        have h1 : T.points (cycJ i) - T.points i = u - w := by dsimp [u, w]; abel
        have h2 : T.points (cycK i) - T.points i = -(u + w) := by
          rw [show T.points (cycK i) - T.points i = v - w by dsimp [v, w]; abel, huv]; abel
        rw [h1, h2, inner_neg_right, inner_sub_left, inner_add_right, inner_add_right,
          real_inner_comm w u, inner_vertex_sub_circumcenter_self T (cycJ i),
          inner_vertex_sub_circumcenter_self T i]
        ring
      have hcos : Real.cos (interiorAngle T i) = 0 := by
        have h1 : ⟪T.points (cycJ i) - T.points i, T.points (cycK i) - T.points i⟫ = 0 := hinner
        fin_cases i <;> rw [cos_interiorAngle_eq_inner] <;> simp only [cycJ, cycK] at h1 <;>
          simp only [h1, zero_div]
      exact (isObliqueTriangle_iff T).mp hob i
        ((cos_eq_zero_iff_eq_pi_div_two (interiorAngle_pos T i) (interiorAngle_lt_pi T i)).mp hcos)
  intro h
  rw [tangentialPoints_def] at h
  have hpt : pt (R ^ 2 * (v 1 - u 1) / d) (R ^ 2 * (u 0 - v 0) / d) = 0 := by
    refine add_left_cancel (a := O) ?_
    rw [add_zero]
    fin_cases i <;> exact h
  have hR_ne : R ≠ 0 := (circumradius_pos T).ne'
  have h0 := congr_arg (fun p : Plane ↦ p 0) hpt
  have h1 := congr_arg (fun p : Plane ↦ p 1) hpt
  simp only [pt_apply_zero, pt_apply_one, PiLp.zero_apply, div_eq_zero_iff, mul_eq_zero,
    pow_eq_zero_iff (by norm_num : 2 ≠ 0), hR_ne, false_or, hd, or_false] at h0 h1
  exact vertices_ne T (cycJ_ne_cycK i).symm
    (sub_left_inj.mp (plane_ext (sub_eq_zero.mp h1).symm (sub_eq_zero.mp h0)))

private lemma inner_vertex_tangentialPoints {T : Affine.Triangle ℝ Plane}
    (hob : IsObliqueTriangle T) {i j : Fin 3} (hji : j ≠ i) :
    ⟪T.points j - T.circumcenter, tangentialPoints T i - T.circumcenter⟫ = T.circumradius ^ 2 := by
  have hmem : T.points j ∈ T.circumsphere.polar (tangentialPoints T i) := by
    rw [tangentialPoints_polar_eq_sideline hob i, sideline_def]
    exact subset_affineSpan ℝ _ ⟨j, hji, rfl⟩
  rw [EuclideanGeometry.Sphere.mem_polar_iff_inner, Affine.Simplex.circumsphere_center,
    Affine.Simplex.circumsphere_radius, vsub_eq_sub, vsub_eq_sub] at hmem
  exact (hmem.resolve_left (circumradius_pos T).ne').resolve_left
    (tangentialPoints_ne_circumcenter' hob i)

/-- Universal vector formula expressing the tangential vertex offset `tangentialPoints T i - O`
in terms of `T.orthocenter - T.points i`. -/
theorem tangentialPoints_sub_circumcenter_eq_smul_orthocenter_sub
    {T : Affine.Triangle ℝ Plane} (hob : IsObliqueTriangle T) (i : Fin 3) :
    tangentialPoints T i - T.circumcenter =
      (2 * T.circumradius ^ 2 / ‖T.orthocenter - T.points i‖ ^ 2) •
        (T.orthocenter - T.points i) := by
  set O := T.circumcenter
  set R := T.circumradius
  set u := T.points (cycJ i) - O
  set v := T.points (cycK i) - O
  set t := tangentialPoints T i - O
  have hji : cycJ i ≠ i := by fin_cases i <;> decide
  have hki : cycK i ≠ i := by fin_cases i <;> decide
  have hut : ⟪u, t⟫ = R ^ 2 := inner_vertex_tangentialPoints hob hji
  have hvt : ⟪v, t⟫ = R ^ 2 := inner_vertex_tangentialPoints hob hki
  have huv_eq : T.orthocenter - T.points i = u + v := orthocenter_sub_vertex_eq T i
  rw [huv_eq]
  have hsum_t : ⟪u + v, t⟫ = 2 * R ^ 2 := by rw [inner_add_left, hut, hvt]; ring
  have hsum_ne : u + v ≠ 0 := by
    intro h0
    rw [h0, inner_zero_left] at hsum_t
    linarith [sq_pos_of_pos (circumradius_pos T)]
  have hnorm_pos : 0 < ‖u + v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hsum_ne)
  have hdiff_t : ⟪u - v, t⟫ = 0 := by rw [inner_sub_left, hut, hvt, sub_self]
  have hdiff_sum : ⟪u - v, u + v⟫ = 0 := by
    rw [inner_sub_left, inner_add_right, inner_add_right, real_inner_comm v u,
      inner_vertex_sub_circumcenter_self T (cycJ i),
      inner_vertex_sub_circumcenter_self T (cycK i)]
    ring
  have hdiff_ne : u - v ≠ 0 :=
    sub_ne_zero.mpr (fun h ↦ vertices_ne T (cycJ_ne_cycK i) (sub_left_inj.mp h))
  rw [inner_plane_eq] at hdiff_t hdiff_sum hsum_t
  have hnorm_uv : (u + v) 0 * (u + v) 0 + (u + v) 1 * (u + v) 1 = ‖u + v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_plane_eq]
  have hdet : t 0 * (u + v) 1 - t 1 * (u + v) 0 = 0 := by
    have hd0 : (u - v) 0 ≠ 0 ∨ (u - v) 1 ≠ 0 := by
      by_contra h; push Not at h; exact hdiff_ne (plane_ext h.1 h.2)
    rcases hd0 with h0 | h1
    · exact mul_left_cancel₀ h0 (by linear_combination (u + v) 1 * hdiff_t - t 1 * hdiff_sum)
    · exact mul_left_cancel₀ h1 (by linear_combination t 0 * hdiff_sum - (u + v) 0 * hdiff_t)
  apply plane_ext
  · simp only [PiLp.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, eq_div_iff hnorm_pos.ne']
    linear_combination -t 0 * hnorm_uv + (u + v) 0 * hsum_t + (u + v) 1 * hdet
  · simp only [PiLp.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, eq_div_iff hnorm_pos.ne']
    linear_combination -t 1 * hnorm_uv + (u + v) 1 * hsum_t - (u + v) 0 * hdet

private lemma orthocenter_sub_vertex_ne_zero {T : Affine.Triangle ℝ Plane}
    (hob : IsObliqueTriangle T) (i : Fin 3) : T.orthocenter - T.points i ≠ 0 := by
  intro h0
  have h := tangentialPoints_sub_circumcenter_eq_smul_orthocenter_sub hob i
  rw [h0, smul_zero] at h
  exact tangentialPoints_ne_circumcenter' hob i (sub_eq_zero.mp h)

private lemma toC_tangentialPoints_sub_circumcenter_eq {T : Affine.Triangle ℝ Plane}
    (hob : IsObliqueTriangle T) (i : Fin 3) :
    toC (tangentialPoints T i - T.circumcenter) =
      2 * (T.circumradius : ℂ) ^ 2 / star (toC (T.orthocenter - T.points i)) := by
  have hne : T.orthocenter - T.points i ≠ 0 := orthocenter_sub_vertex_ne_zero hob i
  have hw_ne : toC (T.orthocenter - T.points i) ≠ 0 :=
    fun h ↦ hne (toC_inj (h.trans toC_zero.symm))
  have hstar_ne : star (toC (T.orthocenter - T.points i)) ≠ 0 := star_ne_zero.mpr hw_ne
  rw [tangentialPoints_sub_circumcenter_eq_smul_orthocenter_sub hob i, toC_smul]
  have hnorm_c : (‖T.orthocenter - T.points i‖ : ℂ) ^ 2 =
      toC (T.orthocenter - T.points i) * star (toC (T.orthocenter - T.points i)) :=
    (toC_mul_star _).symm
  push_cast
  rw [hnorm_c]
  field_simp [hw_ne, hstar_ne]

/-- A line `{x | ⟪x - O, v⟫ = c}` (`v ≠ 0`) intersects a circle `C` in at most two points. -/
private lemma line_inter_sphere_subset_pair {C : EuclideanGeometry.Sphere Plane}
    {O v a b x : Plane} (hv : v ≠ 0) (hab : a ≠ b) (c : ℝ)
    (haL : ⟪a - O, v⟫ = c) (hbL : ⟪b - O, v⟫ = c) (hxL : ⟪x - O, v⟫ = c)
    (haC : a ∈ C) (hbC : b ∈ C) (hxC : x ∈ C) : x = a ∨ x = b := by
  have hba_orth : ⟪b - a, v⟫ = 0 := by
    rw [show b - a = (b - O) - (a - O) by abel, inner_sub_left, hbL, haL, sub_self]
  have hxa_orth : ⟪x - a, v⟫ = 0 := by
    rw [show x - a = (x - O) - (a - O) by abel, inner_sub_left, hxL, haL, sub_self]
  rw [inner_plane_eq] at hba_orth hxa_orth
  have hdet : (x - a) 0 * (b - a) 1 - (x - a) 1 * (b - a) 0 = 0 := by
    have hv0 : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h; push Not at h; exact hv (plane_ext h.1 h.2)
    rcases hv0 with h0 | h1
    · exact mul_left_cancel₀ h0 (by linear_combination (b - a) 1 * hxa_orth - (x - a) 1 * hba_orth)
    · exact mul_left_cancel₀ h1 (by linear_combination (x - a) 0 * hba_orth - (b - a) 0 * hxa_orth)
  have hba_ne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hnorm_pos : 0 < ‖b - a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hba_ne)
  set t := ⟪x - a, b - a⟫ / ‖b - a‖ ^ 2
  have hcol : x - a = t • (b - a) := by
    have hnorm_ba : (b - a) 0 * (b - a) 0 + (b - a) 1 * (b - a) 1 = ‖b - a‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_plane_eq]
    have hinner_xa : (x - a) 0 * (b - a) 0 + (x - a) 1 * (b - a) 1 = ⟪x - a, b - a⟫ :=
      (inner_plane_eq _ _).symm
    apply plane_ext
    · simp only [PiLp.smul_apply, smul_eq_mul, t]
      rw [div_mul_eq_mul_div, eq_div_iff hnorm_pos.ne']
      linear_combination -(x - a) 0 * hnorm_ba + (b - a) 0 * hinner_xa + (b - a) 1 * hdet
    · simp only [PiLp.smul_apply, smul_eq_mul, t]
      rw [div_mul_eq_mul_div, eq_div_iff hnorm_pos.ne']
      linear_combination -(x - a) 1 * hnorm_ba + (b - a) 1 * hinner_xa - (b - a) 0 * hdet
  have hdist_sq (p : Plane) (hp : p ∈ C) : ‖p - C.center‖ ^ 2 = C.radius ^ 2 := by
    rw [← dist_eq_norm, EuclideanGeometry.mem_sphere.mp hp]
  have ha2 := hdist_sq a haC
  have hb2 := hdist_sq b hbC
  have hx2 := hdist_sq x hxC
  have hcomm : ⟪b - a, a - C.center⟫ = ⟪a - C.center, b - a⟫ := real_inner_comm _ _
  have hba_inner : 2 * ⟪a - C.center, b - a⟫ + ‖b - a‖ ^ 2 = 0 := by
    have hsplit : b - C.center = (a - C.center) + (b - a) := by abel
    rw [hsplit, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      hcomm, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ha2] at hb2
    linarith
  have hx_expand : 2 * t * ⟪a - C.center, b - a⟫ + t ^ 2 * ‖b - a‖ ^ 2 = 0 := by
    have hsplit : x - C.center = (a - C.center) + t • (b - a) := by rw [← hcol]; abel
    rw [hsplit, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
      hcomm, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ha2] at hx2
    linarith
  have ht_eq : t * (t - 1) * ‖b - a‖ ^ 2 = 0 := by linear_combination hx_expand - t * hba_inner
  rcases mul_eq_zero.mp ((mul_eq_zero.mp ht_eq).resolve_right hnorm_pos.ne') with ht0 | ht1
  · left; rw [ht0, zero_smul] at hcol; exact sub_eq_zero.mp hcol
  · right
    have ht1' : t = 1 := sub_eq_zero.mp ht1
    rw [ht1', one_smul] at hcol
    exact sub_left_inj.mp hcol

private lemma isInPonceletFamily_reindex' {S : EuclideanGeometry.Sphere Plane} {D : CentralConic}
    {T : Affine.Triangle ℝ Plane} (hT : IsInPonceletFamily S D T) (σ : Equiv.Perm (Fin 3)) :
    IsInPonceletFamily S D (T.reindex σ) := by
  rw [isInPonceletFamily_iff] at hT ⊢
  refine ⟨by rw [Affine.Simplex.circumsphere_reindex, hT.1], ?_⟩
  rw [isCircumscribed_iff] at hT ⊢
  intro i
  have hsid : sideline (T.reindex σ) i = sideline T (σ.symm i) := by
    rw [sideline_def, sideline_def]
    congr 1; ext p
    simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff,
      Affine.Simplex.reindex_points, Function.comp_apply]
    exact ⟨fun ⟨j, hj, hp⟩ ↦ ⟨σ.symm j, fun h ↦ hj (σ.symm.injective h), hp⟩,
      fun ⟨j, hj, hp⟩ ↦ ⟨σ j, fun h ↦ hj (by rw [← h, Equiv.symm_apply_apply]),
        by simpa using hp⟩⟩
  rw [hsid]; exact hT.2 (σ.symm i)

end Helpers

/-! ### Theorem 5.8 and Corollary 5.19 (Focus Case) -/

section FocusCase

/-- Coordinate-free formula for the circumcenter of the tangential triangle when a focus of `D`
coincides with `T.circumcenter`. -/
theorem tangential_circumcenter_of_focus {D : CentralConic} {T : Affine.Triangle ℝ Plane}
    (hT : IsCircumscribed T D) (hOF : D.IsFocus T.circumcenter) :
    (tangentialTriangle (isOblique_of_circumscribed_focus hT hOF)).circumcenter =
      D.center +
        ((4 * D.semiMajor ^ 2 + D.conicSign * D.semiMinor ^ 2) /
          (D.conicSign * D.semiMinor ^ 2)) • (T.circumcenter - D.center) := by
  have hob := isOblique_of_circumscribed_focus hT hOF
  have hH_eq : T.orthocenter = Equiv.pointReflection D.center T.circumcenter :=
    poncelet_orthocenter_eq_other_focus (isInPonceletFamily_self hT) hOF rfl
  obtain ⟨hR, hcb, _, _⟩ := semiAxes_of_circumscribed_focus hT hOF
  have hd : dist T.circumcenter T.orthocenter = 2 * D.linearEccentricity :=
    dist_circumcenter_orthocenter_of_focus hT hOF
  have hdenom : T.circumradius ^ 2 - dist T.circumcenter T.orthocenter ^ 2 =
      4 * (D.conicSign * D.semiMinor ^ 2) := by
    rw [hR, hd]; linarith
  have hH_sub : T.orthocenter - T.circumcenter = (-2 : ℝ) • (T.circumcenter - D.center) := by
    rw [hH_eq, Equiv.pointReflection_apply, vsub_eq_sub, vadd_eq_add]
    ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hcb_ne : D.conicSign * D.semiMinor ^ 2 ≠ 0 := by
    rw [D.conicSign_mul_semiMinor_sq]; exact D.beta_ne_zero
  have hcs_ne : D.conicSign ≠ 0 := left_ne_zero_of_mul hcb_ne
  rw [tangentialTriangle_circumcenter hob, hdenom, hH_sub, hR]
  ext i
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [hcs_ne, D.semiMinor_pos.ne']
  ring

/-- Corollary `cor:5.19` (circumradius): when `T` is circumscribed about `D` with a focus at
`T.circumcenter`, the circumradius of the tangential triangle equals `4 a^3 / b^2`. -/
theorem tangential_circumradius_of_focus {D : CentralConic} {T : Affine.Triangle ℝ Plane}
    (hT : IsCircumscribed T D) (hOF : D.IsFocus T.circumcenter) :
    (tangentialTriangle (isOblique_of_circumscribed_focus hT hOF)).circumradius =
      4 * D.semiMajor ^ 3 / D.semiMinor ^ 2 := by
  have hob := isOblique_of_circumscribed_focus hT hOF
  obtain ⟨hR, hcb, _, _⟩ := semiAxes_of_circumscribed_focus hT hOF
  have hd : dist T.circumcenter T.orthocenter = 2 * D.linearEccentricity :=
    dist_circumcenter_orthocenter_of_focus hT hOF
  have hdenom : T.circumradius ^ 2 - dist T.circumcenter T.orthocenter ^ 2 =
      4 * D.conicSign * D.semiMinor ^ 2 := by
    rw [hR, hd]; linarith
  have habs_sign : |D.conicSign| = 1 := by
    rcases D.isEllipse_or_isHyperbola with he | hh
    · rw [CentralConic.conicSign_of_isEllipse he, abs_one]
    · rw [CentralConic.conicSign_of_isHyperbola hh, abs_neg, abs_one]
  rw [tangentialTriangle_circumradius hob, hdenom, hR, abs_mul, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 4), habs_sign, mul_one,
    abs_of_pos (sq_pos_of_pos D.semiMinor_pos)]
  field_simp [D.semiMinor_pos.ne']
  ring

/-- Theorem `thm:5.8` (coordinate-free): if a focus of `D` coincides with `S.center`, all
tangential triangles of triangles in `P(S, D)` share a common circumcircle. -/
theorem poncelet_tangential_circumsphere_invariant_of_focus
    {S : EuclideanGeometry.Sphere Plane} {D : CentralConic}
    {T₁ T₂ : Affine.Triangle ℝ Plane}
    (hF : D.IsFocus S.center)
    (h1 : IsInPonceletFamily S D T₁) (h2 : IsInPonceletFamily S D T₂) :
    (tangentialTriangle
      (isOblique_of_circumscribed_focus ((isInPonceletFamily_iff _ _ _).mp h1).2
        (poncelet_circumcenter_eq h1 ▸ hF))).circumsphere =
    (tangentialTriangle
      (isOblique_of_circumscribed_focus ((isInPonceletFamily_iff _ _ _).mp h2).2
        (poncelet_circumcenter_eq h2 ▸ hF))).circumsphere := by
  have hOF₁ : D.IsFocus T₁.circumcenter := poncelet_circumcenter_eq h1 ▸ hF
  have hOF₂ : D.IsFocus T₂.circumcenter := poncelet_circumcenter_eq h2 ▸ hF
  have hc₁ : IsCircumscribed T₁ D := ((isInPonceletFamily_iff _ _ _).mp h1).2
  have hc₂ : IsCircumscribed T₂ D := ((isInPonceletFamily_iff _ _ _).mp h2).2
  refine EuclideanGeometry.Sphere.ext ?_ ?_
  · rw [Affine.Simplex.circumsphere_center, Affine.Simplex.circumsphere_center,
      tangential_circumcenter_of_focus hc₁ hOF₁, tangential_circumcenter_of_focus hc₂ hOF₂,
      poncelet_circumcenter_eq h1, poncelet_circumcenter_eq h2]
  · rw [Affine.Simplex.circumsphere_radius, Affine.Simplex.circumsphere_radius,
      tangential_circumradius_of_focus hc₁ hOF₁, tangential_circumradius_of_focus hc₂ hOF₂]

/-- Vertex coordinate formula in the proof of Theorem `thm:5.8` (`main.tex:1126`):
for `S = { center := pt c 0, radius := R }` and `D = standardConic (R^2 / 4) (R^2 / 4 - c^2)`,
`T_i = (c - 2 R^2 (x_i + c) / (R^2 + 4 c x_i), -2 R^2 y_i / (R^2 + 4 c x_i))`. -/
theorem tangentialPoints_standard_of_focus {R c : ℝ} (hR : 0 < R) (hRc : R ^ 2 ≠ 4 * c ^ 2)
    {T : Affine.Triangle ℝ Plane}
    (hT : IsInPonceletFamily { center := pt c 0, radius := R }
      (CentralConic.standardConic (R ^ 2 / 4) (R ^ 2 / 4 - c ^ 2)
        (by positivity) (by intro h; apply hRc; linarith)) T) (i : Fin 3) :
    tangentialPoints T i =
      pt (c - 2 * R ^ 2 * (T.points i 0 + c) / (R ^ 2 + 4 * c * T.points i 0))
        (-2 * R ^ 2 * T.points i 1 / (R ^ 2 + 4 * c * T.points i 0)) := by
  set D := CentralConic.standardConic (R ^ 2 / 4) (R ^ 2 / 4 - c ^ 2)
    (by positivity) (by intro h; apply hRc; linarith)
  have hF : D.IsFocus (pt c 0) := tangential_standardConic_isFocus _ _ (by ring)
  have hO : T.circumcenter = pt c 0 := poncelet_circumcenter_eq hT
  have hRad : T.circumradius = R := poncelet_circumradius_eq hT
  have hob : IsObliqueTriangle T :=
    isOblique_of_circumscribed_focus ((isInPonceletFamily_iff _ _ _).mp hT).2 (hO ▸ hF)
  have hH : T.orthocenter = pt (-c) 0 := by
    have h1 := poncelet_orthocenter_eq_other_focus hT hF rfl
    rw [CentralConic.standardConic_center, Equiv.pointReflection_apply, vsub_eq_sub, vadd_eq_add]
      at h1
    rw [h1]; apply plane_ext <;> simp
  have hsub := tangentialPoints_sub_circumcenter_eq_smul_orthocenter_sub hob i
  have hnorm_A : (T.points i 0 - c) ^ 2 + T.points i 1 ^ 2 = R ^ 2 := by
    have hdist : dist (T.points i) (pt c 0) = R := by
      rw [← hO, ← hRad]; exact T.dist_circumcenter_eq_circumradius i
    have hsq := congr_arg (· ^ 2) hdist
    rw [dist_sq_plane_eq] at hsq
    simpa [pt_apply_zero, pt_apply_one] using hsq
  have hnorm_HA : ‖T.orthocenter - T.points i‖ ^ 2 = R ^ 2 + 4 * c * T.points i 0 := by
    rw [← real_inner_self_eq_norm_sq, inner_plane_eq, hH]
    simp only [PiLp.sub_apply, pt_apply_zero, pt_apply_one]
    linarith
  rw [hO, hRad, hnorm_HA, hH] at hsub
  have h0 := congr_arg (fun p : Plane ↦ p 0) hsub
  have h1 := congr_arg (fun p : Plane ↦ p 1) hsub
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, pt_apply_zero, pt_apply_one] at h0 h1
  apply plane_ext
  · simp only [pt_apply_zero]; linarith [show 2 * R ^ 2 / (R ^ 2 + 4 * c * T.points i 0) *
      (-c - T.points i 0) = -(2 * R ^ 2 * (T.points i 0 + c) / (R ^ 2 + 4 * c * T.points i 0)) by
      ring]
  · simp only [pt_apply_one]; linarith [show 2 * R ^ 2 / (R ^ 2 + 4 * c * T.points i 0) *
      (0 - T.points i 1) = -2 * R ^ 2 * T.points i 1 / (R ^ 2 + 4 * c * T.points i 0) by ring]

/-- Theorem `thm:5.8` standard-form circumcircle (`eq:5.11`): for `S = { center := pt c 0,
radius := R }` and `D = standardConic (R^2 / 4) (R^2 / 4 - c^2)`, the tangential triangle has
circumcenter `(c (5 R^2 - 4 c^2) / (R^2 - 4 c^2), 0)` and circumradius `2 R^3 / |R^2 - 4 c^2|`. -/
theorem poncelet_tangential_circumsphere_standard_of_focus {R c : ℝ} (hR : 0 < R)
    (hRc : R ^ 2 ≠ 4 * c ^ 2) {T : Affine.Triangle ℝ Plane}
    (hT : IsInPonceletFamily { center := pt c 0, radius := R }
      (CentralConic.standardConic (R ^ 2 / 4) (R ^ 2 / 4 - c ^ 2)
        (by positivity) (by intro h; apply hRc; linarith)) T) :
    let D := CentralConic.standardConic (R ^ 2 / 4) (R ^ 2 / 4 - c ^ 2)
      (by positivity) (by intro h; apply hRc; linarith)
    let hob : IsObliqueTriangle T :=
      isOblique_of_circumscribed_focus ((isInPonceletFamily_iff _ _ _).mp hT).2
        ((show T.circumcenter = pt c 0 from poncelet_circumcenter_eq hT) ▸
          (tangential_standardConic_isFocus _ _ (by ring) : D.IsFocus (pt c 0)))
    (tangentialTriangle hob).circumcenter = pt (c * (5 * R ^ 2 - 4 * c ^ 2) / (R ^ 2 - 4 * c ^ 2)) 0
      ∧ (tangentialTriangle hob).circumradius = 2 * R ^ 3 / |R ^ 2 - 4 * c ^ 2| := by
  intro D hob
  have hF : D.IsFocus (pt c 0) := tangential_standardConic_isFocus _ _ (by ring)
  have hO : T.circumcenter = pt c 0 := poncelet_circumcenter_eq hT
  have hRad : T.circumradius = R := poncelet_circumradius_eq hT
  have hH : T.orthocenter = pt (-c) 0 := by
    have h1 := poncelet_orthocenter_eq_other_focus hT hF rfl
    rw [CentralConic.standardConic_center, Equiv.pointReflection_apply, vsub_eq_sub, vadd_eq_add]
      at h1
    rw [h1]; apply plane_ext <;> simp
  have hd2 : dist T.circumcenter T.orthocenter ^ 2 = 4 * c ^ 2 := by
    rw [hO, hH, dist_sq_plane_eq]; simp; ring
  have hdenom : R ^ 2 - 4 * c ^ 2 ≠ 0 := sub_ne_zero.mpr hRc
  constructor
  · rw [tangentialTriangle_circumcenter hob, hd2, hO, hRad, hH]
    apply plane_ext <;> simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, pt_apply_zero,
      pt_apply_one]
    · have hmul : (R ^ 2 - 4 * c ^ 2) * (R ^ 2 - 4 * c ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hdenom
      linear_combination -c * hmul
    · ring
  · rw [tangentialTriangle_circumradius hob, hd2, hRad]

/-- Corollary `cor:5.19` (standard-form circumcenter): under the standard-form assumptions of
Theorem `thm:5.8` with `0 ≤ c`, the tangential circumcenter is
`((4 a^2 + ε b^2) / (ε b^2) * √(a^2 - ε b^2), 0)`. -/
theorem tangential_circumcenter_standard_of_focus {R c : ℝ} (hR : 0 < R) (hc : 0 ≤ c)
    (hRc : R ^ 2 ≠ 4 * c ^ 2) {T : Affine.Triangle ℝ Plane}
    (hT : IsInPonceletFamily { center := pt c 0, radius := R }
      (CentralConic.standardConic (R ^ 2 / 4) (R ^ 2 / 4 - c ^ 2)
        (by positivity) (by intro h; apply hRc; linarith)) T) :
    let D := CentralConic.standardConic (R ^ 2 / 4) (R ^ 2 / 4 - c ^ 2)
      (by positivity) (by intro h; apply hRc; linarith)
    let hob : IsObliqueTriangle T :=
      isOblique_of_circumscribed_focus ((isInPonceletFamily_iff _ _ _).mp hT).2
        ((show T.circumcenter = pt c 0 from poncelet_circumcenter_eq hT) ▸
          (tangential_standardConic_isFocus _ _ (by ring) : D.IsFocus (pt c 0)))
    (tangentialTriangle hob).circumcenter =
      pt ((4 * D.semiMajor ^ 2 + D.conicSign * D.semiMinor ^ 2) /
          (D.conicSign * D.semiMinor ^ 2) *
          Real.sqrt (D.semiMajor ^ 2 - D.conicSign * D.semiMinor ^ 2)) 0 := by
  intro D hob
  have hF : D.IsFocus (pt c 0) := tangential_standardConic_isFocus _ _ (by ring)
  have hO : T.circumcenter = pt c 0 := poncelet_circumcenter_eq hT
  have hOF : D.IsFocus T.circumcenter := hO ▸ hF
  have hα : D.alpha = R ^ 2 / 4 := standardConic_alpha' _ _ (by nlinarith)
  have hβ : D.beta = R ^ 2 / 4 - c ^ 2 := standardConic_beta' _ _ (by nlinarith)
  have hsqrt : Real.sqrt (D.semiMajor ^ 2 - D.conicSign * D.semiMinor ^ 2) = c := by
    rw [D.semiMajor_sq, D.conicSign_mul_semiMinor_sq, hα, hβ]
    rw [show R ^ 2 / 4 - (R ^ 2 / 4 - c ^ 2) = c ^ 2 by ring, Real.sqrt_sq hc]
  rw [tangential_circumcenter_of_focus ((isInPonceletFamily_iff _ _ _).mp hT).2 hOF,
    CentralConic.standardConic_center, hO, hsqrt]
  apply plane_ext
  · simp only [PiLp.smul_apply, smul_eq_mul, pt_apply_zero, zero_add, sub_zero]
    rfl
  · simp only [PiLp.smul_apply, smul_eq_mul, pt_apply_one, zero_add, sub_zero, mul_zero]

end FocusCase

/-! ### Corollary 5.18: Repaired Focus-Case Inverse Theorem and Center-Case Counterexample -/

section Corollary518

private lemma tangential_incircle_strict_inside {T : Affine.Triangle ℝ Plane}
    (ha : IsAcuteTriangle T) :
    dist T.circumcenter (tangentialTriangle ha.isOblique).circumcenter + T.circumradius <
      (tangentialTriangle ha.isOblique).circumradius := by
  set O := T.circumcenter
  set R := T.circumradius
  set H := T.orthocenter
  have hR := circumradius_pos T
  have hd_lt : dist O H < R := (isAcuteTriangle_iff_dist_orthocenter T).mp ha
  have hd_nn : 0 ≤ dist O H := dist_nonneg
  have hden_pos : 0 < R ^ 2 - dist O H ^ 2 := by nlinarith
  rw [tangentialTriangle_circumcenter ha.isOblique, tangentialTriangle_circumradius ha.isOblique,
    abs_of_pos hden_pos]
  have hdist_eq : dist O (O - (2 * R ^ 2 / (R ^ 2 - dist O H ^ 2)) • (H - O)) =
      2 * R ^ 2 / (R ^ 2 - dist O H ^ 2) * dist O H := by
    rw [dist_eq_norm, show O - (O - (2 * R ^ 2 / (R ^ 2 - dist O H ^ 2)) • (H - O)) =
      (2 * R ^ 2 / (R ^ 2 - dist O H ^ 2)) • (H - O) by abel, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos (by positivity) hden_pos), ← dist_eq_norm, dist_comm]
  rw [hdist_eq, ← sub_pos]
  have hident : 2 * R ^ 3 / (R ^ 2 - dist O H ^ 2) -
      (2 * R ^ 2 / (R ^ 2 - dist O H ^ 2) * dist O H + R) =
      R * (R - dist O H) ^ 2 / (R ^ 2 - dist O H ^ 2) := by
    field_simp [hden_pos.ne']; ring
  rw [hident]
  exact div_pos (mul_pos hR (sq_pos_of_pos (sub_pos.mpr hd_lt))) hden_pos

/-- Repaired Corollary `cor:5.18`: let `T₀ ∈ P(S, D)` be acute with `D.IsFocus S.center`, and let
`UT₀ := tangentialTriangle ha₀.isOblique`. Then every triangle `U` inscribed in `UT₀.circumsphere`
and circumscribed about `UT₀.insphere` arises as `tangentialTriangle ha.isOblique = U` for an
acute triangle `T ∈ P(S, D)`. -/
theorem poncelet_tangential_inverse_of_focus {D : CentralConic}
    {S : EuclideanGeometry.Sphere Plane} {T₀ : Affine.Triangle ℝ Plane}
    (hT₀ : IsInPonceletFamily S D T₀) (ha₀ : IsAcuteTriangle T₀)
    (hOF : D.IsFocus S.center) (U : Affine.Triangle ℝ Plane)
    (hUcirc : U.circumsphere = (tangentialTriangle ha₀.isOblique).circumsphere)
    (hUins : ∀ i : Fin 3,
      (tangentialTriangle ha₀.isOblique).insphere.IsTangent (sideline U i)) :
    ∃ (T : Affine.Triangle ℝ Plane) (ha : IsAcuteTriangle T),
      IsInPonceletFamily S D T ∧ tangentialTriangle ha.isOblique = U := by
  set UT₀ := tangentialTriangle ha₀.isOblique
  have hUT₀_ins : UT₀.insphere = S :=
    (tangentialTriangle_insphere_of_acute ha₀).trans ((isInPonceletFamily_iff _ _ _).mp hT₀).1
  have hUinsS : ∀ i : Fin 3, S.IsTangent (sideline U i) := fun i ↦ hUT₀_ins ▸ hUins i
  have hO₀ : T₀.circumcenter = S.center := poncelet_circumcenter_eq hT₀
  have hR₀ : T₀.circumradius = S.radius := poncelet_circumradius_eq hT₀
  have hR_pos : 0 < S.radius := hR₀ ▸ circumradius_pos T₀
  have hlt_ball : dist S.center UT₀.circumcenter + S.radius < UT₀.circumradius := by
    rw [← hO₀, ← hR₀]; exact tangential_incircle_strict_inside ha₀
  have hU_ins_params : U.incenter = S.center ∧ U.inradius = S.radius :=
    insphere_of_inscribed_circumsphere_tangent (circumradius_pos UT₀) hlt_ball
      (by rw [hUcirc]; refine EuclideanGeometry.Sphere.ext rfl rfl)
      (by intro i; simpa using hUinsS i)
  have hU_ins : U.insphere = S := by
    refine EuclideanGeometry.Sphere.ext ?_ ?_
    · rw [Affine.Simplex.insphere_center]; exact hU_ins_params.1
    · rw [Affine.Simplex.insphere_radius]; exact hU_ins_params.2
  obtain ⟨T, ha, hT_circ, hTU⟩ := exists_acute_triangle_tangentialTriangle_eq U
  rw [hU_ins] at hT_circ
  have hEll : D.IsEllipse := (isAcuteTriangle_iff_isEllipse_of_focus hT₀ hOF).mp ha₀
  obtain ⟨T', hT', hT'0⟩ := poncelet_focus_ellipse_all_vertices
    ((isThreePonceletPair_iff S D).mpr ⟨T₀, hT₀⟩) hOF hEll
    (T.points 0) (hT_circ ▸ T.mem_circumsphere 0)
  have ha' : IsAcuteTriangle T' := (isAcuteTriangle_iff_isEllipse_of_focus hT' hOF).mpr hEll
  set U' := tangentialTriangle ha'.isOblique
  have hU'_circ : U'.circumsphere = U.circumsphere := by
    rw [hUcirc]
    exact poncelet_tangential_circumsphere_invariant_of_focus hOF hT' hT₀
  have hinner_T : ∀ {i j : Fin 3}, j ≠ i →
      ⟪T.points i - S.center, U.points j - S.center⟫ = S.radius ^ 2 := by
    intro i j hji
    have hO : T.circumcenter = S.center := by
      simpa [Affine.Simplex.circumsphere_center] using
        congr_arg EuclideanGeometry.Sphere.center hT_circ
    have hR : T.circumradius = S.radius := by
      simpa [Affine.Simplex.circumsphere_radius] using
        congr_arg EuclideanGeometry.Sphere.radius hT_circ
    rw [show U.points j = tangentialPoints T j by rw [← hTU, tangentialTriangle_points],
      ← hO, ← hR]
    exact inner_vertex_tangentialPoints ha.isOblique hji.symm
  have hinner_T' : ∀ {i j : Fin 3}, j ≠ i →
      ⟪T'.points i - S.center, U'.points j - S.center⟫ = S.radius ^ 2 := by
    intro i j hji
    rw [tangentialTriangle_points, ← poncelet_circumcenter_eq hT', ← poncelet_circumradius_eq hT']
    exact inner_vertex_tangentialPoints ha'.isOblique hji.symm
  have hp0_ne_O : T.points 0 - S.center ≠ 0 := by
    intro h0
    have h := hinner_T (i := 0) (j := 1) (by decide)
    rw [h0, inner_zero_left] at h
    exact (sq_pos_of_pos hR_pos).ne' h.symm
  have hU'_pair : ∀ j : Fin 3, j ≠ 0 → U'.points j = U.points 1 ∨ U'.points j = U.points 2 := by
    intro j hj
    refine line_inter_sphere_subset_pair (C := U.circumsphere) (O := S.center)
      (v := T.points 0 - S.center) (c := S.radius ^ 2) hp0_ne_O (vertices_ne U (by decide))
      ?_ ?_ ?_ (U.mem_circumsphere 1) (U.mem_circumsphere 2) (hU'_circ ▸ U'.mem_circumsphere j)
    · rw [real_inner_comm]; exact hinner_T (by decide)
    · rw [real_inner_comm]; exact hinner_T (by decide)
    · rw [real_inner_comm, ← hT'0]; exact hinner_T' hj
  have hU'_12 : (U'.points 1 = U.points 1 ∧ U'.points 2 = U.points 2) ∨
      (U'.points 1 = U.points 2 ∧ U'.points 2 = U.points 1) := by
    rcases hU'_pair 1 (by decide) with h1 | h1 <;> rcases hU'_pair 2 (by decide) with h2 | h2
    · exact False.elim (vertices_ne U' (by decide) (h1.trans h2.symm))
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact False.elim (vertices_ne U' (by decide) (h1.trans h2.symm))
  have hq_ne_O : ∀ j : Fin 3, j ≠ 0 → U.points j - S.center ≠ 0 := by
    intro j hj h0
    have h := hinner_T (i := 0) (j := j) hj
    rw [h0, inner_zero_right] at h
    exact (sq_pos_of_pos hR_pos).ne' h.symm
  have hmatch_vertex : ∀ (j k j' k' : Fin 3), U'.points j' = U.points j →
      ∀ (_ : j ≠ 0 := by decide) (_ : k ≠ 0 := by decide) (_ : k ≠ j := by decide)
        (_ : j' ≠ 0 := by decide) (_ : k' ≠ 0 := by decide) (_ : k' ≠ j' := by decide),
      T'.points k' = T.points k := by
    intro j k j' k' hUj hj0 hk0 hkj hj'0 hk'0 hk'j'
    have hcases := line_inter_sphere_subset_pair (C := S) (O := S.center)
      (v := U.points j - S.center) (c := S.radius ^ 2) (hq_ne_O j hj0)
      (vertices_ne T hk0.symm) (hinner_T hj0) (hinner_T hkj.symm)
      (by rw [← hUj]; exact hinner_T' hk'j'.symm)
      (hT_circ ▸ T.mem_circumsphere 0) (hT_circ ▸ T.mem_circumsphere k)
      (((isInPonceletFamily_iff _ _ _).mp hT').1 ▸ T'.mem_circumsphere k')
    exact hcases.resolve_left (fun h0 ↦ vertices_ne T' hk'0 (h0.trans hT'0.symm))
  have hT_circ_D : IsCircumscribed T D := by
    rcases hU'_12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hp1 : T'.points 1 = T.points 1 := hmatch_vertex 2 1 2 1 h2
      have hp2 : T'.points 2 = T.points 2 := hmatch_vertex 1 2 1 2 h1
      have hTeq : T = T' := Affine.Simplex.ext (fun i ↦ by
        fin_cases i <;> [exact hT'0.symm; exact hp1.symm; exact hp2.symm])
      exact hTeq ▸ ((isInPonceletFamily_iff _ _ _).mp hT').2
    · have hp1 : T'.points 1 = T.points 2 := hmatch_vertex 1 2 2 1 h2
      have hp2 : T'.points 2 = T.points 1 := hmatch_vertex 2 1 1 2 h1
      have hTeq : T = T'.reindex (Equiv.swap 1 2) := Affine.Simplex.ext (fun i ↦ by
        fin_cases i
        · have h0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
          simp [h0, hT'0]
        · simp [hp2]
        · simp [hp1])
      rw [hTeq]
      exact ((isInPonceletFamily_iff _ _ _).mp
        (isInPonceletFamily_reindex' hT' (Equiv.swap 1 2))).2
  exact ⟨T, ha, (isInPonceletFamily_iff S D T).mpr ⟨hT_circ, hT_circ_D⟩, hTU⟩

/-- Disproof of the un-repaired source statement of Corollary `cor:5.18`: when `T₀ ∈ P(S, D)` is
acute, `S.center = D.center`, and `0 < D.linearEccentricity`, there exists a triangle `U` inscribed
in `(tangentialTriangle ha₀.isOblique).circumsphere` and having incircle
`(tangentialTriangle ha₀.isOblique).insphere` (so all its sidelines are tangent to it) that does
not arise as the tangential triangle of any triangle in `P(S, D)`. -/
theorem poncelet_tangential_inverse_fails_of_center {D : CentralConic}
    {S : EuclideanGeometry.Sphere Plane} {T₀ : Affine.Triangle ℝ Plane}
    (hT₀ : IsInPonceletFamily S D T₀) (ha₀ : IsAcuteTriangle T₀)
    (hOD : S.center = D.center) (hc : 0 < D.linearEccentricity) :
    ∃ U : Affine.Triangle ℝ Plane,
      U.circumsphere = (tangentialTriangle ha₀.isOblique).circumsphere ∧
      U.insphere = (tangentialTriangle ha₀.isOblique).insphere ∧
      (∀ i : Fin 3, (tangentialTriangle ha₀.isOblique).insphere.IsTangent (sideline U i)) ∧
      ∀ (T : Affine.Triangle ℝ Plane) (hob : IsObliqueTriangle T),
        IsInPonceletFamily S D T →
        Set.range (tangentialTriangle hob).points ≠ Set.range U.points := by
  classical
  set O := S.center
  set R := S.radius
  set H₀ := T₀.orthocenter
  set UT₀ := tangentialTriangle ha₀.isOblique
  set S_U := UT₀.circumsphere
  have hO_eq : T₀.circumcenter = O := poncelet_circumcenter_eq hT₀
  have hR_eq : T₀.circumradius = R := poncelet_circumradius_eq hT₀
  have hR : 0 < R := hR_eq ▸ circumradius_pos T₀
  have hRU : 0 < S_U.radius := circumradius_pos UT₀
  have hUT₀_ins : UT₀.insphere = S :=
    (tangentialTriangle_insphere_of_acute ha₀).trans ((isInPonceletFamily_iff _ _ _).mp hT₀).1
  let E_ins := CentralConic.conicAt O (R ^ 2) (R ^ 2) (sq_pos_of_pos hR) (pow_ne_zero 2 hR.ne')
  have hE_F : E_ins.IsFocus O := by
    rw [CentralConic.isFocus_iff, CentralConic.conicAt_invQuadForm]
    simp [E_ins, CentralConic.conicAt_center]
  have hE_beta : E_ins.beta = R ^ 2 :=
    CentralConic.conicAt_beta O (sq_pos_of_pos hR) (pow_ne_zero 2 hR.ne') le_rfl
  have hE_quad : E_ins.quadForm = (R ^ 2)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    have hB : E_ins.invQuadForm = (R ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [CentralConic.conicAt_invQuadForm]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    calc E_ins.quadForm
        = (R ^ 2)⁻¹ • (E_ins.quadForm * ((R ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) := by
          rw [Matrix.mul_smul, Matrix.mul_one, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hR.ne'),
            one_smul]
      _ = (R ^ 2)⁻¹ • 1 := by rw [← hB, E_ins.mul_invQuadForm]
  have hE_tan_iff (L : AffineSubspace ℝ Plane) (hfin : Module.finrank ℝ L.direction = 1) :
      E_ins.IsTangent L ↔ S.IsTangent L := by
    constructor
    · intro ht
      obtain ⟨r, hr⟩ := (E_ins.isTangent_iff L).mp ht; rw [E_ins.isTangentAt_def] at hr
      obtain ⟨hrD, hrL, _, hr_orth⟩ := hr
      rw [CentralConic.mem_conicAt_locus_iff] at hrD
      have hrS : r ∈ S := by
        rw [EuclideanGeometry.mem_sphere, ← sq_eq_sq₀ dist_nonneg hR.le, dist_sq_plane_eq]
        field_simp [hR.ne'] at hrD ⊢; linarith
      refine ⟨r, hrS, hrL, fun x hxL ↦
        EuclideanGeometry.Sphere.mem_orthRadius_iff_inner_left.mpr ?_⟩
      have h0 := hr_orth x hxL
      rw [hE_quad, CentralConic.conicAt_center, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_smul, smul_eq_mul] at h0
      have hdp := (mul_eq_zero.mp h0).resolve_left (inv_ne_zero (pow_ne_zero 2 hR.ne'))
      rw [vsub_eq_sub, vsub_eq_sub, inner_plane_eq]
      simpa [O, dotProduct, Fin.sum_univ_two, mul_comm] using hdp
    · rintro ⟨r, hrS, hrL, hr_orth⟩
      rw [E_ins.isTangent_iff]; refine ⟨r, ?_⟩; rw [E_ins.isTangentAt_def]
      refine ⟨?_, hrL, hfin, ?_⟩
      · rw [CentralConic.mem_conicAt_locus_iff]
        have hd2 : (r 0 - O 0) ^ 2 + (r 1 - O 1) ^ 2 = R ^ 2 := by
          rw [← dist_sq_plane_eq, EuclideanGeometry.mem_sphere.mp hrS]
        field_simp [hR.ne']; linarith
      · intro x hxL
        have h0 := EuclideanGeometry.Sphere.mem_orthRadius_iff_inner_left.mp (hr_orth hxL)
        rw [vsub_eq_sub, vsub_eq_sub, inner_plane_eq] at h0
        rw [hE_quad, CentralConic.conicAt_center, Matrix.smul_mulVec, Matrix.one_mulVec,
          dotProduct_smul, smul_eq_mul]
        have hdp : dotProduct (WithLp.ofLp (x - r)) (WithLp.ofLp (r - O)) = 0 := by
          simpa [O, dotProduct, Fin.sum_univ_two, mul_comm] using h0
        rw [hdp, mul_zero]
  have hUT₀_P : IsInPonceletFamily S_U E_ins UT₀ := by
    refine (isInPonceletFamily_iff S_U E_ins UT₀).mpr
      ⟨rfl, (isCircumscribed_iff UT₀ E_ins).mpr fun i ↦ (hE_tan_iff _ ?_).mpr ?_⟩
    · rw [sideline_eq_cycJK]; exact finrank_line_eq_one (vertices_ne UT₀ (cycJ_ne_cycK i))
    · rw [← ((isInPonceletFamily_iff _ _ _).mp hT₀).1]
      exact tangentialTriangle_sideline_isTangent ha₀.isOblique i
  have hE_CE : ponceletCE E_ins.beta S_U.radius (toC (E_ins.center - S_U.center))
      (toC (O - E_ins.center)) = 0 :=
    (ponceletCE_eq_zero_iff E_ins hE_F S_U.center S_U.radius).mpr
      (poncelet_chapple_euler_forward hUT₀_P hE_F)
  let p₀ := UT₀.points 0
  have hp₀S : p₀ ∈ S_U := UT₀.mem_circumsphere 0
  have hp₀E : p₀ ∈ E_ins.exteriorRegion := (poncelet_triangle_vertex_properties hUT₀_P 0).1
  let Bad : Set Plane := ponceletExceptionSet E_ins O S_U ∪ Set.range UT₀.points
  obtain ⟨p, ⟨⟨hpS, hpE⟩, hpBad⟩⟩ := (infinite_exterior_circle_arc_sdiff hRU hp₀S hp₀E Bad
    ((ponceletExceptionSet_finite hE_F hRU hE_CE).union (Set.finite_range _))).nonempty
  obtain ⟨U, hU, hU0⟩ :=
    poncelet_vertex_completion hE_F hRU hE_CE hpS hpE (fun h ↦ hpBad (Or.inl h))
  have hU_tan : ∀ i : Fin 3, S.IsTangent (sideline U i) := fun i ↦
    (hE_tan_iff _ (by
      rw [sideline_eq_cycJK]; exact finrank_line_eq_one (vertices_ne U (cycJ_ne_cycK i)))).mp
      ((isCircumscribed_iff U E_ins).mp ((isInPonceletFamily_iff _ _ _).mp hU).2 i)
  have hlt_ball : dist O UT₀.circumcenter + R < UT₀.circumradius := by
    rw [← hO_eq, ← hR_eq]; exact tangential_incircle_strict_inside ha₀
  have hU_ins_params : U.incenter = O ∧ U.inradius = R :=
    insphere_of_inscribed_circumsphere_tangent hRU hlt_ball
      (by
        rw [((isInPonceletFamily_iff _ _ _).mp hU).1]
        exact EuclideanGeometry.Sphere.ext rfl rfl)
      (by intro i; simpa [O, R] using hU_tan i)
  have hU_ins : U.insphere = UT₀.insphere := by
    rw [hUT₀_ins]; refine EuclideanGeometry.Sphere.ext ?_ ?_
    · rw [Affine.Simplex.insphere_center]; exact hU_ins_params.1
    · rw [Affine.Simplex.insphere_radius]; exact hU_ins_params.2
  refine ⟨U, ((isInPonceletFamily_iff _ _ _).mp hU).1, hU_ins,
    fun i ↦ hUT₀_ins.symm ▸ hU_tan i, ?_⟩
  intro T hob hT hrng
  have hT_circ : (tangentialTriangle hob).circumsphere = U.circumsphere := by
    symm
    refine (tangentialTriangle hob).circumsphere_unique_dist_eq.2 U.circumsphere ⟨?_, ?_⟩
    · have hsp : affineSpan ℝ (Set.range (tangentialTriangle hob).points) = ⊤ :=
        (tangentialTriangle hob).independent.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
          (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])
      rw [hsp]; trivial
    · rw [hrng, Set.range_subset_iff]; exact U.mem_circumsphere
  have hO_T : T.circumcenter = O := poncelet_circumcenter_eq hT
  have hR_T : T.circumradius = R := poncelet_circumradius_eq hT
  have hd_eq : dist O T.orthocenter = dist O H₀ := by
    have hdT : dist O T.orthocenter = D.linearEccentricity ^ 2 / R := by
      rw [← hO_T, dist_circumcenter_orthocenter_of_center
        ((isInPonceletFamily_iff _ _ _).mp hT).2 (hO_T.trans hOD), hR_T]
    have hdT₀ : dist O H₀ = D.linearEccentricity ^ 2 / R := by
      rw [← hO_eq, dist_circumcenter_orthocenter_of_center
        ((isInPonceletFamily_iff _ _ _).mp hT₀).2 (hO_eq.trans hOD), hR_eq]
    exact hdT.trans hdT₀.symm
  have hden_ne : R ^ 2 - dist O H₀ ^ 2 ≠ 0 := by
    have hd_lt : dist O H₀ < R := hO_eq ▸ hR_eq ▸ (isAcuteTriangle_iff_dist_orthocenter T₀).mp ha₀
    nlinarith [dist_nonneg (x := O) (y := H₀)]
  have hH_eq : T.orthocenter = H₀ := by
    have hc_eq := congr_arg EuclideanGeometry.Sphere.center
      (hT_circ.trans ((isInPonceletFamily_iff _ _ _).mp hU).1)
    rw [Affine.Simplex.circumsphere_center, Affine.Simplex.circumsphere_center,
      tangentialTriangle_circumcenter hob, tangentialTriangle_circumcenter ha₀.isOblique,
      show T₀.orthocenter = H₀ from rfl, hO_T, hR_T, hO_eq, hR_eq, hd_eq] at hc_eq
    have hsmul : (2 * R ^ 2 / (R ^ 2 - dist O H₀ ^ 2)) • (T.orthocenter - O) =
        (2 * R ^ 2 / (R ^ 2 - dist O H₀ ^ 2)) • (H₀ - O) :=
      sub_right_inj.mp hc_eq
    have hk_ne : 2 * R ^ 2 / (R ^ 2 - dist O H₀ ^ 2) ≠ 0 :=
      div_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hR.ne')) hden_ne
    exact sub_left_inj.mp (smul_right_injective Plane hk_ne hsmul)
  have hOF : ¬ D.IsFocus O := fun hF ↦ by
    have hd := D.dist_focus_center hF
    rw [show O = D.center from hOD, dist_self] at hd; linarith
  obtain ⟨F, hF⟩ := D.exists_focus
  let m := toC (D.center - O); let f₀ := toC (F - D.center); let h := toC (H₀ - O)
  let Q := orthRootPoly D.beta R m f₀ h
  have hQ0 : Q ≠ 0 := orthRootPoly_ne_zero hF hOF R h
  have hroot : ∀ (T' : Affine.Triangle ℝ Plane), IsInPonceletFamily S D T' →
      T'.orthocenter = H₀ → ∀ i : Fin 3, Q.IsRoot (toC (T'.points i - O)) := by
    intro T' hT' hH' i
    let σ := Equiv.swap (0 : Fin 3) i; have hT'' := isInPonceletFamily_reindex' hT' σ
    have hH'' : Affine.Triangle.orthocenter (T'.reindex σ) = H₀ := by
      rw [← hH']
      have h1 := orthocenter_sub_circumcenter_eq (T'.reindex σ)
      have h2 := orthocenter_sub_circumcenter_eq T'
      rw [poncelet_circumcenter_eq hT''] at h1; rw [poncelet_circumcenter_eq hT'] at h2
      have hsum : Affine.Triangle.orthocenter (T'.reindex σ) - O = T'.orthocenter - O := by
        rw [h1, h2]
        simp only [Affine.Simplex.reindex_points, Function.comp_apply]
        have h21 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
        fin_cases i <;> simp [σ, h21] <;> abel
      exact sub_left_inj.mp hsum
    obtain ⟨hA, hHc⟩ := poncelet_orthocenter_complex_formula hF hT''
    rw [Polynomial.IsRoot.def, orthRootPoly_eval]; dsimp only [h]; rw [← hH'']
    have h0 : (T'.reindex σ).points 0 = T'.points i := by simp [σ]
    rw [← h0, hHc]; field_simp [hA]; ring
  let S₀ : Finset ℂ := {toC (T₀.points 0 - O), toC (T₀.points 1 - O), toC (T₀.points 2 - O)}
  have hinj_toC {x y : Plane} (e : toC (x - O) = toC (y - O)) : x = y :=
    sub_left_inj.mp (toC_inj e)
  have hS₀_card : S₀.card = 3 := by
    have hn (a b : Fin 3) (hab : a ≠ b) : toC (T₀.points a - O) ≠ toC (T₀.points b - O) :=
      fun e ↦ vertices_ne T₀ hab (hinj_toC e)
    simp only [S₀, Finset.card_insert_of_notMem, Finset.mem_insert, Finset.mem_singleton,
      not_or, hn 0 1 (by decide), hn 0 2 (by decide), hn 1 2 (by decide),
      not_false_eq_true, and_self, Finset.card_singleton]
  have hS₀_sub : S₀ ⊆ Q.roots.toFinset := fun z hz ↦ by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ0]
    simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> exact hroot T₀ hT₀ rfl _
  have hQ_eq : Q.roots.toFinset = S₀ := by
    have hdeg : Q.natDegree ≤ 3 := by
      have hlin (a b : ℂ) : (C a + C b * X).natDegree ≤ 1 :=
        (Polynomial.natDegree_add_le _ _).trans (max_le (by rw [Polynomial.natDegree_C]; omega)
          ((Polynomial.natDegree_C_mul_le _ _).trans (by rw [Polynomial.natDegree_X])))
      have hq (a b c : ℂ) : (C a + C b * X ^ 2 + C c * X).natDegree ≤ 2 :=
        (Polynomial.natDegree_add_le _ _).trans (max_le
          ((Polynomial.natDegree_add_le _ _).trans (max_le (by rw [Polynomial.natDegree_C]; omega)
            ((Polynomial.natDegree_C_mul_le _ _).trans (by rw [Polynomial.natDegree_X_pow]))))
          ((Polynomial.natDegree_C_mul_le _ _).trans (by rw [Polynomial.natDegree_X]; omega)))
      dsimp only [Q]; rw [orthRootPoly_def]
      exact (Polynomial.natDegree_sub_le _ _).trans (max_le
        ((Polynomial.natDegree_mul_le).trans (Nat.add_le_add (Polynomial.natDegree_X_sub_C_le _)
          ((Polynomial.natDegree_mul_le).trans (Nat.add_le_add (hlin _ _) (hlin _ _)))))
        ((Polynomial.natDegree_C_mul_le _ _).trans ((hq _ _ _).trans (by norm_num))))
    exact (Finset.eq_of_subset_of_card_le hS₀_sub
      (hS₀_card ▸ (Multiset.toFinset_card_le _).trans
        ((Polynomial.card_roots' Q).trans hdeg))).symm
  have hT_sub_T₀ (i : Fin 3) : ∃ j : Fin 3, T.points i = T₀.points j := by
    have hz : toC (T.points i - O) ∈ S₀ := by
      rw [← hQ_eq, Multiset.mem_toFinset, Polynomial.mem_roots hQ0]; exact hroot T hT hH_eq i
    simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with e | e | e <;>
      [exact ⟨0, hinj_toC e⟩; exact ⟨1, hinj_toC e⟩; exact ⟨2, hinj_toC e⟩]
  obtain ⟨i, hi⟩ : p ∈ Set.range (tangentialTriangle hob).points := hrng ▸ ⟨0, hU0⟩
  obtain ⟨j, hij⟩ := hT_sub_T₀ i
  have htp : tangentialPoints T i = tangentialPoints T₀ j := by
    have h1 := tangentialPoints_sub_circumcenter_eq_smul_orthocenter_sub hob i
    have h2 := tangentialPoints_sub_circumcenter_eq_smul_orthocenter_sub ha₀.isOblique j
    rw [hO_T, hR_T, hH_eq, hij] at h1; rw [hO_eq, hR_eq] at h2
    exact sub_left_inj.mp (h1.trans h2.symm)
  exact hpBad (Or.inr ⟨j, by
    rw [tangentialTriangle_points, ← htp, ← tangentialTriangle_points hob i, hi]⟩)

/-- Explicit non-vacuity witness for `poncelet_tangential_inverse_fails_of_center`: on
`D = standardConic (25/16) (9/16)` (`a = 5/4`, `b = 3/4`, `c = 1`) and `S = { center := 0,
radius := 2 }`, there exists an acute triangle `T₀ ∈ P(S, D)` and a triangle `U` refuting the
center-case source statement of Corollary `cor:5.18`. -/
theorem poncelet_tangential_inverse_counterexample_exists :
    ∃ (S : EuclideanGeometry.Sphere Plane) (D : CentralConic)
      (T₀ : Affine.Triangle ℝ Plane) (ha₀ : IsAcuteTriangle T₀),
      IsInPonceletFamily S D T₀ ∧ S.center = D.center ∧ 0 < D.linearEccentricity ∧
      ∃ U : Affine.Triangle ℝ Plane,
        U.circumsphere = (tangentialTriangle ha₀.isOblique).circumsphere ∧
        U.insphere = (tangentialTriangle ha₀.isOblique).insphere ∧
        (∀ i : Fin 3, (tangentialTriangle ha₀.isOblique).insphere.IsTangent (sideline U i)) ∧
        ∀ (T : Affine.Triangle ℝ Plane) (hob : IsObliqueTriangle T),
          IsInPonceletFamily S D T →
          Set.range (tangentialTriangle hob).points ≠ Set.range U.points := by
  let D := CentralConic.standardConic (25 / 16) (9 / 16) (by norm_num) (by norm_num)
  let S : EuclideanGeometry.Sphere Plane := { center := 0, radius := 2 }
  have hα : D.alpha = 25 / 16 := standardConic_alpha' _ _ (by norm_num)
  have hβ : D.beta = 9 / 16 := standardConic_beta' _ _ (by norm_num)
  have hEll : D.IsEllipse := by rw [CentralConic.isEllipse_iff, hβ]; norm_num
  have ha_val : D.semiMajor = 5 / 4 := by
    rw [D.semiMajor_def, hα, show (25 / 16 : ℝ) = (5 / 4) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hb_val : D.semiMinor = 3 / 4 := by
    rw [D.semiMinor_def, hβ, abs_of_pos (by norm_num : (0 : ℝ) < 9 / 16),
      show (9 / 16 : ℝ) = (3 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hc_pos : 0 < D.linearEccentricity := by
    rw [D.linearEccentricity_def, hα, hβ]; exact Real.sqrt_pos.mpr (by norm_num)
  have hOD : S.center = D.center := CentralConic.standardConic_center _ _ _ _ |>.symm
  have hR_eq : S.radius = D.semiMajor + D.semiMinor := by
    change (2 : ℝ) = _; rw [ha_val, hb_val]; norm_num
  have hpS : pt 2 0 ∈ S := by
    rw [EuclideanGeometry.mem_sphere, dist_eq_norm, show pt 2 0 - S.center = pt 2 0 by simp [S],
      ← sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2), ← real_inner_self_eq_norm_sq,
      inner_plane_eq]
    simp; norm_num
  obtain ⟨T₀, hT₀, ha₀, _⟩ := converse_acute_of_center_radius_add hEll hOD hR_eq (pt 2 0) hpS
  exact ⟨S, D, T₀, ha₀, hT₀, hOD, hc_pos,
    poncelet_tangential_inverse_fails_of_center hT₀ ha₀ hOD hc_pos⟩

end Corollary518

/-! ### Theorem 5.9, Theorem 5.10, Unnamed Corollary, and Corollary 5.20 (Center Case) -/

section CenterCase

/-- Theorem `thm:5.9` (circumradius formula): if `T` is circumscribed about a central conic `D`
centered at `T.circumcenter`, the tangential circumradius equals `2 R^5 / |R^4 - c^4|`. -/
theorem poncelet_tangential_circumradius_of_center {D : CentralConic}
    {T : Affine.Triangle ℝ Plane} (hT : IsCircumscribed T D) (hOD : T.circumcenter = D.center) :
    (tangentialTriangle (isOblique_of_circumscribed_center hT hOD)).circumradius =
      2 * T.circumradius ^ 5 / |T.circumradius ^ 4 - D.linearEccentricity ^ 4| := by
  have hob := isOblique_of_circumscribed_center hT hOD
  have hR := circumradius_pos T
  have hd := dist_circumcenter_orthocenter_of_center hT hOD
  have hsub : T.circumradius ^ 2 - dist T.circumcenter T.orthocenter ^ 2 =
      (T.circumradius ^ 4 - D.linearEccentricity ^ 4) / T.circumradius ^ 2 := by
    rw [hd]; field_simp [hR.ne']
  rw [tangentialTriangle_circumradius hob, hsub, abs_div, abs_of_pos (sq_pos_of_pos hR),
    div_div_eq_mul_div]
  ring

/-- Theorem `thm:5.9` (congruence): if `S.center = D.center`, all tangential triangles of
triangles in `P(S, D)` have congruent circumcircles. -/
theorem poncelet_tangential_circumcircles_congruent_of_center
    {S : EuclideanGeometry.Sphere Plane} {D : CentralConic}
    {T₁ T₂ : Affine.Triangle ℝ Plane} (hOD : S.center = D.center)
    (h1 : IsInPonceletFamily S D T₁) (h2 : IsInPonceletFamily S D T₂) :
    (tangentialTriangle
      (isOblique_of_circumscribed_center ((isInPonceletFamily_iff _ _ _).mp h1).2
        (poncelet_circumcenter_eq h1 ▸ hOD))).circumradius =
    (tangentialTriangle
      (isOblique_of_circumscribed_center ((isInPonceletFamily_iff _ _ _).mp h2).2
        (poncelet_circumcenter_eq h2 ▸ hOD))).circumradius := by
  rw [poncelet_tangential_circumradius_of_center ((isInPonceletFamily_iff _ _ _).mp h1).2
      (poncelet_circumcenter_eq h1 ▸ hOD),
    poncelet_tangential_circumradius_of_center ((isInPonceletFamily_iff _ _ _).mp h2).2
      (poncelet_circumcenter_eq h2 ▸ hOD),
    poncelet_circumradius_eq h1, poncelet_circumradius_eq h2]

/-- Vertex coordinate formula in the proof of Theorem `thm:5.9` (`main.tex:1174`): for
`S = { center := 0, radius := R }` and
`D = standardConic ((R^2 + c^2)^2 / (4 R^2)) ((R^2 - c^2)^2 / (4 R^2))`,
`T_i = (-2 R^2 x_i / (R^2 + c^2), -2 R^2 y_i / (R^2 - c^2))`. -/
theorem tangentialPoints_standard_of_center {R c : ℝ} (hR : 0 < R) (hRc : R ^ 2 ≠ c ^ 2)
    {T : Affine.Triangle ℝ Plane}
    (hT : IsInPonceletFamily { center := 0, radius := R }
      (CentralConic.standardConic ((R ^ 2 + c ^ 2) ^ 2 / (4 * R ^ 2))
        ((R ^ 2 - c ^ 2) ^ 2 / (4 * R ^ 2))
        (by positivity) (div_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr hRc)) (by positivity))) T)
    (i : Fin 3) :
    tangentialPoints T i =
      pt (-2 * R ^ 2 * T.points i 0 / (R ^ 2 + c ^ 2))
        (-2 * R ^ 2 * T.points i 1 / (R ^ 2 - c ^ 2)) := by
  set D := CentralConic.standardConic ((R ^ 2 + c ^ 2) ^ 2 / (4 * R ^ 2))
    ((R ^ 2 - c ^ 2) ^ 2 / (4 * R ^ 2))
    (by positivity) (div_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr hRc)) (by positivity))
  have hO : T.circumcenter = 0 := poncelet_circumcenter_eq hT
  have hRad : T.circumradius = R := poncelet_circumradius_eq hT
  have hOD : T.circumcenter = D.center := by rw [hO, CentralConic.standardConic_center]
  have hob : IsObliqueTriangle T :=
    isOblique_of_circumscribed_center ((isInPonceletFamily_iff _ _ _).mp hT).2 hOD
  have hF : D.IsFocus (pt c 0) :=
    tangential_standardConic_isFocus _ _ (by field_simp [hR.ne']; ring)
  have hβ : D.beta = (R ^ 2 - c ^ 2) ^ 2 / (4 * R ^ 2) :=
    standardConic_beta' _ _ (by
      rw [div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < 4 * R ^ 2)]
      nlinarith [sq_nonneg R, sq_nonneg c])
  let σ := Equiv.swap (0 : Fin 3) i
  have hT' := isInPonceletFamily_reindex' hT σ
  obtain ⟨hA, hHc⟩ := poncelet_orthocenter_complex_formula hF hT'
  have hH_same : Affine.Triangle.orthocenter (T.reindex σ) = T.orthocenter := by
    have h1 := orthocenter_sub_circumcenter_eq (T.reindex σ)
    have h2 := orthocenter_sub_circumcenter_eq T
    rw [poncelet_circumcenter_eq hT'] at h1; rw [hO] at h2
    simp only [sub_zero] at h1 h2
    rw [h1, h2]
    simp only [Affine.Simplex.reindex_points, Function.comp_apply]
    have h21 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
    fin_cases i <;> simp [σ, h21] <;> abel
  set u := toC (T.points i)
  have hpt0 : (T.reindex σ).points 0 = T.points i := by simp [σ]
  have hm0 : toC (D.center - (0 : Plane)) = 0 := by
    rw [CentralConic.standardConic_center, sub_self, toC_zero]
  have hf0 : toC (pt c 0 - D.center) = (c : ℂ) := by
    rw [CentralConic.standardConic_center, sub_zero, toC_pt]; rfl
  have hsub_u : toC (T.orthocenter - T.points i) =
      -ponceletB D.beta R 0 (c : ℂ) u / ponceletA R 0 (c : ℂ) u := by
    rw [toC_sub, ← hH_same, show toC (Affine.Triangle.orthocenter (T.reindex σ)) =
      toC (Affine.Triangle.orthocenter (T.reindex σ) - 0) by simp]
    rw [hHc, hpt0, sub_zero, hm0, hf0]
    change u - ponceletB D.beta R 0 (c : ℂ) u / ponceletA R 0 (c : ℂ) u - u = _
    ring
  rw [hpt0] at hA
  change ponceletA R (toC (D.center - 0)) (toC (pt c 0 - D.center)) (toC (T.points i - 0)) ≠ 0
    at hA
  rw [hm0, sub_zero, hf0] at hA
  have hu_norm : u * star u = (R : ℂ) ^ 2 := by
    change toC (T.points i) * star (toC (T.points i)) = (R : ℂ) ^ 2
    rw [toC_mul_star, ← dist_zero_right, ← hO, T.dist_circumcenter_eq_circumradius i, hRad]
  have hu_ne : u ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hu_norm
    exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hR.ne') hu_norm.symm
  have hR_c : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hstar_u : star u = (R : ℂ) ^ 2 / u := eq_div_of_mul_eq hu_ne (mul_comm u _ ▸ hu_norm)
  have hA_eq : ponceletA R 0 (c : ℂ) u = (c : ℂ) ^ 2 * u ^ 2 - (R : ℂ) ^ 4 := by
    rw [ponceletA_def]; simp only [Complex.star_def, Complex.conj_ofReal, star_zero]; ring
  have hB_eq : ponceletB D.beta R 0 (c : ℂ) u = u * ((c : ℂ) ^ 4 - (R : ℂ) ^ 4) := by
    rw [ponceletB_def, hβ]; simp only [Complex.star_def, Complex.conj_ofReal, star_zero]
    push_cast; field_simp [hR_c]; ring
  have hR4c4 : (R : ℂ) ^ 4 - (c : ℂ) ^ 4 ≠ 0 := by
    exact_mod_cast (show R ^ 4 - c ^ 4 ≠ 0 by
      rw [show R ^ 4 - c ^ 4 = (R ^ 2 - c ^ 2) * (R ^ 2 + c ^ 2) by ring]
      exact mul_ne_zero (sub_ne_zero.mpr hRc) (by positivity))
  have hdenom_ne : (c : ℂ) ^ 2 - u ^ 2 ≠ 0 := by
    intro h0
    have hu2 : u ^ 2 = (c : ℂ) ^ 2 := (sub_eq_zero.mp h0).symm
    have hstar2 := congr_arg star hu2
    simp only [star_pow, Complex.star_def, Complex.conj_ofReal, hstar_u, div_pow,
      ← pow_mul] at hstar2
    have hmul : (c : ℂ) ^ 2 * u ^ 2 = (R : ℂ) ^ 4 := by
      field_simp [hu_ne] at hstar2; linear_combination -hstar2
    exact hA (by rw [hA_eq, hmul, sub_self])
  have hstar_w : star (toC (T.orthocenter - T.points i)) =
      u * ((R : ℂ) ^ 4 - (c : ℂ) ^ 4) / ((R : ℂ) ^ 2 * ((c : ℂ) ^ 2 - u ^ 2)) := by
    rw [hsub_u, hA_eq, hB_eq]
    simp only [star_div₀, star_neg, star_mul', star_sub, star_pow,
      Complex.star_def, Complex.conj_ofReal, hstar_u]
    field_simp [hu_ne, hR_c, hdenom_ne]; ring
  have htc : toC (tangentialPoints T i) =
      2 * (R : ℂ) ^ 2 * ((c : ℂ) ^ 2 * star u - (R : ℂ) ^ 2 * u) / ((R : ℂ) ^ 4 - (c : ℂ) ^ 4) := by
    have h1 := toC_tangentialPoints_sub_circumcenter_eq hob i
    rw [hO, sub_zero, hRad, hstar_w] at h1
    rw [h1, hstar_u]
    field_simp [hu_ne, hR_c, hR4c4, hdenom_ne]
  have hR2p : R ^ 2 + c ^ 2 ≠ 0 := by positivity
  have hR2m : R ^ 2 - c ^ 2 ≠ 0 := sub_ne_zero.mpr hRc
  have h4 : R ^ 4 - c ^ 4 = (R ^ 2 - c ^ 2) * (R ^ 2 + c ^ 2) := by ring
  have hRc4 : (R : ℂ) ^ 4 - (c : ℂ) ^ 4 = ((R ^ 4 - c ^ 4 : ℝ) : ℂ) := by push_cast; ring
  have hreal_tc : toC (tangentialPoints T i) =
      toC (pt (-2 * R ^ 2 * T.points i 0 / (R ^ 2 + c ^ 2))
        (-2 * R ^ 2 * T.points i 1 / (R ^ 2 - c ^ 2))) := by
    rw [htc, toC_pt, hRc4]
    apply Complex.ext
    · rw [Complex.div_ofReal_re]
      simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.re_ofNat,
        Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re,
        Complex.conj_im, ← Complex.ofReal_pow, toC_re, toC_im, u]
      rw [h4]; field_simp [hR2p, hR2m]; ring
    · rw [Complex.div_ofReal_im]
      simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.re_ofNat,
        Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re,
        Complex.conj_im, ← Complex.ofReal_pow, toC_re, toC_im, u]
      rw [h4]; field_simp [hR2p, hR2m]; ring
  exact toC_inj hreal_tc

/-- The concentric dual ellipse `E` of a circle `S` (`0 < S.radius`) and an ellipse `D`, defined
by `E.center = D.center` and `E.quadForm = (S.radius ^ 4)⁻¹ • D.invQuadForm`. In Theorem `thm:5.10`,
every tangential triangle of `P(S, D)` (with `S.center = D.center`) is inscribed in `E`. -/
noncomputable def tangentialCircumellipse (S : EuclideanGeometry.Sphere Plane) (D : CentralConic)
    (hR : 0 < S.radius) : CentralConic where
  center := D.center
  quadForm := (S.radius ^ 4)⁻¹ • D.invQuadForm
  isSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_smul, D.invQuadForm_isSymm.eq]
  det_ne_zero := by
    rw [Matrix.det_smul, Fintype.card_fin]
    exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero (pow_ne_zero 4 hR.ne'))) D.invQuadForm_det_ne_zero
  exists_pos := by
    obtain ⟨v, hv⟩ := D.exists_pos_invQuadForm
    refine ⟨v, ?_⟩
    rw [quadEval2_def] at hv
    rw [quadEval2_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_pos (inv_pos.mpr (pow_pos hR 4)) hv

@[simp]
theorem tangentialCircumellipse_center (S : EuclideanGeometry.Sphere Plane) (D : CentralConic)
    (hR : 0 < S.radius) :
    (tangentialCircumellipse S D hR).center = D.center := by rfl

@[simp]
theorem tangentialCircumellipse_quadForm (S : EuclideanGeometry.Sphere Plane) (D : CentralConic)
    (hR : 0 < S.radius) :
    (tangentialCircumellipse S D hR).quadForm = (S.radius ^ 4)⁻¹ • D.invQuadForm := by rfl

theorem tangentialCircumellipse_invQuadForm (S : EuclideanGeometry.Sphere Plane) (D : CentralConic)
    (hR : 0 < S.radius) :
    (tangentialCircumellipse S D hR).invQuadForm = (S.radius ^ 4) • D.quadForm := by
  set E := tangentialCircumellipse S D hR
  have hmul : E.quadForm * ((S.radius ^ 4) • D.quadForm) = 1 := by
    rw [tangentialCircumellipse_quadForm, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      inv_mul_cancel₀ (pow_ne_zero 4 hR.ne'), one_smul, D.invQuadForm_mul]
  calc E.invQuadForm = E.invQuadForm * 1 := (Matrix.mul_one _).symm
    _ = E.invQuadForm * (E.quadForm * ((S.radius ^ 4) • D.quadForm)) := by rw [hmul]
    _ = (E.invQuadForm * E.quadForm) * ((S.radius ^ 4) • D.quadForm) :=
      (Matrix.mul_assoc _ _ _).symm
    _ = 1 * ((S.radius ^ 4) • D.quadForm) := by rw [E.invQuadForm_mul]
    _ = (S.radius ^ 4) • D.quadForm := Matrix.one_mul _

private lemma quadForm_entries_of_invQuadForm (D : CentralConic) :
    D.quadForm 0 0 = D.invQuadForm 1 1 / (D.alpha * D.beta) ∧
    D.quadForm 1 1 = D.invQuadForm 0 0 / (D.alpha * D.beta) ∧
    D.quadForm 0 1 = -D.invQuadForm 0 1 / (D.alpha * D.beta) := by
  have hinv : D.quadForm = D.invQuadForm⁻¹ := by
    rw [CentralConic.invQuadForm_def,
      Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr D.det_ne_zero)]
  rw [hinv, Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv', ← D.alpha_mul_beta]
  refine ⟨?_, ?_, ?_⟩ <;> simp [div_eq_inv_mul]

theorem tangentialCircumellipse_alpha {S : EuclideanGeometry.Sphere Plane} {D : CentralConic}
    (hR : 0 < S.radius) (hEll : D.IsEllipse) :
    (tangentialCircumellipse S D hR).alpha = S.radius ^ 4 / D.beta := by
  set E := tangentialCircumellipse S D hR
  have hβ_pos : 0 < D.beta := (D.isEllipse_iff).mp hEll
  have hα_pos : 0 < D.alpha := D.alpha_pos
  obtain ⟨h00, h11, h01⟩ := quadForm_entries_of_invQuadForm D
  have hEinv := tangentialCircumellipse_invQuadForm S D hR
  have hE00 : E.invQuadForm 0 0 = S.radius ^ 4 * D.invQuadForm 1 1 / (D.alpha * D.beta) := by
    rw [hEinv, Matrix.smul_apply, smul_eq_mul, h00]; ring
  have hE11 : E.invQuadForm 1 1 = S.radius ^ 4 * D.invQuadForm 0 0 / (D.alpha * D.beta) := by
    rw [hEinv, Matrix.smul_apply, smul_eq_mul, h11]; ring
  have hE01 : E.invQuadForm 0 1 = -(S.radius ^ 4 * D.invQuadForm 0 1 / (D.alpha * D.beta)) := by
    rw [hEinv, Matrix.smul_apply, smul_eq_mul, h01]; ring
  have htr : E.invQuadForm 0 0 + E.invQuadForm 1 1 =
      S.radius ^ 4 / D.beta + S.radius ^ 4 / D.alpha := by
    rw [hE00, hE11]; have hsum := D.alpha_add_beta
    field_simp [hα_pos.ne', hβ_pos.ne']; linarith
  have hdisc : (E.invQuadForm 0 0 - E.invQuadForm 1 1) ^ 2 + 4 * E.invQuadForm 0 1 ^ 2 =
      (S.radius ^ 4 / D.beta - S.radius ^ 4 / D.alpha) ^ 2 := by
    rw [hE00, hE11, hE01]
    have hdiff_sq : (D.invQuadForm 0 0 - D.invQuadForm 1 1) ^ 2 + 4 * D.invQuadForm 0 1 ^ 2 =
        (D.alpha - D.beta) ^ 2 := by rw [D.alpha_sub_beta, Real.sq_sqrt (by positivity)]
    field_simp [hα_pos.ne', hβ_pos.ne']; linear_combination hdiff_sq
  have hnonneg : 0 ≤ S.radius ^ 4 / D.beta - S.radius ^ 4 / D.alpha :=
    sub_nonneg.mpr (div_le_div_of_nonneg_left (by positivity) hβ_pos D.beta_le_alpha)
  rw [CentralConic.alpha_def, htr, hdisc, Real.sqrt_sq hnonneg]; ring

theorem tangentialCircumellipse_beta {S : EuclideanGeometry.Sphere Plane} {D : CentralConic}
    (hR : 0 < S.radius) (hEll : D.IsEllipse) :
    (tangentialCircumellipse S D hR).beta = S.radius ^ 4 / D.alpha := by
  set E := tangentialCircumellipse S D hR
  have hβ_pos : 0 < D.beta := (D.isEllipse_iff).mp hEll
  have hα_pos : 0 < D.alpha := D.alpha_pos
  obtain ⟨h00, h11, _⟩ := quadForm_entries_of_invQuadForm D
  have htr : E.invQuadForm 0 0 + E.invQuadForm 1 1 =
      S.radius ^ 4 / D.beta + S.radius ^ 4 / D.alpha := by
    rw [tangentialCircumellipse_invQuadForm, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul,
      smul_eq_mul, h00, h11]
    have hsum := D.alpha_add_beta; field_simp [hα_pos.ne', hβ_pos.ne']; linarith
  linarith [E.alpha_add_beta, tangentialCircumellipse_alpha hR hEll]

theorem tangentialCircumellipse_isEllipse {S : EuclideanGeometry.Sphere Plane} {D : CentralConic}
    (hR : 0 < S.radius) (hEll : D.IsEllipse) :
    (tangentialCircumellipse S D hR).IsEllipse := by
  rw [CentralConic.isEllipse_iff, tangentialCircumellipse_beta hR hEll]
  exact div_pos (pow_pos hR 4) D.alpha_pos

theorem tangentialCircumellipse_semiMajor {S : EuclideanGeometry.Sphere Plane} {D : CentralConic}
    (hR : 0 < S.radius) (hEll : D.IsEllipse) :
    (tangentialCircumellipse S D hR).semiMajor = S.radius ^ 2 / D.semiMinor := by
  have hβ_pos : 0 < D.beta := (D.isEllipse_iff).mp hEll
  rw [CentralConic.semiMajor_def, tangentialCircumellipse_alpha hR hEll,
    show D.beta = D.semiMinor ^ 2 by rw [D.semiMinor_sq, abs_of_pos hβ_pos],
    show S.radius ^ 4 / D.semiMinor ^ 2 = (S.radius ^ 2 / D.semiMinor) ^ 2 by ring,
    Real.sqrt_sq (div_nonneg (sq_nonneg _) D.semiMinor_pos.le)]

theorem tangentialCircumellipse_semiMinor {S : EuclideanGeometry.Sphere Plane} {D : CentralConic}
    (hR : 0 < S.radius) (hEll : D.IsEllipse) :
    (tangentialCircumellipse S D hR).semiMinor = S.radius ^ 2 / D.semiMajor := by
  have hE := tangentialCircumellipse_isEllipse hR hEll
  rw [CentralConic.semiMinor_def, abs_of_pos ((CentralConic.isEllipse_iff _).mp hE),
    tangentialCircumellipse_beta hR hEll, ← D.semiMajor_sq,
    show S.radius ^ 4 / D.semiMajor ^ 2 = (S.radius ^ 2 / D.semiMajor) ^ 2 by ring,
    Real.sqrt_sq (div_nonneg (sq_nonneg _) D.semiMajor_pos.le)]

/-- Every tangential triangle of a triangle in `P(S, D)` with `S.center = D.center` is inscribed in
`tangentialCircumellipse S D hR`. -/
theorem tangentialTriangle_isInscribedIn_circumellipse {S : EuclideanGeometry.Sphere Plane}
    {D : CentralConic} {T : Affine.Triangle ℝ Plane}
    (hT : IsInPonceletFamily S D T) (hOD : S.center = D.center) :
    let hR : 0 < S.radius := poncelet_circumradius_eq hT ▸ circumradius_pos T
    let hob : IsObliqueTriangle T :=
      isOblique_of_circumscribed_center ((isInPonceletFamily_iff _ _ _).mp hT).2
        (poncelet_circumcenter_eq hT ▸ hOD)
    IsInscribedIn (tangentialTriangle hob) (tangentialCircumellipse S D hR) := by
  intro hR hob
  rw [isInscribedIn_iff]
  intro i
  set q := tangentialPoints T i
  set O := S.center
  set R := S.radius
  have hO : T.circumcenter = O := poncelet_circumcenter_eq hT
  have hRad : T.circumradius = R := poncelet_circumradius_eq hT
  rw [tangentialTriangle_points, CentralConic.mem_locus_iff, tangentialCircumellipse_center,
    tangentialCircumellipse_quadForm, quadEval2_def, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul]
  have hq_ne : q ≠ O := hO ▸ tangentialPoints_ne_circumcenter' hob i
  set n : Fin 2 → ℝ := WithLp.ofLp (q - O)
  have hn_ne : n ≠ 0 := fun h0 ↦
    hq_ne (sub_eq_zero.mp (plane_ext (congr_fun h0 0) (congr_fun h0 1)))
  have hji : cycJ i ≠ i := by fin_cases i <;> decide
  set p := T.points (cycJ i)
  have hp_inner : dotProduct n (WithLp.ofLp (p - O)) = R ^ 2 := by
    have h1 := inner_vertex_tangentialPoints hob hji
    rw [hO, hRad, inner_plane_eq] at h1
    simpa [n, dotProduct, Fin.sum_univ_two, mul_comm] using h1
  have hL : ∀ x : Plane, x ∈ sideline T i ↔ dotProduct n (WithLp.ofLp (x - p)) = 0 := by
    intro x
    rw [← tangentialPoints_polar_eq_sideline hob i, EuclideanGeometry.Sphere.mem_polar_iff_inner,
      Affine.Simplex.circumsphere_center, Affine.Simplex.circumsphere_radius, hO, hRad,
      vsub_eq_sub, vsub_eq_sub, or_iff_right hR.ne', or_iff_right hq_ne, inner_plane_eq]
    change (x 0 - O 0) * (q 0 - O 0) + (x 1 - O 1) * (q 1 - O 1) = R ^ 2 ↔ _
    have hsplit : dotProduct n (WithLp.ofLp (x - p)) =
        ((x 0 - O 0) * (q 0 - O 0) + (x 1 - O 1) * (q 1 - O 1)) -
          dotProduct n (WithLp.ofLp (p - O)) := by
      simp [n, dotProduct, Fin.sum_univ_two]; ring
    rw [hsplit, hp_inner, sub_eq_zero]
  have hfin : Module.finrank ℝ (sideline T i).direction = 1 := by
    rw [sideline_eq_cycJK]; exact finrank_line_eq_one (vertices_ne T (cycJ_ne_cycK i))
  have htan := (isTangent_of_normal_iff D hfin hn_ne hL).mp
    ((isCircumscribed_iff T D).mp ((isInPonceletFamily_iff _ _ _).mp hT).2 i)
  have hdp_c : dotProduct n (WithLp.ofLp (D.center - p)) = -(R ^ 2) := by
    rw [← hOD, show WithLp.ofLp (O - p) = -WithLp.ofLp (p - O) by ext k; simp,
      dotProduct_neg, hp_inner]
  have hquad : quadEval2 D.invQuadForm n = R ^ 4 := by
    rw [htan.1, hdp_c]; ring
  rw [← hOD, ← quadEval2_def]
  change (R ^ 4)⁻¹ * quadEval2 D.invQuadForm n = 1
  rw [hquad]
  exact inv_mul_cancel₀ (pow_ne_zero 4 hR.ne')

/-- Theorem `thm:5.10` (coordinate-free): if `S.center = D.center` and `(S, D)` is a 3-Poncelet
pair, there is a fixed ellipse `E` centered at `D.center` in which the tangential triangle of every
triangle in `P(S, D)` is inscribed. -/
theorem poncelet_tangential_circumellipse_of_center {S : EuclideanGeometry.Sphere Plane}
    {D : CentralConic} (hOD : S.center = D.center) (hPair : IsThreePonceletPair S D) :
    ∃ E : CentralConic, E.IsEllipse ∧ E.center = D.center ∧
      ∀ (T : Affine.Triangle ℝ Plane) (hT : IsInPonceletFamily S D T),
        IsInscribedIn
          (tangentialTriangle
            (isOblique_of_circumscribed_center ((isInPonceletFamily_iff _ _ _).mp hT).2
              (poncelet_circumcenter_eq hT ▸ hOD))) E := by
  obtain ⟨T₀, hT₀⟩ := (isThreePonceletPair_iff S D).mp hPair
  have hR : 0 < S.radius := poncelet_circumradius_eq hT₀ ▸ circumradius_pos T₀
  have hEll : D.IsEllipse :=
    isEllipse_of_circumscribed_center ((isInPonceletFamily_iff _ _ _).mp hT₀).2
      (poncelet_circumcenter_eq hT₀ ▸ hOD)
  exact ⟨tangentialCircumellipse S D hR, tangentialCircumellipse_isEllipse hR hEll,
    tangentialCircumellipse_center S D hR,
    fun T hT ↦ tangentialTriangle_isInscribedIn_circumellipse hT hOD⟩

/-- Theorem `thm:5.10` standard-form equation (`eq:5.12`): in standard center-case coordinates, the
common circumellipse of all tangential triangles is
`x^2 / (4 R^6 / (R^2 + c^2)^2) + y^2 / (4 R^6 / (R^2 - c^2)^2) = 1`. -/
theorem poncelet_tangential_circumellipse_standard_of_center {R c : ℝ} (hR : 0 < R)
    (hRc : R ^ 2 ≠ c ^ 2) {T : Affine.Triangle ℝ Plane}
    (hT : IsInPonceletFamily { center := 0, radius := R }
      (CentralConic.standardConic ((R ^ 2 + c ^ 2) ^ 2 / (4 * R ^ 2))
        ((R ^ 2 - c ^ 2) ^ 2 / (4 * R ^ 2))
        (by positivity) (div_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr hRc)) (by positivity))) T) :
    let S : EuclideanGeometry.Sphere Plane := { center := 0, radius := R }
    let D := CentralConic.standardConic ((R ^ 2 + c ^ 2) ^ 2 / (4 * R ^ 2))
      ((R ^ 2 - c ^ 2) ^ 2 / (4 * R ^ 2))
      (by positivity) (div_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr hRc)) (by positivity))
    tangentialCircumellipse S D hR =
      CentralConic.standardConic (4 * R ^ 6 / (R ^ 2 + c ^ 2) ^ 2)
        (4 * R ^ 6 / (R ^ 2 - c ^ 2) ^ 2)
        (by positivity) (div_ne_zero (by positivity) (pow_ne_zero 2 (sub_ne_zero.mpr hRc))) ∧
    ∀ i : Fin 3,
      (tangentialPoints T i 0) ^ 2 / (4 * R ^ 6 / (R ^ 2 + c ^ 2) ^ 2) +
        (tangentialPoints T i 1) ^ 2 / (4 * R ^ 6 / (R ^ 2 - c ^ 2) ^ 2) = 1 := by
  intro S D
  have hE_eq : tangentialCircumellipse S D hR =
      CentralConic.standardConic (4 * R ^ 6 / (R ^ 2 + c ^ 2) ^ 2)
        (4 * R ^ 6 / (R ^ 2 - c ^ 2) ^ 2)
        (by positivity) (div_ne_zero (by positivity) (pow_ne_zero 2 (sub_ne_zero.mpr hRc))) := by
    apply CentralConic.ext_locus
    ext p
    rw [CentralConic.mem_locus_coords, tangentialCircumellipse_center,
      tangentialCircumellipse_quadForm, CentralConic.standardConic_center,
      standardConic_invQuadForm', CentralConic.mem_standardConic_locus_iff]
    simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_eq_mul, PiLp.zero_apply, sub_zero, mul_zero, zero_mul, add_zero]
    have hR2p : R ^ 2 + c ^ 2 ≠ 0 := by positivity
    have hR2m : R ^ 2 - c ^ 2 ≠ 0 := sub_ne_zero.mpr hRc
    rw [show S.radius = R from rfl]
    constructor
    · intro h; field_simp [hR.ne', hR2p, hR2m] at h ⊢; linarith
    · intro h; field_simp [hR.ne', hR2p, hR2m] at h ⊢; linarith
  refine ⟨hE_eq, fun i ↦ ?_⟩
  have hmem := (isInscribedIn_iff _ _).mp (tangentialTriangle_isInscribedIn_circumellipse hT
    (CentralConic.standardConic_center _ _ _ _).symm) i
  rwa [tangentialTriangle_points, hE_eq, CentralConic.mem_standardConic_locus_iff] at hmem

/-- Unnamed corollary after `cor:6.1` (`main.tex:1280-1285`, acute case): if an acute triangle `T`
is circumscribed about an ellipse `D` centered at `T.circumcenter`, the concentric circumellipse
`E` of its tangential triangle has semi-major axis `(a + b)^2 / b` and semi-minor axis
`(a + b)^2 / a`. -/
theorem tangential_circumellipse_semiAxes_of_center_acute {D : CentralConic}
    {T : Affine.Triangle ℝ Plane} (hT : IsCircumscribed T D) (hOD : T.circumcenter = D.center)
    (hAc : IsAcuteTriangle T) :
    let E := tangentialCircumellipse T.circumsphere D (circumradius_pos T)
    E.IsEllipse ∧ E.center = D.center ∧
      IsInscribedIn (tangentialTriangle hAc.isOblique) E ∧
      E.semiMajor = (D.semiMajor + D.semiMinor) ^ 2 / D.semiMinor ∧
      E.semiMinor = (D.semiMajor + D.semiMinor) ^ 2 / D.semiMajor := by
  intro _
  have hEll := isEllipse_of_circumscribed_center hT hOD
  have hR_eq := (circumradius_and_dist_OH_of_center_acute (isInPonceletFamily_self hT) hOD hAc).1
  refine ⟨tangentialCircumellipse_isEllipse (circumradius_pos T) hEll,
    tangentialCircumellipse_center _ _ _,
    tangentialTriangle_isInscribedIn_circumellipse (isInPonceletFamily_self hT) hOD,
    by rw [tangentialCircumellipse_semiMajor (circumradius_pos T) hEll, hR_eq],
    by rw [tangentialCircumellipse_semiMinor (circumradius_pos T) hEll, hR_eq]⟩

/-- Unnamed corollary after `cor:6.1` (`main.tex:1280-1285`, obtuse case): if an obtuse triangle
`T` is circumscribed about an ellipse `D` centered at `T.circumcenter`, the concentric
circumellipse `E` of its tangential triangle has semi-major axis `(a - b)^2 / b` and semi-minor
axis `(a - b)^2 / a`. -/
theorem tangential_circumellipse_semiAxes_of_center_obtuse {D : CentralConic}
    {T : Affine.Triangle ℝ Plane} (hT : IsCircumscribed T D) (hOD : T.circumcenter = D.center)
    (hOb : IsObtuseTriangle T) :
    let E := tangentialCircumellipse T.circumsphere D (circumradius_pos T)
    E.IsEllipse ∧ E.center = D.center ∧
      IsInscribedIn (tangentialTriangle (isOblique_of_circumscribed_center hT hOD)) E ∧
      E.semiMajor = (D.semiMajor - D.semiMinor) ^ 2 / D.semiMinor ∧
      E.semiMinor = (D.semiMajor - D.semiMinor) ^ 2 / D.semiMajor := by
  intro _
  have hEll := isEllipse_of_circumscribed_center hT hOD
  have hR_eq := (circumradius_and_dist_OH_of_center_obtuse (isInPonceletFamily_self hT) hOD hOb).1
  refine ⟨tangentialCircumellipse_isEllipse (circumradius_pos T) hEll,
    tangentialCircumellipse_center _ _ _,
    tangentialTriangle_isInscribedIn_circumellipse (isInPonceletFamily_self hT) hOD,
    by rw [tangentialCircumellipse_semiMajor (circumradius_pos T) hEll, hR_eq],
    by rw [tangentialCircumellipse_semiMinor (circumradius_pos T) hEll, hR_eq]⟩

private lemma tangential_circumradius_eq_cube_div_two_mul_axes {D : CentralConic}
    {T : Affine.Triangle ℝ Plane} (hT : IsCircumscribed T D) (hOD : T.circumcenter = D.center) :
    (tangentialTriangle (isOblique_of_circumscribed_center hT hOD)).circumradius =
      T.circumradius ^ 3 / (2 * D.semiMajor * D.semiMinor) := by
  have hR := circumradius_pos T
  obtain ⟨ha, hb, _, _⟩ := semiAxes_of_circumscribed_center hT hOD
  rw [poncelet_tangential_circumradius_of_center hT hOD,
    show T.circumradius ^ 4 - D.linearEccentricity ^ 4 =
      (T.circumradius ^ 2 + D.linearEccentricity ^ 2) *
        (T.circumradius ^ 2 - D.linearEccentricity ^ 2) by ring,
    abs_mul, abs_of_pos (by positivity : 0 < T.circumradius ^ 2 + D.linearEccentricity ^ 2)]
  have h1 : T.circumradius ^ 2 + D.linearEccentricity ^ 2 = 2 * T.circumradius * D.semiMajor := by
    rw [ha]; field_simp [hR.ne']
  have h2 : |T.circumradius ^ 2 - D.linearEccentricity ^ 2| = 2 * T.circumradius * D.semiMinor := by
    rw [hb]; field_simp [hR.ne']
  rw [h1, h2]; field_simp [hR.ne', D.semiMajor_pos.ne', D.semiMinor_pos.ne']

/-- Repaired Corollary `cor:5.20` (acute center case, under Theorem `thm:5.9` rather than
Theorem `thm:5.8`): if `T` is acute and circumscribed about `D` centered at `T.circumcenter`,
the tangential circumradius is `(a + b)^3 / (2 a b)`. -/
theorem tangential_circumradius_of_center_acute {D : CentralConic} {T : Affine.Triangle ℝ Plane}
    (hT : IsCircumscribed T D) (hOD : T.circumcenter = D.center) (hAc : IsAcuteTriangle T) :
    (tangentialTriangle hAc.isOblique).circumradius =
      (D.semiMajor + D.semiMinor) ^ 3 / (2 * D.semiMajor * D.semiMinor) := by
  rw [tangential_circumradius_eq_cube_div_two_mul_axes hT hOD, ← Affine.Simplex.circumsphere_radius,
    (circumradius_and_dist_OH_of_center_acute (isInPonceletFamily_self hT) hOD hAc).1]

/-- Repaired Corollary `cor:5.20` (obtuse center case, under Theorem `thm:5.9` rather than
Theorem `thm:5.8`): if `T` is obtuse and circumscribed about `D` centered at `T.circumcenter`,
the tangential circumradius is `(a - b)^3 / (2 a b)`. -/
theorem tangential_circumradius_of_center_obtuse {D : CentralConic} {T : Affine.Triangle ℝ Plane}
    (hT : IsCircumscribed T D) (hOD : T.circumcenter = D.center) (hOb : IsObtuseTriangle T) :
    (tangentialTriangle (isOblique_of_circumscribed_center hT hOD)).circumradius =
      (D.semiMajor - D.semiMinor) ^ 3 / (2 * D.semiMajor * D.semiMinor) := by
  rw [tangential_circumradius_eq_cube_div_two_mul_axes hT hOD, ← Affine.Simplex.circumsphere_radius,
    (circumradius_and_dist_OH_of_center_obtuse (isInPonceletFamily_self hT) hOD hOb).1]

/-- Under the literal focus-case hypothesis of Corollary `cor:5.20` (`thm:5.8`) with `b < a`, the
tangential circumradius `4 a^3 / b^2` is strictly larger than `(a + b)^3 / (2 a b)`. -/
theorem tangential_circumradius_ne_cor_5_20_of_focus {D : CentralConic}
    {T : Affine.Triangle ℝ Plane} (hT : IsCircumscribed T D) (hOF : D.IsFocus T.circumcenter)
    (hba : D.semiMinor < D.semiMajor) :
    (tangentialTriangle (isOblique_of_circumscribed_focus hT hOF)).circumradius ≠
      (D.semiMajor + D.semiMinor) ^ 3 / (2 * D.semiMajor * D.semiMinor) := by
  rw [tangential_circumradius_of_focus hT hOF]
  have ha := D.semiMajor_pos; have hb := D.semiMinor_pos
  intro heq
  have hmul : 8 * D.semiMajor ^ 4 = D.semiMinor * (D.semiMajor + D.semiMinor) ^ 3 := by
    field_simp [ha.ne', hb.ne'] at heq; linarith
  have hlt1 : (D.semiMajor + D.semiMinor) ^ 3 < (2 * D.semiMajor) ^ 3 :=
    pow_lt_pow_left₀ (by linarith) (by positivity) (by norm_num)
  have hlt2 := mul_lt_mul'' hba hlt1 hb.le (by positivity)
  linarith [show D.semiMajor * (2 * D.semiMajor) ^ 3 = 8 * D.semiMajor ^ 4 by ring]

/-- Explicit counterexample to the literal source statement of Corollary `cor:5.20` citing
Theorem `thm:5.8`: for `D = standardConic (25/4) 4` (`a = 5/2`, `b = 2`, `c = 3/2`) and
`S = { center := pt (3/2) 0, radius := 5 }`, there is an acute triangle `T ∈ P(S, D)` with
`D.IsFocus S.center` whose tangential circumradius is `125 / 8 ≠ 729 / 80`. -/
theorem cor_5_20_fails_of_focus :
    ∃ (S : EuclideanGeometry.Sphere Plane) (D : CentralConic)
      (T : Affine.Triangle ℝ Plane) (hAc : IsAcuteTriangle T),
      IsInPonceletFamily S D T ∧ D.IsFocus S.center ∧ D.IsEllipse ∧
      D.semiMinor < D.semiMajor ∧
      (tangentialTriangle hAc.isOblique).circumradius ≠
        (D.semiMajor + D.semiMinor) ^ 3 / (2 * D.semiMajor * D.semiMinor) := by
  let D := CentralConic.standardConic (25 / 4) 4 (by norm_num) (by norm_num)
  let S : EuclideanGeometry.Sphere Plane := { center := pt (3 / 2) 0, radius := 5 }
  have hα : D.alpha = 25 / 4 := standardConic_alpha' _ _ (by norm_num)
  have hβ : D.beta = 4 := standardConic_beta' _ _ (by norm_num)
  have hEll : D.IsEllipse := by rw [CentralConic.isEllipse_iff, hβ]; norm_num
  have hF : D.IsFocus S.center := tangential_standardConic_isFocus _ _ (by norm_num)
  have ha_val : D.semiMajor = 5 / 2 := by
    rw [D.semiMajor_def, hα, show (25 / 4 : ℝ) = (5 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hb_val : D.semiMinor = 2 := by
    rw [D.semiMinor_def, hβ, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hba : D.semiMinor < D.semiMajor := by rw [ha_val, hb_val]; norm_num
  have hce : (S.radius ^ 2 - dist S.center S.center ^ 2) *
      (S.radius ^ 2 - dist S.center (Equiv.pointReflection D.center S.center) ^ 2) =
      4 * D.conicSign * D.semiMinor ^ 2 * S.radius ^ 2 := by
    have hdist : dist S.center (Equiv.pointReflection D.center S.center) ^ 2 = 9 := by
      rw [CentralConic.standardConic_center, Equiv.pointReflection_apply, vsub_eq_sub, vadd_eq_add,
        dist_sq_plane_eq]; simp [S]; norm_num
    rw [dist_self, CentralConic.conicSign_of_isEllipse hEll, hb_val, hdist]
    change (5 ^ 2 - 0 ^ 2) * (5 ^ 2 - 9) = 4 * 1 * 2 ^ 2 * 5 ^ 2; norm_num
  have hp_mem : pt (13 / 2) 0 ∈ (S : Set Plane) ∩ D.exteriorRegion := by
    refine ⟨?_, ?_⟩
    · change pt (13 / 2) 0 ∈ S
      rw [EuclideanGeometry.mem_sphere, ← sq_eq_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 5),
        dist_sq_plane_eq]; simp [S]; norm_num
    · rw [CentralConic.mem_exteriorRegion_iff, hβ, CentralConic.standardConic_center, sub_zero]
      have hq : D.quadForm = Matrix.of ![![(25 / 4 : ℝ)⁻¹, 0], ![0, (4 : ℝ)⁻¹]] := by
        rw [show D.quadForm = D.invQuadForm⁻¹ from by
            rw [CentralConic.invQuadForm_def,
              Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr D.det_ne_zero)],
          standardConic_invQuadForm', Matrix.inv_def, Matrix.adjugate_fin_two, Matrix.det_fin_two]
        ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
      rw [hq, quadEval2_apply]; simp; norm_num
  obtain ⟨T, hT⟩ := (isThreePonceletPair_iff S D).mp
    ((poncelet_chapple_euler_iff (by norm_num : (0 : ℝ) < S.radius) hF).mpr
      ⟨hce, ⟨pt (13 / 2) 0, hp_mem⟩⟩)
  have hAc : IsAcuteTriangle T := (isAcuteTriangle_iff_isEllipse_of_focus hT hF).mpr hEll
  exact ⟨S, D, T, hAc, hT, hF, hEll, hba,
    tangential_circumradius_ne_cor_5_20_of_focus
      ((isInPonceletFamily_iff _ _ _).mp hT).2 (poncelet_circumcenter_eq hT ▸ hF) hba⟩

end CenterCase

end Papers.arxiv_2603_28822
