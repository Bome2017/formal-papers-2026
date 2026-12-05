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

public import Papers.arxiv_2603_28822.PonceletFoundations
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Section 1 Poncelet Theorems, Confocal Uniqueness, and Orthocenter Invariance

Completes Section 1 of `arXiv:2603.28822v1` and establishes the two foundational theorems cited
from `Dragovic-Murad2025c` directly under standard Lean axioms:

* `poncelet_triangle_vertex_properties`: vertices of any triangle in `P(S, D)` lie in
  `D.exteriorRegion` and outside `D.pedalCurve O`.
* Theorem `thm:1.1` (`eq:1.1`): Chapple--Euler relation
  `(R^2 - d_+^2)(R^2 - d_-^2) = 4 ε b^2 R^2` (`poncelet_chapple_euler_forward` and repaired
  converse `poncelet_chapple_euler_iff`).
* Theorem `thm:1.2` (`eq:1.2`): orthocenter locus circle
  `dist H (pointReflection D.center O) = d_+ d_- / R` (`poncelet_orthocenter_dist`).
* Corollary `cor:1.1`: `O = F_+ ⇒ H = F_-` (`poncelet_orthocenter_eq_other_focus`).
* Theorem `thm:1.3`: ellipse vs hyperbola relative position of foci (`poncelet_conic_type_iff`).
* Confocal uniqueness (`Dragovic-Murad2025c`, Lemma 3.2): two central conics sharing foci and a
  3-Poncelet circle coincide (`confocal_poncelet_unique`).
* `|OH|` invariance (`Dragovic-Murad2025c`, Theorem 3.4): `|OH|` is constant on `P(S, D)` iff
  `O = D.center` or `D.IsFocus O` (`poncelet_dist_OH_invariant_iff`).

## Source correspondence

* `main.tex` (`arXiv:2603.28822v1`):
  Section 1 and cited invariance/uniqueness results
  from `Dragovic-Murad2025c` used in Section 5.

## Formalization Notes

* Theorem `thm:1.1` (converse): the arithmetic relation `(R^2 - d_+^2)(R^2 - d_-^2) = 4 ε b^2 R^2`
  alone admits circles disjoint from `D.exteriorRegion` (e.g. an ellipse strictly containing `S`);
  real circumscribed triangles exist iff `(R^2 - d_+^2)(R^2 - d_-^2) = 4 ε b^2 R^2` holds and
  `((S : Set Plane) ∩ D.exteriorRegion).Nonempty` (`poncelet_chapple_euler_iff`).
-/

public section

namespace Papers.arxiv_2603_28822

open Matrix EuclideanGeometry InnerProductSpace Complex Polynomial
open scoped RealInnerProductSpace

section SectionOneTheorems

private lemma complex_ne_zero_of_mul_star_R {z : ℂ} {R : ℝ} (hR : 0 < R)
    (hz : z * star z = (R : ℂ) ^ 2) : z ≠ 0 := by
  intro h
  rw [h, zero_mul] at hz
  have hre := congr_arg Complex.re hz
  have hR2 : ((R : ℂ) ^ 2).re = R ^ 2 := by
    have : (R : ℂ) ^ 2 = ((R ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.ofReal_re]
  rw [Complex.zero_re, hR2] at hre
  nlinarith [sq_pos_of_pos hR]

private lemma poncelet_triangle_vieta {D : CentralConic} {F : Plane} (hF : D.IsFocus F)
    {S : EuclideanGeometry.Sphere Plane} {T : Affine.Triangle ℝ Plane}
    (hT : IsInPonceletFamily S D T) :
    let O := S.center
    let R := S.radius
    let u := toC (T.points 0 - O)
    let w₁ := toC (T.points 1 - O)
    let w₂ := toC (T.points 2 - O)
    let m := toC (D.center - O)
    let f₀ := toC (F - D.center)
    0 < R ∧ u * star u = (R : ℂ) ^ 2 ∧ w₁ * star w₁ = (R : ℂ) ^ 2 ∧
      w₂ * star w₂ = (R : ℂ) ^ 2 ∧ w₁ ≠ w₂ ∧ u ≠ w₁ ∧ u ≠ w₂ ∧
      ponceletA R m f₀ u ≠ 0 ∧ ponceletC R m f₀ u ≠ 0 ∧
      ponceletA R m f₀ u * (w₁ + w₂) + ponceletB D.beta R m f₀ u = 0 ∧
      ponceletA R m f₀ u * (w₁ * w₂) - ponceletC R m f₀ u = 0 ∧
      ponceletC R m f₀ u * (star w₁ + star w₂) + (R : ℂ) ^ 2 * ponceletB D.beta R m f₀ u = 0 ∧
      ponceletQ D.beta R m f₀ u w₁ = 0 ∧ ponceletQ D.beta R m f₀ u w₂ = 0 ∧
      ponceletQ D.beta R m f₀ w₁ w₂ = 0 ∧ ponceletNF D.beta R f₀ u w₁ ≠ 0 ∧
      ponceletNF D.beta R f₀ u w₂ ≠ 0 ∧ ponceletQ D.beta R m f₀ u u ≠ 0 := by
  intro O R u w₁ w₂ m f₀
  rw [isInPonceletFamily_iff] at hT
  rcases hT with ⟨hcirc, hsub⟩
  rw [isCircumscribed_iff] at hsub
  have hR : 0 < R := by
    change 0 < S.radius
    rw [← hcirc]
    exact circumradius_pos T
  have dist_pt (i : Fin 3) : dist (T.points i) O = R := by
    have hmem : T.points i ∈ T.circumsphere := T.mem_circumsphere i
    rw [hcirc, EuclideanGeometry.mem_sphere] at hmem
    exact hmem
  have hu : u * star u = (R : ℂ) ^ 2 := by rw [toC_mul_star, ← dist_eq_norm, dist_pt 0]
  have hw1 : w₁ * star w₁ = (R : ℂ) ^ 2 := by rw [toC_mul_star, ← dist_eq_norm, dist_pt 1]
  have hw2 : w₂ * star w₂ = (R : ℂ) ^ 2 := by rw [toC_mul_star, ← dist_eq_norm, dist_pt 2]
  have hne01 : T.points 0 ≠ T.points 1 := vertices_ne T (by decide)
  have hne02 : T.points 0 ≠ T.points 2 := vertices_ne T (by decide)
  have hne12 : T.points 1 ≠ T.points 2 := vertices_ne T (by decide)
  have huw1 : u ≠ w₁ := fun e ↦ hne01 (sub_left_inj.mp (toC_inj e))
  have huw2 : u ≠ w₂ := fun e ↦ hne02 (sub_left_inj.mp (toC_inj e))
  have hw12 : w₁ ≠ w₂ := fun e ↦ hne12 (sub_left_inj.mp (toC_inj e))
  have ht2 := hsub 2
  rw [sideline_two] at ht2
  have hQ01 : ponceletQ D.beta R m f₀ u w₁ = 0 ∧ ponceletNF D.beta R f₀ u w₁ ≠ 0 :=
    (isTangent_line_iff_ponceletQ hF hR (dist_pt 0) (dist_pt 1) hne01).mp ht2
  have ht1 := hsub 1
  rw [sideline_one] at ht1
  have hQ20 : ponceletQ D.beta R m f₀ w₂ u = 0 ∧ ponceletNF D.beta R f₀ w₂ u ≠ 0 :=
    (isTangent_line_iff_ponceletQ hF hR (dist_pt 2) (dist_pt 0) hne02.symm).mp ht1
  have hQ02 : ponceletQ D.beta R m f₀ u w₂ = 0 := by
    rw [ponceletQ_symm]; exact hQ20.1
  have hnf02 : ponceletNF D.beta R f₀ u w₂ ≠ 0 := by
    intro h0
    apply hQ20.2
    simpa only [ponceletNF_def, mul_comm, mul_assoc, mul_left_comm] using h0
  have ht0 := hsub 0
  rw [sideline_zero] at ht0
  have hQ12 : ponceletQ D.beta R m f₀ w₁ w₂ = 0 :=
    ((isTangent_line_iff_ponceletQ hF hR (dist_pt 1) (dist_pt 2) hne12).mp ht0).1
  have hF_not0 : T.points 0 ≠ F := by
    intro heq
    apply focus_not_mem_of_isTangent hF ht2
    rw [← heq]
    exact left_mem_affineSpan_pair _ _ _
  have hF2_not0 : T.points 0 ≠ Equiv.pointReflection D.center F := by
    intro heq
    apply focus_not_mem_of_isTangent (CentralConic.isFocus_pointReflection_center hF) ht2
    rw [← heq]
    exact left_mem_affineSpan_pair _ _ _
  have hup : u ≠ m + f₀ := by
    intro h
    apply hF_not0
    have hc : toC (T.points 0 - O) = toC (F - O) := by
      have hdiff : F - O = (D.center - O) + (F - D.center) := by abel
      rw [hdiff, toC_add (D.center - O) (F - D.center)]
      exact h
    exact sub_left_inj.mp (toC_inj hc)
  have hum : u ≠ m - f₀ := by
    intro h
    apply hF2_not0
    have hc : toC (T.points 0 - O) = toC (Equiv.pointReflection D.center F - O) := by
      have hdiff : Equiv.pointReflection D.center F - O = (D.center - O) - (F - D.center) := by
        rw [Equiv.pointReflection_apply, vsub_eq_sub, vadd_eq_add]; abel
      rw [hdiff, toC_sub (D.center - O) (F - D.center)]
      exact h
    exact sub_left_inj.mp (toC_inj hc)
  have hA : ponceletA R m f₀ u ≠ 0 := ponceletA_ne_zero_of_ne_focus hR hu hup hum
  have hC : ponceletC R m f₀ u ≠ 0 := ponceletC_ne_zero_of_ne_focus hR hup hum
  have hw1_q := hQ01.1
  have hw2_q := hQ02
  rw [ponceletQ_eq_quadratic] at hw1_q hw2_q
  have hdiff : ponceletA R m f₀ u * (w₁ - w₂) *
      (ponceletA R m f₀ u * (w₁ + w₂) + ponceletB D.beta R m f₀ u) = 0 := by
    linear_combination ponceletA R m f₀ u * (hw1_q - hw2_q)
  have hsum : ponceletA R m f₀ u * (w₁ + w₂) + ponceletB D.beta R m f₀ u = 0 := by
    rcases mul_eq_zero.mp hdiff with h0 | h0
    · exact absurd (mul_eq_zero.mp h0) (not_or.mpr ⟨hA, sub_ne_zero.mpr hw12⟩)
    · exact h0
  have hprod : ponceletA R m f₀ u * (w₁ * w₂) - ponceletC R m f₀ u = 0 := by
    linear_combination w₁ * hsum - hw1_q
  have hQuu : ponceletQ D.beta R m f₀ u u ≠ 0 := by
    have hS : ponceletA R m f₀ u * (w₁ + w₂) = -ponceletB D.beta R m f₀ u :=
      eq_neg_of_add_eq_zero_left hsum
    have hP : ponceletA R m f₀ u * (w₁ * w₂) = ponceletC R m f₀ u := sub_eq_zero.mp hprod
    have hfac : ponceletA R m f₀ u * (u - w₁) * (u - w₂) = ponceletQ D.beta R m f₀ u u := by
      rw [ponceletQ_eq_quadratic]
      calc ponceletA R m f₀ u * (u - w₁) * (u - w₂)
          = ponceletA R m f₀ u * u ^ 2 - (ponceletA R m f₀ u * (w₁ + w₂)) * u +
              ponceletA R m f₀ u * (w₁ * w₂) := by ring
        _ = ponceletA R m f₀ u * u ^ 2 + ponceletB D.beta R m f₀ u * u +
              ponceletC R m f₀ u := by rw [hS, hP]; ring
    rw [← hfac]
    exact mul_ne_zero (mul_ne_zero hA (sub_ne_zero.mpr huw1)) (sub_ne_zero.mpr huw2)
  have hstar_sum : ponceletC R m f₀ u * (star w₁ + star w₂) +
      (R : ℂ) ^ 2 * ponceletB D.beta R m f₀ u = 0 := by
    have hw1_ne : w₁ ≠ 0 := complex_ne_zero_of_mul_star_R hR hw1
    have hw2_ne : w₂ ≠ 0 := complex_ne_zero_of_mul_star_R hR hw2
    have hsw1 : star w₁ = (R : ℂ) ^ 2 / w₁ := star_eq_sq_div_of_norm hR hw1
    have hsw2 : star w₂ = (R : ℂ) ^ 2 / w₂ := star_eq_sq_div_of_norm hR hw2
    have hsw_sum : (w₁ * w₂) * (star w₁ + star w₂) = (R : ℂ) ^ 2 * (w₁ + w₂) := by
      rw [hsw1, hsw2]; field_simp [hw1_ne, hw2_ne]; ring
    have hC_eq : ponceletC R m f₀ u = ponceletA R m f₀ u * (w₁ * w₂) :=
      (sub_eq_zero.mp hprod).symm
    have hB_eq : ponceletB D.beta R m f₀ u = -(ponceletA R m f₀ u * (w₁ + w₂)) :=
      eq_neg_of_add_eq_zero_right hsum
    rw [hC_eq, hB_eq, mul_assoc, hsw_sum]
    ring
  exact ⟨hR, hu, hw1, hw2, hw12, huw1, huw2, hA, hC, hsum, hprod, hstar_sum, hQ01.1, hQ02, hQ12,
    hQ01.2, hnf02, hQuu⟩

/-- Vertices of any triangle circumscribed about `D` on circumcircle `S` lie in `D.exteriorRegion`
and outside `D.pedalCurve S.center`. -/
theorem poncelet_triangle_vertex_properties {D : CentralConic} {S : EuclideanGeometry.Sphere Plane}
    {T : Affine.Triangle ℝ Plane} (hT : IsInPonceletFamily S D T) (i : Fin 3) :
    T.points i ∈ D.exteriorRegion ∧ T.points i ∉ D.pedalCurve S.center := by
  obtain ⟨F, hF⟩ := D.exists_focus
  have hperm : ∀ T' : Affine.Triangle ℝ Plane, IsInPonceletFamily S D T' →
      T'.points 0 ∈ D.exteriorRegion ∧ T'.points 0 ∉ D.pedalCurve S.center := by
    intro T' hT'
    obtain ⟨hR, _, hw1, hw2, hw12, _, _, _, _, _, _, _, hQ01, hQ02, _, _, _, hQuu⟩ :=
      poncelet_triangle_vieta hF hT'
    have hT'_eq := hT'
    rw [isInPonceletFamily_iff] at hT'_eq
    have hp0 : dist (T'.points 0) S.center = S.radius := by
      have hm := T'.mem_circumsphere 0
      rw [hT'_eq.1, EuclideanGeometry.mem_sphere] at hm
      exact hm
    have hsub := hT'_eq.2
    rw [isCircumscribed_iff] at hsub
    have hF1 : T'.points 0 ≠ F := by
      intro heq
      apply focus_not_mem_of_isTangent hF (hsub 2)
      rw [sideline_two, ← heq]
      exact left_mem_affineSpan_pair _ _ _
    have hF2 : T'.points 0 ≠ Equiv.pointReflection D.center F := by
      intro heq
      apply focus_not_mem_of_isTangent (CentralConic.isFocus_pointReflection_center hF) (hsub 2)
      rw [sideline_two, ← heq]
      exact left_mem_affineSpan_pair _ _ _
    have hext : T'.points 0 ∈ D.exteriorRegion :=
      (poncelet_roots_on_circle hF hR hp0 hF1 hF2 hw12 hQ01 hQ02).mp ⟨hw1, hw2⟩
    have hnot_ped : T'.points 0 ∉ D.pedalCurve S.center := fun hped ↦
      hQuu (ponceletQ_self_eq_zero_of_mem_pedalCurve hF hR hp0 hped)
    exact ⟨hext, hnot_ped⟩
  have hT_eq := hT
  rw [isInPonceletFamily_iff] at hT_eq
  rcases hT_eq with ⟨hcirc, hsub⟩
  rw [isCircumscribed_iff] at hsub
  fin_cases i
  · exact hperm T hT
  · let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let T' : Affine.Triangle ℝ Plane := T.reindex σ
    have hT' : IsInPonceletFamily S D T' := by
      rw [isInPonceletFamily_iff]
      refine ⟨?_, ?_⟩
      · change (T.reindex σ).circumsphere = S
        rw [Affine.Simplex.circumsphere_reindex]
        exact hcirc
      · rw [isCircumscribed_iff]
        intro j
        fin_cases j
        · change D.IsTangent (sideline (T.reindex σ) 0)
          rw [sideline_zero]
          change D.IsTangent (line[ℝ, T.points (σ 1), T.points (σ 2)])
          have hσ1 : σ 1 = 0 := by decide
          have hσ2 : σ 2 = 2 := by decide
          rw [hσ1, hσ2, AffineSubspace.affineSpan_pair_comm, ← sideline_one]
          exact hsub 1
        · change D.IsTangent (sideline (T.reindex σ) 1)
          rw [sideline_one]
          change D.IsTangent (line[ℝ, T.points (σ 2), T.points (σ 0)])
          have hσ2 : σ 2 = 2 := by decide
          have hσ0 : σ 0 = 1 := by decide
          rw [hσ2, hσ0, AffineSubspace.affineSpan_pair_comm, ← sideline_zero]
          exact hsub 0
        · change D.IsTangent (sideline (T.reindex σ) 2)
          rw [sideline_two]
          change D.IsTangent (line[ℝ, T.points (σ 0), T.points (σ 1)])
          have hσ0 : σ 0 = 1 := by decide
          have hσ1 : σ 1 = 0 := by decide
          rw [hσ0, hσ1, AffineSubspace.affineSpan_pair_comm, ← sideline_two]
          exact hsub 2
    exact hperm T' hT'
  · let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
    let T' : Affine.Triangle ℝ Plane := T.reindex σ
    have hT' : IsInPonceletFamily S D T' := by
      rw [isInPonceletFamily_iff]
      refine ⟨?_, ?_⟩
      · change (T.reindex σ).circumsphere = S
        rw [Affine.Simplex.circumsphere_reindex]
        exact hcirc
      · rw [isCircumscribed_iff]
        intro j
        fin_cases j
        · change D.IsTangent (sideline (T.reindex σ) 0)
          rw [sideline_zero]
          change D.IsTangent (line[ℝ, T.points (σ 1), T.points (σ 2)])
          have hσ1 : σ 1 = 1 := by decide
          have hσ2 : σ 2 = 0 := by decide
          rw [hσ1, hσ2, AffineSubspace.affineSpan_pair_comm, ← sideline_two]
          exact hsub 2
        · change D.IsTangent (sideline (T.reindex σ) 1)
          rw [sideline_one]
          change D.IsTangent (line[ℝ, T.points (σ 2), T.points (σ 0)])
          have hσ2 : σ 2 = 0 := by decide
          have hσ0 : σ 0 = 2 := by decide
          rw [hσ2, hσ0, AffineSubspace.affineSpan_pair_comm, ← sideline_one]
          exact hsub 1
        · change D.IsTangent (sideline (T.reindex σ) 2)
          rw [sideline_two]
          change D.IsTangent (line[ℝ, T.points (σ 0), T.points (σ 1)])
          have hσ0 : σ 0 = 2 := by decide
          have hσ1 : σ 1 = 1 := by decide
          rw [hσ0, hσ1, AffineSubspace.affineSpan_pair_comm, ← sideline_zero]
          exact hsub 0
    exact hperm T' hT'

/-- Forward direction of Theorem `thm:1.1` (`eq:1.1`): if a triangle on `S` is circumscribed
about `D`, then `(R^2 - d_+^2) * (R^2 - d_-^2) = 4 * ε * b^2 * R^2`. -/
theorem poncelet_chapple_euler_forward {D : CentralConic} {S : EuclideanGeometry.Sphere Plane}
    {T : Affine.Triangle ℝ Plane} (hT : IsInPonceletFamily S D T) {F : Plane} (hF : D.IsFocus F) :
    (S.radius ^ 2 - dist S.center F ^ 2) *
        (S.radius ^ 2 - dist S.center (Equiv.pointReflection D.center F) ^ 2) =
      4 * D.conicSign * D.semiMinor ^ 2 * S.radius ^ 2 := by
  obtain ⟨hR, _, _, _, _, _, _, _, _, hsum, hprod, _, _, _, hQ12, _, _, hQuu⟩ :=
    poncelet_triangle_vieta hF hT
  have hdiv := poncelet_vieta_Q_division D.beta S.radius (toC (D.center - S.center))
    (toC (F - D.center)) (toC (T.points 0 - S.center)) (toC (T.points 1 - S.center))
    (toC (T.points 2 - S.center)) hsum hprod
  rw [hQ12, mul_zero] at hdiv
  have hR0 : (S.radius : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hCE : ponceletCE D.beta S.radius (toC (D.center - S.center)) (toC (F - D.center)) = 0 := by
    have hfac := (mul_eq_zero.mp hdiv.symm).resolve_right hQuu
    exact (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 4 hR0)
  exact (ponceletCE_eq_zero_iff D hF S.center S.radius).mp hCE

/-- Repaired full equivalence of Theorem `thm:1.1` (`eq:1.1`): a circle `S` with `0 < S.radius`
and central conic `D` admit a circumscribed triangle inscribed in `S` if and only if the
Chapple--Euler identity `(R^2 - d_+^2)(R^2 - d_-^2) = 4 ε b^2 R^2` holds and `S` intersects
`D.exteriorRegion`. -/
theorem poncelet_chapple_euler_iff {D : CentralConic} {S : EuclideanGeometry.Sphere Plane}
    (hR : 0 < S.radius) {F : Plane} (hF : D.IsFocus F) :
    IsThreePonceletPair S D ↔
      ((S.radius ^ 2 - dist S.center F ^ 2) *
          (S.radius ^ 2 - dist S.center (Equiv.pointReflection D.center F) ^ 2) =
        4 * D.conicSign * D.semiMinor ^ 2 * S.radius ^ 2 ∧
        ((S : Set Plane) ∩ D.exteriorRegion).Nonempty) := by
  rw [isThreePonceletPair_iff]
  constructor
  · rintro ⟨T, hT⟩
    refine ⟨poncelet_chapple_euler_forward hT hF, ?_⟩
    have hp0S : T.points 0 ∈ S := by
      have hT_eq := hT
      rw [isInPonceletFamily_iff] at hT_eq
      rw [← hT_eq.1]
      exact T.mem_circumsphere 0
    exact ⟨T.points 0, hp0S, (poncelet_triangle_vertex_properties hT 0).1⟩
  · rintro ⟨hce, ⟨p₀, hp₀S, hp₀E⟩⟩
    have hCE : ponceletCE D.beta S.radius (toC (D.center - S.center)) (toC (F - D.center)) = 0 :=
      (ponceletCE_eq_zero_iff D hF S.center S.radius).mpr hce
    have hinf := infinite_exterior_circle_arc_sdiff hR hp₀S hp₀E
      (ponceletExceptionSet D F S) (ponceletExceptionSet_finite hF hR hCE)
    obtain ⟨p, ⟨⟨hpS, hpE⟩, hpBad⟩⟩ := hinf.nonempty
    obtain ⟨T, hT, _⟩ := poncelet_vertex_completion hF hR hCE hpS hpE hpBad
    exact ⟨T, hT⟩

/-- Theorem `thm:1.2` (`eq:1.2`): for any triangle `T` with circumcircle `S` circumscribed about
`D`, the orthocenter `T.orthocenter` lies at distance `d_+ d_- / R` from
`Equiv.pointReflection D.center S.center`. -/
theorem poncelet_orthocenter_dist {D : CentralConic} {S : EuclideanGeometry.Sphere Plane}
    {T : Affine.Triangle ℝ Plane} (hT : IsInPonceletFamily S D T) {F : Plane} (hF : D.IsFocus F) :
    dist T.orthocenter (Equiv.pointReflection D.center S.center) =
      dist S.center F * dist S.center (Equiv.pointReflection D.center F) / S.radius := by
  obtain ⟨hR, hu, _, _, _, _, _, hA, hC, hsum, _, hstar_sum, _, _, _, _, _, _⟩ :=
    poncelet_triangle_vieta hF hT
  have hT_eq := hT
  rw [isInPonceletFamily_iff] at hT_eq
  have hCE_real := poncelet_chapple_euler_forward hT hF
  have hCE : ponceletCE D.beta S.radius (toC (D.center - S.center)) (toC (F - D.center)) = 0 :=
    (ponceletCE_eq_zero_iff D hF S.center S.radius).mpr hCE_real
  let O := S.center
  let R := S.radius
  let u := toC (T.points 0 - O)
  let w₁ := toC (T.points 1 - O)
  let w₂ := toC (T.points 2 - O)
  let m := toC (D.center - O)
  let f₀ := toC (F - D.center)
  have hdiv := poncelet_vieta_orthocenter_division hR m f₀ u w₁ w₂ hu hsum hstar_sum
  rw [hCE, mul_zero, zero_mul] at hdiv
  have hu0 : u ≠ 0 := complex_ne_zero_of_mul_star_R hR hu
  have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hcoef : u * ponceletA R m f₀ u * ponceletC R m f₀ u * (R : ℂ) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hu0 hA) hC) (pow_ne_zero 2 hR0)
  have heq_c : (u + w₁ + w₂ - 2 * m) * (star u + star w₁ + star w₂ - 2 * star m) =
      ((m + f₀) * (star m + star f₀) * ((m - f₀) * (star m - star f₀))) / (R : ℂ) ^ 2 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hdiv).resolve_left hcoef)
  have hO_eq : O = T.circumcenter := by
    have := congr_arg EuclideanGeometry.Sphere.center hT_eq.1
    simpa [Affine.Simplex.circumsphere_center] using this.symm
  have hHO : T.orthocenter - Equiv.pointReflection D.center O =
      (T.points 0 - O) + (T.points 1 - O) + (T.points 2 - O) - (2 : ℝ) • (D.center - O) := by
    have hs := orthocenter_sub_circumcenter_eq T
    rw [← hO_eq] at hs
    rw [Equiv.pointReflection_apply, vsub_eq_sub, vadd_eq_add]
    ext k
    have hk := congr_arg (fun p : Plane ↦ p k) hs
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hk ⊢
    linarith
  have h2m : toC ((2 : ℝ) • (D.center - O)) = 2 * m := by
    rw [toC_smul]
    push_cast
    rfl
  have hH_c : toC (T.orthocenter - Equiv.pointReflection D.center O) = u + w₁ + w₂ - 2 * m := by
    rw [hHO, toC_sub, toC_add, toC_add, h2m]
  have hlhs_re : ((u + w₁ + w₂ - 2 * m) * (star u + star w₁ + star w₂ - 2 * star m)) =
      ((dist T.orthocenter (Equiv.pointReflection D.center O) ^ 2 : ℝ) : ℂ) := by
    have hst : star u + star w₁ + star w₂ - 2 * star m = star (u + w₁ + w₂ - 2 * m) := by
      simp only [star_sub, star_add, star_mul, star_ofNat]
      ring
    rw [hst, ← hH_c, toC_mul_star, ← dist_eq_norm]
    push_cast; ring
  have hrhs1 : (m + f₀) * (star m + star f₀) = ((dist O F ^ 2 : ℝ) : ℂ) := by
    have hadd : m + f₀ = toC (F - O) := by
      dsimp [m, f₀]; rw [← toC_add, show (D.center - O) + (F - D.center) = F - O by abel]
    rw [show star m + star f₀ = star (m + f₀) by simp, hadd, toC_mul_star, ← dist_eq_norm,
      dist_comm F O]
    push_cast; ring
  have hrhs2 : (m - f₀) * (star m - star f₀) =
      ((dist O (Equiv.pointReflection D.center F) ^ 2 : ℝ) : ℂ) := by
    have hsub : m - f₀ = toC (Equiv.pointReflection D.center F - O) := by
      dsimp [m, f₀]; rw [← toC_sub]; congr 1
      rw [Equiv.pointReflection_apply, vsub_eq_sub, vadd_eq_add]; abel
    rw [show star m - star f₀ = star (m - f₀) by simp, hsub, toC_mul_star, ← dist_eq_norm,
      dist_comm (Equiv.pointReflection D.center F) O]
    push_cast; ring
  rw [hlhs_re, hrhs1, hrhs2] at heq_c
  have hreal_sq : dist T.orthocenter (Equiv.pointReflection D.center O) ^ 2 =
      (dist O F * dist O (Equiv.pointReflection D.center F) / R) ^ 2 := by
    have h := congr_arg Complex.re heq_c
    have hc1 : (((((dist O F ^ 2 : ℝ) : ℂ) *
        ((dist O (Equiv.pointReflection D.center F) ^ 2 : ℝ) : ℂ)) / (R : ℂ) ^ 2)).re =
        dist O F ^ 2 * dist O (Equiv.pointReflection D.center F) ^ 2 / R ^ 2 := by
      have hcast : (((dist O F ^ 2 : ℝ) : ℂ) *
          ((dist O (Equiv.pointReflection D.center F) ^ 2 : ℝ) : ℂ)) / (R : ℂ) ^ 2 =
          ((dist O F ^ 2 * dist O (Equiv.pointReflection D.center F) ^ 2 / R ^ 2 : ℝ) : ℂ) := by
        push_cast; ring
      rw [hcast, Complex.ofReal_re]
    rw [Complex.ofReal_re, hc1] at h
    linarith [show (dist O F * dist O (Equiv.pointReflection D.center F) / R) ^ 2 =
        dist O F ^ 2 * dist O (Equiv.pointReflection D.center F) ^ 2 / R ^ 2 by ring]
  have hnonneg : 0 ≤ dist O F * dist O (Equiv.pointReflection D.center F) / R := by
    positivity
  nlinarith [dist_nonneg (x := T.orthocenter) (y := Equiv.pointReflection D.center O), hnonneg]

/-- Corollary `cor:1.1`: if one focus of `D` coincides with the circumcenter `S.center`, then
the orthocenter coincides with the other focus `Equiv.pointReflection D.center F`. -/
theorem poncelet_orthocenter_eq_other_focus {D : CentralConic}
    {S : EuclideanGeometry.Sphere Plane} {T : Affine.Triangle ℝ Plane}
    (hT : IsInPonceletFamily S D T) {F : Plane} (hF : D.IsFocus F) (hOF : S.center = F) :
    T.orthocenter = Equiv.pointReflection D.center F := by
  have hd := poncelet_orthocenter_dist hT hF
  rw [hOF, dist_self, zero_mul, zero_div] at hd
  exact dist_eq_zero.mp hd

/-- Theorem `thm:1.3`:
(a) `D` is an ellipse iff both foci lie inside `S` (`dist S.center F < S.radius` and
    `dist S.center F' < S.radius`) or both lie outside `S` (`S.radius < dist S.center F` and
    `S.radius < dist S.center F'`).
(b) `D` is a hyperbola iff one focus lies inside `S` and the other lies outside `S`. -/
theorem poncelet_conic_type_iff {D : CentralConic} {S : EuclideanGeometry.Sphere Plane}
    {T : Affine.Triangle ℝ Plane} (hT : IsInPonceletFamily S D T) {F : Plane} (hF : D.IsFocus F) :
    (D.IsEllipse ↔
        ((dist S.center F < S.radius ∧
            dist S.center (Equiv.pointReflection D.center F) < S.radius) ∨
          (S.radius < dist S.center F ∧
            S.radius < dist S.center (Equiv.pointReflection D.center F)))) ∧
    (D.IsHyperbola ↔
        ((dist S.center F < S.radius ∧
            S.radius < dist S.center (Equiv.pointReflection D.center F)) ∨
          (S.radius < dist S.center F ∧
            dist S.center (Equiv.pointReflection D.center F) < S.radius))) := by
  have hT_eq := hT
  rw [isInPonceletFamily_iff] at hT_eq
  have hR : 0 < S.radius := by
    rw [← hT_eq.1]
    exact circumradius_pos T
  have hce := poncelet_chapple_euler_forward hT hF
  let d₁ := dist S.center F
  let d₂ := dist S.center (Equiv.pointReflection D.center F)
  have hne1 : S.radius ^ 2 - d₁ ^ 2 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hce
    have h4 : 4 * D.conicSign * D.semiMinor ^ 2 * S.radius ^ 2 ≠ 0 := by
      rcases D.isEllipse_or_isHyperbola with he | hh
      · rw [CentralConic.conicSign_of_isEllipse he]
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) one_ne_zero)
          (pow_ne_zero 2 D.semiMinor_pos.ne')) (pow_ne_zero 2 hR.ne')
      · rw [CentralConic.conicSign_of_isHyperbola hh]
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by norm_num))
          (pow_ne_zero 2 D.semiMinor_pos.ne')) (pow_ne_zero 2 hR.ne')
    exact h4 hce.symm
  have hne2 : S.radius ^ 2 - d₂ ^ 2 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hce
    have h4 : 4 * D.conicSign * D.semiMinor ^ 2 * S.radius ^ 2 ≠ 0 := by
      rcases D.isEllipse_or_isHyperbola with he | hh
      · rw [CentralConic.conicSign_of_isEllipse he]
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) one_ne_zero)
          (pow_ne_zero 2 D.semiMinor_pos.ne')) (pow_ne_zero 2 hR.ne')
      · rw [CentralConic.conicSign_of_isHyperbola hh]
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by norm_num))
          (pow_ne_zero 2 D.semiMinor_pos.ne')) (pow_ne_zero 2 hR.ne')
    exact h4 hce.symm
  have hd1_lt_iff : d₁ < S.radius ↔ 0 < S.radius ^ 2 - d₁ ^ 2 := by
    constructor <;> intro h <;> nlinarith [dist_nonneg (x := S.center) (y := F), hR]
  have hd2_lt_iff : d₂ < S.radius ↔ 0 < S.radius ^ 2 - d₂ ^ 2 := by
    constructor <;> intro h <;>
      nlinarith [dist_nonneg (x := S.center) (y := Equiv.pointReflection D.center F), hR]
  have hd1_gt_iff : S.radius < d₁ ↔ S.radius ^ 2 - d₁ ^ 2 < 0 := by
    constructor <;> intro h <;> nlinarith [dist_nonneg (x := S.center) (y := F), hR]
  have hd2_gt_iff : S.radius < d₂ ↔ S.radius ^ 2 - d₂ ^ 2 < 0 := by
    constructor <;> intro h <;>
      nlinarith [dist_nonneg (x := S.center) (y := Equiv.pointReflection D.center F), hR]
  constructor
  · constructor
    · intro he
      have hpos : 0 < (S.radius ^ 2 - d₁ ^ 2) * (S.radius ^ 2 - d₂ ^ 2) := by
        rw [hce, CentralConic.conicSign_of_isEllipse he]
        exact mul_pos (mul_pos (mul_pos (by norm_num) one_pos) (sq_pos_of_pos D.semiMinor_pos))
          (sq_pos_of_pos hR)
      rcases lt_or_gt_of_ne hne1 with h1 | h1
      · right; refine ⟨hd1_gt_iff.mpr h1, hd2_gt_iff.mpr ?_⟩; nlinarith
      · left; refine ⟨hd1_lt_iff.mpr h1, hd2_lt_iff.mpr ?_⟩; nlinarith
    · intro h
      have hpos : 0 < (S.radius ^ 2 - d₁ ^ 2) * (S.radius ^ 2 - d₂ ^ 2) := by
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact mul_pos (hd1_lt_iff.mp h1) (hd2_lt_iff.mp h2)
        · exact mul_pos_of_neg_of_neg (hd1_gt_iff.mp h1) (hd2_gt_iff.mp h2)
      rw [hce] at hpos
      rcases D.isEllipse_or_isHyperbola with he | hh
      · exact he
      · exfalso
        rw [CentralConic.conicSign_of_isHyperbola hh] at hpos
        nlinarith [sq_pos_of_pos D.semiMinor_pos, sq_pos_of_pos hR]
  · constructor
    · intro hh
      have hneg : (S.radius ^ 2 - d₁ ^ 2) * (S.radius ^ 2 - d₂ ^ 2) < 0 := by
        rw [hce, CentralConic.conicSign_of_isHyperbola hh]
        nlinarith [sq_pos_of_pos D.semiMinor_pos, sq_pos_of_pos hR]
      rcases lt_or_gt_of_ne hne1 with h1 | h1
      · right; refine ⟨hd1_gt_iff.mpr h1, hd2_lt_iff.mpr ?_⟩; nlinarith
      · left; refine ⟨hd1_lt_iff.mpr h1, hd2_gt_iff.mpr ?_⟩; nlinarith
    · intro h
      have hneg : (S.radius ^ 2 - d₁ ^ 2) * (S.radius ^ 2 - d₂ ^ 2) < 0 := by
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact mul_neg_of_pos_of_neg (hd1_lt_iff.mp h1) (hd2_gt_iff.mp h2)
        · exact mul_neg_of_neg_of_pos (hd1_gt_iff.mp h1) (hd2_lt_iff.mp h2)
      rw [hce] at hneg
      rcases D.isEllipse_or_isHyperbola with he | hh
      · exfalso
        rw [CentralConic.conicSign_of_isEllipse he] at hneg
        nlinarith [sq_pos_of_pos D.semiMinor_pos, sq_pos_of_pos hR]
      · exact hh

/-- Lemma 3.2 of `Dragovic-Murad2025c`: two central conics sharing the same focus set
`{F | D₁.IsFocus F} = {F | D₂.IsFocus F}` (in particular, sharing their foci and center, including
the circular case `D₁.linearEccentricity = 0`) and sharing a common circumcircle `S` of
circumscribed triangles must coincide (`D₁ = D₂`). -/
theorem confocal_poncelet_unique {D₁ D₂ : CentralConic} {S : EuclideanGeometry.Sphere Plane}
    (h1 : IsThreePonceletPair S D₁) (h2 : IsThreePonceletPair S D₂)
    (hfoci : ∀ F : Plane, D₁.IsFocus F ↔ D₂.IsFocus F) :
    D₁ = D₂ := by
  rw [isThreePonceletPair_iff] at h1 h2
  rcases h1 with ⟨T₁, hT₁⟩
  rcases h2 with ⟨T₂, hT₂⟩
  have hT₁_eq := hT₁
  rw [isInPonceletFamily_iff] at hT₁_eq
  have hR : 0 < S.radius := by rw [← hT₁_eq.1]; exact circumradius_pos T₁
  obtain ⟨F₁, hF₁₁⟩ := D₁.exists_focus
  have hF₁₂ : D₂.IsFocus F₁ := (hfoci F₁).mp hF₁₁
  have hF₂₁ : D₁.IsFocus (Equiv.pointReflection D₁.center F₁) :=
    CentralConic.isFocus_pointReflection_center hF₁₁
  have hF₂₂ : D₂.IsFocus (Equiv.pointReflection D₁.center F₁) := (hfoci _).mp hF₂₁
  have hc_eq : D₁.center = D₂.center := by
    by_cases hcirc : F₁ = D₁.center
    · obtain ⟨G, hG₂⟩ := D₂.exists_focus
      have hG₁ : D₁.IsFocus G := (hfoci G).mpr hG₂
      have hG_cases := (CentralConic.isFocus_iff_eq_or_pointReflection hF₁₁).mp hG₁
      have hG_eq : G = D₁.center := by
        rcases hG_cases with rfl | hrefl
        · exact hcirc
        · rw [hrefl, hcirc, Equiv.pointReflection_self]
      have hG2_refl : Equiv.pointReflection D₂.center G = G := by
        have h1' : D₁.IsFocus (Equiv.pointReflection D₂.center G) :=
          (hfoci _).mpr (CentralConic.isFocus_pointReflection_center hG₂)
        rcases (CentralConic.isFocus_iff_eq_or_pointReflection hF₁₁).mp h1' with h | h
        · rw [h, hcirc, hG_eq]
        · rw [h, hcirc, Equiv.pointReflection_self, hG_eq]
      rw [Equiv.pointReflection_apply, vsub_eq_sub, vadd_eq_add] at hG2_refl
      have hGD2 : G = D₂.center := plane_ext
        (by have := congr_arg (fun p : Plane ↦ p 0) hG2_refl; simp only [PiLp.add_apply,
          PiLp.sub_apply] at this; linarith)
        (by have := congr_arg (fun p : Plane ↦ p 1) hG2_refl; simp only [PiLp.add_apply,
          PiLp.sub_apply] at this; linarith)
      exact hG_eq.symm.trans hGD2
    · have hF_ne : F₁ ≠ Equiv.pointReflection D₁.center F₁ := by
        intro heq
        apply hcirc
        rw [Equiv.pointReflection_apply, vsub_eq_sub, vadd_eq_add] at heq
        exact plane_ext
          (by have := congr_arg (fun p : Plane ↦ p 0) heq; simp only [PiLp.add_apply,
            PiLp.sub_apply] at this; linarith)
          (by have := congr_arg (fun p : Plane ↦ p 1) heq; simp only [PiLp.add_apply,
            PiLp.sub_apply] at this; linarith)
      have hcase := (CentralConic.isFocus_iff_eq_or_pointReflection hF₁₂).mp hF₂₂
      rcases hcase with heq | hrefl
      · exact absurd heq.symm hF_ne
      · rw [Equiv.pointReflection_apply, Equiv.pointReflection_apply, vsub_eq_sub, vadd_eq_add,
          vsub_eq_sub, vadd_eq_add] at hrefl
        exact plane_ext
          (by have := congr_arg (fun p : Plane ↦ p 0) hrefl; simp only [PiLp.add_apply,
            PiLp.sub_apply] at this; linarith)
          (by have := congr_arg (fun p : Plane ↦ p 1) hrefl; simp only [PiLp.add_apply,
            PiLp.sub_apply] at this; linarith)
  have hce1 := poncelet_chapple_euler_forward hT₁ hF₁₁
  have hce2 := poncelet_chapple_euler_forward hT₂ hF₁₂
  have hbeta : D₁.beta = D₂.beta := by
    rw [← D₁.conicSign_mul_semiMinor_sq, ← D₂.conicSign_mul_semiMinor_sq]
    rw [← hc_eq] at hce2
    have h4R : 4 * S.radius ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hR.ne')
    have hmul : 4 * S.radius ^ 2 * (D₁.conicSign * D₁.semiMinor ^ 2) =
        4 * S.radius ^ 2 * (D₂.conicSign * D₂.semiMinor ^ 2) := by
      linarith
    exact mul_left_cancel₀ h4R hmul
  have hinv_eq : D₁.invQuadForm = D₂.invQuadForm := by
    rw [D₁.invQuadForm_eq_of_focus hF₁₁, D₂.invQuadForm_eq_of_focus hF₁₂, hc_eq, hbeta]
  have hquad_eq : D₁.quadForm = D₂.quadForm := by
    have hi1 : D₁.invQuadForm⁻¹ = D₁.quadForm := by
      rw [CentralConic.invQuadForm_def, Matrix.nonsing_inv_nonsing_inv]
      exact isUnit_iff_ne_zero.mpr D₁.det_ne_zero
    have hi2 : D₂.invQuadForm⁻¹ = D₂.quadForm := by
      rw [CentralConic.invQuadForm_def, Matrix.nonsing_inv_nonsing_inv]
      exact isUnit_iff_ne_zero.mpr D₂.det_ne_zero
    rw [← hi1, ← hi2, hinv_eq]
  exact CentralConic.ext hc_eq hquad_eq

private lemma two_circles_inter_subset_two_points {O₁ O₂ : Plane} (hne : O₁ ≠ O₂)
    (r₁ r₂ : ℝ) : ∃ h₁ h₂ : Plane, ∀ h : Plane,
      dist h O₁ = r₁ → dist h O₂ = r₂ → h = h₁ ∨ h = h₂ := by
  let v := O₂ - O₁
  have hv_ne : v ≠ 0 := sub_ne_zero.mpr hne.symm
  have hvv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
  let t : ℝ := (r₁ ^ 2 - r₂ ^ 2 + ‖v‖ ^ 2) / (2 * ‖v‖ ^ 2)
  let p₀ : Plane := O₁ + t • v
  let vperp : Plane := pt (-v 1) (v 0)
  have hvp_sq : ‖vperp‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [norm_sq_plane_eq, norm_sq_plane_eq]
    have h0 : vperp 0 = -v 1 := pt_apply_zero _ _
    have h1 : vperp 1 = v 0 := pt_apply_one _ _
    rw [h0, h1]; ring
  have hvvp : ⟪v, vperp⟫ = 0 := by
    rw [inner_plane_eq]
    have h0 : vperp 0 = -v 1 := pt_apply_zero _ _
    have h1 : vperp 1 = v 0 := pt_apply_one _ _
    rw [h0, h1]; ring
  let s : ℝ := Real.sqrt (max 0 (r₁ ^ 2 / ‖v‖ ^ 2 - t ^ 2))
  refine ⟨p₀ + s • vperp, p₀ - s • vperp, ?_⟩
  intro h hr1 hr2
  have hsq1 : ‖h - O₁‖ ^ 2 = r₁ ^ 2 := by rw [← dist_eq_norm, hr1]
  have hsq2 : ‖h - O₂‖ ^ 2 = r₂ ^ 2 := by rw [← dist_eq_norm, hr2]
  have hsub2 : h - O₂ = (h - O₁) - v := by dsimp [v]; abel
  have hnorm2 : ‖(h - O₁) - v‖ ^ 2 = ‖h - O₁‖ ^ 2 - 2 * ⟪h - O₁, v⟫ + ‖v‖ ^ 2 :=
    norm_sub_sq_real (h - O₁) v
  rw [← hsub2, hsq1, hsq2] at hnorm2
  have hdot : ⟪h - O₁, v⟫ = t * ‖v‖ ^ 2 := by
    have ht : t * (2 * ‖v‖ ^ 2) = r₁ ^ 2 - r₂ ^ 2 + ‖v‖ ^ 2 :=
      div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hvv_pos.ne')
    linarith
  let w := h - p₀
  have hw_orth : ⟪w, v⟫ = 0 := by
    have hw_eq : w = (h - O₁) - t • v := by dsimp [w, p₀]; abel
    rw [hw_eq, inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial,
      real_inner_self_eq_norm_sq, hdot]
    ring
  have hw_perp : ∃ α : ℝ, w = α • vperp := by
    have hdot_w : v 0 * w 0 + v 1 * w 1 = 0 := by
      rw [← inner_plane_eq, real_inner_comm]; exact hw_orth
    by_cases hv0 : v 0 = 0
    · have hv1 : v 1 ≠ 0 := fun hv1 ↦ hv_ne (plane_ext hv0 hv1)
      have hw1 : w 1 = 0 := by
        rw [hv0, zero_mul, zero_add] at hdot_w
        exact (mul_eq_zero.mp hdot_w).resolve_left hv1
      refine ⟨-w 0 / v 1, plane_ext ?_ ?_⟩
      · simp only [PiLp.smul_apply, smul_eq_mul, vperp, pt_apply_zero]
        field_simp [hv1]
      · simp only [PiLp.smul_apply, smul_eq_mul, vperp, pt_apply_one, hv0, mul_zero, hw1]
    · refine ⟨w 1 / v 0, plane_ext ?_ ?_⟩
      · simp only [PiLp.smul_apply, smul_eq_mul, vperp, pt_apply_zero]
        field_simp [hv0]; linarith
      · simp only [PiLp.smul_apply, smul_eq_mul, vperp, pt_apply_one]
        field_simp [hv0]
  rcases hw_perp with ⟨α, hα⟩
  have hw_sq : ‖w‖ ^ 2 = r₁ ^ 2 - t ^ 2 * ‖v‖ ^ 2 := by
    have hh_eq : h - O₁ = w + t • v := by dsimp [w, p₀]; abel
    have hnorm1 : ‖w + t • v‖ ^ 2 = ‖w‖ ^ 2 + 2 * ⟪w, t • v⟫ + ‖t • v‖ ^ 2 :=
      norm_add_sq_real w (t • v)
    rw [← hh_eq, hsq1, inner_smul_right, hw_orth, mul_zero, mul_zero, add_zero,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hnorm1
    linarith
  have hα_sq : α ^ 2 = r₁ ^ 2 / ‖v‖ ^ 2 - t ^ 2 := by
    have hwn : ‖w‖ ^ 2 = α ^ 2 * ‖v‖ ^ 2 := by
      rw [hα, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hvp_sq]
    rw [hwn] at hw_sq
    field_simp [hvv_pos.ne']
    linarith
  have hs_sq : s ^ 2 = α ^ 2 := by
    dsimp [s]
    have hnn : 0 ≤ r₁ ^ 2 / ‖v‖ ^ 2 - t ^ 2 := by rw [← hα_sq]; positivity
    rw [max_eq_right hnn, Real.sq_sqrt hnn, hα_sq]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs_sq.symm with rfl | rfl
  · left
    have : h = p₀ + w := by dsimp [w]; abel
    rw [this, hα]
  · right
    have : h = p₀ + w := by dsimp [w]; abel
    rw [this, hα, neg_smul, sub_eq_add_neg]

/-- Cubic polynomial `(u * A(u) - B(u)) - h * A(u)` whose roots contain vertices `u` with
`H(u) = h`. -/
private noncomputable def ponceletOrthPoly (β R : ℝ) (m f₀ h : ℂ) : Polynomial ℂ :=
  (X - C h) * ((C (-(R : ℂ) ^ 2) + C (star f₀ + star m) * X) *
      (C ((R : ℂ) ^ 2) + C (star f₀ - star m) * X)) -
    C (2 * (R : ℂ) ^ 2) * (C ((R : ℂ) ^ 2 * m) + C (star m) * X ^ 2 +
      C (-(R : ℂ) ^ 2 + 2 * (β : ℂ) + f₀ * star f₀ - m * star m) * X)

private lemma ponceletOrthPoly_eval (β R : ℝ) (m f₀ h u : ℂ) :
    (ponceletOrthPoly β R m f₀ h).eval u =
      (u - h) * ponceletA R m f₀ u - ponceletB β R m f₀ u := by
  simp only [ponceletOrthPoly, eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X]
  rw [ponceletA_def, ponceletB_def]
  ring

private lemma ponceletOrthPoly_ne_zero {D : CentralConic} {F : Plane} (hF : D.IsFocus F)
    {O : Plane} (hOF1 : ¬ D.IsFocus O) (R : ℝ) (h : ℂ) :
    ponceletOrthPoly D.beta R (toC (D.center - O)) (toC (F - D.center)) h ≠ 0 := by
  let m := toC (D.center - O)
  let f₀ := toC (F - D.center)
  let β := D.beta
  change ponceletOrthPoly β R m f₀ h ≠ 0
  intro h0
  have h1 := congr_arg (eval 1) h0
  have hm1 := congr_arg (eval (-1)) h0
  have h2 := congr_arg (eval 2) h0
  have hm2 := congr_arg (eval (-2)) h0
  rw [ponceletOrthPoly_eval] at h1 hm1 h2 hm2
  rw [ponceletA_def, ponceletB_def] at h1 hm1 h2 hm2
  have hz1 : eval (1 : ℂ) 0 = 0 := by simp
  have hzm1 : eval (-1 : ℂ) 0 = 0 := by simp
  have hz2 : eval (2 : ℂ) 0 = 0 := by simp
  have hzm2 : eval (-2 : ℂ) 0 = 0 := by simp
  rw [hz1] at h1; rw [hzm1] at hm1; rw [hz2] at h2; rw [hzm2] at hm2
  have hlead : 12 * (star f₀ ^ 2 - star m ^ 2) = 0 := by
    linear_combination (h2 - hm2) - 2 * (h1 - hm1)
  have hdiff : star f₀ ^ 2 - star m ^ 2 = 0 :=
    (mul_eq_zero.mp hlead).resolve_left (by norm_num)
  have hfac : (star f₀ - star m) * (star f₀ + star m) = 0 := by
    linear_combination hdiff
  rcases mul_eq_zero.mp hfac with hm_eq | hm_eq
  · have hfm : f₀ = m := star_injective (sub_eq_zero.mp hm_eq)
    have hO_eq : O = Equiv.pointReflection D.center F := by
      have hsub := toC_inj hfm
      rw [Equiv.pointReflection_apply, vsub_eq_sub, vadd_eq_add]
      exact plane_ext
        (by have := congr_arg (fun p : Plane ↦ p 0) hsub
            simp only [PiLp.sub_apply, PiLp.add_apply] at this ⊢; linarith)
        (by have := congr_arg (fun p : Plane ↦ p 1) hsub
            simp only [PiLp.sub_apply, PiLp.add_apply] at this ⊢; linarith)
    exact hOF1 (hO_eq ▸ CentralConic.isFocus_pointReflection_center hF)
  · have hfm : f₀ = -m := by
      have hst : star f₀ = star (-m) := by
        rw [star_neg]
        exact eq_neg_of_add_eq_zero_left hm_eq
      exact star_injective hst
    have hO_eq : O = F := by
      have hfm' : toC (F - D.center) = toC (-(D.center - O)) := by
        rw [toC_neg]; exact hfm
      have hsub := toC_inj hfm'
      exact plane_ext
        (by have := congr_arg (fun p : Plane ↦ p 0) hsub
            simp only [PiLp.sub_apply, PiLp.neg_apply] at this ⊢; linarith)
        (by have := congr_arg (fun p : Plane ↦ p 1) hsub
            simp only [PiLp.sub_apply, PiLp.neg_apply] at this ⊢; linarith)
    exact hOF1 (hO_eq ▸ hF)

/-- Theorem 3.4 of `Dragovic-Murad2025c`: for a 3-Poncelet pair `(S, D)`, the distance
`dist S.center T.orthocenter` is constant across all `T ∈ P(S, D)` if and only if the
circumcenter `S.center` coincides with `D.center` or one of the foci of `D`. -/
theorem poncelet_dist_OH_invariant_iff {D : CentralConic} {S : EuclideanGeometry.Sphere Plane}
    (hPair : IsThreePonceletPair S D) :
    (∀ T₁ T₂ : Affine.Triangle ℝ Plane, IsInPonceletFamily S D T₁ →
        IsInPonceletFamily S D T₂ →
        dist S.center T₁.orthocenter = dist S.center T₂.orthocenter) ↔
      (S.center = D.center ∨ D.IsFocus S.center) := by
  rw [isThreePonceletPair_iff] at hPair
  rcases hPair with ⟨T₀, hT₀⟩
  obtain ⟨F, hF⟩ := D.exists_focus
  have hT₀_eq := hT₀
  rw [isInPonceletFamily_iff] at hT₀_eq
  have hR : 0 < S.radius := by rw [← hT₀_eq.1]; exact circumradius_pos T₀
  constructor
  · intro hinv
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hOc, hOF⟩
    let O := S.center
    let R := S.radius
    let O_hat := Equiv.pointReflection D.center O
    have hO_hat : O ≠ O_hat := by
      intro heq
      apply hOc
      dsimp [O_hat] at heq
      rw [Equiv.pointReflection_apply, vsub_eq_sub, vadd_eq_add] at heq
      exact plane_ext
        (by have := congr_arg (fun p : Plane ↦ p 0) heq; simp only [PiLp.add_apply,
          PiLp.sub_apply] at this; linarith)
        (by have := congr_arg (fun p : Plane ↦ p 1) heq; simp only [PiLp.add_apply,
          PiLp.sub_apply] at this; linarith)
    let r₁ := dist S.center T₀.orthocenter
    let r₂ := dist S.center F * dist S.center (Equiv.pointReflection D.center F) / S.radius
    obtain ⟨h₁, h₂, hh_mem⟩ := two_circles_inter_subset_two_points hO_hat r₁ r₂
    let m := toC (D.center - O)
    let f₀ := toC (F - D.center)
    let c₁ := toC (h₁ - O)
    let c₂ := toC (h₂ - O)
    let Bad : Set Plane := ponceletExceptionSet D F S ∪
      {p | (ponceletOrthPoly D.beta R m f₀ c₁).IsRoot (toC (p - O))} ∪
      {p | (ponceletOrthPoly D.beta R m f₀ c₂).IsRoot (toC (p - O))}
    have hBad : Bad.Finite := by
      have hg : Function.Injective (fun p : Plane ↦ toC (p - O)) :=
        fun p q h ↦ sub_left_inj.mp (toC_inj h)
      have hce : ponceletCE D.beta R m f₀ = 0 :=
        (ponceletCE_eq_zero_iff D hF S.center S.radius).mpr
          (poncelet_chapple_euler_forward hT₀ hF)
      have hfin0 := ponceletExceptionSet_finite hF hR hce
      have hfin1 : {p : Plane | (ponceletOrthPoly D.beta R m f₀ c₁).IsRoot (toC (p - O))}.Finite :=
        (Polynomial.finite_setOfPred_isRoot (ponceletOrthPoly_ne_zero hF hOF R c₁)).preimage
          hg.injOn
      have hfin2 : {p : Plane | (ponceletOrthPoly D.beta R m f₀ c₂).IsRoot (toC (p - O))}.Finite :=
        (Polynomial.finite_setOfPred_isRoot (ponceletOrthPoly_ne_zero hF hOF R c₂)).preimage
          hg.injOn
      exact (hfin0.union hfin1).union hfin2
    have hp₀S : T₀.points 0 ∈ S := by
      rw [← hT₀_eq.1]
      exact T₀.mem_circumsphere 0
    have hp₀E : T₀.points 0 ∈ D.exteriorRegion := (poncelet_triangle_vertex_properties hT₀ 0).1
    have hinf := infinite_exterior_circle_arc_sdiff hR hp₀S hp₀E Bad hBad
    obtain ⟨p, ⟨⟨hpS, hpE⟩, hpNot⟩⟩ := hinf.nonempty
    have hnot1 : p ∉ ponceletExceptionSet D F S := fun h ↦ hpNot (Or.inl (Or.inl h))
    have hnot_r1 : ¬ (ponceletOrthPoly D.beta R m f₀ c₁).IsRoot (toC (p - O)) :=
      fun h ↦ hpNot (Or.inl (Or.inr h))
    have hnot_r2 : ¬ (ponceletOrthPoly D.beta R m f₀ c₂).IsRoot (toC (p - O)) :=
      fun h ↦ hpNot (Or.inr h)
    have hCE : ponceletCE D.beta R m f₀ = 0 :=
      (ponceletCE_eq_zero_iff D hF S.center S.radius).mpr (poncelet_chapple_euler_forward hT₀ hF)
    obtain ⟨T, hT, hT0⟩ := poncelet_vertex_completion hF hR hCE hpS hpE hnot1
    have hd1 : dist T.orthocenter O = r₁ := by
      rw [dist_comm]
      exact hinv T T₀ hT hT₀
    have hd2 : dist T.orthocenter O_hat = r₂ := poncelet_orthocenter_dist hT hF
    obtain ⟨_, _, _, _, _, _, _, _, _, hsum, _, _, _, _, _, _, _, _⟩ :=
      poncelet_triangle_vieta hF hT
    have hT_eq := hT
    rw [isInPonceletFamily_iff] at hT_eq
    have hO_eq : O = T.circumcenter := by
      have := congr_arg EuclideanGeometry.Sphere.center hT_eq.1
      simpa [Affine.Simplex.circumsphere_center] using this.symm
    have hH_sum : toC (T.orthocenter - O) =
        toC (T.points 0 - O) + toC (T.points 1 - O) + toC (T.points 2 - O) := by
      have hs := orthocenter_sub_circumcenter_eq T
      rw [← hO_eq] at hs
      rw [hs, toC_add, toC_add]
    have hH_eval (h_pt : Plane) (heq : T.orthocenter = h_pt) :
        (ponceletOrthPoly D.beta R m f₀ (toC (h_pt - O))).eval (toC (p - O)) = 0 := by
      rw [ponceletOrthPoly_eval, ← heq, hH_sum, hT0]
      let u := toC (p - O)
      let w₁ := toC (T.points 1 - O)
      let w₂ := toC (T.points 2 - O)
      have hs' : ponceletA R m f₀ u * (w₁ + w₂) + ponceletB D.beta R m f₀ u = 0 := by
        dsimp [u]; rw [← hT0]; exact hsum
      calc (u - (u + w₁ + w₂)) * ponceletA R m f₀ u - ponceletB D.beta R m f₀ u
          = -(ponceletA R m f₀ u * (w₁ + w₂) + ponceletB D.beta R m f₀ u) := by ring
        _ = 0 := by rw [hs', neg_zero]
    rcases hh_mem T.orthocenter hd1 hd2 with he1 | he2
    · exact hnot_r1 ((IsRoot.def).mpr (hH_eval h₁ he1))
    · exact hnot_r2 ((IsRoot.def).mpr (hH_eval h₂ he2))
  · intro hor T₁ T₂ hT₁ hT₂
    rcases hor with heq | hOF
    · have d1 := poncelet_orthocenter_dist hT₁ hF
      have d2 := poncelet_orthocenter_dist hT₂ hF
      rw [heq, Equiv.pointReflection_self] at d1 d2
      rw [heq, dist_comm D.center T₁.orthocenter, d1, dist_comm D.center T₂.orthocenter, d2]
    · have e1 := poncelet_orthocenter_eq_other_focus hT₁ hOF rfl
      have e2 := poncelet_orthocenter_eq_other_focus hT₂ hOF rfl
      rw [e1, e2]

end SectionOneTheorems

end Papers.arxiv_2603_28822
