module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanley Rabinowitz, "The Probability That
   the Incenter of a Triangle Lies in a Random Diameter Disk", arXiv:2608.27491 (v1),
   https://arxiv.org/abs/2608.27491. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_27491.GammaSuperadditivity
public import Papers.arxiv_2608_27491.SphericalDepth

import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Unique Equilateral Maximum of the Incenter's Spherical Depth

Formalization of Section 4 (`\label{sec:max}`, Theorem 4.6 `\label{thm:max}`, `\eqref{eq:max}`) of
Stanley Rabinowitz, *The Probability That the Incenter of a Triangle Lies in a Random Diameter Disk*
(`arXiv:2608.27491v1`), proved under standard Lean axioms:

* **Sharp upper bound (Theorem 4.6, `\label{thm:max}`, `\eqref{eq:max}`)**:
  `sphericalDepth_le` (`\mathcal{D}(ABC) ≤ 1 / 3 + log 3 / 6`).
* **Equality characterization (Theorem 4.6, `\label{thm:max}`)**:
  `sphericalDepth_eq_iff_isEquilateral` (`\mathcal{D}(ABC) = 1 / 3 + log 3 / 6 ↔ IsEquilateral`).
* **Joint intended-domain non-vacuity witnesses**: `equilateralTriangle_nonvacuous` and
  `scaleneTriangle_nonvacuous` in `EuclideanSpace ℝ (Fin 2)`.
-/

@[expose] public section

open Affine EuclideanGeometry Module Set MeasureTheory
open scoped RealInnerProductSpace ENNReal Real

namespace Papers.arxiv_2608_27491

/-! ### Section 4: Unique Equilateral Maximum (Theorem 4.6) -/

section MaximumTheorem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Theorem 4.6 (`\label{thm:max}`, `\eqref{eq:max}`, upper bound)**: for every nondegenerate
triangle `t`, `\mathcal{D}(ABC) ≤ 1 / 3 + log 3 / 6`. -/
theorem sphericalDepth_le (t : Affine.Triangle ℝ E) :
    sphericalDepth t ≤ 1 / 3 + Real.log 3 / 6 := by
  rw [sphericalDepth_eq]
  have hr_pos : 0 < t.inradius := t.inradius_pos
  have hR_pos : 0 < t.circumradius := t.circumradius_pos
  have hs_pos : 0 < t.toPolygon.semiperimeter := semiperimeter_pos t
  have hgamma := sum_gamma_cos_ge_of_angle_sum (angleA_pos t) (angleB_pos t) (angleC_pos t)
    (angleA_add_angleB_add_angleC t)
  rw [sum_cos_angle_eq] at hgamma
  have hgamma' : 1 + kappa * (t.inradius / t.circumradius) ≤
      gamma (Real.cos (angleA t)) + gamma (Real.cos (angleB t)) +
        gamma (Real.cos (angleC t)) := by
    convert hgamma using 1
    ring
  have hgerber := gerber_ineq t
  have heuler := two_mul_inradius_le_circumradius t
  have hκ_pos : 0 < kappa := kappa_pos
  have hκ_lt : kappa < 1 / 8 := kappa_lt_one_eighth
  have hnum_le :
      8 * t.circumradius / t.inradius - 1 -
        gamma (Real.cos (angleA t)) - gamma (Real.cos (angleB t)) -
        gamma (Real.cos (angleC t)) ≤
      8 * (t.circumradius / t.inradius) - 2 - kappa * (t.inradius / t.circumradius) := by
    rw [mul_div_assoc]
    linarith
  have hden_pos : 0 < 16 * t.circumradius * t.inradius - 5 * t.inradius ^ 2 := by
    nlinarith
  have hnum_nonneg : 0 ≤ 8 * (t.circumradius / t.inradius) - 2 -
      kappa * (t.inradius / t.circumradius) := by
    have hT2 : 2 ≤ t.circumradius / t.inradius := (le_div_iff₀ hr_pos).mpr heuler
    have hinv_le : t.inradius / t.circumradius ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hR_pos (by norm_num)]
      linarith
    nlinarith
  have hstep1 :
      (t.inradius / t.toPolygon.semiperimeter) ^ 2 *
        (8 * t.circumradius / t.inradius - 1 -
          gamma (Real.cos (angleA t)) - gamma (Real.cos (angleB t)) -
          gamma (Real.cos (angleC t))) ≤
      (t.inradius ^ 2 / (16 * t.circumradius * t.inradius - 5 * t.inradius ^ 2)) *
        (8 * (t.circumradius / t.inradius) - 2 - kappa * (t.inradius / t.circumradius)) := by
    have h1 : (t.inradius / t.toPolygon.semiperimeter) ^ 2 *
        (8 * t.circumradius / t.inradius - 1 -
          gamma (Real.cos (angleA t)) - gamma (Real.cos (angleB t)) -
          gamma (Real.cos (angleC t))) ≤
      (t.inradius / t.toPolygon.semiperimeter) ^ 2 *
        (8 * (t.circumradius / t.inradius) - 2 - kappa * (t.inradius / t.circumradius)) :=
      mul_le_mul_of_nonneg_left hnum_le (sq_nonneg _)
    have h2 : (t.inradius / t.toPolygon.semiperimeter) ^ 2 ≤
        t.inradius ^ 2 / (16 * t.circumradius * t.inradius - 5 * t.inradius ^ 2) := by
      rw [div_pow]
      exact div_le_div_of_nonneg_left (sq_nonneg _) hden_pos hgerber
    exact h1.trans (mul_le_mul_of_nonneg_right h2 hnum_nonneg)
  refine hstep1.trans ?_
  have hdiff :
      (1 / 3 + Real.log 3 / 6) -
        (t.inradius ^ 2 / (16 * t.circumradius * t.inradius - 5 * t.inradius ^ 2)) *
          (8 * (t.circumradius / t.inradius) - 2 - kappa * (t.inradius / t.circumradius)) =
      ((t.circumradius - 2 * t.inradius) *
        (16 * (Real.log 3 - 1) * t.circumradius + (27 * Real.log 3 - 30) * t.inradius)) /
        (6 * t.circumradius * (16 * t.circumradius - 5 * t.inradius)) := by
    have hfac_den : 16 * t.circumradius * t.inradius - 5 * t.inradius ^ 2 =
        t.inradius * (16 * t.circumradius - 5 * t.inradius) := by ring
    rw [hfac_den, sq, mul_div_mul_left _ _ hr_pos.ne']
    set D := 16 * t.circumradius - 5 * t.inradius
    have hD : D ≠ 0 := by dsimp [D]; linarith
    simp only [kappa_def]
    field_simp [hr_pos.ne', hR_pos.ne', hD]
    dsimp [D]
    ring
  have hlog3_gt : 79 / 72 < Real.log 3 := by
    have : 10 - 9 * Real.log 3 < 1 / 8 := by simpa only [kappa_def] using hκ_lt
    linarith
  have hden2_pos : 0 < 6 * t.circumradius * (16 * t.circumradius - 5 * t.inradius) := by
    have : 0 < 16 * t.circumradius - 5 * t.inradius := by linarith
    positivity
  have hfac_pos : 0 < 16 * (Real.log 3 - 1) * t.circumradius +
      (27 * Real.log 3 - 30) * t.inradius := by
    nlinarith
  have hnonneg : 0 ≤ ((t.circumradius - 2 * t.inradius) *
      (16 * (Real.log 3 - 1) * t.circumradius + (27 * Real.log 3 - 30) * t.inradius)) /
      (6 * t.circumradius * (16 * t.circumradius - 5 * t.inradius)) :=
    div_nonneg (mul_nonneg (by linarith) hfac_pos.le) hden2_pos.le
  linarith

/-- **Theorem 4.6 (`\label{thm:max}`, equality characterization)**: for every nondegenerate
triangle `t`, `\mathcal{D}(ABC) = 1 / 3 + log 3 / 6` if and only if `t` is equilateral. -/
theorem sphericalDepth_eq_iff_isEquilateral (t : Affine.Triangle ℝ E) :
    sphericalDepth t = 1 / 3 + Real.log 3 / 6 ↔ t.toPolygon.IsEquilateral := by
  refine ⟨fun heq_val ↦ ?_, sphericalDepth_eq_of_isEquilateral t⟩
  have hgamma := sum_gamma_cos_ge_of_angle_sum (angleA_pos t) (angleB_pos t) (angleC_pos t)
    (angleA_add_angleB_add_angleC t)
  rw [sum_cos_angle_eq] at hgamma
  have hgamma' : 1 + kappa * (t.inradius / t.circumradius) ≤
      gamma (Real.cos (angleA t)) + gamma (Real.cos (angleB t)) +
        gamma (Real.cos (angleC t)) := by
    convert hgamma using 1
    ring
  have hgerber := gerber_ineq t
  have heuler := two_mul_inradius_le_circumradius t
  have hr_pos : 0 < t.inradius := t.inradius_pos
  have hR_pos : 0 < t.circumradius := t.circumradius_pos
  have hs_pos : 0 < t.toPolygon.semiperimeter := semiperimeter_pos t
  have hκ_pos : 0 < kappa := kappa_pos
  have hκ_lt : kappa < 1 / 8 := kappa_lt_one_eighth
  have hgamma_eq :
      gamma (Real.cos (angleA t)) + gamma (Real.cos (angleB t)) + gamma (Real.cos (angleC t)) =
        1 + kappa * (t.inradius / t.circumradius) := by
    by_contra hne
    have hstrict : 1 + kappa * (t.inradius / t.circumradius) <
        gamma (Real.cos (angleA t)) + gamma (Real.cos (angleB t)) +
          gamma (Real.cos (angleC t)) := lt_of_le_of_ne hgamma' (Ne.symm hne)
    have hform := sphericalDepth_eq t
    rw [heq_val] at hform
    have hden_pos : 0 < 16 * t.circumradius * t.inradius - 5 * t.inradius ^ 2 := by nlinarith
    have hnum_lt :
        8 * t.circumradius / t.inradius - 1 -
          gamma (Real.cos (angleA t)) - gamma (Real.cos (angleB t)) -
          gamma (Real.cos (angleC t)) <
        8 * (t.circumradius / t.inradius) - 2 - kappa * (t.inradius / t.circumradius) := by
      rw [mul_div_assoc]
      linarith
    have h1 :
        1 / 3 + Real.log 3 / 6 <
          (t.inradius ^ 2 / (16 * t.circumradius * t.inradius - 5 * t.inradius ^ 2)) *
            (8 * (t.circumradius / t.inradius) - 2 - kappa * (t.inradius / t.circumradius)) := by
      have hs_sq_pos : 0 < (t.inradius / t.toPolygon.semiperimeter) ^ 2 := by positivity
      have h1a :
          1 / 3 + Real.log 3 / 6 <
            (t.inradius / t.toPolygon.semiperimeter) ^ 2 *
              (8 * (t.circumradius / t.inradius) - 2 - kappa * (t.inradius / t.circumradius)) := by
        rw [hform]
        exact mul_lt_mul_of_pos_left hnum_lt hs_sq_pos
      have hnum_nonneg : 0 ≤ 8 * (t.circumradius / t.inradius) - 2 -
          kappa * (t.inradius / t.circumradius) := by
        have hT2 : 2 ≤ t.circumradius / t.inradius := (le_div_iff₀ hr_pos).mpr heuler
        have hinv_le : t.inradius / t.circumradius ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hR_pos (by norm_num)]; linarith
        nlinarith
      have h1b : (t.inradius / t.toPolygon.semiperimeter) ^ 2 ≤
          t.inradius ^ 2 / (16 * t.circumradius * t.inradius - 5 * t.inradius ^ 2) := by
        rw [div_pow]
        exact div_le_div_of_nonneg_left (sq_nonneg _) hden_pos hgerber
      exact h1a.trans_le (mul_le_mul_of_nonneg_right h1b hnum_nonneg)
    have hdiff :
        (1 / 3 + Real.log 3 / 6) -
          (t.inradius ^ 2 / (16 * t.circumradius * t.inradius - 5 * t.inradius ^ 2)) *
            (8 * (t.circumradius / t.inradius) - 2 - kappa * (t.inradius / t.circumradius)) =
        ((t.circumradius - 2 * t.inradius) *
          (16 * (Real.log 3 - 1) * t.circumradius + (27 * Real.log 3 - 30) * t.inradius)) /
          (6 * t.circumradius * (16 * t.circumradius - 5 * t.inradius)) := by
      have hfac_den : 16 * t.circumradius * t.inradius - 5 * t.inradius ^ 2 =
          t.inradius * (16 * t.circumradius - 5 * t.inradius) := by ring
      rw [hfac_den, sq, mul_div_mul_left _ _ hr_pos.ne']
      set D := 16 * t.circumradius - 5 * t.inradius
      have hD : D ≠ 0 := by dsimp [D]; linarith
      simp only [kappa_def]
      field_simp [hr_pos.ne', hR_pos.ne', hD]
      dsimp [D]
      ring
    have hlog3_gt : 79 / 72 < Real.log 3 := by
      have : 10 - 9 * Real.log 3 < 1 / 8 := by simpa only [kappa_def] using hκ_lt
      linarith
    have hden2_pos : 0 < 6 * t.circumradius * (16 * t.circumradius - 5 * t.inradius) := by
      have : 0 < 16 * t.circumradius - 5 * t.inradius := by linarith
      positivity
    have hfac_pos : 0 < 16 * (Real.log 3 - 1) * t.circumradius +
        (27 * Real.log 3 - 30) * t.inradius := by
      nlinarith
    have hnonneg : 0 ≤ ((t.circumradius - 2 * t.inradius) *
        (16 * (Real.log 3 - 1) * t.circumradius + (27 * Real.log 3 - 30) * t.inradius)) /
        (6 * t.circumradius * (16 * t.circumradius - 5 * t.inradius)) :=
      div_nonneg (mul_nonneg (by linarith) hfac_pos.le) hden2_pos.le
    linarith
  have hgamma_eq' :
      gamma (Real.cos (angleA t)) + gamma (Real.cos (angleB t)) + gamma (Real.cos (angleC t)) =
        1 + kappa * (Real.cos (angleA t) + Real.cos (angleB t) + Real.cos (angleC t) - 1) := by
    rw [sum_cos_angle_eq]
    linarith
  obtain ⟨hA, hB, hC⟩ := (sum_gamma_cos_eq_iff_of_angle_sum (angleA_pos t) (angleB_pos t)
    (angleC_pos t) (angleA_add_angleB_add_angleC t)).mp hgamma_eq'
  exact (isEquilateral_iff_angles_eq_pi_div_three t).mpr ⟨hA, hB, hC⟩

end MaximumTheorem

/-! ### Section 5: Joint Intended-Domain Non-Vacuity Witnesses -/

section NonVacuity

private noncomputable def pt2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[x, y]

/-- Joint non-vacuity witness for the equilateral case: the equilateral triangle with vertices
`(0, 0)`, `(2, 0)`, and `(1, √3)` in `EuclideanSpace ℝ (Fin 2)` is nondegenerate, has
`IsEquilateral`, and achieves `sphericalDepth = 1 / 3 + log 3 / 6`. -/
theorem equilateralTriangle_nonvacuous :
    ∃ t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)),
      t.toPolygon.IsEquilateral ∧ sphericalDepth t = 1 / 3 + Real.log 3 / 6 := by
  let pts : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![pt2 0 0, pt2 2 0, pt2 1 (Real.sqrt 3)]
  have hind : AffineIndependent ℝ pts := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 3),
      Fintype.linearIndependent_iff]
    intro g hg
    have huniv : (Finset.univ : Finset { x : Fin 3 // x ≠ 0 }) =
        {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
    rw [huniv, Finset.sum_pair (by decide)] at hg
    have h0' : g ⟨1, by decide⟩ * 2 + g ⟨2, by decide⟩ = 0 := by
      simpa [pts, pt2] using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) hg
    have h1' : g ⟨2, by decide⟩ = 0 := by
      simpa [pts, pt2] using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 1) hg
    intro x
    rcases x with ⟨_ | _ | _ | k, hk⟩
    · exact False.elim (hk rfl)
    · exact (by linarith : g ⟨1, by decide⟩ = 0)
    · exact h1'
    · omega
  let t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) := ⟨pts, hind⟩
  have heq : t.toPolygon.IsEquilateral := by
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hd01 : dist (pts 0) (pts 1) = 2 := by
      rw [dist_eq_norm, EuclideanSpace.norm_eq]
      simp [pts, pt2, Fin.sum_univ_two]
    have hd12 : dist (pts 1) (pts 2) = 2 := by
      rw [dist_eq_norm, EuclideanSpace.norm_eq]
      simp only [pts, pt2, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        PiLp.sub_apply, Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
      norm_num [hsq3, hsqrt4]
    have hd20 : dist (pts 2) (pts 0) = 2 := by
      rw [dist_eq_norm, EuclideanSpace.norm_eq]
      simp only [pts, pt2, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        PiLp.sub_apply, Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
      norm_num [hsq3, hsqrt4]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [Polygon.edgeLength_def, t, Affine.Triangle.toPolygon_vertices, hd01, hd12, hd20,
        show finRotate 3 0 = 1 by decide, show finRotate 3 1 = 2 by decide,
        show finRotate 3 2 = 0 by decide]
  exact ⟨t, heq, sphericalDepth_eq_of_isEquilateral t heq⟩

/-- Joint non-vacuity witness for a scalene right triangle: the `(3, 4, 5)` triangle with
vertices `(0, 0)`, `(3, 0)`, and `(0, 4)` in `EuclideanSpace ℝ (Fin 2)` is nondegenerate, is not
equilateral, and strictly satisfies `sphericalDepth t < 1 / 3 + log 3 / 6`. -/
theorem scaleneTriangle_nonvacuous :
    ∃ t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)),
      ¬t.toPolygon.IsEquilateral ∧ sphericalDepth t < 1 / 3 + Real.log 3 / 6 := by
  let pts : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![pt2 0 0, pt2 3 0, pt2 0 4]
  have hind : AffineIndependent ℝ pts := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 3),
      Fintype.linearIndependent_iff]
    intro g hg
    have huniv : (Finset.univ : Finset { x : Fin 3 // x ≠ 0 }) =
        {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
    rw [huniv, Finset.sum_pair (by decide)] at hg
    have h0' : g ⟨1, by decide⟩ = 0 := by
      simpa [pts, pt2] using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) hg
    have h1' : g ⟨2, by decide⟩ = 0 := by
      simpa [pts, pt2] using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 1) hg
    intro x
    rcases x with ⟨_ | _ | _ | k, hk⟩
    · exact False.elim (hk rfl)
    · exact h0'
    · exact h1'
    · omega
  let t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) := ⟨pts, hind⟩
  have hnot_eq : ¬t.toPolygon.IsEquilateral := by
    intro heq
    have h01 := heq 0 1
    simp only [Polygon.edgeLength_def, t, Affine.Triangle.toPolygon_vertices,
      show finRotate 3 0 = 1 by decide, show finRotate 3 1 = 2 by decide, dist_eq_norm,
      EuclideanSpace.norm_eq, Fin.sum_univ_two, pts, pt2, Matrix.cons_val_zero,
      Matrix.cons_val_one, PiLp.sub_apply, Matrix.cons_val_fin_one, Real.norm_eq_abs,
      sq_abs] at h01
    norm_num at h01
  refine ⟨t, hnot_eq, lt_of_le_of_ne (sphericalDepth_le t) ?_⟩
  exact fun h ↦ hnot_eq ((sphericalDepth_eq_iff_isEquilateral t).mp h)

end NonVacuity

end Papers.arxiv_2608_27491
