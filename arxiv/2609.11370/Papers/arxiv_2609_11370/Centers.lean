module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanley Rabinowitz, "Average Chord Lengths
   in a Triangle", arXiv:2609.11370 (v1), https://arxiv.org/abs/2609.11370. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_11370.Defs
public import Papers.arxiv_2609_11370.TriangleGeometry
public import Papers.arxiv_2609_11370.RadialAndGeneral
public import Mathlib.Analysis.SpecialFunctions.Arsinh

import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Average Chord Lengths Through Classical Triangle Centers

This module specializes the general interior average chord length formula to the classical
triangle centers—incenter $I$, centroid $G$, symmedian point $K$, Mittenpunkt $M$, Nagel point $N$,
and Gergonne point $G_e$—together with the equilateral specialization and the
$3\text{--}4\text{--}5$ triangle closed forms, strict ordering, and five-decimal-place bounds.

## Main declarations

* `dist_incenterPt_vertA`, `avgChordLen_incenterPt`, `avgChordLen_incenterPt_of_isEquilateral`:
  quarter-angle cotangent formula
  $M_T(I) = \frac{2r}{\pi}\log(\cot\frac{A}{4}\cot\frac{B}{4}\cot\frac{C}{4})$
  and its equilateral specialization $\frac{\sqrt{3}\,a}{\pi}\log(2+\sqrt{3})$.
* `avgChordLen_centroidPt`: centroid formula in terms of altitudes and medians.
* `symmedian_denom_pos`, `avgChordLen_symmedianPt`: positivity of the logarithmic denominators
  $2(cm_b + bm_c) - S_2$ and symmedian point formula.
* `avgChordLen_mittenpunktPt`, `avgChordLen_nagelPt`, `avgChordLen_gergonnePt`: formulas for the
  Mittenpunkt, Nagel point, and Gergonne point.
* `triangle345`, `avgChordLen_incenterPt_345_arsinh`, `avgChordLen_345_strict_order`: canonical
  $3\text{--}4\text{--}5$ right triangle, exact closed-form evaluations for $G, I, K, M, G_e, N$,
  strict inequality $M_T(G) > M_T(I) > M_T(K) > M_T(M) > M_T(G_e) > M_T(N)$, and five-decimal-place
  numerical bounds.

## Source correspondence

* `average-chord-lengths-triangle.tex` (`arXiv:2609.11370v1`),
  Section 2 and Section 4.
-/

public section

noncomputable section

open Affine EuclideanGeometry MeasureTheory Metric Set
open scoped EuclideanGeometry Pointwise Real RealInnerProductSpace

namespace Papers.arxiv_2609_11370

/-! ### Incenter Formula and Equilateral Specialization -/

section IncenterAndEquilateral

variable (T : PlaneTriangle)

private lemma dist_vert_incenter_sq_eq_touchpoint_sq_add_inrad_sq (k i : Fin 3) (hki : k ≠ i) :
    dist (T.points k) (incenterPt T) ^ 2 =
      dist (T.points k) (T.touchpoint ∅ i) ^ 2 + inrad T ^ 2 := by
  have hk_mem : T.points k ∈ affineSpan ℝ (Set.range (T.faceOpposite i).points) := by
    rw [T.range_faceOpposite_points]
    exact subset_affineSpan ℝ _ ⟨k, hki, rfl⟩
  have hpyth :=
    (T.faceOpposite i).dist_sq_eq_dist_orthogonalProjection_sq_add_dist_orthogonalProjection_sq
      T.incenter hk_mem
  have htouch : (T.faceOpposite i).orthogonalProjectionSpan T.incenter = T.touchpoint ∅ i := rfl
  have hdist_r : dist T.incenter (T.touchpoint ∅ i) = inrad T := by
    rw [T.dist_incenter i, inrad_def]
  rw [htouch, hdist_r] at hpyth
  rw [incenterPt_def]
  linear_combination hpyth

private lemma dist_vertA_touchpoint_eq_semiperim_sub :
    dist (vertA T) (T.touchpoint ∅ 1) = semiperim T - sideA T ∧
      dist (vertB T) (T.touchpoint ∅ 2) = semiperim T - sideB T ∧
      dist (vertC T) (T.touchpoint ∅ 0) = semiperim T - sideC T := by
  have hA12 : dist (T.points 0) (T.touchpoint ∅ 1) = dist (T.points 0) (T.touchpoint ∅ 2) := by
    have h1 := dist_vert_incenter_sq_eq_touchpoint_sq_add_inrad_sq T 0 1 (by decide)
    have h2 := dist_vert_incenter_sq_eq_touchpoint_sq_add_inrad_sq T 0 2 (by decide)
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (by linarith)
  have hB20 : dist (T.points 1) (T.touchpoint ∅ 2) = dist (T.points 1) (T.touchpoint ∅ 0) := by
    have h1 := dist_vert_incenter_sq_eq_touchpoint_sq_add_inrad_sq T 1 2 (by decide)
    have h2 := dist_vert_incenter_sq_eq_touchpoint_sq_add_inrad_sq T 1 0 (by decide)
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (by linarith)
  have hC01 : dist (T.points 2) (T.touchpoint ∅ 0) = dist (T.points 2) (T.touchpoint ∅ 1) := by
    have h1 := dist_vert_incenter_sq_eq_touchpoint_sq_add_inrad_sq T 2 0 (by decide)
    have h2 := dist_vert_incenter_sq_eq_touchpoint_sq_add_inrad_sq T 2 1 (by decide)
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (by linarith)
  have hs0 : dist (T.points 1) (T.touchpoint ∅ 0) + dist (T.points 2) (T.touchpoint ∅ 0) =
      sideA T := by
    have h := Wbtw.dist_add_dist (T.sbtw_touchpoint_empty (by decide : (1 : Fin 3) ≠ 0)
      (by decide : (1 : Fin 3) ≠ 2) (by decide : (0 : Fin 3) ≠ 2)).wbtw
    rw [dist_comm (T.touchpoint ∅ 0) (T.points 2), ← vertB_def, ← vertC_def, ← sideA_def] at h
    rw [← vertB_def, ← vertC_def]; exact h
  have hs1 : dist (T.points 0) (T.touchpoint ∅ 1) + dist (T.points 2) (T.touchpoint ∅ 1) =
      sideB T := by
    have h := Wbtw.dist_add_dist (T.sbtw_touchpoint_empty (by decide : (0 : Fin 3) ≠ 1)
      (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2)).wbtw
    rw [dist_comm (T.touchpoint ∅ 1) (T.points 2), dist_comm (T.points 0) (T.points 2),
      ← vertC_def, ← vertA_def, ← sideB_def] at h
    rw [← vertA_def, ← vertC_def]; exact h
  have hs2 : dist (T.points 0) (T.touchpoint ∅ 2) + dist (T.points 1) (T.touchpoint ∅ 2) =
      sideC T := by
    have h := Wbtw.dist_add_dist (T.sbtw_touchpoint_empty (by decide : (0 : Fin 3) ≠ 2)
      (by decide : (0 : Fin 3) ≠ 1) (by decide : (2 : Fin 3) ≠ 1)).wbtw
    rw [dist_comm (T.touchpoint ∅ 2) (T.points 1), ← vertA_def, ← vertB_def, ← sideC_def] at h
    rw [← vertA_def, ← vertB_def]; exact h
  rw [vertA_def, vertB_def, vertC_def, semiperim_def, perim_def]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Squared distance from the incenter $I$ to vertex $A$: $IA^2 = (s - a)^2 + r^2$. -/
theorem dist_incenterPt_vertA_sq :
    dist (incenterPt T) (vertA T) ^ 2 = (semiperim T - sideA T) ^ 2 + inrad T ^ 2 := by
  have hx := (dist_vertA_touchpoint_eq_semiperim_sub T).1
  rw [dist_comm, vertA_def, dist_vert_incenter_sq_eq_touchpoint_sq_add_inrad_sq T 0 1 (by decide),
    ← vertA_def, hx]

/-- Squared distance from the incenter $I$ to vertex $B$: $IB^2 = (s - b)^2 + r^2$. -/
theorem dist_incenterPt_vertB_sq :
    dist (incenterPt T) (vertB T) ^ 2 = (semiperim T - sideB T) ^ 2 + inrad T ^ 2 := by
  have hx := (dist_vertA_touchpoint_eq_semiperim_sub T).2.1
  rw [dist_comm, vertB_def, dist_vert_incenter_sq_eq_touchpoint_sq_add_inrad_sq T 1 2 (by decide),
    ← vertB_def, hx]

/-- Squared distance from the incenter $I$ to vertex $C$: $IC^2 = (s - c)^2 + r^2$. -/
theorem dist_incenterPt_vertC_sq :
    dist (incenterPt T) (vertC T) ^ 2 = (semiperim T - sideC T) ^ 2 + inrad T ^ 2 := by
  have hx := (dist_vertA_touchpoint_eq_semiperim_sub T).2.2
  rw [dist_comm, vertC_def, dist_vert_incenter_sq_eq_touchpoint_sq_add_inrad_sq T 2 0 (by decide),
    ← vertC_def, hx]

private lemma semiperim_sub_eq_inrad_mul_inv_tan_half {a b c θ : ℝ} (h0 : 0 < θ) (hpi : θ < Real.pi)
    (hb : 0 < b) (hc : 0 < c) (hperim : a + b + c = 2 * semiperim T)
    (hcos : a ^ 2 = b ^ 2 + c ^ 2 - 2 * b * c * Real.cos θ)
    (harea : area T = 2⁻¹ * b * c * Real.sin θ) :
    semiperim T - a = inrad T * (Real.tan (θ / 2))⁻¹ := by
  have hsin_half : Real.sin (θ / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have hcos_half : Real.cos (θ / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
  have hsin_ne := (Real.sin_pos_of_pos_of_lt_pi h0 hpi).ne'
  have htan : (Real.tan (θ / 2))⁻¹ = (1 + Real.cos θ) / Real.sin θ := by
    rw [Real.tan_eq_sin_div_cos, inv_div, show θ = 2 * (θ / 2) by ring,
      Real.cos_two_mul, Real.sin_two_mul]; field_simp; ring
  have hr := (inrad_pos T).ne'
  have hs_ne := (semiperim_pos T).ne'
  have hb_ne := hb.ne'; have hc_ne := hc.ne'
  have harea_r := area_eq_inrad_mul_semiperim T
  rw [htan]; symm; field_simp
  apply mul_right_cancel₀ (by positivity : 2 * b * c ≠ 0)
  have hcos_eq : 2 * b * c * Real.cos θ = b ^ 2 + c ^ 2 - a ^ 2 := by linarith
  have hsin_eq : b * c * Real.sin θ = 2 * inrad T * semiperim T := by linarith
  have hsub : b + c - a = 2 * semiperim T - 2 * a := by linarith
  calc inrad T * (1 + Real.cos θ) * (2 * b * c)
    _ = inrad T * (2 * b * c + 2 * b * c * Real.cos θ) := by ring
    _ = inrad T * ((a + b + c) * (b + c - a)) := by rw [hcos_eq]; ring
    _ = 2 * (2 * inrad T * semiperim T) * (semiperim T - a) := by rw [hperim, hsub]; ring
    _ = Real.sin θ * (semiperim T - a) * (2 * b * c) := by rw [← hsin_eq]; ring

private lemma dist_incenter_vert_of_sq {P : Plane} {a θ : ℝ} (h0 : 0 < θ) (hpi : θ < Real.pi)
    (hsq : dist (incenterPt T) P ^ 2 = (semiperim T - a) ^ 2 + inrad T ^ 2)
    (hsub : semiperim T - a = inrad T * (Real.tan (θ / 2))⁻¹) :
    dist (incenterPt T) P = inrad T / Real.sin (θ / 2) := by
  have hsin_pos : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcos_ne : Real.cos (θ / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
  have hsin_ne := hsin_pos.ne'
  have hr_pos := inrad_pos T
  have hsq' : dist (incenterPt T) P ^ 2 = (inrad T / Real.sin (θ / 2)) ^ 2 := by
    rw [hsq, hsub, Real.tan_eq_sin_div_cos, inv_div]
    field_simp
    nlinarith [Real.sin_sq_add_cos_sq (θ / 2), sq (inrad T)]
  exact (sq_eq_sq₀ dist_nonneg (div_pos hr_pos hsin_pos).le).mp hsq'

/-- Distance from the incenter $I$ to vertex $A$: $IA = r / \sin(A / 2)$. -/
theorem dist_incenterPt_vertA :
    dist (incenterPt T) (vertA T) = inrad T / Real.sin (angleA T / 2) := by
  have hs : sideA T + sideB T + sideC T = 2 * semiperim T := by rw [semiperim_def, perim_def]; ring
  exact dist_incenter_vert_of_sq T (angleA_pos T) (angleA_lt_pi T)
    (dist_incenterPt_vertA_sq T)
    (semiperim_sub_eq_inrad_mul_inv_tan_half T (angleA_pos T) (angleA_lt_pi T)
      (sideB_pos T) (sideC_pos T) hs (sideA_sq_eq T) (area_eq_half_mul_sin_angleA T))

/-- Distance from the incenter $I$ to vertex $B$: $IB = r / \sin(B / 2)$. -/
theorem dist_incenterPt_vertB :
    dist (incenterPt T) (vertB T) = inrad T / Real.sin (angleB T / 2) := by
  have hs : sideB T + sideC T + sideA T = 2 * semiperim T := by rw [semiperim_def, perim_def]; ring
  exact dist_incenter_vert_of_sq T (angleB_pos T) (angleB_lt_pi T)
    (dist_incenterPt_vertB_sq T)
    (semiperim_sub_eq_inrad_mul_inv_tan_half T (angleB_pos T) (angleB_lt_pi T)
      (sideC_pos T) (sideA_pos T) hs (sideB_sq_eq T) (area_eq_half_mul_sin_angleB T))

/-- Distance from the incenter $I$ to vertex $C$: $IC = r / \sin(C / 2)$. -/
theorem dist_incenterPt_vertC :
    dist (incenterPt T) (vertC T) = inrad T / Real.sin (angleC T / 2) := by
  have hs : sideC T + sideA T + sideB T = 2 * semiperim T := by rw [semiperim_def, perim_def]; ring
  exact dist_incenter_vert_of_sq T (angleC_pos T) (angleC_lt_pi T)
    (dist_incenterPt_vertC_sq T)
    (semiperim_sub_eq_inrad_mul_inv_tan_half T (angleC_pos T) (angleC_lt_pi T)
      (sideA_pos T) (sideB_pos T) hs (sideC_sq_eq T) (area_eq_half_mul_sin_angleC T))

private lemma incenter_ratio_eq_inv_tan_quarter_mul {β γ : ℝ} (hβ0 : 0 < β) (hβpi : β < Real.pi)
    (hγ0 : 0 < γ) (hγpi : γ < Real.pi) :
    (inrad T / Real.sin (β / 2) + inrad T / Real.sin (γ / 2) +
        (inrad T * (Real.tan (β / 2))⁻¹ + inrad T * (Real.tan (γ / 2))⁻¹)) /
      (inrad T / Real.sin (β / 2) + inrad T / Real.sin (γ / 2) -
        (inrad T * (Real.tan (β / 2))⁻¹ + inrad T * (Real.tan (γ / 2))⁻¹)) =
      (Real.tan (β / 4))⁻¹ * (Real.tan (γ / 4))⁻¹ := by
  have hsin_β2 : Real.sin (β / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have hcos_β2 : Real.cos (β / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
  have hsin_γ2 : Real.sin (γ / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have hcos_γ2 : Real.cos (γ / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
  have htan_β4_pos : 0 < Real.tan (β / 4) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith [Real.pi_pos])
  have htan_γ4_pos : 0 < Real.tan (γ / 4) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith [Real.pi_pos])
  have hsin_β4 : Real.sin (β / 4) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])).ne'
  have hcos_β4 : Real.cos (β / 4) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).ne'
  have hsin_γ4 : Real.sin (γ / 4) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])).ne'
  have hcos_γ4 : Real.cos (γ / 4) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).ne'
  have hplus {x : ℝ} (hs2 : Real.sin (x / 2) ≠ 0) (hc2 : Real.cos (x / 2) ≠ 0)
      (hs4 : Real.sin (x / 4) ≠ 0) (hc4 : Real.cos (x / 4) ≠ 0) :
      1 / Real.sin (x / 2) + (Real.tan (x / 2))⁻¹ = (Real.tan (x / 4))⁻¹ := by
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, inv_div, inv_div,
      show x / 2 = 2 * (x / 4) by ring, Real.cos_two_mul, Real.sin_two_mul]
    field_simp
    ring
  have hminus {x : ℝ} (hs2 : Real.sin (x / 2) ≠ 0) (hc2 : Real.cos (x / 2) ≠ 0)
      (hs4 : Real.sin (x / 4) ≠ 0) (hc4 : Real.cos (x / 4) ≠ 0) :
      1 / Real.sin (x / 2) - (Real.tan (x / 2))⁻¹ = Real.tan (x / 4) := by
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, inv_div,
      show x / 2 = 2 * (x / 4) by ring, Real.cos_two_mul, Real.sin_two_mul]
    field_simp
    nlinarith [Real.sin_sq_add_cos_sq (x / 4)]
  have hnum : inrad T / Real.sin (β / 2) + inrad T / Real.sin (γ / 2) +
      (inrad T * (Real.tan (β / 2))⁻¹ + inrad T * (Real.tan (γ / 2))⁻¹) =
      inrad T * ((Real.tan (β / 4))⁻¹ + (Real.tan (γ / 4))⁻¹) := by
    have h1 := hplus hsin_β2 hcos_β2 hsin_β4 hcos_β4
    have h2 := hplus hsin_γ2 hcos_γ2 hsin_γ4 hcos_γ4
    calc inrad T / Real.sin (β / 2) + inrad T / Real.sin (γ / 2) +
          (inrad T * (Real.tan (β / 2))⁻¹ + inrad T * (Real.tan (γ / 2))⁻¹)
      _ = inrad T * ((1 / Real.sin (β / 2) + (Real.tan (β / 2))⁻¹) +
            (1 / Real.sin (γ / 2) + (Real.tan (γ / 2))⁻¹)) := by ring
      _ = inrad T * ((Real.tan (β / 4))⁻¹ + (Real.tan (γ / 4))⁻¹) := by rw [h1, h2]
  have hden : inrad T / Real.sin (β / 2) + inrad T / Real.sin (γ / 2) -
      (inrad T * (Real.tan (β / 2))⁻¹ + inrad T * (Real.tan (γ / 2))⁻¹) =
      inrad T * (Real.tan (β / 4) + Real.tan (γ / 4)) := by
    have h1 := hminus hsin_β2 hcos_β2 hsin_β4 hcos_β4
    have h2 := hminus hsin_γ2 hcos_γ2 hsin_γ4 hcos_γ4
    calc inrad T / Real.sin (β / 2) + inrad T / Real.sin (γ / 2) -
          (inrad T * (Real.tan (β / 2))⁻¹ + inrad T * (Real.tan (γ / 2))⁻¹)
      _ = inrad T * ((1 / Real.sin (β / 2) - (Real.tan (β / 2))⁻¹) +
            (1 / Real.sin (γ / 2) - (Real.tan (γ / 2))⁻¹)) := by ring
      _ = inrad T * (Real.tan (β / 4) + Real.tan (γ / 4)) := by rw [h1, h2]
  have hr_ne := (inrad_pos T).ne'
  have hsum_ne : Real.tan (β / 4) + Real.tan (γ / 4) ≠ 0 := by positivity
  have htβ_ne := htan_β4_pos.ne'
  have htγ_ne := htan_γ4_pos.ne'
  rw [hnum, hden]
  field_simp
  ring

/-- Average chord length through the incenter $I$:
$M_T(I) = \frac{2r}{\pi}\log\left(\cot\frac{A}{4}\cot\frac{B}{4}\cot\frac{C}{4}\right)$. -/
theorem avgChordLen_incenterPt :
    avgChordLen T (incenterPt T) =
      (2 * inrad T / Real.pi) *
        Real.log
          ((Real.tan (angleA T / 4))⁻¹ * (Real.tan (angleB T / 4))⁻¹ *
            (Real.tan (angleC T / 4))⁻¹) := by
  have hs : sideA T + sideB T + sideC T = 2 * semiperim T := by rw [semiperim_def, perim_def]; ring
  have hsubA := semiperim_sub_eq_inrad_mul_inv_tan_half T (angleA_pos T) (angleA_lt_pi T)
    (sideB_pos T) (sideC_pos T) hs (sideA_sq_eq T) (area_eq_half_mul_sin_angleA T)
  have hsubB := semiperim_sub_eq_inrad_mul_inv_tan_half T (angleB_pos T) (angleB_lt_pi T)
    (sideC_pos T) (sideA_pos T) (by linarith) (sideB_sq_eq T) (area_eq_half_mul_sin_angleB T)
  have hsubC := semiperim_sub_eq_inrad_mul_inv_tan_half T (angleC_pos T) (angleC_lt_pi T)
    (sideA_pos T) (sideB_pos T) (by linarith) (sideC_sq_eq T) (area_eq_half_mul_sin_angleC T)
  have ha_eq : sideA T = inrad T * (Real.tan (angleB T / 2))⁻¹ +
      inrad T * (Real.tan (angleC T / 2))⁻¹ := by linarith
  have hb_eq : sideB T = inrad T * (Real.tan (angleC T / 2))⁻¹ +
      inrad T * (Real.tan (angleA T / 2))⁻¹ := by linarith
  have hc_eq : sideC T = inrad T * (Real.tan (angleA T / 2))⁻¹ +
      inrad T * (Real.tan (angleB T / 2))⁻¹ := by linarith
  have hratA : (dist (incenterPt T) (vertB T) + dist (incenterPt T) (vertC T) + sideA T) /
      (dist (incenterPt T) (vertB T) + dist (incenterPt T) (vertC T) - sideA T) =
      (Real.tan (angleB T / 4))⁻¹ * (Real.tan (angleC T / 4))⁻¹ := by
    rw [dist_incenterPt_vertB T, dist_incenterPt_vertC T, ha_eq]
    exact incenter_ratio_eq_inv_tan_quarter_mul T (angleB_pos T) (angleB_lt_pi T)
      (angleC_pos T) (angleC_lt_pi T)
  have hratB : (dist (incenterPt T) (vertC T) + dist (incenterPt T) (vertA T) + sideB T) /
      (dist (incenterPt T) (vertC T) + dist (incenterPt T) (vertA T) - sideB T) =
      (Real.tan (angleC T / 4))⁻¹ * (Real.tan (angleA T / 4))⁻¹ := by
    rw [dist_incenterPt_vertC T, dist_incenterPt_vertA T, hb_eq]
    exact incenter_ratio_eq_inv_tan_quarter_mul T (angleC_pos T) (angleC_lt_pi T)
      (angleA_pos T) (angleA_lt_pi T)
  have hratC : (dist (incenterPt T) (vertA T) + dist (incenterPt T) (vertB T) + sideC T) /
      (dist (incenterPt T) (vertA T) + dist (incenterPt T) (vertB T) - sideC T) =
      (Real.tan (angleA T / 4))⁻¹ * (Real.tan (angleB T / 4))⁻¹ := by
    rw [dist_incenterPt_vertA T, dist_incenterPt_vertB T, hc_eq]
    exact incenter_ratio_eq_inv_tan_quarter_mul T (angleA_pos T) (angleA_lt_pi T)
      (angleB_pos T) (angleB_lt_pi T)
  have hcotA : 0 < (Real.tan (angleA T / 4))⁻¹ := inv_pos.mpr
    (Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith [angleA_pos T])
      (by linarith [angleA_lt_pi T, Real.pi_pos]))
  have hcotB : 0 < (Real.tan (angleB T / 4))⁻¹ := inv_pos.mpr
    (Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith [angleB_pos T])
      (by linarith [angleB_lt_pi T, Real.pi_pos]))
  have hcotC : 0 < (Real.tan (angleC T / 4))⁻¹ := inv_pos.mpr
    (Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith [angleC_pos T])
      (by linarith [angleC_lt_pi T, Real.pi_pos]))
  rw [avgChordLen_eq_sum_log T (incenterPt_mem_interior T),
    distSideA_incenterPt T, distSideB_incenterPt T, distSideC_incenterPt T,
    hratA, hratB, hratC,
    Real.log_mul hcotB.ne' hcotC.ne',
    Real.log_mul hcotC.ne' hcotA.ne',
    Real.log_mul hcotA.ne' hcotB.ne',
    Real.log_mul (mul_pos hcotA hcotB).ne' hcotC.ne',
    Real.log_mul hcotA.ne' hcotB.ne']
  ring

private lemma inv_tan_pi_div_twelve : (Real.tan (Real.pi / 12))⁻¹ = 2 + Real.sqrt 3 := by
  have hsin_pos : 0 < Real.sin (Real.pi / 12) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hcos_pos : 0 < Real.cos (Real.pi / 12) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsin6 : Real.sin (Real.pi / 6) = 2 * Real.sin (Real.pi / 12) * Real.cos (Real.pi / 12) := by
    rw [← Real.sin_two_mul (Real.pi / 12)]; congr 1; ring
  have hcos6 : Real.cos (Real.pi / 6) = 2 * Real.cos (Real.pi / 12) ^ 2 - 1 := by
    rw [← Real.cos_two_mul (Real.pi / 12)]; congr 1; ring
  rw [Real.sin_pi_div_six] at hsin6
  rw [Real.cos_pi_div_six] at hcos6
  rw [Real.tan_eq_sin_div_cos, inv_div]
  have hsin_ne := hsin_pos.ne'
  have hcos_ne := hcos_pos.ne'
  field_simp
  nlinarith

/-- Average chord length through the center of an equilateral triangle of side $a$:
$M_T(I) = M_T(G) = \frac{\sqrt{3}\,a}{\pi}\log(2 + \sqrt{3})$. -/
theorem avgChordLen_incenterPt_of_isEquilateral {T : PlaneTriangle} (hT : IsEquilateral T) :
    avgChordLen T (incenterPt T) =
      Real.sqrt 3 * sideA T / Real.pi * Real.log (2 + Real.sqrt 3) := by
  obtain ⟨hA, hB, hC⟩ := (isEquilateral_iff_angles T).mp hT
  have hqA : angleA T / 4 = Real.pi / 12 := by linarith
  have hqB : angleB T / 4 = Real.pi / 12 := by linarith
  have hqC : angleC T / 4 = Real.pi / 12 := by linarith
  rw [avgChordLen_incenterPt T, hqA, hqB, hqC, inv_tan_pi_div_twelve,
    inrad_eq_of_isEquilateral T hT,
    show (2 + Real.sqrt 3) * (2 + Real.sqrt 3) * (2 + Real.sqrt 3) = (2 + Real.sqrt 3) ^ 3 by ring,
    Real.log_pow]
  push_cast
  ring

/-- In an equilateral triangle, the centroid and incenter share the same average chord length. -/
theorem avgChordLen_centroidPt_of_isEquilateral {T : PlaneTriangle} (hT : IsEquilateral T) :
    avgChordLen T (centroidPt T) =
      Real.sqrt 3 * sideA T / Real.pi * Real.log (2 + Real.sqrt 3) := by
  rw [← incenterPt_eq_centroidPt_of_isEquilateral T hT]
  exact avgChordLen_incenterPt_of_isEquilateral hT

end IncenterAndEquilateral

/-! ### Centroid, Symmedian Point, Mittenpunkt, Nagel, and Gergonne Formulas -/

section ClassicalCenterFormulas

variable (T : PlaneTriangle)

private lemma mem_line_of_dist_eq_add {A B P : Plane}
    (h : dist A B = dist A P + dist P B) : P ∈ line[ℝ, A, B] := by
  by_cases hPA : P = A
  · rw [hPA]; exact left_mem_affineSpan_pair ℝ A B
  · by_cases hPB : P = B
    · rw [hPB]; exact right_mem_affineSpan_pair ℝ A B
    · rw [dist_comm P B] at h
      have hang : ∠ A P B = Real.pi :=
        (dist_eq_add_dist_iff_angle_eq_pi (Ne.symm hPA) (Ne.symm hPB)).mp h
      exact (angle_eq_pi_iff_sbtw.mp hang).wbtw.mem_affineSpan

private lemma sideA_lt_dist_add_of_distSideA_pos {P : Plane} (hd : 0 < distSideA T P) :
    sideA T < dist P (vertB T) + dist P (vertC T) := by
  have htri := dist_triangle (vertB T) P (vertC T)
  rw [dist_comm (vertB T) P, ← sideA_def] at htri
  refine lt_of_le_of_ne htri fun heq ↦ ?_
  rw [sideA_def, dist_comm P (vertB T)] at heq
  have hmem : P ∈ line[ℝ, vertB T, vertC T] := mem_line_of_dist_eq_add heq
  have hset : T.points '' ({(0 : Fin 3)}ᶜ : Set (Fin 3)) = ({vertB T, vertC T} : Set Plane) := by
    have hc : ({(0 : Fin 3)}ᶜ : Set (Fin 3)) = {1, 2} := by grind
    simp [hc, vertB_def, vertC_def]
  have hmem' : P ∈ affineSpan ℝ (T.points '' ({(0 : Fin 3)}ᶜ : Set (Fin 3))) := by rwa [hset]
  have h0 : T.signedInfDist 0 P = 0 := AffineSubspace.signedInfDist_apply_of_mem _ hmem'
  rw [distSideA_def, h0, abs_zero] at hd
  exact lt_irrefl 0 hd

private lemma sideB_lt_dist_add_of_distSideB_pos {P : Plane} (hd : 0 < distSideB T P) :
    sideB T < dist P (vertC T) + dist P (vertA T) := by
  have htri := dist_triangle (vertC T) P (vertA T)
  rw [dist_comm (vertC T) P, ← sideB_def] at htri
  refine lt_of_le_of_ne htri fun heq ↦ ?_
  rw [sideB_def, dist_comm P (vertC T)] at heq
  have hmem : P ∈ line[ℝ, vertC T, vertA T] := mem_line_of_dist_eq_add heq
  have hset : T.points '' ({(1 : Fin 3)}ᶜ : Set (Fin 3)) = ({vertC T, vertA T} : Set Plane) := by
    have hc : ({(1 : Fin 3)}ᶜ : Set (Fin 3)) = {2, 0} := by grind
    simp [hc, vertC_def, vertA_def]
  have hmem' : P ∈ affineSpan ℝ (T.points '' ({(1 : Fin 3)}ᶜ : Set (Fin 3))) := by rwa [hset]
  have h0 : T.signedInfDist 1 P = 0 := AffineSubspace.signedInfDist_apply_of_mem _ hmem'
  rw [distSideB_def, h0, abs_zero] at hd
  exact lt_irrefl 0 hd

private lemma sideC_lt_dist_add_of_distSideC_pos {P : Plane} (hd : 0 < distSideC T P) :
    sideC T < dist P (vertA T) + dist P (vertB T) := by
  have htri := dist_triangle (vertA T) P (vertB T)
  rw [dist_comm (vertA T) P, ← sideC_def] at htri
  refine lt_of_le_of_ne htri fun heq ↦ ?_
  rw [sideC_def, dist_comm P (vertA T)] at heq
  have hmem : P ∈ line[ℝ, vertA T, vertB T] := mem_line_of_dist_eq_add heq
  have hset : T.points '' ({(2 : Fin 3)}ᶜ : Set (Fin 3)) = ({vertA T, vertB T} : Set Plane) := by
    have hc : ({(2 : Fin 3)}ᶜ : Set (Fin 3)) = {0, 1} := by grind
    simp [hc, vertA_def, vertB_def]
  have hmem' : P ∈ affineSpan ℝ (T.points '' ({(2 : Fin 3)}ᶜ : Set (Fin 3))) := by rwa [hset]
  have h0 : T.signedInfDist 2 P = 0 := AffineSubspace.signedInfDist_apply_of_mem _ hmem'
  rw [distSideC_def, h0, abs_zero] at hd
  exact lt_irrefl 0 hd

private lemma centroid_ratio_eq {m₁ m₂ a : ℝ} (hden : 0 < 2 * m₁ + 2 * m₂ - 3 * a) :
    (2 / 3 * m₁ + 2 / 3 * m₂ + a) / (2 / 3 * m₁ + 2 / 3 * m₂ - a) =
      (2 * m₁ + 2 * m₂ + 3 * a) / (2 * m₁ + 2 * m₂ - 3 * a) := by
  have hden' : 2 / 3 * m₁ + 2 / 3 * m₂ - a ≠ 0 := by linarith
  have hden_ne : 2 * m₁ + 2 * m₂ - 3 * a ≠ 0 := hden.ne'
  field_simp

/-- Proposition `prop:centroid` — average chord length through the centroid $G$:
$M_T(G) = \frac{1}{3\pi} \sum_{\mathrm{cyc}} h_a \log \frac{2m_b + 2m_c + 3a}{2m_b + 2m_c - 3a}$. -/
theorem avgChordLen_centroidPt :
    avgChordLen T (centroidPt T) =
      (3 * Real.pi)⁻¹ *
        (altA T * Real.log
           ((2 * medB T + 2 * medC T + 3 * sideA T) /
             (2 * medB T + 2 * medC T - 3 * sideA T)) +
         altB T * Real.log
           ((2 * medC T + 2 * medA T + 3 * sideB T) /
             (2 * medC T + 2 * medA T - 3 * sideB T)) +
         altC T * Real.log
           ((2 * medA T + 2 * medB T + 3 * sideC T) /
             (2 * medA T + 2 * medB T - 3 * sideC T))) := by
  have hdA : 0 < distSideA T (centroidPt T) := by
    rw [distSideA_centroidPt]; exact div_pos (altA_pos T) (by norm_num)
  have hdB : 0 < distSideB T (centroidPt T) := by
    rw [distSideB_centroidPt]; exact div_pos (altB_pos T) (by norm_num)
  have hdC : 0 < distSideC T (centroidPt T) := by
    rw [distSideC_centroidPt]; exact div_pos (altC_pos T) (by norm_num)
  have hdenA : 0 < 2 * medB T + 2 * medC T - 3 * sideA T := by
    have h := sideA_lt_dist_add_of_distSideA_pos T hdA
    rw [dist_centroidPt_vertB T, dist_centroidPt_vertC T] at h
    linarith
  have hdenB : 0 < 2 * medC T + 2 * medA T - 3 * sideB T := by
    have h := sideB_lt_dist_add_of_distSideB_pos T hdB
    rw [dist_centroidPt_vertC T, dist_centroidPt_vertA T] at h
    linarith
  have hdenC : 0 < 2 * medA T + 2 * medB T - 3 * sideC T := by
    have h := sideC_lt_dist_add_of_distSideC_pos T hdC
    rw [dist_centroidPt_vertA T, dist_centroidPt_vertB T] at h
    linarith
  rw [avgChordLen_eq_sum_log T (centroidPt_mem_interior T),
    distSideA_centroidPt T, distSideB_centroidPt T, distSideC_centroidPt T,
    dist_centroidPt_vertA T, dist_centroidPt_vertB T, dist_centroidPt_vertC T,
    centroid_ratio_eq hdenA, centroid_ratio_eq hdenB, centroid_ratio_eq hdenC,
    mul_inv]
  ring

/-- Positivity of the symmedian logarithmic denominator $2(cm_b + bm_c) - (a^2 + b^2 + c^2)$. -/
theorem symmedian_denom_pos :
    sideA T ^ 2 + sideB T ^ 2 + sideC T ^ 2 < 2 * (sideC T * medB T + sideB T * medC T) := by
  have hS2 : 0 < sideA T ^ 2 + sideB T ^ 2 + sideC T ^ 2 := by
    positivity [sideA_pos T, sideB_pos T, sideC_pos T]
  have hdA : 0 < distSideA T (symmedianPt T) := by
    rw [distSideA_symmedianPt]; exact div_pos (by positivity [area_pos T, sideA_pos T]) hS2
  have htri := sideA_lt_dist_add_of_distSideA_pos T hdA
  rw [dist_symmedianPt_vertB T, dist_symmedianPt_vertC T, ← add_div, lt_div_iff₀ hS2] at htri
  have ha_pos := sideA_pos T
  nlinarith

/-- Positivity of the cyclic symmedian logarithmic denominator
$2(am_c + cm_a) - (a^2 + b^2 + c^2)$. -/
theorem symmedian_denom_pos_B :
    sideA T ^ 2 + sideB T ^ 2 + sideC T ^ 2 < 2 * (sideA T * medC T + sideC T * medA T) := by
  have hS2 : 0 < sideA T ^ 2 + sideB T ^ 2 + sideC T ^ 2 := by
    positivity [sideA_pos T, sideB_pos T, sideC_pos T]
  have hdB : 0 < distSideB T (symmedianPt T) := by
    rw [distSideB_symmedianPt]; exact div_pos (by positivity [area_pos T, sideB_pos T]) hS2
  have htri := sideB_lt_dist_add_of_distSideB_pos T hdB
  rw [dist_symmedianPt_vertC T, dist_symmedianPt_vertA T, ← add_div, lt_div_iff₀ hS2] at htri
  have hb_pos := sideB_pos T
  nlinarith

/-- Positivity of the cyclic symmedian logarithmic denominator
$2(bm_a + am_b) - (a^2 + b^2 + c^2)$. -/
theorem symmedian_denom_pos_C :
    sideA T ^ 2 + sideB T ^ 2 + sideC T ^ 2 < 2 * (sideB T * medA T + sideA T * medB T) := by
  have hS2 : 0 < sideA T ^ 2 + sideB T ^ 2 + sideC T ^ 2 := by
    positivity [sideA_pos T, sideB_pos T, sideC_pos T]
  have hdC : 0 < distSideC T (symmedianPt T) := by
    rw [distSideC_symmedianPt]; exact div_pos (by positivity [area_pos T, sideC_pos T]) hS2
  have htri := sideC_lt_dist_add_of_distSideC_pos T hdC
  rw [dist_symmedianPt_vertA T, dist_symmedianPt_vertB T, ← add_div, lt_div_iff₀ hS2] at htri
  have hc_pos := sideC_pos T
  nlinarith

private lemma symmedian_ratio_eq {S2 a M : ℝ} (hS2 : S2 ≠ 0) (ha : a ≠ 0)
    (hden : 2 * M - S2 ≠ 0) :
    (2 * a * M / S2 + a) / (2 * a * M / S2 - a) = (S2 + 2 * M) / (2 * M - S2) := by
  have hden' : 2 * a * M / S2 - a ≠ 0 := by
    intro h0; apply hden
    have h1 := congrArg (· * S2) h0
    simp only [sub_mul, div_mul_cancel₀ _ hS2, zero_mul] at h1
    exact mul_left_cancel₀ ha (by linarith)
  field_simp
  ring

/-- Proposition `prop:symmedian` — average chord length through the symmedian point $K$:
$M_T(K) = \frac{2\Delta}{\pi S_2} \sum_{\mathrm{cyc}} a \log
\frac{S_2 + 2(cm_b + bm_c)}{2(cm_b + bm_c) - S_2}$ where $S_2 = a^2 + b^2 + c^2$. -/
theorem avgChordLen_symmedianPt :
    let S2 := sideA T ^ 2 + sideB T ^ 2 + sideC T ^ 2
    avgChordLen T (symmedianPt T) =
      (2 * area T / (Real.pi * S2)) *
        (sideA T * Real.log
           ((S2 + 2 * (sideC T * medB T + sideB T * medC T)) /
             (2 * (sideC T * medB T + sideB T * medC T) - S2)) +
         sideB T * Real.log
           ((S2 + 2 * (sideA T * medC T + sideC T * medA T)) /
             (2 * (sideA T * medC T + sideC T * medA T) - S2)) +
         sideC T * Real.log
           ((S2 + 2 * (sideB T * medA T + sideA T * medB T)) /
             (2 * (sideB T * medA T + sideA T * medB T) - S2))) := by
  intro S2
  have hS2 : S2 ≠ 0 := by
    dsimp only [S2]; positivity [sideA_pos T, sideB_pos T, sideC_pos T]
  have hA : 2 * sideC T * sideA T * medB T / S2 + 2 * sideA T * sideB T * medC T / S2 =
      2 * sideA T * (sideC T * medB T + sideB T * medC T) / S2 := by ring
  have hB : 2 * sideA T * sideB T * medC T / S2 + 2 * sideB T * sideC T * medA T / S2 =
      2 * sideB T * (sideA T * medC T + sideC T * medA T) / S2 := by ring
  have hC : 2 * sideB T * sideC T * medA T / S2 + 2 * sideC T * sideA T * medB T / S2 =
      2 * sideC T * (sideB T * medA T + sideA T * medB T) / S2 := by ring
  rw [avgChordLen_eq_sum_log T (symmedianPt_mem_interior T),
    distSideA_symmedianPt T, distSideB_symmedianPt T, distSideC_symmedianPt T,
    dist_symmedianPt_vertA T, dist_symmedianPt_vertB T, dist_symmedianPt_vertC T]
  change Real.pi⁻¹ *
    (2 * area T * sideA T / S2 * Real.log ((2 * sideC T * sideA T * medB T / S2 +
        2 * sideA T * sideB T * medC T / S2 + sideA T) /
      (2 * sideC T * sideA T * medB T / S2 + 2 * sideA T * sideB T * medC T / S2 - sideA T)) +
     2 * area T * sideB T / S2 * Real.log ((2 * sideA T * sideB T * medC T / S2 +
        2 * sideB T * sideC T * medA T / S2 + sideB T) /
      (2 * sideA T * sideB T * medC T / S2 + 2 * sideB T * sideC T * medA T / S2 - sideB T)) +
     2 * area T * sideC T / S2 * Real.log ((2 * sideB T * sideC T * medA T / S2 +
        2 * sideC T * sideA T * medB T / S2 + sideC T) /
      (2 * sideB T * sideC T * medA T / S2 + 2 * sideC T * sideA T * medB T / S2 - sideC T))) = _
  rw [hA, hB, hC,
    symmedian_ratio_eq hS2 (sideA_pos T).ne' (sub_pos.mpr (symmedian_denom_pos T)).ne',
    symmedian_ratio_eq hS2 (sideB_pos T).ne' (sub_pos.mpr (symmedian_denom_pos_B T)).ne',
    symmedian_ratio_eq hS2 (sideC_pos T).ne' (sub_pos.mpr (symmedian_denom_pos_C T)).ne']
  simp only [div_eq_mul_inv, mul_inv, S2]
  ring

/-- Average chord length through the Mittenpunkt $M$:
$M_T(M) = \frac{s}{\pi(4R + r)} \sum_{\mathrm{cyc}} (s - a)
\log \frac{MB + MC + a}{MB + MC - a}$. -/
theorem avgChordLen_mittenpunktPt :
    avgChordLen T (mittenpunktPt T) =
      (semiperim T / (Real.pi * (4 * circumrad T + inrad T))) *
        ((semiperim T - sideA T) * Real.log
           ((dist (mittenpunktPt T) (vertB T) + dist (mittenpunktPt T) (vertC T) + sideA T) /
             (dist (mittenpunktPt T) (vertB T) + dist (mittenpunktPt T) (vertC T) - sideA T)) +
         (semiperim T - sideB T) * Real.log
           ((dist (mittenpunktPt T) (vertC T) + dist (mittenpunktPt T) (vertA T) + sideB T) /
             (dist (mittenpunktPt T) (vertC T) + dist (mittenpunktPt T) (vertA T) - sideB T)) +
         (semiperim T - sideC T) * Real.log
           ((dist (mittenpunktPt T) (vertA T) + dist (mittenpunktPt T) (vertB T) + sideC T) /
             (dist (mittenpunktPt T) (vertA T) + dist (mittenpunktPt T) (vertB T) - sideC T))) := by
  rw [avgChordLen_eq_sum_log T (mittenpunktPt_mem_interior T),
    distSideA_mittenpunktPt T, distSideB_mittenpunktPt T, distSideC_mittenpunktPt T]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- Average chord length through the Nagel point $N$:
$M_T(N) = \frac{2r}{\pi} \sum_{\mathrm{cyc}} \frac{s - a}{a}
\log \frac{NB + NC + a}{NB + NC - a}$. -/
theorem avgChordLen_nagelPt :
    avgChordLen T (nagelPt T) =
      (2 * inrad T / Real.pi) *
        (((semiperim T - sideA T) / sideA T) * Real.log
           ((dist (nagelPt T) (vertB T) + dist (nagelPt T) (vertC T) + sideA T) /
             (dist (nagelPt T) (vertB T) + dist (nagelPt T) (vertC T) - sideA T)) +
         ((semiperim T - sideB T) / sideB T) * Real.log
           ((dist (nagelPt T) (vertC T) + dist (nagelPt T) (vertA T) + sideB T) /
             (dist (nagelPt T) (vertC T) + dist (nagelPt T) (vertA T) - sideB T)) +
         ((semiperim T - sideC T) / sideC T) * Real.log
           ((dist (nagelPt T) (vertA T) + dist (nagelPt T) (vertB T) + sideC T) /
             (dist (nagelPt T) (vertA T) + dist (nagelPt T) (vertB T) - sideC T))) := by
  rw [avgChordLen_eq_sum_log T (nagelPt_mem_interior T),
    distSideA_nagelPt T, distSideB_nagelPt T, distSideC_nagelPt T]
  ring

/-- Average chord length through the Gergonne point $G_e$:
$M_T(G_e) = \frac{2s}{\pi(4R + r)} \sum_{\mathrm{cyc}} \frac{(s - b)(s - c)}{a}
\log \frac{G_e B + G_e C + a}{G_e B + G_e C - a}$. -/
theorem avgChordLen_gergonnePt :
    avgChordLen T (gergonnePt T) =
      (2 * semiperim T / (Real.pi * (4 * circumrad T + inrad T))) *
        (((semiperim T - sideB T) * (semiperim T - sideC T) / sideA T) * Real.log
           ((dist (gergonnePt T) (vertB T) + dist (gergonnePt T) (vertC T) + sideA T) /
             (dist (gergonnePt T) (vertB T) + dist (gergonnePt T) (vertC T) - sideA T)) +
         ((semiperim T - sideC T) * (semiperim T - sideA T) / sideB T) * Real.log
           ((dist (gergonnePt T) (vertC T) + dist (gergonnePt T) (vertA T) + sideB T) /
             (dist (gergonnePt T) (vertC T) + dist (gergonnePt T) (vertA T) - sideB T)) +
         ((semiperim T - sideA T) * (semiperim T - sideB T) / sideC T) * Real.log
           ((dist (gergonnePt T) (vertA T) + dist (gergonnePt T) (vertB T) + sideC T) /
             (dist (gergonnePt T) (vertA T) + dist (gergonnePt T) (vertB T) - sideC T))) := by
  rw [avgChordLen_eq_sum_log T (gergonnePt_mem_interior T),
    distSideA_gergonnePt T, distSideB_gergonnePt T, distSideC_gergonnePt T,
    add_comm (dist (gergonnePt T) (vertC T)) (dist (gergonnePt T) (vertA T))]
  simp only [div_eq_mul_inv, mul_inv]
  ring

end ClassicalCenterFormulas

/-! ### The 3–4–5 Triangle: Exact Values, Ordering, and Numerical Bounds -/

section Triangle345

private def pts345 : Fin 3 → Plane := ![ !₂[4, 0], !₂[0, 3], !₂[0, 0] ]

private lemma affineIndependent_pts345 : AffineIndependent ℝ pts345 := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ pts345 (2 : Fin 3),
    Fintype.linearIndependent_iff]
  intro g hg i
  have hsum : g ⟨0, by decide⟩ • (pts345 0 -ᵥ pts345 2) +
      g ⟨1, by decide⟩ • (pts345 1 -ᵥ pts345 2) = 0 := by
    rw [← hg, Fintype.sum_eq_add (⟨0, by decide⟩ : {x : Fin 3 // x ≠ 2})
      (⟨1, by decide⟩ : {x : Fin 3 // x ≠ 2}) (by decide)
      (fun x hx ↦ by rcases x with ⟨x, h2⟩; fin_cases x <;> simp_all)]
  have h0 := congrArg (fun v : Plane ↦ v 0) hsum
  have h1 := congrArg (fun v : Plane ↦ v 1) hsum
  simp only [pts345, vsub_eq_sub, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
    PiLp.zero_apply, smul_eq_mul] at h0 h1
  have hg0 : g ⟨0, by decide⟩ = 0 := by linarith
  have hg1 : g ⟨1, by decide⟩ = 0 := by linarith
  rcases i with ⟨i, hi⟩
  fin_cases i
  · exact hg0
  · exact hg1
  · exact absurd rfl hi

/-- Canonical $3\text{--}4\text{--}5$ right triangle in $\mathbb{R}^2$ with vertices
$A = (4, 0)$, $B = (0, 3)$, $C = (0, 0)$ and side lengths $a = 3$, $b = 4$, $c = 5$. -/
def triangle345 : PlaneTriangle :=
  ⟨pts345, affineIndependent_pts345⟩

/-- Side $a = BC = 3$ of `triangle345`. -/
theorem sideA_triangle345 : sideA triangle345 = 3 := by
  rw [sideA_def, vertB_def, vertC_def, EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq, triangle345, pts345, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
    Matrix.cons_val_zero]
  have hsq : |((0 : ℝ) - 0)| ^ 2 + |(3 : ℝ) - 0| ^ 2 = 3 ^ 2 := by norm_num
  rw [hsq, Real.sqrt_sq (by norm_num)]

/-- Side $b = CA = 4$ of `triangle345`. -/
theorem sideB_triangle345 : sideB triangle345 = 4 := by
  rw [sideB_def, vertC_def, vertA_def, EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq, triangle345, pts345, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one]
  have hsq : |((0 : ℝ) - 4)| ^ 2 + |(0 : ℝ) - 0| ^ 2 = 4 ^ 2 := by norm_num
  rw [hsq, Real.sqrt_sq (by norm_num)]

/-- Side $c = AB = 5$ of `triangle345`. -/
theorem sideC_triangle345 : sideC triangle345 = 5 := by
  rw [sideC_def, vertA_def, vertB_def, EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq, triangle345, pts345, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hsq : |((4 : ℝ) - 0)| ^ 2 + |(0 : ℝ) - 3| ^ 2 = 5 ^ 2 := by norm_num
  rw [hsq, Real.sqrt_sq (by norm_num)]

private lemma invariants_345 {T : PlaneTriangle}
    (ha : sideA T = 3) (hb : sideB T = 4) (hc : sideC T = 5) :
    perim T = 12 ∧ semiperim T = 6 ∧ area T = 6 ∧ inrad T = 1 ∧ circumrad T = 5 / 2 ∧
      altA T = 4 ∧ altB T = 3 ∧ altC T = 12 / 5 ∧
      medA T = Real.sqrt 73 / 2 ∧ medB T = Real.sqrt 13 ∧ medC T = 5 / 2 := by
  have hp : perim T = 12 := by rw [perim_def, ha, hb, hc]; norm_num
  have hs : semiperim T = 6 := by rw [semiperim_def, hp]; norm_num
  have harea_sq : area T ^ 2 = 6 ^ 2 := by
    rw [area_sq_eq_heron T, hs, ha, hb, hc]; norm_num
  have harea : area T = 6 :=
    (sq_eq_sq₀ (area_pos T).le (by norm_num)).mp harea_sq
  have hr : inrad T = 1 := by
    have h := area_eq_inrad_mul_semiperim T; rw [harea, hs] at h; linarith
  have hR : circumrad T = 5 / 2 := by
    have h := area_eq_prod_sides_div_four_circumrad T; rw [harea, ha, hb, hc] at h
    have hR_ne : circumrad T ≠ 0 := (circumrad_pos T).ne'
    field_simp at h; linarith
  have haltA : altA T = 4 := by
    have h := two_mul_area_eq_sideA_mul_altA T; rw [harea, ha] at h; linarith
  have haltB : altB T = 3 := by
    have h := two_mul_area_eq_sideB_mul_altB T; rw [harea, hb] at h; linarith
  have haltC : altC T = 12 / 5 := by
    have h := two_mul_area_eq_sideC_mul_altC T; rw [harea, hc] at h; linarith
  have hmedA : medA T = Real.sqrt 73 / 2 := by
    have h := four_mul_medA_sq T; rw [ha, hb, hc] at h
    have hs73 : Real.sqrt 73 ^ 2 = 73 := Real.sq_sqrt (by norm_num)
    exact (sq_eq_sq₀ (medA_pos T).le (by positivity)).mp (by linarith)
  have hmedB : medB T = Real.sqrt 13 := by
    have h := four_mul_medB_sq T; rw [ha, hb, hc] at h
    have hs13 : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
    exact (sq_eq_sq₀ (medB_pos T).le (by positivity)).mp (by linarith)
  have hmedC : medC T = 5 / 2 := by
    have h := four_mul_medC_sq T; rw [ha, hb, hc] at h
    exact (sq_eq_sq₀ (medC_pos T).le (by positivity)).mp (by linarith)
  exact ⟨hp, hs, harea, hr, hR, haltA, haltB, haltC, hmedA, hmedB, hmedC⟩

private lemma dist_barycentricPoint_vertA_sq (T : PlaneTriangle) {u₀ u₁ u₂ : ℝ}
    (hs : u₀ + u₁ + u₂ ≠ 0) :
    dist (barycentricPoint T u₀ u₁ u₂) (vertA T) ^ 2 =
      (u₁ ^ 2 * sideC T ^ 2 + u₂ ^ 2 * sideB T ^ 2 +
        u₁ * u₂ * (sideB T ^ 2 + sideC T ^ 2 - sideA T ^ 2)) / (u₀ + u₁ + u₂) ^ 2 := by
  have hv : barycentricPoint T u₀ u₁ u₂ -ᵥ vertA T =
      (u₁ / (u₀ + u₁ + u₂)) • (vertB T -ᵥ vertA T) +
        (u₂ / (u₀ + u₁ + u₂)) • (vertC T -ᵥ vertA T) := by
    rw [barycentricPoint_def, vertA_def, vertB_def, vertC_def,
      Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one
        Finset.univ _ T.points _ (T.points 0),
      vadd_vsub, Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three]
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
        vsub_self, smul_zero, zero_add]
    · rw [Fin.sum_univ_three]
      change u₀ / (u₀ + u₁ + u₂) + u₁ / (u₀ + u₁ + u₂) + u₂ / (u₀ + u₁ + u₂) = 1
      field_simp
  have hinner : 2 * ⟪vertB T -ᵥ vertA T, vertC T -ᵥ vertA T⟫ =
      sideB T ^ 2 + sideC T ^ 2 - sideA T ^ 2 := by
    have hsub : (vertC T -ᵥ vertA T) - (vertB T -ᵥ vertA T) = vertC T -ᵥ vertB T :=
      vsub_sub_vsub_cancel_right (vertC T) (vertB T) (vertA T)
    have hnorm := norm_sub_sq_real (vertC T -ᵥ vertA T) (vertB T -ᵥ vertA T)
    rw [hsub, ← dist_eq_norm_vsub, ← dist_eq_norm_vsub, ← dist_eq_norm_vsub,
      dist_comm (vertC T) (vertB T), dist_comm (vertB T) (vertA T),
      ← sideA_def, ← sideB_def, ← sideC_def, real_inner_comm] at hnorm
    linarith
  rw [dist_eq_norm_vsub, hv, norm_add_sq_real, norm_smul, norm_smul,
    ← dist_eq_norm_vsub, ← dist_eq_norm_vsub, dist_comm (vertB T) (vertA T),
    ← sideC_def, ← sideB_def,
    real_inner_smul_left, real_inner_smul_right, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs, sq_abs]
  have h1 : (u₁ / (u₀ + u₁ + u₂)) ^ 2 * sideC T ^ 2 +
      2 * (u₁ / (u₀ + u₁ + u₂) * (u₂ / (u₀ + u₁ + u₂) * ⟪vertB T -ᵥ vertA T, vertC T -ᵥ vertA T⟫)) +
      (u₂ / (u₀ + u₁ + u₂)) ^ 2 * sideB T ^ 2 =
      (u₁ ^ 2 * sideC T ^ 2 + u₂ ^ 2 * sideB T ^ 2 +
        u₁ * u₂ * (2 * ⟪vertB T -ᵥ vertA T, vertC T -ᵥ vertA T⟫)) / (u₀ + u₁ + u₂) ^ 2 := by
    field_simp
    ring
  rw [h1, hinner]

private lemma dist_barycentricPoint_vertB_sq (T : PlaneTriangle) {u₀ u₁ u₂ : ℝ}
    (hs : u₀ + u₁ + u₂ ≠ 0) :
    dist (barycentricPoint T u₀ u₁ u₂) (vertB T) ^ 2 =
      (u₂ ^ 2 * sideA T ^ 2 + u₀ ^ 2 * sideC T ^ 2 +
        u₂ * u₀ * (sideC T ^ 2 + sideA T ^ 2 - sideB T ^ 2)) / (u₀ + u₁ + u₂) ^ 2 := by
  have hv : barycentricPoint T u₀ u₁ u₂ -ᵥ vertB T =
      (u₂ / (u₀ + u₁ + u₂)) • (vertC T -ᵥ vertB T) +
        (u₀ / (u₀ + u₁ + u₂)) • (vertA T -ᵥ vertB T) := by
    rw [barycentricPoint_def, vertA_def, vertB_def, vertC_def,
      Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one
        Finset.univ _ T.points _ (T.points 1),
      vadd_vsub, Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three]
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
        vsub_self, smul_zero, zero_add, add_comm]
    · rw [Fin.sum_univ_three]
      change u₀ / (u₀ + u₁ + u₂) + u₁ / (u₀ + u₁ + u₂) + u₂ / (u₀ + u₁ + u₂) = 1
      field_simp
  have hinner : 2 * ⟪vertC T -ᵥ vertB T, vertA T -ᵥ vertB T⟫ =
      sideC T ^ 2 + sideA T ^ 2 - sideB T ^ 2 := by
    have hsub : (vertA T -ᵥ vertB T) - (vertC T -ᵥ vertB T) = vertA T -ᵥ vertC T :=
      vsub_sub_vsub_cancel_right (vertA T) (vertC T) (vertB T)
    have hnorm := norm_sub_sq_real (vertA T -ᵥ vertB T) (vertC T -ᵥ vertB T)
    rw [hsub, ← dist_eq_norm_vsub, ← dist_eq_norm_vsub, ← dist_eq_norm_vsub,
      dist_comm (vertA T) (vertC T), dist_comm (vertC T) (vertB T),
      ← sideB_def, ← sideC_def, ← sideA_def, real_inner_comm] at hnorm
    linarith
  rw [dist_eq_norm_vsub, hv, norm_add_sq_real, norm_smul, norm_smul,
    ← dist_eq_norm_vsub, ← dist_eq_norm_vsub, dist_comm (vertC T) (vertB T),
    ← sideA_def, ← sideC_def,
    real_inner_smul_left, real_inner_smul_right, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs, sq_abs]
  have h1 : (u₂ / (u₀ + u₁ + u₂)) ^ 2 * sideA T ^ 2 +
      2 * (u₂ / (u₀ + u₁ + u₂) * (u₀ / (u₀ + u₁ + u₂) * ⟪vertC T -ᵥ vertB T, vertA T -ᵥ vertB T⟫)) +
      (u₀ / (u₀ + u₁ + u₂)) ^ 2 * sideC T ^ 2 =
      (u₂ ^ 2 * sideA T ^ 2 + u₀ ^ 2 * sideC T ^ 2 +
        u₂ * u₀ * (2 * ⟪vertC T -ᵥ vertB T, vertA T -ᵥ vertB T⟫)) / (u₀ + u₁ + u₂) ^ 2 := by
    field_simp
    ring
  rw [h1, hinner]

private lemma dist_barycentricPoint_vertC_sq (T : PlaneTriangle) {u₀ u₁ u₂ : ℝ}
    (hs : u₀ + u₁ + u₂ ≠ 0) :
    dist (barycentricPoint T u₀ u₁ u₂) (vertC T) ^ 2 =
      (u₀ ^ 2 * sideB T ^ 2 + u₁ ^ 2 * sideA T ^ 2 +
        u₀ * u₁ * (sideA T ^ 2 + sideB T ^ 2 - sideC T ^ 2)) / (u₀ + u₁ + u₂) ^ 2 := by
  have hv : barycentricPoint T u₀ u₁ u₂ -ᵥ vertC T =
      (u₀ / (u₀ + u₁ + u₂)) • (vertA T -ᵥ vertC T) +
        (u₁ / (u₀ + u₁ + u₂)) • (vertB T -ᵥ vertC T) := by
    rw [barycentricPoint_def, vertA_def, vertB_def, vertC_def,
      Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one
        Finset.univ _ T.points _ (T.points 2),
      vadd_vsub, Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three]
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        vsub_self, smul_zero, add_zero]
    · rw [Fin.sum_univ_three]
      change u₀ / (u₀ + u₁ + u₂) + u₁ / (u₀ + u₁ + u₂) + u₂ / (u₀ + u₁ + u₂) = 1
      field_simp
  have hinner : 2 * ⟪vertA T -ᵥ vertC T, vertB T -ᵥ vertC T⟫ =
      sideA T ^ 2 + sideB T ^ 2 - sideC T ^ 2 := by
    have hsub : (vertA T -ᵥ vertC T) - (vertB T -ᵥ vertC T) = vertA T -ᵥ vertB T :=
      vsub_sub_vsub_cancel_right (vertA T) (vertB T) (vertC T)
    have hnorm := norm_sub_sq_real (vertA T -ᵥ vertC T) (vertB T -ᵥ vertC T)
    rw [hsub, ← dist_eq_norm_vsub, ← dist_eq_norm_vsub, ← dist_eq_norm_vsub,
      dist_comm (vertA T) (vertC T), ← sideC_def, ← sideB_def, ← sideA_def] at hnorm
    linarith
  rw [dist_eq_norm_vsub, hv, norm_add_sq_real, norm_smul, norm_smul,
    ← dist_eq_norm_vsub, ← dist_eq_norm_vsub, dist_comm (vertA T) (vertC T),
    ← sideB_def, ← sideA_def,
    real_inner_smul_left, real_inner_smul_right, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs, sq_abs]
  have h1 : (u₀ / (u₀ + u₁ + u₂)) ^ 2 * sideB T ^ 2 +
      2 * (u₀ / (u₀ + u₁ + u₂) * (u₁ / (u₀ + u₁ + u₂) * ⟪vertA T -ᵥ vertC T, vertB T -ᵥ vertC T⟫)) +
      (u₁ / (u₀ + u₁ + u₂)) ^ 2 * sideA T ^ 2 =
      (u₀ ^ 2 * sideB T ^ 2 + u₁ ^ 2 * sideA T ^ 2 +
        u₀ * u₁ * (2 * ⟪vertA T -ᵥ vertC T, vertB T -ᵥ vertC T⟫)) / (u₀ + u₁ + u₂) ^ 2 := by
    field_simp
    ring
  rw [h1, hinner]

/-- Exact closed-form evaluation at the incenter $I$ of any $3\text{--}4\text{--}5$ triangle:
$M_T(I) = \frac{2}{\pi}(\mathrm{arsinh}\,3 + \mathrm{arsinh}\,2 +
\mathrm{arsinh}\,1)$. -/
theorem avgChordLen_incenterPt_345_arsinh {T : PlaneTriangle}
    (ha : sideA T = 3) (hb : sideB T = 4) (hc : sideC T = 5) :
    avgChordLen T (incenterPt T) =
      (2 / Real.pi) * (Real.arsinh 3 + Real.arsinh 2 + Real.arsinh 1) := by
  obtain ⟨_, hs, _, hr, _, _, _, _, _, _, _⟩ := invariants_345 ha hb hc
  have hIA : dist (incenterPt T) (vertA T) = Real.sqrt 10 := by
    have h := dist_incenterPt_vertA_sq T; rw [hs, ha, hr] at h
    exact (sq_eq_sq₀ dist_nonneg (by positivity)).mp
      (by linarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)])
  have hIB : dist (incenterPt T) (vertB T) = Real.sqrt 5 := by
    have h := dist_incenterPt_vertB_sq T; rw [hs, hb, hr] at h
    exact (sq_eq_sq₀ dist_nonneg (by positivity)).mp
      (by linarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)])
  have hIC : dist (incenterPt T) (vertC T) = Real.sqrt 2 := by
    have h := dist_incenterPt_vertC_sq T; rw [hs, hc, hr] at h
    exact (sq_eq_sq₀ dist_nonneg (by positivity)).mp
      (by linarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)])
  have h10 : Real.sqrt 10 = Real.sqrt 2 * Real.sqrt 5 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hgt2 : 1 < Real.sqrt 2 := by nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  have hgt5 : 2 < Real.sqrt 5 := by nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)]
  have hgt10 : 3 < Real.sqrt 10 := by nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 10)]
  have hars1 : Real.arsinh 1 = Real.log (1 + Real.sqrt 2) := by rw [Real.arsinh]; norm_num
  have hars2 : Real.arsinh 2 = Real.log (2 + Real.sqrt 5) := by rw [Real.arsinh]; norm_num
  have hars3 : Real.arsinh 3 = Real.log (3 + Real.sqrt 10) := by rw [Real.arsinh]; norm_num
  have hratA : (Real.sqrt 5 + Real.sqrt 2 + 3) / (Real.sqrt 5 + Real.sqrt 2 - 3) =
      (2 + Real.sqrt 5) * (1 + Real.sqrt 2) := by
    rw [div_eq_iff (by linarith)]
    calc Real.sqrt 5 + Real.sqrt 2 + 3
        = (2 + Real.sqrt 5) * (1 + Real.sqrt 2) * (Real.sqrt 5 + Real.sqrt 2 - 3) -
            ((2 * Real.sqrt 2 ^ 2 + Real.sqrt 5 ^ 2 - 9) +
              (Real.sqrt 2 ^ 2 * Real.sqrt 5 + Real.sqrt 5 ^ 2 * Real.sqrt 2 -
                5 * Real.sqrt 2 - 2 * Real.sqrt 5)) := by ring
      _ = (2 + Real.sqrt 5) * (1 + Real.sqrt 2) * (Real.sqrt 5 + Real.sqrt 2 - 3) := by
            rw [hs2, hs5]; ring
  have hratB : (Real.sqrt 2 + Real.sqrt 10 + 4) / (Real.sqrt 2 + Real.sqrt 10 - 4) =
      (1 + Real.sqrt 2) * (3 + Real.sqrt 10) := by
    rw [div_eq_iff (by linarith), h10]
    calc Real.sqrt 2 + Real.sqrt 2 * Real.sqrt 5 + 4
        = (1 + Real.sqrt 2) * (3 + Real.sqrt 2 * Real.sqrt 5) *
            (Real.sqrt 2 + Real.sqrt 2 * Real.sqrt 5 - 4) -
            ((3 * Real.sqrt 2 ^ 2 + Real.sqrt 2 ^ 2 * Real.sqrt 5 ^ 2 - 16) +
              (Real.sqrt 2 ^ 2 * Real.sqrt 2 * Real.sqrt 5 +
                Real.sqrt 2 ^ 2 * Real.sqrt 2 * Real.sqrt 5 ^ 2 -
                10 * Real.sqrt 2 - 2 * Real.sqrt 2 * Real.sqrt 5)) := by ring
      _ = (1 + Real.sqrt 2) * (3 + Real.sqrt 2 * Real.sqrt 5) *
            (Real.sqrt 2 + Real.sqrt 2 * Real.sqrt 5 - 4) := by rw [hs2, hs5]; ring
  have hratC : (Real.sqrt 10 + Real.sqrt 5 + 5) / (Real.sqrt 10 + Real.sqrt 5 - 5) =
      (3 + Real.sqrt 10) * (2 + Real.sqrt 5) := by
    rw [div_eq_iff (by linarith), h10]
    calc Real.sqrt 2 * Real.sqrt 5 + Real.sqrt 5 + 5
        = (3 + Real.sqrt 2 * Real.sqrt 5) * (2 + Real.sqrt 5) *
            (Real.sqrt 2 * Real.sqrt 5 + Real.sqrt 5 - 5) -
            ((3 * Real.sqrt 5 ^ 2 + 2 * Real.sqrt 5 ^ 2 * Real.sqrt 2 ^ 2 - 35) +
              (Real.sqrt 5 ^ 2 * Real.sqrt 5 * Real.sqrt 2 +
                Real.sqrt 5 ^ 2 * Real.sqrt 5 * Real.sqrt 2 ^ 2 -
                10 * Real.sqrt 5 - 5 * Real.sqrt 5 * Real.sqrt 2)) := by ring
      _ = (3 + Real.sqrt 2 * Real.sqrt 5) * (2 + Real.sqrt 5) *
            (Real.sqrt 2 * Real.sqrt 5 + Real.sqrt 5 - 5) := by rw [hs2, hs5]; ring
  rw [avgChordLen_eq_sum_log T (incenterPt_mem_interior T),
    distSideA_incenterPt T, distSideB_incenterPt T, distSideC_incenterPt T,
    hr, hIA, hIB, hIC, ha, hb, hc, hratA, hratB, hratC,
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    hars1, hars2, hars3]
  ring

private lemma nat_lt_sqrt {n k : ℕ} (hk : k ^ 2 < n) : (k : ℝ) < Real.sqrt n := by
  have h1 : ((k : ℝ) ^ 2) < (Real.sqrt n) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]; exact_mod_cast hk
  nlinarith [Real.sqrt_nonneg n]

/-- Exact closed-form evaluation at the centroid $G$ of any $3\text{--}4\text{--}5$ triangle. -/
theorem avgChordLen_centroidPt_345 {T : PlaneTriangle}
    (ha : sideA T = 3) (hb : sideB T = 4) (hc : sideC T = 5) :
    avgChordLen T (centroidPt T) =
      (3 * Real.pi)⁻¹ *
        (4 * Real.log ((Real.sqrt 13 + 7) / (Real.sqrt 13 - 2)) +
         3 * Real.log ((Real.sqrt 73 + 17) / (Real.sqrt 73 - 7)) +
         (12 / 5) * Real.log ((Real.sqrt 73 + 2 * Real.sqrt 13 + 15) /
           (Real.sqrt 73 + 2 * Real.sqrt 13 - 15))) := by
  obtain ⟨_, _, _, _, _, haltA, haltB, haltC, hmedA, hmedB, hmedC⟩ := invariants_345 ha hb hc
  have h13 : (3 : ℝ) < Real.sqrt 13 := by simpa using nat_lt_sqrt (n := 13) (k := 3) (by norm_num)
  have h73 : (8 : ℝ) < Real.sqrt 73 := by simpa using nat_lt_sqrt (n := 73) (k := 8) (by norm_num)
  have hA : (2 * Real.sqrt 13 + 2 * (5 / 2) + 3 * 3) / (2 * Real.sqrt 13 + 2 * (5 / 2) - 3 * 3) =
      (Real.sqrt 13 + 7) / (Real.sqrt 13 - 2) := by
    rw [div_eq_div_iff (by linarith) (by linarith)]; ring
  have hB : (2 * (5 / 2) + 2 * (Real.sqrt 73 / 2) + 3 * 4) /
      (2 * (5 / 2) + 2 * (Real.sqrt 73 / 2) - 3 * 4) =
      (Real.sqrt 73 + 17) / (Real.sqrt 73 - 7) := by
    rw [div_eq_div_iff (by linarith) (by linarith)]; ring
  have hC : (2 * (Real.sqrt 73 / 2) + 2 * Real.sqrt 13 + 3 * 5) /
      (2 * (Real.sqrt 73 / 2) + 2 * Real.sqrt 13 - 3 * 5) =
      (Real.sqrt 73 + 2 * Real.sqrt 13 + 15) / (Real.sqrt 73 + 2 * Real.sqrt 13 - 15) := by
    congr 1 <;> ring
  rw [avgChordLen_centroidPt T, haltA, haltB, haltC, hmedA, hmedB, hmedC, ha, hb, hc, hA, hB, hC]

/-- Exact closed-form evaluation at the symmedian point $K$ of any $3\text{--}4\text{--}5$
triangle. -/
theorem avgChordLen_symmedianPt_345 {T : PlaneTriangle}
    (ha : sideA T = 3) (hb : sideB T = 4) (hc : sideC T = 5) :
    avgChordLen T (symmedianPt T) =
      (6 / (25 * Real.pi)) *
        (3 * Real.log ((7 + Real.sqrt 13) / (Real.sqrt 13 - 3)) +
         4 * Real.log ((13 + Real.sqrt 73) / (Real.sqrt 73 - 7)) +
         5 * Real.log ((50 + 4 * Real.sqrt 73 + 6 * Real.sqrt 13) /
           (4 * Real.sqrt 73 + 6 * Real.sqrt 13 - 50))) := by
  obtain ⟨_, _, harea, _, _, _, _, _, hmedA, hmedB, hmedC⟩ := invariants_345 ha hb hc
  have h13 : (3 : ℝ) < Real.sqrt 13 := by simpa using nat_lt_sqrt (n := 13) (k := 3) (by norm_num)
  have h73 : (8 : ℝ) < Real.sqrt 73 := by simpa using nat_lt_sqrt (n := 73) (k := 8) (by norm_num)
  have hA : ((3 : ℝ) ^ 2 + 4 ^ 2 + 5 ^ 2 + 2 * (5 * Real.sqrt 13 + 4 * (5 / 2))) /
      (2 * (5 * Real.sqrt 13 + 4 * (5 / 2)) - (3 ^ 2 + 4 ^ 2 + 5 ^ 2)) =
      (7 + Real.sqrt 13) / (Real.sqrt 13 - 3) := by
    rw [div_eq_div_iff (by linarith) (by linarith)]; ring
  have hB : ((3 : ℝ) ^ 2 + 4 ^ 2 + 5 ^ 2 + 2 * (3 * (5 / 2) + 5 * (Real.sqrt 73 / 2))) /
      (2 * (3 * (5 / 2) + 5 * (Real.sqrt 73 / 2)) - (3 ^ 2 + 4 ^ 2 + 5 ^ 2)) =
      (13 + Real.sqrt 73) / (Real.sqrt 73 - 7) := by
    rw [div_eq_div_iff (by linarith) (by linarith)]; ring
  have hC : ((3 : ℝ) ^ 2 + 4 ^ 2 + 5 ^ 2 + 2 * (4 * (Real.sqrt 73 / 2) + 3 * Real.sqrt 13)) /
      (2 * (4 * (Real.sqrt 73 / 2) + 3 * Real.sqrt 13) - (3 ^ 2 + 4 ^ 2 + 5 ^ 2)) =
      (50 + 4 * Real.sqrt 73 + 6 * Real.sqrt 13) /
        (4 * Real.sqrt 73 + 6 * Real.sqrt 13 - 50) := by
    congr 1 <;> ring
  rw [avgChordLen_symmedianPt T, harea, hmedA, hmedB, hmedC, ha, hb, hc, hA, hB, hC]
  ring

private lemma div_eleven_ratio_eq {x y c : ℝ} (hden : x + y - 11 * c ≠ 0) :
    (x / 11 + y / 11 + c) / (x / 11 + y / 11 - c) = (x + y + 11 * c) / (x + y - 11 * c) := by
  have hden' : x / 11 + y / 11 - c ≠ 0 := by
    intro h0; apply hden; linear_combination 11 * h0
  field_simp

private lemma dist_of_sq_eq {P Q : Plane} {d : ℝ} (hd : 0 ≤ d) (hsq : dist P Q ^ 2 = d ^ 2) :
    dist P Q = d :=
  (sq_eq_sq₀ dist_nonneg hd).mp hsq

/-- Exact closed-form evaluation at the Mittenpunkt $M$ of any $3\text{--}4\text{--}5$ triangle. -/
theorem avgChordLen_mittenpunktPt_345 {T : PlaneTriangle}
    (ha : sideA T = 3) (hb : sideB T = 4) (hc : sideC T = 5) :
    avgChordLen T (mittenpunktPt T) =
      (6 / (11 * Real.pi)) *
        (3 * Real.log ((Real.sqrt 765 + Real.sqrt 468 + 33) /
            (Real.sqrt 765 + Real.sqrt 468 - 33)) +
         2 * Real.log ((Real.sqrt 468 + Real.sqrt 820 + 44) /
            (Real.sqrt 468 + Real.sqrt 820 - 44)) +
         Real.log ((Real.sqrt 820 + Real.sqrt 765 + 55) /
            (Real.sqrt 820 + Real.sqrt 765 - 55))) := by
  obtain ⟨_, hs, _, hr, hR, _, _, _, _, _, _⟩ := invariants_345 ha hb hc
  have hM_def : mittenpunktPt T = barycentricPoint T 9 8 5 := by
    rw [mittenpunktPt_def]; dsimp only; rw [hs, ha, hb, hc]; norm_num
  have hMA : dist (mittenpunktPt T) (vertA T) = Real.sqrt 820 / 11 := dist_of_sq_eq (by positivity)
    (by rw [hM_def, dist_barycentricPoint_vertA_sq T (by norm_num), ha, hb, hc, div_pow,
      Real.sq_sqrt (by norm_num)]; norm_num)
  have hMB : dist (mittenpunktPt T) (vertB T) = Real.sqrt 765 / 11 := dist_of_sq_eq (by positivity)
    (by rw [hM_def, dist_barycentricPoint_vertB_sq T (by norm_num), ha, hb, hc, div_pow,
      Real.sq_sqrt (by norm_num)]; norm_num)
  have hMC : dist (mittenpunktPt T) (vertC T) = Real.sqrt 468 / 11 := dist_of_sq_eq (by positivity)
    (by rw [hM_def, dist_barycentricPoint_vertC_sq T (by norm_num), ha, hb, hc, div_pow,
      Real.sq_sqrt (by norm_num)]; norm_num)
  have h468 : (21 : ℝ) < Real.sqrt 468 :=
    by simpa using nat_lt_sqrt (n := 468) (k := 21) (by norm_num)
  have h765 : (27 : ℝ) < Real.sqrt 765 :=
    by simpa using nat_lt_sqrt (n := 765) (k := 27) (by norm_num)
  have h820 : (28 : ℝ) < Real.sqrt 820 :=
    by simpa using nat_lt_sqrt (n := 820) (k := 28) (by norm_num)
  have hA := div_eleven_ratio_eq (x := Real.sqrt 765) (y := Real.sqrt 468) (c := 3) (by linarith)
  have hB := div_eleven_ratio_eq (x := Real.sqrt 468) (y := Real.sqrt 820) (c := 4) (by linarith)
  have hC := div_eleven_ratio_eq (x := Real.sqrt 820) (y := Real.sqrt 765) (c := 5) (by linarith)
  norm_num only [mul_one] at hA hB hC
  rw [avgChordLen_mittenpunktPt T, hMA, hMB, hMC, hs, hR, hr, ha, hb, hc, hA, hB, hC]
  ring

/-- Exact closed-form evaluation at the Gergonne point $G_e$ of any $3\text{--}4\text{--}5$
triangle. -/
theorem avgChordLen_gergonnePt_345 {T : PlaneTriangle}
    (ha : sideA T = 3) (hb : sideB T = 4) (hc : sideC T = 5) :
    avgChordLen T (gergonnePt T) =
      Real.pi⁻¹ *
        ((8 / 11) * Real.log ((Real.sqrt 640 + Real.sqrt 145 + 33) /
            (Real.sqrt 640 + Real.sqrt 145 - 33)) +
         (9 / 11) * Real.log ((Real.sqrt 145 + Real.sqrt 1377 + 44) /
            (Real.sqrt 145 + Real.sqrt 1377 - 44)) +
         (72 / 55) * Real.log ((Real.sqrt 1377 + Real.sqrt 640 + 55) /
            (Real.sqrt 1377 + Real.sqrt 640 - 55))) := by
  obtain ⟨_, hs, _, hr, hR, _, _, _, _, _, _⟩ := invariants_345 ha hb hc
  have hGe_def : gergonnePt T = barycentricPoint T 2 3 6 := by
    rw [gergonnePt_def]; dsimp only; rw [hs, ha, hb, hc]; norm_num
  have hGeA : dist (gergonnePt T) (vertA T) = Real.sqrt 1377 / 11 := dist_of_sq_eq (by positivity)
    (by rw [hGe_def, dist_barycentricPoint_vertA_sq T (by norm_num), ha, hb, hc, div_pow,
      Real.sq_sqrt (by norm_num)]; norm_num)
  have hGeB : dist (gergonnePt T) (vertB T) = Real.sqrt 640 / 11 := dist_of_sq_eq (by positivity)
    (by rw [hGe_def, dist_barycentricPoint_vertB_sq T (by norm_num), ha, hb, hc, div_pow,
      Real.sq_sqrt (by norm_num)]; norm_num)
  have hGeC : dist (gergonnePt T) (vertC T) = Real.sqrt 145 / 11 := dist_of_sq_eq (by positivity)
    (by rw [hGe_def, dist_barycentricPoint_vertC_sq T (by norm_num), ha, hb, hc, div_pow,
      Real.sq_sqrt (by norm_num)]; norm_num)
  have h145 : (12 : ℝ) < Real.sqrt 145 :=
    by simpa using nat_lt_sqrt (n := 145) (k := 12) (by norm_num)
  have h640 : (25 : ℝ) < Real.sqrt 640 :=
    by simpa using nat_lt_sqrt (n := 640) (k := 25) (by norm_num)
  have h1377 : (37 : ℝ) < Real.sqrt 1377 :=
    by simpa using nat_lt_sqrt (n := 1377) (k := 37) (by norm_num)
  have hA := div_eleven_ratio_eq (x := Real.sqrt 640) (y := Real.sqrt 145) (c := 3) (by linarith)
  have hB := div_eleven_ratio_eq (x := Real.sqrt 145) (y := Real.sqrt 1377) (c := 4) (by linarith)
  have hC := div_eleven_ratio_eq (x := Real.sqrt 1377) (y := Real.sqrt 640) (c := 5) (by linarith)
  norm_num only [mul_one] at hA hB hC
  rw [avgChordLen_gergonnePt T, hGeA, hGeB, hGeC, hs, hR, hr, ha, hb, hc, hA, hB, hC]
  ring

/-- Exact closed-form evaluation at the Nagel point $N$ of any $3\text{--}4\text{--}5$ triangle. -/
theorem avgChordLen_nagelPt_345 {T : PlaneTriangle}
    (ha : sideA T = 3) (hb : sideB T = 4) (hc : sideC T = 5) :
    avgChordLen T (nagelPt T) =
      Real.pi⁻¹ *
        (2 * Real.log ((2 * Real.sqrt 2 + Real.sqrt 5 + 3) /
            (2 * Real.sqrt 2 + Real.sqrt 5 - 3)) +
         Real.log ((2 * Real.sqrt 5 + 4) / (2 * Real.sqrt 5 - 4)) +
         (2 / 5) * Real.log ((Real.sqrt 5 + 2 * Real.sqrt 2 + 5) /
            (Real.sqrt 5 + 2 * Real.sqrt 2 - 5))) := by
  obtain ⟨_, hs, _, hr, _, _, _, _, _, _, _⟩ := invariants_345 ha hb hc
  have hN_def : nagelPt T = barycentricPoint T 3 2 1 := by
    rw [nagelPt_def, hs, ha, hb, hc]; norm_num
  have hNA : dist (nagelPt T) (vertA T) = Real.sqrt 5 := dist_of_sq_eq (by positivity)
    (by rw [hN_def, dist_barycentricPoint_vertA_sq T (by norm_num), ha, hb, hc,
      Real.sq_sqrt (by norm_num)]; norm_num)
  have hNB : dist (nagelPt T) (vertB T) = 2 * Real.sqrt 2 := dist_of_sq_eq (by positivity)
    (by rw [hN_def, dist_barycentricPoint_vertB_sq T (by norm_num), ha, hb, hc]; ring_nf
        rw [Real.sq_sqrt (by norm_num)]; norm_num)
  have hNC : dist (nagelPt T) (vertC T) = Real.sqrt 5 := dist_of_sq_eq (by positivity)
    (by rw [hN_def, dist_barycentricPoint_vertC_sq T (by norm_num), ha, hb, hc,
      Real.sq_sqrt (by norm_num)]; norm_num)
  have h2s5 : Real.sqrt 5 + Real.sqrt 5 = 2 * Real.sqrt 5 := by ring
  rw [avgChordLen_nagelPt T, hNA, hNB, hNC, hs, hr, ha, hb, hc, h2s5]
  ring

private lemma sqrt_mem_Icc {x a b : ℝ} (hb : 0 ≤ b) (ha2 : a ^ 2 ≤ x) (hb2 : x ≤ b ^ 2) :
    Real.sqrt x ∈ Icc a b :=
  ⟨Real.le_sqrt_of_sq_le ha2, Real.sqrt_le_iff.mpr ⟨hb, hb2⟩⟩

private lemma log_mem_Icc_of_div16 {x lo hi : ℝ} (hx : 0 < x)
    (hlo0 : 0 ≤ lo) (hlo16 : lo ≤ 16) (hhi0 : 0 ≤ hi)
    (hlo_x : ((∑ m ∈ Finset.range 9, (lo / 16) ^ m / m.factorial) +
      (lo / 16) ^ 9 * 10 / (Nat.factorial 9 * 9)) ^ 16 ≤ x)
    (hhi_x : x ≤ (∑ m ∈ Finset.range 9, (hi / 16) ^ m / m.factorial) ^ 16) :
    Real.log x ∈ Icc lo hi := by
  refine ⟨?_, ?_⟩
  · have hexp_lo : Real.exp lo ≤ x := by
      have h1 : Real.exp (lo / 16) ≤
          (∑ m ∈ Finset.range 9, (lo / 16) ^ m / m.factorial) +
            (lo / 16) ^ 9 * 10 / (Nat.factorial 9 * 9) := by
        have hb := Real.exp_bound' (x := lo / 16) (n := 9) (by linarith) (by linarith) (by decide)
        push_cast at hb; norm_num at hb ⊢; exact hb
      have h2 : Real.exp lo ≤ ((∑ m ∈ Finset.range 9, (lo / 16) ^ m / m.factorial) +
          (lo / 16) ^ 9 * 10 / (Nat.factorial 9 * 9)) ^ 16 := by
        calc Real.exp lo = Real.exp ((16 : ℕ) * (lo / 16)) := by push_cast; ring_nf
          _ = Real.exp (lo / 16) ^ 16 := by rw [Real.exp_nat_mul]
          _ ≤ _ := pow_le_pow_left₀ (Real.exp_nonneg _) h1 16
      exact h2.trans hlo_x
    exact (Real.le_log_iff_exp_le hx).mpr hexp_lo
  · have hexp_hi : x ≤ Real.exp hi := by
      have h1 : (∑ m ∈ Finset.range 9, (hi / 16) ^ m / m.factorial) ≤ Real.exp (hi / 16) :=
        Real.sum_le_exp_of_nonneg (by linarith) 9
      have hnonneg : 0 ≤ ∑ m ∈ Finset.range 9, (hi / 16) ^ m / m.factorial :=
        Finset.sum_nonneg fun m _ ↦ by positivity
      have h2 : (∑ m ∈ Finset.range 9, (hi / 16) ^ m / m.factorial) ^ 16 ≤ Real.exp hi := by
        calc (∑ m ∈ Finset.range 9, (hi / 16) ^ m / m.factorial) ^ 16
          _ ≤ Real.exp (hi / 16) ^ 16 := pow_le_pow_left₀ hnonneg h1 16
          _ = Real.exp ((16 : ℕ) * (hi / 16)) := by rw [← Real.exp_nat_mul]
          _ = Real.exp hi := by push_cast; ring_nf
      exact hhi_x.trans h2
    exact (Real.log_le_iff_le_exp hx).mpr hexp_hi

private lemma log_ratio_mem_Icc {n₁ d₁ lo hi : ℝ} (nLo nHi dLo dHi : ℝ)
    (hn1 : nLo ≤ n₁) (hn2 : n₁ ≤ nHi) (hd1 : dLo ≤ d₁) (hd2 : d₁ ≤ dHi)
    (hdLo : 0 < dLo) (hnLo : 0 < nLo) (hlo0 : 0 ≤ lo) (hlo16 : lo ≤ 16) (hhi0 : 0 ≤ hi)
    (hlo_a : ((∑ m ∈ Finset.range 9, (lo / 16) ^ m / m.factorial) +
      (lo / 16) ^ 9 * 10 / (Nat.factorial 9 * 9)) ^ 16 ≤ nLo / dHi)
    (hhi_b : nHi / dLo ≤ (∑ m ∈ Finset.range 9, (hi / 16) ^ m / m.factorial) ^ 16) :
    Real.log (n₁ / d₁) ∈ Icc lo hi := by
  have hmem1 : nLo / dHi ≤ n₁ / d₁ :=
    div_le_div₀ (hnLo.trans_le hn1).le hn1 (hdLo.trans_le hd1) hd2
  have hmem2 : n₁ / d₁ ≤ nHi / dLo :=
    div_le_div₀ (hnLo.trans_le (hn1.trans hn2)).le hn2 hdLo hd1
  exact log_mem_Icc_of_div16 (div_pos (hnLo.trans_le hn1) (hdLo.trans_le hd1))
    hlo0 hlo16 hhi0 (hlo_a.trans hmem1) (hmem2.trans hhi_b)

private lemma pi_mem_Icc : Real.pi ∈ Icc (3141592 / 1000000 : ℝ) (3141593 / 1000000) :=
  ⟨by linarith [Real.pi_gt_d6], by linarith [Real.pi_lt_d6]⟩
private lemma sqrt2_mem : Real.sqrt 2 ∈ Icc (1414213562 / 10 ^ 9 : ℝ) (1414213563 / 10 ^ 9) :=
  sqrt_mem_Icc (by norm_num) (by norm_num) (by norm_num)
private lemma sqrt3_mem : Real.sqrt 3 ∈ Icc (1732050807 / 10 ^ 9 : ℝ) (1732050808 / 10 ^ 9) :=
  sqrt_mem_Icc (by norm_num) (by norm_num) (by norm_num)
private lemma sqrt5_mem : Real.sqrt 5 ∈ Icc (2236067977 / 10 ^ 9 : ℝ) (2236067978 / 10 ^ 9) :=
  sqrt_mem_Icc (by norm_num) (by norm_num) (by norm_num)
private lemma sqrt10_mem : Real.sqrt 10 ∈ Icc (3162277660 / 10 ^ 9 : ℝ) (3162277661 / 10 ^ 9) :=
  sqrt_mem_Icc (by norm_num) (by norm_num) (by norm_num)
private lemma sqrt13_mem : Real.sqrt 13 ∈ Icc (3605551275 / 10 ^ 9 : ℝ) (3605551276 / 10 ^ 9) :=
  sqrt_mem_Icc (by norm_num) (by norm_num) (by norm_num)
private lemma sqrt73_mem : Real.sqrt 73 ∈ Icc (8544003745 / 10 ^ 9 : ℝ) (8544003746 / 10 ^ 9) :=
  sqrt_mem_Icc (by norm_num) (by norm_num) (by norm_num)
private lemma sqrt145_mem : Real.sqrt 145 ∈ Icc (12041594578 / 10 ^ 9 : ℝ) (12041594579 / 10 ^ 9) :=
  sqrt_mem_Icc (by norm_num) (by norm_num) (by norm_num)
private lemma sqrt468_mem : Real.sqrt 468 ∈ Icc (21633307652 / 10 ^ 9 : ℝ) (21633307653 / 10 ^ 9) :=
  sqrt_mem_Icc (by norm_num) (by norm_num) (by norm_num)
private lemma sqrt640_mem : Real.sqrt 640 ∈ Icc (25298221281 / 10 ^ 9 : ℝ) (25298221282 / 10 ^ 9) :=
  sqrt_mem_Icc (by norm_num) (by norm_num) (by norm_num)
private lemma sqrt765_mem : Real.sqrt 765 ∈ Icc (27658633371 / 10 ^ 9 : ℝ) (27658633372 / 10 ^ 9) :=
  sqrt_mem_Icc (by norm_num) (by norm_num) (by norm_num)
private lemma sqrt820_mem : Real.sqrt 820 ∈ Icc (28635642126 / 10 ^ 9 : ℝ) (28635642127 / 10 ^ 9) :=
  sqrt_mem_Icc (by norm_num) (by norm_num) (by norm_num)
private lemma sqrt1377_mem :
    Real.sqrt 1377 ∈ Icc (37107950630 / 10 ^ 9 : ℝ) (37107950631 / 10 ^ 9) :=
  sqrt_mem_Icc (by norm_num) (by norm_num) (by norm_num)

private lemma abs_sub_lt_of_quot_bounds {S target eps : ℝ} (lo hi : ℝ)
    (hS : S ∈ Icc lo hi) (hlo : 0 ≤ lo)
    (h1 : target - eps < lo / (3141593 / 1000000))
    (h2 : hi / (3141592 / 1000000) < target + eps) :
    |S / Real.pi - target| < eps := by
  obtain ⟨hp1, hp2⟩ := pi_mem_Icc
  have hpLo : (0 : ℝ) < 3141592 / 1000000 := by norm_num
  have hlow : lo / (3141593 / 1000000) ≤ S / Real.pi :=
    div_le_div₀ (hlo.trans hS.1) hS.1 (hpLo.trans_le hp1) hp2
  have hhigh : S / Real.pi ≤ hi / (3141592 / 1000000) :=
    div_le_div₀ (hlo.trans (hS.1.trans hS.2)) hS.2 hpLo hp1
  rw [abs_sub_lt_iff]
  exact ⟨by linarith, by linarith⟩

/-- Five-decimal-place bound for the equilateral perimeter-12 benchmark:
$\left|\frac{12}{\pi\sqrt{3}}\log(2+\sqrt{3}) - 2.90431\right| < 10^{-5}$. -/
theorem equilateral_perim12_bound_approx :
    |12 / (Real.pi * Real.sqrt 3) * Real.log (2 + Real.sqrt 3) - 2.90431| < 1e-5 := by
  obtain ⟨hs3_lo, hs3_hi⟩ := sqrt3_mem
  have hlog : Real.log (2 + Real.sqrt 3) ∈ Icc (329239 / 250000 : ℝ) (1316959 / 1000000) := by
    rw [← div_one (2 + Real.sqrt 3)]
    exact log_ratio_mem_Icc (2 + 1732050807 / 10 ^ 9) (2 + 1732050808 / 10 ^ 9) 1 1
      (by linarith) (by linarith) le_rfl le_rfl zero_lt_one (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  obtain ⟨hp_lo, hp_hi⟩ := pi_mem_Icc
  have hpi_pos : 0 < Real.pi := by linarith
  have hs3_pos : 0 < Real.sqrt 3 := by linarith
  have hlow : 12 * (329239 / 250000 : ℝ) / ((3141593 / 1000000) * (1732050808 / 10 ^ 9)) ≤
      12 / (Real.pi * Real.sqrt 3) * Real.log (2 + Real.sqrt 3) := by
    rw [div_mul_eq_mul_div (12 : ℝ), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hlog.1]
  have hhigh : 12 / (Real.pi * Real.sqrt 3) * Real.log (2 + Real.sqrt 3) ≤
      12 * (1316959 / 1000000 : ℝ) / ((3141592 / 1000000) * (1732050807 / 10 ^ 9)) := by
    rw [div_mul_eq_mul_div (12 : ℝ), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hlog.2]
  rw [abs_sub_lt_iff]
  exact ⟨by linarith, by linarith⟩

/-- Five-decimal-place numerical approximation $M_T(I) \approx 2.63781$ on any
$3\text{--}4\text{--}5$ triangle. -/
theorem avgChordLen_incenterPt_345_approx {T : PlaneTriangle}
    (ha : sideA T = 3) (hb : sideB T = 4) (hc : sideC T = 5) :
    |avgChordLen T (incenterPt T) - 2.63781| < 1e-5 := by
  obtain ⟨hs2_lo, hs2_hi⟩ := sqrt2_mem; obtain ⟨hs5_lo, hs5_hi⟩ := sqrt5_mem
  obtain ⟨hs10_lo, hs10_hi⟩ := sqrt10_mem
  have h1 : Real.log (1 + Real.sqrt 2) ∈ Icc (220343 / 250000 : ℝ) (7051 / 8000) := by
    rw [← div_one (1 + Real.sqrt 2)]
    exact log_ratio_mem_Icc (1 + 1414213562 / 10 ^ 9) (1 + 1414213563 / 10 ^ 9) 1 1
      (by linarith) (by linarith) le_rfl le_rfl zero_lt_one (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have h2 : Real.log (2 + Real.sqrt 5) ∈ Icc (721817 / 500000 : ℝ) (1443637 / 1000000) := by
    rw [← div_one (2 + Real.sqrt 5)]
    exact log_ratio_mem_Icc (2 + 2236067977 / 10 ^ 9) (2 + 2236067978 / 10 ^ 9) 1 1
      (by linarith) (by linarith) le_rfl le_rfl zero_lt_one (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have h3 : Real.log (3 + Real.sqrt 10) ∈ Icc (363689 / 200000 : ℝ) (113653 / 62500) := by
    rw [← div_one (3 + Real.sqrt 10)]
    exact log_ratio_mem_Icc (3 + 3162277660 / 10 ^ 9) (3 + 3162277661 / 10 ^ 9) 1 1
      (by linarith) (by linarith) le_rfl le_rfl zero_lt_one (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  rw [avgChordLen_incenterPt_345_arsinh ha hb hc, Real.arsinh, Real.arsinh, Real.arsinh]
  have hdiv (x : ℝ) : (2 / Real.pi) * x = (2 * x) / Real.pi := by ring
  rw [hdiv]; norm_num
  exact abs_sub_lt_of_quot_bounds
    (2 * (363689 / 200000 + 721817 / 500000 + 220343 / 250000))
    (2 * (113653 / 62500 + 1443637 / 1000000 + 7051 / 8000))
    ⟨by linarith [h1.1, h2.1, h3.1], by linarith [h1.2, h2.2, h3.2]⟩
    (by norm_num) (by norm_num) (by norm_num)

/-- Five-decimal-place numerical approximation $M_T(G) \approx 2.63841$ on any
$3\text{--}4\text{--}5$ triangle. -/
theorem avgChordLen_centroidPt_345_approx {T : PlaneTriangle}
    (ha : sideA T = 3) (hb : sideB T = 4) (hc : sideC T = 5) :
    |avgChordLen T (centroidPt T) - 2.63841| < 1e-5 := by
  obtain ⟨hs13_lo, hs13_hi⟩ := sqrt13_mem; obtain ⟨hs73_lo, hs73_hi⟩ := sqrt73_mem
  set l13 : ℝ := 3605551275 / 10 ^ 9; set u13 : ℝ := 3605551276 / 10 ^ 9
  set l73 : ℝ := 8544003745 / 10 ^ 9; set u73 : ℝ := 8544003746 / 10 ^ 9
  have hA : Real.log ((Real.sqrt 13 + 7) / (Real.sqrt 13 - 2)) ∈
      Icc (1887909 / 1000000 : ℝ) (235989 / 125000) :=
    log_ratio_mem_Icc (l13 + 7) (u13 + 7) (l13 - 2) (u13 - 2)
      (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have hB : Real.log ((Real.sqrt 73 + 17) / (Real.sqrt 73 - 7)) ∈
      Icc (1403011 / 500000 : ℝ) (112241 / 40000) :=
    log_ratio_mem_Icc (l73 + 17) (u73 + 17) (l73 - 7) (u73 - 7)
      (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have hC : Real.log ((Real.sqrt 73 + 2 * Real.sqrt 13 + 15) /
      (Real.sqrt 73 + 2 * Real.sqrt 13 - 15)) ∈
      Icc (3706951 / 1000000 : ℝ) (1853477 / 500000) :=
    log_ratio_mem_Icc (l73 + 2 * l13 + 15) (u73 + 2 * u13 + 15)
      (l73 + 2 * l13 - 15) (u73 + 2 * u13 - 15)
      (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have hdiv (x : ℝ) : (3 * Real.pi)⁻¹ * x = (3⁻¹ * x) / Real.pi := by rw [mul_inv]; ring
  rw [avgChordLen_centroidPt_345 ha hb hc, hdiv]
  exact abs_sub_lt_of_quot_bounds
    (3⁻¹ * (4 * (1887909 / 1000000) + 3 * (1403011 / 500000) + (12 / 5) * (3706951 / 1000000)))
    (3⁻¹ * (4 * (235989 / 125000) + 3 * (112241 / 40000) + (12 / 5) * (1853477 / 500000)))
    ⟨by linarith [hA.1, hB.1, hC.1], by linarith [hA.2, hB.2, hC.2]⟩
    (by norm_num) (by norm_num) (by norm_num)

/-- Five-decimal-place numerical approximation $M_T(K) \approx 2.57012$ on any
$3\text{--}4\text{--}5$ triangle. -/
theorem avgChordLen_symmedianPt_345_approx {T : PlaneTriangle}
    (ha : sideA T = 3) (hb : sideB T = 4) (hc : sideC T = 5) :
    |avgChordLen T (symmedianPt T) - 2.57012| < 1e-5 := by
  obtain ⟨hs13_lo, hs13_hi⟩ := sqrt13_mem; obtain ⟨hs73_lo, hs73_hi⟩ := sqrt73_mem
  set l13 : ℝ := 3605551275 / 10 ^ 9; set u13 : ℝ := 3605551276 / 10 ^ 9
  set l73 : ℝ := 8544003745 / 10 ^ 9; set u73 : ℝ := 8544003746 / 10 ^ 9
  have hA : Real.log ((7 + Real.sqrt 13) / (Real.sqrt 13 - 3)) ∈
      Icc (178937 / 62500 : ℝ) (572599 / 200000) :=
    log_ratio_mem_Icc (7 + l13) (7 + u13) (l13 - 3) (u13 - 3)
      (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have hB : Real.log ((13 + Real.sqrt 73) / (Real.sqrt 73 - 7)) ∈
      Icc (2635717 / 1000000 : ℝ) (65893 / 25000) :=
    log_ratio_mem_Icc (13 + l73) (13 + u73) (l73 - 7) (u73 - 7)
      (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have hC : Real.log ((50 + 4 * Real.sqrt 73 + 6 * Real.sqrt 13) /
      (4 * Real.sqrt 73 + 6 * Real.sqrt 13 - 50)) ∈
      Icc (2902173 / 1000000 : ℝ) (90693 / 31250) :=
    log_ratio_mem_Icc (50 + 4 * l73 + 6 * l13) (50 + 4 * u73 + 6 * u13)
      (4 * l73 + 6 * l13 - 50) (4 * u73 + 6 * u13 - 50)
      (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have hdiv (x : ℝ) : (6 / (25 * Real.pi)) * x = (6 / 25 * x) / Real.pi := by ring
  rw [avgChordLen_symmedianPt_345 ha hb hc, hdiv]
  exact abs_sub_lt_of_quot_bounds
    (6 / 25 * (3 * (178937 / 62500) + 4 * (2635717 / 1000000) + 5 * (2902173 / 1000000)))
    (6 / 25 * (3 * (572599 / 200000) + 4 * (65893 / 25000) + 5 * (90693 / 31250)))
    ⟨by linarith [hA.1, hB.1, hC.1], by linarith [hA.2, hB.2, hC.2]⟩
    (by norm_num) (by norm_num) (by norm_num)

/-- Five-decimal-place numerical approximation $M_T(M) \approx 2.55819$ on any
$3\text{--}4\text{--}5$ triangle. -/
theorem avgChordLen_mittenpunktPt_345_approx {T : PlaneTriangle}
    (ha : sideA T = 3) (hb : sideB T = 4) (hc : sideC T = 5) :
    |avgChordLen T (mittenpunktPt T) - 2.55819| < 1e-5 := by
  obtain ⟨hs468_lo, hs468_hi⟩ := sqrt468_mem; obtain ⟨hs765_lo, hs765_hi⟩ := sqrt765_mem
  obtain ⟨hs820_lo, hs820_hi⟩ := sqrt820_mem
  set l468 : ℝ := 21633307652 / 10 ^ 9; set u468 : ℝ := 21633307653 / 10 ^ 9
  set l765 : ℝ := 27658633371 / 10 ^ 9; set u765 : ℝ := 27658633372 / 10 ^ 9
  set l820 : ℝ := 28635642126 / 10 ^ 9; set u820 : ℝ := 28635642127 / 10 ^ 9
  have hA : Real.log ((Real.sqrt 765 + Real.sqrt 468 + 33) /
      (Real.sqrt 765 + Real.sqrt 468 - 33)) ∈
      Icc (1619601 / 1000000 : ℝ) (404901 / 250000) :=
    log_ratio_mem_Icc (l765 + l468 + 33) (u765 + u468 + 33)
      (l765 + l468 - 33) (u765 + u468 - 33)
      (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have hB : Real.log ((Real.sqrt 468 + Real.sqrt 820 + 44) /
      (Real.sqrt 468 + Real.sqrt 820 - 44)) ∈
      Icc (1355271 / 500000 : ℝ) (542109 / 200000) :=
    log_ratio_mem_Icc (l468 + l820 + 44) (u468 + u820 + 44)
      (l468 + l820 - 44) (u468 + u820 - 44)
      (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have hC : Real.log ((Real.sqrt 820 + Real.sqrt 765 + 55) /
      (Real.sqrt 820 + Real.sqrt 765 - 55)) ∈
      Icc (178169 / 40000 : ℝ) (1113557 / 250000) :=
    log_ratio_mem_Icc (l820 + l765 + 55) (u820 + u765 + 55)
      (l820 + l765 - 55) (u820 + u765 - 55)
      (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have hdiv (x : ℝ) : (6 / (11 * Real.pi)) * x = (6 / 11 * x) / Real.pi := by ring
  rw [avgChordLen_mittenpunktPt_345 ha hb hc, hdiv]
  exact abs_sub_lt_of_quot_bounds
    (6 / 11 * (3 * (1619601 / 1000000) + 2 * (1355271 / 500000) + 178169 / 40000))
    (6 / 11 * (3 * (404901 / 250000) + 2 * (542109 / 200000) + 1113557 / 250000))
    ⟨by linarith [hA.1, hB.1, hC.1], by linarith [hA.2, hB.2, hC.2]⟩
    (by norm_num) (by norm_num) (by norm_num)

/-- Five-decimal-place numerical approximation $M_T(G_e) \approx 2.55035$ on any
$3\text{--}4\text{--}5$ triangle. -/
theorem avgChordLen_gergonnePt_345_approx {T : PlaneTriangle}
    (ha : sideA T = 3) (hb : sideB T = 4) (hc : sideC T = 5) :
    |avgChordLen T (gergonnePt T) - 2.55035| < 1e-5 := by
  obtain ⟨hs145_lo, hs145_hi⟩ := sqrt145_mem; obtain ⟨hs640_lo, hs640_hi⟩ := sqrt640_mem
  obtain ⟨hs1377_lo, hs1377_hi⟩ := sqrt1377_mem
  set l145 : ℝ := 12041594578 / 10 ^ 9; set u145 : ℝ := 12041594579 / 10 ^ 9
  set l640 : ℝ := 25298221281 / 10 ^ 9; set u640 : ℝ := 25298221282 / 10 ^ 9
  set l1377 : ℝ := 37107950630 / 10 ^ 9; set u1377 : ℝ := 37107950631 / 10 ^ 9
  have hA : Real.log ((Real.sqrt 640 + Real.sqrt 145 + 33) /
      (Real.sqrt 640 + Real.sqrt 145 - 33)) ∈
      Icc (557101 / 200000 : ℝ) (696377 / 250000) :=
    log_ratio_mem_Icc (l640 + l145 + 33) (u640 + u145 + 33)
      (l640 + l145 - 33) (u640 + u145 - 33)
      (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have hB : Real.log ((Real.sqrt 145 + Real.sqrt 1377 + 44) /
      (Real.sqrt 145 + Real.sqrt 1377 - 44)) ∈
      Icc (45239 / 15625 : ℝ) (2895299 / 1000000) :=
    log_ratio_mem_Icc (l145 + l1377 + 44) (u145 + u1377 + 44)
      (l145 + l1377 - 44) (u145 + u1377 - 44)
      (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have hC : Real.log ((Real.sqrt 1377 + Real.sqrt 640 + 55) /
      (Real.sqrt 1377 + Real.sqrt 640 - 55)) ∈
      Icc (690831 / 250000 : ℝ) (2763327 / 1000000) :=
    log_ratio_mem_Icc (l1377 + l640 + 55) (u1377 + u640 + 55)
      (l1377 + l640 - 55) (u1377 + u640 - 55)
      (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  rw [avgChordLen_gergonnePt_345 ha hb hc, inv_mul_eq_div]
  exact abs_sub_lt_of_quot_bounds
    ((8 / 11) * (557101 / 200000) + (9 / 11) * (45239 / 15625) + (72 / 55) * (690831 / 250000))
    ((8 / 11) * (696377 / 250000) + (9 / 11) * (2895299 / 1000000) +
      (72 / 55) * (2763327 / 1000000))
    ⟨by linarith [hA.1, hB.1, hC.1], by linarith [hA.2, hB.2, hC.2]⟩
    (by norm_num) (by norm_num) (by norm_num)

/-- Five-decimal-place numerical approximation $M_T(N) \approx 2.42950$ on any
$3\text{--}4\text{--}5$ triangle. -/
theorem avgChordLen_nagelPt_345_approx {T : PlaneTriangle}
    (ha : sideA T = 3) (hb : sideB T = 4) (hc : sideC T = 5) :
    |avgChordLen T (nagelPt T) - 2.42950| < 1e-5 := by
  obtain ⟨hs2_lo, hs2_hi⟩ := sqrt2_mem; obtain ⟨hs5_lo, hs5_hi⟩ := sqrt5_mem
  set l2 : ℝ := 1414213562 / 10 ^ 9; set u2 : ℝ := 1414213563 / 10 ^ 9
  set l5 : ℝ := 2236067977 / 10 ^ 9; set u5 : ℝ := 2236067978 / 10 ^ 9
  have hA : Real.log ((2 * Real.sqrt 2 + Real.sqrt 5 + 3) /
      (2 * Real.sqrt 2 + Real.sqrt 5 - 3)) ∈
      Icc (170323 / 125000 : ℝ) (1362587 / 1000000) :=
    log_ratio_mem_Icc (2 * l2 + l5 + 3) (2 * u2 + u5 + 3)
      (2 * l2 + l5 - 3) (2 * u2 + u5 - 3)
      (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have hB : Real.log ((2 * Real.sqrt 5 + 4) / (2 * Real.sqrt 5 - 4)) ∈
      Icc (2887269 / 1000000 : ℝ) (360909 / 125000) :=
    log_ratio_mem_Icc (2 * l5 + 4) (2 * u5 + 4) (2 * l5 - 4) (2 * u5 - 4)
      (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have hC : Real.log ((Real.sqrt 5 + 2 * Real.sqrt 2 + 5) /
      (Real.sqrt 5 + 2 * Real.sqrt 2 - 5)) ∈
      Icc (2525089 / 500000 : ℝ) (5050181 / 1000000) :=
    log_ratio_mem_Icc (l5 + 2 * l2 + 5) (u5 + 2 * u2 + 5)
      (l5 + 2 * l2 - 5) (u5 + 2 * u2 - 5)
      (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  rw [avgChordLen_nagelPt_345 ha hb hc, inv_mul_eq_div]
  exact abs_sub_lt_of_quot_bounds
    (2 * (170323 / 125000) + 2887269 / 1000000 + (2 / 5) * (2525089 / 500000))
    (2 * (1362587 / 1000000) + 360909 / 125000 + (2 / 5) * (5050181 / 1000000))
    ⟨by linarith [hA.1, hB.1, hC.1], by linarith [hA.2, hB.2, hC.2]⟩
    (by norm_num) (by norm_num) (by norm_num)

/-- Strict ordering of the average chord lengths through the six classical centers of any
$3\text{--}4\text{--}5$ triangle:
$M_T(G) > M_T(I) > M_T(K) > M_T(M) > M_T(G_e) > M_T(N)$. -/
theorem avgChordLen_345_strict_order {T : PlaneTriangle}
    (ha : sideA T = 3) (hb : sideB T = 4) (hc : sideC T = 5) :
    avgChordLen T (centroidPt T) > avgChordLen T (incenterPt T) ∧
    avgChordLen T (incenterPt T) > avgChordLen T (symmedianPt T) ∧
    avgChordLen T (symmedianPt T) > avgChordLen T (mittenpunktPt T) ∧
    avgChordLen T (mittenpunktPt T) > avgChordLen T (gergonnePt T) ∧
    avgChordLen T (gergonnePt T) > avgChordLen T (nagelPt T) := by
  have hG := abs_sub_lt_iff.mp (avgChordLen_centroidPt_345_approx ha hb hc)
  have hI := abs_sub_lt_iff.mp (avgChordLen_incenterPt_345_approx ha hb hc)
  have hK := abs_sub_lt_iff.mp (avgChordLen_symmedianPt_345_approx ha hb hc)
  have hM := abs_sub_lt_iff.mp (avgChordLen_mittenpunktPt_345_approx ha hb hc)
  have hGe := abs_sub_lt_iff.mp (avgChordLen_gergonnePt_345_approx ha hb hc)
  have hN := abs_sub_lt_iff.mp (avgChordLen_nagelPt_345_approx ha hb hc)
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

end Triangle345

end Papers.arxiv_2609_11370
