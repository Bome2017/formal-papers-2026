module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Alexa, "The Discrete Harmonic Center
   of a Quadrilateral", arXiv:2609.00917, https://arxiv.org/abs/2609.00917. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.RadicalAxis
public import Mathlib.Geometry.Euclidean.Circumcenter
public import Papers.arxiv_2609_00917.MobiusInvolution

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Special Cases: Tangential and Cyclic Quadrilaterals

Formalization of Section 8 of Marc Alexa's *"The Discrete Harmonic Center of a Quadrilateral"*
(`arXiv:2609.00917`):

* **Tangential quadrilaterals (Proposition 8)**: unit edge directions `unitEdgeDir`, incircle
  predicate `IsTangential`, signed-distance corner inversion identity, proof that the incenter
  lies in `kernel Q` and minimizes `optEnergy Q · f` on `kernel Q` (uniquely for non-affine
  `f`), and rational non-parallelogram witness `tangentialTrapezoid`.
* **Cyclic quadrilaterals (Lemma 7, Proposition 9, Remarks)**: orthogonal spheres
  `IsOrthogonalSpheres`, fixed-point characterization on orthogonal hyperbolic diagonals, radical
  axis collinearity of `(Γ.center, P, z*, z̃*)`, power-of-a-point closed-form radii
  `(R/d)(R ± √(R^2 - d^2))`, rational witness `cyclicRationalQuad`, triangulation-independent
  `circumcenterOfMass`, and non-collinearity counterexample on non-cyclic `tangentialTrapezoid`.

## Source correspondence

* `rippa_insertion.tex` (Section 8): Proposition 8 (`IsTangential`, `IsTangential.optEnergy_min`),
  Lemma 7 (`collinear_of_orthogonal_hyperbolic_diagonals`), Proposition 9
  (`dist_center_fixedPoints_eq`), Remark on `circumcenterOfMass`
  (`not_collinear_circumcenterOfMass_tangentialTrapezoid`).

## Implementation notes

In Eq. (742) of `rippa_insertion.tex`, the signed distance of the edge through `z_k` to the
incenter `0` is written `r = Im(z_k \bar u_k)` alongside positive area `A_k > 0`; for a
counterclockwise quadrilateral `A_k = (1/2) |e_k| Im(\bar s_k u_k) > 0`, so `Im(z_k \bar u_k)` is
`-r_inradius < 0` while `Im(\bar z_k u_k) = r_inradius > 0`.

## Formalization Notes

None.
-/

@[expose] public section

open Complex EuclideanGeometry Matrix
open scoped ComplexConjugate EuclideanGeometry MatrixGroups OnePoint RealInnerProductSpace

namespace Papers.arxiv_2609_00917

private lemma complexToPlane_dist (z w : ℂ) :
    dist (complexToPlane z) (complexToPlane w) = dist z w := by
  rw [Complex.dist_eq, EuclideanSpace.dist_eq]
  have h0 : (complexToPlane z 0 - complexToPlane w 0) = (z - w).re := by simp
  have h1 : (complexToPlane z 1 - complexToPlane w 1) = (z - w).im := by simp
  rw [Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, h0, h1, Complex.norm_eq_sqrt_sq_add_sq]
  simp [sq_abs]

private lemma complexToPlane_injective : Function.Injective complexToPlane := by
  intro z w h
  have := complexToPlane_dist z w
  rw [h, dist_self, eq_comm, dist_eq_zero] at this
  exact this

private lemma complexToPlane_affineSpan_pair {a b w : ℂ} :
    complexToPlane w ∈ line[ℝ, complexToPlane a, complexToPlane b] ↔ w ∈ line[ℝ, a, b] := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq, mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, complexToPlane_injective ?_⟩
    rw [← ht]
    ext i
    fin_cases i <;> simp [AffineMap.lineMap_apply_module, Complex.real_smul]
  · rintro ⟨t, rfl⟩
    refine ⟨t, ?_⟩
    ext i
    fin_cases i <;> simp [AffineMap.lineMap_apply_module, Complex.real_smul]

private lemma complex_norm_sq_eq (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma complex_norm_sub_sq (z w : ℂ) :
    ‖z - w‖ ^ 2 = ‖z‖ ^ 2 - 2 * (star w * z).re + ‖w‖ ^ 2 := by
  have hre : (star w * z).re = (star z * w).re := by
    rw [← Complex.conj_re (star w * z), ← Complex.star_def, star_mul, star_star, mul_comm]
  have hexp : (star (z - w) * (z - w)).re =
      (star z * z).re - (star z * w).re - (star w * z).re + (star w * w).re := by
    rw [star_sub, sub_mul, mul_sub, mul_sub, Complex.sub_re, Complex.sub_re, Complex.sub_re]
    ring
  rw [← complex_norm_sq_eq (z - w), ← complex_norm_sq_eq z, ← complex_norm_sq_eq w, hexp, hre]
  ring

private lemma complex_star_mul_eq_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, normSq_eq_norm_sq, Complex.ofReal_pow]

/-! ### Section 8.1: Tangential Quadrilaterals -/

section Tangential

/-- Unit directed edge vector `u_k = e_k / |e_k|` of a quadrilateral `Q`. -/
noncomputable def unitEdgeDir (Q : Polygon ℂ 4) (k : Fin 4) : ℂ :=
  edgeVec Q k / (‖edgeVec Q k‖ : ℂ)

theorem unitEdgeDir_def (Q : Polygon ℂ 4) (k : Fin 4) :
    unitEdgeDir Q k = edgeVec Q k / (‖edgeVec Q k‖ : ℂ) := rfl

/-- If `edgeVec Q k ≠ 0`, `unitEdgeDir Q k` has unit norm. -/
theorem norm_unitEdgeDir {Q : Polygon ℂ 4} {k : Fin 4} (he : edgeVec Q k ≠ 0) :
    ‖unitEdgeDir Q k‖ = 1 := by
  rw [unitEdgeDir_def, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr he)]

/-- If `edgeVec Q k ≠ 0`, `unitEdgeDir Q k * star (unitEdgeDir Q k) = 1`. -/
theorem unitEdgeDir_mul_star {Q : Polygon ℂ 4} {k : Fin 4} (he : edgeVec Q k ≠ 0) :
    unitEdgeDir Q k * star (unitEdgeDir Q k) = 1 := by
  rw [complex_star_mul_eq_norm_sq, norm_unitEdgeDir he, one_pow, Complex.ofReal_one]

/-- Algebraic corner inversion formula under the signed-distance convention `Im((Q k - c) *
star (u k)) = r'`, matching `z_k = 2 i r' / (star u_k + star u_{k-1})` whenever consecutive edges
are neither equal nor opposite. -/
theorem tangential_corner_eq_of_signedDist {Q : Polygon ℂ 4} {c : ℂ} {r' : ℝ} {k : Fin 4}
    (he0 : edgeVec Q k ≠ 0) (he1 : edgeVec Q (k - 1) ≠ 0)
    (h1 : ((Q k - c) * star (unitEdgeDir Q k)).im = r')
    (h2 : ((Q k - c) * star (unitEdgeDir Q (k - 1))).im = r')
    (hne : unitEdgeDir Q k ≠ unitEdgeDir Q (k - 1))
    (hsum : unitEdgeDir Q k + unitEdgeDir Q (k - 1) ≠ 0) :
    Q k - c = (2 * Complex.I * (r' : ℂ)) /
      (star (unitEdgeDir Q k) + star (unitEdgeDir Q (k - 1))) := by
  set z := Q k - c; set u := unitEdgeDir Q k; set v := unitEdgeDir Q (k - 1)
  have hu : u * star u = 1 := unitEdgeDir_mul_star he0
  have hv : v * star v = 1 := unitEdgeDir_mul_star he1
  have him_eq : ∀ w : ℂ, 2 * Complex.I * (w.im : ℂ) = w - star w := fun w ↦ by
    apply Complex.ext <;> simp; ring
  have heq1 : 2 * Complex.I * (r' : ℂ) = z * star u - star z * u := by
    rw [← h1, him_eq]; simp only [star_mul, star_star]; ring
  have heq2 : 2 * Complex.I * (r' : ℂ) = z * star v - star z * v := by
    rw [← h2, him_eq]; simp only [star_mul, star_star]; ring
  have hmul1 : 2 * Complex.I * (r' : ℂ) * star u = z * (star u) ^ 2 - star z := by
    calc 2 * Complex.I * (r' : ℂ) * star u = (z * star u - star z * u) * star u := by rw [heq1]
      _ = z * (star u) ^ 2 - star z * (u * star u) := by ring
      _ = z * (star u) ^ 2 - star z := by rw [hu, mul_one]
  have hmul2 : 2 * Complex.I * (r' : ℂ) * star v = z * (star v) ^ 2 - star z := by
    calc 2 * Complex.I * (r' : ℂ) * star v = (z * star v - star z * v) * star v := by rw [heq2]
      _ = z * (star v) ^ 2 - star z * (v * star v) := by ring
      _ = z * (star v) ^ 2 - star z := by rw [hv, mul_one]
  have hdiff_ne : star u - star v ≠ 0 :=
    fun h0 ↦ hne (star_injective (sub_eq_zero.mp h0))
  have hsum_ne : star u + star v ≠ 0 := fun h0 ↦ hsum (by
    have := congrArg star h0; simpa [star_add] using this)
  have hcancel : 2 * Complex.I * (r' : ℂ) = z * (star u + star v) :=
    mul_right_cancel₀ hdiff_ne (by linear_combination hmul1 - hmul2)
  exact (eq_div_iff hsum_ne).mpr hcancel.symm

/-- A counterclockwise quadrilateral `Q : Polygon ℂ 4` is **tangential** with incenter `c` and
positive inradius `r > 0` if all edges are nonzero and every corner satisfies the unit-normal
incircle signed-distance equations `Im(star (Q k - c) * u_k) = r` and
`Im(star (Q k - c) * u_{k-1}) = r`. -/
structure IsTangential (Q : Polygon ℂ 4) (c : ℂ) (r : ℝ) : Prop where
  radius_pos : 0 < r
  edgeVec_ne_zero : ∀ k : Fin 4, edgeVec Q k ≠ 0
  signedDist_curr : ∀ k : Fin 4, (star (Q k - c) * unitEdgeDir Q k).im = r
  signedDist_prev : ∀ k : Fin 4, (star (Q k - c) * unitEdgeDir Q (k - 1)).im = r

theorem isTangential_iff {Q : Polygon ℂ 4} {c : ℂ} {r : ℝ} :
    IsTangential Q c r ↔
      0 < r ∧ (∀ k : Fin 4, edgeVec Q k ≠ 0) ∧
        (∀ k : Fin 4, (star (Q k - c) * unitEdgeDir Q k).im = r) ∧
        (∀ k : Fin 4, (star (Q k - c) * unitEdgeDir Q (k - 1)).im = r) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- For any counterclockwise tangential quadrilateral, `2 * A_k(c) = ‖e_k‖ * r > 0`. -/
theorem IsTangential.two_mul_triSignedArea {Q : Polygon ℂ 4} {c : ℂ} {r : ℝ}
    (hT : IsTangential Q c r) (k : Fin 4) :
    2 * triSignedArea Q c k = ‖edgeVec Q k‖ * r := by
  have he := hT.edgeVec_ne_zero k
  have hnorm : (‖edgeVec Q k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr he)
  have hedge : edgeVec Q k = (‖edgeVec Q k‖ : ℂ) * unitEdgeDir Q k := by
    rw [unitEdgeDir_def, mul_div_cancel₀ _ hnorm]
  rw [triSignedArea_def, spokeVec_def, spokeVec_def,
    show Q (k + 1) - c = (Q k - c) + edgeVec Q k by rw [edgeVec_def]; ring]
  have him0 : (star (Q k - c) * (Q k - c)).im = 0 := by
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_im]
  rw [mul_add, Complex.add_im, him0, zero_add]
  nth_rw 1 [hedge]
  rw [show star (Q k - c) * ((‖edgeVec Q k‖ : ℂ) * unitEdgeDir Q k) =
      (‖edgeVec Q k‖ : ℂ) * (star (Q k - c) * unitEdgeDir Q k) by ring,
    Complex.im_ofReal_mul, hT.signedDist_curr k]
  ring

/-- The incenter of a tangential quadrilateral lies in `kernel Q`. -/
theorem IsTangential.mem_kernel {Q : Polygon ℂ 4} {c : ℂ} {r : ℝ} (hT : IsTangential Q c r) :
    c ∈ kernel Q := by
  rw [mem_kernel_iff]
  intro k
  have h2 := hT.two_mul_triSignedArea k
  have hpos : 0 < ‖edgeVec Q k‖ * r :=
    mul_pos (norm_pos_iff.mpr (hT.edgeVec_ne_zero k)) hT.radius_pos
  linarith

/-- Consecutive unit edge vectors of a tangential quadrilateral are never opposite. -/
theorem IsTangential.unitEdgeDir_add_prev_ne_zero {Q : Polygon ℂ 4} {c : ℂ} {r : ℝ}
    (hT : IsTangential Q c r) (k : Fin 4) :
    unitEdgeDir Q k + unitEdgeDir Q (k - 1) ≠ 0 := by
  intro h0
  have hprev : unitEdgeDir Q (k - 1) = -unitEdgeDir Q k := eq_neg_of_add_eq_zero_right h0
  have hc1 := hT.signedDist_curr k; have hc2 := hT.signedDist_prev k
  rw [hprev, mul_neg, Complex.neg_im, hc1] at hc2
  linarith [hT.radius_pos]

/-- Strict positive convexity implies consecutive unit edge directions are distinct. -/
theorem IsTangential.unitEdgeDir_ne_prev_of_isStrictlyPosConvex {Q : Polygon ℂ 4} {c : ℂ} {r : ℝ}
    (hT : IsTangential Q c r)
    (hConv : (Q.map complexToPlane).IsStrictlyPosConvex stdPlaneOrientation) (k : Fin 4) :
    unitEdgeDir Q k ≠ unitEdgeDir Q (k - 1) := by
  intro heq
  have hpos := hConv.areaForm_edgeVec_pos (k - 1)
  have hrot : finRotate 4 (k - 1) = k := by fin_cases k <;> rfl
  rw [hrot] at hpos
  have harea : stdPlaneOrientation.areaForm ((Q.map complexToPlane).edgeVec (k - 1))
      ((Q.map complexToPlane).edgeVec k) =
      (star (edgeVec Q (k - 1)) * edgeVec Q k).im := by
    simp only [Polygon.edgeVec_def, Polygon.map_apply, stdPlaneOrientation_areaForm_apply,
      vsub_eq_sub, PiLp.sub_apply, complexToPlane_apply, Fin.isValue]
    have hrot' : finRotate 4 k = k + 1 := by fin_cases k <;> rfl
    have hsub : k - 1 + 1 = k := sub_add_cancel k 1
    rw [hrot, hrot', edgeVec_def, edgeVec_def, hsub, Complex.star_def, Complex.mul_im,
      Complex.conj_re, Complex.conj_im]
    simp only [Complex.sub_re, Complex.sub_im, show ((1 : Fin 2) = 0) ↔ False by decide,
      ite_true, ite_false]
    ring
  rw [harea] at hpos
  have hedge1 : edgeVec Q (k - 1) = (‖edgeVec Q (k - 1)‖ : ℂ) * unitEdgeDir Q (k - 1) := by
    rw [unitEdgeDir_def, mul_div_cancel₀ _
      (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hT.edgeVec_ne_zero (k - 1))))]
  have hedge2 : edgeVec Q k = (‖edgeVec Q k‖ : ℂ) * unitEdgeDir Q k := by
    rw [unitEdgeDir_def, mul_div_cancel₀ _
      (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hT.edgeVec_ne_zero k)))]
  have him : (star (edgeVec Q (k - 1)) * edgeVec Q k).im = 0 := by
    rw [hedge1, hedge2, heq, star_mul, Complex.star_def, Complex.conj_ofReal]
    rw [show (starRingEnd ℂ (unitEdgeDir Q (k - 1)) * (‖edgeVec Q (k - 1)‖ : ℂ)) *
        ((‖edgeVec Q k‖ : ℂ) * unitEdgeDir Q (k - 1)) =
      ((‖edgeVec Q (k - 1)‖ * ‖edgeVec Q k‖ : ℝ) : ℂ) *
        (starRingEnd ℂ (unitEdgeDir Q (k - 1)) * unitEdgeDir Q (k - 1)) by push_cast; ring]
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.im_ofReal_mul, Complex.ofReal_im, mul_zero]
  linarith

/-- Explicit corner vector identity `Q k - c = -(2 i r) / (star u_k + star u_{k-1})`. -/
theorem IsTangential.corner_eq {Q : Polygon ℂ 4} {c : ℂ} {r : ℝ} (hT : IsTangential Q c r)
    {k : Fin 4} (hne : unitEdgeDir Q k ≠ unitEdgeDir Q (k - 1)) :
    Q k - c = -(2 * Complex.I * (r : ℂ)) /
      (star (unitEdgeDir Q k) + star (unitEdgeDir Q (k - 1))) := by
  have hneg : ∀ j : Fin 4, ((Q k - c) * star (unitEdgeDir Q j)).im =
      -(star (Q k - c) * unitEdgeDir Q j).im := fun j ↦ by
    have hconj : star ((Q k - c) * star (unitEdgeDir Q j)) =
        star (Q k - c) * unitEdgeDir Q j := by rw [star_mul, star_star, mul_comm]
    rw [← hconj, Complex.star_def, Complex.conj_im, neg_neg]
  have hres := tangential_corner_eq_of_signedDist (hT.edgeVec_ne_zero k)
    (hT.edgeVec_ne_zero (k - 1)) (by rw [hneg k, hT.signedDist_curr k])
    (by rw [hneg (k - 1), hT.signedDist_prev k]) hne (hT.unitEdgeDir_add_prev_ne_zero k)
  simpa [Complex.ofReal_neg, mul_neg, neg_div] using hres

/-- Alternating reciprocal sum `R(z) = ∑_k (-1)^k / (z_k - z)` vanishes iff `z` satisfies the
fixed-point quadratic of `involutionMatrix Q`. -/
theorem alternating_recip_eq_zero_iff_involution_quad {Q : Polygon ℂ 4} {z : ℂ}
    (hne : ∀ k : Fin 4, Q k - z ≠ 0) :
    (∑ k : Fin 4, ((-1 : ℂ) ^ (k : ℕ)) / (Q k - z) = 0) ↔
      ((Q 1 - Q 2) + (Q 3 - Q 0)) * z ^ 2 -
        2 * (Q 1 * (Q 3 - Q 0) + Q 0 * (Q 1 - Q 2)) * z +
        (Q 1 * Q 2 * (Q 3 - Q 0) + Q 0 * Q 3 * (Q 1 - Q 2)) = 0 := by
  have hsum : ∑ k : Fin 4, ((-1 : ℂ) ^ (k : ℕ)) / (Q k - z) =
      ((Q 0 - z)⁻¹ - (Q 1 - z)⁻¹) + ((Q 2 - z)⁻¹ - (Q 3 - z)⁻¹) := by
    rw [Fin.sum_univ_four]
    simp only [Fin.val_zero, Fin.val_one, show (2 : Fin 4).val = 2 by rfl,
      show (3 : Fin 4).val = 3 by rfl]
    norm_num [one_div]; ring
  have hprod : (Q 0 - z) * (Q 1 - z) * (Q 2 - z) * (Q 3 - z) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (hne 0) (hne 1)) (hne 2)) (hne 3)
  have hid : (((Q 0 - z)⁻¹ - (Q 1 - z)⁻¹) + ((Q 2 - z)⁻¹ - (Q 3 - z)⁻¹)) *
      ((Q 0 - z) * (Q 1 - z) * (Q 2 - z) * (Q 3 - z)) =
      ((Q 1 - Q 2) + (Q 3 - Q 0)) * z ^ 2 -
        2 * (Q 1 * (Q 3 - Q 0) + Q 0 * (Q 1 - Q 2)) * z +
        (Q 1 * Q 2 * (Q 3 - Q 0) + Q 0 * Q 3 * (Q 1 - Q 2)) := by
    field_simp [hne 0, hne 1, hne 2, hne 3]; ring
  rw [hsum]
  exact ⟨fun h0 ↦ by rw [h0, zero_mul] at hid; exact hid.symm,
    fun hq ↦ by rw [hq] at hid; exact (mul_eq_zero.mp hid).resolve_right hprod⟩

/-- Telescoping cancellation proving `involutionGL hQ • (c : OnePoint ℂ) = c` for a tangential
quadrilateral's incenter `c`. -/
theorem IsTangential.involutionGL_fixedPoint {Q : Polygon ℂ 4} {c : ℂ} {r : ℝ}
    (hQ : Function.Injective Q) (hT : IsTangential Q c r)
    (hdir : ∀ k : Fin 4, unitEdgeDir Q k ≠ unitEdgeDir Q (k - 1)) :
    involutionGL hQ • (c : OnePoint ℂ) = c := by
  have hc_ker : c ∈ kernel Q := hT.mem_kernel
  have hne : ∀ k : Fin 4, Q k - c ≠ 0 :=
    spokeVec_ne_zero_of_triSignedArea_ne_zero (fun k ↦ (mem_kernel_iff.mp hc_ker k).ne')
  rw [involutionGL_smul_coe_eq_self_iff, ← alternating_recip_eq_zero_iff_involution_quad hne]
  have hr_ne : (2 * Complex.I * (r : ℂ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr hT.radius_pos.ne')
  have hterm : ∀ k : Fin 4, ((-1 : ℂ) ^ (k : ℕ)) / (Q k - c) =
      -(2 * Complex.I * (r : ℂ))⁻¹ *
        (((-1 : ℂ) ^ (k : ℕ)) * (star (unitEdgeDir Q k) + star (unitEdgeDir Q (k - 1)))) := by
    intro k; rw [hT.corner_eq (hdir k)]; field_simp [hr_ne]
  simp_rw [hterm, ← Finset.mul_sum]
  have hsum_zero : ∑ k : Fin 4,
      ((-1 : ℂ) ^ (k : ℕ)) * (star (unitEdgeDir Q k) + star (unitEdgeDir Q (k - 1))) = 0 := by
    rw [Fin.sum_univ_four]
    simp only [Fin.val_zero, Fin.val_one, show (2 : Fin 4).val = 2 by rfl,
      show (3 : Fin 4).val = 3 by rfl, show (0 : Fin 4) - 1 = 3 by rfl,
      show (1 : Fin 4) - 1 = 0 by rfl, show (2 : Fin 4) - 1 = 1 by rfl,
      show (3 : Fin 4) - 1 = 2 by rfl]
    norm_num; ring
  rw [hsum_zero, mul_zero]

/-- For a simple tangential quadrilateral `Q` with incenter `c`, `hopfDiff Q f c = 0`, and `c`
minimizes `optEnergy Q · f` over `kernel Q` for every `f` (uniquely for non-affine `f`). -/
theorem IsTangential.hopfDiff_eq_zero {Q : Polygon ℂ 4} {c : ℂ} {r : ℝ}
    (hS : Q.IsSimple ℝ) (hT : IsTangential Q c r)
    (hdir : ∀ k : Fin 4, unitEdgeDir Q k ≠ unitEdgeDir Q (k - 1)) (f : Fin 4 → ℝ) :
    hopfDiff Q f c = 0 :=
  hopfDiff_eq_zero_of_fixedPoint hS (hT.involutionGL_fixedPoint hS.injective hdir)
    (fun k ↦ (mem_kernel_iff.mp hT.mem_kernel k).ne')
    (cotWeightSum_pos_of_mem_kernel hT.mem_kernel).ne' f

theorem IsTangential.optEnergy_min {Q : Polygon ℂ 4} {c : ℂ} {r : ℝ}
    (hS : Q.IsSimple ℝ) (hT : IsTangential Q c r)
    (hdir : ∀ k : Fin 4, unitEdgeDir Q k ≠ unitEdgeDir Q (k - 1)) (f : Fin 4 → ℝ) :
    IsMinOn (fun z ↦ optEnergy Q z f) (kernel Q) c :=
  fun _ hz ↦ optEnergy_min_of_fixedPoint_mem_kernel hS hT.mem_kernel
    (hT.involutionGL_fixedPoint hS.injective hdir) f hz

theorem IsTangential.optEnergy_strict_min_of_nonAffine {Q : Polygon ℂ 4} {c : ℂ} {r : ℝ}
    (hS : Q.IsSimple ℝ) (hT : IsTangential Q c r)
    (hdir : ∀ k : Fin 4, unitEdgeDir Q k ≠ unitEdgeDir Q (k - 1)) {f : Fin 4 → ℝ}
    (hf : ¬ isAffineData Q f) {z : ℂ} (hz : z ∈ kernel Q) (hne : z ≠ c) :
    optEnergy Q c f < optEnergy Q z f := by
  have hmin := hT.optEnergy_min hS hdir f
  by_contra hle
  have hle' : optEnergy Q z f ≤ optEnergy Q c f := not_lt.mp hle
  have hmid_mem : (1 / 2 : ℝ) • c + (1 / 2 : ℝ) • z ∈ kernel Q :=
    convex_kernel Q hT.mem_kernel hz (by norm_num) (by norm_num) (by norm_num)
  have hsc := (strictConvexOn_optEnergy hf).2 hT.mem_kernel hz hne.symm
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hm : optEnergy Q c f ≤ optEnergy Q ((1 / 2 : ℝ) • c + (1 / 2 : ℝ) • z) f := hmin hmid_mem
  simp only [smul_eq_mul] at hsc hm; linarith

theorem IsTangential.optEnergy_min_of_isStrictlyPosConvex {Q : Polygon ℂ 4} {c : ℂ} {r : ℝ}
    (hConv : (Q.map complexToPlane).IsStrictlyPosConvex stdPlaneOrientation)
    (hT : IsTangential Q c r) (f : Fin 4 → ℝ) :
    IsMinOn (fun z ↦ optEnergy Q z f) (kernel Q) c :=
  hT.optEnergy_min ((Polygon.isSimple_map_iff complexToPlane_injective).mp hConv.isSimple)
    (fun k ↦ hT.unitEdgeDir_ne_prev_of_isStrictlyPosConvex hConv k) f

/-- Rational tangential right trapezoid `(1 - i, 1 + i, -1/3 + i, -3 - i)` circumscribing the
unit circle (`c = 0`, `r = 1`). It is strictly convex, simple, and not a parallelogram. -/
noncomputable def tangentialTrapezoid : Polygon ℂ 4 :=
  ⟨![1 - Complex.I, 1 + Complex.I, (-1 / 3 : ℝ) + Complex.I, (-3 : ℝ) - Complex.I]⟩

theorem tangentialTrapezoid_isStrictlyPosConvex :
    (tangentialTrapezoid.map complexToPlane).IsStrictlyPosConvex stdPlaneOrientation := by
  refine ⟨by norm_num, fun i k hki hkr ↦ ?_⟩
  rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def, Polygon.map_apply,
    Polygon.map_apply, Polygon.map_apply, vsub_eq_sub, vsub_eq_sub,
    stdPlaneOrientation_areaForm_apply]
  simp only [finRotate_apply, PiLp.sub_apply, complexToPlane_apply]
  fin_cases i <;> fin_cases k <;> simp_all [tangentialTrapezoid] <;> norm_num

theorem tangentialTrapezoid_isSimple : tangentialTrapezoid.IsSimple ℝ :=
  (Polygon.isSimple_map_iff complexToPlane_injective).mp
    tangentialTrapezoid_isStrictlyPosConvex.isSimple

theorem tangentialTrapezoid_not_isParallelogram : ¬ IsParallelogram tangentialTrapezoid := by
  intro hp
  have h := congrArg Complex.re ((isParallelogram_def _).mp hp)
  simp [tangentialTrapezoid] at h; norm_num at h

private lemma edgeVec_tangentialTrapezoid (k : Fin 4) :
    edgeVec tangentialTrapezoid k =
      ![2 * Complex.I, ((-4 / 3 : ℝ) : ℂ),
        ((-8 / 3 : ℝ) : ℂ) + (-2 : ℝ) * Complex.I, ((4 : ℝ) : ℂ)] k := by
  fin_cases k <;> dsimp <;>
  · simp only [edgeVec_def, tangentialTrapezoid]
    apply Complex.ext <;> simp <;> norm_num

private lemma norm_edgeVec_tangentialTrapezoid (k : Fin 4) :
    ‖edgeVec tangentialTrapezoid k‖ = ![2, 4 / 3, 10 / 3, 4] k := by
  rw [edgeVec_tangentialTrapezoid]
  fin_cases k <;> dsimp
  · rw [Complex.norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
  · rw [Complex.norm_real, Real.norm_of_nonpos (by norm_num)]; norm_num
  · rw [Complex.norm_def, Complex.normSq_apply]
    have hre : (((-8 / 3 : ℝ) : ℂ) + (-2 : ℝ) * Complex.I).re = -8 / 3 := by simp
    have him : (((-8 / 3 : ℝ) : ℂ) + (-2 : ℝ) * Complex.I).im = -2 := by simp
    rw [hre, him, show (-8 / 3 : ℝ) * (-8 / 3) + (-2) * (-2) = (10 / 3) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  · norm_num

theorem tangentialTrapezoid_isTangential : IsTangential tangentialTrapezoid 0 1 := by
  have he : ∀ k : Fin 4, edgeVec tangentialTrapezoid k ≠ 0 := fun k h0 ↦ by
    have hn := norm_edgeVec_tangentialTrapezoid k
    rw [h0, norm_zero] at hn
    fin_cases k <;> norm_num at hn
  have hdir : ∀ k : Fin 4, unitEdgeDir tangentialTrapezoid k =
      ![Complex.I, -1, (-4 / 5 : ℝ) + (-3 / 5 : ℝ) * Complex.I, 1] k := fun k ↦ by
    rw [unitEdgeDir_def, norm_edgeVec_tangentialTrapezoid k, edgeVec_tangentialTrapezoid k]
    fin_cases k <;> dsimp <;>
    · rw [div_eq_iff (by norm_num)]
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> norm_num
  refine ⟨by norm_num, he, fun k ↦ ?_, fun k ↦ ?_⟩ <;>
  · rw [hdir]
    fin_cases k <;> dsimp <;>
    · simp only [tangentialTrapezoid, sub_zero, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      norm_num

theorem tangentialTrapezoid_min_at_zero (f : Fin 4 → ℝ) :
    IsMinOn (fun z ↦ optEnergy tangentialTrapezoid z f) (kernel tangentialTrapezoid) 0 :=
  tangentialTrapezoid_isTangential.optEnergy_min_of_isStrictlyPosConvex
    tangentialTrapezoid_isStrictlyPosConvex f

end Tangential

/-! ### Section 8.2: Cyclic Quadrilaterals, Hyperbolic Diagonals, and Circumcenter of Mass -/

section Cyclic

/-- Two Euclidean spheres `s₁, s₂` meet **orthogonally** when `dist s₁.center s₂.center ^ 2 =
s₁.radius ^ 2 + s₂.radius ^ 2`. -/
def IsOrthogonalSpheres {P : Type*} [MetricSpace P] (s₁ s₂ : Sphere P) : Prop :=
  dist s₁.center s₂.center ^ 2 = s₁.radius ^ 2 + s₂.radius ^ 2

theorem isOrthogonalSpheres_def {P : Type*} [MetricSpace P] (s₁ s₂ : Sphere P) :
    IsOrthogonalSpheres s₁ s₂ ↔
      dist s₁.center s₂.center ^ 2 = s₁.radius ^ 2 + s₂.radius ^ 2 := Iff.rfl

theorem IsOrthogonalSpheres.symm {P : Type*} [MetricSpace P] {s₁ s₂ : Sphere P}
    (h : IsOrthogonalSpheres s₁ s₂) : IsOrthogonalSpheres s₂ s₁ := by
  simpa only [IsOrthogonalSpheres, dist_comm, add_comm] using h

theorem IsOrthogonalSpheres.power_center_eq {P : Type*} [MetricSpace P] {s₁ s₂ : Sphere P}
    (h : IsOrthogonalSpheres s₁ s₂) :
    s₂.power s₁.center = s₁.radius ^ 2 := by
  rw [Sphere.power, h]; ring

theorem IsOrthogonalSpheres.center_ne {P : Type*} [MetricSpace P] {s₁ s₂ : Sphere P}
    (h : IsOrthogonalSpheres s₁ s₂) (hr : 0 < s₁.radius) :
    s₁.center ≠ s₂.center := by
  intro heq
  rw [isOrthogonalSpheres_def, heq, dist_self, zero_pow two_ne_zero] at h
  linarith [sq_pos_of_pos hr, sq_nonneg s₂.radius]

private lemma complex_orth_re_dot {O o : ℂ} {R r : ℝ} (horth : dist o O ^ 2 = R ^ 2 + r ^ 2)
    {z : ℂ} (hzo : dist z o = r) (hzO : dist z O = R) :
    (star (o - O) * (z - O)).re = R ^ 2 := by
  have ho'2 : ‖o - O‖ ^ 2 = R ^ 2 + r ^ 2 := by rw [← Complex.dist_eq, horth]
  have hzO2 : ‖z - O‖ ^ 2 = R ^ 2 := by rw [← Complex.dist_eq, hzO]
  have hzo2 : ‖(z - O) - (o - O)‖ ^ 2 = r ^ 2 := by
    rw [show (z - O) - (o - O) = z - o by ring, ← Complex.dist_eq, hzo]
  linarith [complex_norm_sub_sq (z - O) (o - O)]

private lemma complex_orth_circle_eq {O o : ℂ} {R r : ℝ} (hR : 0 < R)
    (horth : dist o O ^ 2 = R ^ 2 + r ^ 2) {a b w : ℂ} (hab : a ≠ b)
    (haO : dist a O = R) (hbO : dist b O = R)
    (hao : dist a o = r) (hbo : dist b o = r) (hwo : dist w o = r) :
    star (w - O) * (((a - O) + (b - O)) * (w - O) - 2 * (a - O) * (b - O)) =
      2 * (R ^ 2 : ℂ) * (w - O) - (R ^ 2 : ℂ) * ((a - O) + (b - O)) := by
  set a' := a - O; set b' := b - O; set z := w - O; set o' := o - O
  have hnorm_a' : ‖a'‖ = R := by simpa [a', Complex.dist_eq] using haO
  have hnorm_b' : ‖b'‖ = R := by simpa [b', Complex.dist_eq] using hbO
  have hre_a : (star o' * a').re = R ^ 2 := complex_orth_re_dot horth hao haO
  have hre_b : (star o' * b').re = R ^ 2 := complex_orth_re_dot horth hbo hbO
  have hsum_ne : a' + b' ≠ 0 := fun h0 ↦ by
    have h0' : (star o' * (a' + b')).re = 0 := by rw [h0, mul_zero, Complex.zero_re]
    rw [mul_add, Complex.add_re, hre_a, hre_b] at h0'
    linarith [sq_pos_of_pos hR]
  have him_ne : (star a' * b').im ≠ 0 := by
    intro him
    have haa : a' * star a' = ((R ^ 2 : ℝ) : ℂ) := by rw [complex_star_mul_eq_norm_sq, hnorm_a']
    have ha_ne : star a' ≠ 0 := star_ne_zero.mpr (norm_pos_iff.mp (by rw [hnorm_a']; exact hR))
    set u : ℝ := (star a' * b').re / R ^ 2
    have hcol : b' = u • a' := by
      have hmul : star a' * b' = ((star a' * b').re : ℂ) := by
        apply Complex.ext <;> [rfl; exact him]
      apply mul_left_cancel₀ ha_ne
      rw [hmul, Complex.real_smul, show star a' * ((u : ℂ) * a') =
        (u : ℂ) * (a' * star a') by ring, haa]
      dsimp [u]; push_cast; field_simp [hR.ne']
    have htabs : |u| = 1 := mul_right_cancel₀ hR.ne' (by
      have hn := congrArg norm hcol
      simpa [norm_smul, Real.norm_eq_abs, hnorm_b', hnorm_a'] using hn.symm)
    rcases abs_eq zero_le_one |>.mp htabs with ht1 | ht1
    · rw [ht1, one_smul] at hcol
      exact hab (sub_eq_zero.mp (by linear_combination -hcol))
    · exact hsum_ne (by rw [hcol, ht1, neg_one_smul, add_neg_cancel])
  set v := 2 * a' * b' / (a' + b')
  have ha'0 : a' ≠ 0 := norm_pos_iff.mp (by rw [hnorm_a']; exact hR)
  have hb'0 : b' ≠ 0 := norm_pos_iff.mp (by rw [hnorm_b']; exact hR)
  have hstar_a : star a' = (R ^ 2 : ℂ) / a' := eq_div_of_mul_eq ha'0 (by
    rw [mul_comm, complex_star_mul_eq_norm_sq, hnorm_a', Complex.ofReal_pow])
  have hstar_b : star b' = (R ^ 2 : ℂ) / b' := eq_div_of_mul_eq hb'0 (by
    rw [mul_comm, complex_star_mul_eq_norm_sq, hnorm_b', Complex.ofReal_pow])
  have hstar_v : star v = 2 * (R ^ 2 : ℂ) / (a' + b') := by
    have hsum_star : star (a' + b') = (R ^ 2 : ℂ) * (a' + b') / (a' * b') := by
      rw [star_add, hstar_a, hstar_b]; field_simp [ha'0, hb'0]; ring
    change (starRingEnd ℂ) (2 * a' * b' / (a' + b')) = _
    rw [map_div₀, map_mul, map_mul, map_ofNat]
    change 2 * star a' * star b' / star (a' + b') = _
    rw [hsum_star, hstar_a, hstar_b]
    field_simp [ha'0, hb'0, hsum_ne, hR.ne']
  have hre_va : (star v * a').re = R ^ 2 := by
    rw [hstar_v, show 2 * (R ^ 2 : ℂ) / (a' + b') * a' =
      ((2 * R ^ 2 / ‖a' + b'‖ ^ 2 : ℝ) : ℂ) * (a' * star (a' + b')) by
        have hden : (a' + b') * star (a' + b') = ((‖a' + b'‖ : ℂ) ^ 2) := by
          rw [complex_star_mul_eq_norm_sq, Complex.ofReal_pow]
        have hsn : star (a' + b') ≠ 0 := star_ne_zero.mpr hsum_ne
        push_cast; rw [← hden]; field_simp [hsum_ne, hsn]]
    have hnorm2 : ‖a' + b'‖ ^ 2 = 2 * R ^ 2 + 2 * (a' * star b').re := by
      have h1 := complex_norm_sub_sq a' (-b')
      have hre : (star (-b') * a').re = -(a' * star b').re := by
        rw [star_neg, neg_mul, Complex.neg_re, mul_comm]
      rw [sub_neg_eq_add, norm_neg, hnorm_a', hnorm_b', hre] at h1; linarith
    have hnum_re : (a' * star (a' + b')).re = (‖a' + b'‖ ^ 2) / 2 := by
      have haa : (a' * star a').re = R ^ 2 := by
        rw [complex_star_mul_eq_norm_sq, hnorm_a', Complex.ofReal_re]
      rw [star_add, mul_add, Complex.add_re, haa, hnorm2]; linarith
    rw [Complex.re_ofReal_mul, hnum_re]
    field_simp [norm_ne_zero_iff.mpr hsum_ne]
  have hre_vb : (star v * b').re = R ^ 2 := by
    have hsum_ab : (star v * (a' + b')).re = 2 * R ^ 2 := by
      rw [hstar_v, show 2 * (R ^ 2 : ℂ) / (a' + b') * (a' + b') = ((2 * R ^ 2 : ℝ) : ℂ) by
        push_cast; field_simp [hsum_ne], Complex.ofReal_re]
    rw [mul_add, Complex.add_re, hre_va] at hsum_ab; linarith
  have hcomm : ∀ x y : ℂ, (star x * y).re = (star y * x).re := fun x y ↦ by
    rw [← Complex.conj_re (star x * y), ← Complex.star_def, star_mul, star_star, mul_comm]
  have ho_eq : o' = v := sub_eq_zero.mp (eq_zero_of_re_conj_mul_eq_zero him_ne
    (by rw [hcomm, star_sub, sub_mul, Complex.sub_re, hre_a, hre_va, sub_self])
    (by rw [hcomm, star_sub, sub_mul, Complex.sub_re, hre_b, hre_vb, sub_self]))
  have hnorm_rel : z * star z + (R ^ 2 : ℂ) = star o' * z + o' * star z := by
    have ho'2 : ‖o'‖ ^ 2 = R ^ 2 + r ^ 2 := by simpa [o', Complex.dist_eq] using horth
    have hw2 : ‖z - o'‖ ^ 2 = r ^ 2 := by
      rw [show z - o' = w - o by dsimp [z, o']; ring, ← Complex.dist_eq, hwo]
    have hre : ‖z‖ ^ 2 + R ^ 2 = 2 * (star o' * z).re := by linarith [complex_norm_sub_sq z o']
    have hre_c : ((‖z‖ ^ 2 : ℝ) : ℂ) + ((R ^ 2 : ℝ) : ℂ) = 2 * ((star o' * z).re : ℂ) := by
      exact_mod_cast hre
    have him_eq : 2 * ((star o' * z).re : ℂ) = star o' * z + o' * star z := by
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring
    rw [complex_star_mul_eq_norm_sq z, ← Complex.ofReal_pow, hre_c, him_eq]
  rw [ho_eq, hstar_v] at hnorm_rel
  have hmul := congrArg (· * (a' + b')) hnorm_rel
  dsimp [v] at hmul
  field_simp [hsum_ne] at hmul
  simp only [← Complex.star_def] at hmul
  linear_combination hmul

/-- Any intersection point `w` of two Euclidean circles passing through opposite corner pairs
`(Q 0, Q 2)` and `(Q 1, Q 3)` and orthogonal to the circumcircle `Γ` of a cyclic quadrilateral
`Q` is a fixed point of `involutionGL hQ`. -/
theorem cyclic_orthogonal_inter_fixedPoint {Q : Polygon ℂ 4} (hQ : Function.Injective Q)
    {O : ℂ} {R : ℝ} (hR : 0 < R) (hcyc : ∀ k : Fin 4, dist (Q k) O = R)
    {o₀₂ o₁₃ : ℂ} {r₀₂ r₁₃ : ℝ}
    (horth02 : dist o₀₂ O ^ 2 = R ^ 2 + r₀₂ ^ 2)
    (horth13 : dist o₁₃ O ^ 2 = R ^ 2 + r₁₃ ^ 2)
    (hQ0 : dist (Q 0) o₀₂ = r₀₂) (hQ2 : dist (Q 2) o₀₂ = r₀₂)
    (hQ1 : dist (Q 1) o₁₃ = r₁₃) (hQ3 : dist (Q 3) o₁₃ = r₁₃)
    {w : ℂ} (hw02 : dist w o₀₂ = r₀₂) (hw13 : dist w o₁₃ = r₁₃) :
    involutionGL hQ • (w : OnePoint ℂ) = w := by
  have he02 := complex_orth_circle_eq hR horth02 (hQ.ne (by decide)) (hcyc 0) (hcyc 2) hQ0 hQ2 hw02
  have he13 := complex_orth_circle_eq hR horth13 (hQ.ne (by decide)) (hcyc 1) (hcyc 3) hQ1 hQ3 hw13
  set a := Q 0 - O; set b := Q 2 - O; set c := Q 1 - O; set d := Q 3 - O; set z := w - O
  have hcross : ((a + b) * z - 2 * a * b) * (2 * (R ^ 2 : ℂ) * z - (R ^ 2 : ℂ) * (c + d)) =
      ((c + d) * z - 2 * c * d) * (2 * (R ^ 2 : ℂ) * z - (R ^ 2 : ℂ) * (a + b)) := by
    calc ((a + b) * z - 2 * a * b) * (2 * (R ^ 2 : ℂ) * z - (R ^ 2 : ℂ) * (c + d))
        = ((a + b) * z - 2 * a * b) * (star z * ((c + d) * z - 2 * c * d)) := by rw [he13]
      _ = ((c + d) * z - 2 * c * d) * (star z * ((a + b) * z - 2 * a * b)) := by ring
      _ = ((c + d) * z - 2 * c * d) * (2 * (R ^ 2 : ℂ) * z - (R ^ 2 : ℂ) * (a + b)) := by rw [he02]
  have hR2 : 2 * (R ^ 2 : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hR.ne'))
  have hpoly : 2 * (R ^ 2 : ℂ) *
      (((Q 1 - Q 2) + (Q 3 - Q 0)) * w ^ 2 -
        2 * (Q 1 * (Q 3 - Q 0) + Q 0 * (Q 1 - Q 2)) * w +
        (Q 1 * Q 2 * (Q 3 - Q 0) + Q 0 * Q 3 * (Q 1 - Q 2))) = 0 := by
    have hexp : 2 * (R ^ 2 : ℂ) * (((c + d) - (a + b)) * z ^ 2 - 2 * (c * d - a * b) * z +
        (c * d * (a + b) - a * b * (c + d))) = 0 := by linear_combination -hcross
    rw [← hexp]; dsimp [a, b, c, d, z]; ring
  rw [involutionGL_smul_coe_eq_self_iff]
  exact (mul_eq_zero.mp hpoly).resolve_left hR2

/-- Three distinct points on a Euclidean sphere cannot be collinear. -/
theorem not_collinear_of_mem_sphere {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] {s : Sphere P} {a b c : P}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ¬ Collinear ℝ ({a, b, c} : Set P) := by
  intro hcol
  have hmem : c ∈ line[ℝ, a, b] :=
    hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hab
  obtain ⟨t, ht⟩ := (vadd_left_mem_affineSpan_pair (k := ℝ)).mp (vsub_vadd c a ▸ hmem)
  have hc_eq : c = t • (b -ᵥ a) +ᵥ a := by rw [ht, vsub_vadd]
  have hdist : dist c s.center ^ 2 = s.radius ^ 2 := by rw [EuclideanGeometry.mem_sphere.mp hc]
  have ha2 : dist a s.center ^ 2 = s.radius ^ 2 := by rw [EuclideanGeometry.mem_sphere.mp ha]
  have hb2 : dist b s.center ^ 2 = s.radius ^ 2 := by rw [EuclideanGeometry.mem_sphere.mp hb]
  have hmid : 2 * inner ℝ (b -ᵥ a) (a -ᵥ s.center) = -dist b a ^ 2 := by
    have : b -ᵥ s.center = (b -ᵥ a) + (a -ᵥ s.center) := (vsub_add_vsub_cancel b a s.center).symm
    rw [dist_eq_norm_vsub V b s.center] at hb2
    rw [dist_eq_norm_vsub V a s.center] at ha2
    rw [dist_eq_norm_vsub V b a]
    rw [this, norm_add_sq_real] at hb2; linarith
  have hc_norm : dist c s.center ^ 2 =
      dist a s.center ^ 2 + 2 * t * inner ℝ (b -ᵥ a) (a -ᵥ s.center) + t ^ 2 * dist b a ^ 2 := by
    rw [hc_eq, dist_eq_norm_vsub V _ s.center, vadd_vsub_assoc, norm_add_sq_real,
      real_inner_smul_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      ← dist_eq_norm_vsub V a s.center, ← dist_eq_norm_vsub V b a]
    ring
  have hquad : t * (t - 1) * dist b a ^ 2 = 0 := by
    rw [show 2 * t * inner ℝ (b -ᵥ a) (a -ᵥ s.center) =
      t * (2 * inner ℝ (b -ᵥ a) (a -ᵥ s.center)) by ring, hmid] at hc_norm
    linarith
  have hba : dist b a ^ 2 ≠ 0 := pow_ne_zero 2 (dist_ne_zero.mpr hab.symm)
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hquad).resolve_right hba) with rfl | ht1
  · exact hac (by simpa using hc_eq.symm)
  · exact hbc (by rw [sub_eq_zero.mp ht1, one_smul, vsub_vadd] at hc_eq; exact hc_eq.symm)

/-- Radical-axis collinearity for cyclic quadrilaterals: given a cyclic quadrilateral with
vertices `z₀, z₁, z₂, z₃` on `Γ`, diagonal intersection `P`, and two orthogonal circles `γ₀₂`
(through `z₀, z₂`) and `γ₁₃` (through `z₁, z₃`) meeting at distinct `z*, z̃*`, the points
`(Γ.center, P, z*, z̃*)` all lie on `γ₀₂.radicalAxis γ₁₃ = line[ℝ, z*, z̃*]`. -/
theorem collinear_of_orthogonal_hyperbolic_diagonals
    {Γ γ₀₂ γ₁₃ : Sphere (EuclideanSpace ℝ (Fin 2))}
    {z₀ z₁ z₂ z₃ P zStar zTilde : EuclideanSpace ℝ (Fin 2)}
    (hR : 0 < Γ.radius) (hz0 : z₀ ∈ Γ) (hz1 : z₁ ∈ Γ) (hz2 : z₂ ∈ Γ) (hz3 : z₃ ∈ Γ)
    (h02_ne : z₀ ≠ z₂) (h13_ne : z₁ ≠ z₃) (h01_ne : z₀ ≠ z₁) (h12_ne : z₁ ≠ z₂)
    (horth02 : IsOrthogonalSpheres Γ γ₀₂) (horth13 : IsOrthogonalSpheres Γ γ₁₃)
    (hz0' : z₀ ∈ γ₀₂) (hz2' : z₂ ∈ γ₀₂) (hz1' : z₁ ∈ γ₁₃) (hz3' : z₃ ∈ γ₁₃)
    (hzStar02 : zStar ∈ γ₀₂) (hzStar13 : zStar ∈ γ₁₃)
    (hzTilde02 : zTilde ∈ γ₀₂) (hzTilde13 : zTilde ∈ γ₁₃) (hz_ne : zStar ≠ zTilde)
    (hP02 : P ∈ line[ℝ, z₀, z₂]) (hP13 : P ∈ line[ℝ, z₁, z₃]) :
    Collinear ℝ ({Γ.center, P, zStar, zTilde} : Set (EuclideanSpace ℝ (Fin 2))) ∧
      γ₀₂.radicalAxis γ₁₃ = line[ℝ, zStar, zTilde] ∧
      Γ.center ∈ γ₀₂.radicalAxis γ₁₃ ∧ P ∈ γ₀₂.radicalAxis γ₁₃ := by
  have hc02 : Γ.center ≠ γ₀₂.center := horth02.center_ne hR
  have hc13 : Γ.center ≠ γ₁₃.center := horth13.center_ne hR
  have hcc : γ₀₂.center ≠ γ₁₃.center := by
    intro heq
    have hs : γ₀₂ = γ₁₃ := (Sphere.center_eq_iff_eq_of_mem hzStar02 hzStar13).mp heq
    have hrad : Γ.radicalAxis γ₀₂ = line[ℝ, z₀, z₂] :=
      Sphere.radicalAxis_eq_affineSpan_of_mem_of_mem_of_ne hc02 hz0 hz0' hz2 hz2' h02_ne
    have hz1_line : z₁ ∈ line[ℝ, z₀, z₂] :=
      hrad ▸ Sphere.mem_radicalAxis_of_mem_of_mem hz1 (hs ▸ hz1')
    exact not_collinear_of_mem_sphere hz1 hz0 hz2 h01_ne.symm h12_ne h02_ne
      (collinear_insert_of_mem_affineSpan_pair hz1_line)
  have hrad_zz : γ₀₂.radicalAxis γ₁₃ = line[ℝ, zStar, zTilde] :=
    Sphere.radicalAxis_eq_affineSpan_of_mem_of_mem_of_ne hcc
      hzStar02 hzStar13 hzTilde02 hzTilde13 hz_ne
  have hO_mem : Γ.center ∈ γ₀₂.radicalAxis γ₁₃ := by
    rw [Sphere.mem_radicalAxis_iff, horth02.power_center_eq, horth13.power_center_eq]
  have hP_mem : P ∈ γ₀₂.radicalAxis γ₁₃ := by
    have h1 : P ∈ γ₀₂.radicalAxis Γ := by
      rw [Sphere.radicalAxis_comm,
        Sphere.radicalAxis_eq_affineSpan_of_mem_of_mem_of_ne hc02 hz0 hz0' hz2 hz2' h02_ne]
      exact hP02
    have h2 : P ∈ Γ.radicalAxis γ₁₃ := by
      rwa [Sphere.radicalAxis_eq_affineSpan_of_mem_of_mem_of_ne hc13 hz1 hz1' hz3 hz3' h13_ne]
    exact Sphere.radicalAxis_inf_le_radicalAxis γ₀₂ Γ γ₁₃ ⟨h1, h2⟩
  exact ⟨collinear_insert_insert_of_mem_affineSpan_pair (hrad_zz ▸ hO_mem) (hrad_zz ▸ hP_mem),
    hrad_zz, hO_mem, hP_mem⟩

private lemma sphere_power_line_param {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] {s : Sphere P} {a b q : P}
    (ha : a ∈ s) (hb : b ∈ s) {t : ℝ} (hq : q = t • (b -ᵥ a) +ᵥ a) :
    s.power q = t * (t - 1) * dist a b ^ 2 := by
  have ha2 : dist a s.center ^ 2 = s.radius ^ 2 := by rw [EuclideanGeometry.mem_sphere.mp ha]
  have hb2 : dist b s.center ^ 2 = s.radius ^ 2 := by rw [EuclideanGeometry.mem_sphere.mp hb]
  have hmid : 2 * inner ℝ (b -ᵥ a) (a -ᵥ s.center) = -dist b a ^ 2 := by
    have : b -ᵥ s.center = (b -ᵥ a) + (a -ᵥ s.center) := (vsub_add_vsub_cancel b a s.center).symm
    rw [dist_eq_norm_vsub V b s.center] at hb2
    rw [dist_eq_norm_vsub V a s.center] at ha2
    rw [dist_eq_norm_vsub V b a]
    rw [this, norm_add_sq_real] at hb2; linarith
  have hq2 : dist q s.center ^ 2 =
      dist a s.center ^ 2 + 2 * t * inner ℝ (b -ᵥ a) (a -ᵥ s.center) + t ^ 2 * dist b a ^ 2 := by
    rw [hq, dist_eq_norm_vsub V _ s.center, vadd_vsub_assoc, norm_add_sq_real,
      real_inner_smul_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      ← dist_eq_norm_vsub V a s.center, ← dist_eq_norm_vsub V b a]
    ring
  rw [Sphere.power, hq2, ha2, show 2 * t * inner ℝ (b -ᵥ a) (a -ᵥ s.center) =
    t * (2 * inner ℝ (b -ᵥ a) (a -ᵥ s.center)) by ring, hmid, dist_comm b a]; ring

/-- Power-of-a-point identities `|O z*| |O z̃*| = R^2` and `|P z*| |P z̃*| = R^2 - |O P|^2`,
betweenness ordering along the radical axis, and closed-form distances
`(R/d)(R ± √(R^2 - d^2))` for the orthogonal-diagonal intersections of a cyclic quadrilateral. -/
theorem dist_center_fixedPoints_eq {Γ γ₀₂ γ₁₃ : Sphere (EuclideanSpace ℝ (Fin 2))}
    {z₀ z₁ z₂ z₃ P zStar zTilde : EuclideanSpace ℝ (Fin 2)}
    (hR : 0 < Γ.radius) (hz0 : z₀ ∈ Γ) (hz1 : z₁ ∈ Γ) (hz2 : z₂ ∈ Γ) (hz3 : z₃ ∈ Γ)
    (h02_ne : z₀ ≠ z₂) (h13_ne : z₁ ≠ z₃) (h01_ne : z₀ ≠ z₁) (h12_ne : z₁ ≠ z₂)
    (horth02 : IsOrthogonalSpheres Γ γ₀₂) (horth13 : IsOrthogonalSpheres Γ γ₁₃)
    (hz0' : z₀ ∈ γ₀₂) (hz2' : z₂ ∈ γ₀₂) (hz1' : z₁ ∈ γ₁₃) (hz3' : z₃ ∈ γ₁₃)
    (hzStar02 : zStar ∈ γ₀₂) (hzStar13 : zStar ∈ γ₁₃)
    (hzTilde02 : zTilde ∈ γ₀₂) (hzTilde13 : zTilde ∈ γ₁₃) (hz_ne : zStar ≠ zTilde)
    (hP02 : P ∈ line[ℝ, z₀, z₂]) (hP13 : P ∈ line[ℝ, z₁, z₃])
    (hOP_pos : Γ.center ≠ P) (hOP_lt : dist Γ.center P < Γ.radius)
    (hle : dist Γ.center zStar ≤ dist Γ.center zTilde) :
    dist Γ.center zStar * dist Γ.center zTilde = Γ.radius ^ 2 ∧
    dist P zStar * dist P zTilde = Γ.radius ^ 2 - dist Γ.center P ^ 2 ∧
    Sbtw ℝ zStar P zTilde ∧ Sbtw ℝ Γ.center P zTilde ∧ Sbtw ℝ Γ.center zStar P ∧
    dist Γ.center zStar =
      (Γ.radius / dist Γ.center P) * (Γ.radius - Real.sqrt (Γ.radius ^ 2 - dist Γ.center P ^ 2)) ∧
    dist Γ.center zTilde =
      (Γ.radius / dist Γ.center P) *
        (Γ.radius + Real.sqrt (Γ.radius ^ 2 - dist Γ.center P ^ 2)) := by
  have hc02 : Γ.center ≠ γ₀₂.center := horth02.center_ne hR
  obtain ⟨_, hrad_zz, hO_rad, hP_rad⟩ := collinear_of_orthogonal_hyperbolic_diagonals
    hR hz0 hz1 hz2 hz3 h02_ne h13_ne h01_ne h12_ne horth02 horth13
    hz0' hz2' hz1' hz3' hzStar02 hzStar13 hzTilde02 hzTilde13 hz_ne hP02 hP13
  have hO_line : Γ.center ∈ line[ℝ, zStar, zTilde] := hrad_zz ▸ hO_rad
  have hP_line : P ∈ line[ℝ, zStar, zTilde] := hrad_zz ▸ hP_rad
  have hr02_nn : 0 ≤ γ₀₂.radius := Sphere.radius_nonneg_of_mem hzStar02
  have hpowO : γ₀₂.power Γ.center = Γ.radius ^ 2 := horth02.power_center_eq
  have hleO : γ₀₂.radius ≤ dist Γ.center γ₀₂.center :=
    (Sphere.power_nonneg_iff_radius_le_dist_center hr02_nn).mp (hpowO ▸ sq_nonneg _)
  have hmulO : dist Γ.center zStar * dist Γ.center zTilde = Γ.radius ^ 2 := by
    rw [Sphere.mul_dist_eq_power_of_radius_le_dist_center hr02_nn hO_line hzStar02 hzTilde02 hleO,
      hpowO]
  have hP_radG : P ∈ Γ.radicalAxis γ₀₂ := by
    rwa [Sphere.radicalAxis_eq_affineSpan_of_mem_of_mem_of_ne hc02 hz0 hz0' hz2 hz2' h02_ne]
  have hpowP : γ₀₂.power P = dist Γ.center P ^ 2 - Γ.radius ^ 2 := by
    rw [← Sphere.mem_radicalAxis_iff.mp hP_radG, Sphere.power, dist_comm P Γ.center]
  have hpowP_neg : γ₀₂.power P < 0 := by
    rw [hpowP, sub_neg]; exact pow_lt_pow_left₀ hOP_lt dist_nonneg two_ne_zero
  have hleP : dist P γ₀₂.center ≤ γ₀₂.radius :=
    (Sphere.power_nonpos_iff_dist_center_le_radius hr02_nn).mp hpowP_neg.le
  have hmulP : dist P zStar * dist P zTilde = Γ.radius ^ 2 - dist Γ.center P ^ 2 := by
    rw [Sphere.mul_dist_eq_neg_power_of_dist_center_le_radius hr02_nn hP_line hzStar02 hzTilde02
      hleP, hpowP]; ring
  obtain ⟨tP, htP⟩ := (vadd_left_mem_affineSpan_pair (k := ℝ)).mp (vsub_vadd P zStar ▸ hP_line)
  have hP_eq : P = tP • (zTilde -ᵥ zStar) +ᵥ zStar := by rw [htP, vsub_vadd]
  obtain ⟨tO, htO⟩ :=
    (vadd_left_mem_affineSpan_pair (k := ℝ)).mp (vsub_vadd Γ.center zStar ▸ hO_line)
  have hO_eq : Γ.center = tO • (zTilde -ᵥ zStar) +ᵥ zStar := by rw [htO, vsub_vadd]
  have hzz_sq : 0 < dist zStar zTilde ^ 2 := sq_pos_of_pos (dist_pos.mpr hz_ne)
  have htP_prod : tP * (tP - 1) < 0 := by
    have hq := sphere_power_line_param hzStar02 hzTilde02 hP_eq; nlinarith
  have htP_0 : 0 < tP := by nlinarith
  have htP_1 : tP < 1 := by nlinarith
  have hsbtw_zPz : Sbtw ℝ zStar P zTilde :=
    ⟨⟨tP, ⟨htP_0.le, htP_1.le⟩, by simpa [AffineMap.lineMap_apply] using hP_eq.symm⟩,
      fun h0 ↦ by
        have h' : tP • (zTilde -ᵥ zStar) = 0 := by
          have := congrArg (· -ᵥ zStar) h0
          rw [hP_eq, vadd_vsub, vsub_self] at this; exact this
        rcases smul_eq_zero.mp h' with h0' | h0'
        · linarith
        · exact hz_ne (vsub_eq_zero_iff_eq.mp h0').symm,
      fun h1 ↦ by
        have ht1 : tP = 1 := by
          have : (tP - 1) • (zTilde -ᵥ zStar) = 0 := by
            rw [vsub_eq_sub, sub_smul, one_smul]
            have hh := congrArg (· -ᵥ zStar) (hP_eq.symm.trans h1)
            rw [vadd_vsub, vsub_eq_sub] at hh; rw [hh, sub_self]
          rcases smul_eq_zero.mp this with h | h
          · linarith
          · exact absurd (vsub_eq_zero_iff_eq.mp h).symm hz_ne
        linarith⟩
  have htO_prod : 0 < tO * (tO - 1) := by
    have hq := sphere_power_line_param hzStar02 hzTilde02 hO_eq
    have : 0 < γ₀₂.power Γ.center := hpowO ▸ sq_pos_of_pos hR
    nlinarith
  have htO_neg : tO < 0 := by
    have h1 : dist Γ.center zStar = |tO| * dist zStar zTilde := by
      rw [hO_eq, dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2)), vadd_vsub, norm_smul,
        Real.norm_eq_abs, ← dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2)) zTilde zStar, dist_comm]
    have h2 : dist Γ.center zTilde = |1 - tO| * dist zStar zTilde := by
      rw [dist_comm, hO_eq, dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2)),
        show zTilde -ᵥ (tO • (zTilde -ᵥ zStar) +ᵥ zStar) = (1 - tO) • (zTilde -ᵥ zStar) by
          rw [vsub_eq_sub, vadd_eq_add, vsub_eq_sub]; module,
        norm_smul, Real.norm_eq_abs, ← dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2)) zTilde zStar,
        dist_comm]
    have habs : |tO| ≤ |1 - tO| := le_of_mul_le_mul_right (by linarith) (dist_pos.mpr hz_ne)
    rcases mul_pos_iff.mp htO_prod with ⟨h1', _⟩ | ⟨h1', _⟩
    · rw [abs_of_pos h1', abs_of_neg (by linarith)] at habs; linarith
    · exact h1'
  have hsbtw_OPz : Sbtw ℝ Γ.center P zTilde := by
    let u := (tP - tO) / (1 - tO)
    have hu0 : 0 < u := div_pos (by linarith) (by linarith)
    have hu1 : u < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hu_eq : (1 - u) * tO + u = tP := by
      dsimp [u]; field_simp [show 1 - tO ≠ 0 by linarith]; ring
    have hP_line_O : AffineMap.lineMap Γ.center zTilde u = P := by
      rw [AffineMap.lineMap_apply_module, hO_eq, hP_eq, vsub_eq_sub, vadd_eq_add, vadd_eq_add]
      calc (1 - u) • (tO • (zTilde - zStar) + zStar) + u • zTilde
          = ((1 - u) * tO + u) • (zTilde - zStar) + zStar := by module
        _ = tP • (zTilde - zStar) + zStar := by rw [hu_eq]
    have hPzT_ne : P ≠ zTilde := fun h ↦ by
      have : (tP - 1) • (zTilde -ᵥ zStar) = 0 := by
        rw [vsub_eq_sub, sub_smul, one_smul]
        have hh := congrArg (· - zStar) (hP_eq.symm.trans h)
        rw [vadd_eq_add, vsub_eq_sub] at hh
        have hsub : tP • (zTilde - zStar) = zTilde - zStar := by simpa using hh
        rw [hsub, sub_self]
      rcases smul_eq_zero.mp this with h0 | h0
      · linarith
      · exact hz_ne (vsub_eq_zero_iff_eq.mp h0).symm
    exact ⟨⟨u, ⟨hu0.le, hu1.le⟩, hP_line_O⟩, hOP_pos.symm, hPzT_ne⟩
  have hsbtw_OzP : Sbtw ℝ Γ.center zStar P := by
    let u := (-tO) / (tP - tO)
    have hu0 : 0 < u := div_pos (by linarith) (by linarith)
    have hu1 : u < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hu_eq : (1 - u) * tO + u * tP = 0 := by
      dsimp [u]; field_simp [show tP - tO ≠ 0 by linarith]; ring
    have hz_line_O : AffineMap.lineMap Γ.center P u = zStar := by
      rw [AffineMap.lineMap_apply_module, hO_eq, hP_eq, vsub_eq_sub, vadd_eq_add, vadd_eq_add]
      calc (1 - u) • (tO • (zTilde - zStar) + zStar) + u • (tP • (zTilde - zStar) + zStar)
          = ((1 - u) * tO + u * tP) • (zTilde - zStar) + zStar := by module
        _ = zStar := by rw [hu_eq, zero_smul, zero_add]
    exact ⟨⟨u, ⟨hu0.le, hu1.le⟩, hz_line_O⟩,
      fun h ↦ by
        have h' : tO • (zTilde -ᵥ zStar) = 0 := by
          have := congrArg (· -ᵥ zStar) h
          rw [hO_eq, vadd_vsub, vsub_self] at this; exact this.symm
        rcases smul_eq_zero.mp h' with h0 | h0
        · linarith
        · exact hz_ne (vsub_eq_zero_iff_eq.mp h0).symm,
      fun h ↦ by
        have h' : tP • (zTilde -ᵥ zStar) = 0 := by
          have := congrArg (· -ᵥ zStar) h
          rw [hP_eq, vadd_vsub, vsub_self] at this; exact this.symm
        rcases smul_eq_zero.mp h' with h0 | h0
        · linarith
        · exact hz_ne (vsub_eq_zero_iff_eq.mp h0).symm⟩
  have hline_add : ∀ a b c : EuclideanSpace ℝ (Fin 2), Wbtw ℝ a b c →
      dist a b + dist b c = dist a c := fun a b c ⟨t, ⟨ht0, ht1⟩, ht⟩ ↦ by
    rw [← ht]
    have h1 : dist a (AffineMap.lineMap a c t) = t * dist a c := by
      rw [dist_comm, AffineMap.lineMap_apply_module, dist_eq_norm,
        show (1 - t) • a + t • c - a = t • (c - a) by module,
        norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0, ← dist_eq_norm c a, dist_comm]
    have h2 : dist (AffineMap.lineMap a c t) c = (1 - t) * dist a c := by
      rw [AffineMap.lineMap_apply_module, dist_eq_norm,
        show (1 - t) • a + t • c - c = (1 - t) • (a - c) by module,
        norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht1), ← dist_eq_norm a c]
    rw [h1, h2]; ring
  have hPzS : dist P zStar = dist Γ.center P - dist Γ.center zStar := by
    have := hline_add Γ.center zStar P hsbtw_OzP.wbtw; rw [dist_comm P zStar]; linarith
  have hPzT : dist P zTilde = dist Γ.center zTilde - dist Γ.center P := by
    have := hline_add Γ.center P zTilde hsbtw_OPz.wbtw; linarith
  set x := dist Γ.center zStar; set y := dist Γ.center zTilde
  set d := dist Γ.center P; set R := Γ.radius
  have hd_pos : 0 < d := dist_pos.mpr hOP_pos
  have hsum : d * (x + y) = 2 * R ^ 2 := by
    have hmulP' : (d - x) * (y - d) = R ^ 2 - d ^ 2 := by
      simpa [x, y, d, R, hPzS, hPzT] using hmulP
    linear_combination hmulP' + hmulO
  set s := Real.sqrt (R ^ 2 - d ^ 2)
  have hs_sq : s ^ 2 = R ^ 2 - d ^ 2 := Real.sq_sqrt (by nlinarith [hOP_lt, hd_pos])
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by nlinarith [hOP_lt, hd_pos])
  set x₁ := (R / d) * (R - s); set x₂ := (R / d) * (R + s)
  have hsum_eq : x + y = 2 * R ^ 2 / d := eq_div_of_mul_eq hd_pos.ne' (by linarith)
  have hsum12 : x₁ + x₂ = 2 * R ^ 2 / d := by dsimp [x₁, x₂]; field_simp [hd_pos.ne']; ring
  have hprod12 : x₁ * x₂ = R ^ 2 := by dsimp [x₁, x₂]; field_simp [hd_pos.ne']; nlinarith [hs_sq]
  have hquad_x : (x - x₁) * (x - x₂) = 0 := by
    rw [show (x - x₁) * (x - x₂) = x ^ 2 - (x₁ + x₂) * x + x₁ * x₂ by ring, hsum12, hprod12,
      ← hsum_eq, ← hmulO]
    ring
  have hxx1 : x = x₁ := by
    rcases mul_eq_zero.mp hquad_x with h | h
    · exact sub_eq_zero.mp h
    · have hx2 : x = x₂ := sub_eq_zero.mp h
      have hx2_gt : 2 * R ^ 2 / d < 2 * x₂ := by
        have h2 : 2 * x₂ - 2 * R ^ 2 / d = 2 * (R / d) * s := by
          dsimp [x₂]; field_simp [hd_pos.ne']; ring
        linarith [show (0 : ℝ) < 2 * (R / d) * s by positivity]
      linarith [show 2 * x ≤ x + y by linarith]
  exact ⟨hmulO, hmulP, hsbtw_zPz, hsbtw_OPz, hsbtw_OzP, hxx1, by linarith⟩

/-- Rational non-parallelogram cyclic quadrilateral on the circle of radius `5` centered at `0`:
`(7/5 - 24i/5, 4 - 3i, 4 + 3i, 7/5 + 24i/5)`, with diagonal intersection `P = 3`, interior fixed
point `z* = 5/3 ∈ kernel`, and exterior fixed point `z̃* = 15`. -/
noncomputable def cyclicRationalQuad : Polygon ℂ 4 :=
  ⟨![((7 / 5 : ℝ) : ℂ) + ((-24 / 5 : ℝ) : ℂ) * Complex.I,
     ((4 : ℝ) : ℂ) + ((-3 : ℝ) : ℂ) * Complex.I,
     ((4 : ℝ) : ℂ) + ((3 : ℝ) : ℂ) * Complex.I,
     ((7 / 5 : ℝ) : ℂ) + ((24 / 5 : ℝ) : ℂ) * Complex.I]⟩

theorem cyclicRationalQuad_on_circle (k : Fin 4) : dist (cyclicRationalQuad k) 0 = 5 := by
  fin_cases k <;> dsimp <;>
  · simp only [dist_zero_right, cyclicRationalQuad, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons,
      Complex.norm_def, Complex.normSq_apply]
    norm_num
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem cyclicRationalQuad_isStrictlyPosConvex :
    (cyclicRationalQuad.map complexToPlane).IsStrictlyPosConvex stdPlaneOrientation := by
  refine ⟨by norm_num, fun i k hki hkr ↦ ?_⟩
  rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def, Polygon.map_apply,
    Polygon.map_apply, Polygon.map_apply, vsub_eq_sub, vsub_eq_sub,
    stdPlaneOrientation_areaForm_apply]
  simp only [finRotate_apply, PiLp.sub_apply, complexToPlane_apply]
  fin_cases i <;> fin_cases k <;> simp_all [cyclicRationalQuad] <;> norm_num

theorem cyclicRationalQuad_isSimple : cyclicRationalQuad.IsSimple ℝ :=
  (Polygon.isSimple_map_iff complexToPlane_injective).mp
    cyclicRationalQuad_isStrictlyPosConvex.isSimple

theorem cyclicRationalQuad_not_isParallelogram : ¬ IsParallelogram cyclicRationalQuad := by
  intro hp
  have h := congrArg Complex.im ((isParallelogram_def _).mp hp)
  simp [cyclicRationalQuad] at h; norm_num at h

theorem cyclicRationalQuad_prop9_witness :
    let zStar : ℂ := ((5 / 3 : ℝ) : ℂ)
    let zTilde : ℂ := ((15 : ℝ) : ℂ)
    let o02 : ℂ := ((25 / 3 : ℝ) : ℂ) + ((-25 / 9 : ℝ) : ℂ) * Complex.I
    let o13 : ℂ := ((25 / 3 : ℝ) : ℂ) + ((25 / 9 : ℝ) : ℂ) * Complex.I
    let P : ℂ := ((3 : ℝ) : ℂ)
    zStar ∈ kernel cyclicRationalQuad ∧ zTilde ∉ kernel cyclicRationalQuad ∧
    IsOrthogonalSpheres ⟨complexToPlane 0, 5⟩ ⟨complexToPlane o02, 65 / 9⟩ ∧
    IsOrthogonalSpheres ⟨complexToPlane 0, 5⟩ ⟨complexToPlane o13, 65 / 9⟩ ∧
    dist (cyclicRationalQuad 0) o02 = 65 / 9 ∧ dist (cyclicRationalQuad 2) o02 = 65 / 9 ∧
    dist (cyclicRationalQuad 1) o13 = 65 / 9 ∧ dist (cyclicRationalQuad 3) o13 = 65 / 9 ∧
    dist zStar o02 = 65 / 9 ∧ dist zStar o13 = 65 / 9 ∧
    dist zTilde o02 = 65 / 9 ∧ dist zTilde o13 = 65 / 9 ∧
    complexToPlane P ∈ line[ℝ, complexToPlane (cyclicRationalQuad 0),
      complexToPlane (cyclicRationalQuad 2)] ∧
    complexToPlane P ∈ line[ℝ, complexToPlane (cyclicRationalQuad 1),
      complexToPlane (cyclicRationalQuad 3)] ∧
    (∀ f : Fin 4 → ℝ, IsMinOn (fun z ↦ optEnergy cyclicRationalQuad z f)
      (kernel cyclicRationalQuad) zStar) := by
  intro zStar zTilde o02 o13 P
  have hker : zStar ∈ kernel cyclicRationalQuad := by
    rw [mem_kernel_iff]; intro k
    rw [← mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < 2), two_mul_triSignedArea_eq]
    fin_cases k <;> norm_num [cyclicRationalQuad, zStar]
  have hnot : zTilde ∉ kernel cyclicRationalQuad := by
    rw [mem_kernel_iff]; intro h
    have h0 := h 0
    rw [← mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < 2), two_mul_triSignedArea_eq] at h0
    norm_num [cyclicRationalQuad, zTilde] at h0
  have hd_val : ∀ a b : ℂ, (a.re - b.re) ^ 2 + (a.im - b.im) ^ 2 = (65 / 9 : ℝ) ^ 2 →
      dist a b = 65 / 9 := fun a b h ↦ by
    rw [Complex.dist_eq, Complex.norm_def, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im]
    rw [show (a.re - b.re) * (a.re - b.re) + (a.im - b.im) * (a.im - b.im) =
      (a.re - b.re) ^ 2 + (a.im - b.im) ^ 2 by ring, h, Real.sqrt_sq (by norm_num)]
  have ho02 : IsOrthogonalSpheres ⟨complexToPlane 0, 5⟩ ⟨complexToPlane o02, 65 / 9⟩ := by
    rw [isOrthogonalSpheres_def, complexToPlane_dist, Complex.dist_eq,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [o02]; norm_num
  have ho13 : IsOrthogonalSpheres ⟨complexToPlane 0, 5⟩ ⟨complexToPlane o13, 65 / 9⟩ := by
    rw [isOrthogonalSpheres_def, complexToPlane_dist, Complex.dist_eq,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [o13]; norm_num
  have hQ0 : dist (cyclicRationalQuad 0) o02 = 65 / 9 :=
    hd_val _ _ (by simp [cyclicRationalQuad, o02]; norm_num)
  have hQ2 : dist (cyclicRationalQuad 2) o02 = 65 / 9 :=
    hd_val _ _ (by simp [cyclicRationalQuad, o02]; norm_num)
  have hQ1 : dist (cyclicRationalQuad 1) o13 = 65 / 9 :=
    hd_val _ _ (by simp [cyclicRationalQuad, o13]; norm_num)
  have hQ3 : dist (cyclicRationalQuad 3) o13 = 65 / 9 :=
    hd_val _ _ (by simp [cyclicRationalQuad, o13]; norm_num)
  have hzS02 : dist zStar o02 = 65 / 9 := hd_val _ _ (by simp [zStar, o02]; norm_num)
  have hzS13 : dist zStar o13 = 65 / 9 := hd_val _ _ (by simp [zStar, o13]; norm_num)
  have hzT02 : dist zTilde o02 = 65 / 9 := hd_val _ _ (by simp [zTilde, o02]; norm_num)
  have hzT13 : dist zTilde o13 = 65 / 9 := hd_val _ _ (by simp [zTilde, o13]; norm_num)
  have hP02 : complexToPlane P ∈ line[ℝ, complexToPlane (cyclicRationalQuad 0),
      complexToPlane (cyclicRationalQuad 2)] := by
    rw [complexToPlane_affineSpan_pair, mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨8 / 13, ?_⟩
    rw [AffineMap.lineMap_apply_module, Complex.real_smul, Complex.real_smul]
    apply Complex.ext <;> simp [cyclicRationalQuad, P] <;> norm_num
  have hP13 : complexToPlane P ∈ line[ℝ, complexToPlane (cyclicRationalQuad 1),
      complexToPlane (cyclicRationalQuad 3)] := by
    rw [complexToPlane_affineSpan_pair, mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨5 / 13, ?_⟩
    rw [AffineMap.lineMap_apply_module, Complex.real_smul, Complex.real_smul]
    apply Complex.ext <;> simp [cyclicRationalQuad, P] <;> norm_num
  have ho02' : dist o02 0 ^ 2 = 5 ^ 2 + (65 / 9) ^ 2 := by
    rw [dist_comm, ← complexToPlane_dist]; exact ho02
  have ho13' : dist o13 0 ^ 2 = 5 ^ 2 + (65 / 9) ^ 2 := by
    rw [dist_comm, ← complexToPlane_dist]; exact ho13
  have hfix : involutionGL cyclicRationalQuad_isSimple.injective • (zStar : OnePoint ℂ) = zStar :=
    cyclic_orthogonal_inter_fixedPoint cyclicRationalQuad_isSimple.injective
      (by norm_num : (0 : ℝ) < 5) cyclicRationalQuad_on_circle ho02' ho13'
      hQ0 hQ2 hQ1 hQ3 hzS02 hzS13
  refine ⟨hker, hnot, ho02, ho13, hQ0, hQ2, hQ1, hQ3, hzS02, hzS13, hzT02, hzT13, hP02, hP13,
    fun f _ hz ↦ optEnergy_min_of_fixedPoint_mem_kernel cyclicRationalQuad_isSimple hker hfix f hz⟩

/-- Explicit Euclidean circumcenter of a non-collinear planar triangle `(a, b, c) : ℂ`. -/
noncomputable def planarCircumcenter (a b c : ℂ) : ℂ :=
  a + Complex.I * ((((‖c - a‖ ^ 2 : ℝ) : ℂ) * (b - a) -
      ((‖b - a‖ ^ 2 : ℝ) : ℂ) * (c - a))) /
    ((2 * (star (b - a) * (c - a)).im : ℝ) : ℂ)

theorem planarCircumcenter_dist_eq {a b c : ℂ} (hA : (star (b - a) * (c - a)).im ≠ 0) :
    dist a (planarCircumcenter a b c) = dist b (planarCircumcenter a b c) ∧
    dist a (planarCircumcenter a b c) = dist c (planarCircumcenter a b c) := by
  set u := b - a; set v := c - a; set D := (star u * v).im
  set w := planarCircumcenter a b c - a
  have hw : w = Complex.I * (((‖v‖ ^ 2 : ℝ) : ℂ) * u - ((‖u‖ ^ 2 : ℝ) : ℂ) * v) /
      ((2 * D : ℝ) : ℂ) := by dsimp [w, planarCircumcenter, u, v, D]; ring
  have h2D : (2 * D : ℝ) ≠ 0 := mul_ne_zero two_ne_zero hA
  have hre_u : 2 * (star u * w).re = ‖u‖ ^ 2 := by
    rw [hw]
    have hnum : star u * (Complex.I * (((‖v‖ ^ 2 : ℝ) : ℂ) * u - ((‖u‖ ^ 2 : ℝ) : ℂ) * v)) =
        Complex.I * (((‖v‖ ^ 2 : ℝ) : ℂ) * (star u * u) - ((‖u‖ ^ 2 : ℝ) : ℂ) * (star u * v)) := by
      ring
    rw [mul_div_assoc', hnum, show (Complex.I * (((‖v‖ ^ 2 : ℝ) : ℂ) * (star u * u) -
        ((‖u‖ ^ 2 : ℝ) : ℂ) * (star u * v))) / ((2 * D : ℝ) : ℂ) =
      (((2 * D)⁻¹ : ℝ) : ℂ) * (Complex.I * (((‖v‖ ^ 2 : ℝ) : ℂ) * (star u * u) -
        ((‖u‖ ^ 2 : ℝ) : ℂ) * (star u * v))) by push_cast; ring, Complex.re_ofReal_mul]
    have huu : star u * u = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    have him_uu : (((‖v‖ ^ 2 : ℝ) : ℂ) * ((‖u‖ ^ 2 : ℝ) : ℂ)).im = 0 := by
      rw [← Complex.ofReal_mul, Complex.ofReal_im]
    have him_uv : (((‖u‖ ^ 2 : ℝ) : ℂ) * (star u * v)).im = ‖u‖ ^ 2 * D := by
      rw [Complex.im_ofReal_mul]
    rw [huu, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub,
      Complex.sub_im, him_uu, him_uv, zero_sub, neg_neg]
    field_simp [h2D]
  have hre_v : 2 * (star v * w).re = ‖v‖ ^ 2 := by
    rw [hw]
    have hnum : star v * (Complex.I * (((‖v‖ ^ 2 : ℝ) : ℂ) * u - ((‖u‖ ^ 2 : ℝ) : ℂ) * v)) =
        Complex.I * (((‖v‖ ^ 2 : ℝ) : ℂ) * (star v * u) - ((‖u‖ ^ 2 : ℝ) : ℂ) * (star v * v)) := by
      ring
    rw [mul_div_assoc', hnum, show (Complex.I * (((‖v‖ ^ 2 : ℝ) : ℂ) * (star v * u) -
        ((‖u‖ ^ 2 : ℝ) : ℂ) * (star v * v))) / ((2 * D : ℝ) : ℂ) =
      (((2 * D)⁻¹ : ℝ) : ℂ) * (Complex.I * (((‖v‖ ^ 2 : ℝ) : ℂ) * (star v * u) -
        ((‖u‖ ^ 2 : ℝ) : ℂ) * (star v * v))) by push_cast; ring, Complex.re_ofReal_mul]
    have hvv : star v * v = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    have hvu : (star v * u).im = -D := by
      simp only [D, Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
    have him_vv : (((‖u‖ ^ 2 : ℝ) : ℂ) * ((‖v‖ ^ 2 : ℝ) : ℂ)).im = 0 := by
      rw [← Complex.ofReal_mul, Complex.ofReal_im]
    have him_vu : (((‖v‖ ^ 2 : ℝ) : ℂ) * (star v * u)).im = -(‖v‖ ^ 2 * D) := by
      rw [Complex.im_ofReal_mul, hvu]; ring
    rw [hvv, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub,
      Complex.sub_im, him_vv, him_vu, sub_zero, neg_neg]
    field_simp [h2D]
  have hw_dist : ∀ z : ℂ, dist z (planarCircumcenter a b c) = ‖(z - a) - w‖ := fun z ↦ by
    rw [Complex.dist_eq]; congr 1; dsimp [w]; ring
  have hcomm : ∀ x y : ℂ, (star x * y).re = (star y * x).re := fun x y ↦ by
    rw [← Complex.conj_re (star x * y), ← Complex.star_def, star_mul, star_star, mul_comm]
  have hbu : ‖u - w‖ ^ 2 = ‖w‖ ^ 2 := by linarith [complex_norm_sub_sq u w, hcomm w u]
  have hcv : ‖v - w‖ ^ 2 = ‖w‖ ^ 2 := by linarith [complex_norm_sub_sq v w, hcomm w v]
  exact ⟨by rw [hw_dist a, hw_dist b, sub_self, zero_sub, norm_neg]
            exact (sq_eq_sq₀ (norm_nonneg w) (norm_nonneg (u - w))).mp hbu.symm,
         by rw [hw_dist a, hw_dist c, sub_self, zero_sub, norm_neg]
            exact (sq_eq_sq₀ (norm_nonneg w) (norm_nonneg (v - w))).mp hcv.symm⟩

/-- Agreement of `complexToPlane (planarCircumcenter a b c)` with Mathlib's
`Affine.Triangle.circumcenter`. -/
theorem complexToPlane_planarCircumcenter (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {a b c : ℂ} (ha : complexToPlane a = t.points 0) (hb : complexToPlane b = t.points 1)
    (hc : complexToPlane c = t.points 2) :
    complexToPlane (planarCircumcenter a b c) = t.circumcenter := by
  have hA : (star (b - a) * (c - a)).im ≠ 0 := by
    intro him
    have ha0 : a ≠ b := fun h ↦
      (t.independent.injective.ne (by decide : (0 : Fin 3) ≠ 1)) (by rw [← ha, ← hb, h])
    have hbn : (‖b - a‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (sub_ne_zero.mpr ha0.symm))
    have hmul : star (b - a) * (c - a) = ((star (b - a) * (c - a)).re : ℂ) := by
      apply Complex.ext <;> [rfl; exact him]
    set s : ℝ := (star (b - a) * (c - a)).re / ‖b - a‖ ^ 2
    have hca : c - a = (s : ℂ) * (b - a) := by
      have hba : (b - a) * star (b - a) = ((‖b - a‖ ^ 2 : ℝ) : ℂ) :=
        complex_star_mul_eq_norm_sq _
      apply mul_left_cancel₀ (star_ne_zero.mpr (sub_ne_zero.mpr ha0.symm))
      rw [hmul, mul_left_comm, mul_comm (star (b - a)) (b - a), hba]
      dsimp [s]; push_cast; field_simp [hbn]
    have hline : c = AffineMap.lineMap a b s := by
      rw [AffineMap.lineMap_apply_module]; simp only [Complex.real_smul]
      push_cast; linear_combination hca
    have hpt : t.points 2 = (1 - s) • t.points 0 + s • t.points 1 := by
      rw [← ha, ← hb, ← hc, hline, AffineMap.lineMap_apply_module]
      ext i; fin_cases i <;> simp [Complex.real_smul]
    have hcomb := (affineIndependent_iff_linearIndependent_vsub ℝ t.points 0).mp t.independent
    have h0 : (s • (t.points 1 -ᵥ t.points 0) - (t.points 2 -ᵥ t.points 0)) = 0 := by
      rw [vsub_eq_sub, vsub_eq_sub, hpt]; ext i; simp [PiLp.sub_apply]; ring
    have hsum : ∑ i : {x : Fin 3 // x ≠ 0},
        (if i.1 = 1 then s else -1) • (t.points i.1 -ᵥ t.points 0) = 0 := by
      rw [Fintype.sum_eq_add (⟨1, by decide⟩ : {x : Fin 3 // x ≠ 0}) ⟨2, by decide⟩ (by decide)
        (fun x ⟨hx1, hx2⟩ ↦ by
          rcases x with ⟨x, hx0⟩; fin_cases x
          · exact absurd rfl hx0
          · exact absurd rfl hx1
          · exact absurd rfl hx2)]
      simp only [Fin.isValue, ↓reduceIte, show (2 : Fin 3) ≠ 1 by decide, neg_smul, one_smul,
        ← sub_eq_add_neg]
      exact h0
    have hz := Fintype.linearIndependent_iff.mp hcomb
      (fun i ↦ if i.1 = 1 then s else -1) hsum ⟨2, by decide⟩
    simp at hz
  obtain ⟨hd1, hd2⟩ := planarCircumcenter_dist_eq hA
  set p := complexToPlane (planarCircumcenter a b c)
  have hdist_eq : ∀ i : Fin 3, dist (t.points i) p = dist a (planarCircumcenter a b c) := fun i ↦ by
    fin_cases i <;> dsimp
    · rw [← ha, complexToPlane_dist]
    · rw [← hb, complexToPlane_dist, ← hd1]
    · rw [← hc, complexToPlane_dist, ← hd2]
  have hp_span : p ∈ affineSpan ℝ (Set.range t.points) := by
    have htop : affineSpan ℝ (Set.range t.points) = ⊤ :=
      t.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by
        rw [Fintype.card_fin, finrank_euclideanSpace_fin])
    rw [htop]; trivial
  exact t.eq_circumcenter_of_dist_eq hp_span hdist_eq

/-- **Circumcenter of mass** of a quadrilateral `Q : Polygon ℂ 4`. -/
noncomputable def circumcenterOfMass (Q : Polygon ℂ 4) : ℂ :=
  let A₁ := (1 / 2 : ℝ) * (star (Q 1 - Q 0) * (Q 2 - Q 0)).im
  let A₂ := (1 / 2 : ℝ) * (star (Q 2 - Q 0) * (Q 3 - Q 0)).im
  ((A₁ : ℂ) * planarCircumcenter (Q 0) (Q 1) (Q 2) +
    (A₂ : ℂ) * planarCircumcenter (Q 0) (Q 2) (Q 3)) / ((A₁ + A₂ : ℝ) : ℂ)

/-- **Triangulation independence of circumcenter of mass** across `(0-2)` and `(1-3)`. -/
theorem circumcenterOfMass_eq_altDiag (Q : Polygon ℂ 4)
    (hA1 : (star (Q 1 - Q 0) * (Q 2 - Q 0)).im ≠ 0)
    (hA2 : (star (Q 2 - Q 0) * (Q 3 - Q 0)).im ≠ 0)
    (hB1 : (star (Q 2 - Q 1) * (Q 3 - Q 1)).im ≠ 0)
    (hB2 : (star (Q 3 - Q 1) * (Q 0 - Q 1)).im ≠ 0) :
    let B₁ := (1 / 2 : ℝ) * (star (Q 2 - Q 1) * (Q 3 - Q 1)).im
    let B₂ := (1 / 2 : ℝ) * (star (Q 3 - Q 1) * (Q 0 - Q 1)).im
    circumcenterOfMass Q =
      ((B₁ : ℂ) * planarCircumcenter (Q 1) (Q 2) (Q 3) +
        (B₂ : ℂ) * planarCircumcenter (Q 1) (Q 3) (Q 0)) / ((B₁ + B₂ : ℝ) : ℂ) := by
  dsimp only [circumcenterOfMass]
  have harea_eq : (star (Q 1 - Q 0) * (Q 2 - Q 0)).im + (star (Q 2 - Q 0) * (Q 3 - Q 0)).im =
      (star (Q 2 - Q 1) * (Q 3 - Q 1)).im + (star (Q 3 - Q 1) * (Q 0 - Q 1)).im := by
    simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.sub_re, Complex.sub_im]; ring
  have hdenom_eq : ((1 / 2 : ℝ) * (star (Q 1 - Q 0) * (Q 2 - Q 0)).im +
      (1 / 2 : ℝ) * (star (Q 2 - Q 0) * (Q 3 - Q 0)).im : ℝ) =
      ((1 / 2 : ℝ) * (star (Q 2 - Q 1) * (Q 3 - Q 1)).im +
      (1 / 2 : ℝ) * (star (Q 3 - Q 1) * (Q 0 - Q 1)).im : ℝ) := by linarith
  have hterm : ∀ x y z : ℂ, (star (y - x) * (z - x)).im ≠ 0 →
      (((1 / 2 : ℝ) * (star (y - x) * (z - x)).im : ℝ) : ℂ) * planarCircumcenter x y z =
        (((1 / 2 : ℝ) * (star (y - x) * (z - x)).im : ℝ) : ℂ) * x +
          ((1 / 4 : ℝ) : ℂ) * Complex.I *
            (((‖z - x‖ ^ 2 : ℝ) : ℂ) * (y - x) - ((‖y - x‖ ^ 2 : ℝ) : ℂ) * (z - x)) := by
    intro x y z hne
    set D := (star (y - x) * (z - x)).im
    have hD_c : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hne
    change (((1 / 2 : ℝ) * D : ℝ) : ℂ) * planarCircumcenter x y z = _
    dsimp [planarCircumcenter]; rw [mul_add]; congr 1
    change (((1 / 2 : ℝ) * D : ℝ) : ℂ) *
      (Complex.I * ((((‖z - x‖ ^ 2 : ℝ) : ℂ) * (y - x) - ((‖y - x‖ ^ 2 : ℝ) : ℂ) * (z - x))) /
        ((2 * D : ℝ) : ℂ)) = _
    push_cast; field_simp [hD_c]; ring
  have hnum_eq : (((1 / 2 : ℝ) * (star (Q 1 - Q 0) * (Q 2 - Q 0)).im : ℝ) : ℂ) *
        planarCircumcenter (Q 0) (Q 1) (Q 2) +
      (((1 / 2 : ℝ) * (star (Q 2 - Q 0) * (Q 3 - Q 0)).im : ℝ) : ℂ) *
        planarCircumcenter (Q 0) (Q 2) (Q 3) =
      (((1 / 2 : ℝ) * (star (Q 2 - Q 1) * (Q 3 - Q 1)).im : ℝ) : ℂ) *
        planarCircumcenter (Q 1) (Q 2) (Q 3) +
      (((1 / 2 : ℝ) * (star (Q 3 - Q 1) * (Q 0 - Q 1)).im : ℝ) : ℂ) *
        planarCircumcenter (Q 1) (Q 3) (Q 0) := by
    rw [hterm _ _ _ hA1, hterm _ _ _ hA2, hterm _ _ _ hB1, hterm _ _ _ hB2]
    simp only [← complex_star_mul_eq_norm_sq]
    apply Complex.ext <;>
    · simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
  rw [hnum_eq, hdenom_eq]

/-- For a cyclic quadrilateral (`∀ k, dist (Q k) O = R`), `circumcenterOfMass Q = O`. -/
theorem circumcenterOfMass_eq_of_cyclic {Q : Polygon ℂ 4} {O : ℂ} {R : ℝ}
    (hcyc : ∀ k : Fin 4, dist (Q k) O = R)
    (hA1 : (star (Q 1 - Q 0) * (Q 2 - Q 0)).im ≠ 0)
    (hA2 : (star (Q 2 - Q 0) * (Q 3 - Q 0)).im ≠ 0)
    (hsum : (1 / 2 : ℝ) * (star (Q 1 - Q 0) * (Q 2 - Q 0)).im +
      (1 / 2 : ℝ) * (star (Q 2 - Q 0) * (Q 3 - Q 0)).im ≠ 0) :
    circumcenterOfMass Q = O := by
  have hcc : ∀ i j k : Fin 4, (star (Q j - Q i) * (Q k - Q i)).im ≠ 0 →
      planarCircumcenter (Q i) (Q j) (Q k) = O := by
    intro i j k hne
    set C := planarCircumcenter (Q i) (Q j) (Q k)
    obtain ⟨hdij, hdik⟩ := planarCircumcenter_dist_eq hne
    have hre_sub : ∀ p q : Fin 4, dist (Q p) C = dist (Q q) C →
        (star (Q q - Q p) * (C - O)).re = 0 := by
      intro p q hdpq
      have hnorm_p : ‖(Q p - O) - (C - O)‖ ^ 2 = ‖(Q q - O) - (C - O)‖ ^ 2 := by
        rw [show (Q p - O) - (C - O) = Q p - C by ring,
          show (Q q - O) - (C - O) = Q q - C by ring, ← Complex.dist_eq, ← Complex.dist_eq, hdpq]
      have hL := complex_norm_sub_sq (Q p - O) (C - O)
      have hR := complex_norm_sub_sq (Q q - O) (C - O)
      have hpR : ‖Q p - O‖ = R := by rw [← Complex.dist_eq, hcyc p]
      have hqR : ‖Q q - O‖ = R := by rw [← Complex.dist_eq, hcyc q]
      have h1 : (star (C - O) * (Q p - O)).re = (star (Q p - O) * (C - O)).re := by
        rw [← Complex.conj_re (star (C - O) * (Q p - O)), ← Complex.star_def, star_mul,
          star_star, mul_comm]
      have h2 : (star (C - O) * (Q q - O)).re = (star (Q q - O) * (C - O)).re := by
        rw [← Complex.conj_re (star (C - O) * (Q q - O)), ← Complex.star_def, star_mul,
          star_star, mul_comm]
      rw [hpR, h1] at hL; rw [hqR, h2] at hR
      have hre : (star ((Q q - O) - (Q p - O)) * (C - O)).re = 0 := by
        rw [star_sub, sub_mul, Complex.sub_re]; linarith
      simpa [show (Q q - O) - (Q p - O) = Q q - Q p by ring] using hre
    exact sub_eq_zero.mp (eq_zero_of_re_conj_mul_eq_zero hne (hre_sub i j hdij) (hre_sub i k hdik))
  set A₁ := (1 / 2 : ℝ) * (star (Q 1 - Q 0) * (Q 2 - Q 0)).im
  set A₂ := (1 / 2 : ℝ) * (star (Q 2 - Q 0) * (Q 3 - Q 0)).im
  change ((A₁ : ℂ) * planarCircumcenter (Q 0) (Q 1) (Q 2) +
    (A₂ : ℂ) * planarCircumcenter (Q 0) (Q 2) (Q 3)) / ((A₁ + A₂ : ℝ) : ℂ) = O
  rw [hcc 0 1 2 hA1, hcc 0 2 3 hA2]
  have hsum_c : ((A₁ + A₂ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsum
  push_cast at hsum_c ⊢; field_simp [hsum_c]

/-- Non-collinearity counterexample on the non-cyclic `tangentialTrapezoid`: the discrete harmonic
center `z* = 0`, diagonal intersection `P = (1/2) i`, and `circumcenterOfMass` (`re = -2/3`) are
not collinear. -/
theorem not_collinear_circumcenterOfMass_tangentialTrapezoid :
    let P : ℂ := ((1 / 2 : ℝ) : ℂ) * Complex.I
    let zStar : ℂ := 0
    let M : ℂ := circumcenterOfMass tangentialTrapezoid
    P ∈ line[ℝ, tangentialTrapezoid 0, tangentialTrapezoid 2] ∧
    P ∈ line[ℝ, tangentialTrapezoid 1, tangentialTrapezoid 3] ∧
    (∀ f : Fin 4 → ℝ, IsMinOn (fun z ↦ optEnergy tangentialTrapezoid z f)
      (kernel tangentialTrapezoid) zStar) ∧
    M.re = -2 / 3 ∧
    ¬ Collinear ℝ ({M, P, zStar} : Set ℂ) := by
  intro P zStar M
  have hP02 : P ∈ line[ℝ, tangentialTrapezoid 0, tangentialTrapezoid 2] := by
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]; refine ⟨3 / 4, ?_⟩
    rw [AffineMap.lineMap_apply_module, Complex.real_smul, Complex.real_smul]
    apply Complex.ext <;> simp [tangentialTrapezoid, P] <;> norm_num
  have hP13 : P ∈ line[ℝ, tangentialTrapezoid 1, tangentialTrapezoid 3] := by
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]; refine ⟨1 / 4, ?_⟩
    rw [AffineMap.lineMap_apply_module, Complex.real_smul, Complex.real_smul]
    apply Complex.ext <;> simp [tangentialTrapezoid, P] <;> norm_num
  have hMre : M.re = -2 / 3 := by
    dsimp [M, circumcenterOfMass]
    have hA1 : (1 / 2 : ℝ) * (starRingEnd ℂ (tangentialTrapezoid 1 - tangentialTrapezoid 0) *
        (tangentialTrapezoid 2 - tangentialTrapezoid 0)).im = 4 / 3 := by
      simp only [tangentialTrapezoid, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Complex.mul_im,
        Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im,
        Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
        Complex.I_re, Complex.I_im]
      norm_num
    have hA2 : (1 / 2 : ℝ) * (starRingEnd ℂ (tangentialTrapezoid 2 - tangentialTrapezoid 0) *
        (tangentialTrapezoid 3 - tangentialTrapezoid 0)).im = 4 := by
      simp only [tangentialTrapezoid, Matrix.cons_val_zero, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, Complex.mul_im,
        Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im,
        Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      norm_num
    have hdiv_re : ∀ (z : ℂ) (d : ℝ), d ≠ 0 → (z / (d : ℂ)).re = z.re / d := fun z d hd ↦ by
      rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.re_ofReal_mul]; ring
    have hc1 : planarCircumcenter (tangentialTrapezoid 0) (tangentialTrapezoid 1)
        (tangentialTrapezoid 2) = ((1 / 3 : ℝ) : ℂ) := by
      rw [planarCircumcenter]
      have hden : ((2 * (star (tangentialTrapezoid 1 - tangentialTrapezoid 0) *
          (tangentialTrapezoid 2 - tangentialTrapezoid 0)).im : ℝ) : ℂ) = ((16 / 3 : ℝ) : ℂ) := by
        congr 1; simp [tangentialTrapezoid, Complex.mul_im]; norm_num
      rw [hden, add_comm, ← eq_sub_iff_add_eq, eq_comm,
        eq_div_iff (Complex.ofReal_ne_zero.mpr (by norm_num))]
      simp only [← Complex.normSq_eq_norm_sq]
      apply Complex.ext <;>
        simp [tangentialTrapezoid, Complex.normSq_apply, Complex.mul_im, Complex.mul_re,
          Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im] <;>
        norm_num
    have hc2 : planarCircumcenter (tangentialTrapezoid 0) (tangentialTrapezoid 2)
        (tangentialTrapezoid 3) = ((-1 : ℝ) : ℂ) + ((-8 / 9 : ℝ) : ℂ) * Complex.I := by
      rw [planarCircumcenter]
      have hden : ((2 * (star (tangentialTrapezoid 2 - tangentialTrapezoid 0) *
          (tangentialTrapezoid 3 - tangentialTrapezoid 0)).im : ℝ) : ℂ) = ((16 : ℝ) : ℂ) := by
        congr 1; simp [tangentialTrapezoid, Complex.mul_im]; norm_num
      rw [hden, add_comm, ← eq_sub_iff_add_eq, eq_comm,
        eq_div_iff (Complex.ofReal_ne_zero.mpr (by norm_num))]
      simp only [← Complex.normSq_eq_norm_sq]
      apply Complex.ext <;>
        simp [tangentialTrapezoid, Complex.normSq_apply, Complex.mul_im, Complex.mul_re,
          Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im] <;>
        norm_num
    rw [hA1, hA2, hc1, hc2, show ((4 / 3 : ℝ) + 4 : ℝ) = (16 / 3 : ℝ) by norm_num,
      hdiv_re _ _ (by norm_num)]
    simp [Complex.add_re, Complex.mul_re]
    norm_num
  have hnot_col : ¬ Collinear ℝ ({M, P, zStar} : Set ℂ) := by
    intro hcol
    have hmem : M ∈ line[ℝ, zStar, P] :=
      hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) (fun h0 ↦ by
        have := congrArg Complex.im h0; simp [zStar, P] at this)
    obtain ⟨t, ht⟩ := (vadd_left_mem_affineSpan_pair (k := ℝ)).mp (vsub_vadd M zStar ▸ hmem)
    have hre_M := congrArg Complex.re ht
    simp only [vsub_eq_sub, zStar, sub_zero, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, P, Complex.mul_im, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, add_zero] at hre_M
    linarith
  exact ⟨hP02, hP13, tangentialTrapezoid_min_at_zero, hMre, hnot_col⟩

end Cyclic

end Papers.arxiv_2609_00917
