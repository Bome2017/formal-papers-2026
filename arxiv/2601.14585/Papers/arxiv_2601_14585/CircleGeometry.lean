module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoki Nakamigawa, "Star Decompositions of
   a Cyclic Polygon", arXiv:2601.14585, https://arxiv.org/abs/2601.14585. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Circle.Geodesic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine

import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic.FinCases

/-!
# Planar Circle Geometry: Determinants, Inscribed Angles, Chord Crossings, and Similarity

Helper geometric infrastructure on `Circle ⊂ ℂ` and `Metric.sphere c R ⊂ EuclideanSpace ℝ (Fin 2)`
for cyclic polygon formalizations:

- 2D signed cross product `Circle.det2` and its equivalence with `Circle.IsStrictCyclicTriple`;
- basepoint angle-offset intervals `Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo` and
  `Circle.separates_of_angleDiff_lt`;
- inscribed angle theorem `Circle.euclideanAngle_eq_angleDiff_div_two`;
- open chord intersection equivalence `Circle.separates_iff_openSegment_inter_nonempty`;
- similarity normalization `Circle.fromSphere` from arbitrary planar circles `Metric.sphere c R`
  (`0 < R`) onto `Circle`.

## Main declarations

- `Circle.det2`, `Circle.isStrictCyclicTriple_iff_det2_neg`,
  `Circle.isStrictCyclicTriple_rev_iff_det2_pos`:
  signed planar determinant and strict cyclic orientation criterion.
- `Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo`, `Circle.separates_of_angleDiff_lt`:
  angle-offset interval characterizations of strict cyclic triples and cyclic pair separation.
- `Circle.euclideanAngle_eq_angleDiff_div_two`:
  inscribed angle formula `∠ (u : ℂ) (v : ℂ) (w : ℂ) = Circle.angleDiff w u / 2`.
- `Circle.separates_iff_openSegment_inter_nonempty`:
  equivalence between `Circle.Separates` and interior chord intersection in `ℂ`.
- `Circle.fromSphere`, `Circle.fromSphere_injective`, `Circle.angle_fromSphere`:
  similarity reduction from `Metric.sphere c R` (`0 < R`) to `Circle`.

## Source correspondence

- Supports `scr2512.tex` (`arXiv:2601.14585`, Section 1):
  planar circumference normalization, edge/chord crossings within the circle, and inscribed angles.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_14585

open Set
open Real hiding exp exp_add
open scoped EuclideanGeometry RealInnerProductSpace

namespace Circle

open _root_.Circle

/-- The 2D signed cross product (determinant) of two complex numbers viewed as planar vectors. -/
def det2 (z w : ℂ) : ℝ := z.re * w.im - z.im * w.re

/-- Definitional equation for `Circle.det2`. -/
lemma det2_def (z w : ℂ) : det2 z w = z.re * w.im - z.im * w.re := rfl

@[simp, grind =] lemma det2_self (z : ℂ) : det2 z z = 0 := by simp [det2]; ring
@[simp] lemma det2_zero_left (w : ℂ) : det2 0 w = 0 := by simp [det2]
@[simp] lemma det2_zero_right (z : ℂ) : det2 z 0 = 0 := by simp [det2]

lemma det2_skew (z w : ℂ) : det2 z w = -det2 w z := by simp [det2]; ring

lemma det2_add_right (z w₁ w₂ : ℂ) : det2 z (w₁ + w₂) = det2 z w₁ + det2 z w₂ := by
  simp [det2]; ring

lemma det2_smul_right (r : ℝ) (z w : ℂ) : det2 z (r • w) = r * det2 z w := by
  simp [det2, Complex.real_smul]; ring

lemma det2_mul_circle (c : Circle) (z w : ℂ) :
    det2 ((c : ℂ) * z) ((c : ℂ) * w) = det2 z w := by
  have hc : (c : ℂ).re ^ 2 + (c : ℂ).im ^ 2 = 1 := by
    have h := c.norm_coe
    rw [Complex.norm_eq_sqrt_sq_add_sq] at h
    have hsq := congrArg (· ^ 2) h
    rw [Real.sq_sqrt (by positivity)] at hsq
    simpa using hsq
  simp only [det2, Complex.mul_re, Complex.mul_im]
  calc
    ((c : ℂ).re * z.re - (c : ℂ).im * z.im) * ((c : ℂ).re * w.im + (c : ℂ).im * w.re) -
        ((c : ℂ).re * z.im + (c : ℂ).im * z.re) * ((c : ℂ).re * w.re - (c : ℂ).im * w.im)
        = ((c : ℂ).re ^ 2 + (c : ℂ).im ^ 2) * (z.re * w.im - z.im * w.re) := by ring
    _ = z.re * w.im - z.im * w.re := by rw [hc, one_mul]

private lemma det2_exp_sub_one (θ φ : ℝ) :
    det2 ((exp θ : ℂ) - 1) ((exp φ : ℂ) - 1) =
      4 * Real.sin (θ / 2) * Real.sin (φ / 2) * Real.sin ((φ - θ) / 2) := by
  simp only [det2, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have hθ : Real.cos θ - 1 = -2 * Real.sin (θ / 2) ^ 2 := by
    have hc := Real.cos_two_mul (θ / 2)
    have hs := Real.sin_sq_add_cos_sq (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at hc
    linarith
  have hφ : Real.cos φ - 1 = -2 * Real.sin (φ / 2) ^ 2 := by
    have hc := Real.cos_two_mul (φ / 2)
    have hs := Real.sin_sq_add_cos_sq (φ / 2)
    rw [show 2 * (φ / 2) = φ by ring] at hc
    linarith
  have hsθ : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    simpa [show 2 * (θ / 2) = θ by ring] using Real.sin_two_mul (θ / 2)
  have hsφ : Real.sin φ = 2 * Real.sin (φ / 2) * Real.cos (φ / 2) := by
    simpa [show 2 * (φ / 2) = φ by ring] using Real.sin_two_mul (φ / 2)
  have hsub : (φ - θ) / 2 = φ / 2 - θ / 2 := by ring
  rw [hθ, hφ, hsθ, hsφ, hsub, Real.sin_sub]
  ring

private lemma angleDiff_eq_of_exp_mul' {x y : Circle} {θ : ℝ} (h₀ : 0 ≤ θ) (h₂ : θ < 2 * Real.pi)
    (hexp : exp θ * x = y) : angleDiff x y = θ := by
  have heq : exp (angleDiff x y) = exp θ :=
    mul_right_cancel ((exp_angleDiff_mul (x := x) (y := y)).trans hexp.symm)
  exact exp_injOn_Ico (a := 0) (b := 2 * Real.pi) (by simp)
    ⟨angleDiff_nonneg x y, angleDiff_lt_two_pi x y⟩ ⟨h₀, h₂⟩ heq

lemma angleDiff_self' (x : Circle) : angleDiff x x = 0 :=
  angleDiff_eq_of_exp_mul' le_rfl (by positivity) (by simp)

private lemma angleDiff_one_mul_left (c x y : Circle) :
    angleDiff (c * x) (c * y) = angleDiff x y :=
  angleDiff_eq_of_exp_mul' (angleDiff_nonneg x y) (angleDiff_lt_two_pi x y) <| by
    rw [← mul_assoc, mul_comm (exp (angleDiff x y)) c, mul_assoc, exp_angleDiff_mul]

lemma angleDiff_eq_sub_of_le {u a b : Circle} (hab : angleDiff u a ≤ angleDiff u b) :
    angleDiff a b = angleDiff u b - angleDiff u a := by
  have ha0 : 0 ≤ angleDiff u a := angleDiff_nonneg u a
  have hb2 : angleDiff u b < 2 * Real.pi := angleDiff_lt_two_pi u b
  refine angleDiff_eq_of_exp_mul' (by linarith) (by linarith) ?_
  calc
    exp (angleDiff u b - angleDiff u a) * a
        = exp (angleDiff u b - angleDiff u a) * (exp (angleDiff u a) * u) := by
          rw [exp_angleDiff_mul (x := u) (y := a)]
    _ = exp ((angleDiff u b - angleDiff u a) + angleDiff u a) * u := by
          rw [← mul_assoc, ← exp_add]
    _ = exp (angleDiff u b) * u := by ring_nf
    _ = b := exp_angleDiff_mul (x := u) (y := b)

lemma angleDiff_ne_of_ne {u x y : Circle} (hxy : x ≠ y) :
    angleDiff u x ≠ angleDiff u y := fun h ↦ hxy <| by
  rw [← exp_angleDiff_mul (x := u) (y := x), ← exp_angleDiff_mul (x := u) (y := y), h]

/-- Basepoint-angle interval characterization of `IsStrictCyclicTriple`: if
`angleDiff u a < angleDiff u b`, then `IsStrictCyclicTriple a x b` holds if and only if
`angleDiff u a < angleDiff u x < angleDiff u b`. -/
theorem isStrictCyclicTriple_iff_angleDiff_mem_Ioo {u a b x : Circle}
    (hab : angleDiff u a < angleDiff u b) :
    IsStrictCyclicTriple a x b ↔ angleDiff u a < angleDiff u x ∧ angleDiff u x < angleDiff u b := by
  have ha0 : 0 ≤ angleDiff u a := angleDiff_nonneg u a
  have hb2 : angleDiff u b < 2 * Real.pi := angleDiff_lt_two_pi u b
  rw [isStrictCyclicTriple_iff_angleDiff_lt, angleDiff_eq_sub_of_le hab.le]
  constructor
  · rintro ⟨hax_pos, hax_lt⟩
    have hx_angle : angleDiff u x = angleDiff u a + angleDiff a x := by
      refine angleDiff_eq_of_exp_mul' (by linarith) (by linarith) ?_
      calc
        exp (angleDiff u a + angleDiff a x) * u
            = exp (angleDiff a x) * (exp (angleDiff u a) * u) := by
              rw [add_comm, exp_add, mul_assoc]
        _ = exp (angleDiff a x) * a := by rw [exp_angleDiff_mul (x := u) (y := a)]
        _ = x := exp_angleDiff_mul (x := a) (y := x)
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hax, hxb⟩
    have hax_eq : angleDiff a x = angleDiff u x - angleDiff u a :=
      angleDiff_eq_sub_of_le hax.le
    exact ⟨by linarith, by linarith⟩

/-- Ordered-angle criterion for cyclic separation: if `a, c, b, d` have strictly increasing
counterclockwise angle offsets from a basepoint `u`, then `{a, b}` separates `{c, d}`. -/
theorem separates_of_angleDiff_lt {u a b c d : Circle}
    (hac : angleDiff u a < angleDiff u c) (hcb : angleDiff u c < angleDiff u b)
    (hbd : angleDiff u b < angleDiff u d) : Separates a b c d := by
  have h1 : IsStrictCyclicTriple a c b :=
    (isStrictCyclicTriple_iff_angleDiff_mem_Ioo (hac.trans hcb)).mpr ⟨hac, hcb⟩
  have h2 : IsStrictCyclicTriple a b d :=
    (isStrictCyclicTriple_iff_angleDiff_mem_Ioo ((hac.trans hcb).trans hbd)).mpr
      ⟨hac.trans hcb, hbd⟩
  exact separates_iff.mpr (Or.inl ⟨h1, h2.rotate⟩)

/-- A point `x : Circle` lies strictly on the right (counterclockwise arc `a → b`) of chord
`a → b` if and only if `det2 (b - a) (x - a) < 0`. -/
theorem isStrictCyclicTriple_iff_det2_neg {a x b : Circle} :
    IsStrictCyclicTriple a x b ↔ det2 ((b : ℂ) - (a : ℂ)) ((x : ℂ) - (a : ℂ)) < 0 := by
  have hrot : det2 ((b : ℂ) - (a : ℂ)) ((x : ℂ) - (a : ℂ)) =
      det2 (((a⁻¹ * b : Circle) : ℂ) - 1) (((a⁻¹ * x : Circle) : ℂ) - 1) := by
    rw [← det2_mul_circle a⁻¹]
    simp only [mul_sub, coe_mul, coe_inv]
    have ha : ((a : ℂ)⁻¹) * (a : ℂ) = 1 := inv_mul_cancel₀ a.coe_ne_zero
    simp only [ha]
  have htrip : IsStrictCyclicTriple a x b ↔ IsStrictCyclicTriple 1 (a⁻¹ * x) (a⁻¹ * b) := by
    simpa [inv_mul_cancel] using (isStrictCyclicTriple_mul_left a⁻¹ a x b).symm
  rw [htrip, hrot, isStrictCyclicTriple_iff_angleDiff_lt]
  set θ := angleDiff 1 (a⁻¹ * b)
  set φ := angleDiff 1 (a⁻¹ * x)
  have hθ_nonneg : 0 ≤ θ := angleDiff_nonneg _ _
  have hθ_lt : θ < 2 * Real.pi := angleDiff_lt_two_pi _ _
  have hφ_nonneg : 0 ≤ φ := angleDiff_nonneg _ _
  have hφ_lt : φ < 2 * Real.pi := angleDiff_lt_two_pi _ _
  have hb_eq : a⁻¹ * b = exp θ := by simpa using (exp_angleDiff_mul (x := 1) (y := a⁻¹ * b)).symm
  have hx_eq : a⁻¹ * x = exp φ := by simpa using (exp_angleDiff_mul (x := 1) (y := a⁻¹ * x)).symm
  rw [hb_eq, hx_eq, det2_exp_sub_one]
  constructor
  · rintro ⟨hφ_pos, hφθ⟩
    have hs1 : 0 < Real.sin (θ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hs2 : 0 < Real.sin (φ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hs3 : Real.sin ((φ - θ) / 2) < 0 := by
      have h := Real.sin_pos_of_pos_of_lt_pi (x := (θ - φ) / 2) (by linarith) (by linarith)
      rwa [show (φ - θ) / 2 = -((θ - φ) / 2) by ring, Real.sin_neg, neg_lt_zero]
    have hmul : 0 < 4 * Real.sin (θ / 2) * Real.sin (φ / 2) := by positivity
    nlinarith
  · intro hneg
    have hθ_pos : 0 < θ := by
      by_contra hle
      have h0 : θ = 0 := le_antisymm (not_lt.mp hle) hθ_nonneg
      simp [h0] at hneg
    have hφ_pos : 0 < φ := by
      by_contra hle
      have h0 : φ = 0 := le_antisymm (not_lt.mp hle) hφ_nonneg
      simp [h0] at hneg
    have hs1 : 0 < Real.sin (θ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hs2 : 0 < Real.sin (φ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hs3 : Real.sin ((φ - θ) / 2) < 0 := by
      by_contra hge
      have hge' : 0 ≤ Real.sin ((φ - θ) / 2) := not_lt.mp hge
      have : 0 ≤ 4 * Real.sin (θ / 2) * Real.sin (φ / 2) * Real.sin ((φ - θ) / 2) := by positivity
      linarith
    refine ⟨hφ_pos, ?_⟩
    by_contra hge
    have hle : θ ≤ φ := not_lt.mp hge
    have hs3' : 0 ≤ Real.sin ((φ - θ) / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    linarith

/-- A point `x : Circle` lies strictly on the left (`IsStrictCyclicTriple b x a`) of chord
`a → b` if and only if `0 < det2 (b - a) (x - a)`. -/
theorem isStrictCyclicTriple_rev_iff_det2_pos {a x b : Circle} :
    IsStrictCyclicTriple b x a ↔ 0 < det2 ((b : ℂ) - (a : ℂ)) ((x : ℂ) - (a : ℂ)) := by
  rw [isStrictCyclicTriple_iff_det2_neg]
  have h1 : det2 ((a : ℂ) - (b : ℂ)) ((x : ℂ) - (b : ℂ)) =
      -det2 ((b : ℂ) - (a : ℂ)) ((x : ℂ) - (a : ℂ)) := by
    simp only [det2, Complex.sub_re, Complex.sub_im]; ring
  rw [h1, neg_lt_zero]

/-- **Inscribed angle theorem on `Circle`**: if `IsStrictCyclicTriple u v w`, then the Euclidean
unoriented angle `∠ (u : ℂ) (v : ℂ) (w : ℂ)` equals `Circle.angleDiff w u / 2`. -/
theorem euclideanAngle_eq_angleDiff_div_two {u v w : Circle} (h : IsStrictCyclicTriple u v w) :
    ∠ (u : ℂ) (v : ℂ) (w : ℂ) = angleDiff w u / 2 := by
  have hrot : ∠ (u : ℂ) (v : ℂ) (w : ℂ) =
      ∠ ((v⁻¹ * u : Circle) : ℂ) (1 : ℂ) ((v⁻¹ * w : Circle) : ℂ) := by
    simp only [EuclideanGeometry.angle, InnerProductGeometry.angle, vsub_eq_sub]
    have hu : ((v⁻¹ * u : Circle) : ℂ) - 1 = (v⁻¹ : ℂ) * ((u : ℂ) - (v : ℂ)) := by
      simp [mul_sub]
    have hw : ((v⁻¹ * w : Circle) : ℂ) - 1 = (v⁻¹ : ℂ) * ((w : ℂ) - (v : ℂ)) := by
      simp [mul_sub]
    rw [hu, hw]
    have hnorm (z : ℂ) : ‖(v⁻¹ : ℂ) * z‖ = ‖z‖ := by simp
    have hinner (z₁ z₂ : ℂ) :
        ⟪(v⁻¹ : ℂ) * z₁, (v⁻¹ : ℂ) * z₂⟫ = ⟪z₁, z₂⟫ := by
      have hv : (v⁻¹ : ℂ).re ^ 2 + (v⁻¹ : ℂ).im ^ 2 = 1 := by
        have hnv := v⁻¹.norm_coe
        rw [Complex.norm_eq_sqrt_sq_add_sq] at hnv
        have hsq := congrArg (· ^ 2) hnv
        rw [Real.sq_sqrt (by positivity)] at hsq
        simpa using hsq
      simp only [Complex.inner, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      calc
        ((v⁻¹ : ℂ).re * z₂.re - (v⁻¹ : ℂ).im * z₂.im) *
            ((v⁻¹ : ℂ).re * z₁.re - (v⁻¹ : ℂ).im * z₁.im) -
            ((v⁻¹ : ℂ).re * z₂.im + (v⁻¹ : ℂ).im * z₂.re) *
            (-((v⁻¹ : ℂ).re * z₁.im + (v⁻¹ : ℂ).im * z₁.re))
            = ((v⁻¹ : ℂ).re ^ 2 + (v⁻¹ : ℂ).im ^ 2) *
                (z₂.re * z₁.re + z₂.im * z₁.im) := by ring
        _ = z₂.re * z₁.re - z₂.im * (-z₁.im) := by rw [hv, one_mul]; ring
    rw [hinner, hnorm, hnorm]
  rw [hrot]
  have htrip : IsStrictCyclicTriple 1 (v⁻¹ * w) (v⁻¹ * u) := by
    have hmv := (isStrictCyclicTriple_mul_left v⁻¹ u v w).mpr h
    simpa [inv_mul_cancel] using hmv.rotate
  set θ₁ := angleDiff 1 (v⁻¹ * w)
  set θ₂ := angleDiff 1 (v⁻¹ * u)
  obtain ⟨hθ₁_pos, hθ₁₂⟩ := isStrictCyclicTriple_iff_angleDiff_lt.mp htrip
  have hθ₂_lt : θ₂ < 2 * Real.pi := angleDiff_lt_two_pi _ _
  have hw_eq : v⁻¹ * w = exp θ₁ := by simpa using (exp_angleDiff_mul (x := 1) (y := v⁻¹ * w)).symm
  have hu_eq : v⁻¹ * u = exp θ₂ := by simpa using (exp_angleDiff_mul (x := 1) (y := v⁻¹ * u)).symm
  have hadiff : angleDiff w u = θ₂ - θ₁ := by
    rw [← angleDiff_one_mul_left v⁻¹ w u, hw_eq, hu_eq]
    exact angleDiff_eq_of_exp_mul' (by linarith) (by linarith) <| by
      rw [← exp_add]; congr 1; ring
  rw [hadiff, hw_eq, hu_eq]
  simp only [EuclideanGeometry.angle, InnerProductGeometry.angle, vsub_eq_sub]
  have hs₁ : 0 < Real.sin (θ₁ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs₂ : 0 < Real.sin (θ₂ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hnorm_exp (t : ℝ) (ht0 : 0 < t) (htπ : t < 2 * Real.pi) :
      ‖(exp t : ℂ) - 1‖ = 2 * Real.sin (t / 2) := by
    have hs : 0 < Real.sin (t / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, coe_exp,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, sub_zero]
    have hsq : (Real.cos t - 1) ^ 2 + Real.sin t ^ 2 = (2 * Real.sin (t / 2)) ^ 2 := by
      have hc := Real.cos_two_mul (t / 2)
      rw [show 2 * (t / 2) = t by ring] at hc
      have hsc := Real.sin_sq_add_cos_sq (t / 2)
      have hsin : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
        simpa [show 2 * (t / 2) = t by ring] using Real.sin_two_mul (t / 2)
      rw [hc, hsin]
      nlinarith
    rw [hsq, Real.sqrt_sq (by linarith)]
  have hinner_exp :
      ⟪(exp θ₂ : ℂ) - 1, (exp θ₁ : ℂ) - 1⟫ =
        4 * Real.sin (θ₂ / 2) * Real.sin (θ₁ / 2) * Real.cos ((θ₂ - θ₁) / 2) := by
    simp only [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    have hc1 := Real.cos_two_mul (θ₁ / 2)
    have hsc1 := Real.sin_sq_add_cos_sq (θ₁ / 2)
    rw [show 2 * (θ₁ / 2) = θ₁ by ring] at hc1
    have hc2 := Real.cos_two_mul (θ₂ / 2)
    have hsc2 := Real.sin_sq_add_cos_sq (θ₂ / 2)
    rw [show 2 * (θ₂ / 2) = θ₂ by ring] at hc2
    have hs1' : Real.sin θ₁ = 2 * Real.sin (θ₁ / 2) * Real.cos (θ₁ / 2) := by
      simpa [show 2 * (θ₁ / 2) = θ₁ by ring] using Real.sin_two_mul (θ₁ / 2)
    have hs2' : Real.sin θ₂ = 2 * Real.sin (θ₂ / 2) * Real.cos (θ₂ / 2) := by
      simpa [show 2 * (θ₂ / 2) = θ₂ by ring] using Real.sin_two_mul (θ₂ / 2)
    have hsub : (θ₂ - θ₁) / 2 = θ₂ / 2 - θ₁ / 2 := by ring
    rw [hsub, Real.cos_sub, show Real.cos θ₁ - 1 = -2 * Real.sin (θ₁ / 2) ^ 2 by linarith,
      show Real.cos θ₂ - 1 = -2 * Real.sin (θ₂ / 2) ^ 2 by linarith, hs1', hs2']
    ring
  rw [hinner_exp, hnorm_exp θ₂ (hθ₁_pos.trans hθ₁₂) hθ₂_lt, hnorm_exp θ₁ hθ₁_pos (by linarith)]
  have hdiv :
      4 * Real.sin (θ₂ / 2) * Real.sin (θ₁ / 2) * Real.cos ((θ₂ - θ₁) / 2) /
          (2 * Real.sin (θ₂ / 2) * (2 * Real.sin (θ₁ / 2))) =
        Real.cos ((θ₂ - θ₁) / 2) := by
    field_simp [hs₁.ne', hs₂.ne']
    ring
  rw [hdiv, Real.arccos_cos (by linarith) (by linarith)]

private lemma det2_cramer_point (a b c d : ℂ) (hv : det2 (d - c) (b - a) ≠ 0) :
    let u := b - a
    let v := d - c
    let t := det2 (a - c) v / det2 v u
    let s := det2 (a - c) u / det2 v u
    (1 - t) • a + t • b = (1 - s) • c + s • d := by
  intro u v t s
  have h1 : (1 - t) • a + t • b = a + t • u := by simp only [u]; module
  have h2 : (1 - s) • c + s • d = c + s • v := by simp only [v]; module
  rw [h1, h2]
  apply Complex.ext
  · have hre : ((a.re + t * u.re) - (c.re + s * v.re)) * det2 v u = 0 := by
      have ht : t * det2 v u = det2 (a - c) v := div_mul_cancel₀ _ hv
      have hs : s * det2 v u = det2 (a - c) u := div_mul_cancel₀ _ hv
      calc
        ((a.re + t * u.re) - (c.re + s * v.re)) * det2 v u
            = (a.re - c.re) * det2 v u + (t * det2 v u) * u.re - (s * det2 v u) * v.re := by ring
        _ = (a.re - c.re) * det2 v u + det2 (a - c) v * u.re - det2 (a - c) u * v.re := by
            rw [ht, hs]
        _ = 0 := by simp [u, v, det2]; ring
    have heq : a.re + t * u.re - (c.re + s * v.re) = 0 :=
      (mul_eq_zero.mp hre).resolve_right hv
    simpa [Complex.real_smul] using sub_eq_zero.mp heq
  · have him : ((a.im + t * u.im) - (c.im + s * v.im)) * det2 v u = 0 := by
      have ht : t * det2 v u = det2 (a - c) v := div_mul_cancel₀ _ hv
      have hs : s * det2 v u = det2 (a - c) u := div_mul_cancel₀ _ hv
      calc
        ((a.im + t * u.im) - (c.im + s * v.im)) * det2 v u
            = (a.im - c.im) * det2 v u + (t * det2 v u) * u.im - (s * det2 v u) * v.im := by ring
        _ = (a.im - c.im) * det2 v u + det2 (a - c) v * u.im - det2 (a - c) u * v.im := by
            rw [ht, hs]
        _ = 0 := by simp [u, v, det2]; ring
    have heq : a.im + t * u.im - (c.im + s * v.im) = 0 :=
      (mul_eq_zero.mp him).resolve_right hv
    simpa [Complex.real_smul] using sub_eq_zero.mp heq

/-- Two disjoint-endpoint chords `a b` and `c d` on `Circle` intersect in their open segments
within the complex plane if and only if `{a, b}` cyclically separates `{c, d}` on `Circle`. -/
theorem separates_iff_openSegment_inter_nonempty {a b c d : Circle}
    (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    Separates a b c d ↔
      (openSegment ℝ (a : ℂ) (b : ℂ) ∩ openSegment ℝ (c : ℂ) (d : ℂ)).Nonempty := by
  have hdet_ne : ∀ x y z : Circle, x ≠ y → y ≠ z → z ≠ x →
      det2 ((y : ℂ) - x) ((z : ℂ) - x) ≠ 0 := by
    intro x y z hxy hyz hzx h0
    rcases isStrictCyclicTriple_or_swap_of_ne hxy hyz hzx with h | h
    · rw [isStrictCyclicTriple_iff_det2_neg] at h
      simp only [det2, Complex.sub_re, Complex.sub_im] at h0 h
      linarith
    · rw [isStrictCyclicTriple_rev_iff_det2_pos] at h
      simp only [det2, Complex.sub_re, Complex.sub_im] at h0 h
      linarith
  have hc_ne : det2 ((b : ℂ) - a) ((c : ℂ) - a) ≠ 0 := hdet_ne a b c hab hbc hac.symm
  have hd_ne : det2 ((b : ℂ) - a) ((d : ℂ) - a) ≠ 0 := hdet_ne a b d hab hbd had.symm
  have ha_ne : det2 ((d : ℂ) - c) ((a : ℂ) - c) ≠ 0 := hdet_ne c d a hcd had.symm hac
  have hb_ne : det2 ((d : ℂ) - c) ((b : ℂ) - c) ≠ 0 := hdet_ne c d b hcd hbd.symm hbc
  constructor
  · intro hsep
    have hc_opp_d :
        det2 ((b : ℂ) - a) ((c : ℂ) - a) * det2 ((b : ℂ) - a) ((d : ℂ) - a) < 0 := by
      rcases separates_iff.mp hsep with ⟨hacb, hbda⟩ | ⟨hadb, hbca⟩
      · rw [isStrictCyclicTriple_iff_det2_neg] at hacb
        rw [isStrictCyclicTriple_rev_iff_det2_pos] at hbda
        exact mul_neg_of_neg_of_pos hacb hbda
      · rw [isStrictCyclicTriple_iff_det2_neg] at hadb
        rw [isStrictCyclicTriple_rev_iff_det2_pos] at hbca
        exact mul_neg_of_pos_of_neg hbca hadb
    have ha_opp_b :
        det2 ((d : ℂ) - c) ((a : ℂ) - c) * det2 ((d : ℂ) - c) ((b : ℂ) - c) < 0 := by
      rcases separates_iff.mp ((separates_comm a b c d).mp hsep) with
        ⟨hcad, hdbc⟩ | ⟨hcbd, hdac⟩
      · rw [isStrictCyclicTriple_iff_det2_neg] at hcad
        rw [isStrictCyclicTriple_rev_iff_det2_pos] at hdbc
        exact mul_neg_of_neg_of_pos hcad hdbc
      · rw [isStrictCyclicTriple_iff_det2_neg] at hcbd
        rw [isStrictCyclicTriple_rev_iff_det2_pos] at hdac
        exact mul_neg_of_pos_of_neg hdac hcbd
    set u : ℂ := (b : ℂ) - a
    set v : ℂ := (d : ℂ) - c
    have huv_eq : det2 u v = det2 u ((d : ℂ) - a) - det2 u ((c : ℂ) - a) := by
      simp only [u, v, det2, Complex.sub_re, Complex.sub_im]; ring
    have huv_ne : det2 u v ≠ 0 := by
      intro h0
      have heq : det2 u ((d : ℂ) - a) = det2 u ((c : ℂ) - a) := by linarith
      rw [heq] at hc_opp_d
      linarith [sq_nonneg (det2 u ((c : ℂ) - a))]
    have hv_ne : det2 v u ≠ 0 := by rw [det2_skew]; exact neg_ne_zero.mpr huv_ne
    have hvu_eq : det2 v u = det2 v ((b : ℂ) - c) - det2 v ((a : ℂ) - c) := by
      simp only [u, v, det2, Complex.sub_re, Complex.sub_im]; ring
    set t : ℝ := det2 ((a : ℂ) - c) v / det2 v u
    set s : ℝ := det2 ((a : ℂ) - c) u / det2 v u
    have hdet_ca_v : det2 ((a : ℂ) - c) v = -det2 v ((a : ℂ) - c) := det2_skew _ _
    have hdet_ca_u : det2 ((a : ℂ) - c) u = det2 u ((c : ℂ) - a) := by
      simp only [u, det2, Complex.sub_re, Complex.sub_im]; ring
    have ht_pos : 0 < t := by
      dsimp only [t]
      rw [hdet_ca_v, hvu_eq]
      rcases lt_or_gt_of_ne ha_ne with ha_neg | ha_pos
      · have hb_pos : 0 < det2 v ((b : ℂ) - c) := by nlinarith
        exact div_pos (by linarith) (by linarith)
      · have hb_neg : det2 v ((b : ℂ) - c) < 0 := by nlinarith
        exact div_pos_of_neg_of_neg (by linarith) (by linarith)
    have ht_lt : t < 1 := by
      dsimp only [t]
      rw [hdet_ca_v, hvu_eq]
      rcases lt_or_gt_of_ne ha_ne with ha_neg | ha_pos
      · have hb_pos : 0 < det2 v ((b : ℂ) - c) := by nlinarith
        rw [div_lt_one (by linarith)]; linarith
      · have hb_neg : det2 v ((b : ℂ) - c) < 0 := by nlinarith
        rw [div_lt_one_of_neg (by linarith)]; linarith
    have hs_pos : 0 < s := by
      dsimp only [s]
      rw [hdet_ca_u, det2_skew v u, huv_eq]
      rcases lt_or_gt_of_ne hc_ne with hc_neg | hc_pos
      · have hd_pos : 0 < det2 u ((d : ℂ) - a) := by nlinarith
        exact div_pos_of_neg_of_neg hc_neg (by linarith)
      · have hd_neg : det2 u ((d : ℂ) - a) < 0 := by nlinarith
        exact div_pos hc_pos (by linarith)
    have hs_lt : s < 1 := by
      dsimp only [s]
      rw [hdet_ca_u, det2_skew v u, huv_eq]
      rcases lt_or_gt_of_ne hc_ne with hc_neg | hc_pos
      · have hd_pos : 0 < det2 u ((d : ℂ) - a) := by nlinarith
        rw [div_lt_one_of_neg (by linarith)]; linarith
      · have hd_neg : det2 u ((d : ℂ) - a) < 0 := by nlinarith
        rw [div_lt_one (by linarith)]; linarith
    have hpt_eq : (1 - t) • (a : ℂ) + t • (b : ℂ) = (1 - s) • (c : ℂ) + s • (d : ℂ) :=
      det2_cramer_point (a : ℂ) (b : ℂ) (c : ℂ) (d : ℂ) hv_ne
    refine ⟨(1 - t) • (a : ℂ) + t • (b : ℂ), ?_, ?_⟩
    · exact ⟨1 - t, t, sub_pos.mpr ht_lt, ht_pos, sub_add_cancel _ _, rfl⟩
    · rw [hpt_eq]
      exact ⟨1 - s, s, sub_pos.mpr hs_lt, hs_pos, sub_add_cancel _ _, rfl⟩
  · rintro ⟨p, ⟨t₁, t₂, ht₁, ht₂, ht12, hp₁⟩, ⟨s₁, s₂, hs₁, hs₂, hs12, hp₂⟩⟩
    have hline_ab : det2 ((b : ℂ) - a) (p - a) = 0 := by
      rw [← hp₁]
      have hpa : t₁ • (a : ℂ) + t₂ • (b : ℂ) - a = t₂ • ((b : ℂ) - a) := by
        have ht1' : t₁ = 1 - t₂ := by linarith
        rw [ht1']; module
      rw [hpa, det2_smul_right, det2_self, mul_zero]
    have hrel_ab : s₁ * det2 ((b : ℂ) - a) ((c : ℂ) - a) +
        s₂ * det2 ((b : ℂ) - a) ((d : ℂ) - a) = 0 := by
      have hsub : s₁ • ((c : ℂ) - a) + s₂ • ((d : ℂ) - a) = p - a := by
        rw [← hp₂]
        calc
          s₁ • ((c : ℂ) - a) + s₂ • ((d : ℂ) - a) =
              (s₁ • (c : ℂ) + s₂ • (d : ℂ)) - (s₁ + s₂) • (a : ℂ) := by module
          _ = s₁ • (c : ℂ) + s₂ • (d : ℂ) - a := by rw [hs12, one_smul]
      have h0 : det2 ((b : ℂ) - a) (s₁ • ((c : ℂ) - a) + s₂ • ((d : ℂ) - a)) = 0 :=
        hsub.symm ▸ hline_ab
      rwa [det2_add_right, det2_smul_right, det2_smul_right] at h0
    rw [separates_iff]
    rcases lt_or_gt_of_ne hc_ne with hc_neg | hc_pos
    · have hd_pos : 0 < det2 ((b : ℂ) - a) ((d : ℂ) - a) := by nlinarith
      exact Or.inl ⟨isStrictCyclicTriple_iff_det2_neg.mpr hc_neg,
        isStrictCyclicTriple_rev_iff_det2_pos.mpr hd_pos⟩
    · have hd_neg : det2 ((b : ℂ) - a) ((d : ℂ) - a) < 0 := by nlinarith
      exact Or.inr ⟨isStrictCyclicTriple_iff_det2_neg.mpr hd_neg,
        isStrictCyclicTriple_rev_iff_det2_pos.mpr hc_pos⟩

/-- Similarity normalization mapping a Euclidean planar circle `Metric.sphere c R` (`0 < R`)
onto the unit circle `Circle`. -/
noncomputable def fromSphere (c : EuclideanSpace ℝ (Fin 2)) {R : ℝ} (hR : 0 < R)
    (p : Metric.sphere c R) : Circle :=
  ⟨(⟨(R⁻¹ • ((p : EuclideanSpace ℝ (Fin 2)) - c)).ofLp 0,
     (R⁻¹ • ((p : EuclideanSpace ℝ (Fin 2)) - c)).ofLp 1⟩ : ℂ), by
    have hnorm : ‖(p : EuclideanSpace ℝ (Fin 2)) - c‖ = R := by
      simpa [dist_eq_norm] using Metric.mem_sphere.mp p.2
    have hnorm_sq : ((p : EuclideanSpace ℝ (Fin 2)).ofLp 0 - c.ofLp 0) ^ 2 +
        ((p : EuclideanSpace ℝ (Fin 2)).ofLp 1 - c.ofLp 1) ^ 2 = R ^ 2 := by
      have he := congrArg (· ^ 2) hnorm
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at he
      simpa [Real.norm_eq_abs, sq_abs] using he
    have hsq : ((R⁻¹ • ((p : EuclideanSpace ℝ (Fin 2)) - c)).ofLp 0) ^ 2 +
        ((R⁻¹ • ((p : EuclideanSpace ℝ (Fin 2)) - c)).ofLp 1) ^ 2 = 1 := by
      simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      calc
        (R⁻¹ * ((p : EuclideanSpace ℝ (Fin 2)).ofLp 0 - c.ofLp 0)) ^ 2 +
            (R⁻¹ * ((p : EuclideanSpace ℝ (Fin 2)).ofLp 1 - c.ofLp 1)) ^ 2
            = R⁻¹ ^ 2 * (((p : EuclideanSpace ℝ (Fin 2)).ofLp 0 - c.ofLp 0) ^ 2 +
                ((p : EuclideanSpace ℝ (Fin 2)).ofLp 1 - c.ofLp 1) ^ 2) := by ring
        _ = (R ^ 2)⁻¹ * R ^ 2 := by rw [hnorm_sq, inv_pow]
        _ = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hR.ne')
    refine mem_sphere_zero_iff_norm.mpr ?_
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    dsimp only
    rw [hsq, Real.sqrt_one]⟩

/-- Definitional equation for `Circle.fromSphere`. -/
lemma fromSphere_def (c : EuclideanSpace ℝ (Fin 2)) {R : ℝ} (hR : 0 < R)
    (p : Metric.sphere c R) :
    (fromSphere c hR p : ℂ) =
      (⟨(R⁻¹ • ((p : EuclideanSpace ℝ (Fin 2)) - c)).ofLp 0,
        (R⁻¹ • ((p : EuclideanSpace ℝ (Fin 2)) - c)).ofLp 1⟩ : ℂ) := rfl

/-- `Circle.fromSphere` is injective. -/
theorem fromSphere_injective (c : EuclideanSpace ℝ (Fin 2)) {R : ℝ} (hR : 0 < R) :
    Function.Injective (fromSphere c hR) := by
  intro p q hpq
  have hre := congrArg (fun z : Circle ↦ (z : ℂ).re) hpq
  have him := congrArg (fun z : Circle ↦ (z : ℂ).im) hpq
  simp only [fromSphere_def] at hre him
  have hv : R⁻¹ • ((p : EuclideanSpace ℝ (Fin 2)) - c) =
      R⁻¹ • ((q : EuclideanSpace ℝ (Fin 2)) - c) := by
    ext i
    fin_cases i
    · exact hre
    · exact him
  have hv' := smul_right_injective (EuclideanSpace ℝ (Fin 2)) (inv_ne_zero hR.ne') hv
  exact Subtype.ext (sub_left_injective hv')

/-- `Circle.fromSphere` preserves Euclidean angles between triples of points on the circle. -/
theorem angle_fromSphere (c : EuclideanSpace ℝ (Fin 2)) {R : ℝ} (hR : 0 < R)
    (p q r : Metric.sphere c R) :
    ∠ (fromSphere c hR p : ℂ) (fromSphere c hR q : ℂ) (fromSphere c hR r : ℂ) =
      ∠ (p : EuclideanSpace ℝ (Fin 2)) (q : EuclideanSpace ℝ (Fin 2))
        (r : EuclideanSpace ℝ (Fin 2)) := by
  have hmap (x : Metric.sphere c R) :
      ((fromSphere c hR x : ℂ) - (fromSphere c hR q : ℂ)) =
        (⟨(R⁻¹ • ((x : EuclideanSpace ℝ (Fin 2)) - (q : EuclideanSpace ℝ (Fin 2)))).ofLp 0,
          (R⁻¹ • ((x : EuclideanSpace ℝ (Fin 2)) -
            (q : EuclideanSpace ℝ (Fin 2)))).ofLp 1⟩ : ℂ) := by
    apply Complex.ext <;> simp [fromSphere_def, smul_sub]
  have hinner (v w : EuclideanSpace ℝ (Fin 2)) :
      ⟪(⟨v.ofLp 0, v.ofLp 1⟩ : ℂ), (⟨w.ofLp 0, w.ofLp 1⟩ : ℂ)⟫ = ⟪v, w⟫ := by
    simp only [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, star_trivial]
    ring
  have hnorm (v : EuclideanSpace ℝ (Fin 2)) :
      ‖(⟨v.ofLp 0, v.ofLp 1⟩ : ℂ)‖ = ‖v‖ := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs]
  rw [EuclideanGeometry.angle, EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub,
    vsub_eq_sub, vsub_eq_sub, hmap, hmap]
  calc
    InnerProductGeometry.angle
        (⟨(R⁻¹ • ((p : EuclideanSpace ℝ (Fin 2)) - q)).ofLp 0,
          (R⁻¹ • ((p : EuclideanSpace ℝ (Fin 2)) - q)).ofLp 1⟩ : ℂ)
        (⟨(R⁻¹ • ((r : EuclideanSpace ℝ (Fin 2)) - q)).ofLp 0,
          (R⁻¹ • ((r : EuclideanSpace ℝ (Fin 2)) - q)).ofLp 1⟩ : ℂ)
        = Real.arccos (⟪R⁻¹ • ((p : EuclideanSpace ℝ (Fin 2)) - q),
            R⁻¹ • ((r : EuclideanSpace ℝ (Fin 2)) - q)⟫ /
            (‖R⁻¹ • ((p : EuclideanSpace ℝ (Fin 2)) - q)‖ *
             ‖R⁻¹ • ((r : EuclideanSpace ℝ (Fin 2)) - q)‖)) := by
          simp only [InnerProductGeometry.angle, hinner, hnorm]
    _ = InnerProductGeometry.angle
          (R⁻¹ • ((p : EuclideanSpace ℝ (Fin 2)) - q))
          (R⁻¹ • ((r : EuclideanSpace ℝ (Fin 2)) - q)) := rfl
    _ = InnerProductGeometry.angle ((p : EuclideanSpace ℝ (Fin 2)) - q)
          ((r : EuclideanSpace ℝ (Fin 2)) - q) := by
          rw [InnerProductGeometry.angle_smul_left_of_pos _ _ (inv_pos.mpr hR),
            InnerProductGeometry.angle_smul_right_of_pos _ _ (inv_pos.mpr hR)]

end Circle

end Papers.arxiv_2601_14585
