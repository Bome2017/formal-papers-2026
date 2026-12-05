module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hua-Lin Huang, Yiming Liu, Yilun Tang, "On
   the Real Waring Rank of a Biharmonic Form", arXiv:2610.17565,
   https://arxiv.org/abs/2610.17565. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.UnivalentDistortion.BoundaryUnivalence
public import PaperLib.Topology.JordanCurve.Enclosure
public import Papers.arxiv_2610_17565.CycloidInterior
public import TauCeti.Analysis.Contour.Winding.Number.Basic
public import TauCeti.Topology.JordanCurve.Basic

import PaperLib.Analysis.Polynomial.RootLocation
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.FieldTheory.IsAlgClosed.Basic
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
import TauCeti.Analysis.Contour.Winding.LocallyConstant
import TauCeti.Analysis.Contour.Winding.Number.Scale
import TauCeti.Analysis.Contour.Winding.Number.Translate
import TauCeti.Analysis.Contour.Winding.UnboundedComponent

/-!
# Jordan Curve Topology, Winding Numbers, and Cycloidal Region Identification

Formalizes Section 3.2 (`\label{theorem:region-er-hr}` and the degenerate `r = 2` remark) of
*On the Real Waring Rank of a Biharmonic Form* (`arXiv:2610.17565`,
`documents/section-03.tex`) together with winding-number
characterizations of the bounded and unbounded components of the cycloidal curves under standard
Lean axioms.

## Main declarations

- Jordan curves & circle injectivity (`epicycloidSphere_injOn`, `epicycloidParam_injOn_circle`,
  `isJordanCurve_epicycloidCurve`, `hypocycloidSphere_injOn`, `hypocycloidParam_injOn_circle`,
  `isJordanCurve_hypocycloidCurve`).
- Winding numbers & origin enclosure (`windingNumber_epicycloidParam_eq_unitCircle`,
  `unitCircleWindingNumber_hypocycloidPoly_eq`, `windingNumber_epicycloidParam_zero`,
  `zero_mem_jordanInside_epicycloidCurve`, `windingNumber_hypocycloidParam_zero`,
  `zero_mem_jordanInside_hypocycloidCurve`, and interior/exterior winding-number theorems).
- Region identification (`regionE_eq_jordanInside_union_curve`, `interior_regionE_eq_jordanInside`,
  `regionEDist_eq_jordanInside`, `regionH_eq_jordanInside_union_curve`,
  `interior_regionH_eq_jordanInside`, `regionHDist_eq_jordanInside`) and `r = 2` degeneration
  (`hypocycloidCurve_two_eq_Icc`, `regionH_two_eq_Icc`, `regionHDist_two_eq_Ioo`).

## Source correspondence

`documents/section-03.tex` (`arXiv:2610.17565`):
- Section 3.2 Jordan curve claims, `\label{theorem:region-er-hr}`, and the `r = 2` remark.
- `\label{remark:crit-windnum}` (`section-04.tex`): winding-number formulas.
  Explicit lower bounds (`2 ≤ r`, `3 ≤ r`) match the standing assumptions of Section 3.
-/

public section

namespace Papers.arxiv_2610_17565

open Filter Function Metric Set
open scoped Topology

/-! ### 1. Unit-Circle, Periodicity, and Regularity Helpers -/

private lemma eq_one_of_norm_eq_one_of_re_eq_one {z : ℂ} (hnorm : ‖z‖ = 1)
    (hre : z.re = 1) : z = 1 := by
  have hns : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, hnorm, one_pow]
  rw [Complex.normSq_apply, hre, one_mul] at hns
  exact Complex.ext hre (mul_self_eq_zero.mp (by linarith))

private lemma eq_one_of_sum_range_eq_card {n : ℕ} {f : ℕ → ℂ}
    (hnorm : ∀ k ∈ Finset.range n, ‖f k‖ = 1) (hsum : ∑ k ∈ Finset.range n, f k = n) :
    ∀ k ∈ Finset.range n, f k = 1 := by
  have hre_sum : ∑ k ∈ Finset.range n, (1 - (f k).re) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      ← Complex.re_sum, hsum]; simp
  have hnonneg : ∀ k ∈ Finset.range n, 0 ≤ 1 - (f k).re := fun k hk ↦
    sub_nonneg.mpr (by simpa [hnorm k hk] using Complex.re_le_norm (f k))
  intro k hk
  exact eq_one_of_norm_eq_one_of_re_eq_one (hnorm k hk)
    (by linarith [(Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hre_sum k hk])

private lemma exp_I_arg_eq_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    Complex.exp (Complex.I * Complex.arg z) = z := by
  let c : Circle := ⟨z, mem_sphere_zero_iff_norm.2 hz⟩
  simpa [c, Circle.coe_exp, mul_comm] using congrArg Subtype.val (Circle.exp_arg c)

private lemma exp_I_mul_nat_periodic (k : ℕ) (t : ℝ) :
    Complex.exp (Complex.I * (k : ℂ) * ↑(t + 2 * Real.pi)) =
      Complex.exp (Complex.I * (k : ℂ) * t) := by
  push_cast
  rw [mul_add, Complex.exp_add,
    show Complex.I * (k : ℂ) * (2 * ↑Real.pi) = ↑k * (2 * ↑Real.pi * Complex.I) by ring,
    Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]

private lemma epicycloidParam_periodic (r : ℕ) :
    Periodic (epicycloidParam r) (2 * Real.pi) := fun t ↦ by
  have h1 := exp_I_mul_nat_periodic 1 t
  have h2 := exp_I_mul_nat_periodic (r + 1) t
  simp only [Nat.cast_one, mul_one, Nat.cast_add] at h1 h2
  simp only [epicycloidParam_apply]; rw [h1, h2]

private lemma hypocycloidParam_periodic (r : ℕ) :
    Periodic (hypocycloidParam r) (2 * Real.pi) := fun t ↦ by
  simp only [hypocycloidParam_apply]
  have h1 := exp_I_mul_nat_periodic 1 t
  simp only [Nat.cast_one, mul_one] at h1
  simp only [Complex.exp_neg, h1, exp_I_mul_nat_periodic]

private lemma image_uIcc_neg_pi_of_periodic {γ : ℝ → ℂ} (hper : Periodic γ (2 * Real.pi)) :
    γ '' uIcc (-Real.pi) Real.pi = range γ := by
  rw [uIcc_of_le (by linarith [Real.pi_pos])]
  simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring] using
    hper.image_Icc Real.two_pi_pos (-Real.pi)

private lemma neg_pi_eq_pi_of_periodic {γ : ℝ → ℂ} (hper : Periodic γ (2 * Real.pi)) :
    γ (-Real.pi) = γ Real.pi := by
  simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring] using (hper (-Real.pi)).symm

private lemma contDiff_exp_I_mul_const (c : ℂ) :
    ContDiff ℝ 1 (fun t : ℝ ↦ Complex.exp (c * t)) :=
  ((Complex.contDiff_exp (n := 1) : ContDiff ℂ 1 Complex.exp).restrict_scalars ℝ).comp
    (contDiff_const.mul Complex.ofRealCLM.contDiff)

private lemma contDiff_epicycloidParam (r : ℕ) : ContDiff ℝ 1 (epicycloidParam r) := by
  rw [epicycloidParam_def]
  exact (contDiff_const.mul (contDiff_exp_I_mul_const Complex.I)).sub
    (contDiff_exp_I_mul_const (Complex.I * ((r : ℂ) + 1)))

private lemma contDiff_hypocycloidParam (r : ℕ) : ContDiff ℝ 1 (hypocycloidParam r) := by
  rw [hypocycloidParam_def]
  exact (contDiff_const.mul (contDiff_exp_I_mul_const Complex.I)).add (by
    simpa only [neg_mul] using contDiff_exp_I_mul_const (-(Complex.I * ((r - 1 : ℕ) : ℂ))))

private lemma norm_natCast_add_one (r : ℕ) : ‖(r : ℂ) + 1‖ = (r : ℝ) + 1 := by
  simpa [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add] using
    Complex.norm_of_nonneg (show (0 : ℝ) ≤ (r : ℝ) + 1 by positivity)

private lemma norm_natCast_sub_one {r : ℕ} (hr : 1 ≤ r) : ‖(r : ℂ) - 1‖ = (r : ℝ) - 1 := by
  simpa [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_sub] using
    Complex.norm_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hr : (1 : ℝ) ≤ r))

/-! ### 2. Injectivity and Jordan Curve Theorems for Epicycloids and Hypocycloids -/

private lemma epicycloidSphere_image (r : ℕ) :
    (fun z : ℂ ↦ ((r : ℂ) + 1) * z - z ^ (r + 1)) '' sphere (0 : ℂ) 1 = epicycloidCurve r := by
  ext T; rw [mem_image, mem_epicycloidCurve_iff]; constructor
  · rintro ⟨z, hz, rfl⟩; rw [mem_sphere, dist_zero_right] at hz; refine ⟨Complex.arg z, ?_⟩
    rw [show Complex.I * ((r : ℂ) + 1) * ↑(Complex.arg z) =
      ↑(r + 1) * (Complex.I * ↑(Complex.arg z)) by push_cast; ring,
      Complex.exp_nat_mul, exp_I_arg_eq_of_norm_eq_one hz]
  · rintro ⟨t, rfl⟩; refine ⟨Complex.exp (Complex.I * t),
      by rw [mem_sphere, dist_zero_right]; exact Complex.norm_exp_I_mul_ofReal t, ?_⟩
    rw [← Complex.exp_nat_mul]; congr 2; push_cast; ring

private lemma hypocycloidSphere_image (r : ℕ) :
    (fun z : ℂ ↦ ((r : ℂ) - 1) * z + (z ^ (r - 1))⁻¹) '' sphere (0 : ℂ) 1 =
      hypocycloidCurve r := by
  ext T; rw [mem_image, mem_hypocycloidCurve_iff]; constructor
  · rintro ⟨z, hz, rfl⟩; rw [mem_sphere, dist_zero_right] at hz; refine ⟨Complex.arg z, ?_⟩
    rw [Complex.exp_neg, show Complex.I * ((r - 1 : ℕ) : ℂ) * ↑(Complex.arg z) =
      ↑(r - 1) * (Complex.I * ↑(Complex.arg z)) by ring, Complex.exp_nat_mul,
      exp_I_arg_eq_of_norm_eq_one hz]
  · rintro ⟨t, rfl⟩; refine ⟨Complex.exp (Complex.I * t),
      by rw [mem_sphere, dist_zero_right]; exact Complex.norm_exp_I_mul_ofReal t, ?_⟩
    rw [← Complex.exp_nat_mul, ← Complex.exp_neg]; congr 2; ring

/-- On the unit circle, the epicycloid parametrization `z ↦ (r + 1) z - z ^ (r + 1)` is
injective whenever `2 ≤ r`. -/
theorem epicycloidSphere_injOn {r : ℕ} (hr : 2 ≤ r) :
    InjOn (fun z : ℂ ↦ ((r : ℂ) + 1) * z - z ^ (r + 1)) (sphere (0 : ℂ) 1) := by
  intro u hu v hv huv; rw [mem_sphere, dist_zero_right] at hu hv; by_contra hne
  have hgeom : (∑ k ∈ Finset.range (r + 1), u ^ k * v ^ (r - k)) * (u - v) =
      ((r : ℂ) + 1) * (u - v) := by
    simpa only [Nat.add_sub_cancel] using
      (geom_sum₂_mul u v (r + 1)).trans (by linear_combination -huv)
  have hsum : ∑ k ∈ Finset.range (r + 1), u ^ k * v ^ (r - k) = ((r + 1 : ℕ) : ℂ) := by
    push_cast; exact mul_right_cancel₀ (sub_ne_zero.mpr hne) hgeom
  have hall := eq_one_of_sum_range_eq_card (fun k _ ↦ by simp [hu, hv]) hsum
  have h0 := hall 0 (Finset.mem_range.mpr (by omega))
  have h1 := hall 1 (Finset.mem_range.mpr (by omega))
  simp only [pow_zero, one_mul, Nat.sub_zero, pow_one] at h0 h1
  have hv0 : v ^ (r - 1) ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mp (by simp [hv]))
  rw [show v ^ r = v * v ^ (r - 1) by rw [← pow_succ', Nat.sub_add_cancel (by omega)]] at h0
  exact hne (mul_right_cancel₀ hv0 (h1.trans h0.symm))

/-- For `2 ≤ r`, `epicycloidParam r` is injective on every half-open period `[a, a + 2π)`. -/
theorem epicycloidParam_injOn_circle {r : ℕ} (hr : 2 ≤ r) (a : ℝ) :
    InjOn (epicycloidParam r) (Ico a (a + 2 * Real.pi)) := by
  intro s hs t ht hst
  have hp (u : ℝ) : ((r : ℂ) + 1) * Complex.exp (Complex.I * u) -
      (Complex.exp (Complex.I * u)) ^ (r + 1) = epicycloidParam r u := by
    rw [← Complex.exp_nat_mul, epicycloidParam_apply]; congr 2; push_cast; ring
  have hexp_eq : Complex.exp (Complex.I * s) = Complex.exp (Complex.I * t) :=
    epicycloidSphere_injOn hr
      (by rw [mem_sphere, dist_zero_right]; exact Complex.norm_exp_I_mul_ofReal s)
      (by rw [mem_sphere, dist_zero_right]; exact Complex.norm_exp_I_mul_ofReal t)
      (by dsimp only; rw [hp s, hp t, hst])
  exact Circle.exp_injOn_Ico (a := a) (b := a + 2 * Real.pi) (by linarith) hs ht
    (Subtype.ext (by simpa [Circle.coe_exp, mul_comm] using hexp_eq))

/-- For `2 ≤ r`, the epicycloid curve `epicycloidCurve r` is a Jordan curve. -/
theorem isJordanCurve_epicycloidCurve {r : ℕ} (hr : 2 ≤ r) :
    TauCeti.IsJordanCurve (epicycloidCurve r) := by
  rw [← epicycloidSphere_image r]
  exact (TauCeti.isJordanCurve_sphere (0 : ℂ) (by norm_num : (0 : ℝ) < 1)).image
    (by fun_prop) (epicycloidSphere_injOn hr)

/-- On the unit circle, the hypocycloid parametrization `z ↦ (r - 1) z + (z ^ (r - 1))⁻¹` is
injective whenever `3 ≤ r`. -/
theorem hypocycloidSphere_injOn {r : ℕ} (hr : 3 ≤ r) :
    InjOn (fun z : ℂ ↦ ((r : ℂ) - 1) * z + (z ^ (r - 1))⁻¹) (sphere (0 : ℂ) 1) := by
  intro u hu v hv huv; rw [mem_sphere, dist_zero_right] at hu hv
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by simp [hu])
  have hv0 : v ≠ 0 := norm_ne_zero_iff.mp (by simp [hv])
  by_contra hne
  have hpow_inv : v⁻¹ ^ (r - 1) - u⁻¹ ^ (r - 1) = ((r : ℂ) - 1) * (u - v) := by
    dsimp only at huv; rw [← inv_pow, ← inv_pow] at huv; linear_combination -huv
  have hsum_eq : (∑ k ∈ Finset.range (r - 1), v⁻¹ ^ (k + 1) * u⁻¹ ^ (r - 1 - k)) * (u - v) =
      ((r : ℂ) - 1) * (u - v) := by
    have hdiff_inv : u⁻¹ * v⁻¹ * (u - v) = v⁻¹ - u⁻¹ := by field_simp [hu0, hv0]
    have hsplit : ∑ k ∈ Finset.range (r - 1), v⁻¹ ^ (k + 1) * u⁻¹ ^ (r - 1 - k) =
        (∑ k ∈ Finset.range (r - 1), v⁻¹ ^ k * u⁻¹ ^ (r - 1 - 1 - k)) * (u⁻¹ * v⁻¹) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hexp : r - 1 - k = (r - 1 - 1 - k) + 1 := by have := Finset.mem_range.mp hk; omega
      rw [pow_succ, hexp, pow_succ]; ring
    rw [hsplit, mul_assoc, hdiff_inv, geom_sum₂_mul, hpow_inv]
  have hsum : ∑ k ∈ Finset.range (r - 1), v⁻¹ ^ (k + 1) * u⁻¹ ^ (r - 1 - k) =
      ((r - 1 : ℕ) : ℂ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    exact mul_right_cancel₀ (sub_ne_zero.mpr hne) hsum_eq
  have hall := eq_one_of_sum_range_eq_card (fun k _ ↦ by simp [hu, hv]) hsum
  have h0 := hall 0 (Finset.mem_range.mpr (by omega))
  have h1 := hall 1 (Finset.mem_range.mpr (by omega))
  have hfactor : v⁻¹ * u⁻¹ ^ (r - 2) ≠ 0 :=
    mul_ne_zero (inv_ne_zero hv0) (pow_ne_zero _ (inv_ne_zero hu0))
  rw [show r - 1 - 0 = (r - 2) + 1 by omega, zero_add, pow_one, pow_succ] at h0
  rw [show r - 1 - 1 = r - 2 by omega, show (1 + 1 : ℕ) = 2 by rfl, pow_two] at h1
  exact hne (inv_injective (mul_right_cancel₀ hfactor (by linear_combination h0 - h1)))

/-- For `3 ≤ r`, `hypocycloidParam r` is injective on every half-open period `[a, a + 2π)`. -/
theorem hypocycloidParam_injOn_circle {r : ℕ} (hr : 3 ≤ r) (a : ℝ) :
    InjOn (hypocycloidParam r) (Ico a (a + 2 * Real.pi)) := by
  intro s hs t ht hst
  have hexp_eq : Complex.exp (Complex.I * s) = Complex.exp (Complex.I * t) := by
    refine hypocycloidSphere_injOn hr
      (by rw [mem_sphere, dist_zero_right]; exact Complex.norm_exp_I_mul_ofReal s)
      (by rw [mem_sphere, dist_zero_right]; exact Complex.norm_exp_I_mul_ofReal t) ?_
    simpa [← Complex.exp_nat_mul, ← Complex.exp_neg, hypocycloidParam_apply, show ∀ u : ℝ,
      ↑(r - 1) * (Complex.I * ↑u) = Complex.I * ((r - 1 : ℕ) : ℂ) * ↑u by intro u; ring]
      using hst
  exact Circle.exp_injOn_Ico (a := a) (b := a + 2 * Real.pi) (by linarith) hs ht
    (Subtype.ext (by simpa [Circle.coe_exp, mul_comm] using hexp_eq))

/-- For `3 ≤ r`, the hypocycloid curve `hypocycloidCurve r` is a Jordan curve. -/
theorem isJordanCurve_hypocycloidCurve {r : ℕ} (hr : 3 ≤ r) :
    TauCeti.IsJordanCurve (hypocycloidCurve r) := by
  rw [← hypocycloidSphere_image r]
  refine (TauCeti.isJordanCurve_sphere (0 : ℂ) (by norm_num : (0 : ℝ) < 1)).image ?_
    (hypocycloidSphere_injOn hr)
  exact (continuousOn_const.mul continuousOn_id).add ((continuousOn_id.pow _).inv₀ fun z hz ↦
    pow_ne_zero _ (norm_ne_zero_iff.mp (by rw [mem_sphere, dist_zero_right] at hz; simp [hz])))

/-! ### 3. Winding Numbers and Origin Enclosure -/

/-- Relates the winding number of `epicycloidParam r` about `T` to the unit-circle winding number
of `u ↦ u ^ (r + 1) - (r + 1) * u + T`. -/
theorem windingNumber_epicycloidParam_eq_unitCircle (r : ℕ) (T : ℂ) :
    TauCeti.Contour.windingNumber (epicycloidParam r) (-Real.pi) Real.pi T =
      Complex.unitCircleWindingNumber
        (fun u : ℂ ↦ u ^ (r + 1) - ((r : ℂ) + 1) * u + T) 0 := by
  rw [Complex.unitCircleWindingNumber_def, show (fun t : ℝ ↦
      (Complex.exp ((t : ℂ) * Complex.I)) ^ (r + 1) -
        ((r : ℂ) + 1) * Complex.exp ((t : ℂ) * Complex.I) + T) =
      fun t : ℝ ↦ (-1 : ℂ) * (epicycloidParam r t + (-T)) by
    ext t; rw [epicycloidParam_apply, ← Complex.exp_nat_mul,
      show Complex.I * ((r : ℂ) + 1) * t = ↑(r + 1) * ((t : ℂ) * Complex.I) by push_cast; ring,
      show Complex.I * t = (t : ℂ) * Complex.I by ring]; ring]
  have hmul := TauCeti.Contour.windingNumber_const_mul
    (γ := fun t : ℝ ↦ epicycloidParam r t + (-T)) (a := -Real.pi) (b := Real.pi)
    (z₀ := (0 : ℂ)) (c := (-1 : ℂ)) (by norm_num)
  have htr := TauCeti.Contour.windingNumber_translate (γ := epicycloidParam r)
    (a := -Real.pi) (b := Real.pi) (z₀ := T) (-T)
  rw [mul_zero] at hmul; rw [add_neg_cancel] at htr; rw [hmul, htr]

/-- For `1 ≤ r` and `T ∉ hypocycloidCurve r`, relates the unit-circle winding number of
`u ↦ (r - 1) * u ^ r - T * u ^ (r - 1) + 1` about `0` to `(r - 1)` plus the winding number of
`hypocycloidParam r` about `T`. -/
theorem unitCircleWindingNumber_hypocycloidPoly_eq {r : ℕ} (hr : 1 ≤ r) {T : ℂ}
    (hT : T ∉ hypocycloidCurve r) :
    Complex.unitCircleWindingNumber
        (fun u : ℂ ↦ ((r : ℂ) - 1) * u ^ r - T * u ^ (r - 1) + 1) 0 =
      ((r - 1 : ℕ) : ℂ) +
        TauCeti.Contour.windingNumber (hypocycloidParam r) (-Real.pi) Real.pi T := by
  let c : ℂ := Complex.I * ((r - 1 : ℕ) : ℂ)
  let e : ℝ → ℂ := fun t ↦ Complex.exp (c * t)
  let γ₂ : ℝ → ℂ := fun t ↦ hypocycloidParam r t - T
  let f : ℂ → ℂ := fun u ↦ ((r : ℂ) - 1) * u ^ r - T * u ^ (r - 1) + 1
  have hprod : (fun t : ℝ ↦ f (Complex.exp ((t : ℂ) * Complex.I))) =
      fun t : ℝ ↦ e t * γ₂ t := by
    ext t; dsimp only [f, e, γ₂, c]
    rw [hypocycloidParam_apply, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
      show Complex.exp (↑r * ((t : ℂ) * Complex.I)) =
          Complex.exp (Complex.I * ((r - 1 : ℕ) : ℂ) * t) * Complex.exp (Complex.I * t) by
        rw [← Complex.exp_add]; congr 1; rw [Nat.cast_sub hr, Nat.cast_one]; ring,
      show Complex.exp (↑(r - 1) * ((t : ℂ) * Complex.I)) =
        Complex.exp (Complex.I * ((r - 1 : ℕ) : ℂ) * t) by congr 1; ring]
    have h2 : Complex.exp (Complex.I * ((r - 1 : ℕ) : ℂ) * t) *
        Complex.exp (-(Complex.I * ((r - 1 : ℕ) : ℂ) * t)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    linear_combination -h2
  have he_deriv : ∀ t : ℝ, HasDerivAt e (c * e t) t := fun t ↦ by
    simpa [e, mul_comm] using ((hasDerivAt_id t).ofReal_comp.const_mul c).cexp
  have hγ_avoid : ∀ t ∈ uIcc (-Real.pi) Real.pi, hypocycloidParam r t ≠ T := fun t _ h0 ↦
    hT (mem_hypocycloidCurve_iff.mpr ⟨t, by simpa [hypocycloidParam_apply] using h0⟩)
  have hf_avoid : ∀ t ∈ uIcc (-Real.pi) Real.pi,
      f (Complex.exp ((t : ℂ) * Complex.I)) ≠ 0 := fun t ht ↦ by
    rw [congr_fun hprod t]
    exact mul_ne_zero (Complex.exp_ne_zero _) (sub_ne_zero.mpr (hγ_avoid t ht))
  have hf_piece : TauCeti.IsPiecewiseC1On
      (fun t : ℝ ↦ f (Complex.exp ((t : ℂ) * Complex.I))) (-Real.pi) Real.pi :=
    Complex.isPiecewiseC1On_comp_exp_mul_I (fun u _ ↦ ((analyticAt_const.mul
      (analyticAt_id.pow r)).sub (analyticAt_const.mul (analyticAt_id.pow (r - 1)))).add
      analyticAt_const) (-Real.pi) Real.pi
  have hγ_piece : TauCeti.IsPiecewiseC1On (hypocycloidParam r) (-Real.pi) Real.pi :=
    TauCeti.IsPiecewiseC1On.of_contDiffOn (contDiff_hypocycloidParam r).contDiffOn
  have hγ₂_diff : ∀ t : ℝ, DifferentiableAt ℝ γ₂ t := fun t ↦
    (((contDiff_hypocycloidParam r).contDiffAt.of_le le_rfl).differentiableAt
      one_ne_zero).sub_const T
  have hderiv_eq : ∀ t ∈ uIcc (-Real.pi) Real.pi,
      (f (Complex.exp ((t : ℂ) * Complex.I)) - 0)⁻¹ *
        deriv (fun s : ℝ ↦ f (Complex.exp ((s : ℂ) * Complex.I))) t =
      c + (hypocycloidParam r t - T)⁻¹ * deriv (hypocycloidParam r) t := fun t ht ↦ by
    have hd_prod : deriv (fun s : ℝ ↦ e s * γ₂ s) t = (c * e t) * γ₂ t + e t * deriv γ₂ t :=
      ((he_deriv t).mul (hγ₂_diff t).hasDerivAt).deriv
    rw [sub_zero, hprod, hd_prod, deriv_sub_const T, congr_fun hprod t]
    have he0 : e t ≠ 0 := Complex.exp_ne_zero _
    have hγ0 : γ₂ t ≠ 0 := sub_ne_zero.mpr (hγ_avoid t ht)
    dsimp only [γ₂] at hγ0 ⊢; field_simp [he0, hγ0]
  have hint_f := TauCeti.Contour.intervalIntegrable_inv_sub_mul_deriv hf_piece.continuousOn
    hf_avoid hf_piece.intervalIntegrable_deriv
  have hint_γ := TauCeti.Contour.intervalIntegrable_inv_sub_mul_deriv hγ_piece.continuousOn
    hγ_avoid hγ_piece.intervalIntegrable_deriv
  rw [Complex.unitCircleWindingNumber_def,
    TauCeti.Contour.windingNumber_eq_integral_of_avoidance hf_piece.continuousOn hf_avoid hint_f,
    TauCeti.Contour.windingNumber_eq_integral_of_avoidance hγ_piece.continuousOn hγ_avoid hint_γ,
    intervalIntegral.integral_congr hderiv_eq,
    intervalIntegral.integral_add intervalIntegrable_const hint_γ,
    intervalIntegral.integral_const, Complex.real_smul, mul_add,
    show (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (↑(Real.pi - -Real.pi) * c) = ((r - 1 : ℕ) : ℂ) by
      push_cast; dsimp only [c]; field_simp [Complex.two_pi_I_ne_zero]; ring]

private lemma zero_notMem_epicycloidCurve {r : ℕ} (hr : 2 ≤ r) :
    (0 : ℂ) ∉ epicycloidCurve r := by
  intro hmem; rw [mem_epicycloidCurve_iff] at hmem; obtain ⟨t, ht⟩ := hmem
  have htri := norm_sub_norm_le (((r : ℂ) + 1) * Complex.exp (Complex.I * t))
    (Complex.exp (Complex.I * ((r : ℂ) + 1) * t))
  rw [ht, norm_zero, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, norm_natCast_add_one,
    show Complex.I * ((r : ℂ) + 1) * t = Complex.I * (((r : ℝ) + 1) * t : ℝ) by push_cast; ring,
    Complex.norm_exp_I_mul_ofReal] at htri
  linarith [show (2 : ℝ) ≤ r by exact_mod_cast hr]

private lemma zero_notMem_hypocycloidCurve {r : ℕ} (hr : 3 ≤ r) :
    (0 : ℂ) ∉ hypocycloidCurve r := by
  intro hmem; rw [mem_hypocycloidCurve_iff] at hmem; obtain ⟨t, ht⟩ := hmem
  have htri := norm_sub_norm_le (((r : ℂ) - 1) * Complex.exp (Complex.I * t))
    (-Complex.exp (-(Complex.I * ((r - 1 : ℕ) : ℂ) * t)))
  rw [sub_neg_eq_add, ht, norm_zero, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one,
    norm_natCast_sub_one (by omega), norm_neg, show -(Complex.I * ((r - 1 : ℕ) : ℂ) * t) =
      Complex.I * (-(((r - 1 : ℕ) : ℝ) * t) : ℝ) by push_cast; ring,
    Complex.norm_exp_I_mul_ofReal] at htri
  linarith [show (3 : ℝ) ≤ r by exact_mod_cast hr]

private lemma zero_mem_jordanInside_of_windingNumber {C : Set ℂ} {γ : ℝ → ℂ}
    (hC : TauCeti.IsJordanCurve C) (hγ : TauCeti.IsPiecewiseC1On γ (-Real.pi) Real.pi)
    (hclosed : γ (-Real.pi) = γ Real.pi) (himg : γ '' uIcc (-Real.pi) Real.pi = C)
    (hnot_on : (0 : ℂ) ∉ C)
    (hwind : TauCeti.Contour.windingNumber γ (-Real.pi) Real.pi 0 = 1) :
    (0 : ℂ) ∈ TauCeti.jordanInside C := by
  have hnot_out : (0 : ℂ) ∉ TauCeti.jordanOutside C := fun hout ↦ by
    have hunb : ¬ Bornology.IsBounded
        (connectedComponentIn ((γ '' uIcc (-Real.pi) Real.pi)ᶜ) 0) := by
      rw [himg, hC.connectedComponentIn_compl_eq_jordanOutside hout]
      exact hC.not_isBounded_jordanOutside
    exact one_ne_zero (hwind ▸ hγ.windingNumber_eq_zero_of_unbounded_component hclosed hunb)
  have huniv : (0 : ℂ) ∈ TauCeti.jordanInside C ∪ C ∪ TauCeti.jordanOutside C := by
    rw [TauCeti.jordanInside_union_self_union_jordanOutside]; trivial
  exact (huniv.resolve_right hnot_out).resolve_right hnot_on

/-- For `2 ≤ r`, the epicycloid curve has winding number `1` about the origin. -/
theorem windingNumber_epicycloidParam_zero {r : ℕ} (hr : 2 ≤ r) :
    TauCeti.Contour.windingNumber (epicycloidParam r) (-Real.pi) Real.pi 0 = 1 := by
  rw [windingNumber_epicycloidParam_eq_unitCircle]
  let Q : Polynomial ℂ := Polynomial.X ^ r - Polynomial.C ((r : ℂ) + 1)
  let P : Polynomial ℂ := Polynomial.X * Q
  have hP_eval : (fun u : ℂ ↦ u ^ (r + 1) - ((r : ℂ) + 1) * u + 0) = fun u ↦ P.eval u := by
    ext u; simp [P, Q, pow_succ]; ring
  have hQ0 : Q ≠ 0 := fun h ↦ by
    have he := congrArg (fun p : Polynomial ℂ ↦ p.eval 0) h
    simp only [Q, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_zero, zero_pow (by omega : r ≠ 0), zero_sub] at he
    exact absurd (show ((r + 1 : ℕ) : ℂ) = 0 by push_cast; linear_combination -he)
      (Nat.cast_ne_zero.mpr (by omega))
  have hP0 : P ≠ 0 := mul_ne_zero Polynomial.X_ne_zero hQ0
  have hQ_gt : ∀ z : ℂ, Q.eval z = 0 → 1 < ‖z‖ := fun z hz ↦ by
    simp only [Q, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, sub_eq_zero] at hz
    by_contra hle; have hp : ‖z‖ ^ r ≤ 1 := pow_le_one₀ (norm_nonneg z) (not_lt.mp hle)
    have hnorm := congrArg norm hz; rw [norm_pow, norm_natCast_add_one] at hnorm
    linarith [show (3 : ℝ) ≤ (r : ℝ) + 1 by exact_mod_cast (by omega : 3 ≤ r + 1)]
  have h0_off : (0 : ℂ) ∉ (fun u : ℂ ↦ P.eval u) '' sphere (0 : ℂ) 1 := by
    rintro ⟨u, hu, hu0⟩; rw [mem_sphere, dist_zero_right] at hu
    linarith [hQ_gt u ((mul_eq_zero.mp (by simpa [P] using hu0)).resolve_left
      (norm_ne_zero_iff.mp (by simp [hu])))]
  have hP_an : AnalyticOnNhd ℂ (fun u ↦ P.eval u) (closedBall (0 : ℂ) 1) := by
    rw [← hP_eval]; intro u _; exact ((analyticAt_id.pow (r + 1)).sub
      (analyticAt_const.mul analyticAt_id)).add analyticAt_const
  rw [hP_eval, Complex.unitCircleWindingNumber_eq_finsum_analyticOrderNatAt hP_an h0_off]
  simp only [sub_zero]; rw [Polynomial.finsum_analyticOrderNatAt_eval_ball hP0 0 1]
  have hfilt : (P.roots.filter fun z : ℂ ↦ dist z 0 < 1) = {0} := by
    change ((Polynomial.X * Q).roots.filter fun z : ℂ ↦ dist z 0 < 1) = {0}
    rw [Polynomial.roots_mul hP0, Polynomial.roots_X, Multiset.filter_add]
    have hQ0' : (Q.roots.filter fun z : ℂ ↦ dist z 0 < 1) = 0 := Multiset.filter_eq_nil.mpr
      fun z hz ↦ by
        rw [dist_zero_right, not_lt]; exact (hQ_gt z ((Polynomial.mem_roots hQ0).mp hz)).le
    rw [hQ0', add_zero]; simp
  rw [hfilt, Multiset.card_singleton, Nat.cast_one]

/-- For `2 ≤ r`, the origin lies in `TauCeti.jordanInside (epicycloidCurve r)`. -/
theorem zero_mem_jordanInside_epicycloidCurve {r : ℕ} (hr : 2 ≤ r) :
    (0 : ℂ) ∈ TauCeti.jordanInside (epicycloidCurve r) :=
  zero_mem_jordanInside_of_windingNumber (isJordanCurve_epicycloidCurve hr)
    (TauCeti.IsPiecewiseC1On.of_contDiffOn (contDiff_epicycloidParam r).contDiffOn)
    (neg_pi_eq_pi_of_periodic (epicycloidParam_periodic r))
    (by rw [image_uIcc_neg_pi_of_periodic (epicycloidParam_periodic r), epicycloidCurve_def])
    (zero_notMem_epicycloidCurve hr) (windingNumber_epicycloidParam_zero hr)

/-- For `3 ≤ r`, the hypocycloid curve has winding number `1` about the origin. -/
theorem windingNumber_hypocycloidParam_zero {r : ℕ} (hr : 3 ≤ r) :
    TauCeti.Contour.windingNumber (hypocycloidParam r) (-Real.pi) Real.pi 0 = 1 := by
  have hrel := unitCircleWindingNumber_hypocycloidPoly_eq (by omega : 1 ≤ r)
    (zero_notMem_hypocycloidCurve hr)
  let Q : Polynomial ℂ := Polynomial.C ((r : ℂ) - 1) * Polynomial.X ^ r + 1
  have hQ_eval : (fun u : ℂ ↦ ((r : ℂ) - 1) * u ^ r - 0 * u ^ (r - 1) + 1) =
      fun u ↦ Q.eval u := by ext u; simp [Q]
  have hQ0 : Q ≠ 0 := fun h ↦ by
    have he := congrArg (fun p : Polynomial ℂ ↦ p.eval 0) h; simp [Q, show r ≠ 0 by omega] at he
  have hQ_ball : ∀ z ∈ Q.roots, ‖z‖ < 1 := fun z hz ↦ by
    have hzr := (Polynomial.mem_roots hQ0).mp hz
    simp only [Q, Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one] at hzr
    have hnorm := congrArg norm (eq_neg_of_add_eq_zero_left hzr)
    rw [norm_mul, norm_pow, norm_neg, norm_one, norm_natCast_sub_one (by omega)] at hnorm
    by_contra hle; have h1 : 1 ≤ ‖z‖ ^ r := one_le_pow₀ (not_lt.mp hle)
    have h3r : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    nlinarith
  have h0_off : (0 : ℂ) ∉ (fun u : ℂ ↦ Q.eval u) '' sphere (0 : ℂ) 1 := by
    rintro ⟨u, hu, hu0⟩; rw [mem_sphere, dist_zero_right] at hu
    linarith [hQ_ball u ((Polynomial.mem_roots hQ0).mpr hu0)]
  have hQ_an : AnalyticOnNhd ℂ (fun u ↦ Q.eval u) (closedBall (0 : ℂ) 1) := by
    rw [← hQ_eval]; intro u _; exact ((analyticAt_const.mul (analyticAt_id.pow r)).sub
      (analyticAt_const.mul (analyticAt_id.pow (r - 1)))).add analyticAt_const
  rw [hQ_eval, Complex.unitCircleWindingNumber_eq_finsum_analyticOrderNatAt hQ_an h0_off] at hrel
  simp only [sub_zero] at hrel
  rw [Polynomial.finsum_analyticOrderNatAt_eval_ball hQ0 0 1,
    Multiset.filter_eq_self.mpr fun z hz ↦ by rw [dist_zero_right]; exact hQ_ball z hz] at hrel
  have hcard : Q.roots.card = r := by
    have hcoeff : (r : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : r ≠ 1))
    rw [← show Q.natDegree = r by
      rw [show Q = Polynomial.C ((r : ℂ) - 1) * Polynomial.X ^ r + 1 from rfl,
        Polynomial.natDegree_add_one, Polynomial.natDegree_C_mul_X_pow r _ hcoeff]]
    exact Polynomial.splits_iff_card_roots.mp
      (by simpa using IsAlgClosed.splits_domain (f := RingHom.id ℂ) Q)
  rw [hcard, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one] at hrel; linear_combination -hrel

/-- For `3 ≤ r`, the origin lies in `TauCeti.jordanInside (hypocycloidCurve r)`. -/
theorem zero_mem_jordanInside_hypocycloidCurve {r : ℕ} (hr : 3 ≤ r) :
    (0 : ℂ) ∈ TauCeti.jordanInside (hypocycloidCurve r) :=
  zero_mem_jordanInside_of_windingNumber (isJordanCurve_hypocycloidCurve hr)
    (TauCeti.IsPiecewiseC1On.of_contDiffOn (contDiff_hypocycloidParam r).contDiffOn)
    (neg_pi_eq_pi_of_periodic (hypocycloidParam_periodic r))
    (by rw [image_uIcc_neg_pi_of_periodic (hypocycloidParam_periodic r), hypocycloidCurve_def])
    (zero_notMem_hypocycloidCurve hr) (windingNumber_hypocycloidParam_zero hr)

private lemma windingNumber_eq_one_of_mem_jordanInside {C : Set ℂ} {γ : ℝ → ℂ} {T : ℂ}
    (hC : TauCeti.IsJordanCurve C) (hγ : TauCeti.IsPiecewiseC1On γ (-Real.pi) Real.pi)
    (hclosed : γ (-Real.pi) = γ Real.pi) (himg : γ '' uIcc (-Real.pi) Real.pi = C)
    (h0_in : (0 : ℂ) ∈ TauCeti.jordanInside C)
    (hwind0 : TauCeti.Contour.windingNumber γ (-Real.pi) Real.pi 0 = 1)
    (hT : T ∈ TauCeti.jordanInside C) :
    TauCeti.Contour.windingNumber γ (-Real.pi) Real.pi T = 1 :=
  (hγ.windingNumber_eq_of_mem_connectedComponentIn hclosed
    (by rw [himg, hC.connectedComponentIn_compl_eq_jordanInside h0_in]; exact hT)).trans hwind0

private lemma windingNumber_eq_zero_of_mem_jordanOutside {C : Set ℂ} {γ : ℝ → ℂ} {T : ℂ}
    (hC : TauCeti.IsJordanCurve C) (hγ : TauCeti.IsPiecewiseC1On γ (-Real.pi) Real.pi)
    (hclosed : γ (-Real.pi) = γ Real.pi) (himg : γ '' uIcc (-Real.pi) Real.pi = C)
    (hT : T ∈ TauCeti.jordanOutside C) :
    TauCeti.Contour.windingNumber γ (-Real.pi) Real.pi T = 0 :=
  hγ.windingNumber_eq_zero_of_unbounded_component hclosed (by
    rw [himg, hC.connectedComponentIn_compl_eq_jordanOutside hT]
    exact hC.not_isBounded_jordanOutside)

/-- For `2 ≤ r` and `T ∈ TauCeti.jordanInside (epicycloidCurve r)`, the winding number of
`epicycloidParam r` about `T` is `1`. -/
theorem windingNumber_epicycloidParam_eq_one_of_mem_jordanInside {r : ℕ} (hr : 2 ≤ r) {T : ℂ}
    (hT : T ∈ TauCeti.jordanInside (epicycloidCurve r)) :
    TauCeti.Contour.windingNumber (epicycloidParam r) (-Real.pi) Real.pi T = 1 :=
  windingNumber_eq_one_of_mem_jordanInside (isJordanCurve_epicycloidCurve hr)
    (TauCeti.IsPiecewiseC1On.of_contDiffOn (contDiff_epicycloidParam r).contDiffOn)
    (neg_pi_eq_pi_of_periodic (epicycloidParam_periodic r))
    (by rw [image_uIcc_neg_pi_of_periodic (epicycloidParam_periodic r), epicycloidCurve_def])
    (zero_mem_jordanInside_epicycloidCurve hr) (windingNumber_epicycloidParam_zero hr) hT

/-- For `2 ≤ r` and `T ∈ TauCeti.jordanOutside (epicycloidCurve r)`, the winding number of
`epicycloidParam r` about `T` is `0`. -/
theorem windingNumber_epicycloidParam_eq_zero_of_mem_jordanOutside {r : ℕ} (hr : 2 ≤ r) {T : ℂ}
    (hT : T ∈ TauCeti.jordanOutside (epicycloidCurve r)) :
    TauCeti.Contour.windingNumber (epicycloidParam r) (-Real.pi) Real.pi T = 0 :=
  windingNumber_eq_zero_of_mem_jordanOutside (isJordanCurve_epicycloidCurve hr)
    (TauCeti.IsPiecewiseC1On.of_contDiffOn (contDiff_epicycloidParam r).contDiffOn)
    (neg_pi_eq_pi_of_periodic (epicycloidParam_periodic r))
    (by rw [image_uIcc_neg_pi_of_periodic (epicycloidParam_periodic r), epicycloidCurve_def]) hT

/-- For `3 ≤ r` and `T ∈ TauCeti.jordanInside (hypocycloidCurve r)`, the winding number of
`hypocycloidParam r` about `T` is `1`. -/
theorem windingNumber_hypocycloidParam_eq_one_of_mem_jordanInside {r : ℕ} (hr : 3 ≤ r) {T : ℂ}
    (hT : T ∈ TauCeti.jordanInside (hypocycloidCurve r)) :
    TauCeti.Contour.windingNumber (hypocycloidParam r) (-Real.pi) Real.pi T = 1 :=
  windingNumber_eq_one_of_mem_jordanInside (isJordanCurve_hypocycloidCurve hr)
    (TauCeti.IsPiecewiseC1On.of_contDiffOn (contDiff_hypocycloidParam r).contDiffOn)
    (neg_pi_eq_pi_of_periodic (hypocycloidParam_periodic r))
    (by rw [image_uIcc_neg_pi_of_periodic (hypocycloidParam_periodic r), hypocycloidCurve_def])
    (zero_mem_jordanInside_hypocycloidCurve hr) (windingNumber_hypocycloidParam_zero hr) hT

/-- For `3 ≤ r` and `T ∈ TauCeti.jordanOutside (hypocycloidCurve r)`, the winding number of
`hypocycloidParam r` about `T` is `0`. -/
theorem windingNumber_hypocycloidParam_eq_zero_of_mem_jordanOutside {r : ℕ} (hr : 3 ≤ r) {T : ℂ}
    (hT : T ∈ TauCeti.jordanOutside (hypocycloidCurve r)) :
    TauCeti.Contour.windingNumber (hypocycloidParam r) (-Real.pi) Real.pi T = 0 :=
  windingNumber_eq_zero_of_mem_jordanOutside (isJordanCurve_hypocycloidCurve hr)
    (TauCeti.IsPiecewiseC1On.of_contDiffOn (contDiff_hypocycloidParam r).contDiffOn)
    (neg_pi_eq_pi_of_periodic (hypocycloidParam_periodic r))
    (by rw [image_uIcc_neg_pi_of_periodic (hypocycloidParam_periodic r), hypocycloidCurve_def]) hT

/-! ### 4. Region Identification (Theorem 3.9) -/

private lemma compact_eq_jordanInside_union_of_frontier_subset {K C : Set ℂ}
    (hK : IsCompact K) (hC : TauCeti.IsJordanCurve C) (hCK : C ⊆ K)
    (hfr : frontier K ⊆ C) (h0 : (0 : ℂ) ∈ K) (h0_in : (0 : ℂ) ∈ TauCeti.jordanInside C) :
    K = TauCeti.jordanInside C ∪ C ∧ interior K = TauCeti.jordanInside C := by
  have hdisj : Disjoint (interior K) Kᶜ := disjoint_compl_right.mono_left interior_subset
  have hsub_compl : Cᶜ ⊆ interior K ∪ Kᶜ := fun z hzC ↦ by
    by_cases hzK : z ∈ K
    · left; by_contra hzint; exact hzC (hfr (by
        rw [frontier_eq_closure_inter_closure, hK.isClosed.closure_eq, closure_compl]
        exact ⟨hzK, hzint⟩))
    · exact Or.inr hzK
  have hout_sub : TauCeti.jordanOutside C ⊆ Kᶜ :=
    (hC.isConnected_jordanOutside.isPreconnected.subset_or_subset isOpen_interior
      hK.isClosed.isOpen_compl hdisj
      ((TauCeti.jordanOutside_subset_compl C).trans hsub_compl)).resolve_left fun hsub ↦
      hC.not_isBounded_jordanOutside (hK.isBounded.subset (hsub.trans interior_subset))
  have hin_sub : TauCeti.jordanInside C ⊆ interior K :=
    (hC.isConnected_jordanInside.isPreconnected.subset_or_subset isOpen_interior
      hK.isClosed.isOpen_compl hdisj (fun z hz ↦ hsub_compl fun hCmem ↦
        (TauCeti.disjoint_jordanInside_self C).notMem_of_mem_left hz hCmem)).resolve_right
      fun hsub ↦ hsub h0_in h0
  have hK_eq : K = TauCeti.jordanInside C ∪ C :=
    Subset.antisymm (fun z hzK ↦ by
      by_contra hnot
      have huniv : z ∈ TauCeti.jordanInside C ∪ C ∪ TauCeti.jordanOutside C := by
        rw [TauCeti.jordanInside_union_self_union_jordanOutside]; trivial
      exact hout_sub (huniv.resolve_left hnot) hzK)
      (union_subset (hin_sub.trans interior_subset) hCK)
  refine ⟨hK_eq, ?_⟩
  rw [hK_eq, TauCeti.jordanInside_union_self, ← hC.closure_jordanInside]
  exact hC.interior_closure_jordanInside

private lemma regionE_and_interior_eq {r : ℕ} (hr : 2 ≤ r) :
    regionE r = TauCeti.jordanInside (epicycloidCurve r) ∪ epicycloidCurve r ∧
      interior (regionE r) = TauCeti.jordanInside (epicycloidCurve r) := by
  refine compact_eq_jordanInside_union_of_frontier_subset (isCompact_regionE r)
    (isJordanCurve_epicycloidCurve hr) (epicycloidCurve_subset_regionE r) (fun T hT ↦ ?_)
    (zero_mem_regionE r) (zero_mem_jordanInside_epicycloidCurve hr)
  rw [frontier_eq_closure_inter_closure, (isCompact_regionE r).isClosed.closure_eq,
    closure_compl] at hT
  rcases hT with ⟨hTE, hnot_int⟩; rw [regionE_def] at hTE; obtain ⟨ω, hωM, rfl⟩ := hTE
  by_contra hnot_curve; exact hnot_int (epicycloidMap_mem_interior_regionE
    ⟨hωM, fun hX ↦ hnot_curve (mem_epicycloidCurve_of_mem_exceptionalX hX)⟩)

/-- For `2 ≤ r`, `regionE r` equals
`TauCeti.jordanInside (epicycloidCurve r) ∪ epicycloidCurve r`. -/
theorem regionE_eq_jordanInside_union_curve {r : ℕ} (hr : 2 ≤ r) :
    regionE r = TauCeti.jordanInside (epicycloidCurve r) ∪ epicycloidCurve r :=
  (regionE_and_interior_eq hr).1

/-- For `2 ≤ r`, the interior of `regionE r` equals `TauCeti.jordanInside (epicycloidCurve r)`. -/
theorem interior_regionE_eq_jordanInside {r : ℕ} (hr : 2 ≤ r) :
    interior (regionE r) = TauCeti.jordanInside (epicycloidCurve r) :=
  (regionE_and_interior_eq hr).2

/-- For `2 ≤ r`, `regionEDist r` equals `TauCeti.jordanInside (epicycloidCurve r)`. -/
theorem regionEDist_eq_jordanInside {r : ℕ} (hr : 2 ≤ r) :
    regionEDist r = TauCeti.jordanInside (epicycloidCurve r) := by
  refine Subset.antisymm (interior_regionE_eq_jordanInside hr ▸
    regionEDist_subset_interior_regionE hr) fun T hT ↦ ?_
  have hTE : T ∈ regionE r := regionE_eq_jordanInside_union_curve hr ▸ Or.inl hT
  have hnot_curve : T ∉ epicycloidCurve r := fun hc ↦
    (TauCeti.disjoint_jordanInside_self (epicycloidCurve r)).notMem_of_mem_left hT hc
  rw [regionE_def] at hTE; obtain ⟨ω, hωM, rfl⟩ := hTE
  obtain ⟨ω', hω'M, hω'inj, hω'eq⟩ := exists_injective_epicycloidMap_eq
    ⟨hωM, fun hX ↦ hnot_curve (mem_epicycloidCurve_of_mem_exceptionalX hX)⟩
  rw [regionEDist_def]; exact ⟨ω', ⟨hω'M, hω'inj⟩, hω'eq⟩

private lemma regionH_and_interior_eq {r : ℕ} (hr : 3 ≤ r) :
    regionH r = TauCeti.jordanInside (hypocycloidCurve r) ∪ hypocycloidCurve r ∧
      interior (regionH r) = TauCeti.jordanInside (hypocycloidCurve r) := by
  refine compact_eq_jordanInside_union_of_frontier_subset (isCompact_regionH r)
    (isJordanCurve_hypocycloidCurve hr) (hypocycloidCurve_subset_regionH (by omega)) (fun T hT ↦ ?_)
    (zero_mem_regionH (by omega)) (zero_mem_jordanInside_hypocycloidCurve hr)
  rw [frontier_eq_closure_inter_closure, (isCompact_regionH r).isClosed.closure_eq,
    closure_compl] at hT
  rcases hT with ⟨hTH, hnot_int⟩; rw [regionH_def] at hTH; obtain ⟨ω, hωN, rfl⟩ := hTH
  by_contra hnot_curve; exact hnot_int (hypocycloidMap_mem_interior_regionH (by omega)
    ⟨hωN, fun hY ↦ hnot_curve (mem_hypocycloidCurve_of_mem_exceptionalY (by omega) hY)⟩)

/-- For `3 ≤ r`, `regionH r` equals
`TauCeti.jordanInside (hypocycloidCurve r) ∪ hypocycloidCurve r`. -/
theorem regionH_eq_jordanInside_union_curve {r : ℕ} (hr : 3 ≤ r) :
    regionH r = TauCeti.jordanInside (hypocycloidCurve r) ∪ hypocycloidCurve r :=
  (regionH_and_interior_eq hr).1

/-- For `3 ≤ r`, the interior of `regionH r` equals `TauCeti.jordanInside (hypocycloidCurve r)`.
-/
theorem interior_regionH_eq_jordanInside {r : ℕ} (hr : 3 ≤ r) :
    interior (regionH r) = TauCeti.jordanInside (hypocycloidCurve r) :=
  (regionH_and_interior_eq hr).2

/-- For `3 ≤ r`, `regionHDist r` equals `TauCeti.jordanInside (hypocycloidCurve r)`. -/
theorem regionHDist_eq_jordanInside {r : ℕ} (hr : 3 ≤ r) :
    regionHDist r = TauCeti.jordanInside (hypocycloidCurve r) := by
  refine Subset.antisymm (interior_regionH_eq_jordanInside hr ▸
    regionHDist_subset_interior_regionH hr) fun T hT ↦ ?_
  have hTH : T ∈ regionH r := regionH_eq_jordanInside_union_curve hr ▸ Or.inl hT
  have hnot_curve : T ∉ hypocycloidCurve r := fun hc ↦
    (TauCeti.disjoint_jordanInside_self (hypocycloidCurve r)).notMem_of_mem_left hT hc
  rw [regionH_def] at hTH; obtain ⟨ω, hωN, rfl⟩ := hTH
  obtain ⟨ω', hω'N, hω'inj, hω'eq⟩ := exists_injective_hypocycloidMap_eq (by omega)
    ⟨hωN, fun hY ↦ hnot_curve (mem_hypocycloidCurve_of_mem_exceptionalY (by omega) hY)⟩
  rw [regionHDist_def]; exact ⟨ω', ⟨hω'N, hω'inj⟩, hω'eq⟩

/-! ### 5. Degenerate `r = 2` Hypocycloid (Remark 3.10) -/

private lemma exp_I_add_exp_neg_I (t : ℝ) :
    Complex.exp (Complex.I * t) + Complex.exp (-(Complex.I * t)) =
      ((2 * Real.cos t : ℝ) : ℂ) := by
  rw [show -(Complex.I * (t : ℂ)) = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring,
    show Complex.I * (t : ℂ) = (t : ℂ) * Complex.I by ring, Complex.exp_mul_I, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg]; push_cast; ring

private lemma exp_I_mul_im_eq (t : ℝ) : (Complex.exp (Complex.I * t)).im = Real.sin t := by
  rw [show Complex.I * (t : ℂ) = (t : ℂ) * Complex.I by ring, Complex.exp_mul_I]
  simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.cos_ofReal_im, Complex.sin_ofReal_re]; ring

private lemma hypocycloidParam_two_eq (t : ℝ) :
    hypocycloidParam 2 t = ((2 * Real.cos t : ℝ) : ℂ) := by
  rw [hypocycloidParam_apply, show ((2 : ℕ) : ℂ) - 1 = 1 by norm_num,
    show ((2 - 1 : ℕ) : ℂ) = 1 by norm_num, one_mul, mul_one]; exact exp_I_add_exp_neg_I t

private lemma paramN_two_sum {ω : Fin 2 → ℂ} (h0 : ‖ω 0‖ = 1) (hprod : ∏ j, ω j = 1) :
    ω 1 = starRingEnd ℂ (ω 0) ∧ ∑ j, ω j = ((2 * (ω 0).re : ℝ) : ℂ) := by
  rw [Fin.prod_univ_two] at hprod
  have hω1 := (eq_inv_of_mul_eq_one_right hprod).trans (Complex.inv_eq_conj h0)
  refine ⟨hω1, ?_⟩
  rw [Fin.sum_univ_two, hω1]; exact Complex.ext (by simp; ring) (by simp)

/-- For `r = 2`, `hypocycloidCurve 2` degenerates to the closed real interval `[-2, 2]`. -/
theorem hypocycloidCurve_two_eq_Icc :
    hypocycloidCurve 2 = Complex.ofReal '' Icc (-2 : ℝ) 2 := by
  ext T; rw [hypocycloidCurve_def, mem_range, mem_image]; constructor
  · rintro ⟨t, rfl⟩; rw [hypocycloidParam_two_eq]
    exact ⟨2 * Real.cos t,
      ⟨by linarith [Real.neg_one_le_cos t], by linarith [Real.cos_le_one t]⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩; refine ⟨Real.arccos (x / 2), ?_⟩
    rw [hypocycloidParam_two_eq, Real.cos_arccos (by linarith [hx.1]) (by linarith [hx.2]),
      mul_div_cancel₀ _ (by norm_num)]

/-- For `r = 2`, `regionH 2` equals the closed real interval `[-2, 2]`. -/
theorem regionH_two_eq_Icc : regionH 2 = Complex.ofReal '' Icc (-2 : ℝ) 2 := by
  refine Subset.antisymm (fun T hT ↦ ?_)
    (by rw [← hypocycloidCurve_two_eq_Icc]; exact hypocycloidCurve_subset_regionH (by omega))
  rw [mem_regionH_iff] at hT; obtain ⟨ω, ⟨hnorm, hprod⟩, rfl⟩ := hT
  rw [(paramN_two_sum (hnorm 0) hprod).2]
  have hre := abs_le.mp (by simpa [hnorm 0] using Complex.abs_re_le_norm (ω 0))
  exact ⟨2 * (ω 0).re, ⟨by linarith [hre.1], by linarith [hre.2]⟩, rfl⟩

/-- For `r = 2`, `regionHDist 2` equals the open real interval `(-2, 2)`. -/
theorem regionHDist_two_eq_Ioo : regionHDist 2 = Complex.ofReal '' Ioo (-2 : ℝ) 2 := by
  refine Subset.antisymm ?_ ?_
  · intro T hT; rw [mem_regionHDist_iff] at hT; obtain ⟨ω, ⟨⟨hnorm, hprod⟩, hinj⟩, rfl⟩ := hT
    obtain ⟨hω1, hsum⟩ := paramN_two_sum (hnorm 0) hprod
    have him : (ω 0).im ≠ 0 := fun him0 ↦ absurd
      (hinj (a₁ := 0) (a₂ := 1) (by rw [hω1]; exact Complex.ext rfl (by simp [him0]))) (by decide)
    have hns : Complex.normSq (ω 0) = 1 := by rw [Complex.normSq_eq_norm_sq, hnorm 0, one_pow]
    rw [Complex.normSq_apply] at hns
    have hsq : |(ω 0).re| ^ 2 < 1 := by rw [sq_abs]; nlinarith [sq_pos_iff.mpr him]
    have hre := abs_lt.mp (by nlinarith [abs_nonneg (ω 0).re] : |(ω 0).re| < 1)
    rw [hsum]; exact ⟨2 * (ω 0).re, ⟨by linarith [hre.1], by linarith [hre.2]⟩, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    let t : ℝ := Real.arccos (x / 2)
    have hsin : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi
      (Real.arccos_pos.mpr (by linarith [hx.2])) (Real.arccos_lt_pi.mpr (by linarith [hx.1]))
    let ω : Fin 2 → ℂ := fun j ↦
      if j = 0 then Complex.exp (Complex.I * t) else Complex.exp (-(Complex.I * t))
    have hdiff : Complex.exp (Complex.I * t) ≠ Complex.exp (-(Complex.I * t)) := fun heq ↦ by
      have him := congrArg Complex.im heq
      rw [show -(Complex.I * (t : ℂ)) = Complex.I * ((-t : ℝ) : ℂ) by push_cast; ring,
        exp_I_mul_im_eq, exp_I_mul_im_eq, Real.sin_neg] at him; linarith
    rw [mem_regionHDist_iff]; refine ⟨ω, ⟨⟨fun j ↦ ?_, ?_⟩, ?_⟩, ?_⟩
    · dsimp only [ω]; split_ifs
      · exact Complex.norm_exp_I_mul_ofReal t
      · rw [show -(Complex.I * (t : ℂ)) = Complex.I * ((-t : ℝ) : ℂ) by push_cast; ring]
        exact Complex.norm_exp_I_mul_ofReal (-t)
    · simp only [Fin.prod_univ_two, ω, ↓reduceIte, Fin.isValue, one_ne_zero]
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    · intro i j hij; fin_cases i <;> fin_cases j <;> first
      | rfl | exact absurd (by simpa [ω] using hij) hdiff
      | exact absurd (by simpa [ω] using hij) hdiff.symm
    · simp only [Fin.sum_univ_two, ω, ↓reduceIte, Fin.isValue, one_ne_zero]
      rw [exp_I_add_exp_neg_I, Real.cos_arccos (by linarith [hx.1]) (by linarith [hx.2]),
        mul_div_cancel₀ _ (by norm_num)]

end Papers.arxiv_2610_17565

end
