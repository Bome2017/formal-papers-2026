module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grigoriy Yakovlev, "Mathematical
   Billiards", arXiv:2608.07603, https://arxiv.org/abs/2608.07603. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_07603/README.md.
-/

public import Papers.arxiv_2608_07603.BilliardBasics
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Nephroid Parameterization, Implicit Equation, and $C^1 \setminus C^2$ Upper-Half Curve

Formalizes the algebraic equation and differential geometry of the nephroid caustic and its
convexified upper-half boundary in Grigoriy Yakovlev, *"Mathematical Billiards"*
(`arXiv:2608.07603`, lines 115–162):

1. **Nephroid locus**: trigonometric parameterization `nephroidParam`, implicit degree-6
   characterization `(x^2 + y^2 - 4/9)^3 = (4/3) y^2 ↔ ∃ t, nephroidParam t = (x, y)`, and
   bivariate polynomial `nephroidPoly`.
2. **Differential geometry and $C^1 \setminus C^2$ boundary**: first and second derivatives,
   speed `2 cos t`, curvature `-1 / cos t → -∞` at `±π/2`, arc length `2 (sin t₂ - sin t₁)`,
   and the unit-speed periodic $C^1 \setminus C^2$ closed curve `nephroidHalfClosedCurve`
   obtained by pasting `[-2/3, 2/3] × {0}` onto the upper half of the nephroid.

## Main declarations

- `Papers.arxiv_2608_07603.nephroidParam`, `Papers.arxiv_2608_07603.nephroidPoly`,
  `Papers.arxiv_2608_07603.mem_range_nephroidParam_iff`,
  `Papers.arxiv_2608_07603.eval_nephroidPoly_eq_zero_iff`.
- `Papers.arxiv_2608_07603.hasDerivAt_nephroidParam`,
  `Papers.arxiv_2608_07603.planarNorm_deriv_nephroidParam`,
  `Papers.arxiv_2608_07603.planarDet_deriv_nephroidParam`,
  `Papers.arxiv_2608_07603.nephroid_curvature_eq`,
  `Papers.arxiv_2608_07603.nephroid_arcLength_eq`.
- `Papers.arxiv_2608_07603.nephroidHalfClosedCurve`,
  `Papers.arxiv_2608_07603.nephroidHalfClosedCurve_periodic`,
  `Papers.arxiv_2608_07603.range_nephroidHalfClosedCurve`,
  `Papers.arxiv_2608_07603.contDiff_one_nephroidHalfClosedCurve`,
  `Papers.arxiv_2608_07603.planarNorm_deriv_nephroidHalfClosedCurve`,
  `Papers.arxiv_2608_07603.not_contDiff_two_nephroidHalfClosedCurve`.

## Source correspondence

Formalizes `main.tex` lines 115–162.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_07603

open Filter Set
open scoped Topology

/-! ### 1. Nephroid parameterization and implicit degree-6 algebraic equation -/

section NephroidAlgebra

/-- Trigonometric parameterization of the nephroid:
$t \mapsto (\sin t + \frac{1}{3}\sin(3t),\, \cos t + \frac{1}{3}\cos(3t))$. -/
@[expose] noncomputable def nephroidParam (t : ℝ) : ℝ × ℝ :=
  (Real.sin t + (1 / 3) * Real.sin (3 * t), Real.cos t + (1 / 3) * Real.cos (3 * t))

/-- Definitional formula for `nephroidParam`. -/
lemma nephroidParam_def (t : ℝ) :
    nephroidParam t =
      (Real.sin t + (1 / 3) * Real.sin (3 * t), Real.cos t + (1 / 3) * Real.cos (3 * t)) := rfl

/-- First coordinate of `nephroidParam`. -/
@[simp, grind =] lemma nephroidParam_fst (t : ℝ) :
    (nephroidParam t).1 = Real.sin t + (1 / 3) * Real.sin (3 * t) := rfl

/-- Second coordinate of `nephroidParam`. -/
@[simp, grind =] lemma nephroidParam_snd (t : ℝ) :
    (nephroidParam t).2 = Real.cos t + (1 / 3) * Real.cos (3 * t) := rfl

/-- Polynomial expression in $\sin t$ for `(nephroidParam t).1`. -/
theorem nephroidParam_fst_eq_sin_poly (t : ℝ) :
    (nephroidParam t).1 = 2 * Real.sin t - (4 / 3) * Real.sin t ^ 3 := by
  simp only [nephroidParam_fst, Real.sin_three_mul]; ring

/-- Polynomial expression in $\cos t$ for `(nephroidParam t).2`. -/
theorem nephroidParam_snd_eq_cos_poly (t : ℝ) :
    (nephroidParam t).2 = (4 / 3) * Real.cos t ^ 3 := by
  simp only [nephroidParam_snd, Real.cos_three_mul]; ring

/-- Reflection symmetry of `nephroidParam` across the $y$-axis. -/
lemma nephroidParam_neg (t : ℝ) :
    nephroidParam (-t) = (-(nephroidParam t).1, (nephroidParam t).2) := by
  simp only [nephroidParam_def, mul_neg, Real.sin_neg, Real.cos_neg]; ext <;> ring

/-- Apex evaluation `nephroidParam 0 = (0, 4 / 3)`. -/
@[simp] lemma nephroidParam_zero : nephroidParam 0 = (0, 4 / 3) := by
  ext <;> simp only [nephroidParam_fst_eq_sin_poly, nephroidParam_snd_eq_cos_poly,
    Real.sin_zero, Real.cos_zero] <;> norm_num

/-- Right cusp evaluation `nephroidParam (π / 2) = (2 / 3, 0)`. -/
@[simp] lemma nephroidParam_pi_div_two : nephroidParam (Real.pi / 2) = (2 / 3, 0) := by
  ext <;> simp only [nephroidParam_fst_eq_sin_poly, nephroidParam_snd_eq_cos_poly,
    Real.sin_pi_div_two, Real.cos_pi_div_two] <;> norm_num

/-- Left cusp evaluation `nephroidParam (-π / 2) = (-2 / 3, 0)`. -/
@[simp] lemma nephroidParam_neg_pi_div_two : nephroidParam (-Real.pi / 2) = (-2 / 3, 0) := by
  rw [show (-Real.pi / 2 : ℝ) = -(Real.pi / 2) by ring, nephroidParam_neg,
    nephroidParam_pi_div_two]
  ext <;> norm_num

/-- Every point on `nephroidParam` satisfies $(x^2 + y^2 - 4/9)^3 = (4/3) y^2$. -/
theorem nephroidParam_satisfies_eq (t : ℝ) :
    ((nephroidParam t).1 ^ 2 + (nephroidParam t).2 ^ 2 - 4 / 9) ^ 3 =
      (4 / 3) * (nephroidParam t).2 ^ 2 := by
  rw [nephroidParam_fst_eq_sin_poly, nephroidParam_snd_eq_cos_poly]
  have hcs : Real.sin t ^ 2 = 1 - Real.cos t ^ 2 := by linarith [Real.cos_sq_add_sin_sq t]
  have hrad :
      (2 * Real.sin t - (4 / 3) * Real.sin t ^ 3) ^ 2 + ((4 / 3) * Real.cos t ^ 3) ^ 2 - 4 / 9 =
        (4 / 3) * Real.cos t ^ 2 := by
    rw [show (2 * Real.sin t - (4 / 3) * Real.sin t ^ 3) ^ 2 =
        4 * Real.sin t ^ 2 - (16 / 3) * (Real.sin t ^ 2) ^ 2 +
          (16 / 9) * (Real.sin t ^ 2) ^ 3 by ring, hcs]; ring
  rw [hrad]; ring

/-- Exact implicit degree-6 algebraic characterization of the nephroid image. -/
theorem mem_range_nephroidParam_iff (x y : ℝ) :
    (x ^ 2 + y ^ 2 - 4 / 9) ^ 3 = (4 / 3) * y ^ 2 ↔ ∃ t : ℝ, nephroidParam t = (x, y) := by
  constructor
  · intro heq
    have hcube_nonneg : 0 ≤ (x ^ 2 + y ^ 2 - 4 / 9) ^ 3 := by rw [heq]; positivity
    have hdiff_nonneg : 0 ≤ x ^ 2 + y ^ 2 - 4 / 9 := by
      by_contra hlt; push Not at hlt
      have : (x ^ 2 + y ^ 2 - 4 / 9) * (x ^ 2 + y ^ 2 - 4 / 9) ^ 2 < 0 :=
        mul_neg_of_neg_of_pos hlt (sq_pos_of_neg hlt)
      linarith [show (x ^ 2 + y ^ 2 - 4 / 9) ^ 3 =
        (x ^ 2 + y ^ 2 - 4 / 9) * (x ^ 2 + y ^ 2 - 4 / 9) ^ 2 by ring]
    let u := Real.sqrt ((3 / 4) * (x ^ 2 + y ^ 2 - 4 / 9))
    have hu_nonneg : 0 ≤ u := Real.sqrt_nonneg _
    have hu_sq : u ^ 2 = (3 / 4) * (x ^ 2 + y ^ 2 - 4 / 9) := Real.sq_sqrt (by positivity)
    have hsum_eq : x ^ 2 + y ^ 2 - 4 / 9 = (4 / 3) * u ^ 2 := by linarith
    have hy_sq : y ^ 2 = ((4 / 3) * u ^ 3) ^ 2 := by
      have : (4 / 3) * y ^ 2 = ((4 / 3) * u ^ 2) ^ 3 := by rw [← hsum_eq, heq]
      linarith
    have hx_sq : x ^ 2 = (4 / 9) * (1 - u ^ 2) * (1 + 2 * u ^ 2) ^ 2 := by linarith [hsum_eq, hy_sq]
    have hu_sq_le : u ^ 2 ≤ 1 := by
      by_contra hgt; push Not at hgt
      have hpos : 0 < (1 + 2 * u ^ 2) ^ 2 := by positivity
      have : (4 / 9 : ℝ) * (1 - u ^ 2) * (1 + 2 * u ^ 2) ^ 2 < 0 := by nlinarith
      linarith [sq_nonneg x]
    let c := if 0 ≤ y then u else -u
    have hc_ge : -1 ≤ c := by dsimp only [c]; split_ifs <;> nlinarith
    have hc_le : c ≤ 1 := by dsimp only [c]; split_ifs <;> nlinarith
    have hc_sq : c ^ 2 = u ^ 2 := by dsimp only [c]; split_ifs <;> ring
    have hy_eq : y = (4 / 3) * c ^ 3 := by
      dsimp only [c]; split_ifs with hy0
      · exact sq_eq_sq₀ hy0 (by positivity) |>.mp hy_sq
      · have hneg : 0 ≤ -y := by linarith [not_le.mp hy0]
        have h43 : 0 ≤ (4 / 3) * u ^ 3 := by positivity
        linarith [(sq_eq_sq₀ hneg h43).mp (by simpa [neg_sq] using hy_sq)]
    let t₀ := Real.arccos c; let t := if 0 ≤ x then t₀ else -t₀
    have hcos_t : Real.cos t = c := by
      dsimp only [t, t₀]; split_ifs <;> simp [Real.cos_arccos hc_ge hc_le]
    have hsin_t₀ : Real.sin t₀ = Real.sqrt (1 - u ^ 2) := by
      dsimp only [t₀]; rw [Real.sin_arccos, hc_sq]
    have hsin_sq : Real.sin t ^ 2 = 1 - u ^ 2 := by
      dsimp only [t]; split_ifs
      · rw [hsin_t₀, Real.sq_sqrt (by linarith)]
      · rw [Real.sin_neg, neg_sq, hsin_t₀, Real.sq_sqrt (by linarith)]
    have hx_val : 2 * Real.sin t - (4 / 3) * Real.sin t ^ 3 = x := by
      let k := (2 / 3) * (1 + 2 * u ^ 2)
      have hk_pos : 0 < k := by dsimp only [k]; positivity
      have hfac : 2 * Real.sin t - (4 / 3) * Real.sin t ^ 3 = Real.sin t * k := by
        dsimp only [k]; linear_combination -(4 / 3) * Real.sin t * hsin_sq
      have hsq_eq : (Real.sin t * k) ^ 2 = x ^ 2 := by
        rw [mul_pow, hsin_sq]; dsimp only [k]; linarith [hx_sq]
      rw [hfac]; by_cases hx0 : 0 ≤ x
      · have hs : 0 ≤ Real.sin t := by
          dsimp only [t]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx0 h), hsin_t₀]; positivity
        exact sq_eq_sq₀ (mul_nonneg hs hk_pos.le) hx0 |>.mp hsq_eq
      · have hx_neg : 0 ≤ -x := by linarith [not_le.mp hx0]
        have hs : 0 ≤ -Real.sin t := by
          dsimp only [t]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx0), Real.sin_neg, neg_neg,
            hsin_t₀]; positivity
        have h1 : 0 ≤ -(Real.sin t * k) := by nlinarith [hs, hk_pos]
        linarith [(sq_eq_sq₀ h1 hx_neg).mp (by simpa [neg_sq] using hsq_eq)]
    refine ⟨t, Prod.ext ?_ ?_⟩
    · rw [nephroidParam_fst_eq_sin_poly, hx_val]
    · rw [nephroidParam_snd_eq_cos_poly, hcos_t, ← hy_eq]
  · rintro ⟨t, ht⟩
    have h := nephroidParam_satisfies_eq t
    rwa [ht] at h

/-- Explicit bivariate polynomial of total degree 6 defining the nephroid. -/
@[expose] noncomputable def nephroidPoly : MvPolynomial (Fin 2) ℝ :=
  (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - MvPolynomial.C (4 / 9)) ^ 3 -
    MvPolynomial.C (4 / 3) * MvPolynomial.X 1 ^ 2

/-- Definitional formula for `nephroidPoly`. -/
lemma nephroidPoly_def :
    nephroidPoly =
      (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - MvPolynomial.C (4 / 9)) ^ 3 -
        MvPolynomial.C (4 / 3) * MvPolynomial.X 1 ^ 2 := rfl

/-- Evaluation formula for `nephroidPoly` at `![x, y]`. -/
@[simp] lemma eval_nephroidPoly (x y : ℝ) :
    MvPolynomial.eval ![x, y] nephroidPoly =
      (x ^ 2 + y ^ 2 - 4 / 9) ^ 3 - (4 / 3) * y ^ 2 := by simp [nephroidPoly]

/-- `nephroidPoly` is a nonzero bivariate polynomial. -/
lemma nephroidPoly_ne_zero : nephroidPoly ≠ 0 := by
  intro h0; have h := congrArg (MvPolynomial.eval ![0, 0]) h0
  simp only [eval_nephroidPoly, map_zero] at h; norm_num at h

/-- `nephroidPoly` vanishes at `![x, y]` if and only if `(x, y)` lies on `nephroidParam`. -/
theorem eval_nephroidPoly_eq_zero_iff (x y : ℝ) :
    MvPolynomial.eval ![x, y] nephroidPoly = 0 ↔ ∃ t : ℝ, nephroidParam t = (x, y) := by
  rw [eval_nephroidPoly, sub_eq_zero, mem_range_nephroidParam_iff]

end NephroidAlgebra

/-! ### 2. Derivatives, curvature, arc length, and the $C^1 \setminus C^2$ upper half -/

section NephroidCalculus

/-- First derivative of `nephroidParam` at any `t : ℝ`. -/
theorem hasDerivAt_nephroidParam (t : ℝ) :
    HasDerivAt nephroidParam
      (2 * Real.cos t * Real.cos (2 * t), -2 * Real.cos t * Real.sin (2 * t)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ Real.sin s + (1 / 3) * Real.sin (3 * s))
      (2 * Real.cos t * Real.cos (2 * t)) t := by
    have h3 : HasDerivAt (fun s : ℝ ↦ Real.sin (3 * s)) (Real.cos (3 * t) * 3) t :=
      (Real.hasDerivAt_sin (3 * t)).comp t (by simpa using (hasDerivAt_id' t).const_mul 3)
    convert (Real.hasDerivAt_sin t).fun_add (h3.const_mul (1 / 3)) using 1
    rw [Real.cos_three_mul, Real.cos_two_mul]; ring
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.cos s + (1 / 3) * Real.cos (3 * s))
      (-2 * Real.cos t * Real.sin (2 * t)) t := by
    have h3 : HasDerivAt (fun s : ℝ ↦ Real.cos (3 * s)) (-Real.sin (3 * t) * 3) t :=
      (Real.hasDerivAt_cos (3 * t)).comp t (by simpa using (hasDerivAt_id' t).const_mul 3)
    convert (Real.hasDerivAt_cos t).fun_add (h3.const_mul (1 / 3)) using 1
    rw [Real.sin_three_mul, Real.sin_two_mul]
    linear_combination -4 * Real.sin t * Real.cos_sq_add_sin_sq t
  exact h1.prodMk h2

/-- Coordinate formula for `deriv nephroidParam t`. -/
lemma deriv_nephroidParam (t : ℝ) :
    deriv nephroidParam t =
      (2 * Real.cos t * Real.cos (2 * t), -2 * Real.cos t * Real.sin (2 * t)) :=
  (hasDerivAt_nephroidParam t).deriv

/-- Second derivative of `nephroidParam` at any `t : ℝ`. -/
theorem hasDerivAt_deriv_nephroidParam (t : ℝ) :
    HasDerivAt (deriv nephroidParam)
      (-2 * Real.sin t * Real.cos (2 * t) - 4 * Real.cos t * Real.sin (2 * t),
        2 * Real.sin t * Real.sin (2 * t) - 4 * Real.cos t * Real.cos (2 * t)) t := by
  rw [show deriv nephroidParam = fun s : ℝ ↦
      (2 * Real.cos s * Real.cos (2 * s), -2 * Real.cos s * Real.sin (2 * s))
    from funext deriv_nephroidParam]
  have hcos2 : HasDerivAt (fun s : ℝ ↦ Real.cos (2 * s)) (-Real.sin (2 * t) * 2) t :=
    (Real.hasDerivAt_cos (2 * t)).comp t (by simpa using (hasDerivAt_id' t).const_mul 2)
  have hsin2 : HasDerivAt (fun s : ℝ ↦ Real.sin (2 * s)) (Real.cos (2 * t) * 2) t :=
    (Real.hasDerivAt_sin (2 * t)).comp t (by simpa using (hasDerivAt_id' t).const_mul 2)
  have hx : HasDerivAt (fun s : ℝ ↦ 2 * Real.cos s * Real.cos (2 * s))
      (-2 * Real.sin t * Real.cos (2 * t) - 4 * Real.cos t * Real.sin (2 * t)) t := by
    convert ((Real.hasDerivAt_cos t).const_mul 2).fun_mul hcos2 using 1; ring
  have hy : HasDerivAt (fun s : ℝ ↦ -2 * Real.cos s * Real.sin (2 * s))
      (2 * Real.sin t * Real.sin (2 * t) - 4 * Real.cos t * Real.cos (2 * t)) t := by
    convert ((Real.hasDerivAt_cos t).const_mul (-2)).fun_mul hsin2 using 1; ring
  exact hx.prodMk hy

/-- Speed formula along `nephroidParam`:
for $t \in [-\pi/2, \pi/2]$, $\|\gamma'(t)\|_2 = 2\cos t$. -/
theorem planarNorm_deriv_nephroidParam {t : ℝ} (ht : t ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2)) :
    Dynamics.planarNorm (deriv nephroidParam t) = 2 * Real.cos t := by
  rw [deriv_nephroidParam, Dynamics.planarNorm_apply]
  have hsq : (2 * Real.cos t * Real.cos (2 * t)) ^ 2 + (-2 * Real.cos t * Real.sin (2 * t)) ^ 2 =
      (2 * Real.cos t) ^ 2 := by
    linear_combination 4 * Real.cos t ^ 2 * Real.cos_sq_add_sin_sq (2 * t)
  have hcos : 0 ≤ Real.cos t := Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1], ht.2⟩
  rw [hsq, Real.sqrt_sq (by positivity)]

/-- Strict positivity of speed along `nephroidParam` on $(-\pi/2, \pi/2)$. -/
lemma planarNorm_deriv_nephroidParam_pos {t : ℝ} (ht : t ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) :
    0 < Dynamics.planarNorm (deriv nephroidParam t) := by
  rw [planarNorm_deriv_nephroidParam ⟨ht.1.le, ht.2.le⟩]
  exact mul_pos two_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], ht.2⟩)

/-- Curvature determinant along `nephroidParam`: $\det_2(\gamma'(t), \gamma''(t)) = -8\cos^2 t$. -/
theorem planarDet_deriv_nephroidParam (t : ℝ) :
    Dynamics.planarDet (deriv nephroidParam t) (deriv (deriv nephroidParam) t) =
      -8 * Real.cos t ^ 2 := by
  rw [deriv_nephroidParam, (hasDerivAt_deriv_nephroidParam t).deriv, Dynamics.planarDet_apply]
  linear_combination -8 * Real.cos t ^ 2 * Real.cos_sq_add_sin_sq (2 * t)

/-- Non-vanishing of the curvature determinant of `nephroidParam` on $(-\pi/2, \pi/2)$. -/
theorem planarDet_deriv_nephroidParam_ne_zero {t : ℝ}
    (ht : t ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) :
    Dynamics.planarDet (deriv nephroidParam t) (deriv (deriv nephroidParam) t) ≠ 0 := by
  rw [planarDet_deriv_nephroidParam]
  exact mul_ne_zero (by norm_num)
    (pow_ne_zero 2 (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], ht.2⟩).ne')

/-- Signed curvature of `nephroidParam` on $(-\pi/2, \pi/2)$ equals $-(\cos t)^{-1}$. -/
theorem nephroid_curvature_eq {t : ℝ} (ht : t ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) :
    Dynamics.planarDet (deriv nephroidParam t) (deriv (deriv nephroidParam) t) /
        Dynamics.planarNorm (deriv nephroidParam t) ^ 3 = -(Real.cos t)⁻¹ := by
  rw [planarDet_deriv_nephroidParam, planarNorm_deriv_nephroidParam ⟨ht.1.le, ht.2.le⟩]
  field_simp [(Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], ht.2⟩).ne']; ring

/-- As $t \to (\pi/2)^-$, the signed curvature $-(\cos t)^{-1}$ diverges to $-\infty$. -/
theorem nephroid_curvature_tendsto_atBot_right :
    Filter.Tendsto (fun t : ℝ ↦ -(Real.cos t)⁻¹)
      (nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2))) Filter.atBot := by
  have h1 : Filter.Tendsto Real.cos (𝓝 (Real.pi / 2)) (𝓝 0) := by
    simpa [Real.cos_pi_div_two] using
      (Real.continuous_cos.continuousAt (x := Real.pi / 2)).tendsto
  refine Filter.tendsto_neg_atTop_atBot.comp (tendsto_inv_nhdsGT_zero.comp
    (tendsto_nhdsWithin_iff.mpr ⟨h1.mono_left nhdsWithin_le_nhds, ?_⟩))
  filter_upwards [Ioo_mem_nhdsLT (by linarith [Real.pi_pos] : (-Real.pi / 2 : ℝ) < Real.pi / 2)]
    with t ht
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], ht.2⟩

/-- As $t \to (-\pi/2)^+$, the signed curvature $-(\cos t)^{-1}$ diverges to $-\infty$. -/
theorem nephroid_curvature_tendsto_atBot_left :
    Filter.Tendsto (fun t : ℝ ↦ -(Real.cos t)⁻¹)
      (nhdsWithin (-Real.pi / 2) (Set.Ioi (-Real.pi / 2))) Filter.atBot := by
  have h1 : Filter.Tendsto Real.cos (𝓝 (-Real.pi / 2)) (𝓝 0) := by
    have hcos0 : Real.cos (-Real.pi / 2) = 0 := by
      rw [show (-Real.pi / 2 : ℝ) = -(Real.pi / 2) by ring, Real.cos_neg, Real.cos_pi_div_two]
    simpa [hcos0] using (Real.continuous_cos.continuousAt (x := -Real.pi / 2)).tendsto
  refine Filter.tendsto_neg_atTop_atBot.comp (tendsto_inv_nhdsGT_zero.comp
    (tendsto_nhdsWithin_iff.mpr ⟨h1.mono_left nhdsWithin_le_nhds, ?_⟩))
  filter_upwards [Ioo_mem_nhdsGT (by linarith [Real.pi_pos] : (-Real.pi / 2 : ℝ) < Real.pi / 2)]
    with t ht
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], ht.2⟩

/-- **Arc length formula for the upper nephroid**. -/
theorem nephroid_arcLength_eq {t₁ t₂ : ℝ} (ht₁ : -Real.pi / 2 ≤ t₁) (ht₁₂ : t₁ ≤ t₂)
    (ht₂ : t₂ ≤ Real.pi / 2) :
    ∫ t in t₁..t₂, Dynamics.planarNorm (deriv nephroidParam t) =
      2 * (Real.sin t₂ - Real.sin t₁) := by
  have hcongr : Set.EqOn (fun t ↦ Dynamics.planarNorm (deriv nephroidParam t))
      (fun t ↦ 2 * Real.cos t) (Set.uIcc t₁ t₂) := fun t ht ↦ by
    rw [Set.uIcc_of_le ht₁₂] at ht
    exact planarNorm_deriv_nephroidParam ⟨le_trans ht₁ ht.1, le_trans ht.2 ht₂⟩
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ (Real.hasDerivAt_sin t).const_mul 2)
      ((continuous_const.mul Real.continuous_cos).intervalIntegrable t₁ t₂)]
  ring

private noncomputable def nephroidHalfArc (t : ℝ) : ℝ × ℝ :=
  (if t ≤ 0 then t + 2 / 3
   else if t ≤ 4 then 2 * (1 - t / 2) - (4 / 3) * (1 - t / 2) ^ 3
   else t - 14 / 3,
   (4 / 3) * ((t * (4 - t) / 4) * Real.sqrt (t * (4 - t) / 4)))

private noncomputable def nephroidHalfArcDeriv (t : ℝ) : ℝ × ℝ :=
  (1 - max 0 (t * (4 - t) / 2), (2 - t) * Real.sqrt (t * (4 - t) / 4))

private lemma hasDerivAt_mul_sqrt (u : ℝ) :
    HasDerivAt (fun v : ℝ ↦ v * Real.sqrt v) ((3 / 2) * Real.sqrt u) u := by
  rcases lt_trichotomy u 0 with hu_neg | rfl | hu_pos
  · have hev : (fun v : ℝ ↦ v * Real.sqrt v) =ᶠ[𝓝 u] fun _ ↦ 0 := by
      filter_upwards [Iio_mem_nhds hu_neg] with v hv
      rw [Real.sqrt_eq_zero_of_nonpos hv.le, mul_zero]
    rw [Real.sqrt_eq_zero_of_nonpos hu_neg.le, mul_zero]
    exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [Real.sqrt_zero, mul_zero, hasDerivAt_iff_tendsto_slope]
    have hsl : ∀ v ∈ ({0}ᶜ : Set ℝ), Real.sqrt v = slope (fun x : ℝ ↦ x * Real.sqrt x) 0 v := by
      intro v hv; rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hv
      simp only [slope_def_field, Real.sqrt_zero, mul_zero, sub_zero]
      rw [mul_div_cancel_left₀ _ hv]
    exact (by simpa [Real.sqrt_zero] using (Real.continuous_sqrt.continuousAt (x := 0)).tendsto
      |>.mono_left nhdsWithin_le_nhds : Filter.Tendsto Real.sqrt (𝓝[≠] 0) (𝓝 0)).congr'
        (eventually_nhdsWithin_of_forall hsl)
  · convert (hasDerivAt_id' u).fun_mul (Real.hasDerivAt_sqrt hu_pos.ne') using 1
    have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu_pos.le
    field_simp [(Real.sqrt_ne_zero'.mpr hu_pos)]; linarith [hsq]

private lemma nephroidHalfArc_fst_eq_poly {t : ℝ} (ht0 : 0 ≤ t) (ht4 : t ≤ 4) :
    (nephroidHalfArc t).1 = 2 * (1 - t / 2) - (4 / 3) * (1 - t / 2) ^ 3 := by
  dsimp only [nephroidHalfArc]; rcases eq_or_lt_of_le ht0 with rfl | hpos
  · norm_num
  · simp [not_le.mpr hpos, ht4]

private lemma nephroidHalfArc_fst_deriv_poly {t : ℝ} (ht0 : 0 ≤ t) (ht4 : t ≤ 4) :
    (nephroidHalfArcDeriv t).1 = 2 * (1 - t / 2) ^ 2 - 1 := by
  dsimp only [nephroidHalfArcDeriv]
  rw [max_eq_right (div_nonneg (mul_nonneg ht0 (sub_nonneg.mpr ht4)) (by norm_num))]; ring

private lemma hasDerivAt_nephroidHalfArc (t : ℝ) :
    HasDerivAt nephroidHalfArc (nephroidHalfArcDeriv t) t := by
  have hy : HasDerivAt
      (fun s : ℝ ↦ (4 / 3) * ((s * (4 - s) / 4) * Real.sqrt (s * (4 - s) / 4)))
      ((2 - t) * Real.sqrt (t * (4 - t) / 4)) t := by
    have hu : HasDerivAt (fun s : ℝ ↦ s * (4 - s) / 4) ((2 - t) / 2) t := by
      convert (((hasDerivAt_id' t).fun_mul
        ((hasDerivAt_const t (4 : ℝ)).fun_sub (hasDerivAt_id' t))).div_const 4) using 1; ring
    have hc : HasDerivAt (fun s : ℝ ↦ (s * (4 - s) / 4) * Real.sqrt (s * (4 - s) / 4))
        ((3 / 2) * Real.sqrt (t * (4 - t) / 4) * ((2 - t) / 2)) t := by
      simpa only [Function.comp_def] using (hasDerivAt_mul_sqrt (t * (4 - t) / 4)).comp t hu
    convert hc.const_mul (4 / 3) using 1; ring
  have hp : ∀ s : ℝ, HasDerivAt
      (fun r : ℝ ↦ 2 * (1 - r / 2) - (4 / 3) * (1 - r / 2) ^ 3)
      (2 * (1 - s / 2) ^ 2 - 1) s := fun s ↦ by
    have hs : HasDerivAt (fun r : ℝ ↦ 1 - r / 2) (-1 / 2) s := by
      convert (hasDerivAt_const s (1 : ℝ)).fun_sub ((hasDerivAt_id' s).div_const 2) using 1
      norm_num
    convert (hs.const_mul 2).fun_sub ((hs.pow 3).const_mul (4 / 3)) using 1; ring
  have hx : HasDerivAt (fun s : ℝ ↦ (nephroidHalfArc s).1) (nephroidHalfArcDeriv t).1 t := by
    rcases lt_trichotomy t 0 with ht0 | rfl | ht0
    · have hev : (fun r : ℝ ↦ (nephroidHalfArc r).1) =ᶠ[𝓝 t] fun r ↦ r + 2 / 3 := by
        filter_upwards [Iio_mem_nhds ht0] with r hr; simp [nephroidHalfArc, hr.out.le]
      simpa [nephroidHalfArcDeriv, max_eq_left (by nlinarith : t * (4 - t) / 2 ≤ 0)] using
        ((hasDerivAt_id' t).add_const (2 / 3)).congr_of_eventuallyEq hev
    · have hleft : HasDerivWithinAt (fun r : ℝ ↦ (nephroidHalfArc r).1) 1 (Set.Iic 0) 0 :=
        (((hasDerivAt_id' (0 : ℝ)).add_const (2 / 3)).hasDerivWithinAt).congr
          (fun r hr ↦ by simp [nephroidHalfArc, hr.out]) (by simp [nephroidHalfArc])
      have hright : HasDerivWithinAt (fun r : ℝ ↦ (nephroidHalfArc r).1) 1 (Set.Ici 0) 0 := by
        have heq : (fun r : ℝ ↦ (nephroidHalfArc r).1) =ᶠ[nhdsWithin 0 (Set.Ici 0)]
            fun r ↦ 2 * (1 - r / 2) - (4 / 3) * (1 - r / 2) ^ 3 := by
          filter_upwards [Ico_mem_nhdsGE (by norm_num : (0 : ℝ) < 4)] with r hr
          exact nephroidHalfArc_fst_eq_poly hr.1 hr.2.le
        convert ((hp 0).hasDerivWithinAt (s := Set.Ici 0)).congr_of_eventuallyEq heq
          (by norm_num [nephroidHalfArc]) using 1; norm_num
      have hunion := hleft.union hright
      rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
      simpa [nephroidHalfArcDeriv] using hunion
    · rcases lt_trichotomy t 4 with ht4 | rfl | ht4
      · have hev : (fun r : ℝ ↦ (nephroidHalfArc r).1) =ᶠ[𝓝 t]
            fun r ↦ 2 * (1 - r / 2) - (4 / 3) * (1 - r / 2) ^ 3 := by
          filter_upwards [Ioo_mem_nhds ht0 ht4] with r hr
          exact nephroidHalfArc_fst_eq_poly hr.1.le hr.2.le
        rw [nephroidHalfArc_fst_deriv_poly ht0.le ht4.le]
        exact (hp t).congr_of_eventuallyEq hev
      · have hleft : HasDerivWithinAt (fun r : ℝ ↦ (nephroidHalfArc r).1) 1 (Set.Iic 4) 4 := by
          have heq : (fun r : ℝ ↦ (nephroidHalfArc r).1) =ᶠ[nhdsWithin 4 (Set.Iic 4)]
              fun r ↦ 2 * (1 - r / 2) - (4 / 3) * (1 - r / 2) ^ 3 := by
            filter_upwards [Ioc_mem_nhdsLE (by norm_num : (0 : ℝ) < 4)] with r hr
            exact nephroidHalfArc_fst_eq_poly hr.1.le hr.2
          convert ((hp 4).hasDerivWithinAt (s := Set.Iic 4)).congr_of_eventuallyEq heq
            (by norm_num [nephroidHalfArc]) using 1; norm_num
        have hright : HasDerivWithinAt (fun r : ℝ ↦ (nephroidHalfArc r).1) 1 (Set.Ici 4) 4 :=
          (((hasDerivAt_id' (4 : ℝ)).sub_const (14 / 3)).hasDerivWithinAt).congr
            (fun r hr ↦ by
              rcases eq_or_lt_of_le hr.out with rfl | hgt
              · norm_num [nephroidHalfArc]
              · simp [nephroidHalfArc, show ¬ r ≤ 0 by linarith, show ¬ r ≤ 4 by linarith])
            (by norm_num [nephroidHalfArc])
        have hunion := hleft.union hright
        rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
        simpa [nephroidHalfArcDeriv] using hunion
      · have hev : (fun r : ℝ ↦ (nephroidHalfArc r).1) =ᶠ[𝓝 t] fun r ↦ r - 14 / 3 := by
          filter_upwards [Ioi_mem_nhds ht4] with r hr
          simp [nephroidHalfArc, show ¬ r ≤ 0 by linarith [hr.out],
            show ¬ r ≤ 4 by linarith [hr.out]]
        simpa [nephroidHalfArcDeriv, max_eq_left (by nlinarith : t * (4 - t) / 2 ≤ 0)] using
          ((hasDerivAt_id' t).sub_const (14 / 3)).congr_of_eventuallyEq hev
  exact hx.prodMk hy

private lemma continuous_nephroidHalfArcDeriv : Continuous nephroidHalfArcDeriv :=
  (continuous_const.sub (continuous_const.max
    ((continuous_id.mul (continuous_const.sub continuous_id)).div_const 2))).prodMk
    ((continuous_const.sub continuous_id).mul (Real.continuous_sqrt.comp
      ((continuous_id.mul (continuous_const.sub continuous_id)).div_const 4)))

private lemma nephroidHalfArc_periodic_overlap {t : ℝ} (ht1 : -4 / 3 < t) (ht2 : t < 0) :
    nephroidHalfArc (t + 16 / 3) = nephroidHalfArc t := by
  have hu1 : (t + 16 / 3) * (4 - (t + 16 / 3)) / 4 ≤ 0 := by nlinarith
  have hu2 : t * (4 - t) / 4 ≤ 0 := by nlinarith
  ext
  · simp [nephroidHalfArc, ht2.le, show ¬ t + 16 / 3 ≤ 0 by linarith,
      show ¬ t + 16 / 3 ≤ 4 by linarith]; ring
  · simp [nephroidHalfArc, Real.sqrt_eq_zero_of_nonpos hu1, Real.sqrt_eq_zero_of_nonpos hu2]

/-- Unit-speed periodic $C^1$ closed curve parameterizing the upper half of the nephroid together
with the inserted horizontal segment $[-2/3, 2/3] \times \{0\}$, of period $16/3$. -/
noncomputable def nephroidHalfClosedCurve (t : ℝ) : ℝ × ℝ :=
  nephroidHalfArc (t - (16 / 3 : ℝ) * (⌊t / (16 / 3 : ℝ)⌋ : ℝ))

/-- Periodicity of `nephroidHalfClosedCurve` with period $16 / 3$. -/
theorem nephroidHalfClosedCurve_periodic :
    Function.Periodic nephroidHalfClosedCurve (16 / 3) := fun t ↦ by
  have hdiv : (t + 16 / 3) / (16 / 3) = t / (16 / 3) + 1 := by ring
  dsimp only [nephroidHalfClosedCurve]
  rw [hdiv, Int.floor_add_one, Int.cast_add, Int.cast_one]; congr 1; ring

private lemma nephroidHalfClosedCurve_eq_nephroidHalfArc {t : ℝ}
    (ht1 : -4 / 3 < t) (ht2 : t < 16 / 3) :
    nephroidHalfClosedCurve t = nephroidHalfArc t := by
  dsimp only [nephroidHalfClosedCurve]
  rcases lt_or_ge t 0 with hneg | hnonneg
  · have hfl : ⌊t / (16 / 3 : ℝ)⌋ = -1 :=
      Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
    rw [hfl]
    simpa [sub_neg_eq_add] using nephroidHalfArc_periodic_overlap ht1 hneg
  · have hfl : ⌊t / (16 / 3 : ℝ)⌋ = 0 :=
      Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
    rw [hfl]; simp

/-- On $[0, 4]$, `nephroidHalfClosedCurve t` matches `nephroidParam (Real.arcsin (1 - t / 2))`. -/
theorem nephroidHalfClosedCurve_eq_nephroidParam {t : ℝ} (ht : t ∈ Set.Icc 0 4) :
    nephroidHalfClosedCurve t = nephroidParam (Real.arcsin (1 - t / 2)) := by
  rw [nephroidHalfClosedCurve_eq_nephroidHalfArc (by linarith [ht.1]) (by linarith [ht.2])]
  have hsin := Real.sin_arcsin (by linarith [ht.2] : -1 ≤ 1 - t / 2) (by linarith [ht.1])
  have hcos := Real.cos_arcsin (1 - t / 2)
  have h1s : 1 - (1 - t / 2) ^ 2 = t * (4 - t) / 4 := by ring
  ext
  · rw [nephroidHalfArc_fst_eq_poly ht.1 ht.2, nephroidParam_fst_eq_sin_poly, hsin]
  · dsimp only [nephroidHalfArc]; rw [nephroidParam_snd_eq_cos_poly, hcos, h1s]
    have hnonneg : 0 ≤ t * (4 - t) / 4 :=
      div_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (by norm_num)
    rw [show Real.sqrt (t * (4 - t) / 4) ^ 3 =
        (Real.sqrt (t * (4 - t) / 4)) ^ 2 * Real.sqrt (t * (4 - t) / 4) by ring,
      Real.sq_sqrt hnonneg]

/-- For every $u \in [-\pi/2, \pi/2]$, `nephroidHalfClosedCurve (2 * (1 - Real.sin u))`
recovers `nephroidParam u`. -/
theorem nephroidHalfClosedCurve_param_eq {u : ℝ} (hu : u ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2)) :
    nephroidHalfClosedCurve (2 * (1 - Real.sin u)) = nephroidParam u := by
  rw [nephroidHalfClosedCurve_eq_nephroidParam
      ⟨by linarith [Real.sin_le_one u], by linarith [Real.neg_one_le_sin u]⟩,
    show 1 - 2 * (1 - Real.sin u) / 2 = Real.sin u by ring,
    Real.arcsin_sin (by linarith [hu.1]) hu.2]

/-- On $[4, 16 / 3]$, `nephroidHalfClosedCurve t` traces $[-2/3, 2/3] \times \{0\}$. -/
theorem nephroidHalfClosedCurve_segment {t : ℝ} (ht : t ∈ Set.Icc 4 (16 / 3)) :
    nephroidHalfClosedCurve t = (t - 14 / 3, 0) := by
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · have h0 := nephroidHalfClosedCurve_periodic 0; rw [zero_add] at h0
    rw [h0, nephroidHalfClosedCurve_eq_nephroidHalfArc (by norm_num) (by norm_num)]
    norm_num [nephroidHalfArc]
  · rw [nephroidHalfClosedCurve_eq_nephroidHalfArc (by linarith [ht.1]) hlt]
    rcases eq_or_lt_of_le ht.1 with rfl | hgt
    · norm_num [nephroidHalfArc]
    · simp [nephroidHalfArc, show ¬ t ≤ 0 by linarith, show ¬ t ≤ 4 by linarith,
        Real.sqrt_eq_zero_of_nonpos (by nlinarith : t * (4 - t) / 4 ≤ 0)]

/-- Junction point evaluation `nephroidHalfClosedCurve 0 = (2 / 3, 0)`. -/
@[simp] lemma nephroidHalfClosedCurve_zero : nephroidHalfClosedCurve 0 = (2 / 3, 0) := by
  simpa using nephroidHalfClosedCurve_eq_nephroidParam ⟨le_rfl, by norm_num⟩

/-- Junction point evaluation `nephroidHalfClosedCurve 4 = (-2 / 3, 0)`. -/
@[simp] lemma nephroidHalfClosedCurve_four : nephroidHalfClosedCurve 4 = (-2 / 3, 0) := by
  rw [nephroidHalfClosedCurve_segment ⟨le_rfl, by norm_num⟩]; norm_num

/-- Full image of `nephroidHalfClosedCurve`. -/
theorem range_nephroidHalfClosedCurve :
    Set.range nephroidHalfClosedCurve =
      nephroidParam '' Set.Icc (-Real.pi / 2) (Real.pi / 2) ∪
        Set.Icc (-2 / 3 : ℝ) (2 / 3) ×ˢ {0} := by
  ext p; constructor
  · rintro ⟨t, rfl⟩
    let k := ⌊t / (16 / 3 : ℝ)⌋; let τ := t - (16 / 3 : ℝ) * (k : ℝ)
    have hτ_ge : 0 ≤ τ := by
      have := Int.floor_le (t / (16 / 3 : ℝ)); dsimp only [τ, k]; linarith
    have hτ_lt : τ < 16 / 3 := by
      have := Int.lt_floor_add_one (t / (16 / 3 : ℝ)); dsimp only [τ, k]; linarith
    have hper : nephroidHalfClosedCurve t = nephroidHalfClosedCurve τ := by
      simpa [τ, zsmul_eq_mul, mul_comm, sub_add_cancel] using
        nephroidHalfClosedCurve_periodic.zsmul k τ
    rw [hper]; by_cases hτ4 : τ ≤ 4
    · left; rw [nephroidHalfClosedCurve_eq_nephroidParam ⟨hτ_ge, hτ4⟩]
      exact ⟨Real.arcsin (1 - τ / 2),
        ⟨by linarith [Real.neg_pi_div_two_le_arcsin (1 - τ / 2)], Real.arcsin_le_pi_div_two _⟩, rfl⟩
    · right; rw [nephroidHalfClosedCurve_segment ⟨le_of_not_ge hτ4, hτ_lt.le⟩]
      exact ⟨⟨by linarith, by linarith⟩, rfl⟩
  · rintro (⟨u, hu, rfl⟩ | ⟨⟨hx1, hx2⟩, hy0⟩)
    · exact ⟨2 * (1 - Real.sin u), nephroidHalfClosedCurve_param_eq hu⟩
    · rw [Set.mem_singleton_iff] at hy0
      refine ⟨p.1 + 14 / 3, ?_⟩
      rw [nephroidHalfClosedCurve_segment ⟨by linarith, by linarith⟩]; ext <;> simp [hy0]

private lemma nephroidHalfClosedCurve_eventuallyEq_shift (t : ℝ) :
    let k := ⌊t / (16 / 3 : ℝ)⌋
    nephroidHalfClosedCurve =ᶠ[𝓝 t] fun s ↦ nephroidHalfArc (s - (16 / 3 : ℝ) * (k : ℝ)) := by
  intro k
  have hτ_ge : 0 ≤ t - (16 / 3 : ℝ) * (k : ℝ) := by
    have := Int.floor_le (t / (16 / 3 : ℝ)); dsimp only [k]; linarith
  have hτ_lt : t - (16 / 3 : ℝ) * (k : ℝ) < 16 / 3 := by
    have := Int.lt_floor_add_one (t / (16 / 3 : ℝ)); dsimp only [k]; linarith
  have hmem : t ∈ Set.Ioo ((16 / 3 : ℝ) * k - 4 / 3) ((16 / 3 : ℝ) * k + 16 / 3) :=
    ⟨by linarith, by linarith⟩
  filter_upwards [isOpen_Ioo.mem_nhds hmem] with s hs
  have hper : nephroidHalfClosedCurve s =
      nephroidHalfClosedCurve (s - (16 / 3 : ℝ) * (k : ℝ)) := by
    simpa [zsmul_eq_mul, mul_comm, sub_add_cancel] using
      nephroidHalfClosedCurve_periodic.zsmul k (s - (16 / 3 : ℝ) * (k : ℝ))
  rw [hper]
  exact nephroidHalfClosedCurve_eq_nephroidHalfArc (by linarith [hs.1]) (by linarith [hs.2])

private lemma hasDerivAt_nephroidHalfClosedCurve (t : ℝ) :
    let k := ⌊t / (16 / 3 : ℝ)⌋
    HasDerivAt nephroidHalfClosedCurve (nephroidHalfArcDeriv (t - (16 / 3 : ℝ) * (k : ℝ))) t := by
  intro k
  have hshift : HasDerivAt (fun s : ℝ ↦ s - (16 / 3 : ℝ) * (k : ℝ)) 1 t := by
    simpa using (hasDerivAt_id' t).sub_const ((16 / 3 : ℝ) * (k : ℝ))
  have hcomp : HasDerivAt (fun s : ℝ ↦ nephroidHalfArc (s - (16 / 3 : ℝ) * (k : ℝ)))
      ((1 : ℝ) • nephroidHalfArcDeriv (t - (16 / 3 : ℝ) * (k : ℝ))) t := by
    simpa only [Function.comp_def] using
      (hasDerivAt_nephroidHalfArc (t - (16 / 3 : ℝ) * (k : ℝ))).scomp t hshift
  rw [one_smul] at hcomp
  exact hcomp.congr_of_eventuallyEq (nephroidHalfClosedCurve_eventuallyEq_shift t)

/-- `nephroidHalfClosedCurve` is $C^1$ differentiable everywhere on $\mathbb{R}$. -/
theorem contDiff_one_nephroidHalfClosedCurve : ContDiff ℝ 1 nephroidHalfClosedCurve := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_nephroidHalfClosedCurve t).differentiableAt,
    continuous_iff_continuousAt.mpr fun t ↦ ?_⟩
  let k := ⌊t / (16 / 3 : ℝ)⌋
  have hev : deriv nephroidHalfClosedCurve =ᶠ[𝓝 t]
      fun s ↦ nephroidHalfArcDeriv (s - (16 / 3 : ℝ) * (k : ℝ)) := by
    filter_upwards [(nephroidHalfClosedCurve_eventuallyEq_shift t).eventually_nhds] with s hs
    have hshift : HasDerivAt (fun r : ℝ ↦ r - (16 / 3 : ℝ) * (k : ℝ)) 1 s := by
      simpa using (hasDerivAt_id' s).sub_const ((16 / 3 : ℝ) * (k : ℝ))
    have hcomp : HasDerivAt (fun r : ℝ ↦ nephroidHalfArc (r - (16 / 3 : ℝ) * (k : ℝ)))
        ((1 : ℝ) • nephroidHalfArcDeriv (s - (16 / 3 : ℝ) * (k : ℝ))) s := by
      simpa only [Function.comp_def] using
        (hasDerivAt_nephroidHalfArc (s - (16 / 3 : ℝ) * (k : ℝ))).scomp s hshift
    rw [one_smul] at hcomp
    exact (hcomp.congr_of_eventuallyEq hs).deriv
  exact (continuous_nephroidHalfArcDeriv.continuousAt.comp
    (continuousAt_id.sub continuousAt_const)).congr hev.symm

/-- `nephroidHalfClosedCurve` has constant unit speed $\|\gamma'(t)\|_2 = 1$ everywhere. -/
theorem planarNorm_deriv_nephroidHalfClosedCurve (t : ℝ) :
    Dynamics.planarNorm (deriv nephroidHalfClosedCurve t) = 1 := by
  let k := ⌊t / (16 / 3 : ℝ)⌋; let τ := t - (16 / 3 : ℝ) * (k : ℝ)
  have hτ_ge : 0 ≤ τ := by
    have := Int.floor_le (t / (16 / 3 : ℝ)); dsimp only [τ, k]; linarith
  rw [(hasDerivAt_nephroidHalfClosedCurve t).deriv, Dynamics.planarNorm_apply]
  change Real.sqrt ((nephroidHalfArcDeriv τ).1 ^ 2 + (nephroidHalfArcDeriv τ).2 ^ 2) = 1
  by_cases hτ4 : τ ≤ 4
  · rw [nephroidHalfArc_fst_deriv_poly hτ_ge hτ4]; dsimp only [nephroidHalfArcDeriv]
    have hnonneg : 0 ≤ τ * (4 - τ) / 4 :=
      div_nonneg (mul_nonneg hτ_ge (sub_nonneg.mpr hτ4)) (by norm_num)
    rw [show (2 * (1 - τ / 2) ^ 2 - 1) ^ 2 + ((2 - τ) * Real.sqrt (τ * (4 - τ) / 4)) ^ 2 = 1 by
      rw [mul_pow, Real.sq_sqrt hnonneg]; ring, Real.sqrt_one]
  · have hτ4' : 4 < τ := lt_of_not_ge hτ4
    dsimp only [nephroidHalfArcDeriv]
    rw [max_eq_left (by nlinarith : τ * (4 - τ) / 2 ≤ 0),
      Real.sqrt_eq_zero_of_nonpos (by nlinarith : τ * (4 - τ) / 4 ≤ 0)]
    norm_num

/-- At $t = 0$, `deriv nephroidHalfClosedCurve 0 = (1, 0)`. -/
@[simp] theorem deriv_nephroidHalfClosedCurve_zero : deriv nephroidHalfClosedCurve 0 = (1, 0) := by
  rw [(hasDerivAt_nephroidHalfClosedCurve 0).deriv]
  have hfl : ⌊(0 : ℝ) / (16 / 3 : ℝ)⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  rw [hfl]; norm_num [nephroidHalfArcDeriv]

/-- At $t = 4$, `deriv nephroidHalfClosedCurve 4 = (1, 0)`. -/
@[simp] theorem deriv_nephroidHalfClosedCurve_four : deriv nephroidHalfClosedCurve 4 = (1, 0) := by
  rw [(hasDerivAt_nephroidHalfClosedCurve 4).deriv]
  have hfl : ⌊(4 : ℝ) / (16 / 3 : ℝ)⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  rw [hfl]; norm_num [nephroidHalfArcDeriv]

private lemma deriv_nephroidHalfClosedCurve_near_zero {s : ℝ}
    (hs1 : -4 / 3 < s) (hs2 : s < 16 / 3) :
    deriv nephroidHalfClosedCurve s = nephroidHalfArcDeriv s := by
  have hev : nephroidHalfClosedCurve =ᶠ[𝓝 s] nephroidHalfArc := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨hs1, hs2⟩] with r hr
    exact nephroidHalfClosedCurve_eq_nephroidHalfArc hr.1 hr.2
  exact ((hasDerivAt_nephroidHalfArc s).congr_of_eventuallyEq hev).deriv

/-- `deriv nephroidHalfClosedCurve` is not differentiable at the junction point $t = 0$. -/
theorem not_differentiableAt_deriv_nephroidHalfClosedCurve_zero :
    ¬ DifferentiableAt ℝ (deriv nephroidHalfClosedCurve) 0 := by
  intro hdiff
  have hslope := (differentiableAt_fst.comp 0 hdiff).hasDerivAt.tendsto_slope_zero
  simp only [Function.comp_def, smul_eq_mul, zero_add] at hslope
  have hsl_neg : Filter.Tendsto (fun t : ℝ ↦
      t⁻¹ * ((deriv nephroidHalfClosedCurve t).1 - (deriv nephroidHalfClosedCurve 0).1))
      (nhdsWithin 0 (Set.Iio 0)) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 0)] with t ht1 ht2
    rw [deriv_nephroidHalfClosedCurve_near_zero (by linarith [ht2.1]) (by linarith [ht2.2]),
      deriv_nephroidHalfClosedCurve_zero]
    dsimp only [nephroidHalfArcDeriv]
    rw [max_eq_left (by nlinarith [Set.mem_Iio.mp ht1] : t * (4 - t) / 2 ≤ 0)]; simp
  have hsl_pos : Filter.Tendsto (fun t : ℝ ↦
      t⁻¹ * ((deriv nephroidHalfClosedCurve t).1 - (deriv nephroidHalfClosedCurve 0).1))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (-2)) := by
    have hc : Filter.Tendsto (fun t : ℝ ↦ -(4 - t) / 2) (𝓝 (0 : ℝ)) (𝓝 (-2)) := by
      convert ((by fun_prop : Continuous fun t : ℝ ↦ -(4 - t) / 2).continuousAt
        (x := 0)).tendsto using 2; norm_num
    refine (hc.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht1 ht2
    rw [deriv_nephroidHalfClosedCurve_near_zero (by linarith [ht2.1]) (by linarith [ht2.2]),
      deriv_nephroidHalfClosedCurve_zero]
    dsimp only [nephroidHalfArcDeriv]
    rw [max_eq_right (by nlinarith [ht2.1, ht2.2] : 0 ≤ t * (4 - t) / 2)]
    field_simp [(Set.mem_Ioi.mp ht1).ne']; ring
  have hd0 := tendsto_nhds_unique
    (hslope.mono_left (nhdsWithin_mono 0
      (show Set.Iio (0 : ℝ) ⊆ {0}ᶜ from fun _ hx ↦ ne_of_lt hx))) hsl_neg
  have hd2 := tendsto_nhds_unique
    (hslope.mono_left (nhdsWithin_mono 0
      (show Set.Ioi (0 : ℝ) ⊆ {0}ᶜ from fun _ hx ↦ ne_of_gt hx))) hsl_pos
  linarith

/-- `deriv nephroidHalfClosedCurve` is not differentiable at the junction point $t = 4$. -/
theorem not_differentiableAt_deriv_nephroidHalfClosedCurve_four :
    ¬ DifferentiableAt ℝ (deriv nephroidHalfClosedCurve) 4 := by
  intro hdiff
  have hslope := (differentiableAt_fst.comp 4 hdiff).hasDerivAt.tendsto_slope_zero
  simp only [Function.comp_def, smul_eq_mul] at hslope
  have hsl_pos : Filter.Tendsto (fun h : ℝ ↦
      h⁻¹ * ((deriv nephroidHalfClosedCurve (4 + h)).1 - (deriv nephroidHalfClosedCurve 4).1))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with h hh1 hh2
    rw [deriv_nephroidHalfClosedCurve_near_zero (by linarith [hh2.1]) (by linarith [hh2.2]),
      deriv_nephroidHalfClosedCurve_four]
    dsimp only [nephroidHalfArcDeriv]
    rw [max_eq_left (by nlinarith [Set.mem_Ioi.mp hh1] : (4 + h) * (4 - (4 + h)) / 2 ≤ 0)]
    simp
  have hsl_neg : Filter.Tendsto (fun h : ℝ ↦
      h⁻¹ * ((deriv nephroidHalfClosedCurve (4 + h)).1 - (deriv nephroidHalfClosedCurve 4).1))
      (nhdsWithin 0 (Set.Iio 0)) (𝓝 2) := by
    have hc : Filter.Tendsto (fun h : ℝ ↦ (4 + h) / 2) (𝓝 (0 : ℝ)) (𝓝 2) := by
      convert ((by fun_prop : Continuous fun h : ℝ ↦ (4 + h) / 2).continuousAt
        (x := 0)).tendsto using 2; norm_num
    refine (hc.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 0)] with h hh1 hh2
    rw [deriv_nephroidHalfClosedCurve_near_zero (by linarith [hh2.1]) (by linarith [hh2.2]),
      deriv_nephroidHalfClosedCurve_four]
    dsimp only [nephroidHalfArcDeriv]
    rw [max_eq_right (by nlinarith [hh2.1, hh2.2] : 0 ≤ (4 + h) * (4 - (4 + h)) / 2)]
    field_simp [(Set.mem_Iio.mp hh1).ne]; ring
  have hd0 := tendsto_nhds_unique
    (hslope.mono_left (nhdsWithin_mono 0
      (show Set.Ioi (0 : ℝ) ⊆ {0}ᶜ from fun _ hx ↦ ne_of_gt hx))) hsl_pos
  have hd2 := tendsto_nhds_unique
    (hslope.mono_left (nhdsWithin_mono 0
      (show Set.Iio (0 : ℝ) ⊆ {0}ᶜ from fun _ hx ↦ ne_of_lt hx))) hsl_neg
  linarith

/-- `nephroidHalfClosedCurve` is not $C^2$ at $t = 0$. -/
theorem not_contDiffAt_two_nephroidHalfClosedCurve_zero :
    ¬ ContDiffAt ℝ 2 nephroidHalfClosedCurve 0 := fun h ↦
  not_differentiableAt_deriv_nephroidHalfClosedCurve_zero
    ((h.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero)

/-- `nephroidHalfClosedCurve` is not $C^2$ at $t = 4$. -/
theorem not_contDiffAt_two_nephroidHalfClosedCurve_four :
    ¬ ContDiffAt ℝ 2 nephroidHalfClosedCurve 4 := fun h ↦
  not_differentiableAt_deriv_nephroidHalfClosedCurve_four
    ((h.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero)

/-- `nephroidHalfClosedCurve` is not $C^2$ on $\mathbb{R}$. -/
theorem not_contDiff_two_nephroidHalfClosedCurve :
    ¬ ContDiff ℝ 2 nephroidHalfClosedCurve := fun h ↦
  not_contDiffAt_two_nephroidHalfClosedCurve_zero h.contDiffAt

end NephroidCalculus

end Papers.arxiv_2608_07603
