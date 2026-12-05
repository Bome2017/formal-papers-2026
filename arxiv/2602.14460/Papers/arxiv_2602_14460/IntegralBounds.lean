module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiva Sheybani, Hamid Reza Moradi, Mohammad
   Sababheh, "Integral Numerical Radius and Operator Matrix Bounds", arXiv:2602.14460,
   https://arxiv.org/abs/2602.14460. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.CartesianNumerical.Basic
public import PaperLib.Analysis.InnerProductSpace.CartesianNumerical.BlockIdentities
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Integral Refinements of Numerical Radius, Real-Part, and Operator-Norm Bounds

This module formalizes the scalar, vector, quadratic-form, numerical-radius, real-part, and
operator-norm convex integral inequalities from `arXiv:2602.14460` under standard Lean axioms,
together with concrete strict-refinement witnesses on `EuclideanSpace ℂ (Fin 2)`.

## Main declarations

- `Papers.arxiv_2602_14460.norm_add_le_two_mul_integral_convex`,
  `Papers.arxiv_2602_14460.norm_add_le_two_mul_integral_convex_complex`: two-sided integral
  refinement `‖a + b‖ ≤ 2 * ∫ t in 0..1, ‖(1 - t) • a + t • b‖ ≤ ‖a‖ + ‖b‖` in any real
  seminormed space and its complex scalar specialization.
- `Papers.arxiv_2602_14460.continuous_norm_convex`,
  `Papers.arxiv_2602_14460.intervalIntegrable_norm_convex`,
  `Papers.arxiv_2602_14460.continuous_numericalRadius_convex`,
  `Papers.arxiv_2602_14460.intervalIntegrable_numericalRadius_convex`: continuity and interval
  integrability of convex norm and numerical-radius paths.
- `Papers.arxiv_2602_14460.norm_inner_add_le_two_mul_integral`: vector quadratic-form integral
  refinement for bounded linear operators on a complex inner product space.
- `Papers.arxiv_2602_14460.numericalRadius_add_le_two_mul_integral`: integral refinement of the
  numerical-radius triangle inequality.
- `Papers.arxiv_2602_14460.norm_realPart_le_integral_numericalRadius`: integral refinement of the
  bound `‖ℜ A‖ ≤ A.numericalRadius` along the segment `(1 - t) • A + t • A†`.
- `Papers.arxiv_2602_14460.norm_op_add_le_two_mul_integral`,
  `Papers.arxiv_2602_14460.two_mul_integral_norm_op_le_norm_add_norm`: convex integral bounds for
  the operator norm on a complex inner product space.
- `Papers.arxiv_2602_14460.jordanShiftFinTwo_norm_integral_strict_refinement`,
  `Papers.arxiv_2602_14460.jordanShiftFinTwo_numericalRadius_integral_strict_refinement`,
  `Papers.arxiv_2602_14460.jordanShiftFinTwo_realPart_integral_strict_refinement`: concrete
  non-normal `2 × 2` strict-refinement witnesses on `EuclideanSpace ℂ (Fin 2)`.

## Source correspondence

- `w_Integral_Block.tex`:
  - `\eqref{1}` (Section 1): `norm_add_le_two_mul_integral_convex`,
    `norm_add_le_two_mul_integral_convex_complex`.
  - `\label{6}` (Theorem 2.1): `numericalRadius_add_le_two_mul_integral`.
  - `\eqref{2}` (Section 2): `norm_inner_add_le_two_mul_integral`.
  - `\label{3}` (Corollary 2.1): `norm_realPart_le_integral_numericalRadius`.
  - Unnumbered Proposition (Section 2) and `\eqref{9}`: `norm_op_add_le_two_mul_integral`,
    `two_mul_integral_norm_op_le_norm_add_norm`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_14460

open scoped InnerProduct InnerProductSpace ComplexConjugate ComplexStarModule

/-! ### Convex Integral Refinement in Seminormed Spaces and over `ℂ` -/

section ConvexNorm

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- For any `x, y : E` in a real seminormed space, the convex path norm
`t ↦ ‖(1 - t) • x + t • y‖` is continuous on `ℝ`. -/
lemma continuous_norm_convex (x y : E) :
    Continuous (fun t : ℝ ↦ ‖(1 - t) • x + t • y‖) :=
  (((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const)).norm

/-- For any `x, y : E` in a real seminormed space, `t ↦ ‖(1 - t) • x + t • y‖` is interval
integrable with respect to Lebesgue measure on every interval `a..b`. -/
lemma intervalIntegrable_norm_convex (x y : E) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ ‖(1 - t) • x + t • y‖) MeasureTheory.volume a b :=
  (continuous_norm_convex x y).intervalIntegrable a b

/-- **Integral refinement of the triangle inequality**: for all `a, b` in a real seminormed space,
`‖a + b‖ ≤ 2 * ∫ t in (0 : ℝ)..1, ‖(1 - t) • a + t • b‖` and
`2 * ∫ t in (0 : ℝ)..1, ‖(1 - t) • a + t • b‖ ≤ ‖a‖ + ‖b‖`. -/
theorem norm_add_le_two_mul_integral_convex (a b : E) :
    ‖a + b‖ ≤ 2 * ∫ t in (0 : ℝ)..1, ‖(1 - t) • a + t • b‖ ∧
      2 * ∫ t in (0 : ℝ)..1, ‖(1 - t) • a + t • b‖ ≤ ‖a‖ + ‖b‖ := by
  let f : ℝ → ℝ := fun t ↦ ‖(1 - t) • a + t • b‖
  let g : ℝ → ℝ := fun t ↦ ‖t • a + (1 - t) • b‖
  have hf_int : IntervalIntegrable f MeasureTheory.volume 0 1 :=
    intervalIntegrable_norm_convex a b 0 1
  have hg_cont : Continuous g :=
    ((continuous_id.smul continuous_const).add
      ((continuous_const.sub continuous_id).smul continuous_const)).norm
  have hg_int : IntervalIntegrable g MeasureTheory.volume 0 1 :=
    hg_cont.intervalIntegrable 0 1
  have hsymm : (∫ t in (0 : ℝ)..1, g t) = ∫ t in (0 : ℝ)..1, f t := by
    have hcomp := intervalIntegral.integral_comp_sub_left f 1 (a := 0) (b := 1)
    have hsub : ∀ t : ℝ, f (1 - t) = g t := fun t ↦ by
      simp only [f, g, sub_sub_cancel]
    simpa only [hsub, sub_self, sub_zero] using hcomp
  have htwo : 2 * (∫ t in (0 : ℝ)..1, f t) = ∫ t in (0 : ℝ)..1, (f t + g t) := by
    calc 2 * (∫ t in (0 : ℝ)..1, f t)
        = (∫ t in (0 : ℝ)..1, f t) + ∫ t in (0 : ℝ)..1, f t := two_mul _
      _ = (∫ t in (0 : ℝ)..1, f t) + ∫ t in (0 : ℝ)..1, g t := by rw [hsymm]
      _ = ∫ t in (0 : ℝ)..1, (f t + g t) := (intervalIntegral.integral_add hf_int hg_int).symm
  constructor
  · rw [htwo]
    have hconst : (∫ _ in (0 : ℝ)..1, ‖a + b‖) = ‖a + b‖ := by
      simp
    rw [← hconst]
    refine intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
      (hf_int.add hg_int) fun t _ ↦ ?_
    have hsum : ((1 - t) • a + t • b) + (t • a + (1 - t) • b) = a + b := by
      calc ((1 - t) • a + t • b) + (t • a + (1 - t) • b)
          = ((1 - t) + t) • a + (t + (1 - t)) • b := by
              rw [add_smul, add_smul]; abel
        _ = a + b := by simp
    simpa only [f, g, ← hsum] using norm_add_le ((1 - t) • a + t • b) (t • a + (1 - t) • b)
  · rw [htwo]
    have hconst : (∫ _ in (0 : ℝ)..1, (‖a‖ + ‖b‖)) = ‖a‖ + ‖b‖ := by
      simp
    rw [← hconst]
    refine intervalIntegral.integral_mono_on zero_le_one (hf_int.add hg_int)
      intervalIntegrable_const fun t ht ↦ ?_
    have ht0 : 0 ≤ t := ht.1
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have hft : f t ≤ (1 - t) * ‖a‖ + t * ‖b‖ := by
      calc ‖(1 - t) • a + t • b‖
          ≤ ‖(1 - t) • a‖ + ‖t • b‖ := norm_add_le _ _
        _ = (1 - t) * ‖a‖ + t * ‖b‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ht1, Real.norm_of_nonneg ht0]
    have hgt : g t ≤ t * ‖a‖ + (1 - t) * ‖b‖ := by
      calc ‖t • a + (1 - t) • b‖
          ≤ ‖t • a‖ + ‖(1 - t) • b‖ := norm_add_le _ _
        _ = t * ‖a‖ + (1 - t) * ‖b‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ht0, Real.norm_of_nonneg ht1]
    linarith

end ConvexNorm

/-- Complex scalar specialization of the integral triangle-inequality refinement:
for all `a, b : ℂ`,
`‖a + b‖ ≤ 2 * ∫ t in (0 : ℝ)..1, ‖((1 - t : ℝ) : ℂ) * a + (t : ℂ) * b‖ ≤ ‖a‖ + ‖b‖`. -/
theorem norm_add_le_two_mul_integral_convex_complex (a b : ℂ) :
    ‖a + b‖ ≤ 2 * ∫ t in (0 : ℝ)..1, ‖((1 - t : ℝ) : ℂ) * a + (t : ℂ) * b‖ ∧
      2 * ∫ t in (0 : ℝ)..1, ‖((1 - t : ℝ) : ℂ) * a + (t : ℂ) * b‖ ≤ ‖a‖ + ‖b‖ := by
  simpa only [Complex.real_smul] using norm_add_le_two_mul_integral_convex a b

/-! ### Quadratic-Form, Numerical-Radius, Real-Part, and Operator-Norm Integral Bounds -/

section OperatorIntegralBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Vector quadratic-form integral refinement for bounded linear operators `A, B : H →L[ℂ] H`:
for every `x : H`,
`‖⟪x, (A + B) x⟫_ℂ‖ ≤ 2 * ∫ t in (0 : ℝ)..1, ‖⟪x, ((1 - t) • A + t • B) x⟫_ℂ‖` and
`2 * ∫ t in (0 : ℝ)..1, ‖⟪x, ((1 - t) • A + t • B) x⟫_ℂ‖ ≤ ‖⟪x, A x⟫_ℂ‖ + ‖⟪x, B x⟫_ℂ‖`.
(Since `‖⟪x, T x⟫_ℂ‖ = ‖⟪T x, x⟫_ℂ‖`, this is independent of inner-product linearity slot.) -/
theorem norm_inner_add_le_two_mul_integral (A B : H →L[ℂ] H) (x : H) :
    ‖⟪x, (A + B) x⟫_ℂ‖ ≤ 2 * ∫ t in (0 : ℝ)..1, ‖⟪x, ((1 - t) • A + t • B) x⟫_ℂ‖ ∧
      2 * ∫ t in (0 : ℝ)..1, ‖⟪x, ((1 - t) • A + t • B) x⟫_ℂ‖ ≤
        ‖⟪x, A x⟫_ℂ‖ + ‖⟪x, B x⟫_ℂ‖ := by
  have hinner : ∀ t : ℝ,
      ⟪x, ((1 - t) • A + t • B) x⟫_ℂ = (1 - t) • ⟪x, A x⟫_ℂ + t • ⟪x, B x⟫_ℂ := fun t ↦ by
    rw [add_apply, smul_apply, smul_apply, ← Complex.coe_smul, ← Complex.coe_smul,
      inner_add_right, inner_smul_right, inner_smul_right, Complex.real_smul, Complex.real_smul]
  have h := norm_add_le_two_mul_integral_convex ⟪x, A x⟫_ℂ ⟪x, B x⟫_ℂ
  simp_rw [← hinner] at h
  simpa only [add_apply, inner_add_right] using h

/-- For any `A, B : H →L[ℂ] H`, the convex numerical-radius path
`t ↦ ((1 - t) • A + t • B).numericalRadius` is continuous on `ℝ`. -/
lemma continuous_numericalRadius_convex (A B : H →L[ℂ] H) :
    Continuous (fun t : ℝ ↦ ((1 - t) • A + t • B).numericalRadius) :=
  PaperLib.ContinuousLinearMap.continuous_numericalRadius.comp
    (((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const))

/-- For any `A, B : H →L[ℂ] H`, `t ↦ ((1 - t) • A + t • B).numericalRadius` is interval integrable
with respect to Lebesgue measure on every interval `a..b`. -/
lemma intervalIntegrable_numericalRadius_convex (A B : H →L[ℂ] H) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ ((1 - t) • A + t • B).numericalRadius)
      MeasureTheory.volume a b :=
  (continuous_numericalRadius_convex A B).intervalIntegrable a b

/-- **Integral refinement of the numerical-radius triangle inequality**: for any bounded linear
operators `A, B : H →L[ℂ] H` on a complex inner product space,
`(A + B).numericalRadius ≤ 2 * ∫ t in (0 : ℝ)..1, ((1 - t) • A + t • B).numericalRadius` and
`2 * ∫ t in (0 : ℝ)..1, ((1 - t) • A + t • B).numericalRadius ≤
A.numericalRadius + B.numericalRadius`. -/
theorem numericalRadius_add_le_two_mul_integral (A B : H →L[ℂ] H) :
    (A + B).numericalRadius ≤
        2 * ∫ t in (0 : ℝ)..1, ((1 - t) • A + t • B).numericalRadius ∧
      2 * ∫ t in (0 : ℝ)..1, ((1 - t) • A + t • B).numericalRadius ≤
        A.numericalRadius + B.numericalRadius := by
  let wAB : ℝ → ℝ := fun t ↦ ((1 - t) • A + t • B).numericalRadius
  have hw_int : IntervalIntegrable wAB MeasureTheory.volume 0 1 :=
    intervalIntegrable_numericalRadius_convex A B 0 1
  have hw_nonneg : 0 ≤ ∫ t in (0 : ℝ)..1, wAB t :=
    intervalIntegral.integral_nonneg zero_le_one fun t _ ↦
      ContinuousLinearMap.numericalRadius_nonneg _
  constructor
  · rw [ContinuousLinearMap.numericalRadius_le_iff (mul_nonneg zero_le_two hw_nonneg)]
    intro x hx
    have hquad := (norm_inner_add_le_two_mul_integral A B x).1
    have hq_cont : Continuous (fun t : ℝ ↦ ‖⟪x, ((1 - t) • A + t • B) x⟫_ℂ‖) :=
      (continuous_inner.comp (continuous_const.prodMk
        ((((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)).clm_apply continuous_const))).norm
    have hmono : (∫ t in (0 : ℝ)..1, ‖⟪x, ((1 - t) • A + t • B) x⟫_ℂ‖) ≤
        ∫ t in (0 : ℝ)..1, wAB t :=
      intervalIntegral.integral_mono_on zero_le_one (hq_cont.intervalIntegrable 0 1) hw_int
        fun t _ ↦ by
          simpa [wAB, hx] using
            ((1 - t) • A + t • B).norm_inner_apply_self_le_numericalRadius x
    linarith
  · let wBA : ℝ → ℝ := fun t ↦ (t • A + (1 - t) • B).numericalRadius
    have hwBA_int : IntervalIntegrable wBA MeasureTheory.volume 0 1 := by
      have hwBA_cont : Continuous wBA :=
        PaperLib.ContinuousLinearMap.continuous_numericalRadius.comp
          ((continuous_id.smul continuous_const).add
            ((continuous_const.sub continuous_id).smul continuous_const))
      exact hwBA_cont.intervalIntegrable 0 1
    have hsymm : (∫ t in (0 : ℝ)..1, wBA t) = ∫ t in (0 : ℝ)..1, wAB t := by
      have hcomp := intervalIntegral.integral_comp_sub_left wAB 1 (a := 0) (b := 1)
      have hsub : ∀ t : ℝ, wAB (1 - t) = wBA t := fun t ↦ by
        simp only [wAB, wBA, sub_sub_cancel]
      simpa only [hsub, sub_self, sub_zero] using hcomp
    have htwo : 2 * (∫ t in (0 : ℝ)..1, wAB t) = ∫ t in (0 : ℝ)..1, (wAB t + wBA t) := by
      calc 2 * (∫ t in (0 : ℝ)..1, wAB t)
          = (∫ t in (0 : ℝ)..1, wAB t) + ∫ t in (0 : ℝ)..1, wAB t := two_mul _
        _ = (∫ t in (0 : ℝ)..1, wAB t) + ∫ t in (0 : ℝ)..1, wBA t := by rw [hsymm]
        _ = ∫ t in (0 : ℝ)..1, (wAB t + wBA t) :=
            (intervalIntegral.integral_add hw_int hwBA_int).symm
    rw [htwo]
    have hconst :
        (∫ _ in (0 : ℝ)..1, (A.numericalRadius + B.numericalRadius)) =
          A.numericalRadius + B.numericalRadius := by
      simp
    rw [← hconst]
    refine intervalIntegral.integral_mono_on zero_le_one (hw_int.add hwBA_int)
      intervalIntegrable_const fun t ht ↦ ?_
    have ht0 : 0 ≤ t := ht.1
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have hsmul_nr : ∀ (r : ℝ) (T : H →L[ℂ] H), 0 ≤ r →
        (r • T).numericalRadius = r * T.numericalRadius := fun r T hr ↦ by
      rw [← Complex.coe_smul, ContinuousLinearMap.numericalRadius_smul, Complex.norm_real,
        Real.norm_of_nonneg hr]
    have h1 : wAB t ≤ (1 - t) * A.numericalRadius + t * B.numericalRadius := by
      calc (((1 - t) • A) + (t • B)).numericalRadius
          ≤ ((1 - t) • A).numericalRadius + (t • B).numericalRadius :=
              ContinuousLinearMap.numericalRadius_add_le _ _
        _ = (1 - t) * A.numericalRadius + t * B.numericalRadius := by
              rw [hsmul_nr _ _ ht1, hsmul_nr _ _ ht0]
    have h2 : wBA t ≤ t * A.numericalRadius + (1 - t) * B.numericalRadius := by
      calc ((t • A) + ((1 - t) • B)).numericalRadius
          ≤ (t • A).numericalRadius + ((1 - t) • B).numericalRadius :=
              ContinuousLinearMap.numericalRadius_add_le _ _
        _ = t * A.numericalRadius + (1 - t) * B.numericalRadius := by
              rw [hsmul_nr _ _ ht0, hsmul_nr _ _ ht1]
    linarith

/-- **Integral refinement of the real-part numerical-radius bound**: for any bounded linear operator
`A : H →L[ℂ] H` on a complete complex Hilbert space,
`‖(ℜ A : H →L[ℂ] H)‖ ≤ ∫ t in (0 : ℝ)..1, ((1 - t) • A + t • (A†)).numericalRadius` and
`∫ t in (0 : ℝ)..1, ((1 - t) • A + t • (A†)).numericalRadius ≤ A.numericalRadius`. -/
theorem norm_realPart_le_integral_numericalRadius [CompleteSpace H] (A : H →L[ℂ] H) :
    ‖(ℜ A : H →L[ℂ] H)‖ ≤
        ∫ t in (0 : ℝ)..1, ((1 - t) • A + t • (A†)).numericalRadius ∧
      ∫ t in (0 : ℝ)..1, ((1 - t) • A + t • (A†)).numericalRadius ≤ A.numericalRadius := by
  have hre_two : (2 : ℝ) • (ℜ A : H →L[ℂ] H) = A + A† := by
    rw [realPart_apply_coe, ContinuousLinearMap.star_eq_adjoint, smul_smul]
    norm_num
  have hnr_add : (A + A†).numericalRadius = 2 * ‖(ℜ A : H →L[ℂ] H)‖ := by
    rw [← hre_two, ← Complex.coe_smul, ContinuousLinearMap.numericalRadius_smul,
      Complex.norm_real, Real.norm_of_nonneg zero_le_two, (ℜ A).2.numericalRadius_eq_opNorm]
  obtain ⟨hlo, hhi⟩ := numericalRadius_add_le_two_mul_integral A (A†)
  rw [hnr_add] at hlo
  rw [ContinuousLinearMap.numericalRadius_adjoint] at hhi
  exact ⟨by linarith, by linarith⟩

/-- Operator-norm convex integral lower bound: for any bounded linear operators `A, B : H →L[ℂ] H`
on a complex inner product space,
`‖A + B‖ ≤ 2 * ∫ t in (0 : ℝ)..1, ‖(1 - t) • A + t • B‖`. -/
theorem norm_op_add_le_two_mul_integral (A B : H →L[ℂ] H) :
    ‖A + B‖ ≤ 2 * ∫ t in (0 : ℝ)..1, ‖(1 - t) • A + t • B‖ :=
  (norm_add_le_two_mul_integral_convex A B).1

/-- Operator-norm convex integral upper bound: for any bounded linear operators `A, B : H →L[ℂ] H`
on a complex inner product space,
`2 * ∫ t in (0 : ℝ)..1, ‖(1 - t) • A + t • B‖ ≤ ‖A‖ + ‖B‖`. -/
theorem two_mul_integral_norm_op_le_norm_add_norm (A B : H →L[ℂ] H) :
    2 * ∫ t in (0 : ℝ)..1, ‖(1 - t) • A + t • B‖ ≤ ‖A‖ + ‖B‖ :=
  (norm_add_le_two_mul_integral_convex A B).2

end OperatorIntegralBounds

/-! ### Concrete Non-Vacuity and Strict-Refinement Witnesses on `EuclideanSpace ℂ (Fin 2)` -/

section FinTwoWitnesses

private lemma integral_id_zero_one : (∫ t in (0 : ℝ)..1, t) = 1 / 2 := by
  have hsymm : (∫ t in (0 : ℝ)..1, (1 - t)) = ∫ t in (0 : ℝ)..1, t := by
    simpa only [sub_self, sub_zero] using
      intervalIntegral.integral_comp_sub_left (fun t : ℝ ↦ t) 1 (a := 0) (b := 1)
  have h1 : IntervalIntegrable (fun t : ℝ ↦ 1 - t) MeasureTheory.volume 0 1 :=
    (continuous_const.sub continuous_id).intervalIntegrable 0 1
  have h2 : IntervalIntegrable (fun t : ℝ ↦ t) MeasureTheory.volume 0 1 :=
    continuous_id.intervalIntegrable 0 1
  have hsum : (∫ t in (0 : ℝ)..1, (1 - t)) + (∫ t in (0 : ℝ)..1, t) = 1 := by
    rw [← intervalIntegral.integral_add h1 h2]
    simp
  linarith

private lemma integral_max_sub_id_zero_one :
    (∫ t in (0 : ℝ)..1, max (1 - t) t) = 3 / 4 := by
  have hid_half : (∫ t in (0 : ℝ)..(1 / 2), t) = 1 / 8 := by
    have hcomp := intervalIntegral.smul_integral_comp_mul_left (f := fun u : ℝ ↦ u)
      (a := 0) (b := 1 / 2) 2
    have hmul : (∫ t in (0 : ℝ)..(1 / 2), 2 * t) = 2 * ∫ t in (0 : ℝ)..(1 / 2), t :=
      intervalIntegral.integral_const_mul 2 (fun t : ℝ ↦ t)
    norm_num [hmul, integral_id_zero_one] at hcomp
    linarith
  have hleft : (∫ t in (0 : ℝ)..(1 / 2), max (1 - t) t) = 3 / 8 := by
    have hcongr : (∫ t in (0 : ℝ)..(1 / 2), max (1 - t) t) =
        ∫ t in (0 : ℝ)..(1 / 2), (1 - t) := by
      refine intervalIntegral.integral_congr ?_
      rw [Set.uIcc_of_le (by norm_num)]
      intro t ht
      exact max_eq_left (by linarith [ht.2])
    have hc1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) MeasureTheory.volume 0 (1 / 2) :=
      intervalIntegrable_const
    have hct : IntervalIntegrable (fun t : ℝ ↦ t) MeasureTheory.volume 0 (1 / 2) :=
      continuous_id.intervalIntegrable 0 (1 / 2)
    rw [hcongr, intervalIntegral.integral_sub hc1 hct, intervalIntegral.integral_const, hid_half]
    norm_num
  have hright : (∫ t in (1 / 2 : ℝ)..1, max (1 - t) t) = 3 / 8 := by
    have hsymm := intervalIntegral.integral_comp_sub_left
      (fun t : ℝ ↦ max (1 - t) t) 1 (a := 1 / 2) (b := 1)
    simp only [sub_sub_cancel, sub_self] at hsymm
    norm_num at hsymm
    have hcomm : (fun x : ℝ ↦ max x (1 - x)) = fun x : ℝ ↦ max (1 - x) x :=
      funext fun x ↦ max_comm x (1 - x)
    rw [hcomm] at hsymm
    rw [hsymm, hleft]
  have hcont : Continuous (fun t : ℝ ↦ max (1 - t) t) :=
    (continuous_const.sub continuous_id).max continuous_id
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 (1 / 2)) (hcont.intervalIntegrable (1 / 2) 1), hleft, hright]
  norm_num

private lemma jordanShiftFinTwo_adjoint_eq :
    ContinuousLinearMap.jordanShiftFinTwo† =
      InnerProductSpace.rankOne ℂ
        (EuclideanSpace.single (1 : Fin 2) (1 : ℂ))
        (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_left ℂ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.jordanShiftFinTwo_def,
    InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply,
    inner_smul_left, inner_smul_right, ← inner_conj_symm y e₁, mul_comm]

private lemma norm_convex_jordanShiftFinTwo_adjoint {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖(1 - t) • ContinuousLinearMap.jordanShiftFinTwo +
        t • (ContinuousLinearMap.jordanShiftFinTwo†)‖ = max (1 - t) t := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  have horth := EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)
  have he₀ : ‖e₀‖ = 1 := horth.1 0
  have he₁ : ‖e₁‖ = 1 := horth.1 1
  have h01 : ⟪e₀, e₁⟫_ℂ = 0 := horth.2 (by decide)
  have h10 : ⟪e₁, e₀⟫_ℂ = 0 := horth.2 (by decide)
  have h00 : ⟪e₀, e₀⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, he₀]; simp
  have h11 : ⟪e₁, e₁⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, he₁]; simp
  let M : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    (1 - t) • ContinuousLinearMap.jordanShiftFinTwo +
      t • (ContinuousLinearMap.jordanShiftFinTwo†)
  have hM_apply' : ∀ x : EuclideanSpace ℂ (Fin 2),
      M x = (((1 - t : ℝ) : ℂ) * ⟪e₁, x⟫_ℂ) • e₀ + (((t : ℝ) : ℂ) * ⟪e₀, x⟫_ℂ) • e₁ := by
    intro x
    change ((1 - t) • ContinuousLinearMap.jordanShiftFinTwo +
        t • (ContinuousLinearMap.jordanShiftFinTwo†)) x =
      (((1 - t : ℝ) : ℂ) * ⟪e₁, x⟫_ℂ) • e₀ + (((t : ℝ) : ℂ) * ⟪e₀, x⟫_ℂ) • e₁
    rw [add_apply, smul_apply, smul_apply, jordanShiftFinTwo_adjoint_eq,
      ContinuousLinearMap.jordanShiftFinTwo_def, InnerProductSpace.rankOne_apply,
      InnerProductSpace.rankOne_apply, ← Complex.coe_smul, ← Complex.coe_smul,
      smul_smul, smul_smul]
  have ht0 : 0 ≤ t := ht.1
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  refine le_antisymm ?_ (max_le ?_ ?_)
  · refine M.opNorm_le_bound (le_trans ht0 (le_max_right _ _)) fun x ↦ ?_
    have hperp : ⟪(((1 - t : ℝ) : ℂ) * ⟪e₁, x⟫_ℂ) • e₀,
        (((t : ℝ) : ℂ) * ⟪e₀, x⟫_ℂ) • e₁⟫_ℂ = 0 := by
      rw [inner_smul_left, inner_smul_right, h01, mul_zero, mul_zero]
    have hnorm_sq : ‖M x‖ ^ 2 =
        (1 - t) ^ 2 * ‖⟪e₁, x⟫_ℂ‖ ^ 2 + t ^ 2 * ‖⟪e₀, x⟫_ℂ‖ ^ 2 := by
      rw [hM_apply' x]
      have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hperp
      calc ‖(((1 - t : ℝ) : ℂ) * ⟪e₁, x⟫_ℂ) • e₀ + (((t : ℝ) : ℂ) * ⟪e₀, x⟫_ℂ) • e₁‖ ^ 2
          = ‖(((1 - t : ℝ) : ℂ) * ⟪e₁, x⟫_ℂ) • e₀‖ ^ 2 +
              ‖(((t : ℝ) : ℂ) * ⟪e₀, x⟫_ℂ) • e₁‖ ^ 2 := by simpa [sq] using hpyth
        _ = (1 - t) ^ 2 * ‖⟪e₁, x⟫_ℂ‖ ^ 2 + t ^ 2 * ‖⟪e₀, x⟫_ℂ‖ ^ 2 := by
            rw [norm_smul, norm_smul, he₀, he₁, mul_one, mul_one, norm_mul, norm_mul,
              Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ht1,
              Real.norm_of_nonneg ht0, mul_pow, mul_pow]
    have hbessel : ‖⟪e₀, x⟫_ℂ‖ ^ 2 + ‖⟪e₁, x⟫_ℂ‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      have hsum := horth.sum_inner_products_le (s := Finset.univ) x
      simpa [Fin.sum_univ_two, e₀, e₁] using hsum
    have hm1 : (1 - t) ^ 2 ≤ (max (1 - t) t) ^ 2 :=
      pow_le_pow_left₀ ht1 (le_max_left _ _) 2
    have hm2 : t ^ 2 ≤ (max (1 - t) t) ^ 2 :=
      pow_le_pow_left₀ ht0 (le_max_right _ _) 2
    have hsq_le : ‖M x‖ ^ 2 ≤ (max (1 - t) t * ‖x‖) ^ 2 := by
      rw [hnorm_sq, mul_pow]
      nlinarith [sq_nonneg ‖⟪e₀, x⟫_ℂ‖, sq_nonneg ‖⟪e₁, x⟫_ℂ‖,
        sq_nonneg (max (1 - t) t)]
    exact (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (le_trans ht0 (le_max_right _ _)) (norm_nonneg _))).mp hsq_le
  · have hle := M.le_opNorm e₁
    rw [hM_apply' e₁, h11, h01, mul_one, mul_zero, zero_smul, add_zero, norm_smul,
      Complex.norm_real, Real.norm_of_nonneg ht1, he₀, he₁, mul_one, mul_one] at hle
    exact hle
  · have hle := M.le_opNorm e₀
    rw [hM_apply' e₀, h10, h00, mul_zero, zero_smul, zero_add, mul_one, norm_smul,
      Complex.norm_real, Real.norm_of_nonneg ht0, he₁, he₀, mul_one, mul_one] at hle
    exact hle

/-- **Strict two-sided operator-norm integral refinement on `EuclideanSpace ℂ (Fin 2)`**:
for `A = ContinuousLinearMap.jordanShiftFinTwo` and `B = A†`,
`‖A + B‖ = 1 < 3 / 2 = 2 * ∫ t in 0..1, ‖(1 - t) • A + t • B‖ < 2 = ‖A‖ + ‖B‖`. -/
theorem jordanShiftFinTwo_norm_integral_strict_refinement :
    let A := ContinuousLinearMap.jordanShiftFinTwo
    let B := ContinuousLinearMap.jordanShiftFinTwo†
    ‖A + B‖ = 1 ∧
      2 * (∫ t in (0 : ℝ)..1, ‖(1 - t) • A + t • B‖) = 3 / 2 ∧
      ‖A‖ + ‖B‖ = 2 ∧
      ‖A + B‖ < 2 * (∫ t in (0 : ℝ)..1, ‖(1 - t) • A + t • B‖) ∧
      2 * (∫ t in (0 : ℝ)..1, ‖(1 - t) • A + t • B‖) < ‖A‖ + ‖B‖ := by
  intro A B
  have hsum_norm : ‖A + B‖ = 1 := by
    have hhalf := norm_convex_jordanShiftFinTwo_adjoint (t := 1 / 2) (by constructor <;> norm_num)
    have hrew : (1 - (1 / 2 : ℝ)) • A + (1 / 2 : ℝ) • B = (1 / 2 : ℝ) • (A + B) := by
      rw [smul_add]
      norm_num
    rw [hrew, norm_smul, Real.norm_of_nonneg (by positivity)] at hhalf
    norm_num at hhalf
    linarith
  have hint_eq : (∫ t in (0 : ℝ)..1, ‖(1 - t) • A + t • B‖) = 3 / 4 := by
    rw [← integral_max_sub_id_zero_one]
    refine intervalIntegral.integral_congr ?_
    rw [Set.uIcc_of_le zero_le_one]
    exact fun t ht ↦ norm_convex_jordanShiftFinTwo_adjoint ht
  have htwo_int : 2 * (∫ t in (0 : ℝ)..1, ‖(1 - t) • A + t • B‖) = 3 / 2 := by
    rw [hint_eq]; norm_num
  have hnorm_AB : ‖A‖ + ‖B‖ = 2 := by
    rw [LinearIsometryEquiv.norm_map, ContinuousLinearMap.norm_jordanShiftFinTwo]
    norm_num
  exact ⟨hsum_norm, htwo_int, hnorm_AB, by linarith, by linarith⟩

/-- **Strict two-sided numerical-radius integral refinement on `EuclideanSpace ℂ (Fin 2)`**:
for the non-normal nilpotent Jordan shift `A = ContinuousLinearMap.jordanShiftFinTwo` and
`B = Complex.I • A`, both inequalities in `numericalRadius_add_le_two_mul_integral` are strict. -/
theorem jordanShiftFinTwo_numericalRadius_integral_strict_refinement :
    let A := ContinuousLinearMap.jordanShiftFinTwo
    let B := Complex.I • ContinuousLinearMap.jordanShiftFinTwo
    (A + B).numericalRadius <
        2 * (∫ t in (0 : ℝ)..1, ((1 - t) • A + t • B).numericalRadius) ∧
      2 * (∫ t in (0 : ℝ)..1, ((1 - t) • A + t • B).numericalRadius) <
        A.numericalRadius + B.numericalRadius := by
  intro A B
  let f : ℝ → ℝ := fun t ↦ ((1 - t) • A + t • B).numericalRadius
  have hf_eq : ∀ t : ℝ, f t = √((1 - t) ^ 2 + t ^ 2) / 2 := fun t ↦ by
    have hcomb : (1 - t) • A + t • B = (((1 - t : ℝ) : ℂ) + (t : ℂ) * Complex.I) • A := by
      change (1 - t) • A + t • (Complex.I • A) = (((1 - t : ℝ) : ℂ) + (t : ℂ) * Complex.I) • A
      rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul]
    have hnorm_c : ‖((1 - t : ℝ) : ℂ) + (t : ℂ) * Complex.I‖ = √((1 - t) ^ 2 + t ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_apply]
      simp [sq]
    rw [show f t = ((1 - t) • A + t • B).numericalRadius from rfl, hcomb,
      ContinuousLinearMap.numericalRadius_smul, hnorm_c,
      ContinuousLinearMap.numericalRadius_jordanShiftFinTwo]
    ring
  have hAB_nr : (A + B).numericalRadius = √2 / 2 := by
    have hcomb : A + B = (1 + Complex.I) • A := by
      change A + Complex.I • A = (1 + Complex.I) • A
      rw [add_smul, one_smul]
    have hnorm1I : ‖(1 : ℂ) + Complex.I‖ = √2 := by
      rw [Complex.norm_def, Complex.normSq_apply]
      norm_num
    rw [hcomb, ContinuousLinearMap.numericalRadius_smul, hnorm1I,
      ContinuousLinearMap.numericalRadius_jordanShiftFinTwo]
    ring
  have hsum_nr : A.numericalRadius + B.numericalRadius = 1 := by
    rw [show B = Complex.I • A from rfl, ContinuousLinearMap.numericalRadius_smul, Complex.norm_I,
      one_mul, show A = ContinuousLinearMap.jordanShiftFinTwo from rfl,
      ContinuousLinearMap.numericalRadius_jordanShiftFinTwo]
    norm_num
  have hf_cont : ContinuousOn f (Set.Icc 0 1) :=
    (continuous_numericalRadius_convex A B).continuousOn
  constructor
  · have hconst : (∫ _ in (0 : ℝ)..1, ((A + B).numericalRadius / 2)) =
        (A + B).numericalRadius / 2 := by
      simp
    have hlt : (∫ _ in (0 : ℝ)..1, ((A + B).numericalRadius / 2)) <
        ∫ t in (0 : ℝ)..1, f t := by
      refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
        zero_lt_one continuousOn_const hf_cont ?_ ⟨0, Set.left_mem_Icc.mpr zero_le_one, ?_⟩
      · intro t _
        rw [hAB_nr, hf_eq t]
        have hsq : (1 / 2 : ℝ) ≤ (1 - t) ^ 2 + t ^ 2 := by
          nlinarith [sq_nonneg (t - 1 / 2)]
        have hsqrt : √(1 / 2 : ℝ) ≤ √((1 - t) ^ 2 + t ^ 2) := Real.sqrt_le_sqrt hsq
        have hsqrt_half : √2 / 2 = √(1 / 2 : ℝ) := by
          rw [Real.sqrt_div zero_le_one, Real.sqrt_one,
            show (1 : ℝ) / √2 = √2 / 2 by
              rw [div_eq_div_iff (ne_of_gt (Real.sqrt_pos.mpr zero_lt_two)) two_ne_zero,
                one_mul, ← sq, Real.sq_sqrt zero_le_two]]
        linarith
      · rw [hAB_nr, hf_eq 0]
        norm_num
        have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
        nlinarith [Real.sqrt_nonneg 2]
    linarith
  · have hconst : (∫ _ in (0 : ℝ)..1, (1 / 2 : ℝ)) = 1 / 2 := by
      simp
    have hlt : (∫ t in (0 : ℝ)..1, f t) < ∫ _ in (0 : ℝ)..1, (1 / 2 : ℝ) := by
      refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
        zero_lt_one hf_cont continuousOn_const ?_
        ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      · intro t ht
        rw [hf_eq t]
        have hsq : (1 - t) ^ 2 + t ^ 2 ≤ 1 := by
          nlinarith [ht.1, ht.2]
        have hsqrt : √((1 - t) ^ 2 + t ^ 2) ≤ 1 := by
          simpa using Real.sqrt_le_sqrt hsq
        linarith
      · rw [hf_eq (1 / 2)]
        have hlt_one : √((1 - (1 / 2 : ℝ)) ^ 2 + (1 / 2 : ℝ) ^ 2) < 1 := by
          rw [← Real.sqrt_one]
          exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
        linarith
    rw [hsum_nr]
    linarith

/-- **Strict two-sided real-part integral refinement on `EuclideanSpace ℂ (Fin 2)`**:
for the non-normal operator `A = ContinuousLinearMap.jordanShiftFinTwo + Complex.I • 1`,
`‖ℜ A‖ = 1 / 2 < ∫ t in 0..1, ((1 - t) • A + t • A†).numericalRadius < 3 / 2 = A.numericalRadius`.
-/
theorem jordanShiftFinTwo_realPart_integral_strict_refinement :
    let A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      ContinuousLinearMap.jordanShiftFinTwo + Complex.I • 1
    ¬ IsStarNormal A ∧
      ‖(ℜ A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖ = 1 / 2 ∧
      A.numericalRadius = 3 / 2 ∧
      ‖(ℜ A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖ <
        (∫ t in (0 : ℝ)..1, ((1 - t) • A + t • (A†)).numericalRadius) ∧
      (∫ t in (0 : ℝ)..1, ((1 - t) • A + t • (A†)).numericalRadius) <
        A.numericalRadius := by
  intro A
  let J := ContinuousLinearMap.jordanShiftFinTwo
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  have horth := EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)
  have he₀ : ‖e₀‖ = 1 := horth.1 0
  have he₁ : ‖e₁‖ = 1 := horth.1 1
  have h01 : ⟪e₀, e₁⟫_ℂ = 0 := horth.2 (by decide)
  have h10 : ⟪e₁, e₀⟫_ℂ = 0 := horth.2 (by decide)
  have h00 : ⟪e₀, e₀⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, he₀]; simp
  have h11 : ⟪e₁, e₁⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, he₁]; simp
  have hadj : A† = J† - Complex.I • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ]
      EuclideanSpace ℂ (Fin 2)) := by
    rw [show A = J + Complex.I • 1 from rfl, map_add, map_smulₛₗ,
      ContinuousLinearMap.adjoint_one, starRingEnd_apply, Complex.star_def, Complex.conj_I,
      neg_smul, ← sub_eq_add_neg]
  have hnot_normal : ¬ IsStarNormal A := by
    intro hnorm
    have hAe₁ : A e₁ = e₀ + Complex.I • e₁ := by
      change (ContinuousLinearMap.jordanShiftFinTwo + Complex.I • 1) e₁ = e₀ + Complex.I • e₁
      rw [add_apply, smul_apply, one_apply_eq_self,
        ContinuousLinearMap.jordanShiftFinTwo_def, InnerProductSpace.rankOne_apply]
      change ⟪e₁, e₁⟫_ℂ • e₀ + Complex.I • e₁ = e₀ + Complex.I • e₁
      rw [h11, one_smul]
    have hAdje₁ : (A†) e₁ = -(Complex.I • e₁) := by
      rw [hadj, sub_apply, smul_apply, one_apply_eq_self,
        show J = ContinuousLinearMap.jordanShiftFinTwo from rfl, jordanShiftFinTwo_adjoint_eq,
        InnerProductSpace.rankOne_apply]
      change ⟪e₀, e₁⟫_ℂ • e₁ - Complex.I • e₁ = -(Complex.I • e₁)
      rw [h01, zero_smul, zero_sub]
    have hlhs : ⟪e₁, ((star A) * A) e₁⟫_ℂ = 2 := by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, hAe₁]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        h00, h01, h10, h11, Complex.conj_I]
      norm_num
    have hrhs : ⟪e₁, (A * (star A)) e₁⟫_ℂ = 1 := by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left, hAdje₁]
      simp only [inner_neg_left, inner_neg_right, inner_smul_left, inner_smul_right,
        h11, Complex.conj_I]
      norm_num
    have hcomm : ⟪e₁, ((star A) * A) e₁⟫_ℂ = ⟪e₁, (A * (star A)) e₁⟫_ℂ :=
      congrArg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦ ⟪e₁, T e₁⟫_ℂ)
        hnorm.star_comm_self.eq
    rw [hlhs, hrhs] at hcomm
    norm_num at hcomm
  have hre_A : (ℜ A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
      (1 / 2 : ℝ) • (J + J†) := by
    rw [realPart_apply_coe, ContinuousLinearMap.star_eq_adjoint, hadj]
    have hsum : A + (J† - Complex.I • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ]
        EuclideanSpace ℂ (Fin 2))) = J + J† := by
      change (J + Complex.I • 1) + (J† - Complex.I • 1) = J + J†
      abel
    rw [hsum, one_div]
  have hnorm_re : ‖(ℜ A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖ = 1 / 2 := by
    have hJJ := (jordanShiftFinTwo_norm_integral_strict_refinement).1
    rw [hre_A, norm_smul, Real.norm_of_nonneg (by positivity), hJJ, mul_one]
  have hnr_A : A.numericalRadius = 3 / 2 := by
    refine le_antisymm ?_ ?_
    · calc A.numericalRadius
          ≤ J.numericalRadius +
              (Complex.I • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ]
                EuclideanSpace ℂ (Fin 2))).numericalRadius :=
            ContinuousLinearMap.numericalRadius_add_le _ _
        _ = 3 / 2 := by
            rw [ContinuousLinearMap.numericalRadius_smul, Complex.norm_I, one_mul,
              ContinuousLinearMap.numericalRadius_one,
              show J = ContinuousLinearMap.jordanShiftFinTwo from rfl,
              ContinuousLinearMap.numericalRadius_jordanShiftFinTwo]
            norm_num
    · let u : EuclideanSpace ℂ (Fin 2) :=
        ((1 / √2 : ℝ) : ℂ) • (e₀ + Complex.I • e₁)
      have hu : ‖u‖ = 1 := by
        have hperp : ⟪e₀, Complex.I • e₁⟫_ℂ = 0 := by
          rw [inner_smul_right, h01, mul_zero]
        have hsq : ‖u‖ ^ 2 = 1 := by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow]
          have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero e₀ (Complex.I • e₁)
            hperp
          have hsum_sq : ‖e₀ + Complex.I • e₁‖ ^ 2 = 2 := by
            calc ‖e₀ + Complex.I • e₁‖ ^ 2
                = ‖e₀‖ ^ 2 + ‖Complex.I • e₁‖ ^ 2 := by simpa [sq] using hpyth
              _ = 2 := by rw [norm_smul, Complex.norm_I, one_mul, he₀, he₁]; norm_num
          rw [hsum_sq, div_pow, one_pow, Real.sq_sqrt zero_le_two]
          norm_num
        exact (sq_eq_sq₀ (norm_nonneg u) zero_le_one).mp (by rw [hsq, one_pow])
      have hJu : J u = (((1 / √2 : ℝ) : ℂ) * Complex.I) • e₀ := by
        change ContinuousLinearMap.jordanShiftFinTwo u = (((1 / √2 : ℝ) : ℂ) * Complex.I) • e₀
        rw [ContinuousLinearMap.jordanShiftFinTwo_def, InnerProductSpace.rankOne_apply]
        change ⟪e₁, ((1 / √2 : ℝ) : ℂ) • (e₀ + Complex.I • e₁)⟫_ℂ • e₀ =
          (((1 / √2 : ℝ) : ℂ) * Complex.I) • e₀
        rw [inner_smul_right, inner_add_right, inner_smul_right, h10, h11, mul_one, zero_add]
      have hinner_Ju : ⟪u, J u⟫_ℂ = Complex.I / 2 := by
        rw [hJu, inner_smul_right]
        simp only [u, inner_add_left, inner_smul_left, h00, h10, Complex.conj_ofReal,
          Complex.conj_I]
        have hsq2 : ((1 / √2 : ℝ) : ℂ) * ((1 / √2 : ℝ) : ℂ) = 1 / 2 := by
          rw [← Complex.ofReal_mul, ← sq, div_pow, one_pow, Real.sq_sqrt zero_le_two]
          push_cast
          ring
        calc ((1 / √2 : ℝ) : ℂ) * Complex.I * (((1 / √2 : ℝ) : ℂ) * (1 + -Complex.I * 0))
            = (((1 / √2 : ℝ) : ℂ) * ((1 / √2 : ℝ) : ℂ)) * Complex.I := by ring
          _ = Complex.I / 2 := by rw [hsq2]; ring
      have hinner_Au : ⟪u, A u⟫_ℂ = (3 / 2 : ℂ) * Complex.I := by
        change ⟪u, (J + Complex.I • 1) u⟫_ℂ = (3 / 2 : ℂ) * Complex.I
        rw [add_apply, smul_apply, one_apply_eq_self, inner_add_right,
          inner_smul_right, hinner_Ju, inner_self_eq_norm_sq_to_K, hu]
        push_cast
        ring
      have hbound := A.norm_inner_apply_self_le_numericalRadius u
      rw [hu, one_pow, mul_one, hinner_Au, norm_mul, Complex.norm_I, mul_one] at hbound
      have h32 : ‖(3 / 2 : ℂ)‖ = 3 / 2 := by norm_num
      linarith
  let g : ℝ → ℝ := fun t ↦ ((1 - t) • A + t • (A†)).numericalRadius
  have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
    (continuous_numericalRadius_convex A (A†)).continuousOn
  have hg_re_le : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ‖(ℜ A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖ ≤ g t := by
    intro t _
    have hre_t : (ℜ ((1 - t) • A + t • (A†)) :
        EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
        (ℜ A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by
      have hre_adj : (ℜ (A†) : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
          (ℜ A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by
        rw [realPart_apply_coe, realPart_apply_coe, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_adjoint, add_comm]
      rw [map_add, LinearMap.map_smul, LinearMap.map_smul]
      change (1 - t) • (ℜ A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) +
          t • (ℜ (A†) : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
        (ℜ A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      rw [hre_adj, ← add_smul, sub_add_cancel, one_smul]
    have hle :=
      PaperLib.ContinuousLinearMap.norm_cartesianSlice_le_numericalRadius
        ((1 - t) • A + t • (A†)) 0
    simp only [PaperLib.ContinuousLinearMap.cartesianSlice_def, Real.cos_zero, Real.sin_zero,
      one_smul, zero_smul, add_zero, hre_t] at hle
    exact hle
  have hg_le_nr : ∀ t ∈ Set.Ioc (0 : ℝ) 1, g t ≤ A.numericalRadius := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1.le
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    calc (((1 - t) • A) + (t • (A†))).numericalRadius
        ≤ ((1 - t) • A).numericalRadius + (t • (A†)).numericalRadius :=
          ContinuousLinearMap.numericalRadius_add_le _ _
      _ = (1 - t) * A.numericalRadius + t * A.numericalRadius := by
          rw [← Complex.coe_smul, ← Complex.coe_smul, ContinuousLinearMap.numericalRadius_smul,
            ContinuousLinearMap.numericalRadius_smul, ContinuousLinearMap.numericalRadius_adjoint,
            Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ht1, Real.norm_of_nonneg ht0]
      _ = A.numericalRadius := by ring
  have hg0 : g 0 = 3 / 2 := by
    simp [g, hnr_A]
  have hg_half : g (1 / 2) = 1 / 2 := by
    have hmid : (1 - (1 / 2 : ℝ)) • A + (1 / 2 : ℝ) • (A†) =
        (ℜ A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by
      rw [realPart_apply_coe, ContinuousLinearMap.star_eq_adjoint,
        show (1 - (1 / 2 : ℝ) : ℝ) = 2⁻¹ by norm_num,
        show (1 / 2 : ℝ) = 2⁻¹ by norm_num, ← smul_add]
    rw [show g (1 / 2) = ((1 - (1 / 2 : ℝ)) • A + (1 / 2 : ℝ) • (A†)).numericalRadius from rfl,
      hmid, (ℜ A).2.numericalRadius_eq_opNorm, hnorm_re]
  refine ⟨hnot_normal, hnorm_re, hnr_A, ?_, ?_⟩
  · have hconst :
        (∫ _ in (0 : ℝ)..1,
          ‖(ℜ A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖) =
          ‖(ℜ A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖ := by
      simp
    rw [← hconst]
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      zero_lt_one continuousOn_const hg_cont hg_re_le
      ⟨0, Set.left_mem_Icc.mpr zero_le_one, ?_⟩
    change ‖(ℜ A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖ < g 0
    rw [hnorm_re, hg0]
    norm_num
  · have hconst : (∫ _ in (0 : ℝ)..1, A.numericalRadius) = A.numericalRadius := by
      simp
    rw [← hconst]
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      zero_lt_one hg_cont continuousOn_const hg_le_nr
      ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    change g (1 / 2) < A.numericalRadius
    rw [hg_half, hnr_A]
    norm_num

end FinTwoWitnesses

end Papers.arxiv_2602_14460
