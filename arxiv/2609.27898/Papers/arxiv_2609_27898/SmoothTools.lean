module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuhang Liu, "A Smooth Nonnegatively Curved
   Sphere Whose Zero-Curvature Point Locus Has Hausdorff Dimension 1/2", arXiv:2609.27898,
   https://arxiv.org/abs/2609.27898. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Smooth Zero-Set Functions, Regularized Maximum, and Hessian Convexity

This module formalizes smooth auxiliary constructions used in the construction of a smooth
nonnegatively curved sphere:

1. Existence of a smooth nonnegative function on `ℝ` with a prescribed closed zero set, and an
   even `[0, 1]`-valued refinement when the closed set is symmetric about `0`.
2. Construction of a smooth regularized maximum `regMax δ` via convolution of `|·|` with an even
   compactly supported smooth mollifier `mollifier δ`, together with its approximation bounds,
   exactness outside the `δ`-band, convexity preservation, first and second derivative (Hessian)
   formulas for compositions `regMax δ (A ·, B ·)`, and strict Hessian positivity in the
   transition zone `|A - B| < δ`.
3. A general Hessian-semidefiniteness criterion `convexOn_of_hessian_nonneg` for `C²` functions on
   open convex subsets of real normed spaces.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_27898

open MeasureTheory Set
open scoped ContDiff Pointwise Topology

/-! ### Smooth functions with prescribed closed zero sets -/

/-- For every closed subset `A ⊆ ℝ`, there exists a smooth nonnegative function `q : ℝ → ℝ` whose
zero set `q ⁻¹' {0}` equals `A`. -/
theorem exists_smooth_nonneg_zeroSet {A : Set ℝ} (hA : IsClosed A) :
    ∃ q : ℝ → ℝ, ContDiff ℝ ∞ q ∧ (∀ t, 0 ≤ q t) ∧ q ⁻¹' {0} = A := by
  obtain ⟨q, hq_supp, hq_smooth, hq_range⟩ :=
    hA.isOpen_compl.exists_contDiff_support_eq (n := (⊤ : ℕ∞))
  refine ⟨q, hq_smooth, fun t ↦ (hq_range ⟨t, rfl⟩).1, ?_⟩
  ext t
  simp only [mem_preimage, mem_singleton_iff]
  have hmem : t ∈ Aᶜ ↔ q t ≠ 0 := by
    rw [← hq_supp, Function.mem_support]
  simpa [not_not] using hmem.not.symm

/-- For every symmetric closed subset `A ⊆ ℝ` (`-A = A`), there exists an even smooth function
`q : ℝ → ℝ` taking values in `[0, 1]` whose zero set equals `A`. -/
theorem exists_smooth_even_zeroSet {A : Set ℝ} (hA : IsClosed A) (hsym : -A = A) :
    ∃ q : ℝ → ℝ, ContDiff ℝ ∞ q ∧ (∀ t, q (-t) = q t) ∧
      (∀ t, 0 ≤ q t ∧ q t ≤ 1) ∧ q ⁻¹' {0} = A := by
  obtain ⟨q₀, hq₀_smooth, hq₀_nonneg, hq₀_zero⟩ := exists_smooth_nonneg_zeroSet hA
  let s : ℝ → ℝ := fun t ↦ q₀ t + q₀ (-t)
  have hs_smooth : ContDiff ℝ ∞ s := hq₀_smooth.add (hq₀_smooth.comp contDiff_neg)
  have hs_nonneg : ∀ t, 0 ≤ s t := fun t ↦ add_nonneg (hq₀_nonneg t) (hq₀_nonneg (-t))
  have hs_even : ∀ t, s (-t) = s t := fun t ↦ by simp [s, add_comm]
  have hden_pos : ∀ t, 0 < 1 + s t := fun t ↦ by linarith [hs_nonneg t]
  refine ⟨fun t ↦ s t / (1 + s t), ?_, ?_, ?_, ?_⟩
  · exact hs_smooth.div (contDiff_const.add hs_smooth) (fun t ↦ (hden_pos t).ne')
  · intro t
    dsimp only
    rw [hs_even t]
  · intro t
    exact ⟨div_nonneg (hs_nonneg t) (hden_pos t).le,
      (div_le_one (hden_pos t)).mpr (by linarith)⟩
  · ext t
    simp only [mem_preimage, mem_singleton_iff]
    rw [div_eq_zero_iff, or_iff_left (hden_pos t).ne']
    have hadd : s t = 0 ↔ q₀ t = 0 ∧ q₀ (-t) = 0 :=
      add_eq_zero_iff_of_nonneg (hq₀_nonneg t) (hq₀_nonneg (-t))
    have hq0_iff : ∀ u, q₀ u = 0 ↔ u ∈ A := fun u ↦ by
      rw [← hq₀_zero]
      rfl
    have hneg_mem : -t ∈ A ↔ t ∈ A := by
      conv_rhs => rw [← hsym]
      rfl
    rw [hadd, hq0_iff, hq0_iff, hneg_mem, and_self]

/-! ### Even compactly supported smooth mollifier on `ℝ` -/

private lemma integral_comp_neg_real (f : ℝ → ℝ) : (∫ x : ℝ, f (-x)) = ∫ x : ℝ, f x := by
  simpa using Measure.integral_comp_mul_left (g := f) (a := (-1 : ℝ))

private lemma u_real_int_pos : 0 < ∫ t : ℝ, ExistsContDiffBumpBase.u (E := ℝ) t := by
  refine (integral_pos_iff_support_of_nonneg ExistsContDiffBumpBase.u_nonneg ?_).mpr ?_
  · exact (ExistsContDiffBumpBase.u_continuous ℝ).integrable_of_hasCompactSupport
      (ExistsContDiffBumpBase.u_compact_support ℝ)
  · rw [ExistsContDiffBumpBase.u_support]
    exact Metric.measure_ball_pos volume (0 : ℝ) zero_lt_one

/-- An even, nonnegative, smooth mollifier on `ℝ` with support `(-δ, δ)` and Lebesgue integral `1`
for every `δ > 0`. -/
def mollifier (δ : ℝ) (r : ℝ) : ℝ :=
  ((∫ t : ℝ, ExistsContDiffBumpBase.u (E := ℝ) t) * |δ|)⁻¹ *
    ExistsContDiffBumpBase.u (E := ℝ) (δ⁻¹ * r)

/-- Explicit formula for `mollifier`. -/
theorem mollifier_def (δ r : ℝ) :
    mollifier δ r =
      ((∫ t : ℝ, ExistsContDiffBumpBase.u (E := ℝ) t) * |δ|)⁻¹ *
        ExistsContDiffBumpBase.u (E := ℝ) (δ⁻¹ * r) := by
  rfl

/-- The mollifier `mollifier δ` is smooth on `ℝ`. -/
theorem mollifier_contDiff (δ : ℝ) : ContDiff ℝ ∞ (mollifier δ) := by
  change ContDiff ℝ ∞ (fun r : ℝ ↦
    ((∫ t : ℝ, ExistsContDiffBumpBase.u (E := ℝ) t) * |δ|)⁻¹ *
      ExistsContDiffBumpBase.u (E := ℝ) (δ⁻¹ * r))
  exact contDiff_const.mul
    ((ExistsContDiffBumpBase.u_smooth ℝ).comp (contDiff_const.mul contDiff_id))

/-- The mollifier `mollifier δ` is everywhere nonnegative. -/
theorem mollifier_nonneg (δ r : ℝ) : 0 ≤ mollifier δ r := by
  rw [mollifier_def]
  exact mul_nonneg
    (inv_nonneg.mpr (mul_nonneg u_real_int_pos.le (abs_nonneg δ)))
    (ExistsContDiffBumpBase.u_nonneg _)

/-- The mollifier `mollifier δ` is even. -/
theorem mollifier_even (δ r : ℝ) : mollifier δ (-r) = mollifier δ r := by
  rw [mollifier_def, mollifier_def, mul_neg, ExistsContDiffBumpBase.u_neg]

/-- The mollifier `mollifier δ` is strictly positive on `(-δ, δ)`. -/
theorem mollifier_pos_of_abs_lt {δ r : ℝ} (hr : |r| < δ) : 0 < mollifier δ r := by
  have hδ : 0 < δ := (abs_nonneg r).trans_lt hr
  rw [mollifier_def]
  have hcoeff : 0 < ((∫ t : ℝ, ExistsContDiffBumpBase.u (E := ℝ) t) * |δ|)⁻¹ :=
    inv_pos.mpr (mul_pos u_real_int_pos (abs_pos.mpr hδ.ne'))
  have hmem : δ⁻¹ * r ∈ Function.support (ExistsContDiffBumpBase.u (E := ℝ)) := by
    rw [ExistsContDiffBumpBase.u_support, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs,
      abs_mul, abs_inv, abs_of_pos hδ]
    exact (inv_mul_lt_one₀ hδ).mpr hr
  have hu_pos : 0 < ExistsContDiffBumpBase.u (E := ℝ) (δ⁻¹ * r) :=
    lt_of_le_of_ne (ExistsContDiffBumpBase.u_nonneg _) (Ne.symm (Function.mem_support.mp hmem))
  exact mul_pos hcoeff hu_pos

/-- The mollifier `mollifier δ` vanishes outside `(-δ, δ)`. -/
theorem mollifier_eq_zero_of_le_abs {δ r : ℝ} (hδ : 0 < δ) (hr : δ ≤ |r|) :
    mollifier δ r = 0 := by
  rw [mollifier_def]
  have hnotmem : δ⁻¹ * r ∉ Function.support (ExistsContDiffBumpBase.u (E := ℝ)) := by
    rw [ExistsContDiffBumpBase.u_support, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs,
      abs_mul, abs_inv, abs_of_pos hδ, not_lt]
    exact (one_le_inv_mul₀ hδ).mpr hr
  rw [Function.notMem_support.mp hnotmem, mul_zero]

/-- The mollifier `mollifier δ` has compact support for `δ > 0`. -/
theorem mollifier_hasCompactSupport {δ : ℝ} (hδ : 0 < δ) : HasCompactSupport (mollifier δ) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -δ) (b := δ)) ?_
  intro r hr
  have hlt : |r| < δ := by
    by_contra h
    push Not at h
    exact Function.mem_support.mp hr (mollifier_eq_zero_of_le_abs hδ h)
  exact ⟨(abs_lt.mp hlt).1.le, (abs_lt.mp hlt).2.le⟩

/-- The mollifier `mollifier δ` is Lebesgue integrable on `ℝ`. -/
theorem mollifier_integrable (δ : ℝ) : Integrable (mollifier δ) := by
  rcases lt_trichotomy δ 0 with hneg | rfl | hpos
  · have hcomp : HasCompactSupport (mollifier δ) := by
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_Icc (a := δ) (b := -δ)) ?_
      intro r hr
      have hnot : δ⁻¹ * r ∈ Function.support (ExistsContDiffBumpBase.u (E := ℝ)) := by
        intro hzero
        exact Function.mem_support.mp hr (by rw [mollifier_def, hzero, mul_zero])
      rw [ExistsContDiffBumpBase.u_support, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs,
        abs_mul, abs_inv, abs_of_neg hneg] at hnot
      have hlt : |r| < -δ := (inv_mul_lt_one₀ (neg_pos.mpr hneg)).mp hnot
      exact ⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩
    exact (mollifier_contDiff δ).continuous.integrable_of_hasCompactSupport hcomp
  · have hzero : mollifier 0 = 0 := by
      ext r
      simp [mollifier_def]
    rw [hzero]
    exact integrable_zero _ _ _
  · exact (mollifier_contDiff δ).continuous.integrable_of_hasCompactSupport
      (mollifier_hasCompactSupport hpos)

/-- For `δ > 0`, the Lebesgue integral of `mollifier δ` over `ℝ` equals `1`. -/
theorem mollifier_integral {δ : ℝ} (hδ : 0 < δ) : ∫ r : ℝ, mollifier δ r = 1 := by
  simp_rw [mollifier_def]
  rw [integral_const_mul, Measure.integral_comp_mul_left
    (g := ExistsContDiffBumpBase.u (E := ℝ)) (a := δ⁻¹)]
  simp only [inv_inv, smul_eq_mul, abs_of_pos hδ]
  have hu : (∫ t : ℝ, ExistsContDiffBumpBase.u (E := ℝ) t) ≠ 0 := u_real_int_pos.ne'
  field_simp [hu, hδ.ne']

private lemma mollifier_eq_zero_of_notMem_Ioc {δ R r : ℝ} (hδ : 0 < δ) (hR : δ ≤ R)
    (hr : r ∉ Ioc (-R) R) : mollifier δ r = 0 := by
  apply mollifier_eq_zero_of_le_abs hδ
  rw [mem_Ioc, not_and_or, not_lt, not_le] at hr
  rcases hr with h1 | h2
  · exact le_trans hR (by linarith [neg_le_abs r])
  · exact le_trans hR (le_trans h2.le (le_abs_self r))

/-- For `0 < δ ≤ R`, the interval integral of `mollifier δ` over `[-R, R]` equals `1`. -/
theorem mollifier_intervalIntegral {δ R : ℝ} (hδ : 0 < δ) (hR : δ ≤ R) :
    ∫ r in (-R)..R, mollifier δ r = 1 := by
  rw [intervalIntegral.integral_of_le (by linarith : -R ≤ R),
    setIntegral_eq_integral_of_forall_compl_eq_zero, mollifier_integral hδ]
  exact fun _ hr ↦ mollifier_eq_zero_of_notMem_Ioc hδ hR hr

/-- The first moment of `mollifier δ` vanishes by evenness. -/
theorem mollifier_first_moment_eq_zero (δ : ℝ) : ∫ r : ℝ, r * mollifier δ r = 0 := by
  have h1 : (∫ r : ℝ, r * mollifier δ r) = ∫ r : ℝ, (-r) * mollifier δ (-r) :=
    (integral_comp_neg_real (fun r : ℝ ↦ r * mollifier δ r)).symm
  have h2 : (∫ r : ℝ, (-r) * mollifier δ (-r)) = -(∫ r : ℝ, r * mollifier δ r) := by
    simp_rw [mollifier_even, neg_mul, integral_neg]
  linarith

private lemma mul_mollifier_integrable {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun r : ℝ ↦ r * mollifier δ r) :=
  (continuous_id.mul (mollifier_contDiff δ).continuous).integrable_of_hasCompactSupport
    ((mollifier_hasCompactSupport hδ).mul_left)

private lemma abs_sub_mul_mollifier_integrable {δ : ℝ} (hδ : 0 < δ) (s : ℝ) :
    Integrable (fun r : ℝ ↦ |s - r| * mollifier δ r) :=
  (((continuous_const.sub continuous_id).abs).mul
    (mollifier_contDiff δ).continuous).integrable_of_hasCompactSupport
    ((mollifier_hasCompactSupport hδ).mul_left)

/-! ### Smoothed absolute value and regularized maximum -/

/-- The smooth regularization of the absolute value obtained by convolving `|·|` with
`mollifier δ`. -/
def regAbs (δ : ℝ) (s : ℝ) : ℝ :=
  ∫ r : ℝ, |s - r| * mollifier δ r

/-- Explicit integral formula for `regAbs`. -/
theorem regAbs_def (δ s : ℝ) : regAbs δ s = ∫ r : ℝ, |s - r| * mollifier δ r := by rfl

/-- The explicit derivative of `regAbs δ`, given by `2 ∫_{-∞}^s mollifier δ - 1`. -/
def regAbsDeriv (δ : ℝ) (s : ℝ) : ℝ :=
  2 * (∫ r in Iic s, mollifier δ r) - 1

/-- Explicit formula for `regAbsDeriv`. -/
theorem regAbsDeriv_def (δ s : ℝ) :
    regAbsDeriv δ s = 2 * (∫ r in Iic s, mollifier δ r) - 1 := by rfl

/-- The regularized maximum `M_δ(a, b) = (a + b + regAbs δ (a - b)) / 2`. -/
def regMax (δ : ℝ) (p : ℝ × ℝ) : ℝ :=
  (p.1 + p.2 + regAbs δ (p.1 - p.2)) / 2

/-- Unapplied formula for `regMax`. -/
theorem regMax_def (δ : ℝ) :
    regMax δ = fun p : ℝ × ℝ ↦ (p.1 + p.2 + regAbs δ (p.1 - p.2)) / 2 := by rfl

/-- Pointwise formula for `regMax`. -/
@[simp]
theorem regMax_apply (δ a b : ℝ) :
    regMax δ (a, b) = (a + b + regAbs δ (a - b)) / 2 := by rfl

/-- The smoothed absolute value `regAbs δ` is even. -/
theorem regAbs_even (δ s : ℝ) : regAbs δ (-s) = regAbs δ s := by
  rw [regAbs_def, regAbs_def]
  rw [← integral_comp_neg_real (fun r : ℝ ↦ |-s - r| * mollifier δ r)]
  congr 1 with r
  rw [show -s - -r = -(s - r) by ring, abs_neg, mollifier_even]

/-- The regularized maximum `regMax δ` is symmetric in its two arguments. -/
theorem regMax_comm (δ a b : ℝ) : regMax δ (a, b) = regMax δ (b, a) := by
  simp only [regMax_apply]
  rw [add_comm a b, show b - a = -(a - b) by ring, regAbs_even]

private lemma regAbs_eq_self_of_le {δ s : ℝ} (hδ : 0 < δ) (hs : δ ≤ s) :
    regAbs δ s = s := by
  rw [regAbs_def]
  have hcongr : (fun r : ℝ ↦ |s - r| * mollifier δ r) =
      fun r : ℝ ↦ s * mollifier δ r - r * mollifier δ r := by
    ext r
    by_cases hr : |r| < δ
    · have hle : r ≤ s := le_trans (le_trans (le_abs_self r) hr.le) hs
      rw [abs_of_nonneg (sub_nonneg.mpr hle), sub_mul]
    · push Not at hr
      rw [mollifier_eq_zero_of_le_abs hδ hr, mul_zero, mul_zero, mul_zero, sub_self]
  rw [hcongr, integral_sub ((mollifier_integrable δ).const_mul s) (mul_mollifier_integrable hδ),
    integral_const_mul, mollifier_integral hδ, mollifier_first_moment_eq_zero, mul_one, sub_zero]

/-- For `|s| ≥ δ`, the smoothed absolute value agrees identically with `|s|`. -/
theorem regAbs_eq_abs_of_le_abs {δ s : ℝ} (hδ : 0 < δ) (hs : δ ≤ |s|) :
    regAbs δ s = |s| := by
  rcases le_total 0 s with hpos | hneg
  · rw [abs_of_nonneg hpos] at hs ⊢
    exact regAbs_eq_self_of_le hδ hs
  · rw [abs_of_nonpos hneg] at hs ⊢
    rw [← regAbs_even]
    exact regAbs_eq_self_of_le hδ hs

private lemma self_le_regAbs {δ : ℝ} (hδ : 0 < δ) (s : ℝ) : s ≤ regAbs δ s := by
  have hint1 : Integrable (fun r : ℝ ↦ s * mollifier δ r - r * mollifier δ r) :=
    ((mollifier_integrable δ).const_mul s).sub (mul_mollifier_integrable hδ)
  have heq : (∫ r : ℝ, (s * mollifier δ r - r * mollifier δ r)) = s := by
    rw [integral_sub ((mollifier_integrable δ).const_mul s) (mul_mollifier_integrable hδ),
      integral_const_mul, mollifier_integral hδ, mollifier_first_moment_eq_zero,
      mul_one, sub_zero]
  rw [regAbs_def]
  calc
    s = ∫ r : ℝ, (s * mollifier δ r - r * mollifier δ r) := heq.symm
    _ ≤ ∫ r : ℝ, |s - r| * mollifier δ r := by
      refine integral_mono hint1 (abs_sub_mul_mollifier_integrable hδ s) fun r ↦ ?_
      rw [← sub_mul]
      exact mul_le_mul_of_nonneg_right (le_abs_self (s - r)) (mollifier_nonneg δ r)

/-- The smoothed absolute value dominates `|s|`. -/
theorem abs_le_regAbs {δ : ℝ} (hδ : 0 < δ) (s : ℝ) : |s| ≤ regAbs δ s := by
  rcases le_total 0 s with hpos | hneg
  · rw [abs_of_nonneg hpos]
    exact self_le_regAbs hδ s
  · rw [abs_of_nonpos hneg, ← regAbs_even]
    exact self_le_regAbs hδ (-s)

/-- The smoothed absolute value exceeds `|s|` by at most `δ`. -/
theorem regAbs_le_abs_add {δ : ℝ} (hδ : 0 < δ) (s : ℝ) : regAbs δ s ≤ |s| + δ := by
  have heq : (∫ r : ℝ, (|s| + δ) * mollifier δ r) = |s| + δ := by
    rw [integral_const_mul, mollifier_integral hδ, mul_one]
  rw [← heq, regAbs_def]
  refine integral_mono (abs_sub_mul_mollifier_integrable hδ s)
    ((mollifier_integrable δ).const_mul (|s| + δ)) fun r ↦ ?_
  by_cases hr : |r| < δ
  · refine mul_le_mul_of_nonneg_right ?_ (mollifier_nonneg δ r)
    calc
      |s - r| ≤ |s| + |r| := abs_sub s r
      _ ≤ |s| + δ := by linarith
  · push Not at hr
    rw [mollifier_eq_zero_of_le_abs hδ hr, mul_zero, mul_zero]

private lemma setIntegral_Iic_eq_intervalIntegral {δ R s : ℝ} (hδ : 0 < δ) (hR : δ ≤ R)
    (hs : -R ≤ s) :
    (∫ r in Iic s, mollifier δ r) = ∫ r in (-R)..s, mollifier δ r := by
  rw [intervalIntegral.integral_of_le hs]
  refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Iic.nullMeasurableSet
    Ioc_subset_Iic_self ?_
  filter_upwards with r hr
  apply mollifier_eq_zero_of_le_abs hδ
  have hrs : r ≤ s := hr.1
  have hnot : ¬ (-R < r ∧ r ≤ s) := hr.2
  have hle : r ≤ -R := by
    by_contra hgt
    push Not at hgt
    exact hnot ⟨hgt, hrs⟩
  exact le_trans hR (by linarith [neg_le_abs r])

private lemma regAbs_eq_interval_formula {δ R s : ℝ} (hδ : 0 < δ) (hR : δ ≤ R)
    (hs1 : -R ≤ s) (hs2 : s ≤ R) :
    regAbs δ s =
      s * (2 * (∫ r in (-R)..s, mollifier δ r) - 1) -
        2 * (∫ r in (-R)..s, r * mollifier δ r) := by
  have hleR : -R ≤ R := by linarith
  have hm_int : ∀ a b : ℝ, IntervalIntegrable (mollifier δ) volume a b :=
    fun a b ↦ (mollifier_contDiff δ).continuous.intervalIntegrable a b
  have hrm_int : ∀ a b : ℝ, IntervalIntegrable (fun r ↦ r * mollifier δ r) volume a b :=
    fun a b ↦ (continuous_id.mul (mollifier_contDiff δ).continuous).intervalIntegrable a b
  have habs_int : ∀ a b : ℝ, IntervalIntegrable (fun r ↦ |s - r| * mollifier δ r) volume a b :=
    fun a b ↦ (((continuous_const.sub continuous_id).abs).mul
      (mollifier_contDiff δ).continuous).intervalIntegrable a b
  have hreg_eq : regAbs δ s = ∫ r in (-R)..R, |s - r| * mollifier δ r := by
    rw [regAbs_def, intervalIntegral.integral_of_le hleR,
      setIntegral_eq_integral_of_forall_compl_eq_zero]
    exact fun r hr ↦ by rw [mollifier_eq_zero_of_notMem_Ioc hδ hR hr, mul_zero]
  have hsplit : (∫ r in (-R)..R, |s - r| * mollifier δ r) =
      (∫ r in (-R)..s, |s - r| * mollifier δ r) + (∫ r in s..R, |s - r| * mollifier δ r) :=
    (intervalIntegral.integral_add_adjacent_intervals (habs_int (-R) s) (habs_int s R)).symm
  have hleft : (∫ r in (-R)..s, |s - r| * mollifier δ r) =
      s * (∫ r in (-R)..s, mollifier δ r) - ∫ r in (-R)..s, r * mollifier δ r := by
    have hcongr : ∫ r in (-R)..s, |s - r| * mollifier δ r =
        ∫ r in (-R)..s, (s * mollifier δ r - r * mollifier δ r) := by
      rw [intervalIntegral.integral_of_le hs1, intervalIntegral.integral_of_le hs1]
      refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
      rw [abs_of_nonneg (sub_nonneg.mpr hr.2), sub_mul]
    rw [hcongr, intervalIntegral.integral_sub ((hm_int (-R) s).const_mul s) (hrm_int (-R) s),
      intervalIntegral.integral_const_mul]
  have hright : (∫ r in s..R, |s - r| * mollifier δ r) =
      (∫ r in s..R, r * mollifier δ r) - s * (∫ r in s..R, mollifier δ r) := by
    have hcongr : ∫ r in s..R, |s - r| * mollifier δ r =
        ∫ r in s..R, (r * mollifier δ r - s * mollifier δ r) := by
      rw [intervalIntegral.integral_of_le hs2, intervalIntegral.integral_of_le hs2]
      refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
      rw [abs_of_nonpos (sub_nonpos.mpr hr.1.le), neg_sub, sub_mul]
    rw [hcongr, intervalIntegral.integral_sub (hrm_int s R) ((hm_int s R).const_mul s),
      intervalIntegral.integral_const_mul]
  have htot_m : (∫ r in (-R)..s, mollifier δ r) + (∫ r in s..R, mollifier δ r) = 1 := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hm_int (-R) s) (hm_int s R),
      mollifier_intervalIntegral hδ hR]
  have htot_rm : (∫ r in (-R)..s, r * mollifier δ r) + (∫ r in s..R, r * mollifier δ r) = 0 := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hrm_int (-R) s) (hrm_int s R),
      intervalIntegral.integral_of_le hleR, setIntegral_eq_integral_of_forall_compl_eq_zero,
      mollifier_first_moment_eq_zero]
    exact fun r hr ↦ by rw [mollifier_eq_zero_of_notMem_Ioc hδ hR hr, mul_zero]
  have hD : (∫ r in s..R, mollifier δ r) = 1 - ∫ r in (-R)..s, mollifier δ r := by linarith
  have hC : (∫ r in s..R, r * mollifier δ r) = -(∫ r in (-R)..s, r * mollifier δ r) := by linarith
  rw [hreg_eq, hsplit, hleft, hright, hD, hC]
  ring

/-- The smoothed absolute value `regAbs δ` has derivative `regAbsDeriv δ s` at every `s : ℝ`. -/
theorem hasDerivAt_regAbs {δ : ℝ} (hδ : 0 < δ) (s : ℝ) :
    HasDerivAt (regAbs δ) (regAbsDeriv δ s) s := by
  let R : ℝ := max δ (|s| + 1)
  have hRδ : δ ≤ R := le_max_left _ _
  have hs_lt : |s| < R := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hs_mem : s ∈ Ioo (-R) R := abs_lt.mp hs_lt
  have hF : HasDerivAt (fun t ↦ ∫ r in (-R)..t, mollifier δ r) (mollifier δ s) s :=
    intervalIntegral.integral_hasDerivAt_right
      ((mollifier_contDiff δ).continuous.intervalIntegrable (-R) s)
      ((mollifier_contDiff δ).continuous.stronglyMeasurableAtFilter _ _)
      (mollifier_contDiff δ).continuous.continuousAt
  have hG : HasDerivAt (fun t ↦ ∫ r in (-R)..t, r * mollifier δ r) (s * mollifier δ s) s :=
    intervalIntegral.integral_hasDerivAt_right
      ((continuous_id.mul (mollifier_contDiff δ).continuous).intervalIntegrable (-R) s)
      ((continuous_id.mul (mollifier_contDiff δ).continuous).stronglyMeasurableAtFilter _ _)
      (continuous_id.mul (mollifier_contDiff δ).continuous).continuousAt
  have hcomb : HasDerivAt
      (fun t ↦ t * (2 * (∫ r in (-R)..t, mollifier δ r) - 1) -
        2 * (∫ r in (-R)..t, r * mollifier δ r))
      (2 * (∫ r in (-R)..s, mollifier δ r) - 1) s := by
    have h1 := ((hasDerivAt_id s).mul ((hF.const_mul 2).sub_const 1)).sub (hG.const_mul 2)
    have hval : 1 * (2 * (∫ r in (-R)..s, mollifier δ r) - 1) +
        s * (2 * mollifier δ s) - 2 * (s * mollifier δ s) =
        2 * (∫ r in (-R)..s, mollifier δ r) - 1 := by ring
    rw [← hval]
    exact h1
  have heq : regAbs δ =ᶠ[𝓝 s]
      fun t ↦ t * (2 * (∫ r in (-R)..t, mollifier δ r) - 1) -
        2 * (∫ r in (-R)..t, r * mollifier δ r) := by
    filter_upwards [isOpen_Ioo.mem_nhds hs_mem] with t ht
    exact regAbs_eq_interval_formula hδ hRδ ht.1.le ht.2.le
  rw [regAbsDeriv_def, setIntegral_Iic_eq_intervalIntegral hδ hRδ hs_mem.1.le]
  exact hcomb.congr_of_eventuallyEq heq

/-- Pointwise formula for `deriv (regAbs δ)`. -/
theorem deriv_regAbs {δ : ℝ} (hδ : 0 < δ) (s : ℝ) :
    deriv (regAbs δ) s = regAbsDeriv δ s :=
  (hasDerivAt_regAbs hδ s).deriv

/-- The derivative `regAbsDeriv δ` has derivative `2 * mollifier δ s` at every `s : ℝ`. -/
theorem hasDerivAt_regAbsDeriv {δ : ℝ} (hδ : 0 < δ) (s : ℝ) :
    HasDerivAt (regAbsDeriv δ) (2 * mollifier δ s) s := by
  let R : ℝ := max δ (|s| + 1)
  have hRδ : δ ≤ R := le_max_left _ _
  have hs_lt : |s| < R := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hs_gt : -R < s := (abs_lt.mp hs_lt).1
  have hF : HasDerivAt (fun t ↦ ∫ r in (-R)..t, mollifier δ r) (mollifier δ s) s :=
    intervalIntegral.integral_hasDerivAt_right
      ((mollifier_contDiff δ).continuous.intervalIntegrable (-R) s)
      ((mollifier_contDiff δ).continuous.stronglyMeasurableAtFilter _ _)
      (mollifier_contDiff δ).continuous.continuousAt
  have hcomb : HasDerivAt (fun t ↦ 2 * (∫ r in (-R)..t, mollifier δ r) - 1)
      (2 * mollifier δ s) s :=
    (hF.const_mul 2).sub_const 1
  have heq : regAbsDeriv δ =ᶠ[𝓝 s] fun t ↦ 2 * (∫ r in (-R)..t, mollifier δ r) - 1 := by
    filter_upwards [isOpen_Ioi.mem_nhds hs_gt] with t ht
    rw [regAbsDeriv_def, setIntegral_Iic_eq_intervalIntegral hδ hRδ ht.le]
  exact hcomb.congr_of_eventuallyEq heq

/-- The second derivative of `regAbs δ` equals `2 * mollifier δ`. -/
theorem deriv_deriv_regAbs {δ : ℝ} (hδ : 0 < δ) (s : ℝ) :
    deriv (deriv (regAbs δ)) s = 2 * mollifier δ s := by
  have hfun : deriv (regAbs δ) = regAbsDeriv δ := funext (deriv_regAbs hδ)
  rw [hfun]
  exact (hasDerivAt_regAbsDeriv hδ s).deriv

/-- The smoothed absolute value `regAbs δ` is smooth on `ℝ`. -/
theorem contDiff_regAbs {δ : ℝ} (hδ : 0 < δ) : ContDiff ℝ ∞ (regAbs δ) := by
  have hdiff1 : Differentiable ℝ (regAbs δ) := fun s ↦ (hasDerivAt_regAbs hδ s).differentiableAt
  have hdiff2 : Differentiable ℝ (deriv (regAbs δ)) := by
    have hfun : deriv (regAbs δ) = regAbsDeriv δ := funext (deriv_regAbs hδ)
    rw [hfun]
    exact fun s ↦ (hasDerivAt_regAbsDeriv hδ s).differentiableAt
  have hsmooth2 : ContDiff ℝ ∞ (deriv (deriv (regAbs δ))) := by
    have hfun : deriv (deriv (regAbs δ)) = fun s ↦ 2 * mollifier δ s :=
      funext (deriv_deriv_regAbs hδ)
    rw [hfun]
    exact contDiff_const.mul (mollifier_contDiff δ)
  have hsmooth1 : ContDiff ℝ ∞ (deriv (regAbs δ)) :=
    contDiff_infty_iff_deriv.mpr ⟨hdiff2, hsmooth2⟩
  exact contDiff_infty_iff_deriv.mpr ⟨hdiff1, hsmooth1⟩

/-- The regularized maximum `regMax δ` is smooth on `ℝ × ℝ`. -/
theorem contDiff_regMax {δ : ℝ} (hδ : 0 < δ) : ContDiff ℝ ∞ (regMax δ) := by
  rw [regMax_def]
  exact ((contDiff_fst.add contDiff_snd).add
    ((contDiff_regAbs hδ).comp (contDiff_fst.sub contDiff_snd))).div_const 2

/-- The derivative of `regAbs δ` is bounded in absolute value by `1`. -/
theorem abs_deriv_regAbs_le_one {δ : ℝ} (hδ : 0 < δ) (s : ℝ) :
    |deriv (regAbs δ) s| ≤ 1 := by
  rw [deriv_regAbs hδ, regAbsDeriv_def]
  have h0 : 0 ≤ ∫ r in Iic s, mollifier δ r :=
    setIntegral_nonneg measurableSet_Iic fun r _ ↦ mollifier_nonneg δ r
  have h1 : (∫ r in Iic s, mollifier δ r) ≤ 1 := by
    rw [← mollifier_integral hδ]
    exact setIntegral_le_integral (mollifier_integrable δ)
      (Filter.Eventually.of_forall (mollifier_nonneg δ))
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Strictly inside `(-δ, δ)`, the derivative of `regAbs δ` satisfies
`|deriv (regAbs δ) s| < 1`. -/
theorem abs_deriv_regAbs_lt_one {δ s : ℝ} (hs : |s| < δ) :
    |deriv (regAbs δ) s| < 1 := by
  have hδ : 0 < δ := (abs_nonneg s).trans_lt hs
  have hs1 : -δ < s := (abs_lt.mp hs).1
  have hs2 : s < δ := (abs_lt.mp hs).2
  rw [deriv_regAbs hδ, regAbsDeriv_def]
  have hpos_left : 0 < ∫ r in Iic s, mollifier δ r := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall (mollifier_nonneg δ))
      (mollifier_integrable δ).integrableOn).mpr ?_
    have hsub : Ioo (-δ) s ⊆ Function.support (mollifier δ) ∩ Iic s := by
      intro r hr
      refine ⟨Function.mem_support.mpr (mollifier_pos_of_abs_lt ?_).ne', hr.2.le⟩
      exact abs_lt.mpr ⟨hr.1, hr.2.trans hs2⟩
    have hvol : 0 < volume (Ioo (-δ) s) := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (by linarith)
    exact lt_of_lt_of_le hvol (measure_mono hsub)
  have hpos_right : 0 < ∫ r in Ioi s, mollifier δ r := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall (mollifier_nonneg δ))
      (mollifier_integrable δ).integrableOn).mpr ?_
    have hsub : Ioo s δ ⊆ Function.support (mollifier δ) ∩ Ioi s := by
      intro r hr
      refine ⟨Function.mem_support.mpr (mollifier_pos_of_abs_lt ?_).ne', hr.1⟩
      exact abs_lt.mpr ⟨hs1.trans hr.1, hr.2⟩
    have hvol : 0 < volume (Ioo s δ) := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (by linarith)
    exact lt_of_lt_of_le hvol (measure_mono hsub)
  have hsum : (∫ r in Iic s, mollifier δ r) + (∫ r in Ioi s, mollifier δ r) = 1 := by
    rw [← compl_Iic, integral_add_compl measurableSet_Iic (mollifier_integrable δ),
      mollifier_integral hδ]
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- For `s ≥ δ`, `deriv (regAbs δ) s = 1`. -/
theorem deriv_regAbs_eq_one_of_le {δ s : ℝ} (hδ : 0 < δ) (hs : δ ≤ s) :
    deriv (regAbs δ) s = 1 := by
  rw [deriv_regAbs hδ, regAbsDeriv_def]
  have hint : (∫ r in Iic s, mollifier δ r) = 1 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero, mollifier_integral hδ]
    intro r hr
    apply mollifier_eq_zero_of_le_abs hδ
    have hgt : s < r := not_le.mp hr
    exact le_trans hs (le_trans hgt.le (le_abs_self r))
  rw [hint]
  norm_num

/-- For `s ≤ -δ`, `deriv (regAbs δ) s = -1`. -/
theorem deriv_regAbs_eq_neg_one_of_le {δ s : ℝ} (hδ : 0 < δ) (hs : s ≤ -δ) :
    deriv (regAbs δ) s = -1 := by
  rw [deriv_regAbs hδ, regAbsDeriv_def]
  have hint : (∫ r in Iic s, mollifier δ r) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ ?_
    apply mollifier_eq_zero_of_le_abs hδ
    have hle : r ≤ -δ := le_trans hr hs
    linarith [neg_le_abs r]
  rw [hint]
  norm_num

/-- The smoothed absolute value `regAbs δ` is convex on `ℝ`. -/
theorem convexOn_regAbs {δ : ℝ} (hδ : 0 < δ) : ConvexOn ℝ Set.univ (regAbs δ) := by
  refine convexOn_of_deriv2_nonneg' convex_univ ?_ ?_ ?_
  · exact (contDiff_regAbs hδ).differentiable (by simp) |>.differentiableOn
  · exact ((contDiff_infty_iff_deriv.mp (contDiff_regAbs hδ)).2.differentiable
      (by simp)).differentiableOn
  · intro s _
    change 0 ≤ deriv (deriv (regAbs δ)) s
    rw [deriv_deriv_regAbs hδ]
    exact mul_nonneg (by norm_num) (mollifier_nonneg δ s)

/-- The regularized maximum `regMax δ` is monotone in each coordinate. -/
theorem regMax_mono {δ : ℝ} (hδ : 0 < δ) {a₁ a₂ b₁ b₂ : ℝ} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    regMax δ (a₁, b₁) ≤ regMax δ (a₂, b₂) := by
  have hmono_left : ∀ b : ℝ, Monotone (fun a ↦ regMax δ (a, b)) := fun b ↦ by
    have hderiv : ∀ a : ℝ, HasDerivAt (fun t ↦ regMax δ (t, b))
        ((1 + deriv (regAbs δ) (a - b)) / 2) a := fun a ↦ by
      have h1 : HasDerivAt (fun t ↦ regAbs δ (t - b)) (deriv (regAbs δ) (a - b)) a := by
        rw [deriv_regAbs hδ]
        have hc := (hasDerivAt_regAbs hδ (a - b)).comp a ((hasDerivAt_id a).sub_const b)
        rw [mul_one] at hc
        exact hc
      have h2 := (((hasDerivAt_id a).add_const b).add h1).div_const 2
      have hfun : (fun t ↦ regMax δ (t, b)) = fun t ↦ (t + b + regAbs δ (t - b)) / 2 := by
        ext t
        exact regMax_apply δ t b
      rw [hfun]
      exact h2
    refine monotone_of_deriv_nonneg (fun a ↦ (hderiv a).differentiableAt) fun a ↦ ?_
    rw [(hderiv a).deriv]
    linarith [(abs_le.mp (abs_deriv_regAbs_le_one hδ (a - b))).1]
  calc
    regMax δ (a₁, b₁) ≤ regMax δ (a₂, b₁) := hmono_left b₁ ha
    _ = regMax δ (b₁, a₂) := regMax_comm δ a₂ b₁
    _ ≤ regMax δ (b₂, a₂) := hmono_left a₂ hb
    _ = regMax δ (a₂, b₂) := regMax_comm δ b₂ a₂

/-- The regularized maximum `regMax δ` is jointly convex on `ℝ × ℝ`. -/
theorem convexOn_regMax {δ : ℝ} (hδ : 0 < δ) : ConvexOn ℝ Set.univ (regMax δ) := by
  refine ⟨convex_univ, ?_⟩
  rintro ⟨p₁, p₂⟩ _ ⟨q₁, q₂⟩ _ t₁ t₂ ht₁ ht₂ hsum
  have hconv := (convexOn_regAbs hδ).2 (mem_univ (p₁ - p₂)) (mem_univ (q₁ - q₂)) ht₁ ht₂ hsum
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, regMax_apply] at hconv ⊢
  have hsub : t₁ * p₁ + t₂ * q₁ - (t₁ * p₂ + t₂ * q₂) =
      t₁ * (p₁ - p₂) + t₂ * (q₁ - q₂) := by ring
  rw [hsub]
  linarith

/-! ### Approximation, exactness, convexity, and Hessian formulas for `regMax` -/

/-- The regularized maximum dominates `max a b`. -/
theorem max_le_regMax {δ : ℝ} (hδ : 0 < δ) (a b : ℝ) :
    max a b ≤ regMax δ (a, b) := by
  rw [regMax_apply]
  have h := abs_le_regAbs hδ (a - b)
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab]
    rw [abs_of_nonpos (sub_nonpos.mpr hab)] at h
    linarith
  · rw [max_eq_left hba]
    rw [abs_of_nonneg (sub_nonneg.mpr hba)] at h
    linarith

/-- The regularized maximum exceeds `max a b` by at most `δ / 2`. -/
theorem regMax_le_max_add {δ : ℝ} (hδ : 0 < δ) (a b : ℝ) :
    regMax δ (a, b) ≤ max a b + δ / 2 := by
  rw [regMax_apply]
  have h := regAbs_le_abs_add hδ (a - b)
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab]
    rw [abs_of_nonpos (sub_nonpos.mpr hab)] at h
    linarith
  · rw [max_eq_left hba]
    rw [abs_of_nonneg (sub_nonneg.mpr hba)] at h
    linarith

/-- Outside the transition band `|a - b| < δ`, `regMax δ (a, b)` equals `max a b`. -/
theorem regMax_eq_max_of_le_abs_sub {δ a b : ℝ} (hδ : 0 < δ) (h : δ ≤ |a - b|) :
    regMax δ (a, b) = max a b := by
  rw [regMax_apply, regAbs_eq_abs_of_le_abs hδ h]
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab, abs_of_nonpos (sub_nonpos.mpr hab)]
    ring
  · rw [max_eq_left hba, abs_of_nonneg (sub_nonneg.mpr hba)]
    ring

/-- Composing `regMax δ` with two convex functions preserves convexity. -/
theorem convexOn_regMax_comp {E : Type*} [AddCommGroup E] [Module ℝ E]
    {U : Set E} {A B : E → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hA : ConvexOn ℝ U A) (hB : ConvexOn ℝ U B) :
    ConvexOn ℝ U (fun x ↦ regMax δ (A x, B x)) := by
  refine ⟨hA.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hA' := hA.2 hx hy ha hb hab
  have hB' := hB.2 hx hy ha hb hab
  have hM := (convexOn_regMax hδ).2 (mem_univ (A x, B x)) (mem_univ (A y, B y)) ha hb hab
  simp only [smul_eq_mul, Prod.smul_mk, Prod.mk_add_mk] at hA' hB' hM ⊢
  exact le_trans (regMax_mono hδ hA' hB') hM

/-- First Fréchet derivative of `y ↦ regMax δ (A y, B y)`. -/
theorem fderiv_regMax_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {δ : ℝ} (hδ : 0 < δ) {A B : E → ℝ} {x : E}
    (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B x) (v : E) :
    fderiv ℝ (fun y ↦ regMax δ (A y, B y)) x v =
      ((1 + deriv (regAbs δ) (A x - B x)) / 2) * fderiv ℝ A x v +
      ((1 - deriv (regAbs δ) (A x - B x)) / 2) * fderiv ℝ B x v := by
  have hdiff : HasFDerivAt (fun y ↦ regAbs δ (A y - B y))
      (deriv (regAbs δ) (A x - B x) • (fderiv ℝ A x - fderiv ℝ B x)) x := by
    rw [deriv_regAbs hδ]
    exact (hasDerivAt_regAbs hδ (A x - B x)).comp_hasFDerivAt x
      (hA.hasFDerivAt.sub hB.hasFDerivAt)
  have hsum : HasFDerivAt (fun y ↦ A y + B y + regAbs δ (A y - B y))
      (fderiv ℝ A x + fderiv ℝ B x +
        deriv (regAbs δ) (A x - B x) • (fderiv ℝ A x - fderiv ℝ B x)) x :=
    (hA.hasFDerivAt.add hB.hasFDerivAt).add hdiff
  have hF : HasFDerivAt (fun y ↦ regMax δ (A y, B y))
      ((1 / 2 : ℝ) • (fderiv ℝ A x + fderiv ℝ B x +
        deriv (regAbs δ) (A x - B x) • (fderiv ℝ A x - fderiv ℝ B x))) x := by
    have hmul := hsum.const_mul (1 / 2 : ℝ)
    have hfun : (fun y ↦ regMax δ (A y, B y)) =
        fun y ↦ (1 / 2 : ℝ) * (A y + B y + regAbs δ (A y - B y)) := by
      ext y
      simp only [regMax_apply]
      ring
    rw [hfun]
    exact hmul
  rw [hF.fderiv]
  simp only [smul_apply, add_apply, sub_apply, smul_eq_mul]
  ring

private lemma fderiv_fderiv_add_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (v w : E) :
    fderiv ℝ (fderiv ℝ (fun y ↦ f y + g y)) x v w =
      fderiv ℝ (fderiv ℝ f) x v w + fderiv ℝ (fderiv ℝ g) x v w := by
  have heq : fderiv ℝ (fun y ↦ f y + g y) =ᶠ[𝓝 x] fun y ↦ fderiv ℝ f y + fderiv ℝ g y := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with y hfy hgy
    exact fderiv_add (hfy.differentiableAt (by norm_num)) (hgy.differentiableAt (by norm_num))
  have hsum : HasFDerivAt (fun y ↦ fderiv ℝ f y + fderiv ℝ g y)
      (fderiv ℝ (fderiv ℝ f) x + fderiv ℝ (fderiv ℝ g) x) x :=
    (hf.hasFDerivAt_fderiv le_rfl).add (hg.hasFDerivAt_fderiv le_rfl)
  rw [(hsum.congr_of_eventuallyEq heq).fderiv]
  simp

private lemma fderiv_fderiv_sub_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (v w : E) :
    fderiv ℝ (fderiv ℝ (fun y ↦ f y - g y)) x v w =
      fderiv ℝ (fderiv ℝ f) x v w - fderiv ℝ (fderiv ℝ g) x v w := by
  have heq : fderiv ℝ (fun y ↦ f y - g y) =ᶠ[𝓝 x] fun y ↦ fderiv ℝ f y - fderiv ℝ g y := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with y hfy hgy
    exact fderiv_sub (hfy.differentiableAt (by norm_num)) (hgy.differentiableAt (by norm_num))
  have hdiff : HasFDerivAt (fun y ↦ fderiv ℝ f y - fderiv ℝ g y)
      (fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ g) x) x :=
    (hf.hasFDerivAt_fderiv le_rfl).sub (hg.hasFDerivAt_fderiv le_rfl)
  rw [(hdiff.congr_of_eventuallyEq heq).fderiv]
  simp

/-- Second Fréchet derivative (Hessian) formula for `y ↦ regMax δ (A y, B y)`. -/
theorem fderiv_fderiv_regMax_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {δ : ℝ} (hδ : 0 < δ) {A B : E → ℝ} {x : E}
    (hA : ContDiffAt ℝ 2 A x) (hB : ContDiffAt ℝ 2 B x) (v w : E) :
    fderiv ℝ (fderiv ℝ (fun y ↦ regMax δ (A y, B y))) x v w =
      ((1 + deriv (regAbs δ) (A x - B x)) / 2) * fderiv ℝ (fderiv ℝ A) x v w +
      ((1 - deriv (regAbs δ) (A x - B x)) / 2) * fderiv ℝ (fderiv ℝ B) x v w +
      (1 / 2) * deriv (deriv (regAbs δ)) (A x - B x) *
        (fderiv ℝ A x v - fderiv ℝ B x v) * (fderiv ℝ A x w - fderiv ℝ B x w) := by
  have hfun : (fun y ↦ regMax δ (A y, B y)) =
      (1 / 2 : ℝ) • fun y ↦ (A y + B y) + (regAbs δ ∘ fun z ↦ A z - B z) y := by
    ext y
    simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, regMax_apply]
    ring
  have hadd : ContDiffAt ℝ 2 (fun y ↦ A y + B y) x := hA.add hB
  have hsub : ContDiffAt ℝ 2 (fun y ↦ A y - B y) x := hA.sub hB
  have hreg : ContDiffAt ℝ 2 (regAbs δ) (A x - B x) :=
    ((contDiff_regAbs hδ).contDiffAt).of_le (by simp)
  have hcomp : ContDiffAt ℝ 2 (regAbs δ ∘ fun y ↦ A y - B y) x := hreg.comp x hsub
  rw [hfun, TauCeti.fderiv_fderiv_const_smul]
  simp only [smul_apply, smul_eq_mul]
  rw [fderiv_fderiv_add_apply hadd hcomp v w,
    fderiv_fderiv_add_apply hA hB v w,
    TauCeti.fderiv_fderiv_scalar_comp_apply (f := fun y ↦ A y - B y) hreg hsub v w,
    fderiv_fderiv_sub_apply hA hB v w]
  have hsub_fd : fderiv ℝ (fun y ↦ A y - B y) x = fderiv ℝ A x - fderiv ℝ B x :=
    fderiv_sub (hA.differentiableAt (by norm_num)) (hB.differentiableAt (by norm_num))
  have hiter : iteratedDeriv 2 (regAbs δ) (A x - B x) =
      deriv (deriv (regAbs δ)) (A x - B x) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [hsub_fd, hiter]
  simp only [sub_apply, smul_eq_mul]
  ring

/-- In the transition region `|A x - B x| < δ`, if `A` and `B` have positive semidefinite Hessians
at `x` and at least one of them is strictly positive definite, then the Hessian of
`y ↦ regMax δ (A y, B y)` at `x` is strictly positive definite. -/
theorem hessian_regMax_comp_posDef {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {δ : ℝ} {A B : E → ℝ} {x : E}
    (hA : ContDiffAt ℝ 2 A x) (hB : ContDiffAt ℝ 2 B x)
    (hA_psd : ∀ v, 0 ≤ fderiv ℝ (fderiv ℝ A) x v v)
    (hB_psd : ∀ v, 0 ≤ fderiv ℝ (fderiv ℝ B) x v v)
    (hdiff : |A x - B x| < δ)
    (hpos : (∀ v ≠ 0, 0 < fderiv ℝ (fderiv ℝ A) x v v) ∨
            (∀ v ≠ 0, 0 < fderiv ℝ (fderiv ℝ B) x v v)) :
    ∀ v ≠ 0, 0 < fderiv ℝ (fderiv ℝ (fun y ↦ regMax δ (A y, B y))) x v v := by
  have hδ : 0 < δ := (abs_nonneg _).trans_lt hdiff
  have hlt : |deriv (regAbs δ) (A x - B x)| < 1 := abs_deriv_regAbs_lt_one hdiff
  have hlam_pos : 0 < (1 + deriv (regAbs δ) (A x - B x)) / 2 := by
    linarith [(abs_lt.mp hlt).1]
  have h1lam_pos : 0 < (1 - deriv (regAbs δ) (A x - B x)) / 2 := by
    linarith [(abs_lt.mp hlt).2]
  intro v hv
  rw [fderiv_fderiv_regMax_comp hδ hA hB v v, deriv_deriv_regAbs hδ]
  have hthird : 0 ≤ (1 / 2) * (2 * mollifier δ (A x - B x)) *
      (fderiv ℝ A x v - fderiv ℝ B x v) * (fderiv ℝ A x v - fderiv ℝ B x v) := by
    have hsq : 0 ≤ (fderiv ℝ A x v - fderiv ℝ B x v) * (fderiv ℝ A x v - fderiv ℝ B x v) :=
      mul_self_nonneg _
    have hm : 0 ≤ (1 / 2 : ℝ) * (2 * mollifier δ (A x - B x)) := by
      linarith [mollifier_nonneg δ (A x - B x)]
    linarith [mul_nonneg hm hsq]
  rcases hpos with hA_pos | hB_pos
  · have h1 : 0 < ((1 + deriv (regAbs δ) (A x - B x)) / 2) * fderiv ℝ (fderiv ℝ A) x v v :=
      mul_pos hlam_pos (hA_pos v hv)
    have h2 : 0 ≤ ((1 - deriv (regAbs δ) (A x - B x)) / 2) * fderiv ℝ (fderiv ℝ B) x v v :=
      mul_nonneg h1lam_pos.le (hB_psd v)
    linarith
  · have h1 : 0 ≤ ((1 + deriv (regAbs δ) (A x - B x)) / 2) * fderiv ℝ (fderiv ℝ A) x v v :=
      mul_nonneg hlam_pos.le (hA_psd v)
    have h2 : 0 < ((1 - deriv (regAbs δ) (A x - B x)) / 2) * fderiv ℝ (fderiv ℝ B) x v v :=
      mul_pos h1lam_pos (hB_pos v hv)
    linarith

/-- Bundled existence of a smooth regularized maximum on `ℝ × ℝ` satisfying the approximation,
exactness, convexity-preservation, and strict-Hessian-positivity properties. -/
theorem lemma_regularized_max.{u, v} {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℝ × ℝ → ℝ, ContDiff ℝ ∞ M ∧
      (∀ a b : ℝ, max a b ≤ M (a, b) ∧ M (a, b) ≤ max a b + δ / 2) ∧
      (∀ a b : ℝ, δ ≤ |a - b| → M (a, b) = max a b) ∧
      (∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
        {U : Set E} {A B : E → ℝ},
        ConvexOn ℝ U A → ConvexOn ℝ U B →
        ConvexOn ℝ U (fun x ↦ M (A x, B x))) ∧
      (∀ {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
        {A B : E → ℝ} {x : E},
        ContDiffAt ℝ 2 A x → ContDiffAt ℝ 2 B x →
        (∀ w, 0 ≤ fderiv ℝ (fderiv ℝ A) x w w) →
        (∀ w, 0 ≤ fderiv ℝ (fderiv ℝ B) x w w) →
        |A x - B x| < δ →
        ((∀ w ≠ 0, 0 < fderiv ℝ (fderiv ℝ A) x w w) ∨
         (∀ w ≠ 0, 0 < fderiv ℝ (fderiv ℝ B) x w w)) →
        ∀ w ≠ 0, 0 < fderiv ℝ (fderiv ℝ (fun y ↦ M (A y, B y))) x w w) :=
  ⟨regMax δ, contDiff_regMax hδ,
    fun a b ↦ ⟨max_le_regMax hδ a b, regMax_le_max_add hδ a b⟩,
    fun _ _ h ↦ regMax_eq_max_of_le_abs_sub hδ h,
    fun hA hB ↦ convexOn_regMax_comp hδ hA hB,
    fun hA hB hA_psd hB_psd hdiff hpos ↦
      hessian_regMax_comp_posDef hA hB hA_psd hB_psd hdiff hpos⟩

/-! ### Convexity from positive semidefinite Hessian -/

/-- A `C²` function on an open convex subset of a real normed space whose second Fréchet
derivative is everywhere positive semidefinite is convex. -/
theorem convexOn_of_hessian_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) (hUconv : Convex ℝ U) {f : E → ℝ}
    (hf : ContDiffOn ℝ 2 f U)
    (hpsd : ∀ x ∈ U, ∀ v : E, 0 ≤ fderiv ℝ (fderiv ℝ f) x v v) :
    ConvexOn ℝ U f := by
  refine ⟨hUconv, fun x hx y hy a b ha hb hab ↦ ?_⟩
  let γ : ℝ → E := fun t ↦ x + t • (y - x)
  have hγ_smooth : ContDiff ℝ 2 γ :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U := fun t ht ↦ by
    have hpt : γ t = (1 - t) • x + t • y := by
      simp only [γ, sub_smul, smul_sub, one_smul]
      abel
    rw [hpt]
    exact hUconv hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (y - x) t := fun t ↦ by
    simpa [γ] using ((hasDerivAt_id t).smul_const (y - x)).const_add x
  have hγ_deriv_eq : deriv γ = fun _ ↦ y - x := funext fun t ↦ (hγ_deriv t).deriv
  have hγ_iter2 : ∀ t : ℝ, iteratedDeriv 2 γ t = 0 := fun t ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hγ_deriv_eq, deriv_const]
  have hg_c2 : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 (f ∘ γ) t := fun t ht ↦
    (hf.contDiffAt (hU.mem_nhds (hγ_mem t ht))).comp t hγ_smooth.contDiffAt
  have hg_conv : ConvexOn ℝ (Icc (0 : ℝ) 1) (f ∘ γ) := by
    refine convexOn_of_deriv2_nonneg' (convex_Icc 0 1) ?_ ?_ ?_
    · exact fun t ht ↦ ((hg_c2 t ht).differentiableAt (by norm_num)).differentiableWithinAt
    · intro t ht
      have hcd1 : ContDiffAt ℝ 1 (deriv (f ∘ γ)) t :=
        (hg_c2 t ht).derivWithin (m := 1) (by norm_num)
      exact (hcd1.differentiableAt one_ne_zero).differentiableWithinAt
    · intro t ht
      have hiter : (deriv^[2] (f ∘ γ)) t = iteratedDeriv 2 (f ∘ γ) t := by
        simp [iteratedDeriv_succ]
      rw [hiter, TauCeti.iteratedDeriv_two_comp (hf.contDiffAt (hU.mem_nhds (hγ_mem t ht)))
        hγ_smooth.contDiffAt, hγ_iter2 t, map_zero, add_zero, (hγ_deriv t).deriv]
      exact hpsd (γ t) (hγ_mem t ht) (y - x)
  have hle := hg_conv.2 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ ha hb hab
  have hpt : a • x + b • y = γ b := by
    have ha_eq : a = 1 - b := by linarith
    simp only [γ, ha_eq, sub_smul, smul_sub, one_smul]
    abel
  have h0 : γ 0 = x := by simp [γ]
  have h1 : γ 1 = y := by simp [γ]
  simpa [Function.comp_apply, smul_eq_mul, hpt, h0, h1] using hle

end Papers.arxiv_2609_27898
