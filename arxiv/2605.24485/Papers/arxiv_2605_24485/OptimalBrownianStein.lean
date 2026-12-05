/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qin Li, Sixu Li, Eitan Tadmor, Emmanuel
   Trélat, "Optimal drift optimizer for non-convex optimization", arXiv:2605.24485,
   https://arxiv.org/abs/2605.24485v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2605_24485.OptimalDiffusion

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.PDE.HeatKernel.Bounds
import TauCeti.Analysis.PDE.HeatKernel.Derivatives
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Gaussian Stein Identities and Heat-Semigroup Bounds for `h_λ`

Elementary complex/real Taylor bounds, coordinate-wise first- and second-order Gaussian Stein
identities on `Measure.pi (gaussianReal 0 h)`, the exact Gaussian heat-semigroup representation
for `hLambdaClosed`, and uniform spatial derivative and Fisher-information bounds for `h_λ`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

Inside `namespace Papers.arxiv_2605_24485`:
* `norm_cexp_I_mul_sub_one_le`, `norm_cexp_I_mul_sub_linear_le`, `norm_cexp_I_mul_sub_quad_le`,
  `abs_exp_mul_one_sub_sub_one_le`: elementary Taylor remainder estimates.
* `integrable_abs_pow_mul_gaussianPDFReal`, `integral_abs_pow_three_gaussianReal`: Gaussian
  absolute moment integrability and scaling.
* `integral_coord_mul_gaussianPi_eq`, `integral_coord_mul_coord_mul_gaussianPi_eq`: first- and
  second-order coordinate-wise Gaussian Stein identities.
* `integral_hLambdaClosed_gaussianPi`, `contDiff_hLambda_space`, `exists_uniform_hLambda_bounds`:
  exact Gaussian heat-semigroup identity and uniform derivative/Fisher bounds for `h_λ`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_24485

open Filter InnerProductSpace MeasureTheory Metric ProbabilityTheory Real Set Topology
open scoped Convolution ENNReal InnerProductSpace NNReal Pointwise ProbabilityTheory
  RealInnerProductSpace

/-! ### 1. Elementary Taylor Bounds, Gaussian Stein Lemma, and Semigroup Identities -/

section SteinAndSemigroup

variable {d : ℕ}

/-- First-order Taylor remainder bound `‖e^{iθ} - 1‖ ≤ |θ|`. -/
theorem norm_cexp_I_mul_sub_one_le (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ≤ |θ| := by
  let g : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * ((t * θ : ℝ) : ℂ))
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt g (Complex.I * (θ : ℂ) * g t) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ Complex.I * ((s * θ : ℝ) : ℂ)) (Complex.I * (θ : ℂ)) t := by
      simpa [mul_comm] using
        (((hasDerivAt_id t).mul_const θ).ofReal_comp).const_mul Complex.I
    simpa [g, mul_comm] using h1.cexp
  have hcont : Continuous fun t : ℝ ↦ Complex.I * (θ : ℂ) * g t :=
    continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const))))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 1)
  have hdiff : Complex.exp (Complex.I * (θ : ℂ)) - 1 =
      ∫ t in (0 : ℝ)..1, Complex.I * (θ : ℂ) * g t := by
    simpa [g] using hftc.symm
  rw [hdiff]
  have hle : ‖∫ t in (0 : ℝ)..1, Complex.I * (θ : ℂ) * g t‖ ≤
      ∫ t in (0 : ℝ)..1, ‖Complex.I * (θ : ℂ) * g t‖ :=
    intervalIntegral.norm_integral_le_integral_norm zero_le_one
  refine hle.trans ?_
  have hnorm : ∀ t : ℝ, ‖Complex.I * (θ : ℂ) * g t‖ = |θ| := fun t ↦ by
    have hexp : ‖g t‖ = 1 := by
      dsimp only [g]
      rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
    simp [hexp]
  simp_rw [hnorm]
  simp [intervalIntegral.integral_const]

/-- Second-order Taylor remainder bound `‖e^{iθ} - (1 + iθ)‖ ≤ θ² / 2`. -/
theorem norm_cexp_I_mul_sub_linear_le (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - (1 + Complex.I * (θ : ℂ))‖ ≤ θ ^ 2 / 2 := by
  let g : ℝ → ℂ := fun t ↦
    Complex.exp (Complex.I * ((t * θ : ℝ) : ℂ)) - (1 + Complex.I * ((t * θ : ℝ) : ℂ))
  let g' : ℝ → ℂ := fun t ↦
    Complex.I * (θ : ℂ) * (Complex.exp (Complex.I * ((t * θ : ℝ) : ℂ)) - 1)
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t _ ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * ((s * θ : ℝ) : ℂ)) (Complex.I * (θ : ℂ)) t := by
      simpa [mul_comm] using
        (((hasDerivAt_id t).mul_const θ).ofReal_comp).const_mul Complex.I
    have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * ((s * θ : ℝ) : ℂ)))
        (Complex.exp (Complex.I * ((t * θ : ℝ) : ℂ)) * (Complex.I * (θ : ℂ))) t := hlin.cexp
    have hsub := hexp.sub (hlin.const_add 1)
    convert hsub using 1
    dsimp only [g']; ring
  have hcont : Continuous g' :=
    continuous_const.mul ((Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_id.mul continuous_const)))).sub continuous_const)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 1)
  have hdiff : Complex.exp (Complex.I * (θ : ℂ)) - (1 + Complex.I * (θ : ℂ)) =
      ∫ t in (0 : ℝ)..1, g' t := by
    simpa [g] using hftc.symm
  rw [hdiff]
  calc ‖∫ t in (0 : ℝ)..1, g' t‖
      ≤ ∫ t in (0 : ℝ)..1, ‖g' t‖ := intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ t in (0 : ℝ)..1, θ ^ 2 * t := by
        refine intervalIntegral.integral_mono_on zero_le_one (hcont.norm.intervalIntegrable 0 1)
          ((continuous_const.mul continuous_id).intervalIntegrable 0 1) fun t ht ↦ ?_
        dsimp only [g']
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        calc |θ| * ‖Complex.exp (Complex.I * ((t * θ : ℝ) : ℂ)) - 1‖
            ≤ |θ| * |t * θ| :=
              mul_le_mul_of_nonneg_left (norm_cexp_I_mul_sub_one_le _) (abs_nonneg _)
          _ = θ ^ 2 * t := by
              rw [abs_mul, abs_of_nonneg ht.1]
              calc |θ| * (t * |θ|) = |θ| ^ 2 * t := by ring
                _ = θ ^ 2 * t := by rw [sq_abs]
    _ = θ ^ 2 / 2 := by
        rw [intervalIntegral.integral_const_mul, integral_id]
        ring

/-- Third-order Taylor remainder bound `‖e^{iθ} - (1 + iθ - θ² / 2)‖ ≤ |θ|³ / 6`. -/
theorem norm_cexp_I_mul_sub_quad_le (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - (1 + Complex.I * (θ : ℂ) - (θ : ℂ) ^ 2 / 2)‖ ≤
      |θ| ^ 3 / 6 := by
  let g : ℝ → ℂ := fun t ↦
    Complex.exp (Complex.I * ((t * θ : ℝ) : ℂ)) -
      (1 + Complex.I * ((t * θ : ℝ) : ℂ) - (((t * θ : ℝ) : ℂ) ^ 2 / 2))
  let g' : ℝ → ℂ := fun t ↦
    Complex.I * (θ : ℂ) *
      (Complex.exp (Complex.I * ((t * θ : ℝ) : ℂ)) - (1 + Complex.I * ((t * θ : ℝ) : ℂ)))
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t _ ↦ by
    have hof : HasDerivAt (fun s : ℝ ↦ ((s * θ : ℝ) : ℂ)) (θ : ℂ) t := by
      simpa using ((hasDerivAt_id t).mul_const θ).ofReal_comp
    have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * ((s * θ : ℝ) : ℂ)) (Complex.I * (θ : ℂ)) t :=
      hof.const_mul Complex.I
    have hsq : HasDerivAt (fun s : ℝ ↦ (((s * θ : ℝ) : ℂ) ^ 2 / 2))
        (((t * θ : ℝ) : ℂ) * (θ : ℂ)) t := by
      have h1 := (hof.pow 2).div_const (2 : ℂ)
      convert h1 using 1; ring
    have hsub := hlin.cexp.sub ((hlin.const_add 1).sub hsq)
    convert hsub using 1
    dsimp only [g']
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination -(((t * θ : ℝ) : ℂ) * (θ : ℂ)) * hI2
  have hcont : Continuous g' :=
    continuous_const.mul ((Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_id.mul continuous_const)))).sub
      (continuous_const.add (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)))))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 1)
  have hdiff : Complex.exp (Complex.I * (θ : ℂ)) -
      (1 + Complex.I * (θ : ℂ) - (θ : ℂ) ^ 2 / 2) = ∫ t in (0 : ℝ)..1, g' t := by
    simpa [g] using hftc.symm
  rw [hdiff]
  calc ‖∫ t in (0 : ℝ)..1, g' t‖
      ≤ ∫ t in (0 : ℝ)..1, ‖g' t‖ := intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ t in (0 : ℝ)..1, (|θ| ^ 3 / 2) * t ^ 2 := by
        refine intervalIntegral.integral_mono_on zero_le_one (hcont.norm.intervalIntegrable 0 1)
          ((continuous_const.mul (continuous_id.pow 2)).intervalIntegrable 0 1) fun t _ ↦ ?_
        dsimp only [g']
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        calc |θ| * ‖Complex.exp (Complex.I * ((t * θ : ℝ) : ℂ)) -
                (1 + Complex.I * ((t * θ : ℝ) : ℂ))‖
            ≤ |θ| * ((t * θ) ^ 2 / 2) :=
              mul_le_mul_of_nonneg_left (norm_cexp_I_mul_sub_linear_le _) (abs_nonneg _)
          _ = (|θ| ^ 3 / 2) * t ^ 2 := by
              rw [mul_pow, ← sq_abs θ]; ring
    _ = |θ| ^ 3 / 6 := by
        rw [intervalIntegral.integral_const_mul, integral_pow]
        norm_num; ring

/-- Elementary exponential estimate `|e^c (1 - c) - 1| ≤ 2 c² e^c` for `c ≥ 0`. -/
theorem abs_exp_mul_one_sub_sub_one_le {c : ℝ} (hc : 0 ≤ c) :
    |Real.exp c * (1 - c) - 1| ≤ 2 * c ^ 2 * Real.exp c := by
  have h1 : Real.exp c - 1 ≤ c * Real.exp c := by
    have hftc : Real.exp c - 1 = ∫ t in (0 : ℝ)..c, Real.exp t := by
      simp [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ Real.hasDerivAt_exp t) (Real.continuous_exp.intervalIntegrable 0 c)]
    rw [hftc]
    calc ∫ t in (0 : ℝ)..c, Real.exp t
        ≤ ∫ _ in (0 : ℝ)..c, Real.exp c :=
          intervalIntegral.integral_mono_on hc (Real.continuous_exp.intervalIntegrable 0 c)
            intervalIntegrable_const fun t ht ↦ Real.exp_le_exp.2 ht.2
      _ = c * Real.exp c := by simp [intervalIntegral.integral_const]
  have h2 : 0 ≤ Real.exp c - 1 := sub_nonneg.2 (Real.one_le_exp hc)
  have h3 : Real.exp c - (1 + c) ≤ c ^ 2 * Real.exp c := by
    have hftc : Real.exp c - (1 + c) = ∫ t in (0 : ℝ)..c, (Real.exp t - 1) := by
      have hd : ∀ t ∈ uIcc (0 : ℝ) c, HasDerivAt (fun s ↦ Real.exp s - (1 +
        s)) (Real.exp t - 1) t :=
        fun t _ ↦ (Real.hasDerivAt_exp t).sub ((hasDerivAt_id t).const_add 1)
      simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((Real.continuous_exp.sub continuous_const).intervalIntegrable 0 c)).symm
    rw [hftc]
    calc ∫ t in (0 : ℝ)..c, (Real.exp t - 1)
        ≤ ∫ _ in (0 : ℝ)..c, c * Real.exp c :=
          intervalIntegral.integral_mono_on hc
            ((Real.continuous_exp.sub continuous_const).intervalIntegrable 0 c)
            intervalIntegrable_const fun t ht ↦ by
              have hle : Real.exp t - 1 ≤ Real.exp c - 1 := by linarith [Real.exp_le_exp.2 ht.2]
              exact hle.trans h1
      _ = c ^ 2 * Real.exp c := by simp [intervalIntegral.integral_const]; ring
  have h4 : 0 ≤ Real.exp c - (1 + c) := by linarith [Real.add_one_le_exp c]
  have hid : Real.exp c * (1 - c) - 1 = (Real.exp c - (1 + c)) - c * (Real.exp c - 1) := by ring
  rw [hid, abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left h1 hc]

/-- Integrability of `|x|^k` against the centered 1D Gaussian density of variance `h > 0`. -/
theorem integrable_abs_pow_mul_gaussianPDFReal {h : ℝ≥0} (hh : 0 < (h : ℝ)) (k : ℕ) :
    Integrable (fun x : ℝ ↦ |x| ^ k * gaussianPDFReal 0 h x) := by
  have hb : 0 < (2 * (h : ℝ))⁻¹ := inv_pos.2 (by positivity)
  have hk_gt : (-1 : ℝ) < (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hpos : IntegrableOn (fun x : ℝ ↦ |x| ^ k * Real.exp (-(2 * (h : ℝ))⁻¹ * x ^ 2)) (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_sq hb hk_gt).congr_fun
      (fun x hx ↦ by dsimp only; rw [abs_of_pos hx, Real.rpow_natCast]) measurableSet_Ioi
  have hneg : IntegrableOn (fun x : ℝ ↦ |x| ^ k * Real.exp (-(2 * (h : ℝ))⁻¹ * x ^ 2)) (Iio 0) := by
    have hcomp := hpos.comp_neg
    have hpre : -Ioi (0 : ℝ) = Iio (0 : ℝ) := by ext x; simp
    rw [hpre] at hcomp
    refine hcomp.congr_fun (fun x _ ↦ ?_) measurableSet_Iio
    simp [abs_neg]
  have hzero : IntegrableOn (fun x : ℝ ↦ |x| ^ k * Real.exp (-(2 * (h : ℝ))⁻¹ * x ^ 2)) {0} :=
    integrableOn_singleton (hx := by simp)
  have hint : Integrable (fun x : ℝ ↦ |x| ^ k * Real.exp (-(2 * (h : ℝ))⁻¹ * x ^ 2)) := by
    have huniv : Iio (0 : ℝ) ∪ {0} ∪ Ioi (0 : ℝ) = univ := by
      ext x; simp only [mem_union, mem_Iio, mem_singleton_iff, mem_Ioi, mem_univ, iff_true]
      rcases lt_trichotomy x 0 with h1 | h2 | h3
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr h2)
      · exact Or.inr h3
    rw [← integrableOn_univ, ← huniv]
    exact (hneg.union hzero).union hpos
  have hEq : (fun x : ℝ ↦ |x| ^ k * gaussianPDFReal 0 h x) =
      fun x : ℝ ↦ (√(2 * π * (h : ℝ)))⁻¹ * (|x| ^ k * Real.exp (-(2 * (h : ℝ))⁻¹ * x ^ 2)) :=
    funext fun x ↦ by
      rw [gaussianPDFReal_def]
      dsimp only
      rw [sub_zero, show -x ^ 2 / (2 * (h : ℝ)) = -(2 * (h : ℝ))⁻¹ * x ^ 2 by ring]
      ring
  rw [hEq]
  exact hint.const_mul _

/-- Scaling of the third absolute moment of `gaussianReal 0 h`. -/
theorem integral_abs_pow_three_gaussianReal {h : ℝ≥0} (_hh : 0 < (h : ℝ)) :
    ∫ x : ℝ, |x| ^ 3 ∂gaussianReal 0 h =
      (h : ℝ) ^ (3 / 2 : ℝ) * ∫ z : ℝ, |z| ^ 3 ∂gaussianReal 0 1 := by
  have hmap : (gaussianReal 0 1).map (fun z : ℝ ↦ √(h : ℝ) * z) = gaussianReal 0 h := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1; ext; exact Real.sq_sqrt h.coe_nonneg
  rw [← hmap, integral_map (f := fun x : ℝ ↦ |x| ^ 3)
    (measurable_const_mul (√(h : ℝ))).aemeasurable
    (continuous_abs.pow 3).aestronglyMeasurable]
  have hpow : (√(h : ℝ)) ^ 3 = (h : ℝ) ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h.coe_nonneg]
    norm_num
  simp_rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, hpow]
  exact integral_const_mul _ _

/-- 1D Gaussian Stein identity for `C¹` functions with at most linear growth. -/
private lemma integral_mul_gaussianReal_eq {h : ℝ≥0} (hh : 0 < (h : ℝ))
    {φ : ℝ → ℝ} (hφ_cd : ContDiff ℝ 1 φ) {M : ℝ}
    (hφ0 : ∀ x, |φ x| ≤ M * (1 + |x|)) (hφ1 : ∀ x, |deriv φ x| ≤ M * (1 + |x|)) :
    ∫ x, x * φ x ∂gaussianReal 0 h = (h : ℝ) * ∫ x, deriv φ x ∂gaussianReal 0 h := by
  have hh_ne : h ≠ 0 := fun h0 ↦ by simp [h0] at hh
  have hM_nn : 0 ≤ M := by
    have h0 := hφ0 0
    rw [abs_zero, add_zero, mul_one] at h0
    exact (abs_nonneg (φ 0)).trans h0
  have hpdf_eq : ∀ x : ℝ, gaussianPDFReal 0 h x =
      (√(2 * π * (h : ℝ)))⁻¹ * Real.exp (-x ^ 2 / (2 * (h : ℝ))) := fun x ↦ by
    rw [gaussianPDFReal_def]; simp
  have hpdf_cont : Continuous (gaussianPDFReal 0 h) := by
    have hfun : gaussianPDFReal 0 h = fun t : ℝ ↦
        (√(2 * π * (h : ℝ)))⁻¹ * Real.exp (-t ^ 2 / (2 * (h : ℝ))) := funext hpdf_eq
    rw [hfun]
    exact continuous_const.mul (Real.continuous_exp.comp
      (((continuous_id.pow 2).neg).div_const _))
  have hpdf_deriv : ∀ x : ℝ, HasDerivAt (gaussianPDFReal 0 h)
      (-(x / (h : ℝ)) * gaussianPDFReal 0 h x) x := fun x ↦ by
    have hfun : gaussianPDFReal 0 h = fun t : ℝ ↦
        (√(2 * π * (h : ℝ)))⁻¹ * Real.exp (-t ^ 2 / (2 * (h : ℝ))) := funext hpdf_eq
    rw [hfun]
    have harg : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / (2 * (h : ℝ))) (-(x / (h : ℝ))) x := by
      have := (((hasDerivAt_pow 2 x).neg).div_const (2 * (h : ℝ)))
      convert this using 1; field_simp [hh.ne']; ring
    convert (harg.exp).const_mul (√(2 * π * (h : ℝ)))⁻¹ using 1
    dsimp only; ring
  let G : ℝ → ℝ := fun x ↦ gaussianPDFReal 0 h x * φ x
  let G' : ℝ → ℝ := fun x ↦
    -(x / (h : ℝ)) * gaussianPDFReal 0 h x * φ x + gaussianPDFReal 0 h x * deriv φ x
  have hG_deriv : ∀ x : ℝ, HasDerivAt G (G' x) x := fun x ↦ by
    have := (hpdf_deriv x).mul (hφ_cd.differentiable one_ne_zero x).hasDerivAt
    convert this using 1
  have hint_x : Integrable (fun x : ℝ ↦ gaussianPDFReal 0 h x * (x * φ x)) := by
    have hdom : Integrable (fun x : ℝ ↦ M * (|x| ^ 1 * gaussianPDFReal 0 h x +
        |x| ^ 2 * gaussianPDFReal 0 h x)) :=
      ((integrable_abs_pow_mul_gaussianPDFReal hh 1).add
        (integrable_abs_pow_mul_gaussianPDFReal hh 2)).const_mul M
    refine hdom.mono'
      ((hpdf_cont.mul (continuous_id.mul hφ_cd.continuous)).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 h x)]
    have := mul_le_mul_of_nonneg_left (hφ0 x)
      (mul_nonneg (gaussianPDFReal_nonneg 0 h x) (abs_nonneg x))
    have hpow1 : |x| ^ 1 = |x| := pow_one _
    have hpow2 : |x| ^ 2 = |x| * |x| := sq _
    rw [hpow1, hpow2]; nlinarith
  have hint_d : Integrable (fun x : ℝ ↦ gaussianPDFReal 0 h x * deriv φ x) := by
    have hdom : Integrable (fun x : ℝ ↦ M * (|x| ^ 0 * gaussianPDFReal 0 h x +
        |x| ^ 1 * gaussianPDFReal 0 h x)) :=
      ((integrable_abs_pow_mul_gaussianPDFReal hh 0).add
        (integrable_abs_pow_mul_gaussianPDFReal hh 1)).const_mul M
    have hcont_d : Continuous (deriv φ) := hφ_cd.continuous_deriv le_rfl
    refine hdom.mono' ((hpdf_cont.mul hcont_d).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 h x)]
    have := mul_le_mul_of_nonneg_left (hφ1 x) (gaussianPDFReal_nonneg 0 h x)
    simp only [pow_zero, one_mul, pow_one]; linarith
  have hG'_eq : G' = fun x ↦
      -(1 / (h : ℝ)) * (gaussianPDFReal 0 h x * (x * φ x)) +
        gaussianPDFReal 0 h x * deriv φ x := funext fun x ↦ by
    dsimp only [G']; field_simp [hh.ne']
  have hint_G' : Integrable G' := by
    rw [hG'_eq]; exact (hint_x.const_mul _).add hint_d
  have hdecay : Tendsto (fun x : ℝ ↦ (1 + |x|) * Real.exp (-(2 * (h : ℝ))⁻¹ * x ^ 2))
      atTop (𝓝 0) := by
    have ha : 0 < (2 * (h : ℝ))⁻¹ := inv_pos.2 (by positivity)
    have h1 : Tendsto (fun x : ℝ ↦ (1 + x) * Real.exp (-(2 * (h : ℝ))⁻¹ * x)) atTop (𝓝 0) := by
      have ht1 : Tendsto (fun x : ℝ ↦ Real.exp (-(2 * (h : ℝ))⁻¹ * x)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 ha))
      have ht2 : Tendsto (fun x : ℝ ↦ x * Real.exp (-(2 * (h : ℝ))⁻¹ * x)) atTop (𝓝 0) := by
        have hlin := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
        have hcomp := hlin.comp (tendsto_id.const_mul_atTop ha)
        have hsc := hcomp.const_mul (2 * (h : ℝ))
        simp only [mul_zero] at hsc
        refine hsc.congr fun x ↦ ?_
        dsimp only [Function.comp_apply, id_eq]
        rw [pow_one, ← mul_assoc (2 * (h : ℝ)), ← mul_assoc (2 * (h : ℝ)),
          mul_inv_cancel₀ (by positivity : (2 * (h : ℝ)) ≠ 0), one_mul]
        congr 2; ring
      simpa [add_mul] using ht1.add ht2
    refine squeeze_zero_norm' (a := fun x : ℝ ↦ (1 + x) * Real.exp (-(2 * (h : ℝ))⁻¹ * x))
      (Eventually.mono (eventually_ge_atTop (1 : ℝ)) fun x hx ↦ ?_) h1
    rw [Real.norm_of_nonneg (by positivity), abs_of_nonneg (by linarith)]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by linarith)
    have hx2 : x ≤ x ^ 2 := by nlinarith
    nlinarith
  have hdecay_c : Tendsto (fun x : ℝ ↦
      (M * (√(2 * π * (h : ℝ)))⁻¹) * ((1 + |x|) * Real.exp (-(2 * (h : ℝ))⁻¹ * x ^ 2)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using hdecay.const_mul (M * (√(2 * π * (h : ℝ)))⁻¹)
  have htend_atTop : Tendsto G atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun x ↦ ?_) hdecay_c
    rw [Real.norm_eq_abs]
    dsimp only [G]
    rw [abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 h x), hpdf_eq x,
      show -x ^ 2 / (2 * (h : ℝ)) = -(2 * (h : ℝ))⁻¹ * x ^ 2 by ring]
    have h1 := mul_le_mul_of_nonneg_left (hφ0 x)
      (mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg (2 * π * (h : ℝ))))
        (Real.exp_pos (-(2 * (h : ℝ))⁻¹ * x ^ 2)).le)
    linarith
  have htend_atBot : Tendsto G atBot (𝓝 0) := by
    have hcomp : Tendsto (fun x : ℝ ↦ G (-x)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun x ↦ ?_) hdecay_c
      rw [Real.norm_eq_abs]
      dsimp only [G]
      rw [abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 h (-x)), hpdf_eq (-x),
        neg_sq, show -x ^ 2 / (2 * (h : ℝ)) = -(2 * (h : ℝ))⁻¹ * x ^ 2 by ring]
      have h1 := mul_le_mul_of_nonneg_left (hφ0 (-x))
        (mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg (2 * π * (h : ℝ))))
          (Real.exp_pos (-(2 * (h : ℝ))⁻¹ * x ^ 2)).le)
      rw [abs_neg] at h1
      linarith
    simpa [Function.comp_def] using hcomp.comp tendsto_neg_atBot_atTop
  have hzero := integral_of_hasDerivAt_of_tendsto hG_deriv hint_G' htend_atBot htend_atTop
  rw [sub_self, hG'_eq, integral_add (hint_x.const_mul _) hint_d, integral_const_mul] at hzero
  have hlhs : ∫ x, x * φ x ∂gaussianReal 0 h = ∫ x, gaussianPDFReal 0 h x * (x * φ x) := by
    rw [gaussianReal_of_var_ne_zero 0 hh_ne,
      integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF 0 h)
        (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 h x)]
  have hrhs : ∫ x, deriv φ x ∂gaussianReal 0 h = ∫ x, gaussianPDFReal 0 h x * deriv φ x := by
    rw [gaussianReal_of_var_ne_zero 0 hh_ne,
      integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF 0 h)
        (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 h x)]
  rw [hlhs, hrhs]
  have hdiv : (1 / (h : ℝ)) * ∫ x, gaussianPDFReal 0 h x * (x * φ x) =
      ∫ x, gaussianPDFReal 0 h x * deriv φ x := by linarith
  have := congrArg ((h : ℝ) * ·) hdiv
  rwa [← mul_assoc, mul_one_div_cancel hh.ne', one_mul] at this

private lemma norm_pi_single_one (k : Fin d) :
    ‖(Pi.single k (1 : ℝ) : Fin d → ℝ)‖ = 1 :=
  le_antisymm
    ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun l ↦ by
      by_cases h : l = k
      · subst h; simp
      · simp [Pi.single_eq_of_ne h])
    (by simpa using norm_le_pi_norm (Pi.single k (1 : ℝ) : Fin d → ℝ) k)

/-- Coordinate-wise first-order Gaussian Stein identity on `Measure.pi (gaussianReal 0 h)`. -/
theorem integral_coord_mul_gaussianPi_eq {h : ℝ≥0} (hh : 0 < (h : ℝ))
    {G : (Fin d → ℝ) → ℝ} (hG_cd : ContDiff ℝ 1 G) {M : ℝ}
    (hG0 : ∀ w, |G w| ≤ M) (hG1 : ∀ w, ‖fderiv ℝ G w‖ ≤ M) (i : Fin d) :
    ∫ w : Fin d → ℝ, w i * G w ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 h) =
      (h : ℝ) * ∫ w : Fin d → ℝ, fderiv ℝ G w (Pi.single i 1)
        ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 h) := by
  cases d with
  | zero => exact i.elim0
  | succ n =>
    set μ := Measure.pi fun _ : Fin (n + 1) ↦ gaussianReal 0 h
    set μ' := Measure.pi fun _ : Fin n ↦ gaussianReal 0 h
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ gaussianReal 0 h) i
    have hcont_ins : Continuous (fun p : ℝ × (Fin n → ℝ) ↦
        (i.insertNth (α := fun _ ↦ ℝ) p.1 p.2 : Fin (n + 1) → ℝ)) :=
      continuous_pi fun j ↦ by
        by_cases hj : j = i
        · subst hj; simpa using continuous_fst
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
          simpa [Fin.insertNth_apply_succAbove, Function.comp_def] using
            (continuous_apply k).comp continuous_snd
    have hM_nn : 0 ≤ M := (abs_nonneg (G 0)).trans (hG0 0)
    have hintL : Integrable (fun p : ℝ × (Fin n → ℝ) ↦
        p.1 * G (i.insertNth p.1 p.2)) ((gaussianReal 0 h).prod μ') := by
      have hcont : Continuous fun p : ℝ × (Fin n → ℝ) ↦ p.1 * G (i.insertNth p.1 p.2) :=
        continuous_fst.mul (hG_cd.continuous.comp hcont_ins)
      have h1d : Integrable (fun x : ℝ ↦ M * |x|) (gaussianReal 0 h) := by
        have hh_ne : h ≠ 0 := fun h0 ↦ by simp [h0] at hh
        rw [gaussianReal_of_var_ne_zero 0 hh_ne, integrable_withDensity_iff
          (measurable_gaussianPDF 0 h) (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)]
        refine ((integrable_abs_pow_mul_gaussianPDFReal hh 1).const_mul M).congr
          (ae_of_all _ fun x ↦ ?_)
        simp [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 h x), pow_one]; ring
      refine (h1d.comp_fst (ν := μ')).mono' hcont.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      calc |p.1| * |G (i.insertNth p.1 p.2)| ≤ |p.1| * M :=
            mul_le_mul_of_nonneg_left (hG0 _) (abs_nonneg _)
        _ = M * |p.1| := mul_comm _ _
    have hintR : Integrable (fun p : ℝ × (Fin n → ℝ) ↦
        fderiv ℝ G (i.insertNth p.1 p.2) (Pi.single i 1)) ((gaussianReal 0 h).prod μ') := by
      have hcont : Continuous fun p : ℝ × (Fin n → ℝ) ↦
          fderiv ℝ G (i.insertNth p.1 p.2) (Pi.single i 1) :=
        ((hG_cd.fderiv_right (m := 0) le_rfl).continuous.comp hcont_ins).clm_apply continuous_const
      refine (integrable_const M).mono' hcont.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
      calc ‖fderiv ℝ G (i.insertNth p.1 p.2) (Pi.single i 1)‖
          ≤ ‖fderiv ℝ G (i.insertNth p.1 p.2)‖ * ‖(Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ)‖ :=
            (fderiv ℝ G _).le_opNorm _
        _ ≤ M * 1 := by
            rw [norm_pi_single_one]; exact mul_le_mul_of_nonneg_right (hG1 _) zero_le_one
        _ = M := mul_one _
    have hL : ∫ w, w i * G w ∂μ =
        ∫ w', (∫ x, x * G (i.insertNth x w') ∂gaussianReal 0 h) ∂μ' := by
      rw [← hmp.symm.integral_comp' (g := fun w ↦ w i * G w)]
      change ∫ p : ℝ × (Fin n → ℝ),
          (i.insertNth (α := fun _ ↦ ℝ) p.1 p.2) i * G (i.insertNth p.1 p.2)
          ∂((gaussianReal 0 h).prod μ') = _
      simp_rw [Fin.insertNth_apply_same]
      exact integral_prod_symm _ hintL
    have hR : ∫ w, fderiv ℝ G w (Pi.single i 1) ∂μ =
        ∫ w', (∫ x, fderiv ℝ G (i.insertNth x w') (Pi.single i 1) ∂gaussianReal 0 h) ∂μ' := by
      rw [← hmp.symm.integral_comp' (g := fun w ↦ fderiv ℝ G w (Pi.single i 1))]
      exact integral_prod_symm _ hintR
    rw [hL, hR, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun w' ↦ ?_)
    have hins : ∀ x : ℝ, (i.insertNth (α := fun _ ↦ ℝ) x w' : Fin (n + 1) → ℝ) =
        i.insertNth 0 w' + x • Pi.single i 1 := fun x ↦ by
      ext j; by_cases hj : j = i
      · subst hj; simp
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
        simp [Fin.insertNth_apply_succAbove]
    have hins_fun : (fun x : ℝ ↦ (i.insertNth (α := fun _ ↦ ℝ) x w' : Fin (n + 1) → ℝ)) =
        fun x : ℝ ↦ i.insertNth 0 w' + x • Pi.single i 1 := funext hins
    have hφ_cd : ContDiff ℝ 1 (fun x : ℝ ↦ G (i.insertNth x w')) := by
      have hfun : (fun x : ℝ ↦ G (i.insertNth x w')) =
          fun x : ℝ ↦ G (i.insertNth 0 w' + x • Pi.single i 1) :=
        funext fun x ↦ congrArg G (hins x)
      rw [hfun]
      exact hG_cd.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
    have hderiv : ∀ x : ℝ, deriv (fun t : ℝ ↦ G (i.insertNth t w')) x =
        fderiv ℝ G (i.insertNth x w') (Pi.single i 1) := fun x ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ (i.insertNth (α := fun _ ↦ ℝ) t w' : Fin (n + 1) → ℝ))
          (Pi.single i 1) x := by
        rw [hins_fun]
        simpa using
          ((hasDerivAt_id x).smul_const (Pi.single i (1 : ℝ))).const_add
            (i.insertNth (α := fun _ ↦ ℝ) 0 w')
      exact ((hG_cd.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt x h1).deriv
    have h1d := integral_mul_gaussianReal_eq hh hφ_cd (M := M)
      (fun x ↦ (hG0 _).trans (by nlinarith [abs_nonneg x]))
      (fun x ↦ by
        rw [hderiv x]
        have hle : |fderiv ℝ G (i.insertNth x w') (Pi.single i 1)| ≤ M := by
          calc |fderiv ℝ G (i.insertNth x w') (Pi.single i 1)|
              ≤ ‖fderiv ℝ G (i.insertNth x w')‖ * ‖(Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ)‖ :=
                (fderiv ℝ G _).le_opNorm _
            _ ≤ M * 1 := by
                rw [norm_pi_single_one]; exact mul_le_mul_of_nonneg_right (hG1 _) zero_le_one
            _ = M := mul_one _
        nlinarith [abs_nonneg x])
    simpa [hderiv] using h1d

/-- Coordinate-wise second-order Gaussian Stein identity on `Measure.pi (gaussianReal 0 h)`. -/
theorem integral_coord_mul_coord_mul_gaussianPi_eq {h : ℝ≥0} (hh : 0 < (h : ℝ))
    {G : (Fin d → ℝ) → ℝ} (hG_cd : ContDiff ℝ 2 G) {M : ℝ}
    (hG0 : ∀ w, |G w| ≤ M) (hG1 : ∀ w, ‖fderiv ℝ G w‖ ≤ M)
    (hG2 : ∀ w, ‖fderiv ℝ (fderiv ℝ G) w‖ ≤ M) (i j : Fin d) :
    ∫ w : Fin d → ℝ, w i * w j * G w ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 h) =
      (if i = j then (h : ℝ) * ∫ w : Fin d → ℝ, G w ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 h)
        else 0) +
      (h : ℝ) ^ 2 * ∫ w : Fin d → ℝ,
        fderiv ℝ (fun u ↦ fderiv ℝ G u (Pi.single i 1)) w (Pi.single j 1)
        ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 h) := by
  have hM_nn : 0 ≤ M := (abs_nonneg (G 0)).trans (hG0 0)
  have hGi_cd : ContDiff ℝ 1 (fun u ↦ fderiv ℝ G u (Pi.single i 1)) :=
    (hG_cd.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hGi_fd : ∀ w, fderiv ℝ (fun u ↦ fderiv ℝ G u (Pi.single i 1)) w =
      (fderiv ℝ (fderiv ℝ G) w).flip (Pi.single i 1) := fun w ↦ by
    have hd := ((hG_cd.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
      w).hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single i (1 : ℝ)) w)
    rw [hd.fderiv]; ext v; simp
  have hGi0 : ∀ w, |fderiv ℝ G w (Pi.single i 1)| ≤ M := fun w ↦ by
    calc |fderiv ℝ G w (Pi.single i 1)|
        ≤ ‖fderiv ℝ G w‖ * ‖(Pi.single i (1 : ℝ) : Fin d → ℝ)‖ := (fderiv ℝ G w).le_opNorm _
      _ ≤ M * 1 := by
          rw [norm_pi_single_one]; exact mul_le_mul_of_nonneg_right (hG1 w) zero_le_one
      _ = M := mul_one _
  have hGi1 : ∀ w, ‖fderiv ℝ (fun u ↦ fderiv ℝ G u (Pi.single i 1)) w‖ ≤ M := fun w ↦ by
    rw [hGi_fd w]
    calc ‖(fderiv ℝ (fderiv ℝ G) w).flip (Pi.single i 1)‖
        ≤ ‖(fderiv ℝ (fderiv ℝ G) w).flip‖ * ‖(Pi.single i (1 : ℝ) : Fin d → ℝ)‖ :=
          (fderiv ℝ (fderiv ℝ G) w).flip.le_opNorm _
      _ = ‖fderiv ℝ (fderiv ℝ G) w‖ := by
          rw [ContinuousLinearMap.opNorm_flip, norm_pi_single_one, mul_one]
      _ ≤ M := hG2 w
  have hstep2 := integral_coord_mul_gaussianPi_eq hh hGi_cd hGi0 hGi1 j
  cases d with
  | zero => exact i.elim0
  | succ n =>
    set μ := Measure.pi fun _ : Fin (n + 1) ↦ gaussianReal 0 h
    set μ' := Measure.pi fun _ : Fin n ↦ gaussianReal 0 h
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ gaussianReal 0 h) i
    have hcont_ins : Continuous (fun p : ℝ × (Fin n → ℝ) ↦
        (i.insertNth (α := fun _ ↦ ℝ) p.1 p.2 : Fin (n + 1) → ℝ)) :=
      continuous_pi fun l ↦ by
        by_cases hl : l = i
        · subst hl; simpa using continuous_fst
        · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hl
          simpa [Fin.insertNth_apply_succAbove, Function.comp_def] using
            (continuous_apply m).comp continuous_snd
    have h1d_pow : ∀ k : ℕ, Integrable (fun x : ℝ ↦ |x| ^ k) (gaussianReal 0 h) := fun k ↦ by
      have hh_ne : h ≠ 0 := fun h0 ↦ by simp [h0] at hh
      rw [gaussianReal_of_var_ne_zero 0 hh_ne, integrable_withDensity_iff
        (measurable_gaussianPDF 0 h) (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)]
      refine (integrable_abs_pow_mul_gaussianPDFReal hh k).congr (ae_of_all _ fun x ↦ ?_)
      simp [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 h x)]
    have hins : ∀ (w' : Fin n → ℝ) (x : ℝ),
        (i.insertNth (α := fun _ ↦ ℝ) x w' : Fin (n + 1) → ℝ) =
          i.insertNth 0 w' + x • Pi.single i 1 := fun w' x ↦ by
      ext k; by_cases hk : k = i
      · subst hk; simp
      · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hk
        simp [Fin.insertNth_apply_succAbove]
    have hderiv_G : ∀ (w' : Fin n → ℝ) (x : ℝ),
        deriv (fun t : ℝ ↦ G (i.insertNth t w')) x =
          fderiv ℝ G (i.insertNth x w') (Pi.single i 1) := fun w' x ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ (i.insertNth (α := fun _ ↦ ℝ) t w' : Fin (n + 1) → ℝ))
          (Pi.single i 1) x := by
        have hins_fun : (fun t : ℝ ↦ (i.insertNth (α := fun _ ↦ ℝ) t w' : Fin (n + 1) → ℝ)) =
            fun t : ℝ ↦ i.insertNth 0 w' + t • Pi.single i 1 := funext (hins w')
        rw [hins_fun]
        simpa using
          ((hasDerivAt_id x).smul_const (Pi.single i (1 : ℝ))).const_add
            (i.insertNth (α := fun _ ↦ ℝ) 0 w')
      exact (((hG_cd.of_le (by norm_num)).differentiable one_ne_zero
        _).hasFDerivAt.comp_hasDerivAt x h1).deriv
    by_cases hij : i = j
    · subst hij
      simp only [ite_true]
      have hintL : Integrable (fun p : ℝ × (Fin n → ℝ) ↦
          p.1 * (p.1 * G (i.insertNth p.1 p.2))) ((gaussianReal 0 h).prod μ') := by
        have hcont : Continuous fun p : ℝ × (Fin n → ℝ) ↦
            p.1 * (p.1 * G (i.insertNth p.1 p.2)) :=
          continuous_fst.mul (continuous_fst.mul (hG_cd.continuous.comp hcont_ins))
        refine (((h1d_pow 2).const_mul M).comp_fst (ν := μ')).mono' hcont.aestronglyMeasurable
          (ae_of_all _ fun p ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, ← mul_assoc, ← sq]
        calc |p.1| ^ 2 * |G (i.insertNth p.1 p.2)| ≤ |p.1| ^ 2 * M :=
              mul_le_mul_of_nonneg_left (hG0 _) (sq_nonneg _)
          _ = M * |p.1| ^ 2 := mul_comm _ _
      have hintR1 : Integrable (fun p : ℝ × (Fin n → ℝ) ↦
          G (i.insertNth p.1 p.2)) ((gaussianReal 0 h).prod μ') :=
        (integrable_const M).mono' (hG_cd.continuous.comp hcont_ins).aestronglyMeasurable
          (ae_of_all _ fun p ↦ hG0 _)
      have hintR2 : Integrable (fun p : ℝ × (Fin n → ℝ) ↦
          p.1 * fderiv ℝ G (i.insertNth p.1 p.2) (Pi.single i 1)) ((gaussianReal 0 h).prod μ') := by
        have hcont : Continuous fun p : ℝ × (Fin n → ℝ) ↦
            p.1 * fderiv ℝ G (i.insertNth p.1 p.2) (Pi.single i 1) :=
          continuous_fst.mul (((hG_cd.fderiv_right (m := 0) (by norm_num)).continuous.comp
            hcont_ins).clm_apply continuous_const)
        refine (((h1d_pow 1).const_mul M).comp_fst (ν := μ')).mono' hcont.aestronglyMeasurable
          (ae_of_all _ fun p ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, pow_one]
        calc |p.1| * |fderiv ℝ G (i.insertNth p.1 p.2) (Pi.single i 1)| ≤ |p.1| * M :=
              mul_le_mul_of_nonneg_left (hGi0 _) (abs_nonneg _)
          _ = M * |p.1| := mul_comm _ _
      have hstep1 : ∫ w, w i * w i * G w ∂μ =
          (h : ℝ) * ∫ w, G w ∂μ + (h : ℝ) * ∫ w, w i * fderiv ℝ G w (Pi.single i 1) ∂μ := by
        have hL : ∫ w, w i * w i * G w ∂μ =
            ∫ w', (∫ x, x * (x * G (i.insertNth x w')) ∂gaussianReal 0 h) ∂μ' := by
          rw [← hmp.symm.integral_comp' (g := fun w ↦ w i * w i * G w)]
          change ∫ p : ℝ × (Fin n → ℝ),
              (i.insertNth (α := fun _ ↦ ℝ) p.1 p.2) i *
                (i.insertNth (α := fun _ ↦ ℝ) p.1 p.2) i * G (i.insertNth p.1 p.2)
              ∂((gaussianReal 0 h).prod μ') = _
          simp_rw [Fin.insertNth_apply_same, mul_assoc]
          exact integral_prod_symm _ hintL
        have hR : ∫ w, G w ∂μ + ∫ w, w i * fderiv ℝ G w (Pi.single i 1) ∂μ =
            ∫ w', (∫ x, (G (i.insertNth x w') +
              x * fderiv ℝ G (i.insertNth x w') (Pi.single i 1)) ∂gaussianReal 0 h) ∂μ' := by
          rw [← hmp.symm.integral_comp' (g := G),
            ← hmp.symm.integral_comp' (g := fun w ↦ w i * fderiv ℝ G w (Pi.single i 1))]
          change ∫ p : ℝ × (Fin n → ℝ), G (i.insertNth p.1 p.2) ∂((gaussianReal 0 h).prod μ') +
            ∫ p : ℝ × (Fin n → ℝ),
              (i.insertNth (α := fun _ ↦ ℝ) p.1 p.2) i *
                fderiv ℝ G (i.insertNth p.1 p.2) (Pi.single i 1)
              ∂((gaussianReal 0 h).prod μ') = _
          simp_rw [Fin.insertNth_apply_same]
          rw [← integral_add hintR1 hintR2]
          exact integral_prod_symm _ (hintR1.add hintR2)
        rw [hL, ← mul_add, hR, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun w' ↦ ?_)
        have hG_line : ContDiff ℝ 1 (fun x : ℝ ↦ G (i.insertNth x w')) := by
          have hfun : (fun x : ℝ ↦ G (i.insertNth x w')) =
              fun x : ℝ ↦ G (i.insertNth 0 w' + x • Pi.single i 1) :=
            funext fun x ↦ congrArg G (hins w' x)
          rw [hfun]
          exact (hG_cd.of_le (by norm_num)).comp
            (contDiff_const.add (contDiff_id.smul contDiff_const))
        have hφ_cd : ContDiff ℝ 1 (fun x : ℝ ↦ x * G (i.insertNth x w')) :=
          contDiff_id.mul hG_line
        have hφ_deriv : ∀ x : ℝ, deriv (fun t : ℝ ↦ t * G (i.insertNth t w')) x =
            G (i.insertNth x w') + x * fderiv ℝ G (i.insertNth x w') (Pi.single i 1) := fun x ↦ by
          have hd : HasDerivAt (fun t : ℝ ↦ t * G (i.insertNth t w'))
              (1 * G (i.insertNth x w') + x * deriv (fun t : ℝ ↦ G (i.insertNth t w')) x) x :=
            (hasDerivAt_id x).mul (hG_line.differentiable one_ne_zero x).hasDerivAt
          rw [hd.deriv, one_mul, hderiv_G w' x]
        have h1d := integral_mul_gaussianReal_eq hh hφ_cd (M := M)
          (fun x ↦ by
            rw [abs_mul]
            have := mul_le_mul_of_nonneg_left (hG0 (i.insertNth x w')) (abs_nonneg x)
            nlinarith)
          (fun x ↦ by
            rw [hφ_deriv x]
            calc |G (i.insertNth x w') + x * fderiv ℝ G (i.insertNth x w') (Pi.single i 1)|
                ≤ |G (i.insertNth x w')| +
                  |x| * |fderiv ℝ G (i.insertNth x w') (Pi.single i 1)| :=
                  (abs_add_le _ _).trans_eq (by rw [abs_mul])
              _ ≤ M + |x| * M := by linarith [hG0 (i.insertNth x w'),
                  mul_le_mul_of_nonneg_left (hGi0 (i.insertNth x w')) (abs_nonneg x)]
              _ = M * (1 + |x|) := by ring)
        simpa [hφ_deriv] using h1d
      rw [hstep1, hstep2]; ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij), zero_add]
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hij)
      have hintL : Integrable (fun p : ℝ × (Fin n → ℝ) ↦
          p.1 * (p.2 k * G (i.insertNth p.1 p.2))) ((gaussianReal 0 h).prod μ') := by
        have hcont : Continuous fun p : ℝ × (Fin n → ℝ) ↦
            p.1 * (p.2 k * G (i.insertNth p.1 p.2)) :=
          continuous_fst.mul (((continuous_apply k).comp continuous_snd).mul
            (hG_cd.continuous.comp hcont_ins))
        have h1_abs : Integrable (fun x : ℝ ↦ M * |x|) (gaussianReal 0 h) :=
          ((h1d_pow 1).const_mul M).congr (ae_of_all _ fun x ↦ by simp [pow_one])
        have h2 : Integrable (fun w' : Fin n → ℝ ↦ |w' k|) μ' := by
          have hmpk := measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 h) k
          have hcomp := hmpk.integrable_comp_of_integrable (h1d_pow 1)
          exact hcomp.congr (ae_of_all _ fun w' ↦ by simp [pow_one])
        have hprod : Integrable (fun p : ℝ × (Fin n → ℝ) ↦ (M * |p.1|) * |p.2 k|)
            ((gaussianReal 0 h).prod μ') := h1_abs.mul_prod h2
        refine hprod.mono' hcont.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        have := mul_le_mul_of_nonneg_left (hG0 (i.insertNth p.1 p.2))
          (mul_nonneg (abs_nonneg p.1) (abs_nonneg (p.2 k)))
        nlinarith
      have hintR : Integrable (fun p : ℝ × (Fin n → ℝ) ↦
          p.2 k * fderiv ℝ G (i.insertNth p.1 p.2) (Pi.single i 1)) ((gaussianReal 0 h).prod μ')
            := by
        have hcont : Continuous fun p : ℝ × (Fin n → ℝ) ↦
            p.2 k * fderiv ℝ G (i.insertNth p.1 p.2) (Pi.single i 1) :=
          ((continuous_apply k).comp continuous_snd).mul
            (((hG_cd.fderiv_right (m := 0) (by norm_num)).continuous.comp hcont_ins).clm_apply
              continuous_const)
        have h2 : Integrable (fun w' : Fin n → ℝ ↦ M * |w' k|) μ' := by
          have hmpk := measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 h) k
          have hcomp := hmpk.integrable_comp_of_integrable ((h1d_pow 1).const_mul M)
          exact hcomp.congr (ae_of_all _ fun w' ↦ by simp [pow_one])
        refine (h2.comp_snd (μ := gaussianReal 0 h)).mono' hcont.aestronglyMeasurable
          (ae_of_all _ fun p ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul]
        calc |p.2 k| * |fderiv ℝ G (i.insertNth p.1 p.2) (Pi.single i 1)| ≤ |p.2 k| * M :=
              mul_le_mul_of_nonneg_left (hGi0 _) (abs_nonneg _)
          _ = M * |p.2 k| := mul_comm _ _
      have hstep1 : ∫ w, w i * w (i.succAbove k) * G w ∂μ =
          (h : ℝ) * ∫ w, w (i.succAbove k) * fderiv ℝ G w (Pi.single i 1) ∂μ := by
        have hL : ∫ w, w i * w (i.succAbove k) * G w ∂μ =
            ∫ w', (∫ x, x * (w' k * G (i.insertNth x w')) ∂gaussianReal 0 h) ∂μ' := by
          rw [← hmp.symm.integral_comp' (g := fun w ↦ w i * w (i.succAbove k) * G w)]
          change ∫ p : ℝ × (Fin n → ℝ),
              (i.insertNth (α := fun _ ↦ ℝ) p.1 p.2) i *
                (i.insertNth (α := fun _ ↦ ℝ) p.1 p.2) (i.succAbove k) *
                G (i.insertNth p.1 p.2) ∂((gaussianReal 0 h).prod μ') = _
          simp_rw [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, mul_assoc]
          exact integral_prod_symm _ hintL
        have hR : ∫ w, w (i.succAbove k) * fderiv ℝ G w (Pi.single i 1) ∂μ =
            ∫ w', (∫ x, w' k * fderiv ℝ G (i.insertNth x w') (Pi.single i 1)
              ∂gaussianReal 0 h) ∂μ' := by
          rw [← hmp.symm.integral_comp' (g := fun w ↦
            w (i.succAbove k) * fderiv ℝ G w (Pi.single i 1))]
          change ∫ p : ℝ × (Fin n → ℝ),
              (i.insertNth (α := fun _ ↦ ℝ) p.1 p.2) (i.succAbove k) *
                fderiv ℝ G (i.insertNth p.1 p.2) (Pi.single i 1) ∂((gaussianReal 0 h).prod μ') = _
          simp_rw [Fin.insertNth_apply_succAbove]
          exact integral_prod_symm _ hintR
        rw [hL, hR, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun w' ↦ ?_)
        have hG_line : ContDiff ℝ 1 (fun x : ℝ ↦ G (i.insertNth x w')) := by
          have hfun : (fun x : ℝ ↦ G (i.insertNth x w')) =
              fun x : ℝ ↦ G (i.insertNth 0 w' + x • Pi.single i 1) :=
            funext fun x ↦ congrArg G (hins w' x)
          rw [hfun]
          exact (hG_cd.of_le (by norm_num)).comp
            (contDiff_const.add (contDiff_id.smul contDiff_const))
        have h1d := integral_mul_gaussianReal_eq hh hG_line (M := M)
          (fun x ↦ (hG0 _).trans (by nlinarith [abs_nonneg x]))
          (fun x ↦ by rw [hderiv_G w' x]; exact (hGi0 _).trans (by nlinarith [abs_nonneg x]))
        simp_rw [show ∀ x : ℝ, x * (w' k * G (i.insertNth x w')) = w' k * (x * G (i.insertNth x w'))
          from fun _ ↦ by ring, integral_const_mul, h1d, hderiv_G]
        ring
      rw [hstep1, hstep2]; ring

private lemma pi_gaussianReal_eq_withDensity_of_ne_zero {v : ℝ≥0} (hv : v ≠ 0) :
    (Measure.pi fun _ : Fin d ↦ gaussianReal 0 v) =
      (volume : Measure (Fin d → ℝ)).withDensity fun w ↦ ∏ i : Fin d, gaussianPDF 0 v (w i) := by
  have hsf : ∀ _ : Fin d, SigmaFinite ((volume : Measure ℝ).withDensity (gaussianPDF 0 v)) := by
    intro _; rw [← gaussianReal_of_var_ne_zero 0 hv]; infer_instance
  rw [show (fun _ : Fin d ↦ gaussianReal 0 v) =
      fun _ ↦ (volume : Measure ℝ).withDensity (gaussianPDF 0 v) from
    funext fun _ ↦ gaussianReal_of_var_ne_zero 0 hv]
  exact @TauCeti.pi_withDensity (Fin d) _ (fun _ ↦ ℝ) _ (fun _ ↦ volume) _
    (fun _ ↦ gaussianPDF 0 v) (fun _ ↦ measurable_gaussianPDF 0 v) hsf

private lemma prod_gaussianPDF_eq_ofReal {v : ℝ≥0} (hv : v ≠ 0) (w : Fin d → ℝ) :
    ∏ i : Fin d, gaussianPDF 0 v (w i) =
      ENNReal.ofReal ((2 * π * (v : ℝ)) ^ (-(d : ℝ) / 2) *
        Real.exp (-(∑ i : Fin d, w i ^ 2) / (2 * (v : ℝ)))) := by
  rw [show (∏ i : Fin d, gaussianPDF 0 v (w i)) =
        ENNReal.ofReal (∏ i : Fin d, gaussianPDFReal 0 v (w i)) by
      simp_rw [gaussianPDF]
      exact (ENNReal.ofReal_prod_of_nonneg fun i _ ↦ gaussianPDFReal_nonneg 0 v (w i)).symm]
  congr 1
  have hterm : ∀ i : Fin d, gaussianPDFReal 0 v (w i) =
      (√(2 * π * (v : ℝ)))⁻¹ * Real.exp (-(w i) ^ 2 / (2 * (v : ℝ))) := fun i ↦ by
    rw [gaussianPDFReal_def]; simp
  rw [Finset.prod_congr rfl fun i _ ↦ hterm i, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← Real.exp_sum,
    Real.inv_sqrt_pow_eq_rpow (by positivity : (0 : ℝ) ≤ 2 * π * (v : ℝ)) d]
  congr 2; rw [← Finset.sum_div, Finset.sum_neg_distrib]

private lemma gaussianPi_map_affine_eq_diffHeatKernel {β : ℝ} {r : ℝ≥0}
    (hβ : 0 < β) (hr : 0 < (r : ℝ)) (x : EuclideanSpace ℝ (Fin d)) :
    (Measure.pi fun _ : Fin d ↦ gaussianReal 0 r).map
        (fun w : Fin d → ℝ ↦ x + √(2 * β) • WithLp.toLp 2 w) =
      volume.withDensity fun y ↦ ENNReal.ofReal (diffHeatKernel β (r : ℝ) (y - x)) := by
  have hr_ne : r ≠ 0 := fun h0 ↦ by simp [h0] at hr
  have hsqrt_pos : 0 < √(2 * β) := Real.sqrt_pos.2 (by positivity)
  have hφ_meas : Measurable (fun w : Fin d → ℝ ↦ x + √(2 * β) • WithLp.toLp 2 w) :=
    measurable_const.add
      ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.const_smul (√(2 * β)))
  ext A hA
  rw [Measure.map_apply hφ_meas hA, withDensity_apply _ hA, ← lintegral_indicator hA,
    pi_gaussianReal_eq_withDensity_of_ne_zero hr_ne, withDensity_apply _ (hφ_meas hA),
    ← lintegral_indicator (hφ_meas hA)]
  set F : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    A.indicator (fun y ↦ ENNReal.ofReal (diffHeatKernel β (r : ℝ) (y - x)))
  have hrewrite : ∀ w : Fin d → ℝ,
      ((fun w : Fin d → ℝ ↦ x + √(2 * β) • WithLp.toLp 2 w) ⁻¹' A).indicator
        (fun w ↦ ∏ i : Fin d, gaussianPDF 0 r (w i)) w =
      ENNReal.ofReal ((√(2 * β)) ^ d) * F (x + √(2 * β) • WithLp.toLp 2 w) := fun w ↦ by
    dsimp only [F]; by_cases hw : x + √(2 * β) • WithLp.toLp 2 w ∈ A
    · have hmem : w ∈ (fun w : Fin d → ℝ ↦ x + √(2 * β) • WithLp.toLp 2 w) ⁻¹' A := hw
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hw, prod_gaussianPDF_eq_ofReal hr_ne w,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [add_sub_cancel_left, diffHeatKernel_apply, norm_smul, Real.norm_of_nonneg hsqrt_pos.le,
        mul_pow, Real.sq_sqrt (by positivity), EuclideanSpace.norm_sq_eq]
      have hsum : (∑ i : Fin d, ‖(WithLp.toLp 2 w) i‖ ^ 2) = ∑ i : Fin d, w i ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
      have hpref : (√(2 * β)) ^ d * (4 * π * (β * (r : ℝ))) ^ (-(d : ℝ) / 2) =
          (2 * π * (r : ℝ)) ^ (-(d : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          show (1 / 2 : ℝ) * (d : ℝ) = (d : ℝ) / 2 by ring,
          show (4 * π * (β * (r : ℝ))) ^ (-(d : ℝ) / 2) =
            (2 * β) ^ (-(d : ℝ) / 2) * (2 * π * (r : ℝ)) ^ (-(d : ℝ) / 2) by
            rw [← Real.mul_rpow (by positivity) (by positivity)]; congr 1; ring,
          ← mul_assoc, ← Real.rpow_add (by positivity),
          show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring, Real.rpow_zero, one_mul]
      rw [hsum, show -(2 * β * ∑ i : Fin d, w i ^ 2) / (4 * (β * (r : ℝ))) =
        -(∑ i : Fin d, w i ^ 2) / (2 * (r : ℝ)) by field_simp [hβ.ne', hr.ne']; ring,
        ← mul_assoc, hpref]
    · have hnot : w ∉ (fun w : Fin d → ℝ ↦ x + √(2 * β) • WithLp.toLp 2 w) ⁻¹' A := hw
      rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hw, mul_zero]
  have hK_meas : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (diffHeatKernel β (r : ℝ) (y - x))) :=
    ENNReal.measurable_ofReal.comp
      ((contDiff_diffHeatKernel (d := d) (k := 0) β (r : ℝ)).continuous.comp
        (continuous_id.sub continuous_const)).measurable
  have hFu : Measurable fun u : EuclideanSpace ℝ (Fin d) ↦ F (x + u) :=
    (hK_meas.indicator hA).comp (measurable_const.add measurable_id)
  have hFm : Measurable fun z : EuclideanSpace ℝ (Fin d) ↦ F (x + √(2 * β) • z) :=
    hFu.comp (measurable_id.const_smul (√(2 * β)))
  have hFtoLp : Measurable fun w : Fin d → ℝ ↦ F (x + √(2 * β) • WithLp.toLp 2 w) :=
    hFm.comp (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable
  have hsmul_map : Measure.map (fun z : EuclideanSpace ℝ (Fin d) ↦ √(2 * β) • z) volume =
      ENNReal.ofReal ((√(2 * β) ^ d)⁻¹) • (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    ext s hs
    rw [Measure.map_apply (continuous_const_smul _).measurable hs,
      Measure.addHaar_preimage_smul volume hsqrt_pos.ne' s, finrank_euclideanSpace_fin,
      smul_apply, smul_eq_mul, abs_of_pos (by positivity)]
  rw [lintegral_congr hrewrite, lintegral_const_mul _ hFtoLp,
    show ∫⁻ w : Fin d → ℝ, F (x + √(2 * β) • WithLp.toLp 2 w) ∂volume =
      ∫⁻ z : EuclideanSpace ℝ (Fin d), F (x + √(2 * β) • z) ∂volume from
      (PiLp.volume_preserving_toLp (Fin d)).lintegral_comp hFm,
    show ∫⁻ z : EuclideanSpace ℝ (Fin d), F (x + √(2 * β) • z) ∂volume =
      ENNReal.ofReal ((√(2 * β) ^ d)⁻¹) * ∫⁻ u : EuclideanSpace ℝ (Fin d), F (x + u) ∂volume by
      rw [← lintegral_map hFu (continuous_const_smul (√(2 * β))).measurable, hsmul_map,
        lintegral_smul_measure, smul_eq_mul],
    ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    mul_inv_cancel₀ (pow_pos hsqrt_pos d).ne', ENNReal.ofReal_one, one_mul,
    lintegral_add_left_eq_self F x]

/-- Exact Gaussian heat-semigroup identity for `hLambdaClosed` at any `t₁ < t₂ ≤ T`. -/
theorem integral_hLambdaClosed_gaussianPi {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {T β lam t₁ t₂ : ℝ} (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam)
    (ht₁₂ : t₁ < t₂) (ht₂ : t₂ ≤ T) (y : EuclideanSpace ℝ (Fin d)) :
    ∫ w : Fin d → ℝ,
      hLambdaClosed f T β lam t₂ (y + √(2 * β) • WithLp.toLp 2 w)
      ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 (Real.toNNReal (t₂ - t₁))) =
      hLambda f T β lam t₁ y := by
  have hsub_pos : 0 < t₂ - t₁ := sub_pos.2 ht₁₂
  set r : ℝ≥0 := Real.toNNReal (t₂ - t₁)
  have hr_coe : (r : ℝ) = t₂ - t₁ := Real.coe_toNNReal _ hsub_pos.le
  have hr_pos : 0 < (r : ℝ) := hr_coe ▸ hsub_pos
  have hφ_meas : Measurable (fun w : Fin d → ℝ ↦ y + √(2 * β) • WithLp.toLp 2 w) :=
    measurable_const.add
      ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.const_smul (√(2 * β)))
  have hh_cont : Continuous (hLambdaClosed f T β lam t₂) :=
    (hLambdaClosed_continuousOn_Iic hf hT hβ hlam).comp_continuous
      (continuous_const.prodMk continuous_id) fun z ↦ ⟨Set.mem_Iic.2 ht₂, Set.mem_univ z⟩
  have hK_meas : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (diffHeatKernel β (r : ℝ) (z - y))) :=
    ENNReal.measurable_ofReal.comp
      ((contDiff_diffHeatKernel (d := d) (k := 0) β (r : ℝ)).continuous.comp
        (continuous_id.sub continuous_const)).measurable
  rw [← integral_map hφ_meas.aemeasurable hh_cont.aestronglyMeasurable,
    gaussianPi_map_affine_eq_diffHeatKernel hβ hr_pos y,
    integral_withDensity_eq_integral_toReal_smul hK_meas
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hh1_pos : 0 < hLambda f T β lam t₁ y := hLambda_pos hf hT hβ hlam (ht₁₂.trans_le ht₂) y
  have hcongr : ∀ z : EuclideanSpace ℝ (Fin d),
      (ENNReal.ofReal (diffHeatKernel β (r : ℝ) (z - y))).toReal •
        hLambdaClosed f T β lam t₂ z =
      hLambda f T β lam t₁ y * doobKernel f T β lam t₁ y t₂ z := fun z ↦ by
    rw [ENNReal.toReal_ofReal (diffHeatKernel_pos hβ hr_pos _).le, smul_eq_mul, hr_coe,
      doobKernel_def, mul_div_cancel₀ _ hh1_pos.ne']
  simp_rw [hcongr]
  rw [integral_const_mul, integral_doobKernel hf hT hβ hlam ht₁₂ ht₂ y, mul_one]

/-- Spatial smoothness of `hLambda f T β lam s` for `s < T`. -/
theorem contDiff_hLambda_space {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {T β lam s : ℝ} (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam)
    (hs : s < T) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (hLambda f T β lam s) := by
  have hEq : hLambda f T β lam s =
      TauCeti.heatKernel (β * (T - s)) ⋆ gibbsDensity f T β lam := funext fun z ↦ by
    rw [hLambda_def, show diffHeatKernel (d := d) β (T - s) =
      TauCeti.heatKernel (β * (T - s)) from funext (diffHeatKernel_def _ _)]
  rw [hEq]
  exact TauCeti.contDiff_heatKernel_convolution (mul_pos hβ (sub_pos.2 hs))
    (ae_of_all _ fun z ↦ by
      rw [Real.norm_of_nonneg (gibbsDensity_pos hf hT hβ hlam z).le]
      exact gibbsDensity_le hf hT hβ hlam z)

private lemma fderiv_hLambda_eq_integral_gaussianPi {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {T β lam s s₀ B M₁ : ℝ} (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam)
    (hslt : s < s₀) (hs₀ : s₀ < T)
    (hB : ∀ z, hLambda f T β lam s₀ z ≤ B)
    (hM₁ : ∀ z, ‖fderiv ℝ (hLambda f T β lam s₀) z‖ ≤ M₁)
    (y : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (hLambda f T β lam s) y =
      ∫ w : Fin d → ℝ, fderiv ℝ (hLambda f T β lam s₀) (y + √(2 * β) • WithLp.toLp 2 w)
        ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 (Real.toNNReal (s₀ - s))) := by
  set μ := Measure.pi fun _ : Fin d ↦ gaussianReal 0 (Real.toNNReal (s₀ - s))
  set g : EuclideanSpace ℝ (Fin d) → ℝ := hLambda f T β lam s₀
  have hcd₀ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g := contDiff_hLambda_space hf hT hβ hlam hs₀
  have htoLp_cont : Continuous (fun w : Fin d → ℝ ↦ √(2 * β) • WithLp.toLp 2 w) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).const_smul (√(2 * β))
  have hsem : hLambda f T β lam s = fun z ↦
      ∫ w : Fin d → ℝ, g (z + √(2 * β) • WithLp.toLp 2 w) ∂μ := funext fun z ↦ by
    have := integral_hLambdaClosed_gaussianPi hf hT hβ hlam hslt hs₀.le z
    simpa [g, μ, hLambdaClosed_eq_of_lt f hs₀] using this.symm
  have hF_meas : ∀ z : EuclideanSpace ℝ (Fin d),
      AEStronglyMeasurable (fun w : Fin d → ℝ ↦ g (z + √(2 * β) • WithLp.toLp 2 w)) μ :=
    fun z ↦ (hcd₀.continuous.comp (continuous_const.add htoLp_cont)).aestronglyMeasurable
  have hF_int : Integrable (fun w : Fin d → ℝ ↦ g (y + √(2 * β) • WithLp.toLp 2 w)) μ :=
    (integrable_const B).mono' (hF_meas y) (ae_of_all _ fun w ↦ by
      rw [Real.norm_of_nonneg (hLambda_pos hf hT hβ hlam hs₀ _).le]
      exact hB _)
  have hF'_meas : AEStronglyMeasurable
      (fun w : Fin d → ℝ ↦ fderiv ℝ g (y + √(2 * β) • WithLp.toLp 2 w)) μ :=
    ((hcd₀.continuous_fderiv (by simp)).comp (continuous_const.add htoLp_cont)).aestronglyMeasurable
  have hhas := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun z (w : Fin d → ℝ) ↦ g (z + √(2 * β) • WithLp.toLp 2 w))
    (F' := fun z (w : Fin d → ℝ) ↦ fderiv ℝ g (z + √(2 * β) • WithLp.toLp 2 w))
    (μ := μ) (s := univ) (x₀ := y) (bound := fun _ ↦ M₁)
    univ_mem (Filter.Eventually.of_forall hF_meas) hF_int hF'_meas
    (ae_of_all _ fun _ _ _ ↦ hM₁ _) (integrable_const M₁)
    (ae_of_all _ fun w z _ ↦ by
      have hd := (hcd₀.differentiable (by simp)
        (z + √(2 * β) • WithLp.toLp 2 w)).hasFDerivAt.comp z
        ((hasFDerivAt_id z).add (hasFDerivAt_const (√(2 * β) • WithLp.toLp 2 w) z))
      simpa [Function.comp_def] using hd)
  rw [hsem]
  exact hhas.fderiv

private lemma norm_fderiv_hLambda_sq_div_le_of_lt {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {T β lam s s₀ B M₁ C_fish : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam) (hslt : s < s₀) (hs₀ : s₀ < T)
    (hB_nn : 0 ≤ B) (hCf_nn : 0 ≤ C_fish)
    (hB : ∀ z, hLambda f T β lam s₀ z ≤ B)
    (hM₁ : ∀ z, ‖fderiv ℝ (hLambda f T β lam s₀) z‖ ≤ M₁)
    (hCf : ∀ z, ‖fderiv ℝ (hLambda f T β lam s₀) z‖ ^ 2 / hLambda f T β lam s₀ z ≤ C_fish)
    (y : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (hLambda f T β lam s) y‖ ^ 2 / hLambda f T β lam s y ≤ C_fish := by
  set μ := Measure.pi fun _ : Fin d ↦ gaussianReal 0 (Real.toNNReal (s₀ - s))
  set g : EuclideanSpace ℝ (Fin d) → ℝ := hLambda f T β lam s₀
  have hcd₀ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g := contDiff_hLambda_space hf hT hβ hlam hs₀
  have htoLp_cont : Continuous (fun w : Fin d → ℝ ↦ √(2 * β) • WithLp.toLp 2 w) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).const_smul (√(2 * β))
  have hsem : hLambda f T β lam s y =
      ∫ w : Fin d → ℝ, g (y + √(2 * β) • WithLp.toLp 2 w) ∂μ := by
    have := integral_hLambdaClosed_gaussianPi hf hT hβ hlam hslt hs₀.le y
    simpa [g, μ, hLambdaClosed_eq_of_lt f hs₀] using this.symm
  have hfd_int := fderiv_hLambda_eq_integral_gaussianPi hf hT hβ hlam hslt hs₀ hB hM₁ y
  let ψ : (Fin d → ℝ) → ℝ := fun w ↦ √(C_fish * g (y + √(2 * β) • WithLp.toLp 2 w))
  have hψ_cont : Continuous ψ :=
    Real.continuous_sqrt.comp (continuous_const.mul
      (hcd₀.continuous.comp (continuous_const.add htoLp_cont)))
  have hψ_bd : ∀ w, 0 ≤ ψ w ∧ ψ w ≤ √(C_fish * B) := fun w ↦
    ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hB _) hCf_nn)⟩
  have hψ_int : Integrable ψ μ := (integrable_const (√(C_fish * B))).mono'
    hψ_cont.aestronglyMeasurable (ae_of_all _ fun w ↦ by
      rw [Real.norm_of_nonneg (hψ_bd w).1]; exact (hψ_bd w).2)
  have hψ2_int : Integrable (fun w ↦ ψ w ^ 2) μ :=
    (integrable_const (C_fish * B)).mono' (hψ_cont.pow 2).aestronglyMeasurable
      (ae_of_all _ fun w ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        calc ψ w ^ 2 ≤ (√(C_fish * B)) ^ 2 := by gcongr; exact (hψ_bd w).2
          _ = C_fish * B := Real.sq_sqrt (mul_nonneg hCf_nn hB_nn))
  have hcs : (∫ w, ψ w ∂μ) ^ 2 ≤ ∫ w, ψ w ^ 2 ∂μ := by
    set m := ∫ w, ψ w ∂μ
    have hsq_nn : 0 ≤ ∫ w, (ψ w - m) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : (fun w ↦ (ψ w - m) ^ 2) = fun w ↦ (ψ w ^ 2 - (2 * m) * ψ w) + m ^ 2 :=
      funext fun w ↦ by ring
    have hsub_int : Integrable (fun w ↦ ψ w ^ 2 - (2 * m) * ψ w) μ :=
      hψ2_int.sub (hψ_int.const_mul (2 * m))
    rw [hexp, integral_add hsub_int (integrable_const _),
      integral_sub hψ2_int (hψ_int.const_mul (2 * m)), integral_const_mul, integral_const,
      probReal_univ, one_smul] at hsq_nn
    dsimp only [m] at hsq_nn; linarith
  have hfd_le : ‖fderiv ℝ (hLambda f T β lam s) y‖ ≤ ∫ w, ψ w ∂μ := by
    rw [hfd_int]
    calc ‖∫ w, fderiv ℝ g (y + √(2 * β) • WithLp.toLp 2 w) ∂μ‖
        ≤ ∫ w, ‖fderiv ℝ g (y + √(2 * β) • WithLp.toLp 2 w)‖ ∂μ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ w, ψ w ∂μ := by
          refine integral_mono
            ((integrable_const M₁).mono'
              (((hcd₀.continuous_fderiv (by simp)).comp
                (continuous_const.add htoLp_cont)).norm.aestronglyMeasurable)
              (ae_of_all _ fun w ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hM₁ _))
            hψ_int fun w ↦ ?_
          have h0 := hCf (y + √(2 * β) • WithLp.toLp 2 w)
          have hpos := hLambda_pos hf hT hβ hlam hs₀ (y + √(2 * β) • WithLp.toLp 2 w)
          have hsq := (div_le_iff₀ hpos).1 h0
          rw [← Real.sqrt_sq (norm_nonneg _)]
          exact Real.sqrt_le_sqrt (by linarith)
  have hψ2_eq : ∫ w, ψ w ^ 2 ∂μ = C_fish * hLambda f T β lam s y := by
    have hsq_ψ : ∀ w, ψ w ^ 2 = C_fish * g (y + √(2 * β) • WithLp.toLp 2 w) := fun w ↦
      Real.sq_sqrt (mul_nonneg hCf_nn (hLambda_pos hf hT hβ hlam hs₀ _).le)
    simp_rw [hsq_ψ]
    rw [integral_const_mul, ← hsem]
  rw [div_le_iff₀ (hLambda_pos hf hT hβ hlam (hslt.trans hs₀) y)]
  calc ‖fderiv ℝ (hLambda f T β lam s) y‖ ^ 2
      ≤ (∫ w, ψ w ∂μ) ^ 2 := by gcongr
    _ ≤ ∫ w, ψ w ^ 2 ∂μ := hcs
    _ = C_fish * hLambda f T β lam s y := hψ2_eq

/-- Uniform bounds on `h_λ`, `∇ h_λ`, `D² h_λ`, and `‖∇ h_λ‖² / h_λ` for all `s ≤ s₀ < T`. -/
theorem exists_uniform_hLambda_bounds {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : BasicAssumptions f) {T β lam s₀ : ℝ} (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam)
    (hs₀ : s₀ < T) :
    ∃ B M₁ M₂ C_fish : ℝ, 0 ≤ B ∧ 0 ≤ M₁ ∧ 0 ≤ M₂ ∧ 0 ≤ C_fish ∧
      ∀ s ≤ s₀, ∀ y : EuclideanSpace ℝ (Fin d),
        hLambda f T β lam s y ≤ B ∧
        ‖fderiv ℝ (hLambda f T β lam s) y‖ ≤ M₁ ∧
        ‖fderiv ℝ (fderiv ℝ (hLambda f T β lam s)) y‖ ≤ M₂ ∧
        ‖fderiv ℝ (hLambda f T β lam s) y‖ ^ 2 / hLambda f T β lam s y ≤ C_fish := by
  set B : ℝ := Real.exp (-invTemp T β lam * minVal f) / partitionFunc f T β lam
  have hB_pos : 0 < B := div_pos (Real.exp_pos _) (partitionFunc_pos hf hT hβ hlam)
  have hτ₀ : 0 < β * (T - s₀) := mul_pos hβ (sub_pos.2 hs₀)
  obtain ⟨K₁, hK₁⟩ := TauCeti.exists_integral_norm_iteratedFDeriv_heatKernel_le
    (E := EuclideanSpace ℝ (Fin d)) 1
  obtain ⟨K₂, hK₂⟩ := TauCeti.exists_integral_norm_iteratedFDeriv_heatKernel_le
    (E := EuclideanSpace ℝ (Fin d)) 2
  obtain ⟨C_fish, hCf_nn, hCf⟩ := exists_norm_fderiv_hLambda_sq_div_le hf hT hβ hlam hs₀
  set M₁ : ℝ := max 0 (K₁ * (β * (T - s₀)) ^ (-(1 : ℝ) / 2) * B)
  set M₂ : ℝ := max 0 (K₂ * (β * (T - s₀)) ^ (-(2 : ℝ) / 2) * B)
  have hpi_bd : ∀ᵐ z : EuclideanSpace ℝ (Fin d), ‖gibbsDensity f T β lam z‖ ≤ B :=
    ae_of_all _ fun z ↦ by
      rw [Real.norm_of_nonneg (gibbsDensity_pos hf hT hβ hlam z).le]
      exact gibbsDensity_le hf hT hβ hlam z
  have h1_all : ∀ s ≤ s₀, ∀ y : EuclideanSpace ℝ (Fin d),
      ‖fderiv ℝ (hLambda f T β lam s) y‖ ≤ M₁ := fun s hs y ↦ by
    have hτ : 0 < β * (T - s) := mul_pos hβ (sub_pos.2 (hs.trans_lt hs₀))
    have hτ_ge : β * (T - s₀) ≤ β * (T - s) := by nlinarith
    have hconv : hLambda f T β lam s =
        TauCeti.heatKernel (β * (T - s)) ⋆ gibbsDensity f T β lam := funext fun z ↦ by
      rw [hLambda_def, show diffHeatKernel (d := d) β (T - s) =
        TauCeti.heatKernel (β * (T - s)) from funext (diffHeatKernel_def _ _)]
    rw [← norm_iteratedFDeriv_one, hconv]
    have hle := TauCeti.norm_iteratedFDeriv_heatKernel_convolution_le hτ hpi_bd 1 y
    have hint := hK₁ (β * (T - s)) hτ
    have hint_nn : 0 ≤ ∫ z : EuclideanSpace ℝ (Fin d),
        ‖iteratedFDeriv ℝ 1 (TauCeti.heatKernel (β * (T - s))) z‖ :=
      integral_nonneg fun _ ↦ norm_nonneg _
    have hK₁_nn : 0 ≤ K₁ := nonneg_of_mul_nonneg_left
      (hint_nn.trans (by simpa using hint)) (Real.rpow_pos_of_pos hτ _)
    have hrpow : (β * (T - s)) ^ (-(1 : ℝ) / 2) ≤ (β * (T - s₀)) ^ (-(1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_nonpos hτ₀ hτ_ge (by norm_num)
    exact (calc _ ≤ (∫ z, ‖iteratedFDeriv ℝ 1 (TauCeti.heatKernel (β * (T - s)) :
              EuclideanSpace ℝ (Fin d) → ℝ) z‖) * B := hle
      _ ≤ (K₁ * (β * (T - s)) ^ (-(1 : ℝ) / 2)) * B := by gcongr; simpa using hint
      _ ≤ (K₁ * (β * (T - s₀)) ^ (-(1 : ℝ) / 2)) * B := by gcongr).trans (le_max_right _ _)
  have h2_all : ∀ s ≤ s₀, ∀ y : EuclideanSpace ℝ (Fin d),
      ‖fderiv ℝ (fderiv ℝ (hLambda f T β lam s)) y‖ ≤ M₂ := fun s hs y ↦ by
    have hτ : 0 < β * (T - s) := mul_pos hβ (sub_pos.2 (hs.trans_lt hs₀))
    have hτ_ge : β * (T - s₀) ≤ β * (T - s) := by nlinarith
    have hconv : hLambda f T β lam s =
        TauCeti.heatKernel (β * (T - s)) ⋆ gibbsDensity f T β lam := funext fun z ↦ by
      rw [hLambda_def, show diffHeatKernel (d := d) β (T - s) =
        TauCeti.heatKernel (β * (T - s)) from funext (diffHeatKernel_def _ _)]
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv, hconv]
    have hle := TauCeti.norm_iteratedFDeriv_heatKernel_convolution_le hτ hpi_bd 2 y
    have hint := hK₂ (β * (T - s)) hτ
    have hint_nn : 0 ≤ ∫ z : EuclideanSpace ℝ (Fin d),
        ‖iteratedFDeriv ℝ 2 (TauCeti.heatKernel (β * (T - s))) z‖ :=
      integral_nonneg fun _ ↦ norm_nonneg _
    have hK₂_nn : 0 ≤ K₂ := nonneg_of_mul_nonneg_left
      (hint_nn.trans (by simpa using hint)) (Real.rpow_pos_of_pos hτ _)
    have hrpow : (β * (T - s)) ^ (-(2 : ℝ) / 2) ≤ (β * (T - s₀)) ^ (-(2 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_nonpos hτ₀ hτ_ge (by norm_num)
    exact (calc _ ≤ (∫ z, ‖iteratedFDeriv ℝ 2 (TauCeti.heatKernel (β * (T - s)) :
              EuclideanSpace ℝ (Fin d) → ℝ) z‖) * B := hle
      _ ≤ (K₂ * (β * (T - s)) ^ (-(2 : ℝ) / 2)) * B := by gcongr; simpa using hint
      _ ≤ (K₂ * (β * (T - s₀)) ^ (-(2 : ℝ) / 2)) * B := by gcongr).trans (le_max_right _ _)
  refine ⟨B, M₁, M₂, C_fish, hB_pos.le, le_max_left _ _, le_max_left _ _, hCf_nn, fun s hs y ↦
    ⟨hLambda_le hf hT hβ hlam (hs.trans_lt hs₀) y, h1_all s hs y, h2_all s hs y, ?_⟩⟩
  rcases hs.eq_or_lt with rfl | hslt
  · exact hCf y
  · exact norm_fderiv_hLambda_sq_div_le_of_lt hf hT hβ hlam hslt hs₀ hB_pos.le hCf_nn
      (hLambda_le hf hT hβ hlam hs₀) (h1_all s₀ le_rfl) hCf y

end SteinAndSemigroup


end Papers.arxiv_2605_24485

end
