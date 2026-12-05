module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Kohler, Adam Krzyżak, Vincent
   Molinero Römer, "Learning of deep neural network regression estimates using gradient descent
   with pruning", arXiv:2608.25743 (v1), https://arxiv.org/abs/2608.25743. Original paper
   copyright (c) 2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Order.Compact

/-!
# 1D Logistic-Sigmoid Fourier Deconvolution and Truncated Poisson Summation
Self-contained 1D Fourier deconvolution theory for logistic-sigmoid difference kernels, used for
the shallow boundary case in `ShallowApprox1D.lean` and `ShallowApprox2D.lean`. All proofs use
only standard Lean axioms.
-/

public section
open scoped Real FourierTransform
open MeasureTheory Filter Topology Set
open Real (exp sinh cosh sin log sqrt sigmoid)
open Complex (I)
namespace Papers.arxiv_2608_25743
local notation "eC" => Complex.exp

/-! ### Section 1: Sigmoid Derivative, Kernel Definitions, and Elementary Bounds -/

/-- The derivative of the logistic sigmoid equals `(4 * cosh (x / 2) ^ 2)⁻¹`. -/
theorem deriv_sigmoid_eq_inv_cosh_sq (x : ℝ) : deriv sigmoid x = (4 * cosh (x / 2) ^ 2)⁻¹ := by
  simp only [Real.deriv_sigmoid]
  rw [← Real.sigmoid_neg, Real.sigmoid_def, Real.sigmoid_def, neg_neg, ← mul_inv, Real.cosh_eq]
  congr 1
  have h1 : exp (x / 2) * exp (x / 2) = exp x := by rw [← Real.exp_add]; ring_nf
  have h2 : exp (-(x / 2)) * exp (-(x / 2)) = exp (-x) := by rw [← Real.exp_add]; ring_nf
  have h3 : exp (x / 2) * exp (-(x / 2)) = 1 := by rw [← Real.exp_add]; simp
  have h4 : exp (-x) * exp x = 1 := by rw [← Real.exp_add]; simp
  linear_combination -h1 - 2 * h3 - h2 + h4

/-- Fourier transform of the logistic-sigmoid derivative `deriv Real.sigmoid`. -/
noncomputable def sigmoidDerivHat (ξ : ℝ) : ℝ :=
  if ξ = 0 then 1 else 2 * π ^ 2 * ξ / sinh (2 * π ^ 2 * ξ)
/-- Definitional expansion of `sigmoidDerivHat`. -/
theorem sigmoidDerivHat_def (ξ : ℝ) : sigmoidDerivHat ξ =
    if ξ = 0 then 1 else 2 * π ^ 2 * ξ / sinh (2 * π ^ 2 * ξ) := by rfl
@[simp] theorem sigmoidDerivHat_zero : sigmoidDerivHat 0 = 1 := by simp [sigmoidDerivHat_def]
/-- `sigmoidDerivHat` is even. -/
theorem sigmoidDerivHat_neg (ξ : ℝ) : sigmoidDerivHat (-ξ) = sigmoidDerivHat ξ := by
  rw [sigmoidDerivHat_def, sigmoidDerivHat_def]
  by_cases h : ξ = 0 <;> simp [h, mul_neg, Real.sinh_neg, neg_div_neg_eq]
private lemma sigmoidDerivHat_abs (ξ : ℝ) : sigmoidDerivHat ξ = sigmoidDerivHat |ξ| := by
  rcases le_total 0 ξ with h | h <;> [rw [abs_of_nonneg h]; rw [abs_of_nonpos h,
    sigmoidDerivHat_neg]]
private lemma sinh_pos_of_pos {y : ℝ} (hy : 0 < y) : 0 < sinh y := by
  rw [Real.sinh_eq]; linarith [Real.exp_lt_exp.mpr (by linarith : -y < y)]
private lemma le_sinh_of_nonneg {y : ℝ} (hy : 0 ≤ y) : y ≤ sinh y := by
  have hm : MonotoneOn (fun t ↦ sinh t - t) (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (Real.continuous_sinh.sub continuous_id).continuousOn
      (Real.differentiable_sinh.sub differentiable_id).differentiableOn fun t _ ↦ by
        have hd : HasDerivAt (fun s ↦ sinh s - s) (cosh t - 1) t :=
          (Real.hasDerivAt_sinh t).sub (hasDerivAt_id t)
        rw [hd.deriv]; linarith [Real.one_le_cosh t]
  have h := hm (le_rfl : (0 : ℝ) ∈ Ici 0) hy hy; simp only [Real.sinh_zero, sub_zero] at h; linarith
private lemma sinh_le_mul_exp {y : ℝ} : sinh y ≤ y * exp y := by
  rw [Real.sinh_eq]; have h1 : exp (-y) = exp y * exp (-2 * y) := by rw [← Real.exp_add]; ring_nf
  nlinarith [Real.add_one_le_exp (-2 * y), Real.exp_pos y]

/-- `sigmoidDerivHat` is strictly positive everywhere. -/
theorem sigmoidDerivHat_pos (ξ : ℝ) : 0 < sigmoidDerivHat ξ := by
  rw [sigmoidDerivHat_abs, sigmoidDerivHat_def]; by_cases h0 : |ξ| = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    have hy : 0 < 2 * π ^ 2 * |ξ| := mul_pos (by positivity) (abs_pos.mpr (by simpa using h0))
    exact div_pos hy (sinh_pos_of_pos hy)
/-- `sigmoidDerivHat` is bounded above by `1`. -/
theorem sigmoidDerivHat_le_one (ξ : ℝ) : sigmoidDerivHat ξ ≤ 1 := by
  rw [sigmoidDerivHat_abs, sigmoidDerivHat_def]; by_cases h0 : |ξ| = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    have hy : 0 < 2 * π ^ 2 * |ξ| := mul_pos (by positivity) (abs_pos.mpr (by simpa using h0))
    exact (div_le_one (sinh_pos_of_pos hy)).mpr (le_sinh_of_nonneg hy.le)
/-- Exponential lower bound `exp (-2π² |ξ|) ≤ sigmoidDerivHat ξ`. -/
theorem exp_neg_le_sigmoidDerivHat (ξ : ℝ) : exp (-2 * π ^ 2 * |ξ|) ≤ sigmoidDerivHat ξ := by
  rw [sigmoidDerivHat_abs, sigmoidDerivHat_def]; by_cases h0 : |ξ| = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    have hy : 0 < 2 * π ^ 2 * |ξ| := mul_pos (by positivity) (abs_pos.mpr (by simpa using h0))
    rw [show -2 * π ^ 2 * |ξ| = -(2 * π ^ 2 * |ξ|) by ring, Real.exp_neg,
      le_div_iff₀ (sinh_pos_of_pos hy), inv_mul_le_iff₀ (Real.exp_pos _)]
    linarith [sinh_le_mul_exp (y := 2 * π ^ 2 * |ξ|)]
/-- Exponential upper bound on `sigmoidDerivHat ξ` for `1 ≤ 2π² |ξ|`. -/
theorem sigmoidDerivHat_le_mul_exp (ξ : ℝ) (hξ : 1 ≤ 2 * π ^ 2 * |ξ|) :
    sigmoidDerivHat ξ ≤ 8 * π ^ 2 * |ξ| * exp (-2 * π ^ 2 * |ξ|) := by
  rw [sigmoidDerivHat_abs, sigmoidDerivHat_def]
  have h0 : |ξ| ≠ 0 := fun h ↦ by rw [h, mul_zero] at hξ; linarith
  simp only [h0, ↓reduceIte]; set y : ℝ := 2 * π ^ 2 * |ξ|
  have hsinh_lb : exp y / 4 ≤ sinh y := by
    rw [Real.sinh_eq]
    have h2y : exp (2 * y) = exp y * exp y := by rw [← Real.exp_add]; ring_nf
    have hexp : exp (-y) * exp y = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.add_one_le_exp (2 * y), Real.exp_pos y]
  have h1 := div_le_div_of_nonneg_left (by linarith : 0 ≤ y) (by positivity) hsinh_lb
  have h2 : y / (exp y / 4) = 8 * π ^ 2 * |ξ| * exp (-2 * π ^ 2 * |ξ|) := by
    rw [show -2 * π ^ 2 * |ξ| = -y by simp only [y]; ring, Real.exp_neg]; simp only [y]
    field_simp; norm_num
  linarith
private lemma sigmoidDerivHat_le_exp_fraction {ξ α : ℝ} (hξ : 1 ≤ 2 * π ^ 2 * |ξ|) (hα : 0 < α) :
    sigmoidDerivHat ξ ≤ (4 / α) * exp (-(1 - α) * (2 * π ^ 2 * |ξ|)) := by
  set y : ℝ := 2 * π ^ 2 * |ξ|
  have h1 : sigmoidDerivHat ξ ≤ 4 * y * exp (-y) := by
    simpa only [y, show 8 * π ^ 2 * |ξ| = 4 * (2 * π ^ 2 * |ξ|) by ring,
      show -2 * π ^ 2 * |ξ| = -(2 * π ^ 2 * |ξ|) by ring] using sigmoidDerivHat_le_mul_exp ξ hξ
  have hq : y * exp (-(α * y)) ≤ α⁻¹ := by
    rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
    have := mul_le_mul_of_nonneg_left
      (by linarith [Real.add_one_le_exp (α * y)] : α * y ≤ exp (α * y)) (inv_nonneg.mpr hα.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul] at this
  rw [show exp (-y) = exp (-(α * y)) * exp (-(1 - α) * y) by rw [← Real.exp_add]; congr 1; ring]
    at h1
  have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq (by norm_num : (0 : ℝ) ≤ 4))
    (Real.exp_pos (-(1 - α) * y)).le
  linarith [show 4 * α⁻¹ * exp (-(1 - α) * y) = (4 / α) * exp (-(1 - α) * y) by ring]

/-- The logistic-sigmoid window kernel `(σ((u + δ) / η) - σ((u - δ) / η)) / (2 δ)`. -/
noncomputable def sigmoidKernel (η δ u : ℝ) : ℝ :=
  (sigmoid ((u + δ) / η) - sigmoid ((u - δ) / η)) / (2 * δ)
/-- Definitional expansion of `sigmoidKernel`. -/
theorem sigmoidKernel_def (η δ u : ℝ) : sigmoidKernel η δ u =
    (sigmoid ((u + δ) / η) - sigmoid ((u - δ) / η)) / (2 * δ) := by rfl
/-- The sigmoid-window kernel is nonnegative for `η > 0, δ > 0`. -/
theorem sigmoidKernel_nonneg {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) (u : ℝ) :
    0 ≤ sigmoidKernel η δ u :=
  div_nonneg (sub_nonneg.mpr (Real.sigmoid_le (div_le_div_of_nonneg_right (by linarith) hη.le)))
    (by positivity)
private lemma sigmoid_le_exp (x : ℝ) : sigmoid x ≤ exp x := by
  rw [Real.sigmoid_def]
  exact le_trans (inv_anti₀ (Real.exp_pos _) (by linarith)) (by rw [← Real.exp_neg, neg_neg])
/-- Exponential upper bound on `sigmoidKernel`. -/
theorem sigmoidKernel_le {η δ : ℝ} (_hη : 0 < η) (hδ : 0 < δ) (u : ℝ) :
    sigmoidKernel η δ u ≤ δ⁻¹ * exp (-(|u| - δ) / η) := by
  rw [sigmoidKernel_def]
  have hdiff : sigmoid ((u + δ) / η) - sigmoid ((u - δ) / η) ≤ exp (-(|u| - δ) / η) := by
    rcases le_total 0 u with hu | hu
    · rw [abs_of_nonneg hu, show -(u - δ) / η = -((u - δ) / η) by ring]
      have := sigmoid_le_exp (-((u - δ) / η)); rw [Real.sigmoid_neg] at this
      linarith [Real.sigmoid_le_one ((u + δ) / η)]
    · rw [abs_of_nonpos hu, show -(-u - δ) / η = (u + δ) / η by ring]
      linarith [sigmoid_le_exp ((u + δ) / η), Real.sigmoid_nonneg ((u - δ) / η)]
  have h1 := div_le_div_of_nonneg_right hdiff (by positivity : 0 ≤ 2 * δ)
  have h2 := div_le_div_of_nonneg_left (Real.exp_pos (-(|u| - δ) / η)).le hδ (by linarith : δ ≤
    2 * δ)
  linarith [show exp (-(|u| - δ) / η) / δ = δ⁻¹ * exp (-(|u| - δ) / η) by ring]
/-- Combined exponential decay bound for `|sigmoidKernel η δ u|`. -/
theorem abs_sigmoidKernel_le {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) (u : ℝ) :
    |sigmoidKernel η δ u| ≤ δ⁻¹ * exp (-(|u| - δ) / η) := by
  rw [abs_of_nonneg (sigmoidKernel_nonneg hη hδ u)]; exact sigmoidKernel_le hη hδ u

/-- Unnormalized sinc function `sin t / t` with value `1` at `0`. -/
noncomputable def sincPi (t : ℝ) : ℝ := if t = 0 then 1 else sin t / t
/-- Definitional expansion of `sincPi`. -/
theorem sincPi_def (t : ℝ) : sincPi t = if t = 0 then 1 else sin t / t := by rfl
@[simp] theorem sincPi_zero : sincPi 0 = 1 := by simp [sincPi_def]
/-- `sincPi` is bounded in absolute value by `1`. -/
theorem abs_sincPi_le_one (t : ℝ) : |sincPi t| ≤ 1 := by
  rw [sincPi_def]; by_cases h : t = 0
  · simp [h]
  · simp only [h, ↓reduceIte, abs_div]; exact (div_le_one (abs_pos.mpr h)).mpr Real.abs_sin_le_abs
/-- Jordan lower bound `2 / π ≤ sincPi t` for `|t| ≤ π / 2`. -/
theorem two_div_pi_le_sincPi {t : ℝ} (ht : |t| ≤ π / 2) : 2 / π ≤ sincPi t := by
  rw [sincPi_def]; by_cases h : t = 0
  · simp only [h, ↓reduceIte]; exact (div_le_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
  · simp only [h, ↓reduceIte]
    have habs : sin t / t = sin |t| / |t| := by
      rcases le_total 0 t with h' | h'
      · rw [abs_of_nonneg h']
      · rw [abs_of_nonpos h', Real.sin_neg, neg_div_neg_eq]
    rw [habs, le_div_iff₀ (abs_pos.mpr h)]; exact Real.mul_le_sin (abs_nonneg t) ht
/-- Explicit Fourier transform of `sigmoidKernel η δ`. -/
noncomputable def sigmoidKernelHat (η δ ξ : ℝ) : ℝ :=
  sincPi (2 * π * δ * ξ) * sigmoidDerivHat (η * ξ)
/-- Definitional expansion of `sigmoidKernelHat`. -/
theorem sigmoidKernelHat_def (η δ ξ : ℝ) :
    sigmoidKernelHat η δ ξ = sincPi (2 * π * δ * ξ) * sigmoidDerivHat (η * ξ) := by rfl

/-! ### Section 2: Fourier Transform of `sigmoidKernel` via Cotangent Partial Fractions -/

private lemma integrable_exp_neg_abs_mul {c : ℝ} (hc : 0 < c) :
    Integrable (fun u : ℝ ↦ exp (-(c * |u|))) := by
  rw [← integrableOn_univ, show (univ : Set ℝ) = Iic 0 ∪ Ioi 0 from Iic_union_Ioi.symm]
  exact ((integrableOn_exp_mul_Iic hc 0).congr_fun (fun x hx ↦ by rw [abs_of_nonpos hx]; ring_nf)
    measurableSet_Iic).union ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0).congr_fun
      (fun x hx ↦ by rw [abs_of_pos hx]; ring_nf) measurableSet_Ioi)
private lemma integrable_sigmoidKernel {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    Integrable (sigmoidKernel η δ) := by
  have hc : Continuous (sigmoidKernel η δ) := ((continuous_sigmoid.comp (by fun_prop)).sub
    (continuous_sigmoid.comp (by fun_prop))).div_const _
  refine ((integrable_exp_neg_abs_mul (inv_pos.mpr hη)).const_mul
    (δ⁻¹ * exp (δ / η))).mono' hc.aestronglyMeasurable (Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_eq_abs]; refine le_trans (abs_sigmoidKernel_le hη hδ u) (le_of_eq ?_)
  rw [show -(|u| - δ) / η = δ / η + -(η⁻¹ * |u|) by field_simp [hη.ne']; ring, Real.exp_add]; ring
private lemma norm_cexp_two_pi_I (x y : ℝ) :
    ‖Complex.exp (2 * (π : ℂ) * I * (x : ℂ) * (y : ℂ))‖ = 1 := by rw [Complex.norm_exp]; simp
private lemma norm_cexp_two_pi_I_mul (x y z : ℝ) :
    ‖Complex.exp (2 * (π : ℂ) * I * (x : ℂ) * ((y : ℂ) * (z : ℂ)))‖ = 1 := by
  rw [Complex.norm_exp]; simp
private lemma norm_cexp_two_pi_I_int (x : ℝ) (n : ℤ) (z : ℝ) :
    ‖Complex.exp (2 * (π : ℂ) * I * (x : ℂ) * ((n : ℂ) * (z : ℂ)))‖ = 1 := by
  rw [Complex.norm_exp]; simp
private lemma continuous_sum_finset {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℂ}
    (hF : ∀ i ∈ s, Continuous (F i)) : Continuous fun x : ℝ ↦ ∑ i ∈ s, F i x := by
  classical induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    convert (hF a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)) using 1; ext x; simp [Finset.sum_insert ha]
private lemma integrable_fourier_mul {F : ℝ → ℂ} (hF : Integrable F) (ξ : ℝ) :
    Integrable (fun x : ℝ ↦ Complex.exp (↑(-2 * π * x * ξ) * I) • F x) :=
  hF.norm.mono' ((by fun_prop : Continuous fun x : ℝ ↦
    Complex.exp (↑(-2 * π * x * ξ) * I)).aestronglyMeasurable.smul hF.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ by
      rw [smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])
private lemma integrable_Ico_one (d : ℝ) :
    Integrable (fun x : ℝ ↦ (Ico (-d) d).indicator (fun _ ↦ (1 : ℂ)) x) :=
  (integrableOn_const (hs := measure_Ico_lt_top.ne) (C := (1 : ℂ))).integrable_indicator
    measurableSet_Ico
private lemma integrable_Ioi_cexp_mul {c : ℂ} (hc : c.re < 0) :
    IntegrableOn (fun x : ℝ ↦ Complex.exp (c * (x : ℂ))) (Ioi 0) :=
  (integrableOn_exp_mul_Ioi hc 0).mono' (by fun_prop : Continuous fun x : ℝ ↦
    Complex.exp (c * (x : ℂ))).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by rw [Complex.norm_exp]; simp [mul_comm])
private lemma integral_Ioi_cexp_mul {c : ℂ} (hc : c.re < 0) :
    ∫ x in Ioi (0 : ℝ), Complex.exp (c * (x : ℂ)) = -c⁻¹ := by
  have hc0 : c ≠ 0 := fun h ↦ by simp [h] at hc
  have hd : ∀ x ∈ Ici (0 : ℝ), HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)) / c)
      (Complex.exp (c * (x : ℂ))) x := fun x _ ↦ by
    simpa [Function.comp_def, mul_div_cancel_right₀ _ hc0] using
      ((Complex.hasDerivAt_exp (c * (x : ℂ))).comp x
        ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c)).div_const c
  have ht : Tendsto (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)) / c) atTop (𝓝 0) :=
    squeeze_zero_norm (fun t ↦ by rw [norm_div, Complex.norm_exp, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero])
      (by simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg hc)).div_const ‖c‖)
  simpa using integral_Ioi_of_hasDerivAt_of_tendsto' hd (integrable_Ioi_cexp_mul hc) ht
private noncomputable def sigmoidStep (x : ℝ) : ℝ := if 0 ≤ x then sigmoid x - 1 else sigmoid x
private lemma integrable_sigmoidStep : Integrable (fun x : ℝ ↦ (sigmoidStep x : ℂ)) := by
  have hm : AEStronglyMeasurable (fun x : ℝ ↦ (sigmoidStep x : ℂ)) :=
    (Measurable.ite measurableSet_Ici (continuous_sigmoid.measurable.sub measurable_const)
      continuous_sigmoid.measurable).complex_ofReal.aestronglyMeasurable
  refine (integrable_exp_neg_abs_mul one_pos).mono' hm (Eventually.of_forall fun x ↦ ?_)
  rw [Complex.norm_real, Real.norm_eq_abs, one_mul]; simp only [sigmoidStep]; split_ifs with hx
  · rw [abs_of_nonpos (by linarith [Real.sigmoid_le_one x]), neg_sub, abs_of_nonneg hx]
    have := sigmoid_le_exp (-x); rw [Real.sigmoid_neg] at this; linarith
  · rw [abs_of_nonneg (Real.sigmoid_nonneg x), abs_of_neg (not_le.mp hx), neg_neg]
    exact sigmoid_le_exp x
private lemma two_mul_sigmoidKernel_unit_eq {d : ℝ} (hd : 0 < d) (x : ℝ) :
    (2 * (d : ℂ)) * (sigmoidKernel 1 d x : ℂ) = (sigmoidStep (x + d) : ℂ) -
      (sigmoidStep (x - d) : ℂ) + (Ico (-d) d).indicator (fun _ ↦ (1 : ℂ)) x := by
  have hker : (2 * (d : ℂ)) * (sigmoidKernel 1 d x : ℂ) =
      (sigmoid (x + d) : ℂ) - (sigmoid (x - d) : ℂ) := by
    simp only [sigmoidKernel_def,
      div_one]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hd.ne']
  have hiff : (-d ≤ x ∧ x < d) ↔ (0 ≤ x + d ∧ ¬0 ≤ x - d) :=
    ⟨fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩⟩
  rw [hker]; by_cases h1 : 0 ≤ x + d <;> by_cases h2 : 0 ≤ x - d
  · simp [sigmoidStep, indicator, mem_Ico, hiff, h1, h2]
  · simp [sigmoidStep, indicator, mem_Ico, hiff, h1, h2]; ring
  · linarith
  · simp [sigmoidStep, indicator, mem_Ico, hiff, h1, h2]
private lemma fourierIntegral_sigmoidStep_Ioi (ξ : ℝ) :
    let z : ℂ := 2 * (π : ℂ) * I * (ξ : ℂ)
    𝓕 (fun x : ℝ ↦ (sigmoidStep x : ℂ)) ξ = ∫ x in Ioi (0 : ℝ),
      (Complex.exp (z * (x : ℂ)) - Complex.exp (-z * (x : ℂ))) *
        ((exp (-x) / (1 + exp (-x)) : ℝ) : ℂ) := by
  intro z; set F : ℝ → ℂ := fun x ↦ Complex.exp (-z * (x : ℂ)) * (sigmoidStep x : ℂ)
  have hint_f : Integrable F := (integrable_fourier_mul integrable_sigmoidStep ξ).congr
    (Eventually.of_forall fun x ↦ by simp only [F, smul_eq_mul, z]; congr 2; push_cast; ring)
  have hsp := (integral_add_compl (measurableSet_Iic (a := (0 : ℝ))) hint_f).symm
  rw [compl_Iic] at hsp
  have hIic : ∫ x in Iic (0 : ℝ), F x = ∫ x in Ioi (0 : ℝ), F (-x) := by
    have hneg := Measure.integral_comp_mul_left (fun x : ℝ ↦ (Iio (0 : ℝ)).indicator F x) (-1)
    simp only [inv_neg, inv_one, abs_neg, abs_one, one_smul, neg_one_mul] at hneg
    rw [setIntegral_congr_set Iio_ae_eq_Iic.symm, ← integral_indicator measurableSet_Iio,
      ← hneg, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); by_cases hx : 0 < x
    · have h1 : -x ∈ Iio (0 : ℝ) := neg_lt_zero.mpr hx
      simp [indicator_of_mem h1, indicator_of_mem (mem_Ioi.mpr hx)]
    · have h1 : -x ∉ Iio (0 : ℝ) := fun h ↦ hx (neg_lt_zero.mp h)
      have h2 : x ∉ Ioi (0 : ℝ) := hx; simp [indicator_of_notMem h1, indicator_of_notMem h2]
  rw [Real.fourier_real_eq_integral_exp_smul, show (∫ x : ℝ, Complex.exp (↑(-2 * π * x * ξ) * I) •
      (sigmoidStep x : ℂ)) = ∫ x : ℝ, F x from integral_congr_ae (Eventually.of_forall fun x ↦ by
        simp only [F, smul_eq_mul, z]; congr 2; push_cast; ring),
    hsp, hIic, ← integral_add hint_f.comp_neg.integrableOn hint_f.integrableOn]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  have hx' : ¬(0 : ℝ) ≤ -x := not_le.mpr (neg_lt_zero.mpr hx)
  simp only [F, sigmoidStep, hx', le_of_lt hx, ↓reduceIte, Real.sigmoid_def, neg_neg,
    Complex.ofReal_neg, mul_neg, neg_mul]
  have h1 : (1 + exp x)⁻¹ = exp (-x) / (1 + exp (-x)) := by
    have he : exp x * exp (-x) = 1 := by rw [← Real.exp_add]; simp
    field_simp [(by positivity : 1 + exp x ≠ 0), (by positivity : 1 + exp (-x) ≠ 0)]; linarith
  have h2 : (1 + exp (-x))⁻¹ - 1 = -(exp (-x) / (1 + exp (-x))) := by
    field_simp [(by positivity : 1 + exp (-x) ≠ 0)]; ring
  rw [show (((1 + exp x)⁻¹ : ℝ) : ℂ) = ((exp (-x) / (1 + exp (-x)) : ℝ) : ℂ) by exact_mod_cast h1,
    show (((1 + exp (-x))⁻¹ - 1 : ℝ) : ℂ) = -((exp (-x) / (1 + exp (-x)) : ℝ) : ℂ) by
      exact_mod_cast h2]; ring
private lemma fourierIntegral_sigmoidStep_ne_zero {ξ : ℝ} (hξ : ξ ≠ 0) :
    let z : ℂ := 2 * (π : ℂ) * I * (ξ : ℂ)
    𝓕 (fun x : ℝ ↦ (sigmoidStep x : ℂ)) ξ = (π : ℂ) / (I * (sinh (2 * π ^ 2 * ξ) : ℂ)) - 1 / z := by
  intro z
  have hz_im : ∀ (α c : ℝ), α ≠ 0 → (α : ℂ) * z + (c : ℂ) ≠ 0 := fun α c hα h0 ↦ by
    have := congr_arg Complex.im h0; simp [z] at this; exact this.elim hα hξ
  have hz0 : z ≠ 0 := by simpa using hz_im 1 0 one_ne_zero
  set g : ℕ → ℝ → ℂ := fun k x ↦ (Complex.exp (z * (x : ℂ)) - Complex.exp (-z * (x : ℂ))) *
    ((-1 : ℂ) ^ k * Complex.exp (-((k + 1 : ℕ) : ℂ) * (x : ℂ)))
  have hgeom : ∀ (x : ℝ) (M : ℕ), ∑ k ∈ Finset.range (2 * M),
      (-1 : ℂ) ^ k * Complex.exp (-((k + 1 : ℕ) : ℂ) * (x : ℂ)) =
      ((exp (-x) * ((1 - (-exp (-x)) ^ (2 * M)) / (1 + exp (-x))) : ℝ) : ℂ) := fun x M ↦ by
    set r := exp (-x)
    have hR : ∑ k ∈ Finset.range (2 * M), (-1 : ℝ) ^ k * exp (-((k + 1 : ℕ) : ℝ) * x) =
        r * ((1 - (-r) ^ (2 * M)) / (1 + r)) := by
      rw [show (1 - (-r) ^ (2 * M)) / (1 + r) = ((-r) ^ (2 * M) - 1) / (-r - 1) by
          field_simp [(by positivity : 1 + r ≠ 0), (by linarith [Real.exp_pos (-x)] : -r - 1 ≠ 0)]
          ring, ← geom_sum_eq (x := -r) (by linarith [Real.exp_pos (-x)]) (2 * M), Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [neg_eq_neg_one_mul r, mul_pow, ← Real.exp_nat_mul, ← mul_assoc, mul_comm r, mul_assoc,
        ← Real.exp_add]; congr 2; push_cast; ring
    rw [← hR]; push_cast; exact Finset.sum_congr rfl fun _ _ ↦ rfl
  have hps_lim : Tendsto (fun M : ℕ ↦ ∫ x in Ioi (0 : ℝ), ∑ k ∈ Finset.range (2 * M), g k x) atTop
      (𝓝 (𝓕 (fun x : ℝ ↦ (sigmoidStep x : ℂ)) ξ)) := by
    rw [fourierIntegral_sigmoidStep_Ioi]
    refine tendsto_integral_of_dominated_convergence (fun x : ℝ ↦ 4 * exp (-x))
      (fun M ↦ (continuous_sum_finset _ fun k _ ↦ by fun_prop).aestronglyMeasurable)
      (((integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).congr_fun
        (fun x _ ↦ by rw [neg_one_mul]) measurableSet_Ioi).const_mul 4)
      (fun M ↦ (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx ↦ ?_))
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx ↦ ?_))
    · rw [← Finset.mul_sum, norm_mul, hgeom, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_pos (Real.exp_pos (-x)), abs_div, abs_of_pos (by positivity : 0 < 1 + exp (-x))]
      have h1 : ‖Complex.exp (z * (x : ℂ)) - Complex.exp (-z * (x : ℂ))‖ ≤ 2 := by
        have hb : ‖Complex.exp (-z * (x : ℂ))‖ = 1 := by
          simpa [z, mul_neg, neg_mul] using norm_cexp_two_pi_I (-ξ) x
        linarith [norm_sub_le (Complex.exp (z * (x : ℂ))) (Complex.exp (-z * (x : ℂ))),
          norm_cexp_two_pi_I ξ x]
      have hpow : |1 - (-exp (-x)) ^ (2 * M)| ≤ 2 := by
        have h2 : |(-exp (-x)) ^ (2 * M)| ≤ 1 := by
          rw [abs_pow, abs_neg, abs_of_pos (Real.exp_pos _)]
          exact pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr
            (by linarith [mem_Ioi.mp hx]))
        linarith [abs_sub (1 : ℝ) ((-exp (-x)) ^ (2 * M)), abs_one (α := ℝ)]
      have hdiv : |1 - (-exp (-x)) ^ (2 * M)| / (1 + exp (-x)) ≤ 2 :=
        (div_le_iff₀ (by positivity)).mpr (by linarith [Real.exp_pos (-x)])
      have h2 := mul_le_mul_of_nonneg_left hdiv (Real.exp_pos (-x)).le
      have hm := mul_le_mul h1 h2 (by positivity) (by norm_num); linarith
    · have hp : Tendsto (fun M : ℕ ↦ (-exp (-x)) ^ (2 * M)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by
          rw [Real.norm_eq_abs, abs_neg, abs_of_pos (Real.exp_pos _)]
          exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mem_Ioi.mp hx)))).comp
          (tendsto_atTop_mono (fun n : ℕ ↦ Nat.le_mul_of_pos_left n (by omega : 0 < 2)) tendsto_id)
      have hlimR : Tendsto (fun M : ℕ ↦ exp (-x) * ((1 - (-exp (-x)) ^ (2 * M)) / (1 + exp (-x))))
          atTop (𝓝 (exp (-x) / (1 + exp (-x)))) := by
        simpa [sub_zero, one_div, div_eq_mul_inv] using
          ((((tendsto_const_nhds (x := (1 : ℝ))).sub hp).div_const (1 + exp (-x))).const_mul _)
      exact ((Complex.continuous_ofReal.continuousAt.tendsto.comp hlimR).congr
        fun M ↦ (hgeom x M).symm).const_mul _ |>.congr fun M ↦ Finset.mul_sum ..
  have hz_ic : z ∈ Complex.integerComplement := Complex.mem_integerComplement_iff.mpr fun ⟨n, hn⟩ ↦
    hz_im 1 (-n) one_ne_zero (by push_cast; linear_combination -hn)
  have hz2_ic : z / 2 ∈ Complex.integerComplement := Complex.mem_integerComplement_iff.mpr
    fun ⟨n, hn⟩ ↦ hz_im (1 / 2) (-n) (by norm_num) (by push_cast; linear_combination -hn)
  have hg_eq : ∀ (k : ℕ) (x : ℝ), g k x = (-1 : ℂ) ^ k *
      (Complex.exp ((z - ((k + 1 : ℕ) : ℂ)) * (x : ℂ)) -
        Complex.exp ((-z - ((k + 1 : ℕ) : ℂ)) * (x : ℂ))) := fun k x ↦ by
    simp only [g]; rw [sub_mul, mul_sub]
    rw [show Complex.exp (z * (x : ℂ)) * ((-1 : ℂ) ^ k * Complex.exp (-((k + 1 : ℕ) : ℂ) *
          (x : ℂ))) = (-1 : ℂ) ^ k * Complex.exp ((z - ((k + 1 : ℕ) : ℂ)) * (x : ℂ)) by
        rw [mul_left_comm, ← Complex.exp_add]; congr 2; ring,
      show Complex.exp (-z * (x : ℂ)) * ((-1 : ℂ) ^ k * Complex.exp (-((k + 1 : ℕ) : ℂ) *
          (x : ℂ))) = (-1 : ℂ) ^ k * Complex.exp ((-z - ((k + 1 : ℕ) : ℂ)) * (x : ℂ)) by
        rw [mul_left_comm, ← Complex.exp_add]; congr 2; ring]
  have hg_int : ∀ k : ℕ, IntegrableOn (g k) (Ioi 0) := fun k ↦
    (((integrable_Ioi_cexp_mul (by simp [z]; linarith)).sub
      (integrable_Ioi_cexp_mul (by simp [z]; linarith))).const_mul ((-1 : ℂ) ^ k)).congr
      (Eventually.of_forall fun x ↦ (hg_eq k x).symm)
  have hterm : ∀ k : ℕ, ∫ x in Ioi (0 : ℝ), g k x = -((-1 : ℂ) ^ k * cotTerm z k) := fun k ↦ by
    have hre1 : (z - ((k + 1 : ℕ) : ℂ)).re < 0 := by simp [z]; linarith
    have hre2 : (-z - ((k + 1 : ℕ) : ℂ)).re < 0 := by simp [z]; linarith
    rw [setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ hg_eq k x, integral_const_mul,
      integral_sub (integrable_Ioi_cexp_mul hre1) (integrable_Ioi_cexp_mul hre2),
      integral_Ioi_cexp_mul hre1, integral_Ioi_cexp_mul hre2, cotTerm_identity hz_ic k]
    have h1 : z - ((k : ℂ) + 1) ≠ 0 := by
      simpa [sub_eq_add_neg] using hz_im 1 (-((k : ℝ) + 1)) one_ne_zero
    have h2 : z + ((k : ℂ) + 1) ≠ 0 := by simpa using hz_im 1 ((k : ℝ) + 1) one_ne_zero
    rw [show (-z - ((k + 1 : ℕ) : ℂ)) = -(z + ((k : ℂ) + 1)) by push_cast; ring, inv_neg, neg_neg]
    push_cast; field_simp [h1, h2]; ring
  have hcot_even : ∀ m : ℕ, cotTerm (z / 2) m = 2 * cotTerm z (2 * m + 1) := fun m ↦ by
    rw [cotTerm_identity hz2_ic m, cotTerm_identity hz_ic (2 * m + 1)]
    have h12 : (z + (2 * (m : ℂ) + 1 + 1)) * (z - (2 * (m : ℂ) + 1 + 1)) ≠ 0 :=
      mul_ne_zero (by convert hz_im 1 (2 * (m : ℝ) + 2) one_ne_zero using 1; push_cast; ring)
        (by convert hz_im 1 (-(2 * (m : ℝ) + 2)) one_ne_zero using 1; push_cast; ring)
    push_cast; rw [show (z / 2 + ((m : ℂ) + 1)) * (z / 2 - ((m : ℂ) + 1)) =
      (z + (2 * (m : ℂ) + 1 + 1)) * (z - (2 * (m : ℂ) + 1 + 1)) / 4 by ring]
    field_simp [h12]; ring
  have hfin_alt : ∀ M : ℕ, (∫ x in Ioi (0 : ℝ), ∑ k ∈ Finset.range (2 * M), g k x) =
      -((∑ k ∈ Finset.range (2 * M), cotTerm z k) - ∑ m ∈ Finset.range M, cotTerm (z / 2) m) := by
    have hint_s : ∀ n : ℕ, IntegrableOn (fun x ↦ ∑ k ∈ Finset.range n, g k x) (Ioi 0) := by
      intro n; induction n with
      | zero => simp
      | succ n ih => simp_rw [Finset.sum_range_succ]; exact Integrable.add ih (hg_int n)
    intro M; induction M with
    | zero => simp
    | succ M ih =>
      rw [show 2 * (M + 1) = 2 * M + 1 + 1 by omega]; simp_rw [Finset.sum_range_succ]
      have hs1 : IntegrableOn (fun x ↦ ∑ k ∈ Finset.range (2 * M), g k x + g (2 * M) x) (Ioi 0) :=
        Integrable.add (hint_s (2 * M)) (hg_int (2 * M))
      rw [integral_add hs1 (hg_int (2 * M + 1)), integral_add (hint_s (2 * M)) (hg_int (2 * M)),
        ih, hterm (2 * M), hterm (2 * M + 1), hcot_even M]
      have hp1 : (-1 : ℂ) ^ (2 * M) = 1 := by rw [pow_mul]; norm_num
      have hp2 : (-1 : ℂ) ^ (2 * M + 1) = -1 := by rw [pow_succ, hp1]; ring
      rw [hp1, hp2]; ring
  have hcot_lim := (((tendsto_logDeriv_euler_cot_sub hz_ic).comp
    (tendsto_atTop_mono (fun n : ℕ ↦ Nat.le_mul_of_pos_left n (by omega : 0 < 2)) tendsto_id)).sub
    (tendsto_logDeriv_euler_cot_sub hz2_ic)).neg
  set w : ℂ := -(2 * (π : ℂ) ^ 2 * (ξ : ℂ))
  have hsh_eq : (sinh (2 * π ^ 2 * ξ) : ℂ) = ((Complex.exp w)⁻¹ - Complex.exp w) / 2 := by
    rw [Real.sinh_eq]; push_cast; rw [show (2 * (π : ℂ) ^ 2 * (ξ : ℂ)) = -w by simp only [w]; ring,
      Complex.exp_neg, neg_neg]
  have hsh0 : ((Complex.exp w)⁻¹ - Complex.exp w) / 2 ≠ 0 := by
    rw [← hsh_eq]; exact Complex.ofReal_ne_zero.mpr
      (Real.sinh_eq_zero.not.mpr (mul_ne_zero (by positivity) hξ))
  rw [tendsto_nhds_unique (hps_lim.congr hfin_alt) hcot_lim, Complex.cot_eq_exp_ratio,
    Complex.cot_eq_exp_ratio, show 2 * I * ((π : ℂ) * (z / 2)) = w by
      simp only [z, w]; linear_combination (2 * (π : ℂ) ^ 2 * (ξ : ℂ)) * Complex.I_sq,
    show 2 * I * ((π : ℂ) * z) = w + w by
      simp only [z, w]; linear_combination (4 * (π : ℂ) ^ 2 * (ξ : ℂ)) * Complex.I_sq,
    Complex.exp_add, ← sq, hsh_eq]
  generalize hE : Complex.exp w = E at hsh0 ⊢
  have hE0 : E ≠ 0 := by rw [← hE]; exact Complex.exp_ne_zero w
  have hE_ne1 : 1 - E ≠ 0 := fun h0 ↦ by
    have h2 : exp (-(2 * π ^ 2 * ξ)) = 1 := Complex.ofReal_injective (by
      rw [Complex.ofReal_exp, Complex.ofReal_one]; push_cast; rw [show -(2 * (π : ℂ) ^ 2 * (ξ : ℂ))
        = w by rfl, hE]; linear_combination -h0)
    have h3 : -(2 * π ^ 2 * ξ) = 0 := Real.exp_injective (by simpa using h2)
    have hpos : 0 < 2 * π ^ 2 := by positivity
    exact hξ (by nlinarith)
  have h1mE2 : 1 - E ^ 2 ≠ 0 := fun h0 ↦ by apply hsh0; field_simp [hE0]; simpa using h0
  field_simp [hz0, Complex.I_ne_zero, hE_ne1, h1mE2, hE0, hsh0]; ring_nf
private lemma fourierIntegral_sigmoidKernel_unit_ne_zero {δ ξ : ℝ} (hδ : 0 < δ) (hξ : ξ ≠ 0) :
    𝓕 (fun u : ℝ ↦ (sigmoidKernel 1 δ u : ℂ)) ξ = (sigmoidKernelHat 1 δ ξ : ℂ) := by
  set z : ℂ := 2 * (π : ℂ) * I * (ξ : ℂ)
  have hz0 : z ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.mpr hξ)
  have hshift : ∀ c : ℝ, 𝓕 (fun x : ℝ ↦ (sigmoidStep (x + c) : ℂ)) ξ =
      Complex.exp (z * (c : ℂ)) * 𝓕 (fun x : ℝ ↦ (sigmoidStep x : ℂ)) ξ := fun c ↦ by
    simp_rw [Real.fourier_real_eq_integral_exp_smul]
    rw [← integral_add_right_eq_self _ (-c), ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); dsimp only
    rw [show x + -c + c = x by ring]; simp only [smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
    congr 2; simp only [z]; push_cast; ring
  have hbox : 𝓕 (fun x : ℝ ↦ (Ico (-δ) δ).indicator (fun _ ↦ (1 : ℂ)) x) ξ =
      (Complex.exp (z * (δ : ℂ)) - Complex.exp (-(z * (δ : ℂ)))) / z := by
    rw [Real.fourier_real_eq_integral_exp_smul, show (∫ x : ℝ, Complex.exp (↑(-2 * π * x * ξ) * I) •
        (Ico (-δ) δ).indicator (fun _ ↦ (1 : ℂ)) x) = ∫ x in Ioc (-δ) δ, Complex.exp (-z * (x : ℂ))
      by rw [← integral_Ico_eq_integral_Ioc, ← integral_indicator measurableSet_Ico]
         refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); by_cases hx : x ∈ Ico (-δ) δ
         · simp only [indicator_of_mem hx, smul_eq_mul, mul_one, z]; congr 1; push_cast; ring
         · simp [indicator_of_notMem hx], ← intervalIntegral.integral_of_le (by linarith : -δ ≤ δ)]
    have hd : ∀ x ∈ uIcc (-δ) δ, HasDerivAt (fun t : ℝ ↦ -Complex.exp (-z * (t : ℂ)) / z)
        (Complex.exp (-z * (x : ℂ))) x := fun x _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)))
          (Complex.exp (-z * (x : ℂ)) * (-z)) x := by
        simpa [Function.comp_def] using (Complex.hasDerivAt_exp (-z * (x : ℂ))).comp x
          ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-z))
      convert (h1.neg).div_const z using 1; field_simp [hz0]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (-z * (x : ℂ))).intervalIntegrable _ _)]
    push_cast; rw [show -z * -(δ : ℂ) = z * (δ : ℂ) by ring, show -z * (δ : ℂ) = -(z * (δ : ℂ)) by
      ring]; ring
  have hi1 := integrable_fourier_mul (integrable_sigmoidStep.comp_add_right δ) ξ
  have hi2 : Integrable (fun x : ℝ ↦ Complex.exp (↑(-2 * π * x * ξ) * I) •
      (sigmoidStep (x - δ) : ℂ)) := by
    simpa [sub_eq_add_neg] using
      integrable_fourier_mul (integrable_sigmoidStep.comp_add_right (-δ)) ξ
  have hi12 : Integrable (fun x : ℝ ↦ Complex.exp (↑(-2 * π * x * ξ) * I) •
      (sigmoidStep (x + δ) : ℂ) - Complex.exp (↑(-2 * π * x * ξ) * I) •
      (sigmoidStep (x - δ) : ℂ)) := hi1.sub hi2
  have hF_sig : (2 * (δ : ℂ)) * 𝓕 (fun u : ℝ ↦ (sigmoidKernel 1 δ u : ℂ)) ξ =
      (Complex.exp (z * (δ : ℂ)) - Complex.exp (-(z * (δ : ℂ)))) *
        ((π : ℂ) / (I * (sinh (2 * π ^ 2 * ξ) : ℂ))) := by
    calc (2 * (δ : ℂ)) * 𝓕 (fun u : ℝ ↦ (sigmoidKernel 1 δ u : ℂ)) ξ
        = ∫ x : ℝ, Complex.exp (↑(-2 * π * x * ξ) * I) •
            ((2 * (δ : ℂ)) * (sigmoidKernel 1 δ x : ℂ)) := by
          rw [Real.fourier_real_eq_integral_exp_smul, ← integral_const_mul]
          exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [smul_eq_mul]; ring)
      _ = 𝓕 (fun x : ℝ ↦ (sigmoidStep (x + δ) : ℂ)) ξ -
            𝓕 (fun x : ℝ ↦ (sigmoidStep (x - δ) : ℂ)) ξ +
            𝓕 (fun x : ℝ ↦ (Ico (-δ) δ).indicator (fun _ ↦ (1 : ℂ)) x) ξ := by
          simp_rw [two_mul_sigmoidKernel_unit_eq hδ, smul_add, smul_sub,
            Real.fourier_real_eq_integral_exp_smul]
          rw [integral_add hi12 (integrable_fourier_mul (integrable_Ico_one δ) ξ),
            integral_sub hi1 hi2]
      _ = (Complex.exp (z * (δ : ℂ)) - Complex.exp (-(z * (δ : ℂ)))) *
            (𝓕 (fun x : ℝ ↦ (sigmoidStep x : ℂ)) ξ + 1 / z) := by
          have hs2 := hshift (-δ); simp only [← sub_eq_add_neg, Complex.ofReal_neg, mul_neg] at hs2
          rw [hshift δ, hs2, hbox]; ring
      _ = _ := by rw [fourierIntegral_sigmoidStep_ne_zero hξ, sub_add_cancel]
  have hsin : Complex.exp (z * (δ : ℂ)) - Complex.exp (-(z * (δ : ℂ))) =
      2 * I * (sin (2 * π * δ * ξ) : ℂ) := by
    rw [Complex.ofReal_sin, Complex.sin]; push_cast
    rw [show z * (δ : ℂ) = 2 * (π : ℂ) * (δ : ℂ) * (ξ : ℂ) * I by simp only [z]; ring,
      show -(2 * (π : ℂ) * (δ : ℂ) * (ξ : ℂ) * I) = -(2 * (π : ℂ) * (δ : ℂ) * (ξ : ℂ)) * I by ring]
    linear_combination (Complex.exp (2 * (π : ℂ) * (δ : ℂ) * (ξ : ℂ) * I) -
      Complex.exp (-(2 * (π : ℂ) * (δ : ℂ) * (ξ : ℂ)) * I)) * Complex.I_sq
  have hsh0 : (sinh (2 * π ^ 2 * ξ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sinh_eq_zero.not.mpr (mul_ne_zero (by positivity) hξ))
  have h2δ0 : (2 * (δ : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hδ.ne')
  apply mul_left_cancel₀ h2δ0
  rw [hF_sig, hsin, sigmoidKernelHat_def, sincPi_def, sigmoidDerivHat_def]
  have h2pd : 2 * π * δ * ξ ≠ 0 := mul_ne_zero (by positivity) hξ
  simp only [h2pd, hξ, ↓reduceIte, one_mul]; push_cast
  field_simp [Complex.I_ne_zero, hsh0, h2δ0, Complex.ofReal_ne_zero.mpr hδ.ne',
    Complex.ofReal_ne_zero.mpr hξ, Complex.ofReal_ne_zero.mpr Real.pi_pos.ne']

/-- Explicit Fourier transform of `sigmoidKernel η δ`. -/
theorem fourierIntegral_sigmoidKernel {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) (ξ : ℝ) :
    𝓕 (fun u : ℝ ↦ (sigmoidKernel η δ u : ℂ)) ξ = (sigmoidKernelHat η δ ξ : ℂ) := by
  set d : ℝ := δ / η; have hd : 0 < d := div_pos hδ hη
  have hF_scale : 𝓕 (fun u : ℝ ↦ (sigmoidKernel η δ u : ℂ)) ξ =
      𝓕 (fun v : ℝ ↦ (sigmoidKernel 1 d v : ℂ)) (η * ξ) := by
    simp_rw [Real.fourier_real_eq_integral_exp_smul]
    have hsub := Measure.integral_comp_mul_left (fun u : ℝ ↦
      Complex.exp (↑(-2 * π * u * ξ) * I) • (sigmoidKernel η δ u : ℂ)) η
    rw [abs_of_pos (inv_pos.mpr hη)] at hsub
    rw [show (∫ u : ℝ, Complex.exp (↑(-2 * π * u * ξ) * I) • (sigmoidKernel η δ u : ℂ)) =
        η • ∫ v : ℝ, Complex.exp (↑(-2 * π * (η * v) * ξ) * I) • (sigmoidKernel η δ (η * v) : ℂ) by
      rw [hsub, ← mul_smul, mul_inv_cancel₀ hη.ne', one_smul], ← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    have hsc : sigmoidKernel η δ (η * v) = η⁻¹ * sigmoidKernel 1 d v := by
      simp only [sigmoidKernel_def, d, div_one]; field_simp [hη.ne', hδ.ne']
    dsimp only; rw [hsc]; simp only [smul_eq_mul, Complex.real_smul]; push_cast
    rw [show -2 * (π : ℂ) * ((η : ℂ) * (v : ℂ)) * (ξ : ℂ) =
      -2 * (π : ℂ) * (v : ℂ) * ((η : ℂ) * (ξ : ℂ)) by ring]
    field_simp [Complex.ofReal_ne_zero.mpr hη.ne']
  rw [hF_scale, show sigmoidKernelHat η δ ξ = sigmoidKernelHat 1 d (η * ξ) by
    simp only [sigmoidKernelHat_def, d, one_mul]; congr 2; field_simp [hη.ne']]
  by_cases hξ : η * ξ = 0
  · rw [hξ, sigmoidKernelHat_def, mul_zero, one_mul, sincPi_zero, sigmoidDerivHat_zero, one_mul,
      Complex.ofReal_one, Real.fourier_real_eq_integral_exp_smul]
    simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul]
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hd.ne') :
      2 * (d : ℂ) ≠ 0)
    rw [← integral_const_mul, mul_one]; simp_rw [two_mul_sigmoidKernel_unit_eq hd]
    have hi1 := integrable_sigmoidStep.comp_add_right d
    have hi2 : Integrable (fun v : ℝ ↦ (sigmoidStep (v - d) : ℂ)) := by
      simpa [sub_eq_add_neg] using integrable_sigmoidStep.comp_add_right (-d)
    have hi12 : Integrable (fun v : ℝ ↦ (sigmoidStep (v + d) : ℂ) - (sigmoidStep (v - d) : ℂ)) :=
      hi1.sub hi2
    rw [integral_add hi12 (integrable_Ico_one d), integral_sub hi1 hi2,
      integral_add_right_eq_self (fun v : ℝ ↦ (sigmoidStep v : ℂ)) d,
      show (∫ v : ℝ, (sigmoidStep (v - d) : ℂ)) = ∫ v : ℝ, (sigmoidStep v : ℂ) by
        simpa [sub_eq_add_neg] using integral_add_right_eq_self
          (fun v : ℝ ↦ (sigmoidStep v : ℂ)) (-d),
      sub_self, zero_add, integral_indicator_const _ measurableSet_Ico, Measure.real,
      Real.volume_Ico, ENNReal.toReal_ofReal (by linarith), Complex.real_smul, mul_one]
    push_cast; ring
  · exact fourierIntegral_sigmoidKernel_unit_ne_zero hd hξ

/-! ### Section 3: Poisson Summation for Modulated Sigmoid-Window Translates -/

/-- Poisson summation for modulated lattice translates of `sigmoidKernel`. -/
theorem poisson_sigmoidKernel_exp {η δ h : ℝ} (hη : 0 < η) (hδ : 0 < δ) (hh : 0 < h) (ξ t : ℝ) :
    (∑' n : ℤ, (h : ℂ) * Complex.exp (2 * π * I * ξ * (n * h)) *
        (sigmoidKernel η δ (t - n * h) : ℂ)) =
    ∑' m : ℤ, (sigmoidKernelHat η δ (ξ + m / h) : ℂ) *
      Complex.exp (2 * π * I * (ξ + m / h) * t) := by
  set f : ℝ → ℂ := fun y ↦ (h : ℂ) * eC (2 * (π : ℂ) * I * (ξ : ℂ) * ((y : ℂ) * (h : ℂ))) *
    (sigmoidKernel η δ (t - y * h) : ℂ)
  have hf_cont : Continuous f :=
    (continuous_const.mul (Complex.continuous_exp.comp (by fun_prop))).mul
    (Complex.continuous_ofReal.comp (((continuous_sigmoid.comp (by fun_prop)).sub
      (continuous_sigmoid.comp (by fun_prop))).div_const _))
  have hf_fourier : ∀ m : ℝ, 𝓕 f m = (sigmoidKernelHat η δ (ξ - m / h) : ℂ) *
      eC (2 * (π : ℂ) * I * ((ξ - m / h : ℝ) : ℂ) * (t : ℂ)) := fun m ↦ by
    rw [← fourierIntegral_sigmoidKernel hη hδ (ξ - m / h), Real.fourier_real_eq_integral_exp_smul,
      Real.fourier_real_eq_integral_exp_smul, ← integral_mul_const]
    set φ : ℝ → ℂ := fun u ↦ eC (↑(-2 * π * u * (ξ - m / h)) * I) • (sigmoidKernel η δ u : ℂ) *
      eC (2 * (π : ℂ) * I * ((ξ - m / h : ℝ) : ℂ) * (t : ℂ))
    have h2 : ∫ y : ℝ, φ (t - y * h) = h⁻¹ • ∫ u : ℝ, φ u := by
      rw [show h⁻¹ = |(-h)⁻¹| by rw [inv_neg, abs_neg, abs_of_pos (inv_pos.mpr hh)],
        ← Measure.integral_comp_mul_left φ (-h), ← integral_add_right_eq_self (fun y ↦ φ ((-h) * y))
        (-t / h)]
      exact integral_congr_ae (Eventually.of_forall fun y ↦ by
        dsimp only; congr 1; field_simp [hh.ne']; ring)
    rw [show (∫ u : ℝ, φ u) = h • ∫ y : ℝ, φ (t - y * h) by
      rw [h2, ← mul_smul, mul_inv_cancel₀ hh.ne', one_smul], ← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_); simp only [f, φ, smul_eq_mul,
      Complex.real_smul]
    have hexp : eC (↑(-2 * π * y * m) * I) * eC (2 * (π : ℂ) * I * (ξ : ℂ) * ((y : ℂ) * (h : ℂ))) =
        eC (↑(-2 * π * (t - y * h) * (ξ - m / h)) * I) *
        eC (2 * (π : ℂ) * I * ((ξ - m / h : ℝ) : ℂ) * (t : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hh.ne']; ring
    linear_combination (h : ℂ) * (sigmoidKernel η δ (t - y * h) : ℂ) * hexp
  have hf_decay : f =O[cocompact ℝ] fun x : ℝ ↦ |x| ^ (-(2 : ℝ)) := by
    refine Asymptotics.isBigO_iff.mpr ⟨(h / δ) * exp ((|t| + δ) / η) * (4 / (h / η) ^ 2), ?_⟩
    have hmem : {x : ℝ | 1 ≤ |x|} ∈ cocompact ℝ := by
      rw [cocompact_eq_atBot_atTop, Filter.mem_sup]
      exact ⟨mem_of_superset (eventually_le_atBot (-1 : ℝ)) fun x (hx : x ≤ -1) ↦ by
          rw [mem_ofPred_eq, abs_of_nonpos (by linarith)]; linarith,
        mem_of_superset (eventually_ge_atTop (1 : ℝ)) fun x (hx : 1 ≤ x) ↦ by
          rw [mem_ofPred_eq, abs_of_nonneg (by linarith)]; linarith⟩
    filter_upwards [hmem] with x hx
    have hx0 : 0 < |x| := lt_of_lt_of_le one_pos hx
    simp only [f, norm_mul, Complex.norm_real, Real.norm_of_nonneg hh.le,
      norm_cexp_two_pi_I_mul ξ x h,
      mul_one, Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)]
    have htri : |x| * h - |t| ≤ |t - x * h| := by
      have := abs_sub_abs_le_abs_sub (x * h) t; rw [abs_mul, abs_of_pos hh,
        abs_sub_comm] at this; linarith
    have hexp : exp (-(|t - x * h| - δ) / η) ≤ exp ((|t| + δ) / η) * exp (-(h / η * |x|)) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
      have := div_le_div_of_nonneg_right (by linarith : -(|t - x * h| - δ) ≤
        |t| + δ - |x| * h) hη.le
      linarith [show (|t| + δ) / η + -(h / η * |x|) = (|t| + δ - |x| * h) / η by ring]
    have h4 : exp (-(h / η * |x|)) ≤ (4 / (h / η) ^ 2) * |x| ^ (-(2 : ℝ)) := by
      set u := h / η * |x|; have hu : 0 < u := mul_pos (div_pos hh hη) hx0
      have hsq : u ^ 2 / 4 ≤ exp u := by
        have := pow_le_pow_left₀ (by positivity : 0 ≤ u / 2)
          (by linarith [Real.add_one_le_exp (u / 2)] : u / 2 ≤ exp (u / 2)) 2
        rw [div_pow, ← Real.exp_nat_mul] at this; ring_nf at this ⊢; linarith
      rw [Real.exp_neg, Real.rpow_neg hx0.le, Real.rpow_two]
      have h5 : (exp u)⁻¹ ≤ 4 / u ^ 2 := by
        rw [le_div_iff₀ (by positivity), inv_mul_le_iff₀ (Real.exp_pos u)]; linarith
      rwa [show 4 / u ^ 2 =
        (4 / (h / η) ^ 2) * (|x| ^ 2)⁻¹ by simp only [u, mul_pow]; field_simp] at h5
    have hk := abs_sigmoidKernel_le hη hδ (t - x * h)
    have h6 : h * |sigmoidKernel η δ (t - x * h)| ≤
        h * (δ⁻¹ * (exp ((|t| + δ) / η) * ((4 / (h / η) ^ 2) * |x| ^ (-(2 : ℝ))))) := by
      gcongr; exact le_trans hk (mul_le_mul_of_nonneg_left
        (le_trans hexp (mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le)) (by positivity))
    linarith [show h * (δ⁻¹ * (exp ((|t| + δ) / η) * ((4 / (h / η) ^ 2) * |x| ^ (-(2 : ℝ))))) =
      h / δ * exp ((|t| + δ) / η) * (4 / (h / η) ^ 2) * |x| ^ (-(2 : ℝ)) by ring]
  have hFf_sum : Summable (fun m : ℤ ↦ 𝓕 f m) := by
    set c : ℝ := π ^ 2 * η / h; have hc : 0 < c := by positivity
    have hgeom : Summable (fun n : ℕ ↦ 8 * exp (c * h * |ξ|) * (exp (-c)) ^ n) :=
      (summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc))).mul_left _
    have hint_g : Summable (fun m : ℤ ↦ 8 * exp (c * h * |ξ|) * (exp (-c)) ^ m.natAbs) :=
      Summable.of_nat_of_neg_add_one (by simpa using hgeom)
        (((summable_nat_add_iff 1).mpr hgeom).congr fun _ ↦ by congr 2)
    set M : ℕ := Nat.ceil (h * (|ξ| + (2 * π ^ 2 * η)⁻¹)) + 1
    have hfin : ({m : ℤ | M ≤ m.natAbs}ᶜ : Set ℤ).Finite :=
      (finite_Icc (-(M : ℤ)) (M : ℤ)).subset fun m hm ↦ by
        simp only [mem_compl_iff, mem_ofPred_eq, not_le] at hm; exact ⟨by omega, by omega⟩
    refine hint_g.of_norm_bounded_eventually ?_
    filter_upwards [mem_cofinite.mpr hfin] with m hm
    have htri : (m.natAbs : ℝ) / h - |ξ| ≤ |ξ - (m : ℝ) / h| := by
      have := abs_sub_abs_le_abs_sub ((m : ℝ) / h) ξ
      rw [abs_div, abs_of_pos hh, abs_sub_comm, show |(m : ℝ)| =
        (m.natAbs : ℝ) by simp] at this; linarith
    have hy1 : 1 ≤ 2 * π ^ 2 * |η * (ξ - (m : ℝ) / h)| := by
      have hm1 : h * (|ξ| + (2 * π ^ 2 * η)⁻¹) ≤ (m.natAbs : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (Nat.le_succ _) (hm : M ≤ m.natAbs))
      have hlb : (2 * π ^ 2 * η)⁻¹ ≤ |ξ - (m : ℝ) / h| := by
        have : |ξ| + (2 * π ^ 2 * η)⁻¹ ≤ (m.natAbs : ℝ) / h := by rw [le_div_iff₀ hh]; linarith
        linarith
      rw [abs_mul, abs_of_pos hη, ← mul_assoc]
      have := mul_le_mul_of_nonneg_left hlb (by positivity : 0 ≤ 2 * π ^ 2 * η)
      rwa [mul_inv_cancel₀ (by positivity)] at this
    rw [hf_fourier m, norm_mul, norm_cexp_two_pi_I (ξ - (m : ℝ) / h) t, mul_one,
      Complex.norm_real, Real.norm_eq_abs, sigmoidKernelHat_def, abs_mul,
      abs_of_pos (sigmoidDerivHat_pos _)]
    have hsd := sigmoidDerivHat_le_exp_fraction hy1 (by norm_num : (0 : ℝ) < 1 / 2)
    have hy_lb : c * (m.natAbs : ℝ) - c * h * |ξ| ≤
        (1 - 1 / 2) * (2 * π ^ 2 * |η * (ξ - (m : ℝ) / h)|) := by
      simp only [c, abs_mul, abs_of_pos hη]
      rw [show π ^ 2 * η / h * (m.natAbs : ℝ) - π ^ 2 * η / h * h * |ξ| =
          π ^ 2 * η * ((m.natAbs : ℝ) / h - |ξ|) by field_simp [hh.ne'],
        show (1 - 1 / 2 : ℝ) * (2 * π ^ 2 * (η * |ξ - (m : ℝ) / h|)) =
          π ^ 2 * η * |ξ - (m : ℝ) / h| by ring]
      exact mul_le_mul_of_nonneg_left htri (by positivity)
    calc |sincPi _| * sigmoidDerivHat _ ≤ 1 * ((4 / (1 / 2 : ℝ)) *
            exp (-(1 - 1 / 2) * (2 * π ^ 2 * |η * (ξ - (m : ℝ) / h)|))) :=
          mul_le_mul (abs_sincPi_le_one _) hsd (sigmoidDerivHat_pos _).le zero_le_one
      _ = 8 * exp (-(1 - 1 / 2) * (2 * π ^ 2 * |η * (ξ - (m : ℝ) / h)|)) := by ring
      _ ≤ 8 * exp (c * h * |ξ| - c * (m.natAbs : ℝ)) := by gcongr; linarith
      _ = 8 * exp (c * h * |ξ|) * (exp (-c)) ^ m.natAbs := by
          rw [sub_eq_add_neg, Real.exp_add, ← Real.exp_nat_mul]; ring_nf
  have hpois := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable hf_cont
    (by norm_num : (1 : ℝ) < 2) hf_decay hFf_sum 0
  simp only [zero_add, QuotientAddGroup.mk_zero, fourier_eval_zero, mul_one] at hpois
  calc _ = ∑' m : ℤ, 𝓕 f m := hpois
    _ = ∑' m : ℤ, 𝓕 f (-m : ℤ) := ((Equiv.neg ℤ).tsum_eq (fun m : ℤ ↦ 𝓕 f m)).symm
    _ = _ := by
      congr 1; ext m; simp only [Int.cast_neg, hf_fourier, neg_div, sub_neg_eq_add]; push_cast; rfl

/-! ### Section 4: Quantitative 1D Deconvolution Approximation -/

private lemma tsum_int_compl_Icc_norm_le {a : ℤ → ℂ} {N : ℕ} {g : ℕ → ℝ} (hg_sum : Summable g)
    (hbound : ∀ n : ℤ, N < n.natAbs → ‖a n‖ ≤ g (n.natAbs - (N + 1))) :
    ‖(∑' n : ℤ, a n) - ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), a n‖ ≤ 2 * ∑' k : ℕ, g k := by
  have hp : ∀ k : ℕ, ‖a ((k + (N + 1) : ℕ) : ℤ)‖ ≤ g k := fun k ↦ by
    have h := hbound ((k + (N + 1) : ℕ) : ℤ) (by rw [Int.natAbs_natCast]; omega)
    rwa [Int.natAbs_natCast, show k + (N + 1) - (N + 1) = k by omega] at h
  have hn : ∀ k : ℕ, ‖a (-(((k + N : ℕ) : ℤ) + 1))‖ ≤ g k := fun k ↦ by
    have h := hbound (-(((k + N : ℕ) : ℤ) + 1)) (by omega)
    rwa [show (-(((k + N : ℕ) : ℤ) + 1)).natAbs = k + N + 1 by omega,
      show k + N + 1 - (N + 1) = k by omega] at h
  have hg_pos := hg_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hp
  have hg_neg := hg_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hn
  have ha_pos : Summable (fun k : ℕ ↦ a (k : ℤ)) :=
    ((summable_nat_add_iff (N + 1)).mp hg_pos).of_norm
  have ha_neg : Summable (fun k : ℕ ↦ a (-((k : ℤ) + 1))) :=
    ((summable_nat_add_iff N).mp hg_neg).of_norm
  have hIcc : ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), a n =
      (∑ k ∈ Finset.range (N + 1), a (k : ℤ)) + ∑ k ∈ Finset.range N, a (-((k : ℤ) + 1)) := by
    have hu : Finset.Icc (-(N : ℤ)) (N : ℤ) = (Finset.range (N + 1)).image (fun k : ℕ ↦ (k : ℤ)) ∪
        (Finset.range N).image (fun k : ℕ ↦ -((k : ℤ) + 1)) := by
      ext z; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨h1, h2⟩ ↦ if hz : 0 ≤ z then Or.inl ⟨z.toNat, by omega, by omega⟩
        else Or.inr ⟨(-z).toNat - 1, by omega, by omega⟩,
        fun h ↦ by rcases h with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ <;> omega⟩
    have hd : Disjoint ((Finset.range (N + 1)).image (fun k : ℕ ↦ (k : ℤ)))
        ((Finset.range N).image (fun k : ℕ ↦ -((k : ℤ) + 1))) :=
      Finset.disjoint_left.mpr fun z h1 h2 ↦ by
        simp only [Finset.mem_image] at h1 h2; rcases h1 with ⟨k, _, rfl⟩; rcases h2 with ⟨j, _,
          h⟩; omega
    rw [hu, Finset.sum_union hd, Finset.sum_image (fun _ _ _ _ h ↦ Int.natCast_inj.mp h),
      Finset.sum_image (fun _ _ _ _ h ↦ Int.natCast_inj.mp (by linarith))]
  rw [tsum_of_nat_of_neg_add_one ha_pos ha_neg, hIcc, ← ha_pos.sum_add_tsum_nat_add (N + 1),
    ← ha_neg.sum_add_tsum_nat_add N, show ((∑ i ∈ Finset.range (N + 1), a (i : ℤ)) +
      ∑' i : ℕ, a ((i + (N + 1) : ℕ) : ℤ)) + ((∑ i ∈ Finset.range N, a (-((i : ℤ) + 1))) +
      ∑' i : ℕ, a (-(((i + N : ℕ) : ℤ) + 1))) - ((∑ k ∈ Finset.range (N + 1), a (k : ℤ)) +
      ∑ k ∈ Finset.range N, a (-((k : ℤ) + 1))) =
      (∑' i : ℕ, a ((i + (N + 1) : ℕ) : ℤ)) + ∑' i : ℕ, a (-(((i + N : ℕ) : ℤ) + 1)) by ring]
  linarith [norm_add_le (∑' i : ℕ, a ((i + (N + 1) : ℕ) : ℤ))
      (∑' i : ℕ, a (-(((i + N : ℕ) : ℤ) + 1))),
    le_trans (norm_tsum_le_tsum_norm hg_pos) (hg_pos.tsum_le_tsum hp hg_sum),
    le_trans (norm_tsum_le_tsum_norm hg_neg) (hg_neg.tsum_le_tsum hn hg_sum)]
private lemma deconv_pointwise_err {R : ℝ} (hR : 1 ≤ R) {K : ℕ} (hK : 2 ≤ K) {ξ t : ℝ}
    (hξ : |ξ| ≤ (K : ℝ)) (ht : |t| ≤ R) :
    let h : ℝ := (20 * (K : ℝ))⁻¹; let δ : ℝ := (4 * (K : ℝ))⁻¹
    let η : ℝ := log (K : ℝ) / (4 * π ^ 2 * (K : ℝ))
    let N : ℕ := Nat.ceil (20 * (R + 2) * (K : ℝ))
    ‖(sigmoidKernelHat η δ ξ : ℂ) * Complex.exp (2 * π * I * ξ * t) -
      ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (h : ℂ) * Complex.exp (2 * π * I * ξ * (n * h)) *
        (sigmoidKernel η δ (t - n * h) : ℂ)‖ ≤ 65 / (K : ℝ) ^ 6 := by
  intro h δ η N; set k : ℝ := (K : ℝ)
  have hk2 : (2 : ℝ) ≤ k := by simp only [k]; exact_mod_cast hK
  have hk0 : 0 < k := by linarith
  have hlog : 0 < log k := Real.log_pos (by linarith)
  have hh0 : 0 < h := by positivity
  have hδ0 : 0 < δ := by positivity
  have hη0 : 0 < η := by positivity
  set a : ℤ → ℂ := fun n ↦ (h : ℂ) * Complex.exp (2 * π * I * ξ * (n * h)) *
    (sigmoidKernel η δ (t - n * h) : ℂ)
  set b : ℤ → ℂ := fun m ↦ (sigmoidKernelHat η δ (ξ + m / h) : ℂ) *
    Complex.exp (2 * π * I * (ξ + m / h) * t)
  rw [show (sigmoidKernelHat η δ ξ : ℂ) * Complex.exp (2 * π * I * ξ * t) -
      ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), a n =
      ((∑' n : ℤ, a n) - ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), a n) - ((∑' m : ℤ, b m) - b 0) by
    rw [show b 0 = (sigmoidKernelHat η δ ξ : ℂ) * Complex.exp (2 * π * I * ξ * t) by simp [b],
      poisson_sigmoidKernel_exp hη0 hδ0 hh0 ξ t]; ring]
  have hexp_invη : exp (-η⁻¹) ≤ (k ^ 7)⁻¹ := by
    have h1 : log k ≤ 2 * sqrt k := by
      have := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hk0); rw [Real.log_sqrt hk0.le] at this
      linarith
    have hsq : (log k) ^ 2 ≤ 4 * k := le_trans (pow_le_pow_left₀ hlog.le h1 2)
      (by rw [mul_pow, Real.sq_sqrt hk0.le]; ring_nf; rfl)
    have hinvη : 7 * log k ≤ η⁻¹ := by
      have hpi9 : (9 : ℝ) ≤ π ^ 2 := by nlinarith [Real.pi_gt_three]
      simp only [η, inv_div]; rw [le_div_iff₀ hlog]; rw [sq] at hsq; nlinarith
    calc exp (-η⁻¹) ≤ exp (-(7 * log k)) := Real.exp_le_exp.mpr (by linarith)
      _ = (k ^ 7)⁻¹ := by
        rw [Real.exp_neg, show (7 : ℝ) * log k = ((7 : ℕ) : ℝ) * log k by norm_num,
          Real.exp_nat_mul, Real.exp_log hk0]
  have htail_le : ‖(∑' n : ℤ, a n) - ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), a n‖ ≤ 1 / k ^ 6 := by
    have hlt1 : exp (-(h / η)) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (div_pos hh0 hη0))
    have hgeom := (summable_geometric_of_lt_one (Real.exp_pos _).le hlt1).mul_left
      ((1 / 5 : ℝ) * exp (-η⁻¹))
    have h1 := tsum_int_compl_Icc_norm_le (a := a) (N := N) hgeom fun n hn ↦ by
      simp only [a, norm_mul, Complex.norm_real, Real.norm_of_nonneg hh0.le, Real.norm_eq_abs,
        norm_cexp_two_pi_I_int ξ n h, mul_one]
      have hNh : R + 2 ≤ (N : ℝ) * h := by
        have hN := Nat.le_ceil (20 * (R + 2) * k); simp only [h]
        calc R + 2 = (20 * (R + 2) * k) * (20 * k)⁻¹ := by field_simp [hk0.ne']
          _ ≤ (N : ℝ) * (20 * k)⁻¹ := by gcongr
      have hkeq : (n.natAbs : ℝ) = (N : ℝ) + 1 + ((n.natAbs - (N + 1) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : n.natAbs = N + 1 + (n.natAbs - (N + 1)))
      have htri : (n.natAbs : ℝ) * h - R ≤ |t - (n : ℝ) * h| := by
        have := abs_sub_abs_le_abs_sub ((n : ℝ) * h) t
        rw [abs_mul, abs_of_pos hh0, abs_sub_comm, show |(n : ℝ)| = (n.natAbs : ℝ) by simp] at this
        linarith
      have hδ1 : δ ≤ 1 := by simp only [δ]; exact inv_le_one_of_one_le₀ (by linarith)
      have hdist : 1 + ((n.natAbs - (N + 1) : ℕ) : ℝ) * h ≤ |t - (n : ℝ) * h| - δ := by
        rw [hkeq] at htri; nlinarith
      have hhδ : h * δ⁻¹ = 1 / 5 := by simp only [h, δ]; field_simp [hk0.ne']; norm_num
      calc h * |sigmoidKernel η δ (t - (n : ℝ) * h)|
          ≤ (1 / 5 : ℝ) * exp (-(|t - (n : ℝ) * h| - δ) / η) := by
            rw [← hhδ, mul_assoc]; gcongr; exact abs_sigmoidKernel_le hη0 hδ0 _
        _ ≤ (1 / 5 : ℝ) * exp (-(1 + ((n.natAbs - (N + 1) : ℕ) : ℝ) * h) / η) := by gcongr
        _ = (1 / 5 : ℝ) * exp (-η⁻¹) * (exp (-(h / η))) ^ (n.natAbs - (N + 1)) := by
            rw [show -(1 + ((n.natAbs - (N + 1) : ℕ) : ℝ) * h) / η =
              -η⁻¹ + ((n.natAbs - (N + 1) : ℕ) : ℝ) * (-(h / η)) by ring,
              Real.exp_add, Real.exp_nat_mul]; ring
    rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hlt1] at h1
    have hinv_g : (1 - exp (-(h / η)))⁻¹ ≤ 2 * k := by
      set u := h / η; have hu : 0 < u := div_pos hh0 hη0
      have h1m : u / (1 + u) ≤ 1 - exp (-u) := by
        have := inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp u] : 1 + u ≤ exp u)
        rw [← Real.exp_neg] at this
        linarith [show 1 - (1 + u)⁻¹ =
          u / (1 + u) by field_simp [(by positivity : 1 + u ≠ 0)]; ring]
      have hinv1 : (1 - exp (-u))⁻¹ ≤ 1 + u⁻¹ :=
        le_trans (inv_anti₀ (by positivity) h1m) (le_of_eq (by field_simp [hu.ne']; ring))
      have hu_inv : u⁻¹ ≤ k := by
        rw [show u⁻¹ = 5 * log k / π ^ 2 by
          simp only [u, h, η]; field_simp [hk0.ne', Real.pi_pos.ne']; ring,
          div_le_iff₀ (by positivity)]
        have hpi9 : (9 : ℝ) ≤ π ^ 2 := by nlinarith [Real.pi_gt_three]
        nlinarith [Real.log_le_sub_one_of_pos hk0]
      linarith
    have h1m0 : 0 < 1 - exp (-(h / η)) := sub_pos.mpr hlt1
    calc _ ≤ 2 * ((1 / 5 : ℝ) * exp (-η⁻¹) * (1 - exp (-(h / η)))⁻¹) := h1
      _ ≤ 2 * ((1 / 5 : ℝ) * (k ^ 7)⁻¹ * (2 * k)) := by gcongr
      _ = (4 / 5 : ℝ) / k ^ 6 := by field_simp [hk0.ne']; ring
      _ ≤ 1 / k ^ 6 := by gcongr; norm_num
  set r : ℝ := (k ^ 7)⁻¹; have hr0 : 0 ≤ r := by positivity
  have hr_half : r ≤ 1 / 2 := (inv_le_comm₀ (by positivity) (by norm_num)).mpr
    (by linarith [pow_le_pow_left₀ (by positivity) hk2 7, show (2 : ℝ) ^ 7 = 128 by norm_num])
  have halias_le : ‖(∑' m : ℤ, b m) - b 0‖ ≤ 64 / k ^ 6 := by
    have hgeom := (summable_geometric_of_lt_one hr0 (by linarith)).mul_left (16 * r)
    have h1 := tsum_int_compl_Icc_norm_le (a := b) (N := 0) hgeom fun m hm ↦ by
      simp only [b, norm_mul, show ‖Complex.exp (2 * (π : ℂ) * I * ((ξ : ℂ) + (m : ℂ) / (h : ℂ)) *
        (t : ℂ))‖ = 1 by simpa [Complex.ofReal_add, Complex.ofReal_div] using
          norm_cexp_two_pi_I (ξ + m / h) t, mul_one, Complex.norm_real, Real.norm_eq_abs,
        sigmoidKernelHat_def, zero_add]
      have hm1 : (1 : ℝ) ≤ (m.natAbs : ℝ) := by exact_mod_cast hm
      have htri : 19 * (m.natAbs : ℝ) * k ≤ |ξ + (m : ℝ) / h| := by
        have h1 := abs_sub_abs_le_abs_sub ((m : ℝ) / h) (-ξ)
        rw [sub_neg_eq_add, abs_neg, add_comm, abs_div, abs_of_pos hh0,
          show |(m : ℝ)| = (m.natAbs : ℝ) by simp,
          show (m.natAbs : ℝ) / h = 20 * (m.natAbs : ℝ) * k by
            simp only [h, k]; field_simp [hk0.ne']] at h1
        nlinarith
      set y : ℝ := 2 * π ^ 2 * |η * (ξ + (m : ℝ) / h)|
      have hy_lb : (19 / 2 : ℝ) * (m.natAbs : ℝ) * log k ≤ y := by
        simp only [y, abs_mul, abs_of_pos hη0, ← mul_assoc,
          show 2 * π ^ 2 * η = log k / (2 * k) by
            simp only [η, k]; field_simp [hk0.ne', Real.pi_pos.ne']; ring]
        calc _ = (log k / (2 * k)) * (19 * (m.natAbs : ℝ) * k) := by field_simp [hk0.ne']
          _ ≤ _ := mul_le_mul_of_nonneg_left htri (by positivity)
      have hlog2 : (1 / 2 : ℝ) ≤ log k := by
        linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num) hk2]
      have hsd := sigmoidDerivHat_le_exp_fraction (ξ := η * (ξ + (m : ℝ) / h)) (by nlinarith)
        (by norm_num : (0 : ℝ) < 1 / 4)
      rw [abs_of_pos (sigmoidDerivHat_pos _)]
      have hpow_r : exp (-(1 - 1 / 4) * y) ≤ r ^ m.natAbs := by
        calc _ ≤ exp ((m.natAbs : ℝ) * (-(7 * log k))) := Real.exp_le_exp.mpr (by nlinarith)
          _ = r ^ m.natAbs := by
              rw [Real.exp_nat_mul, Real.exp_neg, show (7 : ℝ) * log k = ((7 : ℕ) : ℝ) * log k by
                norm_num, Real.exp_nat_mul, Real.exp_log hk0]
      calc |sincPi _| * sigmoidDerivHat _ ≤ 1 * ((4 / (1 / 4 : ℝ)) * exp (-(1 - 1 / 4) * y)) :=
            mul_le_mul (abs_sincPi_le_one _) hsd (sigmoidDerivHat_pos _).le zero_le_one
        _ ≤ 16 * r ^ m.natAbs := by norm_num at hpow_r ⊢; linarith
        _ = 16 * r * r ^ (m.natAbs - 1) := by
            rw [show r ^ m.natAbs = r * r ^ (m.natAbs - 1) by
              conv_lhs => rw [show m.natAbs = (m.natAbs - 1) + 1 by omega, pow_succ']]; ring
    simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton] at h1
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 (by linarith)] at h1
    have h1mr : (1 - r)⁻¹ ≤ 2 := (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by linarith)
    have hr_le : r ≤ 1 / k ^ 6 := by
      simp only [r, one_div]; exact inv_anti₀ (by positivity)
        (by nlinarith [show 0 < k ^ 6 by positivity, show k ^ 7 = k ^ 6 * k by ring])
    have h2 : 2 * (16 * r * (1 - r)⁻¹) ≤ 2 * (16 * r * 2) := by gcongr
    linarith [show 2 * (16 * r * 2) = 64 * r by ring,
      show 64 * (1 / k ^ 6) = 64 / k ^ 6 by ring,
      mul_le_mul_of_nonneg_left hr_le (by norm_num : (0 : ℝ) ≤ 64)]
  calc _ ≤ 1 / k ^ 6 + 64 / k ^ 6 := le_trans (norm_sub_le _ _) (add_le_add htail_le halias_le)
    _ = 65 / k ^ 6 := by ring

/-- Quantitative 1D bandlimited approximation by truncated shifted logistic-sigmoid windows. -/
theorem deconv_sigmoid_approx_1D {R : ℝ} (hR : 1 ≤ R) :
    ∃ (C_err C_coef : ℝ) (K₀ : ℕ), 0 < C_err ∧ 0 < C_coef ∧ 2 ≤ K₀ ∧
      ∀ (K : ℕ), K₀ ≤ K →
        let h : ℝ := (20 * (K : ℝ))⁻¹; let δ : ℝ := (4 * (K : ℝ))⁻¹
        let η : ℝ := log (K : ℝ) / (4 * π ^ 2 * (K : ℝ))
        let N : ℕ := Nat.ceil (20 * (R + 2) * (K : ℝ))
        ∀ (H : ℝ → ℂ) (M_H : ℝ), IntervalIntegrable H volume (-(K : ℝ)) (K : ℝ) → 0 ≤ M_H →
          (∀ ξ ∈ Set.Icc (-(K : ℝ)) (K : ℝ), ‖H ξ‖ ≤ M_H) →
          let c : ℤ → ℝ := fun n ↦ (h / (2 * δ)) * (∫ ξ in (-(K : ℝ))..(K : ℝ),
            (H ξ / (sigmoidKernelHat η δ ξ : ℂ)) * Complex.exp (2 * π * I * ξ * (n * h))).re
          (∀ n : ℤ, |c n| ≤ C_coef * M_H * (K : ℝ) ^ ((3 : ℝ) / 2)) ∧
          (∀ t : ℝ, |t| ≤ R →
            |(∫ ξ in (-(K : ℝ))..(K : ℝ), H ξ * Complex.exp (2 * π * I * ξ * t)).re -
              ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
                c n * (sigmoid ((t - n * h + δ) / η) - sigmoid ((t - n * h - δ) / η))| ≤
            C_err * M_H / (K : ℝ) ^ 4) := by
  refine ⟨65 * π, 1, 2, by positivity, one_pos, le_rfl, ?_⟩
  intro K hK h δ η N H M_H hH_int hMH hH_bound c; set k : ℝ := (K : ℝ)
  have hk2 : (2 : ℝ) ≤ k := by simp only [k]; exact_mod_cast hK
  have hk0 : 0 < k := by linarith
  have hlog : 0 < log k := Real.log_pos (by linarith)
  have hh0 : 0 < h := by positivity
  have hδ0 : 0 < δ := by positivity
  have hη0 : 0 < η := by positivity
  have hhat_lb : ∀ ξ ∈ Set.Icc (-k) k, (2 / π) * k ^ (-(1 / 2 : ℝ)) ≤ sigmoidKernelHat η δ ξ := by
    intro ξ hξ; have habs : |ξ| ≤ k := abs_le.mpr hξ; rw [sigmoidKernelHat_def]
    have hsinc : 2 / π ≤ sincPi (2 * π * δ * ξ) := two_div_pi_le_sincPi (by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * π * δ)]
      have hc : 2 * π * δ * k = π / 2 := by simp only [δ]; field_simp [hk0.ne']; ring
      nlinarith [mul_le_mul_of_nonneg_left habs (by positivity : 0 ≤ 2 * π * δ)])
    refine mul_le_mul hsinc ?_ (Real.rpow_pos_of_pos hk0 _).le (le_trans (by positivity) hsinc)
    calc k ^ (-(1 / 2 : ℝ)) = exp (-(log k / 2)) := by rw [Real.rpow_def_of_pos hk0]; congr 1; ring
      _ ≤ exp (-2 * π ^ 2 * |η * ξ|) := by
          apply Real.exp_le_exp.mpr; rw [abs_mul, abs_of_pos hη0]
          have hc : 2 * π ^ 2 * η * k = log k / 2 := by
            simp only [η]; field_simp [hk0.ne', Real.pi_pos.ne']; ring
          nlinarith [mul_le_mul_of_nonneg_left habs (by positivity : 0 ≤ 2 * π ^ 2 * η)]
      _ ≤ sigmoidDerivHat (η * ξ) := exp_neg_le_sigmoidDerivHat _
  have hhat_pos : ∀ ξ ∈ Set.Icc (-k) k, 0 < sigmoidKernelHat η δ ξ := fun ξ hξ ↦
    lt_of_lt_of_le (mul_pos (by positivity) (Real.rpow_pos_of_pos hk0 _)) (hhat_lb ξ hξ)
  have hhat_cont : Continuous (sigmoidKernelHat η δ) := by
    have hmlp : MemLp (fun u : ℝ ↦ (sigmoidKernel η δ u : ℂ)) 1 volume :=
      memLp_one_iff_integrable.mpr
      (Complex.ofRealCLM.integrable_comp (integrable_sigmoidKernel hη0 hδ0))
    have hcontF : Continuous (𝓕 (fun u : ℝ ↦ (sigmoidKernel η δ u : ℂ))) := by
      rw [← Real.fourierTransform_toLp hmlp]; exact (Real.Lp.fourierTransform hmlp.toLp).continuous
    rw [show sigmoidKernelHat η δ = fun ξ ↦ (𝓕 (fun u : ℝ ↦ (sigmoidKernel η δ u : ℂ)) ξ).re by
      ext ξ; rw [fourierIntegral_sigmoidKernel hη0 hδ0]; simp]
    exact Complex.continuous_re.comp hcontF
  set G : ℝ → ℂ := fun ξ ↦ H ξ / (sigmoidKernelHat η δ ξ : ℂ)
  have hG_bound : ∀ ξ ∈ Set.Icc (-k) k, ‖G ξ‖ ≤ (π / 2) * M_H * k ^ ((1 : ℝ) / 2) := fun ξ hξ ↦ by
    simp only [G, norm_div, Complex.norm_real, Real.norm_of_nonneg (hhat_pos ξ hξ).le]
    calc ‖H ξ‖ / sigmoidKernelHat η δ ξ ≤ M_H / ((2 / π) * k ^ (-(1 / 2 : ℝ))) :=
          div_le_div₀ hMH (hH_bound ξ hξ) (mul_pos (by positivity) (Real.rpow_pos_of_pos hk0 _))
            (hhat_lb ξ hξ)
      _ = (π / 2) * M_H * k ^ ((1 : ℝ) / 2) := by
        rw [Real.rpow_neg hk0.le]; field_simp [Real.pi_pos.ne']
  have hG_int : IntervalIntegrable G volume (-k) k := by
    have hinv : ContinuousOn (fun ξ : ℝ ↦ ((sigmoidKernelHat η δ ξ : ℂ))⁻¹) (uIcc (-k) k) :=
      ContinuousOn.inv₀ (Complex.continuous_ofReal.comp hhat_cont).continuousOn fun ξ hξ ↦ by
        rw [uIcc_of_le (by linarith : -k ≤
          k)] at hξ; exact Complex.ofReal_ne_zero.mpr (hhat_pos ξ hξ).ne'
    simpa only [G, div_eq_mul_inv] using hH_int.mul_continuousOn hinv
  constructor
  · intro n
    have hh2δ : h / (2 * δ) = 1 / 10 := by simp only [h, δ]; field_simp [hk0.ne']; ring
    simp only [c, hh2δ, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]
    have hint_le : ‖∫ ξ in (-k)..k, G ξ * Complex.exp (2 * π * I * ξ * (n * h))‖ ≤
        ((π / 2) * M_H * k ^ ((1 : ℝ) / 2)) * (2 * k) := by
      calc _ ≤ ((π / 2) * M_H * k ^ ((1 : ℝ) / 2)) * |k - -k| :=
            intervalIntegral.norm_integral_le_of_norm_le_const fun ξ hξ ↦ by
              rw [uIoc_of_le (by linarith : -k ≤ k)] at hξ
              rw [norm_mul, norm_cexp_two_pi_I_int ξ n h, mul_one]; exact hG_bound ξ ⟨hξ.1.le, hξ.2⟩
        _ = _ := by rw [sub_neg_eq_add, abs_of_pos (by positivity)]; ring
    have hpow : k ^ ((1 : ℝ) / 2) * k = k ^ ((3 : ℝ) / 2) := by
      rw [← Real.rpow_add_one hk0.ne']; norm_num
    have h1 := mul_le_mul_of_nonneg_left (le_trans (Complex.abs_re_le_norm _) hint_le)
      (by positivity : (0 : ℝ) ≤ 1 / 10)
    have h2 : (1 / 10 : ℝ) * ((π / 2) * M_H * k ^ ((1 : ℝ) / 2) * (2 * k)) =
        (π / 10) * M_H * k ^ ((3 : ℝ) / 2) := by rw [← hpow]; ring
    nlinarith [Real.pi_lt_four, show 0 ≤ M_H * k ^ ((3 : ℝ) / 2) by positivity]
  · intro t ht
    set ψ : ℤ → ℝ → ℂ := fun n ξ ↦ (h : ℂ) * Complex.exp (2 * π * I * ξ * (n * h)) *
      (sigmoidKernel η δ (t - n * h) : ℂ)
    have hterm_eq : ∀ n : ℤ, c n * (sigmoid ((t - n * h + δ) / η) - sigmoid ((t - n * h - δ) / η)) =
        (∫ ξ in (-k)..k, G ξ * ψ n ξ).re := fun n ↦ by
      rw [show sigmoid ((t - n * h + δ) / η) - sigmoid ((t - n * h - δ) / η) =
        (2 * δ) * sigmoidKernel η δ (t - n * h) by simp only [sigmoidKernel_def]; field_simp]
      simp only [c]; set I_n := (∫ ξ in (-k)..k, G ξ * Complex.exp (2 * π * I * ξ * (n * h))).re
      rw [show (h / (2 * δ)) * I_n * ((2 * δ) * sigmoidKernel η δ (t - n * h)) =
          (h * sigmoidKernel η δ (t - n * h)) * I_n by field_simp [(by positivity : (2 * δ : ℝ) ≠
            0)]]
      simp only [I_n, show ∀ (r : ℝ) (z : ℂ), r * z.re = ((r : ℂ) * z).re from fun _ _ ↦ by simp,
        ← intervalIntegral.integral_const_mul]
      congr 1; exact intervalIntegral.integral_congr fun ξ _ ↦ by simp only [ψ]; push_cast; ring
    have hcont_sum : ∀ s : Finset ℤ, Continuous fun ξ : ℝ ↦ ∑ n ∈ s, ψ n ξ := fun s ↦
      continuous_sum_finset s fun n _ ↦ by simp only [ψ]; fun_prop
    have hsum_int : ∀ s : Finset ℤ, ∑ n ∈ s, (∫ ξ in (-k)..k, G ξ * ψ n ξ) =
        ∫ ξ in (-k)..k, G ξ * (∑ n ∈ s, ψ n ξ) := fun s ↦ by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons n s hns ih =>
        rw [Finset.sum_cons, ih, ← intervalIntegral.integral_add
          (hG_int.mul_continuousOn (by simp only [ψ]; fun_prop : Continuous (ψ n)).continuousOn)
          (hG_int.mul_continuousOn (hcont_sum s).continuousOn)]
        exact intervalIntegral.integral_congr fun ξ _ ↦ by rw [Finset.sum_cons, mul_add]
    simp_rw [hterm_eq]; rw [← Complex.re_sum, hsum_int]
    set Φ : ℝ → ℂ := fun ξ ↦ (sigmoidKernelHat η δ ξ : ℂ) * Complex.exp (2 * π * I * ξ * t)
    have hcont_t : Continuous Φ := (Complex.continuous_ofReal.comp hhat_cont).mul (by fun_prop)
    rw [show ∫ ξ in (-k)..k, H ξ * Complex.exp (2 * π * I * ξ * t) = ∫ ξ in (-k)..k, G ξ * Φ ξ from
        intervalIntegral.integral_congr fun ξ hξ ↦ by
          rw [uIcc_of_le (by linarith : -k ≤ k)] at hξ
          simp only [G, Φ]; field_simp [Complex.ofReal_ne_zero.mpr (hhat_pos ξ hξ).ne'],
      ← Complex.sub_re,
        ← intervalIntegral.integral_sub (hG_int.mul_continuousOn hcont_t.continuousOn)
        (hG_int.mul_continuousOn (hcont_sum _).continuousOn)]
    have hpt : ∀ ξ ∈ uIoc (-k) k, ‖G ξ * Φ ξ - G ξ * (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ψ n ξ)‖ ≤
        ((π / 2) * M_H * k ^ ((1 : ℝ) / 2)) * (65 / k ^ 6) := fun ξ hξ ↦ by
      rw [uIoc_of_le (by linarith : -k ≤ k)] at hξ; rw [← mul_sub, norm_mul]
      exact mul_le_mul (hG_bound ξ ⟨hξ.1.le, hξ.2⟩)
        (deconv_pointwise_err hR hK (abs_le.mpr ⟨hξ.1.le, hξ.2⟩) ht) (norm_nonneg _) (by positivity)
    have hK_pow : k ^ ((1 : ℝ) / 2) * k / k ^ 6 ≤ 1 / k ^ 4 := by
      have hsq : k ^ ((1 : ℝ) / 2) ≤ k := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ k)
          (by norm_num : (1 : ℝ) / 2 ≤ 1)
      calc _ ≤ k * k / k ^ 6 := by gcongr
        _ = 1 / k ^ 4 := by field_simp [hk0.ne']
    calc _ ≤ ‖∫ ξ in (-k)..k, G ξ * Φ ξ - G ξ * (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ψ n ξ)‖ :=
          Complex.abs_re_le_norm _
      _ ≤ (((π / 2) * M_H * k ^ ((1 : ℝ) / 2)) * (65 / k ^ 6)) * |k - -k| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hpt
      _ = 65 * π * M_H * (k ^ ((1 : ℝ) / 2) * k / k ^ 6) := by
          rw [sub_neg_eq_add, abs_of_pos (by positivity)]; ring
      _ ≤ 65 * π * M_H * (1 / k ^ 4) := mul_le_mul_of_nonneg_left hK_pow (by positivity)
      _ = 65 * π * M_H / k ^ 4 := by ring

end Papers.arxiv_2608_25743
