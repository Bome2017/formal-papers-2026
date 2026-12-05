module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Dattoli, Roberto Ricci, Tommaso
   Severati, "Umbral methods, function factorisation and generalisation of the Fourier transform
   method", arXiv:2606.05213 (v1), https://arxiv.org/abs/2606.05213. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_05213.Defs
public import Mathlib.Data.Nat.Choose.Central
import TauCeti.Analysis.Analytic.Binomial
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Real.Pi.Bounds
import PaperLib.Analysis.SpecialFunctions.ErfcAsymptotics

/-!
# Gaussian Trigonometry and Half-Order Mittag--Leffler Fourier Transforms

This module formalizes the half-order Mittag--Leffler (`g_2`) Fourier transform identities and
associated umbral identities from Dattoli, Ricci, and Severati (`arXiv:2606.05213v1`), Sections 3,
4.4, and 5, under standard Lean axioms:

- the ordinary Fourier transform of `x ↦ exp(-|x|)`;
- uniform boundedness of the real Gaussian sine `S_g` and even-function reduction of `ℱ_{1/2}`;
- exact evaluation of `ℱ_{1/2}[exp(-|x|)](k)` in terms of `erfc`, together with disproofs of the
  integration-limit and `π`-factor discrepancies in the paper's Section 3 display;
- umbral operator `d̂` identities, the central binomial generating function, the Gaussian
  `g_2`-Fourier transform `ℱ_{1/2}[exp(-a x^2)](k) = √(π / (a + k^2))`, and its repaired power
  series expansion for `k^2 < a`;
- disproofs of the missing exponent `^r` in the Section 3 umbral series and the Section 5
  concluding-remarks formula `ĉ^r φ₀ = 1 / (r + 1)`.
-/

namespace Papers.arxiv_2606_05213

public section

open Complex Filter MeasureTheory Set Topology
open scoped Real

/-! ### Ordinary Fourier Transform of `exp(-|x|)` -/

private lemma preimage_neg_Ici_zero : (fun x : ℝ ↦ -x) ⁻¹' Set.Ici (0 : ℝ) = Set.Iic 0 := by
  ext x
  simp

private lemma integrable_exp_neg_abs_real :
    Integrable (fun x : ℝ ↦ Real.exp (-|x|)) := by
  have hright : IntegrableOn (fun x : ℝ ↦ Real.exp (-|x|)) (Set.Ioi 0) := by
    refine (integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0).congr_fun ?_ measurableSet_Ioi
    intro x hx
    dsimp only
    simp only [Set.mem_Ioi] at hx
    rw [abs_of_pos hx, neg_one_mul]
  have hleft : IntegrableOn (fun x : ℝ ↦ Real.exp (-|x|)) (Set.Iic 0) := by
    have hcomp : IntegrableOn (fun x : ℝ ↦ Real.exp (-|-x|)) (Set.Iic 0) := by
      have h1 : IntegrableOn (fun x : ℝ ↦ Real.exp (-|x|)) (Set.Ici 0) := by
        rwa [integrableOn_Ici_iff_integrableOn_Ioi]
      have h2 := h1.comp_neg
      simpa [preimage_neg_Ici_zero] using h2
    refine hcomp.congr_fun ?_ measurableSet_Iic
    intro x _
    simp [abs_neg]
  have hunion : IntegrableOn (fun x : ℝ ↦ Real.exp (-|x|)) (Set.Iic 0 ∪ Set.Ioi 0) :=
    hleft.union hright
  rwa [Set.Iic_union_Ioi, integrableOn_univ] at hunion

private lemma integrable_exp_neg_abs_complex :
    Integrable (fun x : ℝ ↦ (Real.exp (-|x|) : ℂ)) :=
  integrable_exp_neg_abs_real.ofReal

/-- The ordinary Fourier transform of `x ↦ exp(-|x|)` equals `2 / (1 + k^2)`. -/
theorem ordinaryFourier_exp_neg_abs (k : ℝ) :
    ordinaryFourier (fun x : ℝ ↦ (Real.exp (-|x|) : ℂ)) k = 2 / (1 + (k : ℂ) ^ 2) := by
  rw [ordinaryFourier_def]
  let g : ℝ → ℂ := fun x ↦ (Real.exp (-|x|) : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ))
  have hre_pos : (-(1 + Complex.I * (k : ℂ))).re < 0 := by simp
  have hre_neg : (-(1 - Complex.I * (k : ℂ))).re < 0 := by simp
  have hright_eq : Set.EqOn g (fun x : ℝ ↦ Complex.exp (-(1 + Complex.I * (k : ℂ)) * (x : ℂ)))
      (Set.Ioi 0) := by
    intro x hx
    simp only [Set.mem_Ioi] at hx
    dsimp only [g]
    rw [abs_of_pos hx, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hleft_eq : Set.EqOn (fun x : ℝ ↦ g (-x))
      (fun x : ℝ ↦ Complex.exp (-(1 - Complex.I * (k : ℂ)) * (x : ℂ))) (Set.Ioi 0) := by
    intro x hx
    simp only [Set.mem_Ioi] at hx
    dsimp only [g]
    rw [abs_neg, abs_of_pos hx, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hint_right : IntegrableOn g (Set.Ioi 0) :=
    (integrableOn_exp_mul_complex_Ioi hre_pos 0).congr_fun hright_eq.symm measurableSet_Ioi
  have hint_left : IntegrableOn g (Set.Iic 0) := by
    have h1 : IntegrableOn (fun x : ℝ ↦ g (-x)) (Set.Ici 0) := by
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      exact (integrableOn_exp_mul_complex_Ioi hre_neg 0).congr_fun hleft_eq.symm measurableSet_Ioi
    have h2 := h1.comp_neg
    simpa [preimage_neg_Ici_zero] using h2
  rw [← intervalIntegral.integral_Iic_add_Ioi hint_left hint_right]
  have hIoi : ∫ x in Set.Ioi (0 : ℝ), g x = 1 / (1 + Complex.I * (k : ℂ)) := by
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hright_eq,
      integral_exp_mul_complex_Ioi hre_pos 0]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq]
  have hIic : ∫ x in Set.Iic (0 : ℝ), g x = 1 / (1 - Complex.I * (k : ℂ)) := by
    have hcomp : ∫ x in Set.Iic (0 : ℝ), g x = ∫ x in Set.Ioi (0 : ℝ), g (-x) := by
      have h := integral_comp_neg_Iic (c := (0 : ℝ)) (f := fun x ↦ g (-x))
      simp only [neg_neg, neg_zero] at h
      exact h
    rw [hcomp, MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hleft_eq,
      integral_exp_mul_complex_Ioi hre_neg 0]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq]
  rw [hIic, hIoi]
  have h1 : (1 - Complex.I * (k : ℂ)) ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp at hre
  have h2 : (1 + Complex.I * (k : ℂ)) ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp at hre
  have h3 : (1 + (k : ℂ) ^ 2) ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp only [add_re, one_re, sq, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, zero_re] at hre
    nlinarith
  field_simp [h1, h2, h3]
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  ring_nf
  rw [hI]
  ring

/-! ### Boundedness of `realGaussianSin` and Even-Function Reduction -/

private lemma exists_bound_dawson : ∃ M : ℝ, ∀ x : ℝ, |Real.dawson x| ≤ M := by
  have hlim := Metric.tendsto_atTop.mp Real.tendsto_dawson_atTop 1 one_pos
  rcases hlim with ⟨R, hR⟩
  let R' : ℝ := max R 0
  have hcont : ContinuousOn (fun x : ℝ ↦ |Real.dawson x|) (Set.Icc 0 R') :=
    Real.continuous_dawson.abs.continuousOn
  rcases isCompact_Icc.exists_bound_of_continuousOn hcont with ⟨M₀, hM₀⟩
  refine ⟨max M₀ 1, fun x ↦ ?_⟩
  have hnonneg : ∀ y : ℝ, 0 ≤ y → |Real.dawson y| ≤ max M₀ 1 := by
    intro y hy
    by_cases hle : y ≤ R'
    · have hm := hM₀ y ⟨hy, hle⟩
      rw [Real.norm_eq_abs, abs_abs] at hm
      exact le_trans hm (le_max_left _ _)
    · push Not at hle
      have hyR : R ≤ y := le_trans (le_max_left R 0) hle.le
      have hdist := hR y hyR
      rw [Real.dist_eq, sub_zero] at hdist
      exact le_trans hdist.le (le_max_right _ _)
  rcases le_total 0 x with hx | hx
  · exact hnonneg x hx
  · have h := hnonneg (-x) (neg_nonneg.mpr hx)
    rwa [Real.dawson_neg, abs_neg] at h

/-- The real Gaussian sine function `S_g(x) = exp(-x^2) erfi(x)` is uniformly bounded on `ℝ`. -/
theorem exists_bound_realGaussianSin : ∃ C : ℝ, ∀ x : ℝ, |realGaussianSin x| ≤ C := by
  rcases exists_bound_dawson with ⟨M, hM⟩
  refine ⟨(2 / Real.sqrt Real.pi) * M, fun x ↦ ?_⟩
  rw [realGaussianSin_def, exp_neg_sq_mul_realErfi_eq_dawson, abs_mul]
  have hpos : 0 ≤ 2 / Real.sqrt Real.pi := by positivity
  rw [abs_of_nonneg hpos]
  exact mul_le_mul_of_nonneg_left (hM x) hpos

private lemma realGaussianSin_neg (x : ℝ) : realGaussianSin (-x) = -realGaussianSin x := by
  rw [realGaussianSin_def, realGaussianSin_def, neg_sq, Real.erfi_neg, mul_neg]

private lemma continuous_realGaussianSin : Continuous realGaussianSin := by
  have hfun : realGaussianSin = fun x : ℝ ↦ (2 / Real.sqrt Real.pi) * Real.dawson x := by
    ext x
    rw [realGaussianSin_def, exp_neg_sq_mul_realErfi_eq_dawson]
  rw [hfun]
  exact continuous_const.mul Real.continuous_dawson

/-- For an even integrable function `f : ℝ → ℂ`, the half-order Mittag--Leffler Fourier transform
reduces to the Gaussian-cosine integral because the odd Gaussian-sine part cancels. -/
theorem mlFourierTransform_two_even {f : ℝ → ℂ} (heven : ∀ x, f (-x) = f x)
    (hint : Integrable f) (k : ℝ) :
    mlFourierTransform 2 f k = ∫ x : ℝ, f x * Complex.exp (-((k : ℂ) * (x : ℂ)) ^ 2) := by
  rw [mlFourierTransform_def]
  have hdecomp : ∀ x : ℝ,
      f x * Complex.mittagLeffler (1 / ((2 : ℕ) : ℂ)) 1 (Complex.I * (k : ℂ) * (x : ℂ)) =
        f x * Complex.exp (-((k : ℂ) * (x : ℂ)) ^ 2) +
          f x * (Complex.I * (realGaussianSin (k * x) : ℂ)) := by
    intro x
    have h1 : Complex.mittagLeffler (1 / ((2 : ℕ) : ℂ)) 1 (Complex.I * (k : ℂ) * (x : ℂ)) =
        gaussianExp ((k * x : ℝ) : ℂ) := by
      rw [gaussianExp_def, Nat.cast_ofNat]
      congr 1
      push_cast
      ring
    rw [h1, gaussianExp_eq_cos_add_I_sin, gaussianCos_def, gaussianSin_ofReal, mul_add]
    congr 2
    push_cast
    ring
  simp_rw [hdecomp]
  have hint_cos : Integrable (fun x : ℝ ↦ f x * Complex.exp (-((k : ℂ) * (x : ℂ)) ^ 2)) := by
    have hmeas : AEStronglyMeasurable
        (fun x : ℝ ↦ Complex.exp (-((k : ℂ) * (x : ℂ)) ^ 2)) volume := by
      have hcont : Continuous (fun x : ℝ ↦ Complex.exp (-((k : ℂ) * (x : ℂ)) ^ 2)) := by fun_prop
      exact hcont.aestronglyMeasurable
    have hbd : ∀ᵐ x : ℝ ∂volume, ‖Complex.exp (-((k : ℂ) * (x : ℂ)) ^ 2)‖ ≤ 1 := by
      refine Filter.Eventually.of_forall fun x ↦ ?_
      have hcast : -((k : ℂ) * (x : ℂ)) ^ 2 = ((-(k * x) ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, ← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by nlinarith)
    simpa [mul_comm] using hint.bdd_mul hmeas hbd
  have hint_sin : Integrable (fun x : ℝ ↦ f x * (Complex.I * (realGaussianSin (k * x) : ℂ))) := by
    rcases exists_bound_realGaussianSin with ⟨C, hC⟩
    have hmeas : AEStronglyMeasurable
        (fun x : ℝ ↦ Complex.I * (realGaussianSin (k * x) : ℂ)) volume := by
      have hcont : Continuous (fun x : ℝ ↦ Complex.I * (realGaussianSin (k * x) : ℂ)) :=
        continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_realGaussianSin.comp (continuous_const.mul continuous_id)))
      exact hcont.aestronglyMeasurable
    have hbd : ∀ᵐ x : ℝ ∂volume, ‖Complex.I * (realGaussianSin (k * x) : ℂ)‖ ≤ C := by
      refine Filter.Eventually.of_forall fun x ↦ ?_
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact hC (k * x)
    simpa [mul_comm] using hint.bdd_mul hmeas hbd
  rw [MeasureTheory.integral_add hint_cos hint_sin]
  have hodd_zero : ∫ x : ℝ, f x * (Complex.I * (realGaussianSin (k * x) : ℂ)) = 0 := by
    let g : ℝ → ℂ := fun x ↦ f x * (Complex.I * (realGaussianSin (k * x) : ℂ))
    have hneg : ∀ x : ℝ, g (-x) = -g x := by
      intro x
      dsimp only [g]
      rw [heven x, mul_neg, realGaussianSin_neg, Complex.ofReal_neg]
      ring
    rw [← intervalIntegral.integral_Iic_add_Ioi (b := (0 : ℝ))
      hint_sin.integrableOn hint_sin.integrableOn]
    have hIic : ∫ x in Set.Iic (0 : ℝ), g x = -(∫ x in Set.Ioi (0 : ℝ), g x) := by
      calc ∫ x in Set.Iic (0 : ℝ), g x
          = ∫ x in Set.Iic (0 : ℝ), -(g (-x)) := by
            congr 1; ext x; rw [hneg, neg_neg]
        _ = -(∫ x in Set.Iic (0 : ℝ), g (-x)) := integral_neg _
        _ = -(∫ x in Set.Ioi (0 : ℝ), g x) := by
            rw [integral_comp_neg_Iic (c := (0 : ℝ)) (f := g), neg_zero]
    rw [hIic, neg_add_cancel]
  rw [hodd_zero, add_zero]

/-- Negative-frequency counterpart of `mlFourierTransform_two_even`. -/
theorem mlFourierTransformNeg_two_even {f : ℝ → ℂ} (heven : ∀ x, f (-x) = f x)
    (hint : Integrable f) (k : ℝ) :
    mlFourierTransformNeg 2 f k = ∫ x : ℝ, f x * Complex.exp (-((k : ℂ) * (x : ℂ)) ^ 2) := by
  have hrel : mlFourierTransformNeg 2 f k = mlFourierTransform 2 f (-k) := by
    rw [mlFourierTransformNeg_def, mlFourierTransform_def]
    congr 1
    ext x
    congr 2
    push_cast
    ring
  rw [hrel, mlFourierTransform_two_even heven hint (-k)]
  congr 1
  ext x
  congr 2
  push_cast
  ring

/-! ### Half-Order Mittag--Leffler Fourier Transform of `exp(-|x|)` -/

/-- Reduction of `ℱ_{1/2}[exp(-|x|)](k)` to twice the half-line integral over `(0, ∞)`. -/
theorem mlFourierTransform_two_exp_neg_abs_eq_Ioi (k : ℝ) :
    mlFourierTransform 2 (fun x : ℝ ↦ (Real.exp (-|x|) : ℂ)) k =
      ((2 * ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * Real.exp (-(k * x) ^ 2) : ℝ) : ℂ) := by
  have heven : ∀ x : ℝ, (Real.exp (-|-x|) : ℂ) = (Real.exp (-|x|) : ℂ) := fun x ↦ by
    simp [abs_neg]
  rw [mlFourierTransform_two_even heven integrable_exp_neg_abs_complex k]
  have hcast : ∀ x : ℝ,
      (Real.exp (-|x|) : ℂ) * Complex.exp (-((k : ℂ) * (x : ℂ)) ^ 2) =
        ((Real.exp (-|x|) * Real.exp (-(k * x) ^ 2) : ℝ) : ℂ) := by
    intro x
    push_cast
    rfl
  simp_rw [hcast]
  rw [show (∫ x : ℝ, ((Real.exp (-|x|) * Real.exp (-(k * x) ^ 2) : ℝ) : ℂ)) =
      ((∫ x : ℝ, Real.exp (-|x|) * Real.exp (-(k * x) ^ 2) : ℝ) : ℂ) from
    integral_ofReal]
  congr 1
  have habs : (fun x : ℝ ↦ Real.exp (-|x|) * Real.exp (-(k * x) ^ 2)) =
      fun x : ℝ ↦ (fun u : ℝ ↦ Real.exp (-u) * Real.exp (-(k * u) ^ 2)) |x| := by
    ext x
    simp [mul_pow, sq_abs]
  rw [habs]
  exact integral_comp_abs (f := fun u : ℝ ↦ Real.exp (-u) * Real.exp (-(k * u) ^ 2))

/-- Value at `k = 0`: `ℱ_{1/2}[exp(-|x|)](0) = 2`. -/
theorem mlFourierTransform_two_exp_neg_abs_zero :
    mlFourierTransform 2 (fun x : ℝ ↦ (Real.exp (-|x|) : ℂ)) 0 = 2 := by
  rw [mlFourierTransform_two_exp_neg_abs_eq_Ioi 0]
  simp only [zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
    Real.exp_zero, mul_one, integral_exp_neg_Ioi_zero, Complex.ofReal_ofNat]

/-- Closed-form evaluation of `ℱ_{1/2}[exp(-|x|)](k)` for `k ≠ 0` via the complementary error
function. -/
theorem mlFourierTransform_two_exp_neg_abs {k : ℝ} (hk : k ≠ 0) :
    mlFourierTransform 2 (fun x : ℝ ↦ (Real.exp (-|x|) : ℂ)) k =
      ((Real.sqrt Real.pi / |k| * Real.exp ((1 / (2 * k)) ^ 2) *
        TauCeti.Real.erfc (1 / (2 * |k|)) : ℝ) : ℂ) := by
  rw [mlFourierTransform_two_exp_neg_abs_eq_Ioi k]
  congr 1
  have habs : 0 < |k| := abs_pos.mpr hk
  let b : ℝ := 1 / (2 * |k|)
  have hsq : ∀ x : ℝ, Real.exp (-x) * Real.exp (-(k * x) ^ 2) =
      Real.exp ((1 / (2 * k)) ^ 2) * Real.exp (-(|k| * x + b) ^ 2) := by
    intro x
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    have hksq : |k| ^ 2 = k ^ 2 := sq_abs k
    have h2k : (1 / (2 * k)) ^ 2 = b ^ 2 := by
      dsimp only [b]
      rw [div_pow, div_pow, one_pow, mul_pow, mul_pow, hksq]
    have hab : 2 * |k| * b = 1 := by
      dsimp only [b]
      field_simp [habs.ne']
    calc -x + -(k * x) ^ 2 = -x - k ^ 2 * x ^ 2 := by ring
      _ = -(2 * |k| * b) * x - |k| ^ 2 * x ^ 2 := by rw [hab, hksq]; ring
      _ = b ^ 2 + -(|k| * x + b) ^ 2 := by ring
      _ = (1 / (2 * k)) ^ 2 + -(|k| * x + b) ^ 2 := by rw [h2k]
  simp_rw [hsq]
  rw [MeasureTheory.integral_const_mul]
  have hscale : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(|k| * x + b) ^ 2) =
      |k|⁻¹ * ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(u + b) ^ 2) := by
    have h := MeasureTheory.integral_comp_mul_left_Ioi
      (g := fun u : ℝ ↦ Real.exp (-(u + b) ^ 2)) (a := (0 : ℝ)) habs
    simpa [mul_zero, smul_eq_mul] using h
  have hshift : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(u + b) ^ 2) =
      ∫ t in Set.Ioi b, Real.exp (-t ^ 2) := by
    rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
      ← MeasureTheory.integral_indicator measurableSet_Ioi]
    have hind : (fun u : ℝ ↦ (Set.Ioi (0 : ℝ)).indicator
          (fun u : ℝ ↦ Real.exp (-(u + b) ^ 2)) u) =
        fun u : ℝ ↦ (Set.Ioi b).indicator (fun t : ℝ ↦ Real.exp (-t ^ 2)) (u + b) := by
      ext u
      by_cases hu : 0 < u
      · have hub : b < u + b := by linarith
        simp [Set.indicator_of_mem, hu, hub]
      · have hub : ¬ (b < u + b) := by linarith
        simp [Set.indicator_of_notMem, hu, hub]
    rw [hind]
    exact MeasureTheory.integral_add_right_eq_self
      (fun t : ℝ ↦ (Set.Ioi b).indicator (fun t : ℝ ↦ Real.exp (-t ^ 2)) t) b
  rw [hscale, hshift, TauCeti.Real.integral_Ioi_exp_neg_sq b]
  ring

/-- Disproof of the full-line integration limit `2 ∫_{-∞}^{∞} exp(-s) exp(-(k s)^2) ds`:
at `k = 1`, the full-line integral equals `2 √π exp(1/4)` whereas the true transform
equals `√π exp(1/4) erfc(1/2)` and `erfc(1/2) < 2`. -/
theorem erratum_mlFourier_exp_neg_abs_limits_false :
    ∃ k : ℝ, k ≠ 0 ∧
      ((2 * ∫ s : ℝ, Real.exp (-s) * Real.exp (-(k * s) ^ 2) : ℝ) : ℂ) ≠
        mlFourierTransform 2 (fun x : ℝ ↦ (Real.exp (-|x|) : ℂ)) k := by
  refine ⟨1, one_ne_zero, ?_⟩
  rw [mlFourierTransform_two_exp_neg_abs one_ne_zero]
  intro heq
  have hreal : 2 * ∫ s : ℝ, Real.exp (-s) * Real.exp (-(1 * s) ^ 2) =
      Real.sqrt Real.pi / |(1 : ℝ)| * Real.exp ((1 / (2 * 1)) ^ 2) *
        TauCeti.Real.erfc (1 / (2 * |(1 : ℝ)|)) :=
    Complex.ofReal_injective heq
  have hint : ∫ s : ℝ, Real.exp (-s) * Real.exp (-(1 * s) ^ 2) =
      Real.exp (1 / 4) * Real.sqrt Real.pi := by
    have hsq : ∀ s : ℝ, Real.exp (-s) * Real.exp (-(1 * s) ^ 2) =
        Real.exp (1 / 4) * Real.exp (-(s + 1 / 2) ^ 2) := by
      intro s
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    simp_rw [hsq]
    rw [MeasureTheory.integral_const_mul,
      MeasureTheory.integral_add_right_eq_self (fun t : ℝ ↦ Real.exp (-t ^ 2)) (1 / 2)]
    have hg := integral_gaussian (1 : ℝ)
    simp only [neg_mul, one_mul, div_one] at hg
    rw [hg]
  rw [hint, abs_one, div_one, mul_one] at hreal
  norm_num at hreal
  have hpos : 0 < Real.sqrt Real.pi * Real.exp (1 / 4 : ℝ) := by positivity
  have hlt : TauCeti.Real.erfc (1 / 2 : ℝ) < 2 := TauCeti.Real.erfc_lt_two (1 / 2)
  nlinarith

/-- Disproof of the `π / |k|` prefactor (in place of `√π / |k|`): at `k = 1`, the
two expressions differ by the factor `√π ≠ 1`. -/
theorem erratum_mlFourier_exp_neg_abs_pi_factor_false :
    ∃ k : ℝ, k ≠ 0 ∧
      ((Real.pi / |k| * Real.exp ((1 / (2 * k)) ^ 2) *
          TauCeti.Real.erfc (1 / (2 * |k|)) : ℝ) : ℂ) ≠
        mlFourierTransform 2 (fun x : ℝ ↦ (Real.exp (-|x|) : ℂ)) k := by
  refine ⟨1, one_ne_zero, ?_⟩
  rw [mlFourierTransform_two_exp_neg_abs one_ne_zero]
  intro heq
  have hreal : Real.pi / |(1 : ℝ)| * Real.exp ((1 / (2 * 1)) ^ 2) *
        TauCeti.Real.erfc (1 / (2 * |(1 : ℝ)|)) =
      Real.sqrt Real.pi / |(1 : ℝ)| * Real.exp ((1 / (2 * 1)) ^ 2) *
        TauCeti.Real.erfc (1 / (2 * |(1 : ℝ)|)) :=
    Complex.ofReal_injective heq
  simp only [abs_one, div_one, mul_one] at hreal
  have hfactor : 0 < Real.exp ((1 / 2 : ℝ) ^ 2) * TauCeti.Real.erfc (1 / 2 : ℝ) :=
    mul_pos (Real.exp_pos _) (TauCeti.Real.erfc_pos _)
  have hpi : Real.pi = Real.sqrt Real.pi := by
    have hmul : (Real.pi - Real.sqrt Real.pi) *
        (Real.exp ((1 / 2 : ℝ) ^ 2) * TauCeti.Real.erfc (1 / 2 : ℝ)) = 0 := by
      linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hfactor.ne')
  have hpi_gt : (1 : ℝ) < Real.pi := by linarith [Real.two_le_pi]
  have hsq : Real.sqrt Real.pi < Real.pi := by
    have hlt : Real.sqrt Real.pi < Real.sqrt (Real.pi ^ 2) := by
      refine Real.sqrt_lt_sqrt Real.pi_pos.le ?_
      nlinarith
    rwa [Real.sqrt_sq Real.pi_pos.le] at hlt
  linarith

/-! ### Umbral Operator `d̂`, Central Binomial Series, and Gaussian `g_2`-Fourier Transform -/

/-- Even umbral vacuum values `d̂^{2r} φ₀ = (2r)! / r!`. -/
theorem umbralD_two_mul (r : ℕ) :
    umbralD (2 * r) = ((2 * r).factorial : ℂ) / (r.factorial : ℂ) := by
  rw [umbralD_def]
  congr 1
  have harg : ((2 * r : ℕ) : ℂ) / 2 + 1 = (r : ℂ) + 1 := by
    push_cast; ring
  rw [harg, Complex.Gamma_nat_eq_factorial]

/-- Divided even umbral vacuum values recover the central binomial coefficients
`d̂^{2r} φ₀ / r! = C(2r, r)`. -/
theorem umbralD_two_mul_div_factorial (r : ℕ) :
    umbralD (2 * r) / (r.factorial : ℂ) = ((Nat.centralBinom r : ℕ) : ℂ) := by
  rw [umbralD_two_mul, div_div]
  have hcb : Nat.centralBinom r * (r.factorial * r.factorial) = (2 * r).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show r ≤ 2 * r by omega)
    rw [show 2 * r - r = r by omega] at h
    rw [Nat.centralBinom_eq_two_mul_choose]
    linarith
  have hcb_c : ((Nat.centralBinom r : ℕ) : ℂ) * ((r.factorial : ℂ) * (r.factorial : ℂ)) =
      ((2 * r).factorial : ℂ) := by
    exact_mod_cast hcb
  have hfac : ((r.factorial : ℂ) * (r.factorial : ℂ)) ≠ 0 := by
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r))
  rw [div_eq_iff hfac, hcb_c]

/-- Umbral exponential series representation of `E_{1/2, 1}(z)` via `d̂^r φ₀`. -/
theorem mittagLeffler_half_eq_umbralD_tsum (z : ℂ) :
    Complex.mittagLeffler (1 / 2) 1 z = ∑' r : ℕ, z ^ r / (r.factorial : ℂ) * umbralD r := by
  rw [Complex.mittagLeffler_def]
  congr 1
  ext r
  rw [umbralD_def]
  have hfac : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have harg : (1 / 2 : ℂ) * (r : ℂ) + 1 = (r : ℂ) / 2 + 1 := by ring
  rw [harg]
  field_simp [hfac]

private lemma multichoose_half_mul_four_pow (r : ℕ) :
    Ring.multichoose (1 / 2 : ℂ) r * (4 : ℂ) ^ r = ((Nat.centralBinom r : ℕ) : ℂ) := by
  induction r with
  | zero =>
    simp
  | succ n ih =>
    have hrec : ((n + 1 : ℕ) : ℂ) * Ring.multichoose (1 / 2 : ℂ) (n + 1) =
        Ring.multichoose (1 / 2 : ℂ) n * ((1 / 2 : ℂ) + (n : ℂ)) := by
      have h1 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (1 / 2 : ℂ) (n + 1)
      have h0 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (1 / 2 : ℂ) n
      rw [Polynomial.ascPochhammer_smeval_eq_eval, ascPochhammer_succ_eval,
        ← Polynomial.ascPochhammer_smeval_eq_eval, ← h0] at h1
      simp only [nsmul_eq_mul, Nat.factorial_succ, Nat.cast_mul] at h1
      have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      apply mul_left_cancel₀ hfac
      linear_combination h1
    have hcb : ((n + 1 : ℕ) : ℂ) * ((Nat.centralBinom (n + 1) : ℕ) : ℂ) =
        2 * (2 * (n : ℂ) + 1) * ((Nat.centralBinom n : ℕ) : ℂ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ n
    have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    apply mul_left_cancel₀ hn1
    rw [hcb, ← ih, pow_succ]
    calc ((n + 1 : ℕ) : ℂ) * (Ring.multichoose (1 / 2 : ℂ) (n + 1) * ((4 : ℂ) ^ n * 4))
        = (((n + 1 : ℕ) : ℂ) * Ring.multichoose (1 / 2 : ℂ) (n + 1)) * (4 : ℂ) ^ n * 4 := by
          ring
      _ = (Ring.multichoose (1 / 2 : ℂ) n * ((1 / 2 : ℂ) + (n : ℂ))) * (4 : ℂ) ^ n * 4 := by
          rw [hrec]
      _ = 2 * (2 * (n : ℂ) + 1) * (Ring.multichoose (1 / 2 : ℂ) n * (4 : ℂ) ^ n) := by ring

/-- Complex generating function for the central binomial coefficients:
`∑_{r=0}^∞ C(2r, r) z^r = (1 - 4z)^{-1/2}` for `‖z‖ < 1 / 4`. -/
theorem hasSum_centralBinom_pow {z : ℂ} (hz : ‖z‖ < 1 / 4) :
    HasSum (fun r : ℕ ↦ ((Nat.centralBinom r : ℕ) : ℂ) * z ^ r)
      (1 / (1 - 4 * z) ^ (1 / 2 : ℂ)) := by
  have h4z : ‖(4 : ℂ) * z‖ < 1 := by
    rw [norm_mul]
    have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
    rw [h4]
    linarith
  have hsum := TauCeti.hasSum_multichoose_mul_geometric_complex_of_norm_lt_one
    (r := (1 / 2 : ℂ)) h4z
  refine hsum.congr_fun fun r ↦ ?_
  rw [mul_pow, ← mul_assoc, multichoose_half_mul_four_pow]

/-- Complex Gaussian Fourier integral `∫ exp(-a x^2) exp(i q x) dx = √(π / a) exp(-q^2 / (4a))`
for `a > 0` and `q ∈ ℂ`. -/
theorem gaussian_ordinary_fourier {a : ℝ} (ha : 0 < a) (q : ℂ) :
    ∫ x : ℝ, Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2) * Complex.exp (Complex.I * q * (x : ℂ)) =
      ((Real.sqrt (Real.pi / a) : ℝ) : ℂ) * Complex.exp (-q ^ 2 / (4 * (a : ℂ))) := by
  have hre : 0 < (a : ℂ).re := by simpa using ha
  have h := fourierIntegral_gaussian hre q
  have hcomm : (fun x : ℝ ↦ Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2) *
      Complex.exp (Complex.I * q * (x : ℂ))) =
      (fun x : ℝ ↦ Complex.exp (Complex.I * q * (x : ℂ)) *
        Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2)) := by
    ext x; ring
  rw [hcomm, h]
  congr 1
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (div_nonneg Real.pi_pos.le ha.le)]
  push_cast
  rfl

private lemma integrable_complex_gaussian {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ ↦ Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2)) := by
  have hfun : (fun x : ℝ ↦ Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2)) =
      fun x : ℝ ↦ ((Real.exp (-a * x ^ 2) : ℝ) : ℂ) := by
    ext x
    rw [Complex.ofReal_exp]
    push_cast
    rfl
  rw [hfun]
  exact (integrable_exp_neg_mul_sq ha).ofReal

/-- Half-order Mittag--Leffler Fourier transform of a centered Gaussian in the form
`√(π / (a + k^2))`. -/
theorem mlFourierTransform_two_gaussian_eq_sqrt_div {a : ℝ} (ha : 0 < a) (k : ℝ) :
    mlFourierTransform 2 (fun x : ℝ ↦ Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2)) k =
      ((Real.sqrt (Real.pi / (a + k ^ 2)) : ℝ) : ℂ) := by
  have heven : ∀ x : ℝ, Complex.exp (-(a : ℂ) * ((-x : ℝ) : ℂ) ^ 2) =
      Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2) := fun x ↦ by
    push_cast; ring_nf
  rw [mlFourierTransform_two_even heven (integrable_complex_gaussian ha) k]
  have hcomb : ∀ x : ℝ,
      Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2) * Complex.exp (-((k : ℂ) * (x : ℂ)) ^ 2) =
        ((Real.exp (-(a + k ^ 2) * x ^ 2) : ℝ) : ℂ) := by
    intro x
    rw [← Complex.exp_add, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  simp_rw [hcomb]
  rw [show (∫ x : ℝ, ((Real.exp (-(a + k ^ 2) * x ^ 2) : ℝ) : ℂ)) =
      ((∫ x : ℝ, Real.exp (-(a + k ^ 2) * x ^ 2) : ℝ) : ℂ) from integral_ofReal,
    integral_gaussian (a + k ^ 2)]

/-- Half-order Mittag--Leffler Fourier transform of a centered Gaussian in the factored form
`√(π / a) * (1 / √(1 + k^2 / a))`. -/
theorem mlFourierTransform_two_gaussian {a : ℝ} (ha : 0 < a) (k : ℝ) :
    mlFourierTransform 2 (fun x : ℝ ↦ Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2)) k =
      ((Real.sqrt (Real.pi / a) * (1 / Real.sqrt (1 + k ^ 2 / a)) : ℝ) : ℂ) := by
  rw [mlFourierTransform_two_gaussian_eq_sqrt_div ha k]
  congr 1
  have hdiv : Real.pi / (a + k ^ 2) = (Real.pi / a) / (1 + k ^ 2 / a) := by
    have h1 : a + k ^ 2 = a * (1 + k ^ 2 / a) := by field_simp [ha.ne']
    rw [h1, div_mul_eq_div_div]
  rw [hdiv, Real.sqrt_div (div_nonneg Real.pi_pos.le ha.le), div_eq_mul_one_div]

/-- Negative-frequency counterpart of `mlFourierTransform_two_gaussian_eq_sqrt_div`. -/
theorem mlFourierTransformNeg_two_gaussian {a : ℝ} (ha : 0 < a) (k : ℝ) :
    mlFourierTransformNeg 2 (fun x : ℝ ↦ Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2)) k =
      ((Real.sqrt (Real.pi / (a + k ^ 2)) : ℝ) : ℂ) := by
  have hrel :
      mlFourierTransformNeg 2 (fun x : ℝ ↦ Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2)) k =
        mlFourierTransform 2 (fun x : ℝ ↦ Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2)) (-k) := by
    rw [mlFourierTransformNeg_def, mlFourierTransform_def]
    congr 1
    ext x
    congr 2
    push_cast
    ring
  rw [hrel, mlFourierTransform_two_gaussian_eq_sqrt_div ha (-k), neg_sq]

/-- Convergent umbral central-binomial power series for `ℱ_{1/2}[exp(-a x^2)](k)` when `k^2 < a`. -/
theorem mlFourierTransform_two_gaussian_eq_tsum {a : ℝ} (ha : 0 < a) {k : ℝ} (hk : k ^ 2 < a) :
    mlFourierTransform 2 (fun x : ℝ ↦ Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2)) k =
      ((Real.sqrt (Real.pi / a) : ℝ) : ℂ) *
        ∑' r : ℕ, (-(k : ℂ) ^ 2 / (4 * (a : ℂ))) ^ r * ((Nat.centralBinom r : ℕ) : ℂ) := by
  rw [mlFourierTransform_two_gaussian ha k]
  let z : ℂ := -(k : ℂ) ^ 2 / (4 * (a : ℂ))
  have hz : ‖z‖ < 1 / 4 := by
    dsimp only [z]
    rw [norm_div, norm_neg, norm_pow, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ha, sq_abs]
    have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
    rw [h4]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hsum := hasSum_centralBinom_pow hz
  have htsum : ∑' r : ℕ, z ^ r * ((Nat.centralBinom r : ℕ) : ℂ) =
      1 / (1 - 4 * z) ^ (1 / 2 : ℂ) := by
    have hcomm : (fun r : ℕ ↦ z ^ r * ((Nat.centralBinom r : ℕ) : ℂ)) =
        fun r : ℕ ↦ ((Nat.centralBinom r : ℕ) : ℂ) * z ^ r := by
      ext r; ring
    rw [hcomm, hsum.tsum_eq]
  rw [htsum]
  have h14z : 1 - 4 * z = ((1 + k ^ 2 / a : ℝ) : ℂ) := by
    dsimp only [z]
    have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    push_cast
    field_simp [ha']
    ring
  rw [h14z]
  have hpos : 0 ≤ 1 + k ^ 2 / a := by positivity
  have hsqrt : ((1 + k ^ 2 / a : ℝ) : ℂ) ^ (1 / 2 : ℂ) =
      ((Real.sqrt (1 + k ^ 2 / a) : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hpos]
    push_cast
    rfl
  rw [hsqrt]
  push_cast
  rfl

/-! ### Erratum Disproofs -/

/-- Disproof of the concluding-remarks formula `ĉ^r φ₀ = 1 / (r + 1)`: at `r = 2`,
`ĉ^2 φ₀ = 1 / Γ(3) = 1 / 2 ≠ 1 / 3`. -/
theorem erratum_concluding_umbralC_false :
    ∃ r : ℕ, umbralC (r : ℂ) ≠ 1 / ((r : ℂ) + 1) := by
  refine ⟨2, ?_⟩
  rw [umbralC_def]
  have hG : Complex.Gamma (1 + ((2 : ℕ) : ℂ)) = (2 : ℂ) := by
    have h := Complex.Gamma_nat_eq_factorial 2
    rw [add_comm]
    simpa [Nat.factorial] using h
  rw [hG]
  norm_num

/-- Disproof of the umbral series written without the exponent `^r` on `(-k^2 / (4a))`:
for `a = 1, k = 1`, the terms do not tend to zero, so the series fails to converge. -/
theorem erratum_gaussian_series_missing_pow_false :
    ∃ (a k : ℝ), 0 < a ∧ k ≠ 0 ∧
      ¬ Summable (fun r : ℕ ↦
        (-(k : ℂ) ^ 2 / (4 * (a : ℂ))) * ((Nat.centralBinom r : ℕ) : ℂ)) := by
  refine ⟨1, 1, one_pos, one_ne_zero, ?_⟩
  intro hsum
  have hlim := Metric.tendsto_atTop.mp hsum.tendsto_atTop_zero (1 / 4) (by norm_num)
  rcases hlim with ⟨N, hN⟩
  have hlt := hN N le_rfl
  rw [dist_zero_right, Complex.ofReal_one, norm_mul, norm_div, norm_neg, norm_pow, norm_mul] at hlt
  have h1 : ‖(1 : ℂ)‖ = 1 := norm_one
  have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
  rw [h1, h4, Complex.norm_natCast] at hlt
  norm_num at hlt
  exact (Nat.centralBinom_pos N).ne' hlt

end

end Papers.arxiv_2606_05213
