module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksii Kachaiev, "A short operator proof
   of Hoeffding inequalities for Markov chains", arXiv:2609.23098 (v1),
   https://arxiv.org/abs/2609.23098. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Interpolation.StripLogPoisson
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Golden–Thompson Phase Measure, Strip Conformal Map, and Matrix Exponential Product

Foundation layer for the bounded multi-matrix Golden–Thompson inequality
(Garg–Lee–Song–Srivastava 2018, Theorem 3.4 at Schatten exponent `p = π / 4`) used in
Section 3 (`eq:matrix-gt`) of Oleksii Kachaiev, *"A short operator proof of Hoeffding inequalities
for Markov chains"* (`arXiv:2609.23098v1`).

## Main declarations

* `frobeniusNormSq`, `frobeniusNormSq_nonneg`, `frobeniusNormSq_eq_trace_re`,
  `trace_conjTranspose_mul_self`: squared Hilbert–Schmidt (Frobenius) norm on `Matrix d d ℂ`.
* `gtPhaseMeasure`, `integral_gtPhaseMeasure`: probability measure `(1 / 2) * cos φ dφ` on
  `[-π / 2, π / 2]`.
* `stripTan`, `gtAngle`, `norm_stripTan_le_two`, `stripTan_imag_axis`,
  `stripTan_one_add_imag_axis`, `hasDerivAt_gtAngle`, `strictMono_gtAngle`, `range_gtAngle`,
  `half_cos_gtAngle_mul_deriv`, `hasDerivAt_stripTan_zero`: conformal strip map
  `tan (π w / 4)` and boundary phase bijection `2 * arctan (tanh (π y / 4))`.
* `stripMatrixProd`, `diffContOnCl_stripMatrixProd`, `norm_stripMatrixProd_le`,
  `exp_stripTan_imag_mem_unitary`, `norm_exp_stripTan_imag_le_one`,
  `stripMatrixProd_imag_mem_unitary`, `stripMatrixProd_one_add_imag_eq`: analytic ordered
  matrix exponential product on `verticalStrip 0 1` and its boundary properties.

## Source correspondence

* Section 3, Matrix Golden–Thompson setup (`main.tex`,
  lines 678–688): `gtPhaseMeasure`, `stripTan`, `gtAngle`, `stripMatrixProd`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_23098

noncomputable section

open Complex Complex.HadamardThreeLines Filter MeasureTheory Set Topology
open scoped ENNReal Interval Matrix Real

private abbrev CMat (d : Type*) := Matrix d d ℂ

/-! ### 1. Hilbert–Schmidt Norm and Phase Probability Measure -/

/-- Squared Hilbert–Schmidt (Frobenius) norm `∑ i, ∑ j, ‖A i j‖ ^ 2` of a complex matrix. -/
def frobeniusNormSq {d : Type*} [Fintype d] (A : Matrix d d ℂ) : ℝ :=
  ∑ i : d, ∑ j : d, ‖A i j‖ ^ 2

/-- Unfolding formula for `frobeniusNormSq`. -/
theorem frobeniusNormSq_def {d : Type*} [Fintype d] (A : Matrix d d ℂ) :
    frobeniusNormSq A = ∑ i : d, ∑ j : d, ‖A i j‖ ^ 2 :=
  (rfl)

/-- Nonnegativity of `frobeniusNormSq`. -/
theorem frobeniusNormSq_nonneg {d : Type*} [Fintype d] (A : Matrix d d ℂ) :
    0 ≤ frobeniusNormSq A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `frobeniusNormSq A` equals the real part of `Tr (Aᴴ * A)`. -/
theorem frobeniusNormSq_eq_trace_re {d : Type*} [Fintype d] (A : Matrix d d ℂ) :
    frobeniusNormSq A = (Aᴴ * A).trace.re := by
  simp only [frobeniusNormSq_def, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def, Complex.re_sum,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring

/-- The complex trace of `Aᴴ * A` equals `(frobeniusNormSq A : ℂ)`. -/
theorem trace_conjTranspose_mul_self {d : Type*} [Fintype d] (A : Matrix d d ℂ) :
    (Aᴴ * A).trace = (frobeniusNormSq A : ℂ) := by
  refine Complex.ext ?_ ?_
  · rw [Complex.ofReal_re, frobeniusNormSq_eq_trace_re]
  · simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Matrix.conjTranspose_apply, RCLike.star_def, Complex.im_sum, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_im]
    exact Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun i _ ↦ by ring

/-- The probability measure `(1 / 2) * cos φ dφ` supported on `[-π / 2, π / 2]`. -/
def gtPhaseMeasure : Measure ℝ :=
  (volume.restrict (Icc (-Real.pi / 2) (Real.pi / 2))).withDensity
    (fun φ ↦ ENNReal.ofReal ((1 / 2) * Real.cos φ))

/-- Definition lemma for `gtPhaseMeasure`. -/
theorem gtPhaseMeasure_def :
    gtPhaseMeasure =
      (volume.restrict (Icc (-Real.pi / 2) (Real.pi / 2))).withDensity
        (fun φ ↦ ENNReal.ofReal ((1 / 2) * Real.cos φ)) :=
  (rfl)

private lemma integral_half_cos_Icc :
    ∫ φ in Icc (-Real.pi / 2) (Real.pi / 2), (1 / 2) * Real.cos φ = 1 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    intervalIntegral.integral_const_mul, integral_cos,
    show -Real.pi / 2 = -(Real.pi / 2) by ring, Real.sin_neg, Real.sin_pi_div_two]
  norm_num

/-- `gtPhaseMeasure` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureGtPhaseMeasure : IsProbabilityMeasure gtPhaseMeasure where
  measure_univ := by
    have hint : IntegrableOn (fun φ : ℝ ↦ (1 / 2) * Real.cos φ)
        (Icc (-Real.pi / 2) (Real.pi / 2)) :=
      (continuous_const.mul Real.continuous_cos).continuousOn.integrableOn_Icc
    rw [gtPhaseMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hint
        (ae_restrict_of_forall_mem measurableSet_Icc fun φ hφ ↦ mul_nonneg (by positivity)
          (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1], by linarith [hφ.2]⟩)),
      integral_half_cos_Icc, ENNReal.ofReal_one]

/-- Integration against `gtPhaseMeasure` unfolds to the weighted Lebesgue integral on
`[-π / 2, π / 2]`. -/
theorem integral_gtPhaseMeasure (f : ℝ → ℝ) :
    ∫ φ, f φ ∂gtPhaseMeasure =
      ∫ φ in Icc (-Real.pi / 2) (Real.pi / 2), ((1 / 2) * Real.cos φ) * f φ := by
  have hmeas : Measurable fun φ : ℝ ↦ Real.toNNReal ((1 / 2) * Real.cos φ) :=
    (measurable_const.mul Real.measurable_cos).real_toNNReal
  rw [gtPhaseMeasure_def,
    show (fun φ : ℝ ↦ ENNReal.ofReal ((1 / 2) * Real.cos φ)) =
      fun φ : ℝ ↦ (Real.toNNReal ((1 / 2) * Real.cos φ) : ℝ≥0∞) from (rfl),
    integral_withDensity_eq_integral_smul hmeas]
  refine setIntegral_congr_fun measurableSet_Icc fun φ hφ ↦ ?_
  rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (mul_nonneg (by positivity)
    (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1], by linarith [hφ.2]⟩))]

/-! ### 2. Conformal Strip Map `stripTan` and Boundary Phase `gtAngle` -/

/-- The conformal map `w ↦ Complex.tan (Real.pi * w / 4)` sending the unit vertical strip
`0 ≤ Re w ≤ 1` onto the closed right half-plane intersected with the closed disk of radius `2`. -/
def stripTan (w : ℂ) : ℂ := Complex.tan (Real.pi * w / 4)

/-- Unfolding formula for `stripTan`. -/
theorem stripTan_def (w : ℂ) : stripTan w = Complex.tan (Real.pi * w / 4) := (rfl)

/-- Boundary phase bijection `y ↦ 2 * Real.arctan (Real.tanh (Real.pi * y / 4))` from `ℝ` onto
`(-π / 2, π / 2)`. -/
def gtAngle (y : ℝ) : ℝ := 2 * Real.arctan (Real.tanh (Real.pi * y / 4))

/-- Unfolding formula for `gtAngle`. -/
theorem gtAngle_def (y : ℝ) : gtAngle y = 2 * Real.arctan (Real.tanh (Real.pi * y / 4)) := (rfl)

private lemma norm_sq_sin_ofReal_add_mul_I (a b : ℝ) :
    ‖Complex.sin ((a : ℂ) + (b : ℂ) * I)‖ ^ 2 = Real.sin a ^ 2 + Real.sinh b ^ 2 := by
  rw [Complex.sin_add_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh,
    ← Complex.ofReal_cosh, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.sq_norm,
    Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, I_re, I_im,
    Complex.add_im, Complex.mul_im]
  nlinarith [Real.cosh_sq_sub_sinh_sq b, Real.sin_sq_add_cos_sq a, sq_nonneg (Real.sin a),
    sq_nonneg (Real.sinh b)]

private lemma norm_sq_cos_ofReal_add_mul_I (a b : ℝ) :
    ‖Complex.cos ((a : ℂ) + (b : ℂ) * I)‖ ^ 2 = Real.cos a ^ 2 + Real.sinh b ^ 2 := by
  rw [Complex.cos_add_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh,
    ← Complex.ofReal_cosh, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.sq_norm,
    Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, I_re, I_im,
    Complex.sub_im, Complex.mul_im]
  nlinarith [Real.cosh_sq_sub_sinh_sq b, Real.sin_sq_add_cos_sq a, sq_nonneg (Real.cos a),
    sq_nonneg (Real.sinh b)]

private lemma one_half_le_cos_sq_of_mem_strip {w : ℂ} (hw : w ∈ verticalClosedStrip 0 1) :
    (1 / 2 : ℝ) ≤ Real.cos (Real.pi * w.re / 4) ^ 2 := by
  linarith [Real.cos_two_mul (Real.pi * w.re / 4), Real.cos_nonneg_of_mem_Icc
    (⟨by nlinarith [Real.pi_pos, hw.1], by nlinarith [Real.pi_pos, hw.2]⟩ :
      2 * (Real.pi * w.re / 4) ∈ Icc (-(Real.pi / 2)) (Real.pi / 2))]

/-- `stripTan w` is bounded in norm by `2` throughout the closed unit vertical strip
`0 ≤ Re w ≤ 1`. -/
theorem norm_stripTan_le_two {w : ℂ} (hw : w ∈ verticalClosedStrip 0 1) : ‖stripTan w‖ ≤ 2 := by
  set a : ℝ := Real.pi * w.re / 4; set b : ℝ := Real.pi * w.im / 4
  have harg : (Real.pi : ℂ) * w / 4 = (a : ℂ) + (b : ℂ) * I := by apply Complex.ext <;> simp [a, b]
  have hcos_sq := one_half_le_cos_sq_of_mem_strip hw
  have hcos_pos : 0 < ‖Complex.cos ((a : ℂ) + (b : ℂ) * I)‖ :=
    lt_of_le_of_ne (norm_nonneg _) (Ne.symm (sq_pos_iff.1 (by
      rw [norm_sq_cos_ofReal_add_mul_I]; nlinarith [sq_nonneg (Real.sinh b)])))
  rw [stripTan_def, harg, Complex.tan_eq_sin_div_cos, norm_div, div_le_iff₀ hcos_pos]
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [mul_pow, norm_sq_sin_ofReal_add_mul_I, norm_sq_cos_ofReal_add_mul_I]
  nlinarith [Real.sin_sq_add_cos_sq a, sq_nonneg (Real.sinh b)]

/-- On the imaginary axis `w = i y`, `stripTan` takes purely imaginary values
`Real.tanh (π y / 4) * I`. -/
theorem stripTan_imag_axis (y : ℝ) :
    stripTan ((y : ℂ) * I) = (Real.tanh (Real.pi * y / 4) : ℂ) * I := by
  have harg : (Real.pi : ℂ) * ((y : ℂ) * I) / 4 = ((Real.pi * y / 4 : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp
  rw [stripTan_def, harg, Complex.tan_mul_I, ← Complex.ofReal_tanh]

/-- On the right boundary `w = 1 + i y`, `stripTan` lies on the unit circle with phase
`gtAngle y`. -/
theorem stripTan_one_add_imag_axis (y : ℝ) :
    stripTan (1 + (y : ℂ) * I) = Complex.exp ((gtAngle y : ℂ) * I) := by
  set b : ℝ := Real.pi * y / 4; set t : ℝ := Real.tanh b; set α : ℝ := Real.arctan t
  have harg : (Real.pi : ℂ) * (1 + (y : ℂ) * I) / 4 = ((Real.pi / 4 : ℝ) : ℂ) + (b : ℂ) * I := by
    apply Complex.ext <;> simp [b]
  have htan_lhs : stripTan (1 + (y : ℂ) * I) = (1 + (t : ℂ) * I) / (1 - (t : ℂ) * I) := by
    rw [stripTan_def, harg, Complex.tan_add']
    · rw [← Complex.ofReal_tan, Real.tan_pi_div_four, Complex.ofReal_one, Complex.tan_mul_I,
        ← Complex.ofReal_tanh]; simp [t]
    · refine ⟨fun k hk ↦ ?_, fun l hl ↦ ?_⟩
      · have hre : Real.pi * 4⁻¹ = (2 * (k : ℝ) + 1) * Real.pi * 2⁻¹ := by
          simpa [div_eq_mul_inv] using congrArg Complex.re hk
        have h1 : (1 : ℝ) = (2 * (k : ℝ) + 1) * 2 := by
          have hmul := congrArg (· * (4 * Real.pi⁻¹)) hre
          have hpi := Real.pi_ne_zero
          ring_nf at hmul
          rw [mul_inv_cancel₀ hpi] at hmul; linarith
        have hk0 : (2 * k + 1 : ℤ) * 2 = 1 := by exact_mod_cast h1.symm
        omega
      · have hre : (2 * (l : ℝ) + 1) * Real.pi * 2⁻¹ = 0 := by
          simpa [div_eq_mul_inv] using congrArg Complex.re hl
        have hl0 : (2 * l + 1 : ℤ) = 0 := by
          have h0 : (2 * (l : ℝ) + 1) = 0 := by
            have := Real.pi_ne_zero
            rcases mul_eq_zero.1 hre with h1 | h2
            · exact (mul_eq_zero.1 h1).resolve_right this
            · norm_num at h2
          exact_mod_cast (show ((2 * l + 1 : ℤ) : ℝ) = 0 by push_cast; exact h0)
        omega
  have hsin_eq : Real.sin α = t * Real.cos α := by
    have htan_α : Real.tan α = t := Real.tan_arctan t
    rwa [Real.tan_eq_sin_div_cos, div_eq_iff (Real.cos_arctan_pos t).ne'] at htan_α
  have hcos_sq : (Real.cos α : ℂ) ^ 2 * ((1 + (t : ℂ) * I) * (1 - (t : ℂ) * I)) = 1 := by
    have hreal : Real.cos α ^ 2 * (1 + t ^ 2) = 1 := by
      have hsc := Real.sin_sq_add_cos_sq α; rw [hsin_eq] at hsc; nlinarith
    calc (Real.cos α : ℂ) ^ 2 * ((1 + (t : ℂ) * I) * (1 - (t : ℂ) * I))
        = (Real.cos α : ℂ) ^ 2 * (1 - (t : ℂ) ^ 2 * I ^ 2) := by ring
      _ = ((Real.cos α ^ 2 * (1 + t ^ 2) : ℝ) : ℂ) := by rw [I_sq]; push_cast; ring
      _ = 1 := by exact_mod_cast hreal
  have hsub_ne : (1 - (t : ℂ) * I) ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero, mul_zero] at hcos_sq; exact zero_ne_one hcos_sq
  have hexp_rhs : Complex.exp ((gtAngle y : ℂ) * I) = (1 + (t : ℂ) * I) / (1 - (t : ℂ) * I) := by
    have h2 : (gtAngle y : ℂ) * I = (α : ℂ) * I + (α : ℂ) * I := by
      rw [gtAngle_def]
      dsimp [α, t, b]
      push_cast; ring
    rw [h2, Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      hsin_eq, Complex.ofReal_mul, eq_div_iff hsub_ne]
    calc (((Real.cos α : ℂ) + (t : ℂ) * (Real.cos α : ℂ) * I) *
            ((Real.cos α : ℂ) + (t : ℂ) * (Real.cos α : ℂ) * I)) * (1 - (t : ℂ) * I)
        = (1 + (t : ℂ) * I) *
            ((Real.cos α : ℂ) ^ 2 * ((1 + (t : ℂ) * I) * (1 - (t : ℂ) * I))) := by ring
      _ = 1 + (t : ℂ) * I := by rw [hcos_sq, mul_one]
  rw [htan_lhs, hexp_rhs]

private lemma tanh_mem_Ioo (u : ℝ) : Real.tanh u ∈ Ioo (-1) 1 := by
  rw [Real.tanh_eq_sinh_div_cosh]
  have hch : 0 < Real.cosh u := Real.cosh_pos u
  rw [mem_Ioo, lt_div_iff₀ hch, div_lt_iff₀ hch, Real.sinh_eq, Real.cosh_eq]
  exact ⟨by linarith [Real.exp_pos u, Real.exp_pos (-u)],
    by linarith [Real.exp_pos u, Real.exp_pos (-u)]⟩

/-- `gtAngle y` lies strictly in `(-π / 2, π / 2)` for every `y : ℝ`. -/
theorem gtAngle_mem_Ioo (y : ℝ) : gtAngle y ∈ Ioo (-Real.pi / 2) (Real.pi / 2) := by
  have ht := tanh_mem_Ioo (Real.pi * y / 4)
  have h1 : -(Real.pi / 4) < Real.arctan (Real.tanh (Real.pi * y / 4)) := by
    rw [← Real.arctan_one, ← Real.arctan_neg]; exact Real.arctan_strictMono ht.1
  have h2 : Real.arctan (Real.tanh (Real.pi * y / 4)) < Real.pi / 4 := by
    rw [← Real.arctan_one]; exact Real.arctan_strictMono ht.2
  rw [gtAngle_def, mem_Ioo]; exact ⟨by linarith, by linarith⟩

private lemma hasDerivAt_real_tanh (u : ℝ) : HasDerivAt Real.tanh (1 / Real.cosh u ^ 2) u := by
  have h1 := (Real.hasDerivAt_sinh u).div (Real.hasDerivAt_cosh u) (Real.cosh_pos u).ne'
  rw [show Real.sinh / Real.cosh = Real.tanh from
    funext fun x ↦ (Real.tanh_eq_sinh_div_cosh x).symm] at h1
  refine h1.congr_deriv ?_
  have hsc := Real.cosh_sq_sub_sinh_sq u; congr 1; nlinarith

/-- Derivative formula for `gtAngle` at every `y : ℝ`. -/
theorem hasDerivAt_gtAngle (y : ℝ) :
    HasDerivAt gtAngle (Real.pi / (2 * Real.cosh (Real.pi * y / 2))) y := by
  set u : ℝ := Real.pi * y / 4
  have hu : HasDerivAt (fun x : ℝ ↦ Real.pi * x / 4) (Real.pi / 4) y := by
    simpa using ((hasDerivAt_id y).const_mul Real.pi).div_const 4
  have hth : HasDerivAt (fun x : ℝ ↦ Real.tanh (Real.pi * x / 4))
      ((1 / Real.cosh u ^ 2) * (Real.pi / 4)) y := by
    simpa [Function.comp_def] using
      HasDerivAt.comp (h₂ := fun x : ℝ ↦ Real.tanh x) y (hasDerivAt_real_tanh u) hu
  have harc : HasDerivAt (fun x : ℝ ↦ 2 * Real.arctan (Real.tanh (Real.pi * x / 4)))
      (2 * ((1 / (1 + Real.tanh u ^ 2)) * ((1 / Real.cosh u ^ 2) * (Real.pi / 4)))) y := by
    simpa [Function.comp_def] using
      (HasDerivAt.comp (h₂ := fun x : ℝ ↦ Real.arctan x) y
        (Real.hasDerivAt_arctan (Real.tanh u)) hth).const_mul 2
  have heq_fn : (fun x : ℝ ↦ 2 * Real.arctan (Real.tanh (Real.pi * x / 4))) = gtAngle := by
    ext x; rw [gtAngle_def]
  rw [heq_fn] at harc
  refine harc.congr_deriv ?_
  have hch_pos : 0 < Real.cosh u := Real.cosh_pos u
  have hch2_pos : 0 < Real.cosh (2 * u) := Real.cosh_pos (2 * u)
  have hid : (1 + Real.tanh u ^ 2) * Real.cosh u ^ 2 = Real.cosh (2 * u) := by
    rw [Real.tanh_eq_sinh_div_cosh, div_pow, add_mul, div_mul_cancel₀ _ (sq_pos_of_pos hch_pos).ne',
      one_mul, Real.cosh_two_mul]
  rw [show Real.pi * y / 2 = 2 * u by dsimp [u]; ring]
  have h1t : 0 < 1 + Real.tanh u ^ 2 := by positivity
  field_simp; linarith

/-- `gtAngle` is strictly increasing on `ℝ`. -/
theorem strictMono_gtAngle : StrictMono gtAngle :=
  strictMono_of_deriv_pos fun y ↦ by
    rw [(hasDerivAt_gtAngle y).deriv]; exact div_pos Real.pi_pos (mul_pos two_pos (Real.cosh_pos _))

/-- `gtAngle` maps `ℝ` onto `(-π / 2, π / 2)`. -/
theorem range_gtAngle : range gtAngle = Ioo (-Real.pi / 2) (Real.pi / 2) := by
  refine Subset.antisymm (range_subset_iff.2 gtAngle_mem_Ioo) fun φ ⟨hφ1, hφ2_lt⟩ ↦ ?_
  set t : ℝ := Real.tan (φ / 2)
  have hφ2 : φ / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, by linarith⟩
  have hpi4 : Real.pi / 4 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have ht_lt1 : t < 1 := by
    rw [← Real.tan_pi_div_four]; exact Real.strictMonoOn_tan hφ2 hpi4 (by linarith)
  have ht_gt_neg1 : -1 < t := by
    rw [← Real.tan_pi_div_four, ← Real.tan_neg]
    exact Real.strictMonoOn_tan ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hφ2
      (by linarith)
  set y : ℝ := (2 / Real.pi) * Real.log ((1 + t) / (1 - t))
  refine ⟨y, ?_⟩
  have h2u : 2 * (Real.pi * y / 4) = Real.log ((1 + t) / (1 - t)) := by
    dsimp [y]; have := Real.pi_ne_zero; field_simp; ring
  have hth : Real.tanh (Real.pi * y / 4) = t := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hexp_sq : Real.exp (Real.pi * y / 4) ^ 2 = (1 + t) / (1 - t) := by
      rw [← Real.exp_nat_mul, Nat.cast_ofNat, h2u,
        Real.exp_log (div_pos (by linarith) (by linarith))]
    have hprod : Real.exp (Real.pi * y / 4) * Real.exp (-(Real.pi * y / 4)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hfrac : ((1 + t) / (1 - t)) - 1 = t * (((1 + t) / (1 - t)) + 1) := by field_simp; ring
    rw [div_div_div_cancel_right₀ two_ne_zero, div_eq_iff (by positivity)]
    calc Real.exp (Real.pi * y / 4) - Real.exp (-(Real.pi * y / 4))
        = (Real.exp (Real.pi * y / 4) ^ 2 - 1) * Real.exp (-(Real.pi * y / 4)) := by
          rw [sq, sub_mul, mul_assoc, hprod]; ring
      _ = t * (Real.exp (Real.pi * y / 4) ^ 2 + 1) * Real.exp (-(Real.pi * y / 4)) := by
          rw [hexp_sq, hfrac]
      _ = t * (Real.exp (Real.pi * y / 4) + Real.exp (-(Real.pi * y / 4))) := by
          rw [sq, mul_assoc t, add_mul, mul_assoc, hprod]; ring
  rw [gtAngle_def, hth, Real.arctan_tan hφ2.1 hφ2.2]; ring

/-- Jacobian density identity
`(1 / 2) * cos (gtAngle y) * (π / (2 * cosh (π y / 2))) = π / (4 * cosh(π y / 2)^2)`. -/
theorem half_cos_gtAngle_mul_deriv (y : ℝ) :
    (1 / 2) * Real.cos (gtAngle y) * (Real.pi / (2 * Real.cosh (Real.pi * y / 2))) =
      Real.pi / (4 * Real.cosh (Real.pi * y / 2) ^ 2) := by
  set u : ℝ := Real.pi * y / 4; set t : ℝ := Real.tanh u; set α : ℝ := Real.arctan t
  have hcos_α_sq : Real.cos α ^ 2 * (1 + t ^ 2) = 1 := by
    have hsin : Real.sin α = t * Real.cos α := by
      have htan := Real.tan_arctan t
      rwa [Real.tan_eq_sin_div_cos, div_eq_iff (Real.cos_arctan_pos t).ne'] at htan
    have hsc := Real.sin_sq_add_cos_sq α; rw [hsin] at hsc; nlinarith
  have hcos_gt : Real.cos (gtAngle y) = (1 - t ^ 2) / (1 + t ^ 2) := by
    rw [gtAngle_def]
    change Real.cos (2 * α) = (1 - t ^ 2) / (1 + t ^ 2)
    rw [Real.cos_two_mul, eq_div_iff (by positivity : 1 + t ^ 2 ≠ 0)]
    nlinarith [sq_nonneg (Real.cos α)]
  have hch_ne : Real.cosh u ^ 2 ≠ 0 := (sq_pos_of_pos (Real.cosh_pos u)).ne'
  have hch2_eq : Real.cosh (Real.pi * y / 2) = (1 + t ^ 2) * Real.cosh u ^ 2 := by
    rw [show Real.pi * y / 2 = 2 * u by dsimp [u]; ring, Real.cosh_two_mul]
    dsimp [t]; rw [Real.tanh_eq_sinh_div_cosh, div_pow, add_mul, one_mul, div_mul_cancel₀ _ hch_ne]
  have hnum_eq : (1 - t ^ 2) * Real.cosh u ^ 2 = 1 := by
    dsimp [t]; rw [Real.tanh_eq_sinh_div_cosh, div_pow, sub_mul, one_mul, div_mul_cancel₀ _ hch_ne]
    exact Real.cosh_sq_sub_sinh_sq u
  rw [hcos_gt, hch2_eq]; have h1t_ne : 1 + t ^ 2 ≠ 0 := by positivity
  field_simp; rw [hnum_eq]; norm_num

/-- Derivative of `stripTan` at `w = 0` equals `π / 4`. -/
theorem hasDerivAt_stripTan_zero : HasDerivAt stripTan (Real.pi / 4) 0 := by
  have heq : stripTan = fun w ↦ Complex.tan (Real.pi * w / 4) := by ext w; rw [stripTan_def]
  rw [heq]
  exact ((Complex.hasDerivAt_tan (by simp)).comp (0 : ℂ) (by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (Real.pi : ℂ)).div_const 4)).congr_deriv
    (by simp)

/-! ### 3. Analytic Matrix Product Family on the Strip -/

section MatrixProduct

open scoped Matrix.Norms.L2Operator

/-- Ordered product of matrix exponentials `∏ t, exp (stripTan w • H t)` along the strip. -/
def stripMatrixProd {d : Type*} [Fintype d] [DecidableEq d] {n : ℕ}
    (H : Fin n → Matrix d d ℂ) (w : ℂ) : Matrix d d ℂ :=
  (List.ofFn fun t : Fin n ↦ NormedSpace.exp (stripTan w • H t)).prod

/-- Unfolding formula for `stripMatrixProd`. -/
theorem stripMatrixProd_def {d : Type*} [Fintype d] [DecidableEq d] {n : ℕ}
    (H : Fin n → Matrix d d ℂ) (w : ℂ) :
    stripMatrixProd H w =
      (List.ofFn fun t : Fin n ↦ NormedSpace.exp (stripTan w • H t)).prod :=
  (rfl)

private lemma cos_pi_mul_div_four_ne_zero {w : ℂ} (hw : w ∈ verticalClosedStrip 0 1) :
    Complex.cos ((Real.pi : ℂ) * w / 4) ≠ 0 := by
  have harg : (Real.pi : ℂ) * w / 4 =
      ((Real.pi * w.re / 4 : ℝ) : ℂ) + ((Real.pi * w.im / 4 : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp
  have hcos_sq := one_half_le_cos_sq_of_mem_strip hw
  have hnorm_sq := norm_sq_cos_ofReal_add_mul_I (Real.pi * w.re / 4) (Real.pi * w.im / 4)
  intro h0; rw [harg] at h0; rw [h0, norm_zero, sq, zero_mul] at hnorm_sq
  nlinarith [sq_nonneg (Real.sinh (Real.pi * w.im / 4))]

private lemma differentiableAt_stripTan {w : ℂ} (hw : w ∈ verticalClosedStrip 0 1) :
    DifferentiableAt ℂ stripTan w := by
  have heq : stripTan = fun z ↦ Complex.tan ((Real.pi : ℂ) * z / 4) := by ext z; rw [stripTan_def]
  rw [heq]
  exact (Complex.differentiableAt_tan.2 (cos_pi_mul_div_four_ne_zero hw)).comp w
    (((differentiableAt_id (𝕜 := ℂ)).const_mul (Real.pi : ℂ)).div_const 4)

private lemma differentiableAt_list_prod {α : Type*} [NormedRing α] [NormedAlgebra ℂ α]
    (L : List (ℂ → α)) (w : ℂ) (hL : ∀ f ∈ L, DifferentiableAt ℂ f w) :
    DifferentiableAt ℂ (fun z ↦ (L.map fun f ↦ f z).prod) w := by
  induction L with
  | nil => simp
  | cons f fs ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (hL f (List.mem_cons_self ..)).mul (ih fun g hg ↦ hL g (List.mem_cons_of_mem _ hg))

/-- `stripMatrixProd H` is complex-differentiable at every point of `verticalClosedStrip 0 1`. -/
theorem differentiableAt_stripMatrixProd {d : Type*} [Fintype d] [DecidableEq d] {n : ℕ}
    (H : Fin n → Matrix d d ℂ) {w : ℂ} (hw : w ∈ verticalClosedStrip 0 1) :
    DifferentiableAt ℂ (stripMatrixProd H) w := by
  have hfun : stripMatrixProd H = fun z ↦
      ((List.ofFn fun t : Fin n ↦ fun u : ℂ ↦ NormedSpace.exp (stripTan u • H t)).map
        fun f ↦ f z).prod := by
    ext z; simp [stripMatrixProd_def, List.map_ofFn, Function.comp_def]
  rw [hfun]; refine differentiableAt_list_prod _ w fun f hf ↦ ?_
  rw [List.mem_ofFn] at hf; obtain ⟨t, rfl⟩ := hf
  exact (NormedSpace.exp_analytic _).differentiableAt.comp w
    ((differentiableAt_stripTan hw).smul_const (H t))

/-- `stripMatrixProd H` is continuous on the closed strip and analytic on its interior. -/
theorem diffContOnCl_stripMatrixProd {d : Type*} [Fintype d] [DecidableEq d] {n : ℕ}
    (H : Fin n → Matrix d d ℂ) : DiffContOnCl ℂ (stripMatrixProd H) (verticalStrip 0 1) := by
  have hcl : closure (verticalStrip 0 1) = verticalClosedStrip 0 1 := by
    rw [verticalStrip, closure_preimage_re, closure_Ioo zero_ne_one]; rfl
  exact ⟨fun w hw ↦ (differentiableAt_stripMatrixProd H ⟨hw.1.le, hw.2.le⟩).differentiableWithinAt,
    hcl ▸ fun w hw ↦ (differentiableAt_stripMatrixProd H hw).continuousAt.continuousWithinAt⟩

private lemma norm_exp_le_real_exp_norm {α : Type*} [NormedRing α] [NormOneClass α]
    [NormedAlgebra ℂ α] (X : α) : ‖NormedSpace.exp X‖ ≤ Real.exp ‖X‖ := by
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ), Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  refine (norm_tsum_le_tsum_norm (NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) X)).trans
    (Summable.tsum_le_tsum (fun m ↦ ?_) (NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) X)
      (Real.summable_pow_div_factorial _))
  rw [norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (norm_pow_le X m) (by positivity)

private lemma norm_list_prod_le {α : Type*} [NormedRing α] (L : List α)
    (h1 : ‖(1 : α)‖ ≤ 1 ∨ L ≠ []) : ‖L.prod‖ ≤ (L.map norm).prod := by
  induction L with
  | nil => simpa using h1.resolve_right (by simp)
  | cons a as ih =>
    simp only [List.prod_cons, List.map_cons]
    rcases eq_or_ne as [] with rfl | has
    · simp
    · exact (norm_mul_le a as.prod).trans
        (mul_le_mul_of_nonneg_left (ih (Or.inr has)) (norm_nonneg a))

/-- Uniform operator-norm bound for `stripMatrixProd H w` throughout `verticalClosedStrip 0 1`. -/
theorem norm_stripMatrixProd_le {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d] {n : ℕ}
    (H : Fin n → Matrix d d ℂ) {w : ℂ} (hw : w ∈ verticalClosedStrip 0 1) :
    ‖stripMatrixProd H w‖ ≤ ∏ t : Fin n, Real.exp (2 * ‖H t‖) := by
  rw [stripMatrixProd_def]; refine (norm_list_prod_le _ (Or.inl (by simp))).trans (by
    rw [List.map_ofFn, List.prod_ofFn]
    have hprod_le : ∀ s : Finset (Fin n),
        ∏ t ∈ s, ‖NormedSpace.exp (stripTan w • H t)‖ ≤ ∏ t ∈ s, Real.exp (2 * ‖H t‖) := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        refine mul_le_mul ((norm_exp_le_real_exp_norm _).trans (Real.exp_le_exp.2 ?_)) ih
          (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (Real.exp_pos _).le
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (norm_stripTan_le_two hw) (norm_nonneg _)
    exact hprod_le Finset.univ)

/-- Left-boundary unitarity: for Hermitian `H`, `exp (stripTan (i y) • H)` is unitary. -/
theorem exp_stripTan_imag_mem_unitary {d : Type*} [Fintype d] [DecidableEq d]
    {H : Matrix d d ℂ} (hH : H.IsHermitian) (y : ℝ) :
    NormedSpace.exp (stripTan ((y : ℂ) * I) • H) ∈ Matrix.unitaryGroup d ℂ := by
  set X : Matrix d d ℂ := stripTan ((y : ℂ) * I) • H
  have hq : NormedAlgebra ℚ (Matrix d d ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  have hX_star : Xᴴ = -X := by
    dsimp [X]
    rw [stripTan_imag_axis, Matrix.conjTranspose_smul, hH.eq, star_mul',
      show star I = -I from Complex.conj_I,
      show star (Real.tanh (Real.pi * y / 4) : ℂ) = (Real.tanh (Real.pi * y / 4) : ℂ) from
        Complex.conj_ofReal _, mul_neg, neg_smul]
  have h1 : NormedSpace.exp (-X) * NormedSpace.exp X = 1 := by
    rw [← @NormedSpace.exp_add_of_commute _ _ hq _ (-X) X (Commute.neg_left (Commute.refl X)),
      neg_add_cancel, NormedSpace.exp_zero]
  have h2 : NormedSpace.exp X * NormedSpace.exp (-X) = 1 := by
    rw [← @NormedSpace.exp_add_of_commute _ _ hq _ X (-X) (Commute.neg_right (Commute.refl X)),
      add_neg_cancel, NormedSpace.exp_zero]
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, ← Matrix.exp_conjTranspose, hX_star]
  exact ⟨h1, h2⟩

/-- Left-boundary operator norm bound: `‖exp (stripTan (i y) • H)‖ ≤ 1`. -/
theorem norm_exp_stripTan_imag_le_one {d : Type*} [Fintype d] [DecidableEq d]
    {H : Matrix d d ℂ} (hH : H.IsHermitian) (y : ℝ) :
    ‖NormedSpace.exp (stripTan ((y : ℂ) * I) • H)‖ ≤ 1 := by
  set U := NormedSpace.exp (stripTan ((y : ℂ) * I) • H)
  have hsq : ‖U‖ * ‖U‖ ≤ 1 := by
    rw [← CStarRing.norm_star_mul_self,
      Unitary.coe_star_mul_self ⟨U, exp_stripTan_imag_mem_unitary hH y⟩]
    by_cases hd : Nonempty d
    · simp
    · have h10 : (1 : CMat d) = 0 := by ext i; exact False.elim (hd ⟨i⟩)
      simp [h10]
  nlinarith [norm_nonneg U]

/-- Left-boundary unitarity of the full matrix product `stripMatrixProd H (i y)`. -/
theorem stripMatrixProd_imag_mem_unitary {d : Type*} [Fintype d] [DecidableEq d] {n : ℕ}
    {H : Fin n → Matrix d d ℂ} (hH : ∀ t, (H t).IsHermitian) (y : ℝ) :
    stripMatrixProd H ((y : ℂ) * I) ∈ Matrix.unitaryGroup d ℂ := by
  rw [stripMatrixProd_def]
  have hlist : ∀ L : List (CMat d), (∀ U ∈ L, U ∈ Matrix.unitaryGroup d ℂ) →
      L.prod ∈ Matrix.unitaryGroup d ℂ := by
    intro L; induction L with
    | nil => intro _; exact Submonoid.one_mem _
    | cons U Us ih =>
      intro hU; rw [List.prod_cons]
      exact Submonoid.mul_mem _ (hU U (List.mem_cons_self ..))
        (ih fun V hV ↦ hU V (List.mem_cons_of_mem _ hV))
  exact hlist _ fun U hU ↦ by
    rw [List.mem_ofFn] at hU; obtain ⟨t, rfl⟩ := hU; exact exp_stripTan_imag_mem_unitary (hH t) y

/-- Right-boundary parameterization `stripMatrixProd H (1 + i y)` in terms of `gtAngle y`. -/
theorem stripMatrixProd_one_add_imag_eq {d : Type*} [Fintype d] [DecidableEq d] {n : ℕ}
    (H : Fin n → Matrix d d ℂ) (y : ℝ) :
    stripMatrixProd H (1 + (y : ℂ) * I) =
      (List.ofFn fun t : Fin n ↦
        NormedSpace.exp (Complex.exp ((gtAngle y : ℂ) * I) • H t)).prod := by
  simp [stripMatrixProd_def, stripTan_one_add_imag_axis]

end MatrixProduct

end

end Papers.arxiv_2609_23098
