module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Abreu, Chahana Nagesh, "From
   complex-step differentiation to a general reconstruction framework", arXiv:2608.17924,
   https://arxiv.org/abs/2608.17924. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Interpolation.StripPoisson
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2608_17924.ComplexStepCauchy

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Harmonic Reconstruction in a Horizontal Strip and Complex-Step Recovery

Formalization of Section 4.3 of Rafael Abreu and Chahana Nagesh, *From complex-step
differentiation to a general reconstruction framework* (`arXiv:2608.17924`,
`CS_Stieltjes_V0.tex`, lines 575--888): horizontal strip domains,
strip Poisson and conjugate Poisson kernels, the holomorphic `tanh` kernel, harmonicity and
Cauchy--Riemann equations, repaired strip Poisson imaginary-part and real-part reconstructions
(Theorems 4.1 and 4.2), the shrinking-strip complex-step limit, and counterexamples demonstrating
the necessity of boundedness and boundary integrability hypotheses.

## Main declarations

- Strip domains: `horizontalStrip`, `horizontalClosedStrip`, `mem_horizontalStrip`,
  `mem_horizontalClosedStrip`, `horizontalStrip_subset_horizontalClosedStrip`,
  `isOpen_horizontalStrip`, `isClosed_horizontalClosedStrip`, `convex_horizontalStrip`,
  `isPreconnected_horizontalStrip`, `closure_horizontalStrip`.
- Kernels: `stripPoissonKernel`, `stripPoissonKernel_def`,
  `stripPoissonKernel_eq_inv_mul_stripPoissonKernel₁`, `stripPoissonKernel_pos`,
  `stripPoissonKernel_neg_left`, `continuous_stripPoissonKernel`,
  `integrable_stripPoissonKernel`, `integral_stripPoissonKernel`, `conjStripPoissonKernel`,
  `conjStripPoissonKernel_def`, `conjStripPoissonKernel_neg_left`, `conjStripPoissonKernel_zero`,
  `stripHolomorphicKernel`, `stripHolomorphicKernel_def`, `cosh_pi_mul_div_two_mul_ne_zero`,
  `differentiableOn_stripHolomorphicKernel`, `stripHolomorphicKernel_eq_conj_add_I_mul`,
  `cauchyRiemann_stripKernels`, `harmonicOnNhd_stripPoissonKernel`,
  `harmonicOnNhd_conjStripPoissonKernel`.
- Reconstruction and counterexamples: `strip_poisson_imagPart_eq`, `complexStep_from_strip`,
  `stripHolomorphicReconstruction`, `stripHolomorphicReconstruction_def`,
  `differentiableOn_stripHolomorphicReconstruction`, `analyticOnNhd_stripHolomorphicReconstruction`,
  `stripHolomorphicReconstruction_re`, `stripHolomorphicReconstruction_im`,
  `strip_realPart_reconstruction`, `counterexample_stripPoisson_unbounded`,
  `counterexample_conjStripPoisson_not_integrable`.

## Source correspondence

- Compiled `CS_Stieltjes_V0.tex` (`arXiv:2608.17924`), Section 4.3:
  `\label{eq.CS_strip_data}`, `\label{eq.CS_strip_convolution}`, `\label{eq.CS_strip_Poisson}`,
  `\label{eq.CS_strip_limit}`, Theorem 4.1 (lines 594--656), Theorem 4.2 (lines 742--867),
  and Remark 4.3 (lines 869--888).

## Formalization Notes

- Theorem 4.1 (`CS_Stieltjes_V0.tex:594-656`) and Theorem 4.2 (`CS_Stieltjes_V0.tex:742-867`)
  omit boundedness (or Phragmen--Lindelof growth control) on the closed strip `0 ≤ y ≤ h`;
  `counterexample_stripPoisson_unbounded` shows `F(z) = exp((π/h) z)` vanishes identically in
  imaginary part on `y = 0` and `y = h` while having nonzero imaginary part inside the strip.
- Theorem 4.2 (`CS_Stieltjes_V0.tex:742-867`) also omits integrability of the upper-boundary
  imaginary trace `g_h(t) = imagPart F t h`; `counterexample_conjStripPoisson_not_integrable`
  shows `F(z) = cos z` is bounded on `0 ≤ y ≤ h` and real on `ℝ`, yet the boundary conjugate
  integral at `y = 0` fails both Lebesgue integrability and symmetric principal-value convergence.
-/

@[expose] public section

namespace Papers.arxiv_2608_17924

open Filter InnerProductSpace MeasureTheory Set Topology

/-! ### Strip domains -/

/-- Open horizontal strip `{z : ℂ | l < z.im < h}` in the complex plane. -/
def horizontalStrip (l h : ℝ) : Set ℂ := Complex.im ⁻¹' Ioo l h

/-- Closed horizontal strip `{z : ℂ | l ≤ z.im ≤ h}` in the complex plane. -/
def horizontalClosedStrip (l h : ℝ) : Set ℂ := Complex.im ⁻¹' Icc l h

/-- Membership characterization for `horizontalStrip`. -/
@[simp] theorem mem_horizontalStrip (l h : ℝ) (z : ℂ) :
    z ∈ horizontalStrip l h ↔ l < z.im ∧ z.im < h := Iff.rfl

/-- Membership characterization for `horizontalClosedStrip`. -/
@[simp] theorem mem_horizontalClosedStrip (l h : ℝ) (z : ℂ) :
    z ∈ horizontalClosedStrip l h ↔ l ≤ z.im ∧ z.im ≤ h := Iff.rfl

/-- The open horizontal strip is contained in the closed horizontal strip. -/
theorem horizontalStrip_subset_horizontalClosedStrip (l h : ℝ) :
    horizontalStrip l h ⊆ horizontalClosedStrip l h := fun _ hz ↦ Ioo_subset_Icc_self hz

/-- `horizontalStrip l h` is open in `ℂ`. -/
theorem isOpen_horizontalStrip (l h : ℝ) : IsOpen (horizontalStrip l h) :=
  isOpen_Ioo.preimage Complex.continuous_im

/-- `horizontalClosedStrip l h` is closed in `ℂ`. -/
theorem isClosed_horizontalClosedStrip (l h : ℝ) : IsClosed (horizontalClosedStrip l h) :=
  isClosed_Icc.preimage Complex.continuous_im

/-- `horizontalStrip l h` is convex over `ℝ`. -/
theorem convex_horizontalStrip (l h : ℝ) : Convex ℝ (horizontalStrip l h) :=
  (convex_Ioo l h).linear_preimage Complex.imCLM.toLinearMap

/-- `horizontalStrip l h` is preconnected in `ℂ`. -/
theorem isPreconnected_horizontalStrip (l h : ℝ) : IsPreconnected (horizontalStrip l h) :=
  (convex_horizontalStrip l h).isPreconnected

/-- For `l < h`, the closure of `horizontalStrip l h` is `horizontalClosedStrip l h`. -/
theorem closure_horizontalStrip {l h : ℝ} (hlh : l < h) :
    closure (horizontalStrip l h) = horizontalClosedStrip l h := by
  rw [horizontalStrip, horizontalClosedStrip, Complex.closure_preimage_im, closure_Ioo hlh.ne]

/-! ### Strip Poisson, conjugate Poisson, and holomorphic kernels -/

/-- Upper-boundary Poisson kernel `P_h(x, y)` of the horizontal strip `0 < y < h`. -/
noncomputable def stripPoissonKernel (h x y : ℝ) : ℝ :=
  (2 * h)⁻¹ * Real.sin (Real.pi * y / h) /
    (Real.cosh (Real.pi * x / h) + Real.cos (Real.pi * y / h))

/-- Definitional unfolding lemma for `stripPoissonKernel`. -/
theorem stripPoissonKernel_def (h x y : ℝ) :
    stripPoissonKernel h x y = (2 * h)⁻¹ * Real.sin (Real.pi * y / h) /
      (Real.cosh (Real.pi * x / h) + Real.cos (Real.pi * y / h)) := rfl

/-- Scaling relation linking `stripPoissonKernel` to the unit vertical strip right-boundary
Poisson kernel `Complex.stripPoissonKernel₁`. -/
theorem stripPoissonKernel_eq_inv_mul_stripPoissonKernel₁ {h : ℝ} (hh : h ≠ 0) (x y : ℝ) :
    stripPoissonKernel h x y = h⁻¹ * Complex.stripPoissonKernel₁ (y / h) (x / h) := by
  rw [stripPoissonKernel_def, Complex.stripPoissonKernel₁_def,
    show Real.pi * (y / h) = Real.pi * y / h by ring,
    show Real.pi * (x / h) = Real.pi * x / h by ring]
  field_simp [hh]

/-- Positivity of `stripPoissonKernel h x y` for `0 < h` and `0 < y < h`. -/
theorem stripPoissonKernel_pos {h : ℝ} (hh : 0 < h) (x : ℝ) {y : ℝ} (hy : y ∈ Ioo 0 h) :
    0 < stripPoissonKernel h x y := by
  rw [stripPoissonKernel_eq_inv_mul_stripPoissonKernel₁ hh.ne']
  exact mul_pos (inv_pos.mpr hh)
    (Complex.stripPoissonKernel₁_pos ⟨div_pos hy.1 hh, (div_lt_one hh).mpr hy.2⟩ (x / h))

/-- Even symmetry of `stripPoissonKernel h x y` in `x`. -/
@[simp] theorem stripPoissonKernel_neg_left (h x y : ℝ) :
    stripPoissonKernel h (-x) y = stripPoissonKernel h x y := by
  rw [stripPoissonKernel_def, stripPoissonKernel_def, mul_neg, neg_div, Real.cosh_neg]

private lemma stripKernel_denom_pos {h : ℝ} (hh : 0 < h) (x : ℝ) {y : ℝ} (hy : |y| < h) :
    0 < Real.cosh (Real.pi * x / h) + Real.cos (Real.pi * y / h) := by
  have hb : |Real.pi * y / (2 * h)| < Real.pi / 2 := by
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (mul_pos two_pos hh)]
    calc Real.pi * |y| / (2 * h) < Real.pi * h / (2 * h) := by gcongr
      _ = Real.pi / 2 := by field_simp [hh.ne']
  have hcos_half : 0 < Real.cos (Real.pi * y / (2 * h)) := Real.cos_pos_of_mem_Ioo (abs_lt.mp hb)
  have hdouble : 1 + Real.cos (Real.pi * y / h) = 2 * Real.cos (Real.pi * y / (2 * h)) ^ 2 := by
    rw [show Real.pi * y / h = 2 * (Real.pi * y / (2 * h)) by ring, Real.cos_two_mul]; ring
  linarith [Real.one_le_cosh (Real.pi * x / h),
    show 0 < 1 + Real.cos (Real.pi * y / h) by rw [hdouble]; positivity]

/-- Continuity of `x ↦ stripPoissonKernel h x y` for `0 < h` and `|y| < h`. -/
theorem continuous_stripPoissonKernel {h : ℝ} (hh : 0 < h) {y : ℝ} (hy : |y| < h) :
    Continuous (fun x : ℝ ↦ stripPoissonKernel h x y) := by
  simp_rw [funext (stripPoissonKernel_def h · y)]
  exact continuous_const.div ((Real.continuous_cosh.comp
    ((continuous_const.mul continuous_id).div_const h)).add continuous_const)
    fun x ↦ (stripKernel_denom_pos hh x hy).ne'

/-- Lebesgue integrability of `x ↦ stripPoissonKernel h x y` on `ℝ` for `0 < h` and `0 < y < h`.
-/
theorem integrable_stripPoissonKernel {h : ℝ} (hh : 0 < h) {y : ℝ} (hy : y ∈ Ioo 0 h) :
    Integrable (fun x : ℝ ↦ stripPoissonKernel h x y) volume := by
  have hy' : y / h ∈ Ioo 0 1 := ⟨div_pos hy.1 hh, (div_lt_one hh).mpr hy.2⟩
  refine (((Complex.integrable_stripPoissonKernel₁ hy').comp_mul_left'
    (inv_ne_zero hh.ne')).const_mul h⁻¹).congr (Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [stripPoissonKernel_eq_inv_mul_stripPoissonKernel₁ hh.ne', div_eq_inv_mul x h]

/-- Boundary mass identity `∫ x : ℝ, stripPoissonKernel h x y = y / h` for `0 < h` and
`0 < y < h`. -/
theorem integral_stripPoissonKernel {h : ℝ} (hh : 0 < h) {y : ℝ} (hy : y ∈ Ioo 0 h) :
    ∫ x : ℝ, stripPoissonKernel h x y = y / h := by
  have hy' : y / h ∈ Ioo 0 1 := ⟨div_pos hy.1 hh, (div_lt_one hh).mpr hy.2⟩
  have hfn : (fun x : ℝ ↦ stripPoissonKernel h x y) =
      fun x : ℝ ↦ h⁻¹ * Complex.stripPoissonKernel₁ (y / h) (h⁻¹ * x) := funext fun x ↦ by
    rw [stripPoissonKernel_eq_inv_mul_stripPoissonKernel₁ hh.ne', div_eq_inv_mul x h]
  rw [hfn, MeasureTheory.integral_const_mul,
    MeasureTheory.Measure.integral_comp_mul_left (Complex.stripPoissonKernel₁ (y / h)) h⁻¹]
  simp only [inv_inv, abs_of_pos hh, smul_eq_mul, Complex.integral_stripPoissonKernel₁ hy']
  field_simp [hh.ne']

/-- Conjugate Poisson kernel `Q_h(x, y)` of the horizontal strip `0 < y < h`. -/
noncomputable def conjStripPoissonKernel (h x y : ℝ) : ℝ :=
  (2 * h)⁻¹ * Real.sinh (Real.pi * x / h) /
    (Real.cosh (Real.pi * x / h) + Real.cos (Real.pi * y / h))

/-- Definitional unfolding lemma for `conjStripPoissonKernel`. -/
theorem conjStripPoissonKernel_def (h x y : ℝ) :
    conjStripPoissonKernel h x y = (2 * h)⁻¹ * Real.sinh (Real.pi * x / h) /
      (Real.cosh (Real.pi * x / h) + Real.cos (Real.pi * y / h)) := rfl

/-- Odd symmetry of `conjStripPoissonKernel h x y` in `x`. -/
@[simp] theorem conjStripPoissonKernel_neg_left (h x y : ℝ) :
    conjStripPoissonKernel h (-x) y = -conjStripPoissonKernel h x y := by
  rw [conjStripPoissonKernel_def, conjStripPoissonKernel_def, mul_neg, neg_div,
    Real.sinh_neg, Real.cosh_neg]; ring

/-- Boundary evaluation of the conjugate strip Poisson kernel at `y = 0`:
`Q_h(x, 0) = (2 * h)⁻¹ * tanh (π * x / (2 * h))`. -/
theorem conjStripPoissonKernel_zero {h : ℝ} (hh : h ≠ 0) (x : ℝ) :
    conjStripPoissonKernel h x 0 = (2 * h)⁻¹ * Real.tanh (Real.pi * x / (2 * h)) := by
  rw [conjStripPoissonKernel_def, mul_zero, zero_div, Real.cos_zero,
    show Real.pi * x / h = 2 * (Real.pi * x / (2 * h)) by field_simp [hh],
    Real.sinh_two_mul, Real.cosh_two_mul, Real.tanh_eq_sinh_div_cosh]
  have hcosh_id : Real.cosh (Real.pi * x / (2 * h)) ^ 2 + Real.sinh (Real.pi * x / (2 * h)) ^ 2 +
      1 = 2 * Real.cosh (Real.pi * x / (2 * h)) ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq (Real.pi * x / (2 * h))]
  rw [hcosh_id]; field_simp [(Real.cosh_pos _).ne']

/-- Holomorphic strip kernel `K_h(z) = (2 * h)⁻¹ * tanh (π * z / (2 * h))` whose real and
imaginary parts on `|Im z| < h` equal `Q_h` and `P_h`. -/
noncomputable def stripHolomorphicKernel (h : ℝ) (z : ℂ) : ℂ :=
  (2 * (h : ℂ))⁻¹ * Complex.tanh (Real.pi * z / (2 * (h : ℂ)))

/-- Definitional unfolding lemma for `stripHolomorphicKernel`. -/
theorem stripHolomorphicKernel_def (h : ℝ) (z : ℂ) :
    stripHolomorphicKernel h z =
      (2 * (h : ℂ))⁻¹ * Complex.tanh (Real.pi * z / (2 * (h : ℂ))) := rfl

/-- Nonvanishing of `Complex.cosh (π * z / (2 * h))` on `{z : ℂ | |z.im| < h}` for `0 < h`. -/
theorem cosh_pi_mul_div_two_mul_ne_zero {h : ℝ} (hh : 0 < h) {z : ℂ} (hz : |z.im| < h) :
    Complex.cosh (Real.pi * z / (2 * (h : ℂ))) ≠ 0 := by
  intro hzero
  rw [← Complex.cos_mul_I, Complex.cos_eq_zero_iff] at hzero
  obtain ⟨k, hk⟩ := hzero
  have hre := congrArg Complex.re hk
  have hlhs : ((Real.pi : ℂ) * z / (2 * (h : ℂ)) * Complex.I).re = -(Real.pi * z.im) / (2 * h) := by
    rw [show (Real.pi : ℂ) * z / (2 * (h : ℂ)) = (((Real.pi / (2 * h) : ℝ) : ℂ)) * z by
      push_cast; ring, mul_assoc]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.I_re, mul_zero, Complex.I_im, mul_one, Complex.mul_im, add_zero]; ring
  have hrhs : (((2 * (k : ℂ) + 1) * (Real.pi : ℂ) / 2)).re = (2 * (k : ℝ) + 1) * Real.pi / 2 := by
    norm_cast
  rw [hlhs, hrhs] at hre
  have hdiv_eq : -z.im / h = 2 * (k : ℝ) + 1 := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hh0 : h ≠ 0 := hh.ne'
    calc -z.im / h = (-(Real.pi * z.im) / (2 * h)) / (Real.pi / 2) := by field_simp [hpi, hh0]
      _ = ((2 * (k : ℝ) + 1) * Real.pi / 2) / (Real.pi / 2) := by rw [hre]
      _ = 2 * (k : ℝ) + 1 := by field_simp [hpi]
  have habs_lt : |2 * (k : ℝ) + 1| < 1 := by
    rw [← hdiv_eq, abs_div, abs_neg, abs_of_pos hh]; exact (div_lt_one hh).mpr hz
  rcases (by omega : k ≤ -1 ∨ 0 ≤ k) with hk1 | hk0
  · have : (k : ℝ) ≤ -1 := by exact_mod_cast hk1
    linarith [neg_le_abs (2 * (k : ℝ) + 1)]
  · have : (0 : ℝ) ≤ k := by exact_mod_cast hk0
    linarith [le_abs_self (2 * (k : ℝ) + 1)]

private lemma hasDerivAt_complex_tanh {w : ℂ} (hw : Complex.cosh w ≠ 0) :
    HasDerivAt Complex.tanh (Complex.cosh w ^ 2)⁻¹ w := by
  have hdiv := (Complex.hasDerivAt_sinh w).div (Complex.hasDerivAt_cosh w) hw
  have hfun : (Complex.sinh / Complex.cosh) = Complex.tanh :=
    funext fun z ↦ (Complex.tanh_eq_sinh_div_cosh z).symm
  rw [hfun] at hdiv; convert hdiv using 1; rw [← sq, ← sq, Complex.cosh_sq_sub_sinh_sq, one_div]

private lemma isOpen_setOf_abs_im_lt (h : ℝ) : IsOpen {z : ℂ | |z.im| < h} :=
  isOpen_Iio.preimage (continuous_abs.comp Complex.continuous_im)

/-- Holomorphicity of `stripHolomorphicKernel h` on `{z : ℂ | |z.im| < h}` for `0 < h`. -/
theorem differentiableOn_stripHolomorphicKernel {h : ℝ} (hh : 0 < h) :
    DifferentiableOn ℂ (stripHolomorphicKernel h) {z : ℂ | |z.im| < h} := by
  intro z hz
  have hline : HasDerivAt (fun w : ℂ ↦ (Real.pi : ℂ) * w / (2 * (h : ℂ)))
      ((Real.pi : ℂ) / (2 * (h : ℂ))) z := by
    simpa using ((hasDerivAt_id z).const_mul (Real.pi : ℂ)).div_const (2 * (h : ℂ))
  have htanh : HasDerivAt (fun w : ℂ ↦ Complex.tanh ((Real.pi : ℂ) * w / (2 * (h : ℂ))))
      ((Complex.cosh ((Real.pi : ℂ) * z / (2 * (h : ℂ))) ^ 2)⁻¹ *
        ((Real.pi : ℂ) / (2 * (h : ℂ)))) z := by
    simpa only [Function.comp_def] using
      (hasDerivAt_complex_tanh (cosh_pi_mul_div_two_mul_ne_zero hh hz)).comp z hline
  exact (htanh.const_mul (2 * (h : ℂ))⁻¹).differentiableAt.differentiableWithinAt

private lemma complex_sinh_add_mul_I (a b : ℝ) :
    Complex.sinh ((a : ℂ) + (b : ℂ) * Complex.I) =
      ((Real.sinh a * Real.cos b : ℝ) : ℂ) + ((Real.cosh a * Real.sin b : ℝ) : ℂ) * Complex.I := by
  rw [Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]; push_cast; ring

private lemma complex_cosh_add_mul_I (a b : ℝ) :
    Complex.cosh ((a : ℂ) + (b : ℂ) * Complex.I) =
      ((Real.cosh a * Real.cos b : ℝ) : ℂ) + ((Real.sinh a * Real.sin b : ℝ) : ℂ) * Complex.I := by
  rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]; push_cast; ring

/-- Complex decomposition of `stripHolomorphicKernel` into `conjStripPoissonKernel` and
`stripPoissonKernel`: `K_h(x + i y) = Q_h(x, y) + i P_h(x, y)` whenever `h ≠ 0` and
`cosh(π x / h) + cos(π y / h) ≠ 0`. -/
theorem stripHolomorphicKernel_eq_conj_add_I_mul {h : ℝ} (hh : h ≠ 0) {x y : ℝ}
    (hden : Real.cosh (Real.pi * x / h) + Real.cos (Real.pi * y / h) ≠ 0) :
    stripHolomorphicKernel h ((x : ℂ) + (y : ℂ) * Complex.I) =
      (conjStripPoissonKernel h x y : ℂ) + Complex.I * (stripPoissonKernel h x y : ℂ) := by
  let a : ℝ := Real.pi * x / (2 * h)
  let b : ℝ := Real.pi * y / (2 * h)
  have h2a : 2 * a = Real.pi * x / h := by dsimp [a]; field_simp [hh]
  have h2b : 2 * b = Real.pi * y / h := by dsimp [b]; field_simp [hh]
  have hden2 : Real.cosh (2 * a) + Real.cos (2 * b) ≠ 0 := by rwa [h2a, h2b]
  have harg : (Real.pi : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) / (2 * (h : ℂ)) =
      (a : ℂ) + (b : ℂ) * Complex.I := by dsimp [a, b]; push_cast; ring
  have hcosh_ne : Complex.cosh ((a : ℂ) + (b : ℂ) * Complex.I) ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0; have him := congrArg Complex.im h0
    rw [complex_cosh_add_mul_I] at hre him
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
      mul_zero, Complex.I_im, mul_one, sub_zero, add_zero, Complex.zero_re, Complex.add_im,
      Complex.mul_im, zero_add, Complex.zero_im] at hre him
    have hid : Real.cosh (2 * a) + Real.cos (2 * b) =
        2 * ((Real.cosh a * Real.cos b) ^ 2 + (Real.sinh a * Real.sin b) ^ 2) := by
      rw [Real.cosh_two_mul, Real.cos_two_mul]
      nlinarith [Real.cosh_sq_sub_sinh_sq a, Real.sin_sq_add_cos_sq b]
    exact hden2 (by rw [hid, hre, him]; norm_num)
  have htanh_mul : Complex.sinh ((a : ℂ) + (b : ℂ) * Complex.I) *
      ((Real.cosh (2 * a) + Real.cos (2 * b) : ℝ) : ℂ) =
      ((Real.sinh (2 * a) : ℂ) + Complex.I * (Real.sin (2 * b) : ℂ)) *
        Complex.cosh ((a : ℂ) + (b : ℂ) * Complex.I) := by
    rw [complex_sinh_add_mul_I, complex_cosh_add_mul_I]
    have hc1 : Real.cosh (2 * a) + Real.cos (2 * b) = 2 * (Real.cosh a ^ 2 - Real.sin b ^ 2) := by
      rw [Real.cosh_two_mul, Real.cos_two_mul]
      linarith [Real.cosh_sq_sub_sinh_sq a, Real.sin_sq_add_cos_sq b]
    have hc2 : Real.cosh (2 * a) + Real.cos (2 * b) = 2 * (Real.sinh a ^ 2 + Real.cos b ^ 2) := by
      rw [Real.cosh_two_mul, Real.cos_two_mul]
      linarith [Real.cosh_sq_sub_sinh_sq a, Real.sin_sq_add_cos_sq b]
    apply Complex.ext <;>
      simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, add_zero, zero_add,
        sub_zero, one_mul, mul_one] <;>
      rw [Real.sinh_two_mul, Real.sin_two_mul]
    · rw [hc1]; ring
    · rw [hc2]; ring
  have htanh : Complex.tanh ((a : ℂ) + (b : ℂ) * Complex.I) =
      ((Real.sinh (2 * a) : ℂ) + Complex.I * (Real.sin (2 * b) : ℂ)) /
        ((Real.cosh (2 * a) + Real.cos (2 * b) : ℝ) : ℂ) := by
    rw [Complex.tanh_eq_sinh_div_cosh, div_eq_div_iff hcosh_ne (Complex.ofReal_ne_zero.mpr hden2)]
    exact htanh_mul
  rw [stripHolomorphicKernel_def, harg, htanh, conjStripPoissonKernel_def, stripPoissonKernel_def,
    ← h2a, ← h2b]
  push_cast; field_simp [hh, hden2]

private lemma realPart_stripHolomorphicKernel {h : ℝ} (hh : 0 < h) (x : ℝ) {y : ℝ} (hy : |y| < h) :
    realPart (stripHolomorphicKernel h) x y = conjStripPoissonKernel h x y := by
  rw [realPart_def, stripHolomorphicKernel_eq_conj_add_I_mul hh.ne'
    (stripKernel_denom_pos hh x hy).ne']; simp

private lemma imagPart_stripHolomorphicKernel {h : ℝ} (hh : 0 < h) (x : ℝ) {y : ℝ} (hy : |y| < h) :
    imagPart (stripHolomorphicKernel h) x y = stripPoissonKernel h x y := by
  rw [imagPart_def, stripHolomorphicKernel_eq_conj_add_I_mul hh.ne'
    (stripKernel_denom_pos hh x hy).ne']; simp

/-- Cauchy--Riemann equations for the strip Poisson kernel `P_h` and conjugate kernel `Q_h` on
`|y| < h`. -/
theorem cauchyRiemann_stripKernels {h : ℝ} (hh : 0 < h) {x y : ℝ} (hy : |y| < h) :
    deriv (fun t : ℝ ↦ conjStripPoissonKernel h t y) x =
      deriv (fun s : ℝ ↦ stripPoissonKernel h x s) y ∧
    deriv (fun s : ℝ ↦ conjStripPoissonKernel h x s) y =
      -deriv (fun t : ℝ ↦ stripPoissonKernel h t y) x := by
  have hK : DifferentiableAt ℂ (stripHolomorphicKernel h) ((x : ℂ) + (y : ℂ) * Complex.I) :=
    (differentiableOn_stripHolomorphicKernel hh).differentiableAt
      ((isOpen_setOf_abs_im_lt h).mem_nhds (by simpa using hy))
  have hIoo : Ioo (-h) h ∈ 𝓝 y := isOpen_Ioo.mem_nhds (abs_lt.mp hy)
  have hcr := cauchyRiemann_x_y hK
  have hd1 := congrArg (deriv · x) (funext fun t ↦ realPart_stripHolomorphicKernel hh t hy)
  have hd2 := congrArg (deriv · x) (funext fun t ↦ imagPart_stripHolomorphicKernel hh t hy)
  have hd3 : deriv (fun s : ℝ ↦ realPart (stripHolomorphicKernel h) x s) y =
      deriv (fun s : ℝ ↦ conjStripPoissonKernel h x s) y :=
    Filter.EventuallyEq.deriv_eq (by filter_upwards [hIoo] with s hs
                                     exact realPart_stripHolomorphicKernel hh x (abs_lt.mpr hs))
  have hd4 : deriv (fun s : ℝ ↦ imagPart (stripHolomorphicKernel h) x s) y =
      deriv (fun s : ℝ ↦ stripPoissonKernel h x s) y :=
    Filter.EventuallyEq.deriv_eq (by filter_upwards [hIoo] with s hs
                                     exact imagPart_stripHolomorphicKernel hh x (abs_lt.mpr hs))
  exact ⟨by rw [← hd1, ← hd4, hcr.1], by rw [← hd3, ← hd2, hcr.2.1]⟩

/-- Harmonicity of `z ↦ stripPoissonKernel h z.re z.im` on `{z : ℂ | |z.im| < h}` for `0 < h`. -/
theorem harmonicOnNhd_stripPoissonKernel {h : ℝ} (hh : 0 < h) :
    HarmonicOnNhd (fun z : ℂ ↦ stripPoissonKernel h z.re z.im) {z : ℂ | |z.im| < h} := fun z hz ↦
  (harmonicAt_congr_nhds (by
    filter_upwards [(isOpen_setOf_abs_im_lt h).mem_nhds hz] with w hw
    simpa [imagPart_def, Complex.re_add_im] using imagPart_stripHolomorphicKernel hh w.re hw)).mp
    (((differentiableOn_stripHolomorphicKernel hh).analyticOnNhd
      (isOpen_setOf_abs_im_lt h)) z hz).harmonicAt_im

/-- Harmonicity of `z ↦ conjStripPoissonKernel h z.re z.im` on `{z : ℂ | |z.im| < h}` for `0 < h`.
-/
theorem harmonicOnNhd_conjStripPoissonKernel {h : ℝ} (hh : 0 < h) :
    HarmonicOnNhd (fun z : ℂ ↦ conjStripPoissonKernel h z.re z.im) {z : ℂ | |z.im| < h} :=
  fun z hz ↦ (harmonicAt_congr_nhds (by
    filter_upwards [(isOpen_setOf_abs_im_lt h).mem_nhds hz] with w hw
    simpa [realPart_def, Complex.re_add_im] using realPart_stripHolomorphicKernel hh w.re hw)).mp
    (((differentiableOn_stripHolomorphicKernel hh).analyticOnNhd
      (isOpen_setOf_abs_im_lt h)) z hz).harmonicAt_re

/-! ### Strip Poisson representation and shrinking-strip complex-step limit -/

/-- Strip Poisson imaginary-part representation: if `F` is bounded and `DiffContOnCl` on
`horizontalStrip 0 h` (`0 < h`) and real on `ℝ`, then for every `x : ℝ` and `y ∈ Ioo 0 h`,
`imagPart F x y = ∫ t : ℝ, stripPoissonKernel h (x - t) y * imagPart F t h`. -/
theorem strip_poisson_imagPart_eq {F : ℂ → ℂ} {h : ℝ} (hh : 0 < h)
    (hF : DiffContOnCl ℂ F (horizontalStrip 0 h))
    (hB : Bornology.IsBounded (F '' horizontalClosedStrip 0 h))
    (hreal : ∀ t : ℝ, (F (t : ℂ)).im = 0) {x y : ℝ} (hy : y ∈ Ioo 0 h) :
    imagPart F x y = ∫ t : ℝ, stripPoissonKernel h (x - t) y * imagPart F t h := by
  let φ : ℂ → ℂ := fun w ↦ Complex.I * (h : ℂ) * w
  let G : ℂ → ℂ := fun w ↦ F (φ w)
  have hφ_im (w : ℂ) : (φ w).im = h * w.re := by simp [φ, Complex.mul_im, Complex.mul_re]
  have hφ_op : MapsTo φ (Complex.HadamardThreeLines.verticalStrip 0 1)
      (horizontalStrip 0 h) := fun w hw ↦ by
    rw [TauCeti.Complex.HadamardThreeLines.mem_verticalStrip_iff] at hw
    rw [mem_horizontalStrip, hφ_im]; exact ⟨mul_pos hh hw.1, by nlinarith [hh, hw.2]⟩
  have hφ_cl : MapsTo φ (Complex.HadamardThreeLines.verticalClosedStrip 0 1)
      (horizontalClosedStrip 0 h) := fun w hw ↦ by
    rw [TauCeti.Complex.HadamardThreeLines.mem_verticalClosedStrip_iff] at hw
    rw [mem_horizontalClosedStrip, hφ_im]; exact ⟨mul_nonneg hh.le hw.1, by nlinarith [hh, hw.2]⟩
  have hφ_diff : Differentiable ℂ φ := differentiable_id.const_mul _
  have hG_diff : DiffContOnCl ℂ G (Complex.HadamardThreeLines.verticalStrip 0 1) :=
    ⟨hF.differentiableOn.comp hφ_diff.differentiableOn hφ_op,
      (closure_horizontalStrip hh ▸ hF.continuousOn).comp hφ_diff.continuous.continuousOn
        fun w hw ↦ hφ_cl (TauCeti.Complex.HadamardThreeLines.closure_verticalStrip_subset 0 1 hw)⟩
  have hG_bdd : Bornology.IsBounded (G '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) :=
    hB.subset (by rintro _ ⟨w, hw, rfl⟩; exact ⟨φ w, hφ_cl hw, rfl⟩)
  have hy' : y / h ∈ Ioo 0 1 := ⟨div_pos hy.1 hh, (div_lt_one hh).mpr hy.2⟩
  have hpt : φ ((y / h : ℝ) + (-x / h : ℝ) * Complex.I) = (x : ℂ) + (y : ℂ) * Complex.I := by
    dsimp [φ]; push_cast; field_simp [hh.ne']; linear_combination -(x : ℂ) * Complex.I_sq
  have hleft_pt (τ : ℝ) : φ ((τ : ℂ) * Complex.I) = ((-h * τ : ℝ) : ℂ) := by
    dsimp [φ]; push_cast; linear_combination (h : ℂ) * τ * Complex.I_sq
  have hright_pt (τ : ℝ) : φ (1 + (τ : ℂ) * Complex.I) =
      ((-h * τ : ℝ) : ℂ) + (h : ℂ) * Complex.I := by
    dsimp [φ]; push_cast; linear_combination (h : ℂ) * τ * Complex.I_sq
  have him_eq : imagPart F x y =
      (∫ τ : ℝ, Complex.stripPoissonKernel₀ (y / h) (-x / h - τ) • G (τ * Complex.I)).im +
      (∫ τ : ℝ, Complex.stripPoissonKernel₁ (y / h) (-x / h - τ) • G (1 + τ * Complex.I)).im := by
    rw [imagPart_def, ← hpt]; exact congrArg Complex.im
      (Complex.strip_poisson_integral_eq hG_diff hG_bdd hy' (-x / h))
  have h0_im :
      (∫ τ : ℝ, Complex.stripPoissonKernel₀ (y / h) (-x / h - τ) • G (τ * Complex.I)).im = 0 := by
    rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm
      (Complex.integrable_stripPoissonKernel₀_smul hG_diff hG_bdd hy' (-x / h))]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun τ ↦ ?_)
    simp only [Complex.imCLM_apply, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, G, hleft_pt, hreal (-h * τ), mul_zero]; rfl
  have h1_im :
      (∫ τ : ℝ, Complex.stripPoissonKernel₁ (y / h) (-x / h - τ) • G (1 + τ * Complex.I)).im =
        ∫ τ : ℝ, Complex.stripPoissonKernel₁ (y / h) (-x / h - τ) * imagPart F (-h * τ) h := by
    rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm
      (Complex.integrable_stripPoissonKernel₁_smul hG_diff hG_bdd hy' (-x / h))]
    refine integral_congr_ae (Eventually.of_forall fun τ ↦ ?_)
    simp [Complex.real_smul, G, hright_pt, imagPart_def]
  rw [him_eq, h0_im, zero_add, h1_im]
  let f : ℝ → ℝ := fun τ ↦ Complex.stripPoissonKernel₁ (y / h) (-x / h - τ) * imagPart F (-h * τ) h
  have hcov : ∫ t : ℝ, f (-h⁻¹ * t) = h * ∫ τ : ℝ, f τ := by
    rw [MeasureTheory.Measure.integral_comp_mul_left f (-h⁻¹)]; simp [abs_of_pos hh]
  have hmul_eq : (∫ t : ℝ, stripPoissonKernel h (x - t) y * imagPart F t h) =
      h⁻¹ * ∫ t : ℝ, f (-h⁻¹ * t) := by
    rw [← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp [f]
    rw [stripPoissonKernel_eq_inv_mul_stripPoissonKernel₁ hh.ne',
      show -x / h - -h⁻¹ * t = -((x - t) / h) by field_simp [hh.ne']; ring,
      Complex.stripPoissonKernel₁_neg, show -h * (-h⁻¹ * t) = t by field_simp [hh.ne'], mul_assoc]
  rw [hmul_eq, hcov, ← mul_assoc, inv_mul_cancel₀ hh.ne', one_mul]

/-- Strip Poisson imaginary-part representation and shrinking-strip complex-step limit: if `F` is
holomorphic on an open neighborhood `Ω` of `horizontalClosedStrip 0 h₀` (`0 < h₀`), bounded on
`horizontalClosedStrip 0 h₀`, and real on `ℝ`, then `imagPart F` obeys the strip Poisson
representation for every `h ∈ Ioc 0 h₀`, and as `h → 0⁺`,
`imagPart F x h / h → ∂_x U(x, 0) = (F'(x)).re`. -/
theorem complexStep_from_strip {F : ℂ → ℂ} {Ω : Set ℂ} {h₀ : ℝ}
    (hh₀ : 0 < h₀) (hΩ : IsOpen Ω) (hsub : horizontalClosedStrip 0 h₀ ⊆ Ω)
    (hF : DifferentiableOn ℂ F Ω)
    (hB : Bornology.IsBounded (F '' horizontalClosedStrip 0 h₀))
    (hreal : ∀ t : ℝ, (t : ℂ) ∈ Ω → (F (t : ℂ)).im = 0) :
    (∀ h ∈ Ioc 0 h₀, ∀ x : ℝ, ∀ y ∈ Ioo 0 h,
      imagPart F x y = ∫ t : ℝ, stripPoissonKernel h (x - t) y * imagPart F t h) ∧
    ∀ x : ℝ,
      (deriv F (x : ℂ)).im = 0 ∧
      deriv (fun t : ℝ ↦ realPart F t 0) x = deriv (fun y : ℝ ↦ imagPart F x y) 0 ∧
      Tendsto (fun h : ℝ ↦ imagPart F x h / h) (𝓝[>] 0)
        (𝓝 (deriv (fun t : ℝ ↦ realPart F t 0) x)) ∧
      Tendsto (fun h : ℝ ↦ imagPart F x h / h) (𝓝[>] 0) (𝓝 (deriv F (x : ℂ)).re) := by
  have hreal_all : ∀ t : ℝ, (F (t : ℂ)).im = 0 := fun t ↦ hreal t (hsub (by simp [hh₀.le]))
  refine ⟨fun h hh x y hy ↦ ?_, fun x ↦ ?_⟩
  · have hsub_h : horizontalClosedStrip 0 h ⊆ horizontalClosedStrip 0 h₀ := fun z hz ↦ by
      rw [mem_horizontalClosedStrip] at hz ⊢; exact ⟨hz.1, hz.2.trans hh.2⟩
    have hDiffCl : DiffContOnCl ℂ F (horizontalStrip 0 h) :=
      ⟨hF.mono ((horizontalStrip_subset_horizontalClosedStrip 0 h).trans (hsub_h.trans hsub)),
        closure_horizontalStrip hh.1 ▸ hF.continuousOn.mono (hsub_h.trans hsub)⟩
    exact strip_poisson_imagPart_eq hh.1 hDiffCl (hB.subset (image_mono hsub_h)) hreal_all hy
  · obtain ⟨_, him, _, hcr, htend_u, htend_re, _⟩ :=
      complexStep_eq_of_cauchyRiemann hΩ hF hreal (hsub (by simp [hh₀.le]))
    have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) := nhdsWithin_mono 0 fun _ hz ↦ ne_of_gt hz
    rw [show (fun h : ℝ ↦ imagPart F x h / h) =
        fun h : ℝ ↦ (F ((x : ℂ) + (h : ℂ) * Complex.I)).im / h by funext h; rw [imagPart_def]]
    exact ⟨him, hcr, htend_u.mono_left hle, htend_re.mono_left hle⟩

/-! ### Holomorphic strip reconstruction and real-part recovery -/

/-- Holomorphic strip reconstruction `F̃(z) = ∫ t : ℝ, stripHolomorphicKernel h (z - t) * g t`
from upper-boundary imaginary data `g : ℝ → ℝ`. -/
noncomputable def stripHolomorphicReconstruction (h : ℝ) (g : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ t : ℝ, stripHolomorphicKernel h (z - (t : ℂ)) * (g t : ℂ)

/-- Definitional unfolding lemma for `stripHolomorphicReconstruction`. -/
theorem stripHolomorphicReconstruction_def (h : ℝ) (g : ℝ → ℝ) (z : ℂ) :
    stripHolomorphicReconstruction h g z =
      ∫ t : ℝ, stripHolomorphicKernel h (z - (t : ℂ)) * (g t : ℂ) := rfl

private lemma pi_mul_div_two_mul_eq {h : ℝ} (hh : h ≠ 0) (z : ℂ) :
    (Real.pi : ℂ) * z / (2 * (h : ℂ)) = ((Real.pi * z.re / (2 * h) : ℝ) : ℂ) +
      ((Real.pi * z.im / (2 * h) : ℝ) : ℂ) * Complex.I := by
  rw [show (2 : ℂ) * (h : ℂ) = ((2 * h : ℝ) : ℂ) by push_cast; rfl]
  apply Complex.ext
  · simp only [Complex.div_ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.add_re, Complex.I_re, mul_zero, Complex.I_im, mul_one]
    field_simp [hh]; ring
  · simp only [Complex.div_ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, Complex.add_im, Complex.I_re, mul_zero, Complex.I_im, mul_one]
    field_simp [hh]; ring

private lemma cosh_norm_sq_lower {h y₀ : ℝ} (hh : 0 < h) (hy₀ : y₀ < h)
    {z : ℂ} (hz : |z.im| ≤ y₀) :
    let a : ℝ := Real.pi * z.re / (2 * h)
    let b : ℝ := Real.pi * z.im / (2 * h)
    let θ₀ : ℝ := Real.pi * y₀ / (2 * h)
    0 < Real.cos θ₀ ∧
      Real.cosh a ^ 2 * Real.cos θ₀ ^ 2 ≤
        ‖Complex.cosh ((a : ℂ) + (b : ℂ) * Complex.I)‖ ^ 2 := by
  intro a b θ₀
  have hb : |b| ≤ θ₀ := by
    dsimp [b, θ₀]; rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (mul_pos two_pos hh)]
    gcongr
  have hθ₀_nn : 0 ≤ θ₀ := (abs_nonneg b).trans hb
  have hθ₀ : θ₀ < Real.pi / 2 := by
    dsimp [θ₀]; calc Real.pi * y₀ / (2 * h) < Real.pi * h / (2 * h) := by gcongr
      _ = Real.pi / 2 := by field_simp [hh.ne']
  have hcos_pos : 0 < Real.cos θ₀ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ₀⟩
  have hcos_le : Real.cos θ₀ ≤ Real.cos b := by
    have hm := Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg b, by linarith [Real.pi_pos]⟩
      ⟨hθ₀_nn, by linarith [Real.pi_pos]⟩ hb
    rwa [Real.cos_abs] at hm
  have hsq_le : Real.cos θ₀ ^ 2 ≤ Real.cos b ^ 2 := by nlinarith
  have hprod : 0 ≤ (Real.cosh a ^ 2 - 1) * (1 - Real.cos b ^ 2) :=
    mul_nonneg (sub_nonneg.mpr (by nlinarith [Real.one_le_cosh a]))
      (sub_nonneg.mpr (by linarith [Real.sin_sq_add_cos_sq b, sq_nonneg (Real.sin b)]))
  have hnorm_cosh : ‖Complex.cosh ((a : ℂ) + (b : ℂ) * Complex.I)‖ ^ 2 =
      Real.cosh a ^ 2 + Real.cos b ^ 2 - 1 := by
    rw [complex_cosh_add_mul_I, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
      mul_zero, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im, Complex.mul_im, zero_add]
    nlinarith [Real.cosh_sq_sub_sinh_sq a, Real.sin_sq_add_cos_sq b]
  refine ⟨hcos_pos, ?_⟩
  rw [hnorm_cosh]; exact (mul_le_mul_of_nonneg_left hsq_le (by positivity)).trans (by linarith)

private lemma norm_two_mul_ofReal {h : ℝ} (hh : 0 < h) : ‖(2 : ℂ) * (h : ℂ)‖ = 2 * h := by
  rw [show (2 : ℂ) * (h : ℂ) = ((2 * h : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mul_pos two_pos hh)]

private lemma norm_stripHolomorphicKernel_le {h y₀ : ℝ} (hh : 0 < h) (hy₀ : y₀ < h)
    {z : ℂ} (hz : |z.im| ≤ y₀) :
    ‖stripHolomorphicKernel h z‖ ≤ (2 * h)⁻¹ * (Real.cos (Real.pi * y₀ / (2 * h)))⁻¹ := by
  obtain ⟨hcos_pos, hden_ge⟩ := cosh_norm_sq_lower hh hy₀ hz
  set a : ℝ := Real.pi * z.re / (2 * h)
  set b : ℝ := Real.pi * z.im / (2 * h)
  set θ₀ : ℝ := Real.pi * y₀ / (2 * h)
  have hnum_le : ‖Complex.sinh ((a : ℂ) + (b : ℂ) * Complex.I)‖ ^ 2 ≤ Real.cosh a ^ 2 := by
    rw [complex_sinh_add_mul_I, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
      mul_zero, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im, Complex.mul_im, zero_add]
    nlinarith [Real.cosh_sq_sub_sinh_sq a, Real.sin_sq_add_cos_sq b, sq_nonneg (Real.cos b)]
  have hcosh_pos : 0 < ‖Complex.cosh ((a : ℂ) + (b : ℂ) * Complex.I)‖ ^ 2 :=
    lt_of_lt_of_le (by positivity) hden_ge
  have htanh_sq : ‖Complex.tanh ((a : ℂ) + (b : ℂ) * Complex.I)‖ ^ 2 ≤ (Real.cos θ₀)⁻¹ ^ 2 := by
    rw [Complex.tanh_eq_sinh_div_cosh, norm_div, div_pow, inv_pow, div_le_iff₀ hcosh_pos]
    calc ‖Complex.sinh ((a : ℂ) + (b : ℂ) * Complex.I)‖ ^ 2
        ≤ Real.cosh a ^ 2 := hnum_le
      _ = (Real.cos θ₀ ^ 2)⁻¹ * (Real.cosh a ^ 2 * Real.cos θ₀ ^ 2) := by field_simp [hcos_pos.ne']
      _ ≤ (Real.cos θ₀ ^ 2)⁻¹ * ‖Complex.cosh ((a : ℂ) + (b : ℂ) * Complex.I)‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hden_ge (by positivity)
  rw [stripHolomorphicKernel_def, pi_mul_div_two_mul_eq hh.ne' z, norm_mul, norm_inv,
    norm_two_mul_ofReal hh]
  exact mul_le_mul_of_nonneg_left (le_of_sq_le_sq htanh_sq (inv_pos.mpr hcos_pos).le)
    (by positivity)

private lemma integrable_stripHolomorphicKernel_mul {h : ℝ} (hh : 0 < h) {g : ℝ → ℝ}
    (hg : Integrable g volume) {z : ℂ} (hz : |z.im| < h) :
    Integrable (fun t : ℝ ↦ stripHolomorphicKernel h (z - (t : ℂ)) * (g t : ℂ)) volume := by
  have hcont : Continuous fun t : ℝ ↦ stripHolomorphicKernel h (z - (t : ℂ)) := by
    refine Continuous.const_mul ((Complex.continuous_sinh.comp ?_).div
      (Complex.continuous_cosh.comp ?_) fun t ↦ cosh_pi_mul_div_two_mul_ne_zero hh
      (by simpa using hz)) _ <;>
      exact (continuous_const.mul (continuous_const.sub Complex.continuous_ofReal)).div_const _
  refine (hg.norm.const_mul ((2 * h)⁻¹ * (Real.cos (Real.pi * |z.im| / (2 * h)))⁻¹)).mono'
    (hcont.aestronglyMeasurable.mul
      (Complex.ofRealCLM.continuous.comp_aestronglyMeasurable hg.aestronglyMeasurable))
    (Eventually.of_forall fun t ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (norm_stripHolomorphicKernel_le hh hz (by simp)) (abs_nonneg _)

private lemma stripHolomorphicReconstruction_clm {h : ℝ} (hh : 0 < h) {g : ℝ → ℝ}
    (hg : Integrable g volume) (L : ℂ →L[ℝ] ℝ) (x : ℝ) {y : ℝ} (hy : |y| < h) :
    L (stripHolomorphicReconstruction h g ((x : ℂ) + (y : ℂ) * Complex.I)) =
      ∫ t : ℝ, L ((conjStripPoissonKernel h (x - t) y : ℂ) +
        Complex.I * (stripPoissonKernel h (x - t) y : ℂ)) * g t := by
  have hint := integrable_stripHolomorphicKernel_mul hh hg (z := (x : ℂ) + (y : ℂ) * Complex.I)
    (by simpa using hy)
  rw [stripHolomorphicReconstruction_def, ← L.integral_comp_comm hint]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_); dsimp only
  have hsub : (x : ℂ) + (y : ℂ) * Complex.I - (t : ℂ) =
      ((x - t : ℝ) : ℂ) + (y : ℂ) * Complex.I := by push_cast; ring
  rw [hsub, stripHolomorphicKernel_eq_conj_add_I_mul hh.ne'
    (stripKernel_denom_pos hh (x - t) hy).ne', mul_comm _ ((g t : ℝ) : ℂ),
    ← Complex.real_smul, map_smul, smul_eq_mul, mul_comm]

/-- Real part of `stripHolomorphicReconstruction h g (x + i y)` for `0 < h`, `g ∈ L¹(ℝ)`,
and `|y| < h`. -/
theorem stripHolomorphicReconstruction_re {h : ℝ} (hh : 0 < h) {g : ℝ → ℝ}
    (hg : Integrable g volume) (x : ℝ) {y : ℝ} (hy : |y| < h) :
    (stripHolomorphicReconstruction h g ((x : ℂ) + (y : ℂ) * Complex.I)).re =
      ∫ t : ℝ, conjStripPoissonKernel h (x - t) y * g t := by
  simpa using stripHolomorphicReconstruction_clm hh hg Complex.reCLM x hy

/-- Imaginary part of `stripHolomorphicReconstruction h g (x + i y)` for `0 < h`, `g ∈ L¹(ℝ)`,
and `|y| < h`. -/
theorem stripHolomorphicReconstruction_im {h : ℝ} (hh : 0 < h) {g : ℝ → ℝ}
    (hg : Integrable g volume) (x : ℝ) {y : ℝ} (hy : |y| < h) :
    (stripHolomorphicReconstruction h g ((x : ℂ) + (y : ℂ) * Complex.I)).im =
      ∫ t : ℝ, stripPoissonKernel h (x - t) y * g t := by
  simpa using stripHolomorphicReconstruction_clm hh hg Complex.imCLM x hy

/-- Holomorphicity of `stripHolomorphicReconstruction h g` on `{z : ℂ | |z.im| < h}` for
`0 < h` and `g ∈ L¹(ℝ)`. -/
theorem differentiableOn_stripHolomorphicReconstruction {h : ℝ} (hh : 0 < h) {g : ℝ → ℝ}
    (hg : Integrable g volume) :
    DifferentiableOn ℂ (stripHolomorphicReconstruction h g) {z : ℂ | |z.im| < h} := by
  intro z₀ (hz₀ : |z₀.im| < h)
  let r : ℝ := (h - |z₀.im|) / 2
  let y₀ : ℝ := (h + |z₀.im|) / 2
  have hr : 0 < r := half_pos (sub_pos.mpr hz₀)
  have hy₀_lt : y₀ < h := by dsimp [y₀]; linarith
  have hball_im : ∀ z ∈ Metric.ball z₀ r, |z.im| ≤ y₀ := fun z hz ↦ by
    have him : |z.im - z₀.im| ≤ ‖z - z₀‖ := by simpa using Complex.abs_im_le_norm (z - z₀)
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have htri : |z.im| ≤ |z₀.im| + |z.im - z₀.im| := by
      simpa [sub_eq_add_neg] using abs_add_le z₀.im (z.im - z₀.im)
    dsimp [y₀, r] at *; linarith
  let F : ℂ → ℝ → ℂ := fun z t ↦ stripHolomorphicKernel h (z - (t : ℂ)) * (g t : ℂ)
  let F' : ℂ → ℝ → ℂ := fun z t ↦
    (2 * (h : ℂ))⁻¹ * ((Real.pi : ℂ) / (2 * (h : ℂ))) *
      (Complex.cosh ((Real.pi : ℂ) * (z - (t : ℂ)) / (2 * (h : ℂ))) ^ 2)⁻¹ * (g t : ℂ)
  have hF_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (F z) volume := by
    filter_upwards [(isOpen_setOf_abs_im_lt h).mem_nhds hz₀] with z hz
    exact (integrable_stripHolomorphicKernel_mul hh hg hz).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' z₀) volume := by
    have hcont : Continuous fun t : ℝ ↦
        (Complex.cosh ((Real.pi : ℂ) * (z₀ - (t : ℂ)) / (2 * (h : ℂ))) ^ 2)⁻¹ :=
      Continuous.inv₀ (((Complex.continuous_cosh.comp ((continuous_const.mul (continuous_const.sub
        Complex.continuous_ofReal)).div_const _)).pow 2))
        fun t ↦ pow_ne_zero 2 (cosh_pi_mul_div_two_mul_ne_zero hh (by simpa using hz₀))
    exact (continuous_const.mul hcont).aestronglyMeasurable.mul
      (Complex.ofRealCLM.continuous.comp_aestronglyMeasurable hg.aestronglyMeasurable)
  let C : ℝ := (2 * h)⁻¹ * (Real.pi / (2 * h)) * (Real.cos (Real.pi * y₀ / (2 * h)) ^ 2)⁻¹
  have h_bound : ∀ᵐ t ∂volume, ∀ z ∈ Metric.ball z₀ r, ‖F' z t‖ ≤ C * |g t| := by
    refine ae_of_all volume fun t z hz ↦ ?_
    have hzim : |(z - (t : ℂ)).im| ≤ y₀ := by simpa using hball_im z hz
    obtain ⟨_, hden_ge⟩ := cosh_norm_sq_lower hh hy₀_lt hzim
    set a : ℝ := Real.pi * (z - (t : ℂ)).re / (2 * h)
    set b : ℝ := Real.pi * (z - (t : ℂ)).im / (2 * h)
    set θ₀ : ℝ := Real.pi * y₀ / (2 * h)
    have hden_ge' : Real.cos θ₀ ^ 2 ≤ ‖Complex.cosh ((a : ℂ) + (b : ℂ) * Complex.I)‖ ^ 2 :=
      (le_mul_of_one_le_left (sq_nonneg _) (by nlinarith [Real.one_le_cosh a])).trans hden_ge
    have hinv_le : ‖(Complex.cosh ((a : ℂ) + (b : ℂ) * Complex.I) ^ 2)⁻¹‖ ≤
        (Real.cos θ₀ ^ 2)⁻¹ := by
      rw [norm_inv, norm_pow]; exact inv_anti₀ (by positivity) hden_ge'
    have hpih : ‖(Real.pi : ℂ) / (2 * (h : ℂ))‖ = Real.pi / (2 * h) := by
      rw [show (Real.pi : ℂ) / (2 * (h : ℂ)) = ((Real.pi / (2 * h) : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos Real.pi_pos (mul_pos two_pos hh))]
    dsimp [F']; rw [pi_mul_div_two_mul_eq hh.ne' (z - (t : ℂ)), norm_mul, norm_mul, norm_mul,
      norm_inv, norm_two_mul_ofReal hh, hpih, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hinv_le (by positivity)) (abs_nonneg _)
  have h_diff : ∀ᵐ t ∂volume, ∀ z ∈ Metric.ball z₀ r,
      HasDerivAt (fun w : ℂ ↦ F w t) (F' z t) z := by
    refine ae_of_all volume fun t z hz ↦ ?_
    have hzim : |(z - (t : ℂ)).im| < h := by simpa using (hball_im z hz).trans_lt hy₀_lt
    have hline : HasDerivAt (fun w : ℂ ↦ (Real.pi : ℂ) * (w - (t : ℂ)) / (2 * (h : ℂ)))
        ((Real.pi : ℂ) / (2 * (h : ℂ))) z := by
      simpa using (((hasDerivAt_id z).sub_const (t : ℂ)).const_mul (Real.pi : ℂ)).div_const
        (2 * (h : ℂ))
    have htanh := (hasDerivAt_complex_tanh (cosh_pi_mul_div_two_mul_ne_zero hh hzim)).comp z hline
    have hscaled := (htanh.const_mul (2 * (h : ℂ))⁻¹).mul_const (g t : ℂ)
    have hfeq : (fun w : ℂ ↦ (2 * (h : ℂ))⁻¹ * (Complex.tanh ∘ fun u : ℂ ↦
          (Real.pi : ℂ) * (u - (t : ℂ)) / (2 * (h : ℂ))) w * (g t : ℂ)) =
        fun w : ℂ ↦ F w t := by funext w; simp [F, stripHolomorphicKernel_def]
    rw [hfeq] at hscaled; convert hscaled using 1; dsimp [F']; ring
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ hr) hF_meas
    (integrable_stripHolomorphicKernel_mul hh hg hz₀) hF'_meas h_bound
    (hg.norm.const_mul C) h_diff).2
  rw [show (fun z : ℂ ↦ ∫ t : ℝ, F z t) = stripHolomorphicReconstruction h g by funext z; rfl] at hd
  exact hd.differentiableAt.differentiableWithinAt

/-- Complex-analyticity of `stripHolomorphicReconstruction h g` on `{z : ℂ | |z.im| < h}` for
`0 < h` and `g ∈ L¹(ℝ)`. -/
theorem analyticOnNhd_stripHolomorphicReconstruction {h : ℝ} (hh : 0 < h) {g : ℝ → ℝ}
    (hg : Integrable g volume) :
    AnalyticOnNhd ℂ (stripHolomorphicReconstruction h g) {z : ℂ | |z.im| < h} :=
  (differentiableOn_stripHolomorphicReconstruction hh hg).analyticOnNhd
    (isOpen_setOf_abs_im_lt h)

/-- Real-part and imaginary-part strip reconstruction: if `F` is holomorphic on an open
neighborhood `Ω` of `horizontalClosedStrip 0 h` (`0 < h`), bounded on `horizontalClosedStrip 0 h`,
real on `ℝ`, and has Lebesgue integrable upper-boundary imaginary trace `g_h t := imagPart F t h`,
then `F` is reconstructed on `0 < y < h` and on the real boundary `y = 0` by `stripPoissonKernel`
and `conjStripPoissonKernel` up to a single real additive constant `C : ℝ`. -/
theorem strip_realPart_reconstruction {F : ℂ → ℂ} {Ω : Set ℂ} {h : ℝ}
    (hh : 0 < h) (hΩ : IsOpen Ω) (hsub : horizontalClosedStrip 0 h ⊆ Ω)
    (hF : DifferentiableOn ℂ F Ω)
    (hB : Bornology.IsBounded (F '' horizontalClosedStrip 0 h))
    (hreal : ∀ t : ℝ, (F (t : ℂ)).im = 0)
    (hint : Integrable (fun t : ℝ ↦ imagPart F t h) volume) :
    ∃ C : ℝ,
      (∀ x : ℝ, ∀ y ∈ Ioo 0 h,
        imagPart F x y = ∫ t : ℝ, stripPoissonKernel h (x - t) y * imagPart F t h) ∧
      (∀ x : ℝ, ∀ y ∈ Ioo 0 h,
        realPart F x y = (∫ t : ℝ, conjStripPoissonKernel h (x - t) y * imagPart F t h) + C) ∧
      (∀ x : ℝ, realPart F x 0 =
        (∫ t : ℝ, ((2 * h)⁻¹ * Real.tanh (Real.pi * (x - t) / (2 * h))) * imagPart F t h) +
          C) := by
  let g : ℝ → ℝ := fun t ↦ imagPart F t h; let Ft : ℂ → ℂ := stripHolomorphicReconstruction h g
  have hDiffCl : DiffContOnCl ℂ F (horizontalStrip 0 h) :=
    ⟨hF.mono ((horizontalStrip_subset_horizontalClosedStrip 0 h).trans hsub),
      closure_horizontalStrip hh ▸ hF.continuousOn.mono hsub⟩
  have him_eq : ∀ x : ℝ, ∀ y ∈ Ioo 0 h,
      imagPart F x y = ∫ t : ℝ, stripPoissonKernel h (x - t) y * g t :=
    fun x y hy ↦ strip_poisson_imagPart_eq hh hDiffCl hB hreal hy
  have hFt_diff := differentiableOn_stripHolomorphicReconstruction hh hint
  have hstrip_sub : horizontalStrip 0 h ⊆ {z : ℂ | |z.im| < h} := fun z hz ↦ by
    rw [mem_horizontalStrip] at hz; exact abs_lt.mpr ⟨by linarith, hz.2⟩
  let G : ℂ → ℂ := fun z ↦ F z - Ft z
  have hG_diff : DifferentiableOn ℂ G (horizontalStrip 0 h) :=
    (hF.mono ((horizontalStrip_subset_horizontalClosedStrip 0 h).trans hsub)).sub
      (hFt_diff.mono hstrip_sub)
  have hG_im_zero : ∀ z ∈ horizontalStrip 0 h, (G z).im = 0 := fun z hz ↦ by
    rw [mem_horizontalStrip] at hz
    have hzim : |z.im| < h := abs_lt.mpr ⟨by linarith, hz.2⟩
    have hFt_im : (Ft z).im = ∫ t : ℝ, stripPoissonKernel h (z.re - t) z.im * g t := by
      conv_lhs => rw [← Complex.re_add_im z]
      exact stripHolomorphicReconstruction_im hh hint z.re hzim
    change (F z).im - (Ft z).im = 0
    rw [show (F z).im = imagPart F z.re z.im by rw [imagPart_def, Complex.re_add_im],
      hFt_im, him_eq z.re z.im hz, sub_self]
  have hG_deriv_zero : EqOn (deriv G) 0 (horizontalStrip 0 h) := fun z hz ↦ by
    have hG_at : DifferentiableAt ℂ G ((z.re : ℂ) + (z.im : ℂ) * Complex.I) := by
      rw [Complex.re_add_im]
      exact hG_diff.differentiableAt ((isOpen_horizontalStrip 0 h).mem_nhds hz)
    have him_part := (hasDerivAt_imagPart_fst hG_at).unique
      ((hasDerivAt_const z.re (0 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
        dsimp only; rw [imagPart_def]
        exact hG_im_zero _ (by rw [mem_horizontalStrip]; simpa using hz)))
    have hre_part := (hasDerivAt_imagPart_snd hG_at).unique
      ((hasDerivAt_const z.im (0 : ℝ)).congr_of_eventuallyEq (by
        filter_upwards [isOpen_Ioo.mem_nhds (by simpa [mem_horizontalStrip] using hz)] with s hs
        rw [imagPart_def]; exact hG_im_zero _ (by rw [mem_horizontalStrip]; simpa using hs)))
    rw [Complex.re_add_im] at hre_part him_part; exact Complex.ext hre_part him_part
  obtain ⟨c, hc⟩ := (isOpen_horizontalStrip 0 h).exists_is_const_of_deriv_eq_zero
    (isPreconnected_horizontalStrip 0 h) hG_diff hG_deriv_zero
  have hz₀ : ((h / 2 : ℝ) : ℂ) * Complex.I ∈ horizontalStrip 0 h := by
    rw [mem_horizontalStrip]; simpa using hh
  have hc_eq : c = (c.re : ℂ) := Complex.ext rfl (by rw [← hc _ hz₀]; exact hG_im_zero _ hz₀)
  have hF_eq : ∀ z ∈ horizontalStrip 0 h, F z = Ft z + (c.re : ℂ) := fun z hz ↦
    (sub_eq_iff_eq_add.mp ((hc z hz).trans hc_eq)).trans (add_comm _ _)
  refine ⟨c.re, him_eq, fun x y hy ↦ ?_, fun x ↦ ?_⟩
  · have hzy : (x : ℂ) + (y : ℂ) * Complex.I ∈ horizontalStrip 0 h := by
      rw [mem_horizontalStrip]; simpa using hy
    have hre := congrArg Complex.re (hF_eq _ hzy)
    rw [realPart_def, hre, Complex.add_re, Complex.ofReal_re,
      stripHolomorphicReconstruction_re hh hint x (abs_lt.mpr ⟨by linarith [hy.1], hy.2⟩)]
  · have hF_cont : ContinuousAt F (x : ℂ) :=
      (hF.differentiableAt (hΩ.mem_nhds (hsub (by simp [hh.le])))).continuousAt
    have hFt_cont : ContinuousAt Ft (x : ℂ) := (hFt_diff.differentiableAt
      ((isOpen_setOf_abs_im_lt h).mem_nhds (by simpa using hh))).continuousAt
    have hline : Tendsto (fun s : ℝ ↦ (x : ℂ) + (s : ℂ) * Complex.I) (𝓝[>] 0) (𝓝 (x : ℂ)) := by
      have h0 : ContinuousAt (fun s : ℝ ↦ (x : ℂ) + (s : ℂ) * Complex.I) 0 := by fun_prop
      simpa using h0.tendsto.mono_left nhdsWithin_le_nhds
    have hev : (fun s : ℝ ↦ F ((x : ℂ) + (s : ℂ) * Complex.I)) =ᶠ[𝓝[>] 0]
        fun s : ℝ ↦ Ft ((x : ℂ) + (s : ℂ) * Complex.I) + (c.re : ℂ) := by
      filter_upwards [Ioo_mem_nhdsGT hh] with s hs
      exact hF_eq _ (by rw [mem_horizontalStrip]; simpa using hs)
    have hFx := tendsto_nhds_unique ((hF_cont.tendsto.comp hline).congr' hev)
      ((hFt_cont.tendsto.comp hline).add tendsto_const_nhds)
    have hFt_x : (Ft (x : ℂ)).re = ∫ t : ℝ, conjStripPoissonKernel h (x - t) 0 * g t := by
      rw [show (x : ℂ) = (x : ℂ) + (0 : ℝ) * Complex.I by simp]
      exact stripHolomorphicReconstruction_re hh hint x (by simpa using hh)
    rw [realPart_zero, congrArg Complex.re hFx, Complex.add_re, Complex.ofReal_re, hFt_x]
    congr 1; exact integral_congr_ae (Eventually.of_forall fun t ↦ by
      dsimp only; rw [conjStripPoissonKernel_zero hh.ne'])

/-! ### Counterexamples for omitted boundedness and integrability hypotheses -/

/-- Counterexample showing that boundedness on the closed strip cannot be omitted from strip
Poisson reconstruction: for `0 < h`, `F(z) = exp((π / h) z)` is entire, real on `ℝ`, and has
`imagPart F t h = 0` for all `t : ℝ`, yet `imagPart F 0 (h / 2) = 1`. -/
theorem counterexample_stripPoisson_unbounded {h : ℝ} (hh : 0 < h) :
    let F : ℂ → ℂ := fun z ↦ Complex.exp (((Real.pi / h : ℝ) : ℂ) * z)
    Differentiable ℂ F ∧
    (∀ t : ℝ, (F (t : ℂ)).im = 0) ∧
    (∀ t : ℝ, imagPart F t h = 0) ∧
    (∫ t : ℝ, stripPoissonKernel h (0 - t) (h / 2) * imagPart F t h) = 0 ∧
    imagPart F 0 (h / 2) = 1 := by
  intro F
  have him_h : ∀ t : ℝ, imagPart F t h = 0 := fun t ↦ by
    rw [imagPart_def]; dsimp [F]
    rw [show ((Real.pi / h : ℝ) : ℂ) * ((t : ℂ) + (h : ℂ) * Complex.I) =
        ((Real.pi * t / h : ℝ) : ℂ) + (Real.pi : ℂ) * Complex.I by push_cast; field_simp [hh.ne'],
      Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one, Complex.neg_im,
      ← Complex.ofReal_exp, Complex.ofReal_im, neg_zero]
  refine ⟨(differentiable_id.const_mul _).cexp,
    fun t ↦ by dsimp [F]; rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, Complex.ofReal_im],
    him_h, by simp [him_h], ?_⟩
  rw [imagPart_def]; dsimp [F]
  rw [show ((Real.pi / h : ℝ) : ℂ) * (0 + ((h / 2 : ℝ) : ℂ) * Complex.I) =
      ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; field_simp [hh.ne']; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; simp

/-- Counterexample showing that integrability of `g_h` cannot be omitted from conjugate strip
Poisson reconstruction: for `0 < h`, `F(z) = cos z` is entire, real on `ℝ`, and bounded on
`horizontalClosedStrip 0 h`, yet `t ↦ conjStripPoissonKernel h (0 - t) 0 *
imagPart Complex.cos t h` is neither Lebesgue integrable on `ℝ` nor convergent as a symmetric
principal value. -/
theorem counterexample_conjStripPoisson_not_integrable {h : ℝ} (hh : 0 < h) :
    Differentiable ℂ Complex.cos ∧
    (∀ t : ℝ, (Complex.cos (t : ℂ)).im = 0) ∧
    Bornology.IsBounded (Complex.cos '' horizontalClosedStrip 0 h) ∧
    ¬ Integrable (fun t : ℝ ↦ conjStripPoissonKernel h (0 - t) 0 *
      imagPart Complex.cos t h) volume ∧
    ¬ ∃ L : ℝ, Tendsto
      (fun R : ℝ ↦ ∫ t in (-R)..R, conjStripPoissonKernel h (0 - t) 0 *
        imagPart Complex.cos t h)
      atTop (𝓝 L) := by
  have hbdd : Bornology.IsBounded (Complex.cos '' horizontalClosedStrip 0 h) := by
    refine isBounded_iff_forall_norm_le.2 ⟨Real.cosh h + Real.sinh h, ?_⟩
    rintro _ ⟨z, hz, rfl⟩; rw [mem_horizontalClosedStrip] at hz
    have hre_b : |Real.cos z.re * Real.cosh z.im| ≤ Real.cosh h := by
      rw [abs_mul, abs_of_pos (Real.cosh_pos z.im)]
      have hc : Real.cosh z.im ≤ Real.cosh h :=
        Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg hz.1, abs_of_pos hh]; exact hz.2)
      nlinarith [Real.abs_cos_le_one z.re, Real.cosh_pos z.im]
    have him_b : |Real.sin z.re * Real.sinh z.im| ≤ Real.sinh h := by
      rw [abs_mul, abs_of_nonneg (Real.sinh_nonneg_iff.mpr hz.1)]
      nlinarith [Real.abs_sin_le_one z.re, Real.sinh_nonneg_iff.mpr hz.1,
        Real.sinh_le_sinh.mpr hz.2]
    rw [show Complex.cos z = ((Real.cos z.re * Real.cosh z.im : ℝ) : ℂ) -
        ((Real.sin z.re * Real.sinh z.im : ℝ) : ℂ) * Complex.I by
      rw [Complex.cos_eq z, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cosh,
        ← Complex.ofReal_sinh]; push_cast; ring]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]; exact add_le_add hre_b him_b
  let φ : ℝ → ℝ := fun t ↦ conjStripPoissonKernel h (0 - t) 0 * imagPart Complex.cos t h
  let α : ℝ := (2 * h)⁻¹ * Real.sinh h; let c : ℝ := Real.pi / (2 * h)
  have hα : 0 < α := mul_pos (inv_pos.mpr (mul_pos two_pos hh)) (Real.sinh_pos_iff.mpr hh)
  have hφ_eq : ∀ t : ℝ, φ t = α * (Real.tanh (c * t) * Real.sin t) := fun t ↦ by
    dsimp [φ, α, c]; rw [zero_sub, conjStripPoissonKernel_neg_left,
      conjStripPoissonKernel_zero hh.ne', imagPart_def, Complex.cos_add_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_cosh, ← Complex.ofReal_sin, ← Complex.ofReal_sinh, ← Complex.ofReal_mul]
    simp only [Complex.sub_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_mul,
      zero_sub]
    rw [show Real.pi * t / (2 * h) = Real.pi / (2 * h) * t by ring]; ring
  have hmain_cont : Continuous (fun t : ℝ ↦ Real.tanh (c * t) * Real.sin t) :=
    (Real.continuous_tanh.comp (continuous_const.mul continuous_id)).mul Real.continuous_sin
  have hφ_cont : Continuous φ := by rw [funext hφ_eq]; exact continuous_const.mul hmain_cont
  let ψ : ℝ → ℝ := fun t ↦ (1 - Real.tanh (c * t)) * Real.sin t
  have hψ_cont : Continuous ψ := (continuous_const.sub
    (Real.continuous_tanh.comp (continuous_const.mul continuous_id))).mul Real.continuous_sin
  have hψ_int : IntegrableOn ψ (Ioi 0) volume := by
    have hc : 0 < c := div_pos Real.pi_pos (mul_pos two_pos hh)
    refine ((integrableOn_exp_mul_Ioi (by linarith : -(2 * c) < 0) 0).const_mul 2).mono'
      hψ_cont.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr (Real.tanh_lt_one _).le)]
    calc (1 - Real.tanh (c * t)) * |Real.sin t|
        ≤ (1 - Real.tanh (c * t)) * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _)
            (sub_nonneg.mpr (Real.tanh_lt_one _).le)
      _ ≤ 2 * Real.exp (-(2 * c) * t) := by
            rw [mul_one, show -(2 * c) * t = -(2 * (c * t)) by ring]; exact Real.one_sub_tanh_le _
  have hno_pv : ¬ ∃ L : ℝ, Tendsto (fun R : ℝ ↦ ∫ t in (-R)..R, φ t) atTop (𝓝 L) := by
    rintro ⟨L, hL⟩
    have hsym (R : ℝ) : ∫ t in (-R)..R, φ t =
        2 * α * ∫ t in (0 : ℝ)..R, Real.tanh (c * t) * Real.sin t := by
      have hsplit := (intervalIntegral.integral_add_adjacent_intervals
        (hφ_cont.intervalIntegrable (μ := volume) (-R) 0)
        (hφ_cont.intervalIntegrable (μ := volume) 0 R)).symm
      have hneg : ∫ t in (-R)..0, φ t = ∫ t in (0 : ℝ)..R, φ t := by
        have hcomp := intervalIntegral.integral_comp_neg (a := 0) (b := R) (f := φ)
        simp only [neg_zero] at hcomp; rw [← hcomp]
        exact intervalIntegral.integral_congr fun t _ ↦ by
          rw [hφ_eq, hφ_eq, mul_neg, Real.tanh_neg, Real.sin_neg]; ring
      have hmul : ∫ t in (0 : ℝ)..R, φ t =
          α * ∫ t in (0 : ℝ)..R, Real.tanh (c * t) * Real.sin t := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun t _ ↦ hφ_eq t
      rw [hsplit, hneg, ← two_mul, hmul]; dsimp [α]; ring
    have hlim_main : Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..R, Real.tanh (c * t) * Real.sin t)
        atTop (𝓝 ((2 * α)⁻¹ * L)) := (hL.const_mul (2 * α)⁻¹).congr fun R ↦ by
      rw [hsym R, ← mul_assoc, inv_mul_cancel₀ (mul_ne_zero two_ne_zero hα.ne'), one_mul]
    have hcos_eq (R : ℝ) : Real.cos R = 1 -
        ((∫ t in (0 : ℝ)..R, Real.tanh (c * t) * Real.sin t) + ∫ t in (0 : ℝ)..R, ψ t) := by
      have hadd := intervalIntegral.integral_add (hmain_cont.intervalIntegrable (μ := volume) 0 R)
        (hψ_cont.intervalIntegrable (μ := volume) 0 R)
      have hsin_eq : (∫ t in (0 : ℝ)..R, Real.tanh (c * t) * Real.sin t + ψ t) =
          ∫ t in (0 : ℝ)..R, Real.sin t :=
        intervalIntegral.integral_congr fun t _ ↦ by dsimp [ψ]; ring
      rw [← hadd, hsin_eq, integral_sin, Real.cos_zero]; ring
    have hcos_lim : Tendsto Real.cos atTop (𝓝 (1 - ((2 * α)⁻¹ * L + ∫ t in Ioi (0 : ℝ), ψ t))) :=
      (tendsto_const_nhds.sub (hlim_main.add
        (MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 hψ_int tendsto_id))).congr
        fun R ↦ (hcos_eq R).symm
    have hnat_top : Tendsto (fun n : ℕ ↦ (n : ℝ) * (2 * Real.pi)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const (mul_pos two_pos Real.pi_pos)
    have h1 := tendsto_nhds_unique (f := fun n : ℕ ↦ Real.cos ((n : ℝ) * (2 * Real.pi)))
      (a := (1 : ℝ)) (by simp [Real.cos_nat_mul_two_pi]) (hcos_lim.comp hnat_top)
    have h2 := tendsto_nhds_unique (f := fun n : ℕ ↦ Real.cos ((n : ℝ) * (2 * Real.pi) + Real.pi))
      (a := (-1 : ℝ)) (by simp)
      (hcos_lim.comp (tendsto_atTop_add_const_right atTop Real.pi hnat_top))
    linarith
  exact ⟨Complex.differentiable_cos, fun t ↦ Complex.cos_ofReal_im t, hbdd,
    fun hint ↦ hno_pv ⟨∫ t : ℝ, φ t,
      MeasureTheory.intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id⟩,
    hno_pv⟩

end Papers.arxiv_2608_17924
