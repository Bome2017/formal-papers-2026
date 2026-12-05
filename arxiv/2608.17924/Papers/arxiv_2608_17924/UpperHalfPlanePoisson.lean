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

public import PaperLib.Analysis.Complex.HalfPlaneHardy.Basic
public import PaperLib.Analysis.Complex.HilbertTransform.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Upper Half-Plane Poisson Reconstruction and Hilbert Boundary Limits
Formalization of `CS_Stieltjes_V0.tex` (`arXiv:2608.17924`),
Sections 4.1–4.2 (`eq.Poisson_kernel`, `eq.Cauchy_Hilbert_Poisson`, `eq.Convolution_real`,
`eq.Cauchy_Hilbert_Poisson_General_boundary`, `eq.Integral_Cauchy_Hilbert_Poisson`).

## Main declarations
* `uhpPoissonKernel`, `conjPoissonKernel`, `uhpPoissonKernel_add_I_mul_conjPoissonKernel`,
  `harmonicOnNhd_uhpPoissonKernel`, `harmonicOnNhd_conjPoissonKernel`, `deriv_uhpPoissonKernel_x`,
  `cauchyRiemann_uhpPoissonKernel`, `eq_conjPoissonKernel_add_const`,
  `integrable_uhpPoissonKernel_mul_of_bdd`, `tendsto_uhpPoissonIntegral_nhdsGT_zero`
* `uhpPoissonIntegral`, `uhpConjPoissonIntegral`, `uhpHolomorphicReconstruction`,
  `uhpHolomorphicReconstruction_eq_integral`, `differentiableOn_uhpHolomorphicReconstruction`,
  `analyticOnNhd_uhpHolomorphicReconstruction`, `harmonicOnNhd_uhpPoissonIntegral`,
  `harmonicOnNhd_uhpConjPoissonIntegral`, `cauchyRiemann_uhpPoissonIntegral`,
  `tendsto_uhpPoissonIntegral`, `uhpConjPoissonIntegral_eq_folded_integral`,
  `tendsto_uhpConjPoissonIntegral_hilbertTransformPV_re`,
  `tendsto_uhpConjPoissonIntegral_hilbertTransformPV`

## Source correspondence
* `\label{eq.Poisson_kernel}` (`CS_Stieltjes_V0.tex:384-416`): `uhpPoissonKernel`,
  `uhpPoissonKernel_eq_div`, `harmonicOnNhd_uhpPoissonKernel`, `integral_uhpPoissonKernel`,
  `tendsto_uhpPoissonIntegral_nhdsGT_zero`.
* `\label{eq.Cauchy_Hilbert_Poisson}` (`CS_Stieltjes_V0.tex:417-480`): `conjPoissonKernel`,
  `deriv_uhpPoissonKernel_x`, `cauchyRiemann_uhpPoissonKernel`, `eq_conjPoissonKernel_add_const`,
  `harmonicOnNhd_conjPoissonKernel`, `uhpPoissonKernel_add_I_mul_conjPoissonKernel`.
* `\label{eq.Convolution_real}`, `\label{eq.Cauchy_Hilbert_Poisson_General_boundary}`,
  `\label{eq.Integral_Cauchy_Hilbert_Poisson}` (`CS_Stieltjes_V0.tex:483-572`):
  `uhpPoissonIntegral`, `uhpConjPoissonIntegral`, `uhpHolomorphicReconstruction`,
  `uhpHolomorphicReconstruction_eq_integral`, `analyticOnNhd_uhpHolomorphicReconstruction`,
  `tendsto_uhpPoissonIntegral`, `uhpConjPoissonIntegral_eq_folded_integral`,
  `tendsto_uhpConjPoissonIntegral_hilbertTransformPV`.

-/

@[expose] public section

namespace Papers.arxiv_2608_17924

open Filter InnerProductSpace MeasureTheory Set Topology
open scoped ContDiff

section DiracKernels
/-- The upper half-plane Poisson kernel `P_y(x) = (1 / π) * (y / (x² + y²))`. -/
noncomputable def uhpPoissonKernel (y x : ℝ) : ℝ := Real.poissonKernelRight y x
/-- Definitional relation between `uhpPoissonKernel` and `Real.poissonKernelRight`. -/
theorem uhpPoissonKernel_def (y x : ℝ) : uhpPoissonKernel y x = Real.poissonKernelRight y x := rfl
/-- Explicit rational formula for `uhpPoissonKernel`. -/
theorem uhpPoissonKernel_eq_div (y x : ℝ) :
    uhpPoissonKernel y x = (1 / Real.pi) * (y / (x ^ 2 + y ^ 2)) := by
  rw [uhpPoissonKernel_def, Real.poissonKernelRight_apply, one_div, div_eq_mul_inv,
    div_eq_mul_inv, mul_inv, add_comm (y ^ 2) (x ^ 2)]; ring
/-- Strict positivity of `uhpPoissonKernel y x` for `y > 0`. -/
theorem uhpPoissonKernel_pos {y : ℝ} (hy : 0 < y) (x : ℝ) : 0 < uhpPoissonKernel y x :=
  Real.poissonKernelRight_pos hy x
/-- Nonnegativity of `uhpPoissonKernel y x` for `y ≥ 0`. -/
theorem uhpPoissonKernel_nonneg {y : ℝ} (hy : 0 ≤ y) (x : ℝ) : 0 ≤ uhpPoissonKernel y x :=
  Real.poissonKernelRight_nonneg hy x
/-- Even symmetry of `uhpPoissonKernel` in the horizontal variable. -/
@[simp] theorem uhpPoissonKernel_neg (y x : ℝ) :
    uhpPoissonKernel y (-x) = uhpPoissonKernel y x := Real.poissonKernelRight_neg y x
/-- Uniform upper bound `uhpPoissonKernel y x ≤ (π * y)⁻¹` for `y > 0`. -/
theorem uhpPoissonKernel_le_inv_pi_mul {y : ℝ} (hy : 0 < y) (x : ℝ) :
    uhpPoissonKernel y x ≤ (Real.pi * y)⁻¹ := Real.poissonKernelRight_le_inv_pi_mul hy x
/-- Continuity of `x ↦ uhpPoissonKernel y x` for `y ≠ 0`. -/
theorem continuous_uhpPoissonKernel {y : ℝ} (hy : y ≠ 0) : Continuous (uhpPoissonKernel y) :=
  Real.continuous_poissonKernelRight hy
/-- Integrability of `x ↦ uhpPoissonKernel y x` on `ℝ` for `y > 0`. -/
theorem integrable_uhpPoissonKernel {y : ℝ} (hy : 0 < y) : Integrable (uhpPoissonKernel y) volume :=
  Real.integrable_poissonKernelRight hy
/-- Unit mass normalization `∫ x, uhpPoissonKernel y x = 1` for `y > 0`. -/
theorem integral_uhpPoissonKernel {y : ℝ} (hy : 0 < y) : ∫ x : ℝ, uhpPoissonKernel y x = 1 :=
  Real.integral_poissonKernelRight hy
/-- Away from the origin (`x ≠ 0`), `uhpPoissonKernel y x → 0` as `y → 0⁺`. -/
theorem tendsto_uhpPoissonKernel_nhdsGT_zero_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    Tendsto (fun y : ℝ ↦ uhpPoissonKernel y x) (𝓝[>] 0) (𝓝 0) := by
  have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
  have hc : ContinuousAt (fun y : ℝ ↦ (1 / Real.pi) * (y / (x ^ 2 + y ^ 2))) 0 := by
    fun_prop (disch := positivity)
  simpa only [uhpPoissonKernel_eq_div, zero_div, mul_zero] using
    hc.tendsto.mono_left nhdsWithin_le_nhds

/-- The upper half-plane conjugate Poisson kernel `Q_y(x) = (1 / π) * (x / (x² + y²))`. -/
noncomputable def conjPoissonKernel (y x : ℝ) : ℝ := (1 / Real.pi) * (x / (x ^ 2 + y ^ 2))
/-- Definitional formula for `conjPoissonKernel`. -/
theorem conjPoissonKernel_def (y x : ℝ) :
    conjPoissonKernel y x = (1 / Real.pi) * (x / (x ^ 2 + y ^ 2)) := rfl
/-- Odd symmetry of `conjPoissonKernel` in the horizontal variable. -/
@[simp] theorem conjPoissonKernel_neg (y x : ℝ) :
    conjPoissonKernel y (-x) = -conjPoissonKernel y x := by
  rw [conjPoissonKernel_def, conjPoissonKernel_def, neg_sq]; ring
/-- Uniform upper bound `|conjPoissonKernel y x| ≤ (2 * π * y)⁻¹` for `y > 0`. -/
theorem abs_conjPoissonKernel_le {y : ℝ} (hy : 0 < y) (x : ℝ) :
    |conjPoissonKernel y x| ≤ (2 * Real.pi * y)⁻¹ := by
  rw [conjPoissonKernel_def, abs_mul, abs_of_pos (one_div_pos.mpr Real.pi_pos), abs_div,
    abs_of_pos (by positivity : 0 < x ^ 2 + y ^ 2), one_div, inv_mul_eq_div,
    ← div_mul_eq_div_div_swap, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [Real.pi_pos, sq_abs x, sq_nonneg (|x| - y)]
/-- Continuity of `x ↦ conjPoissonKernel y x` for `y ≠ 0`. -/
theorem continuous_conjPoissonKernel {y : ℝ} (hy : y ≠ 0) : Continuous (conjPoissonKernel y) := by
  have hy2 : 0 < y ^ 2 := sq_pos_of_ne_zero hy
  exact continuous_const.mul
    (continuous_id.div ((continuous_pow 2).add continuous_const) fun _ ↦ by positivity)
/-- Away from `x = 0`, `conjPoissonKernel y x → (π * x)⁻¹` as `y → 0⁺`. -/
theorem tendsto_conjPoissonKernel_nhdsGT_zero_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    Tendsto (fun y : ℝ ↦ conjPoissonKernel y x) (𝓝[>] 0) (𝓝 (1 / (Real.pi * x))) := by
  have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
  have hc : ContinuousAt (fun y : ℝ ↦ (1 / Real.pi) * (x / (x ^ 2 + y ^ 2))) 0 := by
    fun_prop (disch := positivity)
  have hv : (1 / Real.pi) * (x / (x ^ 2 + (0 : ℝ) ^ 2)) = 1 / (Real.pi * x) := by
    field_simp [Real.pi_ne_zero, hx]; ring
  simpa only [conjPoissonKernel_def, hv] using hc.tendsto.mono_left nhdsWithin_le_nhds

private lemma eq_zero_of_sq_add_sq_eq_zero {x y : ℝ} (h : x ^ 2 + y ^ 2 = 0) : x = 0 ∧ y = 0 :=
  ⟨by nlinarith [sq_nonneg x, sq_nonneg y], by nlinarith [sq_nonneg x, sq_nonneg y]⟩
/-- Elementary Cauchy--Hilbert--Poisson identity:
`P_y(x) + i Q_y(x) = i / (π (x + i y))` whenever `x + i y ≠ 0`. -/
theorem uhpPoissonKernel_add_I_mul_conjPoissonKernel {x y : ℝ}
    (hxy : (x : ℂ) + (y : ℂ) * Complex.I ≠ 0) :
    (uhpPoissonKernel y x : ℂ) + Complex.I * (conjPoissonKernel y x : ℂ) =
      Complex.I / (Real.pi * ((x : ℂ) + (y : ℂ) * Complex.I)) := by
  have hdenC : ((x : ℂ) ^ 2 + (y : ℂ) ^ 2) ≠ 0 := by
    exact_mod_cast fun h ↦ hxy (by obtain ⟨rfl, rfl⟩ := eq_zero_of_sq_add_sq_eq_zero h; simp)
  rw [uhpPoissonKernel_eq_div, conjPoissonKernel_def]; push_cast
  field_simp [Real.pi_ne_zero, hxy, hdenC]; ring_nf; simp [Complex.I_sq]

private lemma cauchyKernel_analyticAt {z : ℂ} (hz : z ≠ 0) :
    AnalyticAt ℂ (fun w : ℂ ↦ Complex.I / (Real.pi * w)) z :=
  analyticAt_const.div (analyticAt_const.mul analyticAt_id)
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) hz)
private lemma cauchyKernel_eq_kernel {w : ℂ} (hw : w ≠ 0) :
    Complex.I / (Real.pi * w) =
      (uhpPoissonKernel w.im w.re : ℂ) + Complex.I * (conjPoissonKernel w.im w.re : ℂ) := by
  have hw' : (w.re : ℂ) + (w.im : ℂ) * Complex.I ≠ 0 := by rwa [Complex.re_add_im]
  simpa only [Complex.re_add_im] using (uhpPoissonKernel_add_I_mul_conjPoissonKernel hw').symm
/-- The upper half-plane Poisson kernel `z ↦ P_{Im z}(Re z)` is harmonic at every `z ≠ 0`. -/
theorem harmonicAt_uhpPoissonKernel {z : ℂ} (hz : z ≠ 0) :
    HarmonicAt (fun w : ℂ ↦ uhpPoissonKernel w.im w.re) z :=
  (harmonicAt_congr_nhds (Filter.eventually_of_mem (isOpen_ne.mem_nhds hz) fun _ hw ↦ by
    simpa using congr_arg Complex.re (cauchyKernel_eq_kernel hw))).mp
    (cauchyKernel_analyticAt hz).harmonicAt_re
/-- The conjugate Poisson kernel `z ↦ Q_{Im z}(Re z)` is harmonic at every `z ≠ 0`. -/
theorem harmonicAt_conjPoissonKernel {z : ℂ} (hz : z ≠ 0) :
    HarmonicAt (fun w : ℂ ↦ conjPoissonKernel w.im w.re) z :=
  (harmonicAt_congr_nhds (Filter.eventually_of_mem (isOpen_ne.mem_nhds hz) fun _ hw ↦ by
    simpa using congr_arg Complex.im (cauchyKernel_eq_kernel hw))).mp
    (cauchyKernel_analyticAt hz).harmonicAt_im
/-- The upper half-plane Poisson kernel is harmonic on `UpperHalfPlane.upperHalfPlaneSet`. -/
theorem harmonicOnNhd_uhpPoissonKernel :
    HarmonicOnNhd (fun w : ℂ ↦ uhpPoissonKernel w.im w.re) UpperHalfPlane.upperHalfPlaneSet :=
  fun _ hz ↦ harmonicAt_uhpPoissonKernel (ne_of_apply_ne Complex.im (ne_of_gt hz))
/-- The conjugate Poisson kernel is harmonic on `UpperHalfPlane.upperHalfPlaneSet`. -/
theorem harmonicOnNhd_conjPoissonKernel :
    HarmonicOnNhd (fun w : ℂ ↦ conjPoissonKernel w.im w.re) UpperHalfPlane.upperHalfPlaneSet :=
  fun _ hz ↦ harmonicAt_conjPoissonKernel (ne_of_apply_ne Complex.im (ne_of_gt hz))
end DiracKernels

section CauchyRiemannUniqueness
private lemma sum_sq_ne_zero_of_prod_ne_zero {x y : ℝ} (hxy : (x, y) ≠ (0, 0)) :
    x ^ 2 + y ^ 2 ≠ 0 :=
  fun h0 ↦ hxy (by obtain ⟨rfl, rfl⟩ := eq_zero_of_sq_add_sq_eq_zero h0; rfl)
private lemma hasDerivAt_const_div_sq_add {a b : ℝ} (hden : a ^ 2 + b ^ 2 ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ (1 / Real.pi) * (b / (t ^ 2 + b ^ 2)))
      (-(2 * a * b) / (Real.pi * (a ^ 2 + b ^ 2) ^ 2)) a :=
  (((hasDerivAt_const a b).div (by simpa using (hasDerivAt_pow 2 a).add_const (b ^ 2))
    hden).const_mul (1 / Real.pi)).congr_deriv (by field_simp [Real.pi_ne_zero, hden]; ring)
private lemma hasDerivAt_id_div_sq_add {a b : ℝ} (hden : a ^ 2 + b ^ 2 ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ (1 / Real.pi) * (t / (t ^ 2 + b ^ 2)))
      ((b ^ 2 - a ^ 2) / (Real.pi * (a ^ 2 + b ^ 2) ^ 2)) a :=
  (((hasDerivAt_id a).div (by simpa using (hasDerivAt_pow 2 a).add_const (b ^ 2))
    hden).const_mul (1 / Real.pi)).congr_deriv
    (by dsimp only [id]; field_simp [Real.pi_ne_zero, hden]; ring)

/-- Horizontal `HasDerivAt` of `t ↦ uhpPoissonKernel y t` away from `(0, 0)`. -/
theorem hasDerivAt_uhpPoissonKernel_x {x y : ℝ} (hxy : (x, y) ≠ (0, 0)) :
    HasDerivAt (fun t : ℝ ↦ uhpPoissonKernel y t)
      (-(2 * x * y) / (Real.pi * (x ^ 2 + y ^ 2) ^ 2)) x :=
  (hasDerivAt_const_div_sq_add (sum_sq_ne_zero_of_prod_ne_zero hxy)).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ uhpPoissonKernel_eq_div y t)
/-- Horizontal partial derivative `∂_x P_y(x) = -2xy / (π (x² + y²)²)` away from `(0, 0)`. -/
theorem deriv_uhpPoissonKernel_x {x y : ℝ} (hxy : (x, y) ≠ (0, 0)) :
    deriv (fun t : ℝ ↦ uhpPoissonKernel y t) x =
      -(2 * x * y) / (Real.pi * (x ^ 2 + y ^ 2) ^ 2) := (hasDerivAt_uhpPoissonKernel_x hxy).deriv
/-- Vertical `HasDerivAt` of `s ↦ uhpPoissonKernel s x` away from `(0, 0)`. -/
theorem hasDerivAt_uhpPoissonKernel_y {x y : ℝ} (hxy : (x, y) ≠ (0, 0)) :
    HasDerivAt (fun s : ℝ ↦ uhpPoissonKernel s x)
      ((x ^ 2 - y ^ 2) / (Real.pi * (x ^ 2 + y ^ 2) ^ 2)) y := by
  rw [add_comm (x ^ 2) (y ^ 2)]
  exact (hasDerivAt_id_div_sq_add (by rw [add_comm]; exact sum_sq_ne_zero_of_prod_ne_zero hxy)
    ).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
      dsimp only; rw [uhpPoissonKernel_eq_div, add_comm (x ^ 2) (s ^ 2)])
/-- Horizontal `HasDerivAt` of `t ↦ conjPoissonKernel y t` away from `(0, 0)`. -/
theorem hasDerivAt_conjPoissonKernel_x {x y : ℝ} (hxy : (x, y) ≠ (0, 0)) :
    HasDerivAt (fun t : ℝ ↦ conjPoissonKernel y t)
      ((y ^ 2 - x ^ 2) / (Real.pi * (x ^ 2 + y ^ 2) ^ 2)) x :=
  (hasDerivAt_id_div_sq_add (sum_sq_ne_zero_of_prod_ne_zero hxy)).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ conjPoissonKernel_def y t)
/-- Vertical `HasDerivAt` of `s ↦ conjPoissonKernel s x` away from `(0, 0)`. -/
theorem hasDerivAt_conjPoissonKernel_y {x y : ℝ} (hxy : (x, y) ≠ (0, 0)) :
    HasDerivAt (fun s : ℝ ↦ conjPoissonKernel s x)
      (-(2 * x * y) / (Real.pi * (x ^ 2 + y ^ 2) ^ 2)) y := by
  rw [add_comm (x ^ 2) (y ^ 2), mul_right_comm 2 x y]
  exact (hasDerivAt_const_div_sq_add (by rw [add_comm]; exact sum_sq_ne_zero_of_prod_ne_zero hxy)
    ).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
      dsimp only; rw [conjPoissonKernel_def, add_comm (x ^ 2) (s ^ 2)])
/-- Cauchy--Riemann equations relating `uhpPoissonKernel` and `conjPoissonKernel` on `ℝ² \ {0}`. -/
theorem cauchyRiemann_uhpPoissonKernel {x y : ℝ} (hxy : (x, y) ≠ (0, 0)) :
    deriv (fun t : ℝ ↦ uhpPoissonKernel y t) x = deriv (fun s : ℝ ↦ conjPoissonKernel s x) y ∧
      deriv (fun s : ℝ ↦ uhpPoissonKernel s x) y =
        -deriv (fun t : ℝ ↦ conjPoissonKernel y t) x := by
  rw [deriv_uhpPoissonKernel_x hxy, (hasDerivAt_conjPoissonKernel_y hxy).deriv,
    (hasDerivAt_uhpPoissonKernel_y hxy).deriv, (hasDerivAt_conjPoissonKernel_x hxy).deriv]
  exact ⟨rfl, by ring⟩

private lemma differentiableAt_conjPoissonKernel_prod {x y : ℝ} (hy : 0 < y) :
    DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ conjPoissonKernel p.2 p.1) (x, y) := by
  have hden : x ^ 2 + y ^ 2 ≠ 0 := by positivity
  rw [show (fun p : ℝ × ℝ ↦ conjPoissonKernel p.2 p.1) =
    fun p ↦ (1 / Real.pi) * (p.1 / (p.1 ^ 2 + p.2 ^ 2)) from funext fun _ ↦ rfl]
  fun_prop (disch := exact hden)
/-- Uniqueness of the harmonic conjugate on `{p : ℝ × ℝ | 0 < p.2}` up to a constant. -/
theorem eq_conjPoissonKernel_add_const {V : ℝ × ℝ → ℝ}
    (hV : DifferentiableOn ℝ V {p : ℝ × ℝ | 0 < p.2})
    (hCR₁ : ∀ x y : ℝ, 0 < y →
      deriv (fun t : ℝ ↦ uhpPoissonKernel y t) x = deriv (fun s : ℝ ↦ V (x, s)) y)
    (hCR₂ : ∀ x y : ℝ, 0 < y →
      deriv (fun s : ℝ ↦ uhpPoissonKernel s x) y = -deriv (fun t : ℝ ↦ V (t, y)) x) :
    ∃ C : ℝ, ∀ x y : ℝ, 0 < y → V (x, y) = conjPoissonKernel y x + C := by
  let U : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.2}
  let W : ℝ × ℝ → ℝ := fun p ↦ V p - conjPoissonKernel p.2 p.1
  have hU_open : IsOpen U := isOpen_lt continuous_const continuous_snd
  have hU_conv : Convex ℝ U := fun a ha b hb u v hu hv _ ↦ by
    change 0 < u * a.2 + v * b.2
    rcases eq_or_lt_of_le hu with rfl | h
    · simpa [show v = 1 by linarith] using show 0 < b.2 from hb
    · exact add_pos_of_pos_of_nonneg (mul_pos h ha) (mul_nonneg hv (le_of_lt hb))
  have hW_diff : DifferentiableOn ℝ W U :=
    hV.sub fun p hp ↦ (differentiableAt_conjPoissonKernel_prod (x := p.1) hp).differentiableWithinAt
  refine ⟨W (0, 1), fun x y hy ↦ ?_⟩
  have hc := hU_conv.is_const_of_fderivWithin_eq_zero hW_diff (fun ⟨x, y⟩ hy ↦ by
    have hVp := hV.differentiableAt (hU_open.mem_nhds hy)
    have hQp := differentiableAt_conjPoissonKernel_prod (x := x) hy
    have hCR := cauchyRiemann_uhpPoissonKernel (x := x) (y := y)
      (fun h ↦ by simp only [Prod.mk.injEq] at h; linarith [show 0 < y from hy, h.2])
    have hx_l : HasDerivAt (fun t : ℝ ↦ (t, y)) (1, 0) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
    have hy_l : HasDerivAt (fun s : ℝ ↦ (x, s)) (0, 1) y :=
      (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
    have hW10 : fderiv ℝ W (x, y) (1, 0) = 0 := by
      rw [fderiv_fun_sub hVp hQp, sub_apply, ← (hVp.hasFDerivAt.comp_hasDerivAt x hx_l).deriv,
        ← (hQp.hasFDerivAt.comp_hasDerivAt x hx_l).deriv]
      dsimp only [Function.comp_def]; linarith [hCR₂ x y hy, hCR.2]
    have hW01 : fderiv ℝ W (x, y) (0, 1) = 0 := by
      rw [fderiv_fun_sub hVp hQp, sub_apply, ← (hVp.hasFDerivAt.comp_hasDerivAt y hy_l).deriv,
        ← (hQp.hasFDerivAt.comp_hasDerivAt y hy_l).deriv]
      dsimp only [Function.comp_def]; linarith [hCR₁ x y hy, hCR.1]
    rw [fderivWithin_of_isOpen hU_open hy]
    refine ContinuousLinearMap.ext fun ⟨a, b⟩ ↦ ?_
    rw [show (a, b) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) from by ext <;> simp,
      map_add, map_smul, map_smul, hW10, hW01]; simp)
    (show (x, y) ∈ U from hy) (show ((0 : ℝ), (1 : ℝ)) ∈ U from by norm_num [U])
  change V (x, y) - conjPoissonKernel y x = W (0, 1) at hc; linarith
end CauchyRiemannUniqueness

section DiracApproximateIdentity
/-- Integrability of `t ↦ uhpPoissonKernel y (x - t) * u₀ t` for bounded measurable `u₀`. -/
theorem integrable_uhpPoissonKernel_mul_of_bdd {u₀ : ℝ → ℝ}
    (hu₀_meas : AEStronglyMeasurable u₀ volume) (hu₀_bdd : ∃ M : ℝ, ∀ t : ℝ, |u₀ t| ≤ M)
    {y : ℝ} (hy : 0 < y) (x : ℝ) :
    Integrable (fun t : ℝ ↦ uhpPoissonKernel y (x - t) * u₀ t) volume := by
  obtain ⟨M, hM⟩ := hu₀_bdd
  refine (((integrable_uhpPoissonKernel hy).comp_sub_left x).const_mul (max M 0)).mono'
    (((continuous_uhpPoissonKernel hy.ne').comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hu₀_meas)
    (ae_of_all volume fun t ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (uhpPoissonKernel_nonneg hy.le _),
    mul_comm (max M 0)]
  exact mul_le_mul_of_nonneg_left ((hM t).trans (le_max_left _ _)) (uhpPoissonKernel_nonneg hy.le _)

private lemma scale_uhpPoissonKernel_eq_one {y u : ℝ} (hy : 0 < y) :
    y * uhpPoissonKernel y (y * u) = uhpPoissonKernel 1 u := by
  rw [uhpPoissonKernel_eq_div, uhpPoissonKernel_eq_div]
  have hy0 := hy.ne'; have h1 : (y * u) ^ 2 + y ^ 2 ≠ 0 := by positivity
  have h2 : u ^ 2 + 1 ^ 2 ≠ 0 := by positivity
  field_simp [Real.pi_ne_zero, hy0, h1, h2]
/-- Dirac boundary limit: for bounded measurable `u₀ : ℝ → ℝ` continuous at `x`,
`∫ t, uhpPoissonKernel y (x - t) * u₀ t → u₀ x` as `y → 0⁺`. -/
theorem tendsto_uhpPoissonIntegral_nhdsGT_zero {u₀ : ℝ → ℝ}
    (hu₀_meas : AEStronglyMeasurable u₀ volume) (hu₀_bdd : ∃ M : ℝ, ∀ t : ℝ, |u₀ t| ≤ M)
    {x : ℝ} (hx : ContinuousAt u₀ x) :
    Tendsto (fun y : ℝ ↦ ∫ t : ℝ, uhpPoissonKernel y (x - t) * u₀ t) (𝓝[>] 0) (𝓝 (u₀ x)) := by
  obtain ⟨M, hM⟩ := hu₀_bdd
  have hlim : Tendsto (fun y : ℝ ↦ ∫ u : ℝ, uhpPoissonKernel 1 u * u₀ (x - y * u))
      (𝓝[>] 0) (𝓝 (∫ u : ℝ, uhpPoissonKernel 1 u * u₀ x)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := fun u : ℝ ↦ uhpPoissonKernel 1 u * max M 0) ?_ ?_
      ((integrable_uhpPoissonKernel zero_lt_one).mul_const (max M 0)) ?_
    · filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
      have hint_u := (((by simpa [sub_sub_cancel] using
        (integrable_uhpPoissonKernel_mul_of_bdd hu₀_meas ⟨M, hM⟩ hy x).comp_sub_left x :
          Integrable (fun s : ℝ ↦ uhpPoissonKernel y s * u₀ (x - s)) volume).comp_mul_left'
            hy.ne').const_mul y)
      rw [show (fun u : ℝ ↦ y * (uhpPoissonKernel y (y * u) * u₀ (x - y * u))) =
        fun u ↦ uhpPoissonKernel 1 u * u₀ (x - y * u) from
          funext fun u ↦ by rw [← scale_uhpPoissonKernel_eq_one hy]; ring] at hint_u
      exact hint_u.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with y _; filter_upwards with u
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (uhpPoissonKernel_nonneg zero_le_one u)]
      exact mul_le_mul_of_nonneg_left ((hM _).trans (le_max_left _ _))
        (uhpPoissonKernel_nonneg zero_le_one u)
    · filter_upwards with u
      have hc : ContinuousAt (fun y : ℝ ↦ x - y * u) 0 :=
        continuousAt_const.sub (continuousAt_id.mul continuousAt_const)
      exact Tendsto.const_mul (uhpPoissonKernel 1 u)
        (hx.tendsto.comp (by simpa using hc.tendsto.mono_left nhdsWithin_le_nhds))
  rw [integral_mul_const, integral_uhpPoissonKernel zero_lt_one, one_mul] at hlim
  refine hlim.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun y (hy : 0 < y) ↦ ?_)
  have h1 : (∫ t : ℝ, uhpPoissonKernel y (x - t) * u₀ t) =
      ∫ s : ℝ, uhpPoissonKernel y s * u₀ (x - s) := by simpa [sub_sub_cancel] using
    (integral_sub_left_eq_self (fun s : ℝ ↦ uhpPoissonKernel y (x - s) * u₀ s) volume x).symm
  have h2 := Measure.integral_comp_mul_left (fun s : ℝ ↦ uhpPoissonKernel y s * u₀ (x - s)) y
  rw [abs_inv, abs_of_pos hy, smul_eq_mul] at h2
  dsimp only
  rw [integral_congr_ae (g := fun u ↦ y * (uhpPoissonKernel y (y * u) * u₀ (x - y * u)))
      (ae_of_all volume fun u ↦ by dsimp only; rw [← scale_uhpPoissonKernel_eq_one hy]; ring),
    integral_const_mul, h2, ← mul_assoc, mul_inv_cancel₀ hy.ne', one_mul, h1]
end DiracApproximateIdentity

section GeneralBoundaryReconstruction
/-- Poisson integral `U(x, y) = ∫ t, P_y(x - t) u₀(t) dt` in the upper half-plane. -/
noncomputable def uhpPoissonIntegral (u₀ : ℝ → ℝ) (x y : ℝ) : ℝ :=
  ∫ t : ℝ, uhpPoissonKernel y (x - t) * u₀ t
/-- Definitional formula for `uhpPoissonIntegral`. -/
theorem uhpPoissonIntegral_def (u₀ : ℝ → ℝ) (x y : ℝ) :
    uhpPoissonIntegral u₀ x y = ∫ t : ℝ, uhpPoissonKernel y (x - t) * u₀ t := rfl
/-- Conjugate Poisson integral `V(x, y) = ∫ t, Q_y(x - t) u₀(t) dt` in the upper half-plane. -/
noncomputable def uhpConjPoissonIntegral (u₀ : ℝ → ℝ) (x y : ℝ) : ℝ :=
  ∫ t : ℝ, conjPoissonKernel y (x - t) * u₀ t
/-- Definitional formula for `uhpConjPoissonIntegral`. -/
theorem uhpConjPoissonIntegral_def (u₀ : ℝ → ℝ) (x y : ℝ) :
    uhpConjPoissonIntegral u₀ x y = ∫ t : ℝ, conjPoissonKernel y (x - t) * u₀ t := rfl
/-- Holomorphic reconstruction `F(z) = U(x, y) + i V(x, y)` (`z = x + i y`) from `u₀`. -/
noncomputable def uhpHolomorphicReconstruction (u₀ : ℝ → ℝ) (z : ℂ) : ℂ :=
  (uhpPoissonIntegral u₀ z.re z.im : ℂ) + Complex.I * (uhpConjPoissonIntegral u₀ z.re z.im : ℂ)
/-- Real part of `uhpHolomorphicReconstruction`. -/
@[simp] theorem uhpHolomorphicReconstruction_re (u₀ : ℝ → ℝ) (z : ℂ) :
    (uhpHolomorphicReconstruction u₀ z).re = uhpPoissonIntegral u₀ z.re z.im := by
  simp [uhpHolomorphicReconstruction]
/-- Imaginary part of `uhpHolomorphicReconstruction`. -/
@[simp] theorem uhpHolomorphicReconstruction_im (u₀ : ℝ → ℝ) (z : ℂ) :
    (uhpHolomorphicReconstruction u₀ z).im = uhpConjPoissonIntegral u₀ z.re z.im := by
  simp [uhpHolomorphicReconstruction]

/-- For `u₀ ∈ L¹(ℝ)` and `y > 0`, `t ↦ conjPoissonKernel y (x - t) * u₀ t` is integrable. -/
theorem integrable_conjPoissonKernel_mul {u₀ : ℝ → ℝ} (hu₀ : Integrable u₀ volume)
    {y : ℝ} (hy : 0 < y) (x : ℝ) :
    Integrable (fun t : ℝ ↦ conjPoissonKernel y (x - t) * u₀ t) volume :=
  (hu₀.norm.const_mul (2 * Real.pi * y)⁻¹).mono'
    (((continuous_conjPoissonKernel hy.ne').comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hu₀.aestronglyMeasurable)
    (ae_of_all volume fun t ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_conjPoissonKernel_le hy (x - t)) (abs_nonneg _))
/-- For `u₀ ∈ L¹(ℝ)` and `y > 0`, `t ↦ uhpPoissonKernel y (x - t) * u₀ t` is integrable. -/
theorem integrable_uhpPoissonKernel_mul_of_integrable {u₀ : ℝ → ℝ} (hu₀ : Integrable u₀ volume)
    {y : ℝ} (hy : 0 < y) (x : ℝ) :
    Integrable (fun t : ℝ ↦ uhpPoissonKernel y (x - t) * u₀ t) volume :=
  (hu₀.norm.const_mul (Real.pi * y)⁻¹).mono'
    (((continuous_uhpPoissonKernel hy.ne').comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hu₀.aestronglyMeasurable)
    (ae_of_all volume fun t ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (uhpPoissonKernel_nonneg hy.le (x - t))]
      exact mul_le_mul_of_nonneg_right (uhpPoissonKernel_le_inv_pi_mul hy (x - t)) (abs_nonneg _))

private lemma norm_sub_ofReal_ge_im {z : ℂ} (hz : 0 < z.im) (t : ℝ) : z.im ≤ ‖z - (t : ℂ)‖ :=
  calc z.im = |(z - (t : ℂ)).im| := by simp [abs_of_pos hz]
    _ ≤ ‖z - (t : ℂ)‖ := Complex.abs_im_le_norm _
private lemma continuous_inv_sub_ofReal {z : ℂ} (hz : 0 < z.im) :
    Continuous (fun t : ℝ ↦ (z - (t : ℂ))⁻¹) :=
  (continuous_const.sub Complex.continuous_ofReal).inv₀ fun _ ↦
    ne_of_apply_ne Complex.im (by simpa using hz.ne')
private lemma integrable_cauchyKernel_mul {u₀ : ℝ → ℝ} (hu₀ : Integrable u₀ volume)
    {z : ℂ} (hz : 0 < z.im) : Integrable (fun t : ℝ ↦ (u₀ t : ℂ) / (z - (t : ℂ))) volume := by
  refine (hu₀.norm.mul_const z.im⁻¹).mono' ?_ (ae_of_all volume fun t ↦ ?_)
  · simp only [div_eq_mul_inv]
    exact (Complex.ofRealCLM.continuous.comp_aestronglyMeasurable hu₀.aestronglyMeasurable).mul
      (continuous_inv_sub_ofReal hz).aestronglyMeasurable
  · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hz (norm_sub_ofReal_ge_im hz t)) (abs_nonneg _)
/-- Cauchy integral representation of `uhpHolomorphicReconstruction` on
`UpperHalfPlane.upperHalfPlaneSet`. -/
theorem uhpHolomorphicReconstruction_eq_integral {u₀ : ℝ → ℝ} (hu₀ : Integrable u₀ volume)
    {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    uhpHolomorphicReconstruction u₀ z =
      (Complex.I / Real.pi) * ∫ t : ℝ, (u₀ t : ℂ) / (z - (t : ℂ)) := by
  have hP := integrable_uhpPoissonKernel_mul_of_integrable hu₀ hz z.re
  have hQ := integrable_conjPoissonKernel_mul hu₀ hz z.re
  rw [uhpHolomorphicReconstruction, uhpPoissonIntegral_def, uhpConjPoissonIntegral_def,
    ← Complex.ofRealCLM_apply, ← Complex.ofRealCLM.integral_comp_comm hP,
    ← Complex.ofRealCLM_apply, ← Complex.ofRealCLM.integral_comp_comm hQ, ← integral_const_mul,
    ← integral_add (Complex.ofRealCLM.integrable_comp hP)
      ((Complex.ofRealCLM.integrable_comp hQ).const_mul Complex.I), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all volume fun t ↦ ?_)
  have hsub : ((z.re - t : ℝ) : ℂ) + (z.im : ℂ) * Complex.I = z - (t : ℂ) :=
    Complex.ext (by simp) (by simp)
  have hne : z - (t : ℂ) ≠ 0 := ne_of_apply_ne Complex.im (by simpa using ne_of_gt hz)
  have hid := uhpPoissonKernel_add_I_mul_conjPoissonKernel (hsub.symm ▸ hne)
  rw [hsub] at hid; simp only [Complex.ofRealCLM_apply, Complex.ofReal_mul]
  rw [← mul_assoc Complex.I, ← add_mul, hid]; field_simp [Real.pi_ne_zero, hne]

private lemma hasDerivAt_cauchyIntegral {u₀ : ℝ → ℝ} (hu₀ : Integrable u₀ volume)
    {z₀ : ℂ} (hz₀ : z₀ ∈ UpperHalfPlane.upperHalfPlaneSet) :
    HasDerivAt (fun z : ℂ ↦ ∫ t : ℝ, (u₀ t : ℂ) / (z - (t : ℂ)))
      (∫ t : ℝ, -(u₀ t : ℂ) / (z₀ - (t : ℂ)) ^ 2) z₀ := by
  let r : ℝ := z₀.im / 2
  have hr : 0 < r := half_pos hz₀
  have hball : ∀ z ∈ Metric.ball z₀ r, r < z.im := fun z hz ↦ by
    have him : |z.im - z₀.im| ≤ ‖z - z₀‖ := by simpa using Complex.abs_im_le_norm (z - z₀)
    rw [Metric.mem_ball, dist_eq_norm] at hz
    linarith [neg_abs_le (z.im - z₀.im), show z₀.im = 2 * r by dsimp [r]; ring]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := fun z t ↦ -(u₀ t : ℂ) /
      (z - (t : ℂ)) ^ 2) (Metric.ball_mem_nhds z₀ hr) ?_ (integrable_cauchyKernel_mul hu₀ hz₀) ?_
      ?_ (hu₀.norm.mul_const (r ^ 2)⁻¹) ?_).2
  · filter_upwards [Metric.ball_mem_nhds z₀ hr] with z hz; simp only [div_eq_mul_inv]
    exact (Complex.ofRealCLM.continuous.comp_aestronglyMeasurable hu₀.aestronglyMeasurable).mul
      (continuous_inv_sub_ofReal (hr.trans (hball z hz))).aestronglyMeasurable
  · simp only [div_eq_mul_inv]
    exact (Complex.ofRealCLM.continuous.comp_aestronglyMeasurable hu₀.aestronglyMeasurable).neg.mul
      (((continuous_const.sub Complex.continuous_ofReal).fun_pow 2).inv₀ fun _ ↦
        pow_ne_zero 2 (ne_of_apply_ne Complex.im (by simpa using hz₀.ne'))).aestronglyMeasurable
  · refine ae_of_all volume fun t z hz ↦ ?_
    have hn : r ≤ ‖z - (t : ℂ)‖ :=
      (hball z hz).le.trans (norm_sub_ofReal_ge_im (hr.trans (hball z hz)) t)
    rw [norm_div, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left
      (inv_anti₀ (sq_pos_of_pos hr) (pow_le_pow_left₀ hr.le hn 2)) (abs_nonneg _)
  · refine ae_of_all volume fun t z hz ↦ ?_
    have hne : z - (t : ℂ) ≠ 0 :=
      ne_of_apply_ne Complex.im (by simpa using (hr.trans (hball z hz)).ne')
    simpa [div_eq_mul_inv, mul_neg] using
      (((hasDerivAt_id z).sub_const (t : ℂ)).inv hne).const_mul (u₀ t : ℂ)

/-- For `u₀ ∈ L¹(ℝ)`, `uhpHolomorphicReconstruction u₀` is complex-differentiable on
`UpperHalfPlane.upperHalfPlaneSet`. -/
theorem differentiableOn_uhpHolomorphicReconstruction {u₀ : ℝ → ℝ} (hu₀ : Integrable u₀ volume) :
    DifferentiableOn ℂ (uhpHolomorphicReconstruction u₀) UpperHalfPlane.upperHalfPlaneSet :=
  fun _ hz ↦ (((hasDerivAt_cauchyIntegral hu₀ hz).const_mul
    (Complex.I / Real.pi)).congr_of_eventuallyEq (Filter.eventually_of_mem
      (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz) fun _ hw ↦
        uhpHolomorphicReconstruction_eq_integral hu₀ hw)).differentiableAt.differentiableWithinAt
/-- For `u₀ ∈ L¹(ℝ)`, `uhpHolomorphicReconstruction u₀` is analytic on
`UpperHalfPlane.upperHalfPlaneSet`. -/
theorem analyticOnNhd_uhpHolomorphicReconstruction {u₀ : ℝ → ℝ} (hu₀ : Integrable u₀ volume) :
    AnalyticOnNhd ℂ (uhpHolomorphicReconstruction u₀) UpperHalfPlane.upperHalfPlaneSet :=
  (differentiableOn_uhpHolomorphicReconstruction hu₀).analyticOnNhd
    UpperHalfPlane.isOpen_upperHalfPlaneSet
/-- For `u₀ ∈ L¹(ℝ)`, `z ↦ uhpPoissonIntegral u₀ z.re z.im` is harmonic on
`UpperHalfPlane.upperHalfPlaneSet`. -/
theorem harmonicOnNhd_uhpPoissonIntegral {u₀ : ℝ → ℝ} (hu₀ : Integrable u₀ volume) :
    HarmonicOnNhd (fun z : ℂ ↦ uhpPoissonIntegral u₀ z.re z.im)
      UpperHalfPlane.upperHalfPlaneSet := fun z hz ↦ by
  convert (analyticOnNhd_uhpHolomorphicReconstruction hu₀ z hz).harmonicAt_re using 2; simp
/-- For `u₀ ∈ L¹(ℝ)`, `z ↦ uhpConjPoissonIntegral u₀ z.re z.im` is harmonic on
`UpperHalfPlane.upperHalfPlaneSet`. -/
theorem harmonicOnNhd_uhpConjPoissonIntegral {u₀ : ℝ → ℝ} (hu₀ : Integrable u₀ volume) :
    HarmonicOnNhd (fun z : ℂ ↦ uhpConjPoissonIntegral u₀ z.re z.im)
      UpperHalfPlane.upperHalfPlaneSet := fun z hz ↦ by
  convert (analyticOnNhd_uhpHolomorphicReconstruction hu₀ z hz).harmonicAt_im using 2; simp

/-- Cauchy--Riemann equations between `uhpPoissonIntegral u₀` and `uhpConjPoissonIntegral u₀` on
the upper half-plane for `u₀ ∈ L¹(ℝ)`. -/
theorem cauchyRiemann_uhpPoissonIntegral {u₀ : ℝ → ℝ} (hu₀ : Integrable u₀ volume)
    {x y : ℝ} (hy : 0 < y) :
    deriv (fun t : ℝ ↦ uhpPoissonIntegral u₀ t y) x =
      deriv (fun s : ℝ ↦ uhpConjPoissonIntegral u₀ x s) y ∧
    deriv (fun s : ℝ ↦ uhpPoissonIntegral u₀ x s) y =
      -deriv (fun t : ℝ ↦ uhpConjPoissonIntegral u₀ t y) x := by
  let F := uhpHolomorphicReconstruction u₀
  let z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  have hF : DifferentiableAt ℂ F z :=
    (differentiableOn_uhpHolomorphicReconstruction hu₀).differentiableAt
      (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds (by simpa [z] using hy))
  have hx_l : HasDerivAt (fun t : ℝ ↦ (t : ℂ) + (y : ℂ) * Complex.I) 1 x := by
    simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x
      (hasDerivAt_id x)).add_const ((y : ℂ) * Complex.I)
  have hy_l : HasDerivAt (fun s : ℝ ↦ (x : ℂ) + (s : ℂ) * Complex.I) Complex.I y := by
    simpa using ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_id y)).mul_const
      Complex.I).const_add (x : ℂ)
  have hFx : HasDerivAt (fun t : ℝ ↦ F ((t : ℂ) + (y : ℂ) * Complex.I)) (deriv F z) x := by
    simpa only [Function.comp_def, mul_one] using hF.hasDerivAt.comp x hx_l
  have hFy : HasDerivAt (fun s : ℝ ↦ F ((x : ℂ) + (s : ℂ) * Complex.I))
      (deriv F z * Complex.I) y := by simpa only [Function.comp_def] using hF.hasDerivAt.comp y hy_l
  have hUx : HasDerivAt (fun t : ℝ ↦ uhpPoissonIntegral u₀ t y) (deriv F z).re x :=
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hFx).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp [F])
  have hVx : HasDerivAt (fun t : ℝ ↦ uhpConjPoissonIntegral u₀ t y) (deriv F z).im x :=
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hFx).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp [F])
  have hUy : HasDerivAt (fun s : ℝ ↦ uhpPoissonIntegral u₀ x s) (-(deriv F z).im) y :=
    ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt y hFy).congr_deriv (by simp)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp [F])
  have hVy : HasDerivAt (fun s : ℝ ↦ uhpConjPoissonIntegral u₀ x s) (deriv F z).re y :=
    ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt y hFy).congr_deriv (by simp)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp [F])
  rw [hUx.deriv, hVy.deriv, hUy.deriv, hVx.deriv]; exact ⟨rfl, rfl⟩

/-- Boundary convergence of `uhpPoissonIntegral u₀ x y` to `u₀ x` as `y → 0⁺` for bounded
measurable `u₀` continuous at `x`. -/
theorem tendsto_uhpPoissonIntegral {u₀ : ℝ → ℝ}
    (hu₀_meas : AEStronglyMeasurable u₀ volume) (hu₀_bdd : ∃ M : ℝ, ∀ t : ℝ, |u₀ t| ≤ M)
    {x : ℝ} (hx : ContinuousAt u₀ x) :
    Tendsto (fun y : ℝ ↦ uhpPoissonIntegral u₀ x y) (𝓝[>] 0) (𝓝 (u₀ x)) :=
  tendsto_uhpPoissonIntegral_nhdsGT_zero hu₀_meas hu₀_bdd hx

/-- Folded integral representation of `uhpConjPoissonIntegral u₀ x y` over `(0, ∞)` for compactly
supported `C¹` boundary data `u₀`. -/
theorem uhpConjPoissonIntegral_eq_folded_integral {u₀ : ℝ → ℝ} (hsupp : HasCompactSupport u₀)
    (hu₀ : ContDiff ℝ 1 u₀) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    uhpConjPoissonIntegral u₀ x y =
      Real.pi⁻¹ * ∫ t in Ioi (0 : ℝ), (t / (t ^ 2 + y ^ 2)) * (u₀ (x - t) - u₀ (x + t)) := by
  have hu₀_int : Integrable u₀ volume := hu₀.continuous.integrable_of_hasCompactSupport hsupp
  have hint_pos : Integrable (fun s : ℝ ↦ conjPoissonKernel y s * u₀ (x - s)) volume := by
    simpa [sub_sub_cancel] using (integrable_conjPoissonKernel_mul hu₀_int hy x).comp_sub_left x
  have hint_neg : IntegrableOn (fun t : ℝ ↦ -(conjPoissonKernel y t * u₀ (x + t))) (Ioi 0) := by
    simpa [sub_add_cancel_left, conjPoissonKernel_neg] using
      ((integrable_conjPoissonKernel_mul hu₀_int hy x).comp_add_left x).integrableOn
  have hsplit : (∫ s : ℝ, conjPoissonKernel y s * u₀ (x - s)) =
      (∫ s in Iic (0 : ℝ), conjPoissonKernel y s * u₀ (x - s)) +
        ∫ s in Ioi (0 : ℝ), conjPoissonKernel y s * u₀ (x - s) := by
    rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint_pos.integrableOn hint_pos.integrableOn, Iic_union_Ioi, Measure.restrict_univ]
  have hcomp := integral_comp_neg_Iic (0 : ℝ) (fun t : ℝ ↦ conjPoissonKernel y (-t) * u₀ (x + t))
  simp only [neg_zero, neg_neg] at hcomp
  have hneg : (∫ s in Iic (0 : ℝ), conjPoissonKernel y s * u₀ (x - s)) =
      ∫ t in Ioi (0 : ℝ), -(conjPoissonKernel y t * u₀ (x + t)) := by
    rw [setIntegral_congr_fun measurableSet_Iic (g := fun s ↦ conjPoissonKernel y s * u₀ (x + -s))
      (fun _ _ ↦ by rw [sub_eq_add_neg]), hcomp]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by rw [conjPoissonKernel_neg]; ring
  rw [uhpConjPoissonIntegral_def, show (∫ t : ℝ, conjPoissonKernel y (x - t) * u₀ t) =
      ∫ s : ℝ, conjPoissonKernel y s * u₀ (x - s) by simpa [sub_sub_cancel] using
        (integral_sub_left_eq_self (fun s ↦ conjPoissonKernel y (x - s) * u₀ s) volume x).symm,
    hsplit, hneg, ← integral_add hint_neg hint_pos.integrableOn, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by rw [conjPoissonKernel_def]; ring

private lemma integrableOn_folded_real_Ioi {u₀ : ℝ → ℝ} (hsupp : HasCompactSupport u₀)
    (hu₀ : ContDiff ℝ 1 u₀) (x : ℝ) :
    IntegrableOn (fun t : ℝ ↦ (u₀ (x - t) - u₀ (x + t)) / t) (Ioi (0 : ℝ)) := by
  obtain ⟨R, _, hR⟩ := hsupp.exists_pos_le_norm
  obtain ⟨L, hL⟩ := (hu₀.continuous_deriv le_rfl).bounded_above_of_compact_support hsupp.deriv
  have hcont : ContinuousOn (fun t : ℝ ↦ (u₀ (x - t) - u₀ (x + t)) / t) (Ioi 0) :=
    (((hu₀.continuous.comp (continuous_const.sub continuous_id)).sub
      (hu₀.continuous.comp (continuous_const.add continuous_id))).continuousOn).div
      continuousOn_id fun _ ht ↦ ne_of_gt ht
  have hdom : Integrable ((Ioc (0 : ℝ) (|x| + R)).indicator fun _ ↦ 2 * max L 0) :=
    (integrableOn_const (C := 2 * max L 0) (hs := measure_Ioc_lt_top.ne)).integrable_indicator
      measurableSet_Ioc
  refine hdom.integrableOn.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  by_cases htM : t ≤ |x| + R
  · rw [indicator_of_mem (mem_Ioc.mpr ⟨ht, htM⟩), Real.norm_eq_abs, abs_div, abs_of_pos ht]
    have hLip := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun z _ ↦ hu₀.differentiable one_ne_zero z) (fun z _ ↦ (hL z).trans (le_max_left L 0))
      convex_univ (mem_univ (x + t)) (mem_univ (x - t))
    rw [Real.norm_eq_abs, Real.norm_eq_abs, show x - t - (x + t) = -(2 * t) by ring, abs_neg,
      abs_of_pos (show 0 < 2 * t by positivity)] at hLip
    exact (div_le_iff₀ ht).mpr (by linarith)
  · push Not at htM
    have h1 : R ≤ ‖x - t‖ := by
      rw [Real.norm_eq_abs]; linarith [abs_sub_abs_le_abs_sub t x, abs_sub_comm t x, abs_of_pos ht]
    have h2 : R ≤ ‖x + t‖ := by
      rw [Real.norm_eq_abs, show x + t = t - (-x) by ring]
      linarith [abs_sub_abs_le_abs_sub t (-x), abs_neg x, abs_of_pos ht]
    rw [indicator_of_notMem (fun h ↦ htM.not_ge (mem_Ioc.mp h).2), hR _ h1, hR _ h2, sub_self,
      zero_div, norm_zero]
/-- Real boundary convergence: for compactly supported `C¹` boundary data `u₀ : ℝ → ℝ`,
`uhpConjPoissonIntegral u₀ x y` converges as `y → 0⁺` to `(hilbertTransformPV u₀ x).re`. -/
theorem tendsto_uhpConjPoissonIntegral_hilbertTransformPV_re {u₀ : ℝ → ℝ}
    (hsupp : HasCompactSupport u₀) (hu₀ : ContDiff ℝ 1 u₀) (x : ℝ) :
    Tendsto (fun y : ℝ ↦ uhpConjPoissonIntegral u₀ x y) (𝓝[>] 0)
      (𝓝 ((Complex.hilbertTransformPV (fun t ↦ (u₀ t : ℂ)) x).re)) := by
  let g : ℝ → ℝ := fun t ↦ (u₀ (x - t) - u₀ (x + t)) / t
  have hg_int := integrableOn_folded_real_Ioi hsupp hu₀ x
  have hPV : (Complex.hilbertTransformPV (fun t ↦ (u₀ t : ℂ)) x).re =
      Real.pi⁻¹ * ∫ t in Ioi (0 : ℝ), g t := by
    rw [Complex.hilbertTransformPV_eq_folded_integral (u := fun t ↦ (u₀ t : ℂ))
      (hsupp.comp_left Complex.ofReal_zero) (Complex.ofRealCLM.contDiff.comp hu₀) x,
      setIntegral_congr_fun measurableSet_Ioi (g := fun t ↦ Complex.ofRealCLM (g t))
        fun _ _ ↦ by simp [g], Complex.ofRealCLM.integral_comp_comm hg_int,
      Complex.ofRealCLM_apply, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hlim : Tendsto
      (fun y : ℝ ↦ ∫ t in Ioi (0 : ℝ), (t / (t ^ 2 + y ^ 2)) * (u₀ (x - t) - u₀ (x + t)))
      (𝓝[>] 0) (𝓝 (∫ t in Ioi (0 : ℝ), g t)) := by
    refine tendsto_integral_filter_of_dominated_convergence (bound := fun t ↦ ‖g t‖) ?_ ?_
      hg_int.norm ?_
    · filter_upwards [self_mem_nhdsWithin] with y _
      exact ((continuousOn_id.div (continuousOn_id.pow 2 |>.add continuousOn_const)
        fun t (ht : 0 < t) ↦ (add_pos_of_pos_of_nonneg (sq_pos_of_pos ht) (sq_nonneg y)).ne').mul
          ((hu₀.continuous.comp (continuous_const.sub continuous_id)).sub
            (hu₀.continuous.comp (continuous_const.add continuous_id))).continuousOn)
        |>.aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [self_mem_nhdsWithin] with y _
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      have hfac : (t / (t ^ 2 + y ^ 2)) * (u₀ (x - t) - u₀ (x + t)) =
          (t ^ 2 / (t ^ 2 + y ^ 2)) * g t := by simp only [g]; field_simp [ht.ne']
      have hq : |t ^ 2 / (t ^ 2 + y ^ 2)| ≤ 1 := by
        rw [abs_of_nonneg (by positivity)]
        exact div_le_one_of_le₀ (le_add_of_nonneg_right (sq_nonneg y)) (by positivity)
      rw [hfac, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) hq
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      have hc : ContinuousAt
          (fun y : ℝ ↦ (t / (t ^ 2 + y ^ 2)) * (u₀ (x - t) - u₀ (x + t))) 0 :=
        (continuousAt_const.div (continuousAt_const.add (continuousAt_id.pow 2))
          (by simpa using (sq_pos_of_pos ht).ne')).mul continuousAt_const
      have hv : (t / (t ^ 2 + (0 : ℝ) ^ 2)) * (u₀ (x - t) - u₀ (x + t)) = g t := by
        simp only [g, sq, mul_zero, add_zero]; field_simp [ht.ne']
      simpa only [hv] using hc.tendsto.mono_left nhdsWithin_le_nhds
  rw [hPV]
  exact (hlim.const_mul Real.pi⁻¹).congr' (Filter.eventually_of_mem self_mem_nhdsWithin
    fun _ hy ↦ (uhpConjPoissonIntegral_eq_folded_integral hsupp hu₀ x hy).symm)
/-- Complex boundary convergence: for compactly supported `C¹` real data `u₀ : ℝ → ℝ`,
`uhpConjPoissonIntegral u₀ x y → Complex.hilbertTransformPV (fun t ↦ (u₀ t : ℂ)) x` as `y → 0⁺`. -/
theorem tendsto_uhpConjPoissonIntegral_hilbertTransformPV {u₀ : ℝ → ℝ}
    (hsupp : HasCompactSupport u₀) (hu₀ : ContDiff ℝ 1 u₀) (x : ℝ) :
    Tendsto (fun y : ℝ ↦ (uhpConjPoissonIntegral u₀ x y : ℂ)) (𝓝[>] 0)
      (𝓝 (Complex.hilbertTransformPV (fun t ↦ (u₀ t : ℂ)) x)) := by
  have him := Complex.hilbertTransformPV_real_im_eq_zero hsupp hu₀ x
  have hC := Complex.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_uhpConjPoissonIntegral_hilbertTransformPV_re hsupp hu₀ x)
  rwa [show ((Complex.hilbertTransformPV (fun t : ℝ ↦ (u₀ t : ℂ)) x).re : ℂ) =
      Complex.hilbertTransformPV (fun t : ℝ ↦ (u₀ t : ℂ)) x from Complex.ext rfl (by simp [him])]
    at hC
end GeneralBoundaryReconstruction

end Papers.arxiv_2608_17924
