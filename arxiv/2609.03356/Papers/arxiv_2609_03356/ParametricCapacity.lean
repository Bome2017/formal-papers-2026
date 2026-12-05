module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Akrout, Robert W. Heath,
   "Finite-SNR Closed Form for the Square Marčenko-Pastur MIMO Capacity", arXiv:2609.03356 (v1),
   https://arxiv.org/abs/2609.03356v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Clausen
public import PaperLib.Analysis.SpecialFunctions.ComplexDilogarithm
public import PaperLib.Analysis.SpecialFunctions.LogSine
public import Papers.arxiv_2609_03356.ParametricSNR

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Closed-Form Parametric Full-CSIT Capacity at $\beta = 1$

This module formalizes Subsection IV-B of `arXiv:2609.03356v1`: the Clausen
function $\mathrm{Cl}_2(x) = \sum_{n \ge 1} \frac{\sin(nx)}{n^2} =
\mathrm{Im}\,\mathrm{Li}_2(e^{ix})$, its derivative and the Lobachevsky integral
$\int_0^\phi \log(\sin t)\,dt = -\phi\log 2 - \frac{1}{2}\mathrm{Cl}_2(2\phi)$, the antiderivative
$G(\theta)$ of $\log(\sin\theta)\cos^2\theta$, the closed-form parametric full-CSIT capacity
$\mathsf{C}(\theta_0)$ (Proposition 2), exact equality with both the truncated and positive-part
square Marčenko–Pastur waterfilling capacity integrals, and the combined Propositions 1 and 2
uniqueness and evaluation theorem for any target $\mathsf{SNR} > 0$.

## Main declarations

* `Papers.arxiv_2609_03356.clausen2`, `Papers.arxiv_2609_03356.hasSum_clausen2`,
  `Papers.arxiv_2609_03356.clausen2_eq_tsum`,
  `Papers.arxiv_2609_03356.clausen2_eq_multipleClausen`,
  `Papers.arxiv_2609_03356.hasDerivAt_clausen2`,
  `Papers.arxiv_2609_03356.integral_log_sin_zero_to`: Clausen function $\mathrm{Cl}_2(x)$,
  Fourier series, bridge to `Real.multipleClausen [2]`, derivative $-\log(2\sin(x/2))$ on
  $(0, 2\pi)$, and Lobachevsky integral evaluation.
* `Papers.arxiv_2609_03356.integralI3`, `Papers.arxiv_2609_03356.antiderivG`,
  `Papers.arxiv_2609_03356.hasDerivAt_antiderivG`,
  `Papers.arxiv_2609_03356.antiderivG_pi_div_two`,
  `Papers.arxiv_2609_03356.integralI3_eq_sub_antiderivG`: integral $\mathcal{I}_3(\theta_0) =
  \int_{\theta_0}^{\pi/2} \log(\sin\theta)\cos^2\theta\,d\theta$ and its closed-form antiderivative
  $G(\theta)$.
* `Papers.arxiv_2609_03356.parametricCapacity`,
  `Papers.arxiv_2609_03356.parametricCapacity_eq_eight_div_pi`,
  `Papers.arxiv_2609_03356.mpWaterfillCapacityIntegral_one_eq_parametricCapacity`,
  `Papers.arxiv_2609_03356.mpWaterfillCapacityPosPart_one_eq_parametricCapacity`,
  `Papers.arxiv_2609_03356.existsUnique_angle_waterLevel_capacity_of_snr`: closed-form
  parametric full-CSIT capacity $\mathsf{C}(\theta_0)$ (Proposition 2), exact equality with the
  square Marčenko–Pastur waterfilling capacity integrals, and combined Propositions 1 and 2
  uniqueness and evaluation at any $\mathsf{SNR} > 0$.

## Source correspondence

* `main_arxiv.tex` (`arXiv:2609.03356v1`):
  - Section IV-B, Equations `\label{eq:Cangular}`, and Proposition 2 (`\label{prop:cap}`, Equation
    `\label{eq:cap-final}`): `clausen2`, `hasSum_clausen2`, `clausen2_eq_multipleClausen`,
    `hasDerivAt_clausen2`, `integral_log_sin_zero_to`, `integralI3`, `antiderivG`,
    `hasDerivAt_antiderivG`, `antiderivG_pi_div_two`, `integralI3_eq_sub_antiderivG`,
    `parametricCapacity`, `parametricCapacity_eq_eight_div_pi`,
    `mpWaterfillCapacityIntegral_one_eq_parametricCapacity`,
    `mpWaterfillCapacityPosPart_one_eq_parametricCapacity`,
    `existsUnique_angle_waterLevel_capacity_of_snr`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Real Set
open scoped Topology

namespace Papers.arxiv_2609_03356

/-! ### Clausen Function $\mathrm{Cl}_2(x)$ and the Lobachevsky Integral -/

section ClausenAndLobachevsky

/-- The Clausen function of order $2$, defined as the imaginary part of the principal complex
dilogarithm on the unit circle: $\mathrm{Cl}_2(x) = \mathrm{Im}\,\mathrm{Li}_2(e^{ix})$. -/
noncomputable def clausen2 (x : ℝ) : ℝ :=
  (TauCeti.Polylog.polylog 2 (Complex.exp (Complex.I * (x : ℂ)))).im

/-- Definitional unfolding of `clausen2`. -/
theorem clausen2_def (x : ℝ) :
    clausen2 x = (TauCeti.Polylog.polylog 2 (Complex.exp (Complex.I * (x : ℂ)))).im := by
  rfl

/-- Fourier sine series expansion of the Clausen function:
$\mathrm{Cl}_2(x) = \sum_{n=0}^\infty \frac{\sin((n + 1)x)}{(n + 1)^2}$. -/
theorem hasSum_clausen2 (x : ℝ) :
    HasSum (fun n : ℕ ↦ Real.sin ((n + 1 : ℝ) * x) / ((n + 1 : ℝ) ^ 2)) (clausen2 x) := by
  have hz : ‖Complex.exp (Complex.I * (x : ℂ))‖ ≤ 1 := by
    rw [Complex.norm_exp_I_mul_ofReal]
  have hsum := Complex.imCLM.hasSum (TauCeti.Polylog.hasSum_polylog_two hz)
  refine hsum.congr_fun fun n ↦ ?_
  have hexp : Complex.exp (Complex.I * (x : ℂ)) ^ (n + 1) =
      Complex.exp ((((n + 1 : ℝ) * x : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [Complex.imCLM_apply, hexp,
    show ((n + 1 : ℂ) ^ 2) = (((n + 1 : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; rfl,
    Complex.div_ofReal_im, Complex.exp_ofReal_mul_I_im]

/-- `tsum` representation of `clausen2`:
$\mathrm{Cl}_2(x) = \sum_{n=0}^\infty \frac{\sin((n + 1)x)}{(n + 1)^2}$. -/
theorem clausen2_eq_tsum (x : ℝ) :
    clausen2 x = ∑' n : ℕ, Real.sin ((n + 1 : ℝ) * x) / ((n + 1 : ℝ) ^ 2) :=
  (hasSum_clausen2 x).tsum_eq.symm

/-- Exact agreement between `clausen2` and `Real.multipleClausen [2]`. -/
theorem clausen2_eq_multipleClausen (x : ℝ) :
    clausen2 x = Real.multipleClausen [2] x := by
  rw [clausen2_eq_tsum, Real.multipleClausen_singleton (by decide : 2 ≤ 2) x,
    ite_eq_left (by decide : Even 2)]

/-- At $x = 0$, $\mathrm{Cl}_2(0) = 0$. -/
@[simp, grind =]
theorem clausen2_zero : clausen2 0 = 0 := by
  rw [clausen2_eq_multipleClausen, Real.multipleClausen_zero]
  simp

/-- At $x = \pi$, $\mathrm{Cl}_2(\pi) = 0$. -/
@[simp, grind =]
theorem clausen2_pi : clausen2 π = 0 := by
  rw [clausen2_def, mul_comm Complex.I (π : ℂ), Complex.exp_pi_mul_I,
    TauCeti.Polylog.polylog_two_neg_one]
  have hcast : -(Real.pi ^ 2 / 12 : ℂ) = ((-(Real.pi ^ 2 / 12) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcast, Complex.ofReal_im]

/-- Odd reflection symmetry $\mathrm{Cl}_2(-x) = -\mathrm{Cl}_2(x)$. -/
theorem clausen2_neg (x : ℝ) : clausen2 (-x) = -clausen2 x := by
  rw [clausen2_eq_multipleClausen, clausen2_eq_multipleClausen,
    Real.multipleClausen_neg [2] x]
  simp

/-- $2\pi$-periodicity $\mathrm{Cl}_2(x + 2\pi) = \mathrm{Cl}_2(x)$. -/
@[simp]
theorem clausen2_add_two_pi (x : ℝ) : clausen2 (x + 2 * π) = clausen2 x := by
  rw [clausen2_eq_multipleClausen, clausen2_eq_multipleClausen,
    Real.multipleClausen_add_two_pi]

/-- At $x = \pi / 2$, $\mathrm{Cl}_2(\pi / 2)$ equals Catalan's constant
$\sum_{n=0}^\infty \frac{(-1)^n}{(2n + 1)^2}$. -/
theorem clausen2_pi_div_two :
    clausen2 (π / 2) = ∑' n : ℕ, (-1 : ℝ) ^ n / ((2 * n + 1 : ℝ) ^ 2) := by
  rw [clausen2_def, mul_comm Complex.I ((π / 2 : ℝ) : ℂ),
    show ((π / 2 : ℝ) : ℂ) * Complex.I = (π / 2 : ℂ) * Complex.I by push_cast; rfl,
    Complex.exp_pi_div_two_mul_I, TauCeti.Polylog.polylog_two_I_im]

/-- `clausen2` is continuous on all of $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_clausen2 : Continuous clausen2 := by
  have hmap : Continuous fun x : ℝ ↦ Complex.exp (Complex.I * (x : ℂ)) := by fun_prop
  have hmem : ∀ x : ℝ, Complex.exp (Complex.I * (x : ℂ)) ∈ Metric.closedBall (0 : ℂ) 1 := by
    intro x
    simp [Metric.mem_closedBall, dist_zero_right, Complex.norm_exp_I_mul_ofReal]
  exact Complex.continuous_im.comp
    (TauCeti.Polylog.continuousOn_polylog_two_closedBall.comp_continuous hmap hmem)

private lemma one_sub_exp_I_mul_mem_slitPlane {x : ℝ} (hx0 : 0 < x) (hx2 : x < 2 * π) :
    1 - Complex.exp (Complex.I * (x : ℂ)) ∈ Complex.slitPlane := by
  have hsin : 0 < Real.sin (x / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hre : (1 - Complex.exp (Complex.I * (x : ℂ))).re = 2 * Real.sin (x / 2) ^ 2 := by
    rw [mul_comm Complex.I (x : ℂ), Complex.sub_re, Complex.one_re,
      Complex.exp_ofReal_mul_I_re]
    have hcos := Real.cos_two_mul' (x / 2)
    rw [show 2 * (x / 2) = x by ring] at hcos
    linarith [Real.sin_sq_add_cos_sq (x / 2)]
  rw [Complex.mem_slitPlane_iff]
  exact Or.inl (by rw [hre]; positivity)

private lemma norm_one_sub_exp_I_mul {x : ℝ} (hx0 : 0 < x) (hx2 : x < 2 * π) :
    ‖1 - Complex.exp (Complex.I * (x : ℂ))‖ = 2 * Real.sin (x / 2) := by
  have hsin : 0 < Real.sin (x / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hnsq : Complex.normSq (1 - Complex.exp (Complex.I * (x : ℂ))) =
      (2 * Real.sin (x / 2)) ^ 2 := by
    rw [mul_comm Complex.I (x : ℂ), Complex.normSq_apply, Complex.sub_re, Complex.one_re,
      Complex.exp_ofReal_mul_I_re, Complex.sub_im, Complex.one_im,
      Complex.exp_ofReal_mul_I_im]
    have hcos := Real.cos_two_mul' (x / 2)
    rw [show 2 * (x / 2) = x by ring] at hcos
    have hsc1 := Real.sin_sq_add_cos_sq x
    have hsc2 := Real.sin_sq_add_cos_sq (x / 2)
    nlinarith
  rw [Complex.norm_def, hnsq, Real.sqrt_sq (by positivity)]

/-- Derivative of the Clausen function on $(0, 2\pi)$:
$\mathrm{Cl}_2'(x) = -\log(2\sin(x / 2))$. -/
theorem hasDerivAt_clausen2 {x : ℝ} (hx0 : 0 < x) (hx2 : x < 2 * π) :
    HasDerivAt clausen2 (-Real.log (2 * Real.sin (x / 2))) x := by
  set z : ℂ := Complex.exp (Complex.I * (x : ℂ))
  have hz0 : z ≠ 0 := Complex.exp_ne_zero _
  have hslit : 1 - z ∈ Complex.slitPlane := one_sub_exp_I_mul_mem_slitPlane hx0 hx2
  have hd_poly : HasDerivAt (TauCeti.Polylog.polylog 2) (-Complex.log (1 - z) / z) z :=
    TauCeti.Polylog.hasDerivAt_polylog_two hslit hz0
  have hd_exp : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ)))
      (Complex.I * z) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ Complex.I * (t : ℂ)) Complex.I x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul Complex.I
    exact ((Complex.hasDerivAt_exp (Complex.I * (x : ℂ))).scomp x h1).congr_deriv
      (by rw [smul_eq_mul, mul_comm])
  have hd_comp : HasDerivAt
      (fun t : ℝ ↦ TauCeti.Polylog.polylog 2 (Complex.exp (Complex.I * (t : ℂ))))
      (-Complex.I * Complex.log (1 - z)) x := by
    refine (hd_poly.scomp x hd_exp).congr_deriv ?_
    rw [smul_eq_mul]
    field_simp [hz0]
  have hd_im := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hd_comp
  refine hd_im.congr_deriv ?_
  simp only [Complex.imCLM_apply]
  rw [neg_mul, Complex.neg_im, Complex.I_mul_im, Complex.log_re,
    norm_one_sub_exp_I_mul hx0 hx2]

/-- Derivative of $-\theta\log 2 - \frac{1}{2}\mathrm{Cl}_2(2\theta)$ on $(0, \pi)$ equals
$\log(\sin\theta)$. -/
theorem hasDerivAt_neg_mul_log_two_sub_half_clausen2 {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ < π) :
    HasDerivAt (fun t : ℝ ↦ -t * Real.log 2 - (1 / 2) * clausen2 (2 * t))
      (Real.log (Real.sin θ)) θ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -t * Real.log 2) (-Real.log 2) θ := by
    simpa using (hasDerivAt_id θ).neg.mul_const (Real.log 2)
  have hmul : HasDerivAt (fun t : ℝ ↦ (2 : ℝ) * t) 2 θ := by
    simpa using (hasDerivAt_id θ).const_mul (2 : ℝ)
  have hcl : HasDerivAt (fun t : ℝ ↦ clausen2 (2 * t))
      (-2 * Real.log (2 * Real.sin θ)) θ := by
    have hd := (hasDerivAt_clausen2 (by linarith : 0 < 2 * θ)
      (by linarith : 2 * θ < 2 * π)).comp θ hmul
    rw [mul_div_cancel_left₀ θ two_ne_zero] at hd
    exact hd.congr_deriv (by ring)
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
  refine (h1.sub (hcl.const_mul (1 / 2 : ℝ))).congr_deriv ?_
  rw [Real.log_mul two_ne_zero hsin.ne']
  ring

/-- Classical Lobachevsky–Clausen integral identity: for every $\phi \in [0, \pi]$,
$\int_0^\phi \log(\sin t)\,dt = -\phi\log 2 - \frac{1}{2}\mathrm{Cl}_2(2\phi)$. -/
theorem integral_log_sin_zero_to {φ : ℝ} (hφ0 : 0 ≤ φ) (hφpi : φ ≤ π) :
    ∫ t in (0 : ℝ)..φ, Real.log (Real.sin t) = -φ * Real.log 2 - (1 / 2) * clausen2 (2 * φ) := by
  let F : ℝ → ℝ := fun t ↦ -t * Real.log 2 - (1 / 2) * clausen2 (2 * t)
  have hF0 : F 0 = 0 := by simp [F]
  have hcont : ContinuousOn F (Icc 0 φ) := by
    dsimp [F]
    fun_prop
  have hderiv : ∀ t ∈ Ioo 0 φ, HasDerivAt F (Real.log (Real.sin t)) t := fun t ht ↦
    hasDerivAt_neg_mul_log_two_sub_half_clausen2 ht.1 (ht.2.trans_le hφpi)
  have hint : IntervalIntegrable (fun t : ℝ ↦ Real.log (Real.sin t)) volume 0 φ := by
    have hls := (Real.intervalIntegrable_pow_mul_log_abs_two_mul_sin_half_pow 1 0 0 (2 * φ))
    simp only [pow_zero, pow_one, one_mul] at hls
    have hcomp := hls.comp_mul_left (c := 2)
    rw [zero_div, mul_div_cancel_left₀ φ two_ne_zero] at hcomp
    have hsub := hcomp.sub (intervalIntegrable_const (c := Real.log 2))
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hφ0] at hsub ⊢
    refine hsub.congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
    dsimp only
    have hsin : 0 < Real.sin t :=
      Real.sin_pos_of_pos_of_lt_pi ht.1 (ht.2.trans_le hφpi)
    rw [mul_div_cancel_left₀ t two_ne_zero, abs_of_pos (by positivity),
      Real.log_mul two_ne_zero hsin.ne', add_sub_cancel_left]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hφ0 hcont hderiv hint, hF0, sub_zero]

end ClausenAndLobachevsky

/-! ### Section IV-B: Antiderivative $G(\theta)$ and Closed-Form Capacity (Proposition 2) -/

section ParametricCapacity

/-- The auxiliary logarithmic-trigonometric integral
$\mathcal{I}_3(\theta_0) = \int_{\theta_0}^{\pi/2} \log(\sin\theta)\cos^2\theta\,d\theta$. -/
noncomputable def integralI3 (θ₀ : ℝ) : ℝ :=
  ∫ θ in θ₀..(π / 2), Real.log (Real.sin θ) * Real.cos θ ^ 2

/-- Definitional unfolding of `integralI3`. -/
theorem integralI3_def (θ₀ : ℝ) :
    integralI3 θ₀ = ∫ θ in θ₀..(π / 2), Real.log (Real.sin θ) * Real.cos θ ^ 2 := by
  rfl

/-- The closed-form antiderivative $G(\theta)$ of $\log(\sin\theta)\cos^2\theta$:
$G(\theta) = -\frac{\theta}{2}\log 2 - \frac{1}{4}\mathrm{Cl}_2(2\theta)
  + \frac{\sin(2\theta)}{4}\log(\sin\theta) - \frac{\theta}{4} - \frac{\sin(2\theta)}{8}$. -/
noncomputable def antiderivG (θ : ℝ) : ℝ :=
  -(θ / 2) * Real.log 2 - (1 / 4) * clausen2 (2 * θ) +
    (Real.sin (2 * θ) / 4) * Real.log (Real.sin θ) - θ / 4 - Real.sin (2 * θ) / 8

/-- Definitional unfolding of `antiderivG`. -/
theorem antiderivG_def (θ : ℝ) :
    antiderivG θ =
      -(θ / 2) * Real.log 2 - (1 / 4) * clausen2 (2 * θ) +
        (Real.sin (2 * θ) / 4) * Real.log (Real.sin θ) - θ / 4 - Real.sin (2 * θ) / 8 := by
  rfl

/-- Special value $G(\pi / 2) = -\frac{\pi}{8}(2\log 2 + 1)$. -/
theorem antiderivG_pi_div_two :
    antiderivG (π / 2) = -(π / 8) * (2 * Real.log 2 + 1) := by
  rw [antiderivG_def, show (2 : ℝ) * (π / 2) = π by ring, clausen2_pi, Real.sin_pi]
  ring

/-- For $\theta \in (0, \pi)$, the derivative of $G(\theta)$ is $\log(\sin\theta)\cos^2\theta$. -/
theorem hasDerivAt_antiderivG {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ < π) :
    HasDerivAt antiderivG (Real.log (Real.sin θ) * Real.cos θ ^ 2) θ := by
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
  have h1 : HasDerivAt (fun t : ℝ ↦ -(t / 2) * Real.log 2 - (1 / 4) * clausen2 (2 * t))
      ((1 / 2) * Real.log (Real.sin θ)) θ := by
    have hrew : (fun t : ℝ ↦ -(t / 2) * Real.log 2 - (1 / 4) * clausen2 (2 * t)) =
        fun t : ℝ ↦ (1 / 2) * (-t * Real.log 2 - (1 / 2) * clausen2 (2 * t)) := by
      ext t; ring
    rw [hrew]
    exact (hasDerivAt_neg_mul_log_two_sub_half_clausen2 hθ0 hθpi).const_mul (1 / 2)
  have hmul2 : HasDerivAt (fun t : ℝ ↦ (2 : ℝ) * t) 2 θ := by
    simpa using (hasDerivAt_id θ).const_mul (2 : ℝ)
  have hsin2 : HasDerivAt (fun t : ℝ ↦ Real.sin (2 * t) / 4)
      ((1 / 2) * Real.cos (2 * θ)) θ := by
    refine (((Real.hasDerivAt_sin (2 * θ)).comp θ hmul2).div_const 4).congr_deriv ?_
    ring
  have hlog_sin : HasDerivAt (fun t : ℝ ↦ Real.log (Real.sin t))
      (Real.cos θ / Real.sin θ) θ :=
    (Real.hasDerivAt_sin θ).log hsin_pos.ne'
  have h2 : HasDerivAt (fun t : ℝ ↦ (Real.sin (2 * t) / 4) * Real.log (Real.sin t))
      ((1 / 2) * Real.cos (2 * θ) * Real.log (Real.sin θ) +
        (Real.sin (2 * θ) / 4) * (Real.cos θ / Real.sin θ)) θ :=
    hsin2.mul hlog_sin
  have h3 : HasDerivAt (fun t : ℝ ↦ t / 4) (1 / 4) θ := by
    simpa using (hasDerivAt_id θ).div_const 4
  have h4 : HasDerivAt (fun t : ℝ ↦ Real.sin (2 * t) / 8)
      ((1 / 4) * Real.cos (2 * θ)) θ := by
    refine (((Real.hasDerivAt_sin (2 * θ)).comp θ hmul2).div_const 8).congr_deriv ?_
    ring
  have hcomb : HasDerivAt antiderivG
      ((1 / 2) * Real.log (Real.sin θ) +
        ((1 / 2) * Real.cos (2 * θ) * Real.log (Real.sin θ) +
          (Real.sin (2 * θ) / 4) * (Real.cos θ / Real.sin θ)) -
        1 / 4 - (1 / 4) * Real.cos (2 * θ)) θ := by
    unfold antiderivG
    exact ((h1.add h2).sub h3).sub h4
  refine hcomb.congr_deriv ?_
  rw [Real.sin_two_mul, Real.cos_two_mul]
  field_simp [hsin_pos.ne']
  ring

/-- Fundamental Theorem of Calculus evaluation of $\mathcal{I}_3(\theta_0)$ for
$\theta_0 \in (0, \pi / 2]$:
$\mathcal{I}_3(\theta_0) = G(\pi / 2) - G(\theta_0)$. -/
theorem integralI3_eq_sub_antiderivG {θ₀ : ℝ} (hθ0 : 0 < θ₀) (hθ2 : θ₀ ≤ π / 2) :
    integralI3 θ₀ = antiderivG (π / 2) - antiderivG θ₀ := by
  rw [integralI3_def]
  have hderiv : ∀ θ ∈ uIcc θ₀ (π / 2),
      HasDerivAt antiderivG (Real.log (Real.sin θ) * Real.cos θ ^ 2) θ := fun θ hθ ↦ by
    rw [uIcc_of_le hθ2] at hθ
    exact hasDerivAt_antiderivG (hθ0.trans_le hθ.1) (by linarith [hθ.2, Real.pi_pos])
  have hint : IntervalIntegrable (fun θ ↦ Real.log (Real.sin θ) * Real.cos θ ^ 2)
      volume θ₀ (π / 2) := by
    refine (ContinuousOn.mul (ContinuousOn.log Real.continuous_sin.continuousOn fun θ hθ ↦ ?_)
      (Real.continuous_cos.pow 2).continuousOn).intervalIntegrable
    rw [uIcc_of_le hθ2] at hθ
    exact (Real.sin_pos_of_pos_of_lt_pi (hθ0.trans_le hθ.1)
      (by linarith [hθ.2, Real.pi_pos])).ne'
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

/-- The closed-form parametric full-CSIT capacity (in nats per receive antenna) of the square
($\beta = 1$) Marčenko–Pastur MIMO channel at reference cutoff angle $\theta_0$:
$\mathsf{C}(\theta_0) = -(2\log 2 + 1) + \frac{4\theta_0}{\pi}\log 2
  + \frac{2}{\pi}\mathrm{Cl}_2(2\theta_0) + \frac{2\theta_0}{\pi}
  + \frac{\sin(2\theta_0)}{\pi} - (2 - \frac{4\theta_0}{\pi})\log(\sin\theta_0)$. -/
noncomputable def parametricCapacity (θ₀ : ℝ) : ℝ :=
  -(2 * Real.log 2 + 1) + (4 * θ₀ / π) * Real.log 2 + (2 / π) * clausen2 (2 * θ₀) +
    2 * θ₀ / π + Real.sin (2 * θ₀) / π - (2 - 4 * θ₀ / π) * Real.log (Real.sin θ₀)

/-- Definitional unfolding of `parametricCapacity`. -/
theorem parametricCapacity_def (θ₀ : ℝ) :
    parametricCapacity θ₀ =
      -(2 * Real.log 2 + 1) + (4 * θ₀ / π) * Real.log 2 + (2 / π) * clausen2 (2 * θ₀) +
        2 * θ₀ / π + Real.sin (2 * θ₀) / π - (2 - 4 * θ₀ / π) * Real.log (Real.sin θ₀) := by
  rfl

/-- At $\theta_0 = \pi / 2$, $\mathsf{C}(\pi / 2) = 0$. -/
@[simp, grind =]
theorem parametricCapacity_pi_div_two : parametricCapacity (π / 2) = 0 := by
  rw [parametricCapacity_def, show (2 : ℝ) * (π / 2) = π by ring, clausen2_pi, Real.sin_pi,
    Real.sin_pi_div_two, Real.log_one]
  field_simp [Real.pi_ne_zero]
  ring

/-- Algebraic bridge between
$\frac{8}{\pi}[\mathcal{I}_3(\theta_0) - J_0(\theta_0)\log\sin\theta_0]$ and the closed form
`parametricCapacity θ₀` for $\theta_0 \in (0, \pi / 2]$. -/
theorem parametricCapacity_eq_eight_div_pi {θ₀ : ℝ} (hθ0 : 0 < θ₀) (hθ2 : θ₀ ≤ π / 2) :
    (8 / π) * (integralI3 θ₀ - integralJ0 θ₀ * Real.log (Real.sin θ₀)) =
      parametricCapacity θ₀ := by
  rw [integralI3_eq_sub_antiderivG hθ0 hθ2, antiderivG_pi_div_two, antiderivG_def,
    integralJ0_def, parametricCapacity_def]
  field_simp [Real.pi_ne_zero]
  ring

/-- Angular representation of the capacity integral: for $\theta_0 \in (0, \pi / 2]$,
$\frac{4}{\pi}\int_{\theta_0}^{\pi/2} \log(\frac{\sin^2\theta}{\sin^2\theta_0})\cos^2\theta\,d\theta
  = \frac{8}{\pi}[\mathcal{I}_3(\theta_0) - J_0(\theta_0)\log(\sin\theta_0)]$. -/
theorem four_div_pi_mul_integral_log_sin_sq_div {θ₀ : ℝ} (hθ0 : 0 < θ₀) (hθ2 : θ₀ ≤ π / 2) :
    (4 / π) * (∫ θ in θ₀..(π / 2),
      Real.log (Real.sin θ ^ 2 / Real.sin θ₀ ^ 2) * Real.cos θ ^ 2) =
      (8 / π) * (integralI3 θ₀ - integralJ0 θ₀ * Real.log (Real.sin θ₀)) := by
  have hsin0 : 0 < Real.sin θ₀ :=
    Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
  have hcongr : ∫ θ in θ₀..(π / 2),
      Real.log (Real.sin θ ^ 2 / Real.sin θ₀ ^ 2) * Real.cos θ ^ 2 =
      ∫ θ in θ₀..(π / 2),
        2 * (Real.log (Real.sin θ) * Real.cos θ ^ 2) -
          (2 * Real.log (Real.sin θ₀)) * Real.cos θ ^ 2 := by
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [uIcc_of_le hθ2] at hθ
    have hsin : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi (hθ0.trans_le hθ.1) (by linarith [hθ.2, Real.pi_pos])
    rw [Real.log_div (pow_ne_zero 2 hsin.ne') (pow_ne_zero 2 hsin0.ne'),
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hint1 : IntervalIntegrable (fun θ ↦ Real.log (Real.sin θ) * Real.cos θ ^ 2)
      volume θ₀ (π / 2) := by
    refine (ContinuousOn.mul (ContinuousOn.log Real.continuous_sin.continuousOn fun θ hθ ↦ ?_)
      (Real.continuous_cos.pow 2).continuousOn).intervalIntegrable
    rw [uIcc_of_le hθ2] at hθ
    exact (Real.sin_pos_of_pos_of_lt_pi (hθ0.trans_le hθ.1)
      (by linarith [hθ.2, Real.pi_pos])).ne'
  have hint2 : IntervalIntegrable (fun θ ↦ Real.cos θ ^ 2) volume θ₀ (π / 2) :=
    (Real.continuous_cos.pow 2).intervalIntegrable _ _
  rw [hcongr, intervalIntegral.integral_sub (hint1.const_mul 2)
    (hint2.const_mul (2 * Real.log (Real.sin θ₀))),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    ← integralI3_def, integral_cos_sq_eq_integralJ0]
  ring

/-- Proposition 2 (Parametric capacity): for every $\theta_0 \in (0, \pi / 2]$ and
$\mathsf{SNR} \ne 0$, with water level $\nu = \kappa(\theta_0) / \mathsf{SNR}$ (in particular at
the operating point $\mathsf{SNR} = \mathsf{SNR}(\theta_0)$ satisfying the waterfilling power
constraint), the truncated square Marčenko–Pastur full-CSIT capacity integral equals the closed
form `parametricCapacity θ₀`. -/
theorem mpWaterfillCapacityIntegral_one_eq_parametricCapacity {θ₀ snr : ℝ} (hθ0 : 0 < θ₀)
    (hθ2 : θ₀ ≤ π / 2) (hsnr : snr ≠ 0) :
    mpWaterfillCapacityIntegral 1 snr (kappaOfAngle θ₀ / snr) = parametricCapacity θ₀ := by
  have hsin0 : 0 < Real.sin θ₀ :=
    Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
  have hcut : waterfillCutoff 1 snr (kappaOfAngle θ₀ / snr) = lambdaOfAngle θ₀ :=
    waterfillCutoff_one_eq_lambdaOfAngle hsnr hsin0.ne'
  have hprod : (kappaOfAngle θ₀ / snr) * snr / 1 = kappaOfAngle θ₀ := by
    rw [div_one, div_mul_cancel₀ _ hsnr]
  rw [mpWaterfillCapacityIntegral_def, one_mul, mpLowerEdge_one, mpUpperEdge_one, hcut, hprod,
    max_eq_right (lambdaOfAngle_nonneg θ₀)]
  have h4 : (4 : ℝ) = lambdaOfAngle (π / 2) := lambdaOfAngle_pi_div_two.symm
  rw [h4]
  have hderiv : ∀ θ ∈ uIcc θ₀ (π / 2),
      HasDerivAt lambdaOfAngle (8 * Real.sin θ * Real.cos θ) θ :=
    fun θ _ ↦ hasDerivAt_lambdaOfAngle θ
  have hcont_deriv : ContinuousOn (fun θ ↦ 8 * Real.sin θ * Real.cos θ) (uIcc θ₀ (π / 2)) := by
    fun_prop
  have hpos_img : ∀ l ∈ lambdaOfAngle '' uIcc θ₀ (π / 2), 0 < l := by
    rintro _ ⟨θ, hθ, rfl⟩
    rw [uIcc_of_le hθ2] at hθ
    exact lambdaOfAngle_pos (hθ0.trans_le hθ.1) (by linarith [hθ.2, Real.pi_pos])
  have hcont_f : ContinuousOn (fun l : ℝ ↦ Real.log (kappaOfAngle θ₀ * l) * mpDensity 1 l)
      (lambdaOfAngle '' uIcc θ₀ (π / 2)) := by
    have hκ : 0 < kappaOfAngle θ₀ := kappaOfAngle_pos hθ0 (by linarith [Real.pi_pos])
    refine ContinuousOn.mul
      (ContinuousOn.log (continuousOn_const.mul continuousOn_id) fun l hl ↦
        (mul_pos hκ (hpos_img l hl)).ne') ?_
    rw [funext mpDensity_one_eq_mpSquareDensity, funext mpSquareDensity_def]
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun l hl ↦ ?_
    have hlp := hpos_img l hl
    positivity
  rw [← intervalIntegral.integral_comp_mul_deriv' hderiv hcont_deriv hcont_f]
  dsimp only [Function.comp_apply]
  have hcongr : ∫ θ in θ₀..(π / 2),
      (Real.log (kappaOfAngle θ₀ * lambdaOfAngle θ) * mpDensity 1 (lambdaOfAngle θ)) *
        (8 * Real.sin θ * Real.cos θ) =
      ∫ θ in θ₀..(π / 2),
        (4 / π) * (Real.log (Real.sin θ ^ 2 / Real.sin θ₀ ^ 2) * Real.cos θ ^ 2) := by
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [uIcc_of_le hθ2] at hθ
    rw [mpDensity_one_eq_mpSquareDensity, mul_assoc,
      mpSquareDensity_lambdaOfAngle_mul_deriv (hθ0.trans_le hθ.1) hθ.2,
      kappaOfAngle_def, lambdaOfAngle_def,
      show 1 / (4 * Real.sin θ₀ ^ 2) * (4 * Real.sin θ ^ 2) =
        Real.sin θ ^ 2 / Real.sin θ₀ ^ 2 by field_simp [hsin0.ne']]
    ring
  rw [hcongr, intervalIntegral.integral_const_mul,
    four_div_pi_mul_integral_log_sin_sq_div hθ0 hθ2,
    parametricCapacity_eq_eight_div_pi hθ0 hθ2]

/-- Positive-part integral version of Proposition 2: for $\theta_0 \in (0, \pi / 2)$, at the
operating SNR $\mathsf{SNR} = \mathsf{SNR}(\theta_0)$ and water level
$\nu = \kappa(\theta_0) / \mathsf{SNR}(\theta_0)$, the positive-part waterfilling capacity
functional over $[0, 4]$ equals `parametricCapacity θ₀`. -/
theorem mpWaterfillCapacityPosPart_one_eq_parametricCapacity {θ₀ : ℝ} (hθ0 : 0 < θ₀)
    (hθ2 : θ₀ < π / 2) :
    mpWaterfillCapacityPosPart 1 (parametricSNR θ₀)
      (kappaOfAngle θ₀ / parametricSNR θ₀) = parametricCapacity θ₀ := by
  set snr := parametricSNR θ₀
  set ν := kappaOfAngle θ₀ / snr
  have hsnr : 0 < snr := parametricSNR_pos hθ0 hθ2
  have hκ : 0 < kappaOfAngle θ₀ := kappaOfAngle_pos hθ0 (by linarith [Real.pi_pos])
  have hν : 0 < ν := div_pos hκ hsnr
  have hsin : Real.sin θ₀ ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])).ne'
  have hcut_eq : waterfillCutoff 1 snr ν = lambdaOfAngle θ₀ :=
    waterfillCutoff_one_eq_lambdaOfAngle hsnr.ne' hsin
  have hcut_le : waterfillCutoff 1 snr ν ≤ mpUpperEdge 1 := by
    rw [hcut_eq, mpUpperEdge_one]
    exact lambdaOfAngle_le_four θ₀
  rw [mpWaterfillCapacityPosPart_eq_integral zero_lt_one hsnr hν hcut_le]
  exact mpWaterfillCapacityIntegral_one_eq_parametricCapacity hθ0 hθ2.le hsnr.ne'

/-- Combined Propositions 1 and 2 (uniqueness and evaluation): for every target operating
$\mathsf{SNR} > 0$, there exists a unique pair $(\theta_0, \nu) \in (0, \pi / 2) \times (0, \infty)$
such that $\mathsf{SNR}(\theta_0) = \mathsf{SNR}$, the square-channel waterfilling power
constraint holds at $(\mathsf{SNR}, \nu)$, and both the truncated and positive-part full-CSIT
capacity integrals equal the closed form $\mathsf{C}(\theta_0)$. -/
theorem existsUnique_angle_waterLevel_capacity_of_snr {snr : ℝ} (hsnr : 0 < snr) :
    ∃! p : ℝ × ℝ, p.1 ∈ Ioo 0 (π / 2) ∧ 0 < p.2 ∧
      parametricSNR p.1 = snr ∧
      mpPowerConstraintIntegral 1 snr p.2 = 1 ∧
      mpWaterfillCapacityIntegral 1 snr p.2 = parametricCapacity p.1 ∧
      mpWaterfillCapacityPosPart 1 snr p.2 = parametricCapacity p.1 := by
  obtain ⟨θ₀, ⟨hθ₀_mem, hθ₀_snr⟩, hθ₀_uniq⟩ := existsUnique_angle_of_snr hsnr
  refine ⟨(θ₀, kappaOfAngle θ₀ / snr), ⟨hθ₀_mem, ?_, hθ₀_snr, ?_, ?_, ?_⟩, ?_⟩
  · exact div_pos (kappaOfAngle_pos hθ₀_mem.1 (by linarith [hθ₀_mem.2, Real.pi_pos])) hsnr
  · rw [← hθ₀_snr]
    exact mpPowerConstraintIntegral_one_parametricSNR hθ₀_mem.1 hθ₀_mem.2
  · exact mpWaterfillCapacityIntegral_one_eq_parametricCapacity hθ₀_mem.1 hθ₀_mem.2.le hsnr.ne'
  · rw [← hθ₀_snr]
    exact mpWaterfillCapacityPosPart_one_eq_parametricCapacity hθ₀_mem.1 hθ₀_mem.2
  · rintro ⟨θ', ν'⟩ ⟨hθ'_mem, hν'_pos, hθ'_snr, hconstr', _, _⟩
    have hθ'_eq : θ' = θ₀ := hθ₀_uniq θ' ⟨hθ'_mem, hθ'_snr⟩
    have hν'_eq : ν' = kappaOfAngle θ₀ / snr :=
      (waterLevel_eq_kappaOfAngle_div_of_constraint hsnr hν'_pos hconstr' hθ₀_mem hθ₀_snr).1
    exact Prod.ext hθ'_eq hν'_eq

end ParametricCapacity

end Papers.arxiv_2609_03356
