module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Duraisamy, "Fully Discrete Active
   Flux Method based on Transported Acoustic Increments for the Compressible Euler Equations",
   arXiv:2605.12915, https://arxiv.org/abs/2605.12915. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_12915.VonNeumannGain

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# High-Order von Neumann Taylor Consistency and Sharpness Barriers

This module formalizes the high-order Taylor consistency bounds and sharpness barriers for the
vertical-edge Active Flux acoustic stencil and convected Euler updates in Section 6 (`main.tex`
L1927–2066) of Duraisamy (`arXiv:2605.12915v1`):

1. **Fourth-order real dispersion and third-order imaginary velocity-pressure consistency**:
   `abs_sinc_sub_quadratic_le`, `vnPressureReal_sub_cos_isBigO` ($O(h^4)$),
   `vnVelImagU_sub_linear_isBigO` ($O(h^3)$), `vnVelImagV_sub_linear_isBigO` ($O(h^3)$), and
   `vnVelImag_sub_sin_isBigO` ($O(h^3)$).
2. **Third-order complex pressure gain & clean error consistency, plus tangential sharpness**:
   `scalarAcousticPressureGain_sub_exp_isBigO`,
   `scalarAcousticPressureError_isBigO_nhdsWithin_nonneg`,
   `scalarAcousticPressureError_normalized_isBigO`, and the tangential cubic sharpness barrier
   `not_isLittleO_scalarAcousticPressureGain_tangential` proving the error is not $o(h^3)$ whenever
   $\nu \neq 0$ and $4\nu^2 \neq 1$.
3. **Discrete convected Euler separation ($O(h^3)$ RB-TAI vs. $\Theta(h^2)$ additive RB)**:
   `fullRbtai_discrete_sub_exactConvectedPhase_isBigO` ($O(h^3)$),
   `fullRb_discrete_sub_exactConvectedPhase_isBigO_sq` ($O(h^2)$), and
   `not_isLittleO_fullRb_discrete_sub_exactConvectedPhase` ($\neg o(h^2)$ when
   $u_0 k_x + v_0 k_y \neq 0$ and $\nu \neq 0$).

## Main declarations

* `Papers.arxiv_2605_12915.vnPressureReal_sub_cos_isBigO`
* `Papers.arxiv_2605_12915.vnVelImag_sub_sin_isBigO`
* `Papers.arxiv_2605_12915.scalarAcousticPressureGain_sub_exp_isBigO`,
  `Papers.arxiv_2605_12915.scalarAcousticPressureError_isBigO_nhdsWithin_nonneg`,
  `Papers.arxiv_2605_12915.scalarAcousticPressureError_normalized_isBigO`,
  `Papers.arxiv_2605_12915.not_isLittleO_scalarAcousticPressureGain_tangential`
* `Papers.arxiv_2605_12915.fullRbtai_discrete_sub_exactConvectedPhase_isBigO`,
  `Papers.arxiv_2605_12915.fullRb_discrete_sub_exactConvectedPhase_isBigO_sq`,
  `Papers.arxiv_2605_12915.not_isLittleO_fullRb_discrete_sub_exactConvectedPhase`

## Source correspondence

* `main.tex` (`arXiv:2605.12915v1`):
  - Section 6 (L1936–2066):
    clean acoustic pressure error scaling, $O(h^3)$ accuracy
    of RB-TAI across all wave angles and Mach numbers, and $\Theta(h^2)$ splitting barrier of
    additive RB under nonzero background advection.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_12915

open Asymptotics Filter Set Topology

private lemma isBigO_pow_le_nhds_zero {m n : ℕ} (hmn : n ≤ m) :
    (fun h : ℝ ↦ h ^ m) =O[𝓝 (0 : ℝ)] fun h ↦ h ^ n := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with h hh
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
  rw [norm_pow, norm_pow, Real.norm_eq_abs, one_mul]
  exact pow_le_pow_of_le_one (abs_nonneg h) hh.le hmn

private lemma cos_le_one_sub_sq_add_pow_four (x : ℝ) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  wlog hx : 0 ≤ x generalizing x
  · have h := this (-x) (neg_nonneg.mpr (le_of_not_ge hx))
    rw [Real.cos_neg] at h
    linarith [h]
  let f : ℝ → ℝ := fun t ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t
  have hderiv : ∀ t : ℝ, HasDerivAt f (Real.sin t - (t - t ^ 3 / 6)) t := fun t ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 : ℝ) - t ^ 2 / 2 + t ^ 4 / 24)
        (0 - (2 * t) / 2 + (4 * t ^ 3) / 24) t := by
      have hp2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) ((2 * t) / 2) t := by
        simpa using (hasDerivAt_pow 2 t).div_const (2 : ℝ)
      have hp4 : HasDerivAt (fun t : ℝ ↦ t ^ 4 / 24) ((4 * t ^ 3) / 24) t := by
        simpa using (hasDerivAt_pow 4 t).div_const (24 : ℝ)
      exact ((hasDerivAt_const t (1 : ℝ)).sub hp2).add hp4
    convert h1.sub (Real.hasDerivAt_cos t) using 1
    ring
  have hmono : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Ici, mem_Ioi] at ht
    rw [(hderiv t).deriv]
    linarith [Real.sin_ge_sub_cube ht.le]
  have h0x : f 0 ≤ f x := hmono (Set.mem_Ici.mpr le_rfl) hx hx
  dsimp only [f] at h0x
  norm_num [Real.cos_zero] at h0x
  linarith

private lemma abs_cos_sub_quadratic_le (x : ℝ) :
    |Real.cos x - (1 - x ^ 2 / 2)| ≤ x ^ 4 / 24 := by
  have hlo : 0 ≤ Real.cos x - (1 - x ^ 2 / 2) := sub_nonneg.mpr Real.one_sub_sq_div_two_le_cos
  rw [abs_of_nonneg hlo]
  linarith [cos_le_one_sub_sq_add_pow_four x]

private lemma sin_le_sub_cube_add_pow_five {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  let f : ℝ → ℝ := fun t ↦ t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t
  have hderiv : ∀ t : ℝ, HasDerivAt f (1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t) t := fun t ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ t - t ^ 3 / 6 + t ^ 5 / 120)
        (1 - (3 * t ^ 2) / 6 + (5 * t ^ 4) / 120) t := by
      have hp3 : HasDerivAt (fun t : ℝ ↦ t ^ 3 / 6) ((3 * t ^ 2) / 6) t := by
        simpa using (hasDerivAt_pow 3 t).div_const (6 : ℝ)
      have hp5 : HasDerivAt (fun t : ℝ ↦ t ^ 5 / 120) ((5 * t ^ 4) / 120) t := by
        simpa using (hasDerivAt_pow 5 t).div_const (120 : ℝ)
      exact ((hasDerivAt_id t).sub hp3).add hp5
    convert h1.sub (Real.hasDerivAt_sin t) using 1
    ring
  have hmono : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt) fun t _ ↦ ?_
    rw [(hderiv t).deriv]
    linarith [cos_le_one_sub_sq_add_pow_four t]
  have h0x : f 0 ≤ f x := hmono (Set.mem_Ici.mpr le_rfl) hx hx
  dsimp only [f] at h0x
  norm_num [Real.sin_zero] at h0x
  linarith

private lemma abs_sin_sub_cubic_le (x : ℝ) :
    |Real.sin x - (x - x ^ 3 / 6)| ≤ |x| ^ 5 / 120 := by
  wlog hx : 0 ≤ x generalizing x
  · have h := this (-x) (neg_nonneg.mpr (le_of_not_ge hx))
    rw [Real.sin_neg, abs_neg] at h
    have hrew : -Real.sin x - (-x - (-x) ^ 3 / 6) = -(Real.sin x - (x - x ^ 3 / 6)) := by ring
    rwa [hrew, abs_neg] at h
  have hlo : 0 ≤ Real.sin x - (x - x ^ 3 / 6) := sub_nonneg.mpr (Real.sin_ge_sub_cube hx)
  rw [abs_of_nonneg hlo, abs_of_nonneg hx]
  linarith [sin_le_sub_cube_add_pow_five hx]

/-- Global fourth-order quadratic Taylor bound for `Real.sinc`:
$|\mathrm{sinc}(x) - (1 - x^2 / 6)| \le x^4 / 120$ for all $x \in \mathbb{R}$. -/
theorem abs_sinc_sub_quadratic_le (x : ℝ) :
    |Real.sinc x - (1 - x ^ 2 / 6)| ≤ x ^ 4 / 120 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Real.sinc_zero]
  · have hrew : Real.sinc x - (1 - x ^ 2 / 6) = (Real.sin x - (x - x ^ 3 / 6)) / x := by
      rw [Real.sinc_of_ne_zero hx]; field_simp [hx]
    rw [hrew, abs_div]
    have hx_pos : 0 < |x| := abs_pos.mpr hx
    calc |Real.sin x - (x - x ^ 3 / 6)| / |x|
        ≤ (|x| ^ 5 / 120) / |x| := div_le_div_of_nonneg_right (abs_sin_sub_cubic_le x) hx_pos.le
      _ = |x| ^ 4 / 120 := by field_simp [hx_pos.ne']
      _ = x ^ 4 / 120 := by rw [show |x| ^ 4 = (|x| ^ 2) ^ 2 by ring, sq_abs]; ring

private lemma isBigO_cos_sub_quadratic (a : ℝ) :
    (fun h : ℝ ↦ Real.cos (a * h) - (1 - (a * h) ^ 2 / 2)) =O[𝓝 0] fun h ↦ h ^ 4 := by
  refine IsBigO.of_bound (a ^ 4 / 24) (Eventually.of_forall fun h ↦ ?_)
  rw [Real.norm_eq_abs, norm_pow, Real.norm_eq_abs]
  calc |Real.cos (a * h) - (1 - (a * h) ^ 2 / 2)|
      ≤ (a * h) ^ 4 / 24 := abs_cos_sub_quadratic_le (a * h)
    _ = (a ^ 4 / 24) * |h| ^ 4 := by
        rw [show |h| ^ 4 = (|h| ^ 2) ^ 2 by ring, sq_abs]; ring

private lemma isBigO_cos_sub_one (a : ℝ) :
    (fun h : ℝ ↦ Real.cos (a * h) - 1) =O[𝓝 0] fun h ↦ h ^ 2 := by
  have h1 : (fun h : ℝ ↦ (a * h) ^ 2 / 2) =O[𝓝 0] fun h ↦ h ^ 2 := by
    refine IsBigO.of_bound (a ^ 2 / 2) (Eventually.of_forall fun h ↦ ?_)
    rw [Real.norm_eq_abs, norm_pow, Real.norm_eq_abs, sq_abs,
      abs_of_nonneg (by positivity : 0 ≤ (a * h) ^ 2 / 2)]
    exact le_of_eq (by ring)
  have h42 : (fun h : ℝ ↦ h ^ 4) =O[𝓝 0] fun h ↦ h ^ 2 :=
    isBigO_pow_le_nhds_zero (by norm_num)
  have htot := ((isBigO_cos_sub_quadratic a).trans h42).sub h1
  refine htot.congr' (Eventually.of_forall fun h ↦ by ring) (Eventually.of_forall fun _ ↦ rfl)

private lemma isBigO_sin_sub_linear (a : ℝ) :
    (fun h : ℝ ↦ Real.sin (a * h) - a * h) =O[𝓝 0] fun h ↦ h ^ 3 := by
  refine IsBigO.of_bound (|a| ^ 3 / 6) (Eventually.of_forall fun h ↦ ?_)
  rw [Real.norm_eq_abs, norm_pow, Real.norm_eq_abs, ← abs_neg, neg_sub]
  calc |a * h - Real.sin (a * h)|
      ≤ |a * h| ^ 3 / 6 := Real.abs_sub_sin_le (a * h)
    _ = (|a| ^ 3 / 6) * |h| ^ 3 := by rw [abs_mul, mul_pow]; ring

private lemma isBigO_sin_sub_cubic (a : ℝ) :
    (fun h : ℝ ↦ Real.sin (a * h) - (a * h - (a * h) ^ 3 / 6)) =O[𝓝 0] fun h ↦ h ^ 5 := by
  refine IsBigO.of_bound (|a| ^ 5 / 120) (Eventually.of_forall fun h ↦ ?_)
  rw [Real.norm_eq_abs, norm_pow, Real.norm_eq_abs]
  calc |Real.sin (a * h) - (a * h - (a * h) ^ 3 / 6)|
      ≤ |a * h| ^ 5 / 120 := abs_sin_sub_cubic_le (a * h)
    _ = (|a| ^ 5 / 120) * |h| ^ 5 := by rw [abs_mul, mul_pow]; ring

private lemma isBigO_sinc_sub_quadratic (a : ℝ) :
    (fun h : ℝ ↦ Real.sinc (a * h) - (1 - (a * h) ^ 2 / 6)) =O[𝓝 0] fun h ↦ h ^ 4 := by
  refine IsBigO.of_bound (a ^ 4 / 120) (Eventually.of_forall fun h ↦ ?_)
  rw [Real.norm_eq_abs, norm_pow, Real.norm_eq_abs]
  calc |Real.sinc (a * h) - (1 - (a * h) ^ 2 / 6)|
      ≤ (a * h) ^ 4 / 120 := abs_sinc_sub_quadratic_le (a * h)
    _ = (a ^ 4 / 120) * |h| ^ 4 := by
        rw [show |h| ^ 4 = (|h| ^ 2) ^ 2 by ring, sq_abs]; ring

private lemma isBigO_cellSincFactor_sub_quadratic (kx ky : ℝ) :
    (fun h : ℝ ↦ cellSincFactor (kx * h) (ky * h) -
      (1 - (kx * h) ^ 2 / 24 - (ky * h) ^ 2 / 24)) =O[𝓝 0] fun h ↦ h ^ 4 := by
  have hx : (fun h : ℝ ↦ Real.sinc ((kx / 2) * h) - (1 - ((kx / 2) * h) ^ 2 / 6)) =O[𝓝 0]
      fun h ↦ h ^ 4 := isBigO_sinc_sub_quadratic (kx / 2)
  have hy : (fun h : ℝ ↦ Real.sinc ((ky / 2) * h) - (1 - ((ky / 2) * h) ^ 2 / 6)) =O[𝓝 0]
      fun h ↦ h ^ 4 := isBigO_sinc_sub_quadratic (ky / 2)
  have hbx : (fun h : ℝ ↦ Real.sinc ((kx / 2) * h)) =O[𝓝 0] fun _ : ℝ ↦ (1 : ℝ) :=
    IsBigO.of_bound 1 (Eventually.of_forall fun h ↦ by
      simpa [Real.norm_eq_abs] using Real.abs_sinc_le_one ((kx / 2) * h))
  have hby : (fun h : ℝ ↦ 1 - ((ky / 2) * h) ^ 2 / 6) =O[𝓝 0] fun _ : ℝ ↦ (1 : ℝ) := by
    have hc : Continuous fun h : ℝ ↦ 1 - ((ky / 2) * h) ^ 2 / 6 := by fun_prop
    exact hc.continuousAt.isBigO
  have hcross : (fun h : ℝ ↦ ((kx / 2) * h) ^ 2 / 6 * (((ky / 2) * h) ^ 2 / 6)) =O[𝓝 0]
      fun h ↦ h ^ 4 := by
    refine IsBigO.of_bound ((kx / 2) ^ 2 * (ky / 2) ^ 2 / 36) (Eventually.of_forall fun h ↦ ?_)
    rw [Real.norm_eq_abs, norm_pow, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ ((kx / 2) * h) ^ 2 / 6 * (((ky / 2) * h) ^ 2 / 6))]
    rw [show |h| ^ 4 = (|h| ^ 2) ^ 2 by ring, sq_abs]
    exact le_of_eq (by ring)
  have h1 : (fun h : ℝ ↦ Real.sinc ((kx / 2) * h) *
      (Real.sinc ((ky / 2) * h) - (1 - ((ky / 2) * h) ^ 2 / 6))) =O[𝓝 0] fun h ↦ h ^ 4 := by
    simpa only [one_mul] using hbx.mul hy
  have h2 : (fun h : ℝ ↦ (Real.sinc ((kx / 2) * h) - (1 - ((kx / 2) * h) ^ 2 / 6)) *
      (1 - ((ky / 2) * h) ^ 2 / 6)) =O[𝓝 0] fun h ↦ h ^ 4 := by
    simpa only [mul_one] using hx.mul hby
  have htot := (h1.add h2).add hcross
  refine htot.congr' (Eventually.of_forall fun h ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  dsimp only
  rw [cellSincFactor_def, show kx * h / 2 = (kx / 2) * h by ring,
    show ky * h / 2 = (ky / 2) * h by ring]
  ring

private lemma isBigO_prod_sub_quadratic {f g : ℝ → ℝ} {a b : ℝ}
    (hf : (fun h : ℝ ↦ f h - (1 - a * h ^ 2)) =O[𝓝 0] fun h ↦ h ^ 4)
    (hg : (fun h : ℝ ↦ g h - (1 - b * h ^ 2)) =O[𝓝 0] fun h ↦ h ^ 4)
    (hfb : f =O[𝓝 0] fun _ : ℝ ↦ (1 : ℝ)) :
    (fun h : ℝ ↦ f h * g h - (1 - (a + b) * h ^ 2)) =O[𝓝 0] fun h ↦ h ^ 4 := by
  have hgb : (fun h : ℝ ↦ 1 - b * h ^ 2) =O[𝓝 0] fun _ : ℝ ↦ (1 : ℝ) := by
    have hc : Continuous fun h : ℝ ↦ 1 - b * h ^ 2 := by fun_prop
    exact hc.continuousAt.isBigO
  have h1 : (fun h : ℝ ↦ f h * (g h - (1 - b * h ^ 2))) =O[𝓝 0] fun h ↦ h ^ 4 := by
    simpa only [one_mul] using hfb.mul hg
  have h2 : (fun h : ℝ ↦ (f h - (1 - a * h ^ 2)) * (1 - b * h ^ 2)) =O[𝓝 0] fun h ↦ h ^ 4 := by
    simpa only [mul_one] using hf.mul hgb
  have h3 : (fun h : ℝ ↦ a * b * h ^ 4) =O[𝓝 0] fun h ↦ h ^ 4 := by
    refine IsBigO.of_bound |a * b| (Eventually.of_forall fun h ↦ ?_)
    rw [Real.norm_eq_abs, norm_pow, Real.norm_eq_abs, abs_mul, abs_pow]
  have htot := (h1.add h2).add h3
  refine htot.congr' (Eventually.of_forall fun h ↦ by ring) (Eventually.of_forall fun _ ↦ rfl)

private lemma isBigO_cos_bound (a : ℝ) :
    (fun h : ℝ ↦ Real.cos (a * h)) =O[𝓝 0] fun _ : ℝ ↦ (1 : ℝ) :=
  IsBigO.of_bound 1 (Eventually.of_forall fun h ↦ by
    simpa [Real.norm_eq_abs] using Real.abs_cos_le_one (a * h))

/-- **Fourth-Order Real Dispersion Consistency**: for any fixed wavevector $(k_x, k_y) \in
\mathbb{R}^2$ with $K = \sqrt{k_x^2 + k_y^2}$ and any CFL number $\nu \in \mathbb{R}$,
$\mathcal{P}(k_x h, k_y h, \nu) - \cos(\nu K h) = O(h^4)$ as $h \to 0$. -/
theorem vnPressureReal_sub_cos_isBigO (kx ky ν : ℝ) :
    let K : ℝ := Real.sqrt (kx ^ 2 + ky ^ 2)
    (fun h : ℝ ↦ vnPressureReal (kx * h) (ky * h) ν - Real.cos (ν * K * h)) =O[𝓝 0]
      fun h ↦ h ^ 4 := by
  intro K
  have hK2 : K ^ 2 = kx ^ 2 + ky ^ 2 := Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hcξ : (fun h : ℝ ↦ Real.cos (kx * h) - (1 - (kx ^ 2 / 2) * h ^ 2)) =O[𝓝 0]
      fun h ↦ h ^ 4 := by
    refine (isBigO_cos_sub_quadratic kx).congr' (Eventually.of_forall fun h ↦ by ring)
      (Eventually.of_forall fun _ ↦ rfl)
  have hcξ2 : (fun h : ℝ ↦ Real.cos ((kx / 2) * h) - (1 - (kx ^ 2 / 8) * h ^ 2)) =O[𝓝 0]
      fun h ↦ h ^ 4 := by
    refine (isBigO_cos_sub_quadratic (kx / 2)).congr' (Eventually.of_forall fun h ↦ by ring)
      (Eventually.of_forall fun _ ↦ rfl)
  have hcη2 : (fun h : ℝ ↦ Real.cos ((ky / 2) * h) - (1 - (ky ^ 2 / 8) * h ^ 2)) =O[𝓝 0]
      fun h ↦ h ^ 4 := by
    refine (isBigO_cos_sub_quadratic (ky / 2)).congr' (Eventually.of_forall fun h ↦ by ring)
      (Eventually.of_forall fun _ ↦ rfl)
  have hcEx : (fun h : ℝ ↦ Real.cos ((ν * K) * h) - (1 - (ν ^ 2 * K ^ 2 / 2) * h ^ 2)) =O[𝓝 0]
      fun h ↦ h ^ 4 := by
    refine (isBigO_cos_sub_quadratic (ν * K)).congr' (Eventually.of_forall fun h ↦ by ring)
      (Eventually.of_forall fun _ ↦ rfl)
  have hsig : (fun h : ℝ ↦ cellSincFactor (kx * h) (ky * h) -
      (1 - ((kx ^ 2 + ky ^ 2) / 24) * h ^ 2)) =O[𝓝 0] fun h ↦ h ^ 4 := by
    refine (isBigO_cellSincFactor_sub_quadratic kx ky).congr'
      (Eventually.of_forall fun h ↦ by ring) (Eventually.of_forall fun _ ↦ rfl)
  have hsigb : (fun h : ℝ ↦ cellSincFactor (kx * h) (ky * h)) =O[𝓝 0] fun _ : ℝ ↦ (1 : ℝ) :=
    IsBigO.of_bound 1 (Eventually.of_forall fun h ↦ by
      simpa [Real.norm_eq_abs] using abs_cellSincFactor_le_one (kx * h) (ky * h))
  have hsig_cξ2 := isBigO_prod_sub_quadratic hsig hcξ2 hsigb
  have hcξ_cη2 := isBigO_prod_sub_quadratic hcξ hcη2 (isBigO_cos_bound kx)
  have hcξ2_cη2 := isBigO_prod_sub_quadratic hcξ2 hcη2 (isBigO_cos_bound (kx / 2))
  let aσ : ℝ := 3 * ν * (4 * ν ^ 3 - 6 * ν ^ 2 - 3 * ν + 3)
  have htot := (((((hcξ.const_mul_left (2 * vnCoeffPx ν)).add
      (hsig_cξ2.const_mul_left aσ)).add
      (hcη2.const_mul_left (2 * vnCoeffPy ν))).add
      (hcξ_cη2.const_mul_left (4 * vnCoeffPxy ν))).add
      (hcξ2_cη2.const_mul_left (4 * vnCoeffPhy ν))).sub hcEx
  refine htot.congr' (Eventually.of_forall fun h ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  dsimp only [aσ]
  rw [vnPressureReal_def, vnCoeffP0_def, vnCoeffPx_def, vnCoeffPsigma_def, vnCoeffPy_def,
    vnCoeffPxy_def, vnCoeffPhy_def, show kx * h / 2 = (kx / 2) * h by ring,
    show ky * h / 2 = (ky / 2) * h by ring, show ν * K * h = (ν * K) * h by ring]
  linear_combination -(ν ^ 2 * h ^ 2 / 2) * hK2

private lemma isBigO_sin_mul_cos_sub_linear (a b : ℝ) :
    (fun h : ℝ ↦ Real.sin (a * h) * Real.cos (b * h) - a * h) =O[𝓝 0] fun h ↦ h ^ 3 := by
  have hsin_lin : (fun h : ℝ ↦ Real.sin (a * h)) =O[𝓝 0] fun h ↦ h := by
    refine IsBigO.of_bound |a| (Eventually.of_forall fun h ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    calc |Real.sin (a * h)| ≤ |a * h| := Real.abs_sin_le_abs
      _ = |a| * |h| := abs_mul a h
  have h1 : (fun h : ℝ ↦ Real.sin (a * h) * (Real.cos (b * h) - 1)) =O[𝓝 0] fun h ↦ h ^ 3 := by
    refine (hsin_lin.mul (isBigO_cos_sub_one b)).congr' (Eventually.of_forall fun _ ↦ rfl)
      (Eventually.of_forall fun h ↦ by ring)
  have htot := h1.add (isBigO_sin_sub_linear a)
  refine htot.congr' (Eventually.of_forall fun h ↦ by ring) (Eventually.of_forall fun _ ↦ rfl)

private lemma isBigO_cellSincFactor_sub_one (kx ky : ℝ) :
    (fun h : ℝ ↦ cellSincFactor (kx * h) (ky * h) - 1) =O[𝓝 0] fun h ↦ h ^ 2 := by
  have hquad : (fun h : ℝ ↦ (kx * h) ^ 2 / 24 + (ky * h) ^ 2 / 24) =O[𝓝 0] fun h ↦ h ^ 2 := by
    refine IsBigO.of_bound ((kx ^ 2 + ky ^ 2) / 24) (Eventually.of_forall fun h ↦ ?_)
    rw [Real.norm_eq_abs, norm_pow, Real.norm_eq_abs, sq_abs,
      abs_of_nonneg (by positivity : 0 ≤ (kx * h) ^ 2 / 24 + (ky * h) ^ 2 / 24)]
    exact le_of_eq (by ring)
  have h42 : (fun h : ℝ ↦ h ^ 4) =O[𝓝 0] fun h ↦ h ^ 2 :=
    isBigO_pow_le_nhds_zero (by norm_num)
  have htot := ((isBigO_cellSincFactor_sub_quadratic kx ky).trans h42).sub hquad
  refine htot.congr' (Eventually.of_forall fun h ↦ by ring) (Eventually.of_forall fun _ ↦ rfl)

/-- **Third-Order Normal-Velocity-to-Pressure Accuracy**:
$\mathcal{U}(k_x h, k_y h, \nu) - \nu k_x h = O(h^3)$ as $h \to 0$. -/
theorem vnVelImagU_sub_linear_isBigO (kx ky ν : ℝ) :
    (fun h : ℝ ↦ vnVelImagU (kx * h) (ky * h) ν - ν * kx * h) =O[𝓝 0] fun h ↦ h ^ 3 := by
  have hsin_half : (fun h : ℝ ↦ Real.sin ((kx / 2) * h)) =O[𝓝 0] fun h ↦ h := by
    refine IsBigO.of_bound |kx / 2| (Eventually.of_forall fun h ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    calc |Real.sin ((kx / 2) * h)| ≤ |(kx / 2) * h| := Real.abs_sin_le_abs
      _ = |kx / 2| * |h| := abs_mul _ _
  have hsig_sin : (fun h : ℝ ↦ cellSincFactor (kx * h) (ky * h) * Real.sin ((kx / 2) * h) -
      (kx / 2) * h) =O[𝓝 0] fun h ↦ h ^ 3 := by
    have h1 : (fun h : ℝ ↦ (cellSincFactor (kx * h) (ky * h) - 1) * Real.sin ((kx / 2) * h)) =O[
        𝓝 0] fun h ↦ h ^ 3 := by
      refine ((isBigO_cellSincFactor_sub_one kx ky).mul hsin_half).congr'
        (Eventually.of_forall fun _ ↦ rfl) (Eventually.of_forall fun h ↦ by ring)
    exact (h1.add (isBigO_sin_sub_linear (kx / 2))).congr'
      (Eventually.of_forall fun h ↦ by ring) (Eventually.of_forall fun _ ↦ rfl)
  let bσ : ℝ := 3 * ν * (3 * ν ^ 3 - 4 * ν ^ 2 - 3 * ν + 3)
  have htot := (((isBigO_sin_mul_cos_sub_linear kx (ky / 2)).const_mul_left (4 * vnCoeffUxy ν)).add
      ((isBigO_sin_sub_linear kx).const_mul_left (2 * vnCoeffUx ν))).add
    (((isBigO_sin_mul_cos_sub_linear (kx / 2) (ky / 2)).const_mul_left (4 * vnCoeffUhy ν)).add
      (hsig_sin.const_mul_left bσ))
  refine htot.congr' (Eventually.of_forall fun h ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  dsimp only [bσ]
  rw [vnVelImagU_def, vnCoeffUxy_def, vnCoeffUx_def, vnCoeffUhy_def, vnCoeffUsigma_def,
    show kx * h / 2 = (kx / 2) * h by ring, show ky * h / 2 = (ky / 2) * h by ring]
  ring

/-- **Third-Order Tangential-Velocity-to-Pressure Accuracy**:
$\mathcal{V}(k_x h, k_y h, \nu) - \nu k_y h = O(h^3)$ as $h \to 0$. -/
theorem vnVelImagV_sub_linear_isBigO (kx ky ν : ℝ) :
    (fun h : ℝ ↦ vnVelImagV (kx * h) (ky * h) ν - ν * ky * h) =O[𝓝 0] fun h ↦ h ^ 3 := by
  have h1 := isBigO_sin_mul_cos_sub_linear (ky / 2) kx
  have h2 := isBigO_sin_mul_cos_sub_linear (ky / 2) (kx / 2)
  have h3 := isBigO_sin_sub_linear (ky / 2)
  have htot := ((h1.const_mul_left (4 * vnCoeffVxy ν)).add
    (h2.const_mul_left (4 * vnCoeffVhy ν))).add (h3.const_mul_left (2 * vnCoeffVy ν))
  refine htot.congr' (Eventually.of_forall fun h ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  dsimp only
  rw [vnVelImagV_def, vnCoeffVxy_def, vnCoeffVhy_def, vnCoeffVy_def,
    show kx * h / 2 = (kx / 2) * h by ring, show ky * h / 2 = (ky / 2) * h by ring]
  ring

/-- **Third-Order Imaginary Velocity-Pressure Accuracy**: for any nonzero wavevector
$(k_x, k_y) \neq (0, 0)$ with $K = \sqrt{k_x^2 + k_y^2}$ and any $\nu \in \mathbb{R}$,
$(k_x / K)\,\mathcal{U}(k_x h, k_y h, \nu) + (k_y / K)\,\mathcal{V}(k_x h, k_y h, \nu) -
\sin(\nu K h) = O(h^3)$ as $h \to 0$. -/
theorem vnVelImag_sub_sin_isBigO {kx ky : ℝ} (hk : kx ≠ 0 ∨ ky ≠ 0) (ν : ℝ) :
    let K : ℝ := Real.sqrt (kx ^ 2 + ky ^ 2)
    (fun h : ℝ ↦ (kx / K) * vnVelImagU (kx * h) (ky * h) ν +
        (ky / K) * vnVelImagV (kx * h) (ky * h) ν - Real.sin (ν * K * h)) =O[𝓝 0]
      fun h ↦ h ^ 3 := by
  intro K
  have hKpos : 0 < K := Real.sqrt_pos.mpr (by
    rcases hk with h | h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg ky)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg kx) (sq_pos_of_ne_zero h))
  have hK2 : K ^ 2 = kx ^ 2 + ky ^ 2 := Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have htot := (((vnVelImagU_sub_linear_isBigO kx ky ν).const_mul_left (kx / K)).add
    ((vnVelImagV_sub_linear_isBigO kx ky ν).const_mul_left (ky / K))).sub
    (isBigO_sin_sub_linear (ν * K))
  refine htot.congr' (Eventually.of_forall fun h ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  dsimp only
  have hKeq : (kx / K) * (ν * kx * h) + (ky / K) * (ν * ky * h) = ν * K * h := by
    have hK0 : K ≠ 0 := hKpos.ne'
    field_simp [hK0]
    linear_combination -ν * h * hK2
  linarith

private lemma exp_neg_I_mul_s_eq {s : ℝ} (hs : s ^ 2 = 1) (θ : ℝ) :
    Complex.exp (-Complex.I * ((s * θ : ℝ) : ℂ)) =
      (Real.cos θ : ℂ) - Complex.I * (s : ℂ) * (Real.sin θ : ℂ) := by
  have hs_cases : s = 1 ∨ s = -1 := sq_eq_one_iff.mp hs
  rcases hs_cases with rfl | rfl
  · rw [one_mul, show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  · rw [neg_one_mul, show -Complex.I * ((-θ : ℝ) : ℂ) = (θ : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I]
    push_cast; ring

/-- **Third-Order Complex von Neumann Acoustic Pressure Gain Consistency**: for any nonzero
wavevector $(k_x, k_y) \neq (0, 0)$ with $K = \sqrt{k_x^2 + k_y^2}$, acoustic branch sign
$s \in \{-1, +1\}$ ($s^2 = 1$), and CFL number $\nu \in \mathbb{R}$,
$g_{p,\mathrm{ac}}^{E_v, s}(k_x h, k_y h, \nu) - \exp(-i s \nu K h) = O(h^3)$ on `𝓝 0`. -/
theorem scalarAcousticPressureGain_sub_exp_isBigO {kx ky s : ℝ} (hk : kx ≠ 0 ∨ ky ≠ 0)
    (hs : s ^ 2 = 1) (ν : ℝ) :
    let K : ℝ := Real.sqrt (kx ^ 2 + ky ^ 2)
    (fun h : ℝ ↦ scalarAcousticPressureGain s (kx / K) (ky / K) (kx * h) (ky * h) ν -
        Complex.exp (-Complex.I * ((s * ν * K * h : ℝ) : ℂ))) =O[𝓝 0]
      fun h ↦ h ^ 3 := by
  intro K
  have h43 : (fun h : ℝ ↦ h ^ 4) =O[𝓝 0] fun h ↦ h ^ 3 :=
    isBigO_pow_le_nhds_zero (by norm_num)
  have hre_R := (vnPressureReal_sub_cos_isBigO kx ky ν).trans h43
  have him_R := vnVelImag_sub_sin_isBigO hk ν
  have hre : (fun h : ℝ ↦ ((vnPressureReal (kx * h) (ky * h) ν - Real.cos (ν * K * h) : ℝ) : ℂ)) =O[
      𝓝 0] fun h ↦ h ^ 3 := by
    rw [isBigO_iff] at hre_R ⊢
    rcases hre_R with ⟨C, hC⟩
    exact ⟨C, hC.mono fun h hh ↦ by
      rw [Complex.norm_real]; exact hh⟩
  have him : (fun h : ℝ ↦ ((kx / K * vnVelImagU (kx * h) (ky * h) ν +
      ky / K * vnVelImagV (kx * h) (ky * h) ν - Real.sin (ν * K * h) : ℝ) : ℂ)) =O[𝓝 0]
      fun h ↦ h ^ 3 := by
    rw [isBigO_iff] at him_R ⊢
    rcases him_R with ⟨C, hC⟩
    exact ⟨C, hC.mono fun h hh ↦ by
      rw [Complex.norm_real]; exact hh⟩
  have htot := hre.sub (him.const_mul_left (Complex.I * (s : ℂ)))
  refine htot.congr' (Eventually.of_forall fun h ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  dsimp only
  rw [scalarAcousticPressureGain_eq_compact, show s * ν * K * h = s * (ν * K * h) by ring,
    exp_neg_I_mul_s_eq hs (ν * K * h)]
  push_cast; ring

/-- **Third-Order Clean Scalar Acoustic Pressure Error Consistency** on physical mesh spacings
$h \ge 0$ (`𝓝[≥] 0`):
$E_{p,\mathrm{ac}}^{E_v, s}(k_x h, k_y h, \nu) = O(h^3)$ as $h \to 0^+$. -/
theorem scalarAcousticPressureError_isBigO_nhdsWithin_nonneg {kx ky s : ℝ} (hk : kx ≠ 0 ∨ ky ≠ 0)
    (hs : s ^ 2 = 1) (ν : ℝ) :
    let K : ℝ := Real.sqrt (kx ^ 2 + ky ^ 2)
    (fun h : ℝ ↦ scalarAcousticPressureError s (kx / K) (ky / K) (kx * h) (ky * h) ν) =O[
        𝓝[≥] (0 : ℝ)]
      fun h ↦ h ^ 3 := by
  intro K
  have hgain : (fun h : ℝ ↦ scalarAcousticPressureGain s (kx / K) (ky / K) (kx * h) (ky * h) ν -
      Complex.exp (-Complex.I * ((s * ν * K * h : ℝ) : ℂ))) =O[𝓝[≥] (0 : ℝ)] fun h ↦ h ^ 3 :=
    (scalarAcousticPressureGain_sub_exp_isBigO hk hs ν).mono nhdsWithin_le_nhds
  refine hgain.norm_left.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 ≤ h)
  rw [scalarAcousticPressureError_def]
  congr 2; congr 1
  have hsqrt : Real.sqrt ((kx * h) ^ 2 + (ky * h) ^ 2) = K * h := by
    rw [show (kx * h) ^ 2 + (ky * h) ^ 2 = (kx ^ 2 + ky ^ 2) * h ^ 2 by ring,
      Real.sqrt_mul (add_nonneg (sq_nonneg _) (sq_nonneg _)), Real.sqrt_sq hh]
  rw [hsqrt]
  push_cast; ring

/-- **Two-Sided Third-Order Clean Scalar Acoustic Pressure Error Consistency**: with the signed
unit wavevector $\widehat{\mathbf{k}}(h) = (\xi / \kappa, \eta / \kappa)$ at
$(\xi, \eta) = (k_x h, k_y h)$, $E_{p,\mathrm{ac}}^{E_v, s} = O(|h|^3)$ on all of `𝓝 0`. -/
theorem scalarAcousticPressureError_normalized_isBigO {kx ky s : ℝ} (hk : kx ≠ 0 ∨ ky ≠ 0)
    (hs : s ^ 2 = 1) (ν : ℝ) :
    (fun h : ℝ ↦
      let ξ : ℝ := kx * h
      let η : ℝ := ky * h
      let κ : ℝ := Real.sqrt (ξ ^ 2 + η ^ 2)
      scalarAcousticPressureError s (ξ / κ) (η / κ) ξ η ν) =O[𝓝 (0 : ℝ)] fun h ↦ |h| ^ 3 := by
  let K : ℝ := Real.sqrt (kx ^ 2 + ky ^ 2)
  have hKpos : 0 < K := Real.sqrt_pos.mpr (by
    rcases hk with h | h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg ky)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg kx) (sq_pos_of_ne_zero h))
  have hpos := scalarAcousticPressureError_isBigO_nhdsWithin_nonneg hk hs ν
  rw [isBigO_iff] at hpos ⊢
  rcases hpos with ⟨C, hC⟩
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hC
  rcases hC with ⟨ε, hε, hCε⟩
  refine ⟨C, Metric.eventually_nhds_iff.mpr ⟨ε, hε, fun h hh ↦ ?_⟩⟩
  have habs_ball : dist |h| (0 : ℝ) < ε := by
    rw [Real.dist_eq, sub_zero, abs_abs]
    simpa [Real.dist_eq, sub_zero] using hh
  have hbound := hCε habs_ball (abs_nonneg h)
  dsimp only
  have heq : scalarAcousticPressureError s
      (kx * h / Real.sqrt ((kx * h) ^ 2 + (ky * h) ^ 2))
      (ky * h / Real.sqrt ((kx * h) ^ 2 + (ky * h) ^ 2)) (kx * h) (ky * h) ν =
      scalarAcousticPressureError s (kx / K) (ky / K) (kx * |h|) (ky * |h|) ν := by
    rcases lt_trichotomy h 0 with hneg | rfl | hpos_h
    · have hκ : Real.sqrt ((kx * h) ^ 2 + (ky * h) ^ 2) = K * (-h) := by
        rw [show (kx * h) ^ 2 + (ky * h) ^ 2 = (kx ^ 2 + ky ^ 2) * h ^ 2 by ring,
          Real.sqrt_mul (add_nonneg (sq_nonneg _) (sq_nonneg _)), Real.sqrt_sq_eq_abs,
          abs_of_neg hneg]
      rw [hκ, abs_of_neg hneg,
        show kx * h / (K * -h) = -(kx / K) by field_simp [hKpos.ne', hneg.ne],
        show ky * h / (K * -h) = -(ky / K) by field_simp [hKpos.ne', hneg.ne],
        show kx * h = -(kx * -h) by ring, show ky * h = -(ky * -h) by ring,
        scalarAcousticPressureError_neg_all]
    · simp
    · have hκ : Real.sqrt ((kx * h) ^ 2 + (ky * h) ^ 2) = K * h := by
        rw [show (kx * h) ^ 2 + (ky * h) ^ 2 = (kx ^ 2 + ky ^ 2) * h ^ 2 by ring,
          Real.sqrt_mul (add_nonneg (sq_nonneg _) (sq_nonneg _)), Real.sqrt_sq hpos_h.le]
      rw [hκ, abs_of_pos hpos_h,
        show kx * h / (K * h) = kx / K by field_simp [hKpos.ne', hpos_h.ne'],
        show ky * h / (K * h) = ky / K by field_simp [hKpos.ne', hpos_h.ne']]
  rw [heq]
  simpa [norm_pow, Real.norm_eq_abs, abs_abs] using hbound

/-- **Sharpness of $O(h^3)$ Acoustic Pressure Gain Consistency**: on a purely tangential wave
$(k_x, k_y) = (0, k_y)$ ($k_y \neq 0$), the leading cubic error coefficient is
$i s \nu (1 - 4\nu^2) k_y^3 / 24$; whenever $\nu \neq 0$ and $4\nu^2 \neq 1$ (including the
paper's $\nu = 0.25$ benchmark), the acoustic gain error is not $o(h^3)$ as $h \to 0$. -/
theorem not_isLittleO_scalarAcousticPressureGain_tangential {s ky ν : ℝ} (hs : s ^ 2 = 1)
    (hky : ky ≠ 0) (hν : ν ≠ 0) (hν2 : 4 * ν ^ 2 ≠ 1) :
    ¬ ((fun h : ℝ ↦ scalarAcousticPressureGain s 0 1 0 (ky * h) ν -
        Complex.exp (-Complex.I * ((s * ν * ky * h : ℝ) : ℂ))) =o[𝓝 0] fun h ↦ h ^ 3) := by
  intro ho
  have him_o : (fun h : ℝ ↦ (scalarAcousticPressureGain s 0 1 0 (ky * h) ν -
      Complex.exp (-Complex.I * ((s * ν * ky * h : ℝ) : ℂ))).im) =o[𝓝 0] fun h ↦ h ^ 3 := by
    rw [isLittleO_iff] at ho ⊢
    intro c hc
    filter_upwards [ho hc] with h hh
    exact (Complex.abs_im_le_norm _).trans hh
  have him_eq : ∀ h : ℝ, (scalarAcousticPressureGain s 0 1 0 (ky * h) ν -
      Complex.exp (-Complex.I * ((s * ν * ky * h : ℝ) : ℂ))).im =
      s * (Real.sin ((ν * ky) * h) - 2 * ν * Real.sin ((ky / 2) * h)) := fun h ↦ by
    rw [scalarAcousticPressureGain_eq_compact, show s * ν * ky * h = s * ((ν * ky) * h) by ring,
      exp_neg_I_mul_s_eq hs ((ν * ky) * h), vnVelImagU_zero_left, vnVelImagV_zero_left,
      show ky * h / 2 = (ky / 2) * h by ring]
    simp only [Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.ofReal_zero,
      Complex.ofReal_one, Complex.zero_re, Complex.zero_im, Complex.one_re, Complex.one_im]
    ring
  simp_rw [him_eq] at him_o
  let c₀ : ℝ := s * (ν * (1 - 4 * ν ^ 2) * ky ^ 3 / 24)
  have hc₀_ne : c₀ ≠ 0 := by
    have hs_ne : s ≠ 0 := fun h ↦ by rw [h, zero_pow two_ne_zero] at hs; norm_num at hs
    have h4 : 1 - 4 * ν ^ 2 ≠ 0 := sub_ne_zero.mpr hν2.symm
    dsimp only [c₀]
    exact mul_ne_zero hs_ne (div_ne_zero
      (mul_ne_zero (mul_ne_zero hν h4) (pow_ne_zero 3 hky)) (by norm_num))
  have h53 : (fun h : ℝ ↦ h ^ 5) =o[𝓝 0] fun h ↦ h ^ 3 := by
    rw [isLittleO_iff]
    intro c hc
    have hδ : 0 < min 1 c := lt_min zero_lt_one hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with h hh
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
    have h1 : |h| ≤ 1 := (lt_of_lt_of_le hh (min_le_left _ _)).le
    have h2 : |h| ≤ c := (lt_of_lt_of_le hh (min_le_right _ _)).le
    rw [norm_pow, norm_pow, Real.norm_eq_abs, show |h| ^ 5 = |h| * |h| * |h| ^ 3 by ring]
    have hsq : |h| * |h| ≤ c := by
      calc |h| * |h| ≤ 1 * c := mul_le_mul h1 h2 (abs_nonneg h) zero_le_one
        _ = c := one_mul c
    exact mul_le_mul_of_nonneg_right hsq (pow_nonneg (abs_nonneg h) 3)
  have hrem_O : (fun h : ℝ ↦ s * (Real.sin ((ν * ky) * h) - 2 * ν * Real.sin ((ky / 2) * h)) -
      c₀ * h ^ 3) =O[𝓝 0] fun h ↦ h ^ 5 := by
    have htot := ((isBigO_sin_sub_cubic (ν * ky)).sub
      ((isBigO_sin_sub_cubic (ky / 2)).const_mul_left (2 * ν))).const_mul_left s
    refine htot.congr' (Eventually.of_forall fun h ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
    dsimp only [c₀]; ring
  have hlead_o : (fun h : ℝ ↦ c₀ * h ^ 3) =o[𝓝 0] fun h ↦ h ^ 3 := by
    have hsub := him_o.sub (hrem_O.trans_isLittleO h53)
    exact hsub.congr' (Eventually.of_forall fun h ↦ by ring) (Eventually.of_forall fun _ ↦ rfl)
  rw [isLittleO_iff] at hlead_o
  have hev := hlead_o (half_pos (abs_pos.mpr hc₀_ne))
  rw [Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨ε, hε, hbound⟩
  let h : ℝ := ε / 2
  have hh_ball : dist h 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; linarith
  have hh_pos : 0 < |h| ^ 3 := pow_pos (abs_pos.mpr (half_pos hε).ne') 3
  have hle := hbound hh_ball
  rw [Real.norm_eq_abs, norm_pow, Real.norm_eq_abs, abs_mul, abs_pow] at hle
  nlinarith [abs_pos.mpr hc₀_ne]

/-- **Third-Order Convected Euler Accuracy of Discrete RB-TAI**: under acoustic CFL scaling
$\Delta t = \nu h / c_0$ ($c_0 > 0$) with exact advection and the vertical-edge acoustic stencil,
RB-TAI achieves $O(h^3)$ full convected pressure accuracy as $h \to 0^+$
(Section 6, L2014–2065). -/
theorem fullRbtai_discrete_sub_exactConvectedPhase_isBigO {c₀ kx ky s : ℝ} (hc₀ : 0 < c₀)
    (hk : kx ≠ 0 ∨ ky ≠ 0) (hs : s ^ 2 = 1) (u₀ v₀ ν : ℝ) :
    let K : ℝ := Real.sqrt (kx ^ 2 + ky ^ 2)
    (fun h : ℝ ↦
      let dt : ℝ := ν * h / c₀
      let Aadv : ℂ := Complex.exp (-Complex.I * ((u₀ * kx + v₀ * ky) * dt))
      let gAc : ℂ := scalarAcousticPressureGain s (kx / K) (ky / K) (kx * h) (ky * h) ν
      fullRbtaiPressureGain Aadv gAc - exactConvectedPhase u₀ v₀ c₀ s kx ky dt) =O[𝓝[≥] (0 : ℝ)]
      fun h ↦ h ^ 3 := by
  intro K
  have herr := scalarAcousticPressureError_isBigO_nhdsWithin_nonneg hk hs ν
  rw [isBigO_iff] at herr ⊢
  rcases herr with ⟨C, hC⟩
  refine ⟨C, ?_⟩
  filter_upwards [hC, self_mem_nhdsWithin] with h hh (hh0 : 0 ≤ h)
  dsimp only at hh ⊢
  rw [norm_fullRbtaiPressureGain_eq_scalarAcousticPressureError hc₀ hh0]
  have hnonneg : 0 ≤ scalarAcousticPressureError s (kx / K) (ky / K) (kx * h) (ky * h) ν :=
    scalarAcousticPressureError_nonneg _ _ _ _ _ _
  rwa [Real.norm_eq_abs, abs_of_nonneg hnonneg] at hh

/-- **Second-Order Upper Bound for Discrete Additive RB** under acoustic CFL scaling
$\Delta t = \nu h / c_0$ ($c_0 > 0$). -/
theorem fullRb_discrete_sub_exactConvectedPhase_isBigO_sq {c₀ kx ky s : ℝ} (hc₀ : 0 < c₀)
    (hk : kx ≠ 0 ∨ ky ≠ 0) (hs : s ^ 2 = 1) (u₀ v₀ ν : ℝ) :
    let K : ℝ := Real.sqrt (kx ^ 2 + ky ^ 2)
    (fun h : ℝ ↦
      let dt : ℝ := ν * h / c₀
      let Aadv : ℂ := Complex.exp (-Complex.I * ((u₀ * kx + v₀ * ky) * dt))
      let gAc : ℂ := scalarAcousticPressureGain s (kx / K) (ky / K) (kx * h) (ky * h) ν
      fullRbPressureGain Aadv gAc - exactConvectedPhase u₀ v₀ c₀ s kx ky dt) =O[𝓝[≥] (0 : ℝ)]
      fun h ↦ h ^ 2 := by
  intro K
  have hsplit : (fun h : ℝ ↦
      additiveFourierFactor ((u₀ * kx + v₀ * ky) * ((ν / c₀) * h))
        (s * c₀ * K * ((ν / c₀) * h)) -
      exactFourierFactor ((u₀ * kx + v₀ * ky) * ((ν / c₀) * h))
        (s * c₀ * K * ((ν / c₀) * h))) =O[𝓝[≥] (0 : ℝ)] fun h ↦ h ^ 2 :=
    (additiveFourierFactor_sub_exact_hyperbolic_isBigO_sq
      (u₀ * kx + v₀ * ky) s c₀ K (ν / c₀)).mono nhdsWithin_le_nhds
  have h32 : (fun h : ℝ ↦ h ^ 3) =O[𝓝[≥] (0 : ℝ)] fun h ↦ h ^ 2 :=
    (isBigO_pow_le_nhds_zero (by norm_num)).mono nhdsWithin_le_nhds
  have hac : (fun h : ℝ ↦
      scalarAcousticPressureGain s (kx / K) (ky / K) (kx * h) (ky * h) ν -
        Complex.exp (-Complex.I * (s * c₀ * K * (ν * h / c₀)))) =O[𝓝[≥] (0 : ℝ)]
      fun h ↦ h ^ 2 := by
    have hg0 : (fun h : ℝ ↦
        scalarAcousticPressureGain s (kx / K) (ky / K) (kx * h) (ky * h) ν -
          Complex.exp (-Complex.I * ((s * ν * K * h : ℝ) : ℂ))) =O[𝓝[≥] (0 : ℝ)] fun h ↦ h ^ 3 :=
      (scalarAcousticPressureGain_sub_exp_isBigO hk hs ν).mono nhdsWithin_le_nhds
    refine (hg0.trans h32).congr' (Eventually.of_forall fun h ↦ ?_)
      (Eventually.of_forall fun _ ↦ rfl)
    dsimp only
    congr 2; congr 1
    have hc₀C : (c₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc₀.ne'
    push_cast; field_simp [hc₀C]
  have htot := hsplit.add hac
  refine htot.congr' (Eventually.of_forall fun h ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  dsimp only
  rw [fullRbPressureGain_sub_exactConvectedPhase, additiveFourierFactor_sub_exact]
  have h1 : (u₀ * kx + v₀ * ky) * (ν / c₀ * h) = (u₀ * kx + v₀ * ky) * (ν * h / c₀) := by ring
  have h2 : s * c₀ * K * (ν / c₀ * h) = s * c₀ * K * (ν * h / c₀) := by ring
  rw [h1, h2]; push_cast; ring

/-- **Strict $\Theta(h^2)$ Barrier for Discrete Additive RB vs. $O(h^3)$ RB-TAI**:
when background advection is non-orthogonal to the wavevector ($u_0 k_x + v_0 k_y \neq 0$) and
$\nu \neq 0$, the additive RB convected vertical-edge pressure error is NOT $o(h^2)$ as
$h \to 0^+$, strictly separating it from `fullRbtai_discrete_sub_exactConvectedPhase_isBigO`
(Section 6, L2014–2065). -/
theorem not_isLittleO_fullRb_discrete_sub_exactConvectedPhase {c₀ kx ky s u₀ v₀ ν : ℝ}
    (hc₀ : 0 < c₀) (hk : kx ≠ 0 ∨ ky ≠ 0) (hs : s ^ 2 = 1) (hω : u₀ * kx + v₀ * ky ≠ 0)
    (hν : ν ≠ 0) :
    let K : ℝ := Real.sqrt (kx ^ 2 + ky ^ 2)
    ¬ ((fun h : ℝ ↦
        let dt : ℝ := ν * h / c₀
        let Aadv : ℂ := Complex.exp (-Complex.I * ((u₀ * kx + v₀ * ky) * dt))
        let gAc : ℂ := scalarAcousticPressureGain s (kx / K) (ky / K) (kx * h) (ky * h) ν
        fullRbPressureGain Aadv gAc - exactConvectedPhase u₀ v₀ c₀ s kx ky dt) =o[𝓝[≥] (0 : ℝ)]
      fun h ↦ h ^ 2) := by
  intro K ho
  have hKpos : 0 < K := Real.sqrt_pos.mpr (by
    rcases hk with h | h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg ky)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg kx) (sq_pos_of_ne_zero h))
  have hs_ne : s ≠ 0 := fun h ↦ by rw [h, zero_pow two_ne_zero] at hs; norm_num at hs
  let cLead : ℂ := (((u₀ * kx + v₀ * ky) * (s * c₀ * K) * (ν / c₀) ^ 2 : ℝ) : ℂ)
  have hcLead_ne : cLead ≠ 0 := by
    dsimp only [cLead]
    exact_mod_cast mul_ne_zero
      (mul_ne_zero hω (mul_ne_zero (mul_ne_zero hs_ne hc₀.ne') hKpos.ne'))
      (pow_ne_zero 2 (div_ne_zero hν hc₀.ne'))
  have h32 : (fun h : ℝ ↦ h ^ 3) =o[𝓝[≥] (0 : ℝ)] fun h ↦ h ^ 2 := by
    rw [isLittleO_iff]
    intro c hc
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hc)] with h hh
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
    rw [norm_pow, norm_pow, Real.norm_eq_abs, pow_succ, mul_comm (|h| ^ 2)]
    exact mul_le_mul_of_nonneg_right hh.le (sq_nonneg |h|)
  have hsplit : (fun h : ℝ ↦
      additiveFourierFactor ((u₀ * kx + v₀ * ky) * ((ν / c₀) * h))
        (s * c₀ * K * ((ν / c₀) * h)) -
      exactFourierFactor ((u₀ * kx + v₀ * ky) * ((ν / c₀) * h))
        (s * c₀ * K * ((ν / c₀) * h)) -
      (((u₀ * kx + v₀ * ky) * (s * c₀ * K) * (ν / c₀) ^ 2 * h ^ 2 : ℝ) : ℂ)) =O[𝓝[≥] (0 : ℝ)]
      fun h ↦ h ^ 3 :=
    (additiveFourierFactor_sub_exact_hyperbolic_isBigO
      (u₀ * kx + v₀ * ky) s c₀ K (ν / c₀)).mono nhdsWithin_le_nhds
  have hac : (fun h : ℝ ↦
      scalarAcousticPressureGain s (kx / K) (ky / K) (kx * h) (ky * h) ν -
        Complex.exp (-Complex.I * (s * c₀ * K * (ν * h / c₀)))) =O[𝓝[≥] (0 : ℝ)]
      fun h ↦ h ^ 3 := by
    have hg : (fun h : ℝ ↦
        scalarAcousticPressureGain s (kx / K) (ky / K) (kx * h) (ky * h) ν -
          Complex.exp (-Complex.I * ((s * ν * K * h : ℝ) : ℂ))) =O[𝓝[≥] (0 : ℝ)] fun h ↦ h ^ 3 :=
      (scalarAcousticPressureGain_sub_exp_isBigO hk hs ν).mono nhdsWithin_le_nhds
    refine hg.congr' (Eventually.of_forall fun h ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
    dsimp only
    congr 2; congr 1
    have hc₀C : (c₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc₀.ne'
    push_cast; field_simp [hc₀C]
  have hrem_O : (fun h : ℝ ↦
      (let dt : ℝ := ν * h / c₀
       let Aadv : ℂ := Complex.exp (-Complex.I * ((u₀ * kx + v₀ * ky) * dt))
       let gAc : ℂ := scalarAcousticPressureGain s (kx / K) (ky / K) (kx * h) (ky * h) ν
       fullRbPressureGain Aadv gAc - exactConvectedPhase u₀ v₀ c₀ s kx ky dt) -
        cLead * (h : ℂ) ^ 2) =O[𝓝[≥] (0 : ℝ)] fun h ↦ h ^ 3 := by
    refine (hsplit.add hac).congr' (Eventually.of_forall fun h ↦ ?_)
      (Eventually.of_forall fun _ ↦ rfl)
    dsimp only [cLead]
    rw [fullRbPressureGain_sub_exactConvectedPhase, additiveFourierFactor_sub_exact]
    have h1 : (u₀ * kx + v₀ * ky) * (ν / c₀ * h) = (u₀ * kx + v₀ * ky) * (ν * h / c₀) := by ring
    have h2 : s * c₀ * K * (ν / c₀ * h) = s * c₀ * K * (ν * h / c₀) := by ring
    rw [h1, h2]; push_cast; ring
  have hlead_o : (fun h : ℝ ↦ cLead * (h : ℂ) ^ 2) =o[𝓝[≥] (0 : ℝ)] fun h ↦ h ^ 2 := by
    have hsub := ho.sub (hrem_O.trans_isLittleO h32)
    exact hsub.congr' (Eventually.of_forall fun h ↦ by ring) (Eventually.of_forall fun _ ↦ rfl)
  rw [isLittleO_iff] at hlead_o
  have hev := hlead_o (half_pos (norm_pos_iff.mpr hcLead_ne))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨ε, hε, hbound⟩
  let h : ℝ := ε / 2
  have hh_ball : dist h (0 : ℝ) < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; linarith
  have hle := hbound hh_ball (half_pos hε).le
  simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs] at hle
  have hh_pos : 0 < |h| ^ 2 := sq_pos_of_pos (abs_pos.mpr (half_pos hε).ne')
  nlinarith [norm_pos_iff.mpr hcLead_ne]

end Papers.arxiv_2605_12915

end
