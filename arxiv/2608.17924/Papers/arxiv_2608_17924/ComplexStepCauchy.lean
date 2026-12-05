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

public import Mathlib.Analysis.Complex.TaylorSeries

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Complex-Step Differentiation, Taylor Expansion, and Cauchy Reconstruction

This module formalizes the complex-step differentiation foundations from Sections 2, 3, and 4.4 of
Rafael Abreu and Chahana Nagesh, *From complex-step differentiation to a general reconstruction
framework* (`arXiv:2608.17924`, `CS_Stieltjes_V0.tex`).

## Main declarations

- Real finite-difference error bounds: `forwardDiff_sub_deriv_le` (`O(h)`) and
  `centeredDiff_sub_deriv_le` (`O(h^2)`).
- Complex-step Taylor series and quadratic truncation error: `complexStep_taylor_hasSum`,
  `complexStep_taylor_tsum`, `im_iteratedDeriv_eq_zero_of_realOnReal`,
  `complexStep_sub_deriv_le`, and `exists_complexStep_sub_deriv_le`.
- Real and imaginary components and Cauchy--Riemann relations: `realPart`, `imagPart`,
  `hasDerivAt_realPart_fst`, `hasDerivAt_imagPart_fst`, `hasDerivAt_realPart_snd`,
  `hasDerivAt_imagPart_snd`, and `cauchyRiemann_x_y`.
- Complex-step relation from Cauchy--Riemann equations: `complexStep_eq_of_eventually_real` and
  `complexStep_eq_of_cauchyRiemann`.
- Cauchy boundary-value reconstruction and uniqueness: `complexStep_cauchy_reconstruction` and
  `eq_add_const_of_cauchy_data`.

## Source correspondence

- `\label{eq.FD_approximations}` (`CS_Stieltjes_V0.tex:256-259`): `forwardDiff_sub_deriv_le`,
  `centeredDiff_sub_deriv_le`.
- `\label{eq.Taylor_Series_Deltax}` (`CS_Stieltjes_V0.tex:263-266`): `complexStep_taylor_hasSum`,
  `complexStep_taylor_tsum`.
- `\label{eq.GCS_CSFirstOrder}` (`CS_Stieltjes_V0.tex:268-276`):
  `im_iteratedDeriv_eq_zero_of_realOnReal`, `complexStep_sub_deriv_le`,
  `exists_complexStep_sub_deriv_le`.
- Theorem 3.1, `\label{eq.Complex_Step_relation}` (`CS_Stieltjes_V0.tex:285-353`):
  `cauchyRiemann_x_y`, `complexStep_eq_of_eventually_real`, `complexStep_eq_of_cauchyRiemann`.
- Theorem 4.4, `\label{eq.CS_Cauchy_reconstruction}` (`CS_Stieltjes_V0.tex:894-979`):
  `complexStep_cauchy_reconstruction`, `eq_add_const_of_cauchy_data`.

-/

public section

namespace Papers.arxiv_2608_17924

open Filter Metric Set
open scoped Topology Nat

/-! ### Finite differences and Taylor expansion -/

private lemma uIcc_add_subset_Icc {x r δ : ℝ} (hδ : |δ| ≤ r) :
    uIcc x (x + δ) ⊆ Icc (x - r) (x + r) := by
  intro y hy; rcases abs_le.mp hδ with ⟨hδ₁, hδ₂⟩
  exact ⟨le_trans (le_min (by linarith) (by linarith)) hy.1,
    le_trans hy.2 (max_le (by linarith) (by linarith))⟩

private lemma uIoo_add_subset_Ioo {x r δ : ℝ} (hδ : |δ| ≤ r) :
    uIoo x (x + δ) ⊆ Ioo (x - r) (x + r) := by
  intro y hy; rcases abs_le.mp hδ with ⟨hδ₁, hδ₂⟩
  exact ⟨lt_of_le_of_lt (le_min (by linarith) (by linarith)) hy.1,
    lt_of_lt_of_le hy.2 (max_le (by linarith) (by linarith))⟩

private lemma taylor_two_at {f : ℝ → ℝ} {x r δ : ℝ}
    (hr : 0 < r) (hf : ContDiffOn ℝ 3 f (Icc (x - r) (x + r)))
    (hδ₀ : δ ≠ 0) (hδ : |δ| ≤ r) :
    ∃ ξ ∈ Ioo (x - r) (x + r),
      f (x + δ) - (f x + δ * deriv f x + (1 / 2) * δ ^ 2 * iteratedDeriv 2 f x) =
        iteratedDeriv 3 f ξ * δ ^ 3 / 6 := by
  have hx_ne : x ≠ x + δ := fun h ↦ hδ₀ (by linarith)
  obtain ⟨ξ, hξ, hrem⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (n := 2) hx_ne (hf.mono (uIcc_add_subset_Icc hδ))
  have hu : UniqueDiffOn ℝ (uIcc x (x + δ)) := uniqueDiffOn_uIcc hx_ne
  have hc : ContDiffAt ℝ 3 f x := hf.contDiffAt (Icc_mem_nhds (by linarith) (by linarith))
  have h1 : iteratedDerivWithin 1 f (uIcc x (x + δ)) x = deriv f x := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hu (hc.of_le (by norm_num)) left_mem_uIcc,
      iteratedDeriv_one]
  have h2 : iteratedDerivWithin 2 f (uIcc x (x + δ)) x = iteratedDeriv 2 f x :=
    iteratedDerivWithin_eq_iteratedDeriv hu (hc.of_le (by norm_num)) left_mem_uIcc
  have htay : taylorWithinEval f 2 (uIcc x (x + δ)) x (x + δ) =
      f x + δ * deriv f x + (1 / 2) * δ ^ 2 * iteratedDeriv 2 f x := by
    rw [taylor_within_apply]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      add_sub_cancel_left, iteratedDerivWithin_zero, h1, h2, Nat.factorial_zero, Nat.cast_one,
      inv_one, pow_zero, mul_one, smul_eq_mul, Nat.factorial_one, pow_one, Nat.factorial_two,
      Nat.cast_ofNat]
    ring
  refine ⟨ξ, uIoo_add_subset_Ioo hδ hξ, ?_⟩
  rw [htay, add_sub_cancel_left] at hrem
  simpa [Nat.factorial] using hrem

/-- Forward finite-difference `O(|h|)` error bound for twice continuously differentiable
functions on `[x - r, x + r]` with `|f''(y)| ≤ M₂` on `(x - r, x + r)`. -/
theorem forwardDiff_sub_deriv_le {f : ℝ → ℝ} {x r M₂ h : ℝ}
    (hr : 0 < r) (hf : ContDiffOn ℝ 2 f (Icc (x - r) (x + r)))
    (hM : ∀ y ∈ Ioo (x - r) (x + r), |iteratedDeriv 2 f y| ≤ M₂)
    (hh₀ : h ≠ 0) (hh : |h| ≤ r) :
    |(f (x + h) - f x) / h - deriv f x| ≤ (M₂ / 2) * |h| := by
  have hx_ne : x ≠ x + h := fun H ↦ hh₀ (by linarith)
  obtain ⟨ξ, hξ, hrem⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) hx_ne (hf.mono (uIcc_add_subset_Icc hh))
  have hu : UniqueDiffOn ℝ (uIcc x (x + h)) := uniqueDiffOn_uIcc hx_ne
  have hc : ContDiffAt ℝ 2 f x := hf.contDiffAt (Icc_mem_nhds (by linarith) (by linarith))
  have h1 : iteratedDerivWithin 1 f (uIcc x (x + h)) x = deriv f x := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hu (hc.of_le (by norm_num)) left_mem_uIcc,
      iteratedDeriv_one]
  have htay : taylorWithinEval f 1 (uIcc x (x + h)) x (x + h) = f x + h * deriv f x := by
    rw [taylor_within_apply]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      add_sub_cancel_left, iteratedDerivWithin_zero, h1, Nat.factorial_zero, Nat.cast_one,
      inv_one, pow_zero, mul_one, smul_eq_mul, Nat.factorial_one, pow_one]
    ring
  rw [htay, add_sub_cancel_left] at hrem
  have hdiff : (f (x + h) - f x) / h - deriv f x = iteratedDeriv 2 f ξ * h / 2 := by
    have hrem' : f (x + h) - (f x + h * deriv f x) = iteratedDeriv 2 f ξ * h ^ 2 / 2 := by
      simpa [Nat.factorial] using hrem
    have h1' : f (x + h) - f x = h * deriv f x + iteratedDeriv 2 f ξ * h ^ 2 / 2 := by linarith
    rw [h1']; field_simp; ring
  rw [hdiff, abs_div, abs_mul, abs_two]
  have hξ_bound : |iteratedDeriv 2 f ξ| ≤ M₂ := hM ξ (uIoo_add_subset_Ioo hh hξ)
  nlinarith [abs_nonneg h]

/-- Centered finite-difference `O(h^2)` error bound for three-times continuously differentiable
functions on `[x - r, x + r]` with `|f'''(y)| ≤ M₃` on `(x - r, x + r)`. -/
theorem centeredDiff_sub_deriv_le {f : ℝ → ℝ} {x r M₃ h : ℝ}
    (hr : 0 < r) (hf : ContDiffOn ℝ 3 f (Icc (x - r) (x + r)))
    (hM : ∀ y ∈ Ioo (x - r) (x + r), |iteratedDeriv 3 f y| ≤ M₃)
    (hh₀ : h ≠ 0) (hh : |h| ≤ r) :
    |(f (x + h) - f (x - h)) / (2 * h) - deriv f x| ≤ (M₃ / 6) * h ^ 2 := by
  obtain ⟨ξ₁, hξ₁, hrem₁⟩ := taylor_two_at hr hf hh₀ hh
  obtain ⟨ξ₂, hξ₂, hrem₂⟩ := taylor_two_at hr hf (neg_ne_zero.mpr hh₀) (by simpa [abs_neg] using hh)
  have hrem₂' : f (x - h) - (f x - h * deriv f x + (1 / 2) * h ^ 2 * iteratedDeriv 2 f x) =
      -iteratedDeriv 3 f ξ₂ * h ^ 3 / 6 := by
    rw [sub_eq_add_neg x h]
    rw [neg_sq h, show (-h) ^ 3 = -(h ^ 3) from by ring] at hrem₂; linarith
  have hcomb : f (x + h) - f (x - h) =
      2 * h * deriv f x + (iteratedDeriv 3 f ξ₁ + iteratedDeriv 3 f ξ₂) * h ^ 3 / 6 := by
    linarith
  have hdiff : (f (x + h) - f (x - h)) / (2 * h) - deriv f x =
      (iteratedDeriv 3 f ξ₁ + iteratedDeriv 3 f ξ₂) / 2 * (h ^ 2 / 6) := by
    rw [hcomb]; field_simp; ring
  rw [hdiff, abs_mul, abs_div, abs_two, abs_div, abs_of_nonneg (sq_nonneg h),
    abs_of_pos (by norm_num : (0 : ℝ) < 6)]
  have hsum : |iteratedDeriv 3 f ξ₁ + iteratedDeriv 3 f ξ₂| ≤ 2 * M₃ :=
    (abs_add_le _ _).trans (by linarith [hM ξ₁ hξ₁, hM ξ₂ hξ₂])
  have hdiv : |iteratedDeriv 3 f ξ₁ + iteratedDeriv 3 f ξ₂| / 2 ≤ M₃ := by linarith
  calc |iteratedDeriv 3 f ξ₁ + iteratedDeriv 3 f ξ₂| / 2 * (h ^ 2 / 6) ≤ M₃ * (h ^ 2 / 6) :=
        mul_le_mul_of_nonneg_right hdiv (by positivity)
    _ = (M₃ / 6) * h ^ 2 := by ring

/-- Taylor series expansion of `F(x + i h)` around a real point `x` for `F` holomorphic on
`Metric.ball (x : ℂ) r` and `|h| < r`, expressed as `HasSum`. -/
theorem complexStep_taylor_hasSum {F : ℂ → ℂ} {x r h : ℝ}
    (hF : DifferentiableOn ℂ F (Metric.ball (x : ℂ) r)) (hh : |h| < r) :
    HasSum (fun n : ℕ ↦ (n ! : ℂ)⁻¹ * iteratedDeriv n F (x : ℂ) * ((h : ℂ) * Complex.I) ^ n)
      (F ((x : ℂ) + (h : ℂ) * Complex.I)) := by
  have hz : (x : ℂ) + (h : ℂ) * Complex.I ∈ Metric.ball (x : ℂ) r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Complex.norm_I, mul_one, Real.norm_eq_abs]; exact hh
  convert Complex.hasSum_taylorSeries_on_ball hF hz using 2 with n
  rw [add_sub_cancel_left, smul_eq_mul, smul_eq_mul]; ring

/-- Taylor series expansion of `F(x + i h)` around a real point `x` for `F` holomorphic on
`Metric.ball (x : ℂ) r` and `|h| < r`, expressed as a `tsum` identity. -/
theorem complexStep_taylor_tsum {F : ℂ → ℂ} {x r h : ℝ}
    (hF : DifferentiableOn ℂ F (Metric.ball (x : ℂ) r)) (hh : |h| < r) :
    ∑' n : ℕ, (n ! : ℂ)⁻¹ * iteratedDeriv n F (x : ℂ) * ((h : ℂ) * Complex.I) ^ n =
      F ((x : ℂ) + (h : ℂ) * Complex.I) :=
  (complexStep_taylor_hasSum hF hh).tsum_eq

private lemma analyticOnNhd_iteratedDeriv {F : ℂ → ℂ} {s : Set ℂ}
    (hs : IsOpen s) (hF : DifferentiableOn ℂ F s) (n : ℕ) :
    AnalyticOnNhd ℂ (iteratedDeriv n F) s := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using hF.analyticOnNhd hs
  | succ n ih => simpa only [iteratedDeriv_succ] using ih.deriv

/-- If `F` is holomorphic on `Metric.ball (x : ℂ) r` (`0 < r`) and real-valued on `(x - δ, x + δ)`
(`0 < δ`), then every iterated complex derivative `iteratedDeriv n F (x : ℂ)` is real. -/
theorem im_iteratedDeriv_eq_zero_of_realOnReal {F : ℂ → ℂ} {x r δ : ℝ}
    (hr : 0 < r) (hδ : 0 < δ) (hF : DifferentiableOn ℂ F (Metric.ball (x : ℂ) r))
    (hreal : ∀ t ∈ Ioo (x - δ) (x + δ), (F (t : ℂ)).im = 0) (n : ℕ) :
    (iteratedDeriv n F (x : ℂ)).im = 0 := by
  have hev : ∀ k : ℕ, ∀ᶠ t : ℝ in 𝓝 x, (iteratedDeriv k F (t : ℂ)).im = 0 := by
    intro k
    induction k with
    | zero =>
      filter_upwards [Ioo_mem_nhds (by linarith : x - δ < x) (by linarith : x < x + δ)] with t ht
      simpa only [iteratedDeriv_zero] using hreal t ht
    | succ k ih =>
      have hdiff : ∀ᶠ t : ℝ in 𝓝 x, DifferentiableAt ℂ (iteratedDeriv k F) (t : ℂ) := by
        have hpre : Complex.ofReal ⁻¹' Metric.ball (x : ℂ) r ∈ 𝓝 x :=
          (Complex.continuous_ofReal.continuousAt (x := x)).preimage_mem_nhds
            (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
        filter_upwards [hpre] with t ht
        exact ((analyticOnNhd_iteratedDeriv Metric.isOpen_ball hF k) _ ht).differentiableAt
      filter_upwards [ih.eventually_nhds, hdiff] with t ht_ev ht_diff
      have h1 : HasDerivAt (fun s : ℝ ↦ (iteratedDeriv k F (s : ℂ)).im)
          (deriv (iteratedDeriv k F) (t : ℂ)).im t := by
        simpa only [Function.comp_def, Complex.imCLM_apply] using
          Complex.imCLM.hasFDerivAt.comp_hasDerivAt t ht_diff.hasDerivAt.comp_ofReal
      have h0 : HasDerivAt (fun s : ℝ ↦ (iteratedDeriv k F (s : ℂ)).im) 0 t :=
        (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ht_ev
      simpa only [iteratedDeriv_succ] using h1.unique h0
  exact (hev n).self_of_nhds

private lemma complexStep_sub_deriv_le_aux {F : ℂ → ℂ} {x r δ M h : ℝ}
    (hr : 0 < r) (hδ : 0 < δ) (hF : DifferentiableOn ℂ F (Metric.ball (x : ℂ) r))
    (hreal : ∀ t ∈ Ioo (x - δ) (x + δ), (F (t : ℂ)).im = 0)
    (hM : ∀ z ∈ Metric.closedBall (x : ℂ) (3 * r / 4), ‖F z‖ ≤ M)
    (hh₀ : 0 < |h|) (hh : |h| ≤ r / 2) :
    |(F ((x : ℂ) + (h : ℂ) * Complex.I)).im / h - (deriv F (x : ℂ)).re| ≤
      (64 * M / (9 * r ^ 3)) * h ^ 2 := by
  let R : ℝ := 3 * r / 4
  have hR_pos : 0 < R := by dsimp [R]; positivity
  have hR_lt : R < r := by dsimp [R]; linarith
  have hDiffCl : DiffContOnCl ℂ F (Metric.ball (x : ℂ) R) :=
    ⟨hF.mono (Metric.ball_subset_ball hR_lt.le),
      hF.continuousOn.mono
        (Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball hR_lt))⟩
  have hcauchy : ∀ n : ℕ, ‖iteratedDeriv n F (x : ℂ)‖ ≤ n ! * M / R ^ n := fun n ↦
    Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR_pos hDiffCl
      (fun z hz ↦ hM z (Metric.sphere_subset_closedBall hz))
  let a : ℕ → ℂ := fun n ↦
    (n ! : ℂ)⁻¹ * iteratedDeriv n F (x : ℂ) * ((h : ℂ) * Complex.I) ^ n
  have ha_sum : HasSum a (F ((x : ℂ) + (h : ℂ) * Complex.I)) :=
    complexStep_taylor_hasSum hF (by linarith)
  have hsplit : ∑ i ∈ Finset.range 3, a i + ∑' k : ℕ, a (k + 3) =
      F ((x : ℂ) + (h : ℂ) * Complex.I) := by
    rw [ha_sum.summable.sum_add_tsum_nat_add 3, ha_sum.tsum_eq]
  have him : ∀ n, (iteratedDeriv n F (x : ℂ)).im = 0 :=
    im_iteratedDeriv_eq_zero_of_realOnReal hr hδ hF hreal
  have him1 : (deriv F (x : ℂ)).im = 0 := by simpa only [iteratedDeriv_one] using him 1
  have ha0_im : (a 0).im = 0 := by simpa [a, iteratedDeriv_zero] using him 0
  have ha1_im : (a 1).im = h * (deriv F (x : ℂ)).re := by simp [a, Complex.mul_im, him1, mul_comm]
  have ha2_im : (a 2).im = 0 := by
    have hsq : ((h : ℂ) * Complex.I) ^ 2 = -((h ^ 2 : ℝ) : ℂ) := by
      rw [mul_pow, Complex.I_sq]; push_cast; ring
    have hcoeff : ((2 : ℂ)⁻¹ * iteratedDeriv 2 F (x : ℂ)).im = 0 := by
      rw [(by norm_num : ((2 : ℂ)⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ))]; simp [him 2]
    dsimp [a]
    rw [hsq, Complex.mul_im, Complex.neg_im, Complex.ofReal_im, neg_zero, hcoeff, mul_zero,
      zero_mul, add_zero]
  have hF_im : (F ((x : ℂ) + (h : ℂ) * Complex.I)).im =
      h * (deriv F (x : ℂ)).re + (∑' k : ℕ, a (k + 3)).im := by
    rw [← hsplit, Complex.add_im, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [Complex.add_im, ha0_im, ha1_im, ha2_im, zero_add, add_zero]
  have hh_ne : h ≠ 0 := abs_pos.mp hh₀
  have hquot : (F ((x : ℂ) + (h : ℂ) * Complex.I)).im / h - (deriv F (x : ℂ)).re =
      (∑' k : ℕ, a (k + 3)).im / h := by rw [hF_im]; field_simp; ring
  let q : ℝ := |h| / R
  have hq_nonneg : 0 ≤ q := by positivity
  have hq_le : q ≤ 2 / 3 := by dsimp [q, R]; rw [div_le_iff₀ (by positivity)]; linarith
  have hq_lt : q < 1 := by linarith
  have hM_nonneg : 0 ≤ M :=
    (norm_nonneg (F (x : ℂ))).trans (hM (x : ℂ) (Metric.mem_closedBall_self hR_pos.le))
  have ha_norm : ∀ k : ℕ, ‖a (k + 3)‖ ≤ M * q ^ 3 * q ^ k := by
    intro k
    have hn : ‖a (k + 3)‖ =
        (((k + 3)! : ℝ)⁻¹ * ‖iteratedDeriv (k + 3) F (x : ℂ)‖) * |h| ^ (k + 3) := by
      dsimp [a]
      rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow, norm_mul,
        Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
    have hfac_pos : (0 : ℝ) < ((k + 3)! : ℝ) := by positivity
    have h1 : (((k + 3)! : ℝ)⁻¹ * ‖iteratedDeriv (k + 3) F (x : ℂ)‖) ≤ M / R ^ (k + 3) :=
      (mul_le_mul_of_nonneg_left (hcauchy (k + 3)) (by positivity)).trans_eq (by field_simp)
    have hpow : q ^ 3 * q ^ k = |h| ^ (k + 3) / R ^ (k + 3) := by
      rw [← pow_add, add_comm 3 k]; change (|h| / R) ^ (k + 3) = _; rw [div_pow]
    calc ‖a (k + 3)‖ ≤ (M / R ^ (k + 3)) * |h| ^ (k + 3) := by
          rw [hn]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = M * q ^ 3 * q ^ k := by rw [mul_assoc M, hpow]; ring
  have hgeom : Summable (fun k : ℕ ↦ M * q ^ 3 * q ^ k) :=
    (summable_geometric_of_lt_one hq_nonneg hq_lt).mul_left (M * q ^ 3)
  have hnorm_summ : Summable (fun k : ℕ ↦ ‖a (k + 3)‖) :=
    hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) ha_norm
  have htail_le : ‖∑' k : ℕ, a (k + 3)‖ ≤ 3 * (M / R ^ 3) * |h| ^ 3 := by
    have hinv : (1 - q)⁻¹ ≤ 3 := inv_le_of_inv_le₀ (by positivity : (0 : ℝ) < 3) (by linarith)
    calc ‖∑' k : ℕ, a (k + 3)‖ ≤ ∑' k : ℕ, ‖a (k + 3)‖ := norm_tsum_le_tsum_norm hnorm_summ
      _ ≤ ∑' k : ℕ, M * q ^ 3 * q ^ k := hnorm_summ.tsum_le_tsum ha_norm hgeom
      _ = M * q ^ 3 * (1 - q)⁻¹ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hq_nonneg hq_lt]
      _ ≤ M * q ^ 3 * 3 := mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = 3 * (M / R ^ 3) * |h| ^ 3 := by dsimp [q]; rw [div_pow]; ring
  have hbound : |(∑' k : ℕ, a (k + 3)).im / h| ≤ 3 * (M / R ^ 3) * |h| ^ 2 := by
    rw [abs_div]
    calc |(∑' k : ℕ, a (k + 3)).im| / |h| ≤ ‖∑' k : ℕ, a (k + 3)‖ / |h| :=
          div_le_div_of_nonneg_right (Complex.abs_im_le_norm _) hh₀.le
      _ ≤ (3 * (M / R ^ 3) * |h| ^ 3) / |h| := div_le_div_of_nonneg_right htail_le hh₀.le
      _ = 3 * (M / R ^ 3) * |h| ^ 2 := by have : |h| ≠ 0 := hh₀.ne'; field_simp
  rw [hquot]
  exact hbound.trans_eq (by dsimp [R]; rw [sq_abs]; field_simp; ring)

/-- Explicit quadratic `O(h^2)` complex-step truncation error bound when `F` is holomorphic and
bounded by `M` on `Metric.ball (x : ℂ) r` and real-valued on `(x - δ, x + δ)`. -/
theorem complexStep_sub_deriv_le {F : ℂ → ℂ} {x r δ M h : ℝ}
    (hr : 0 < r) (hδ : 0 < δ) (hF : DifferentiableOn ℂ F (Metric.ball (x : ℂ) r))
    (hreal : ∀ t ∈ Ioo (x - δ) (x + δ), (F (t : ℂ)).im = 0)
    (hM : ∀ z ∈ Metric.ball (x : ℂ) r, ‖F z‖ ≤ M)
    (hh₀ : 0 < |h|) (hh : |h| ≤ r / 2) :
    |(F ((x : ℂ) + (h : ℂ) * Complex.I)).im / h - (deriv F (x : ℂ)).re| ≤
      (64 * M / (9 * r ^ 3)) * h ^ 2 :=
  complexStep_sub_deriv_le_aux hr hδ hF hreal
    (fun z hz ↦ hM z (Metric.closedBall_subset_ball (by linarith) hz)) hh₀ hh

/-- Existence of a quadratic `O(h^2)` complex-step truncation constant for any `F` holomorphic on
`Metric.ball (x : ℂ) r` (`0 < r`) and real-valued on `(x - δ, x + δ)` (`0 < δ`). -/
theorem exists_complexStep_sub_deriv_le {F : ℂ → ℂ} {x r δ : ℝ}
    (hr : 0 < r) (hδ : 0 < δ) (hF : DifferentiableOn ℂ F (Metric.ball (x : ℂ) r))
    (hreal : ∀ t ∈ Ioo (x - δ) (x + δ), (F (t : ℂ)).im = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 < |h| → |h| ≤ r / 2 →
      |(F ((x : ℂ) + (h : ℂ) * Complex.I)).im / h - (deriv F (x : ℂ)).re| ≤ C * h ^ 2 := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (x : ℂ) (3 * r / 4)).exists_bound_of_continuousOn
    (hF.continuousOn.mono (Metric.closedBall_subset_ball (by linarith)))
  have hM_nonneg : 0 ≤ M :=
    (norm_nonneg (F (x : ℂ))).trans (hM (x : ℂ) (Metric.mem_closedBall_self (by positivity)))
  exact ⟨64 * M / (9 * r ^ 3), by positivity, fun h hh₀ hh ↦
    complexStep_sub_deriv_le_aux hr hδ hF hreal hM hh₀ hh⟩

/-! ### Real and imaginary parts and Cauchy--Riemann equations -/

/-- The real part `U(x, y) = ℜ(F(x + i y))` of a complex function `F : ℂ → ℂ` in real
coordinates `(x, y) ∈ ℝ × ℝ`. -/
noncomputable def realPart (F : ℂ → ℂ) (x y : ℝ) : ℝ := (F ((x : ℂ) + (y : ℂ) * Complex.I)).re

/-- The imaginary part `V(x, y) = ℑ(F(x + i y))` of a complex function `F : ℂ → ℂ` in real
coordinates `(x, y) ∈ ℝ × ℝ`. -/
noncomputable def imagPart (F : ℂ → ℂ) (x y : ℝ) : ℝ := (F ((x : ℂ) + (y : ℂ) * Complex.I)).im

/-- Definitional unfolding lemma for `realPart`. -/
lemma realPart_def (F : ℂ → ℂ) (x y : ℝ) :
    realPart F x y = (F ((x : ℂ) + (y : ℂ) * Complex.I)).re := by rw [realPart]

/-- Definitional unfolding lemma for `imagPart`. -/
lemma imagPart_def (F : ℂ → ℂ) (x y : ℝ) :
    imagPart F x y = (F ((x : ℂ) + (y : ℂ) * Complex.I)).im := by rw [imagPart]

/-- Evaluation of `realPart` on the real axis `y = 0`. -/
@[simp]
lemma realPart_zero (F : ℂ → ℂ) (x : ℝ) :
    realPart F x 0 = (F (x : ℂ)).re := by simp [realPart_def]

/-- Evaluation of `imagPart` on the real axis `y = 0`. -/
@[simp]
lemma imagPart_zero (F : ℂ → ℂ) (x : ℝ) :
    imagPart F x 0 = (F (x : ℂ)).im := by simp [imagPart_def]

/-- Reconstruction of `F(x + i y)` from its real and imaginary coordinate parts. -/
lemma realPart_add_I_mul_imagPart (F : ℂ → ℂ) (x y : ℝ) :
    (realPart F x y : ℂ) + (imagPart F x y : ℂ) * Complex.I =
      F ((x : ℂ) + (y : ℂ) * Complex.I) := by
  apply Complex.ext <;> simp [realPart_def, imagPart_def]

private lemma hasDerivAt_comp_fst {F : ℂ → ℂ} {x y : ℝ}
    (hF : DifferentiableAt ℂ F ((x : ℂ) + (y : ℂ) * Complex.I)) :
    HasDerivAt (fun t : ℝ ↦ F ((t : ℂ) + (y : ℂ) * Complex.I))
      (deriv F ((x : ℂ) + (y : ℂ) * Complex.I)) x := by
  have hline : HasDerivAt (fun t : ℝ ↦ (t : ℂ) + (y : ℂ) * Complex.I) (1 : ℂ) x := by
    simpa using (hasDerivAt_id x).ofReal_comp.add_const ((y : ℂ) * Complex.I)
  simpa only [one_smul, Function.comp_def] using hF.hasDerivAt.scomp x hline

private lemma hasDerivAt_comp_snd {F : ℂ → ℂ} {x y : ℝ}
    (hF : DifferentiableAt ℂ F ((x : ℂ) + (y : ℂ) * Complex.I)) :
    HasDerivAt (fun s : ℝ ↦ F ((x : ℂ) + (s : ℂ) * Complex.I))
      (Complex.I * deriv F ((x : ℂ) + (y : ℂ) * Complex.I)) y := by
  have hline : HasDerivAt (fun s : ℝ ↦ (x : ℂ) + (s : ℂ) * Complex.I) Complex.I y := by
    simpa using ((hasDerivAt_id y).ofReal_comp.mul_const Complex.I).const_add (x : ℂ)
  simpa only [smul_eq_mul, Function.comp_def] using hF.hasDerivAt.scomp y hline

/-- Horizontal partial derivative of `realPart F` with respect to `x`. -/
lemma hasDerivAt_realPart_fst {F : ℂ → ℂ} {x y : ℝ}
    (hF : DifferentiableAt ℂ F ((x : ℂ) + (y : ℂ) * Complex.I)) :
    HasDerivAt (fun t : ℝ ↦ realPart F t y)
      (deriv F ((x : ℂ) + (y : ℂ) * Complex.I)).re x := by
  simpa only [realPart_def, Function.comp_def, Complex.reCLM_apply] using
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_comp_fst hF)

/-- Horizontal partial derivative of `imagPart F` with respect to `x`. -/
lemma hasDerivAt_imagPart_fst {F : ℂ → ℂ} {x y : ℝ}
    (hF : DifferentiableAt ℂ F ((x : ℂ) + (y : ℂ) * Complex.I)) :
    HasDerivAt (fun t : ℝ ↦ imagPart F t y)
      (deriv F ((x : ℂ) + (y : ℂ) * Complex.I)).im x := by
  simpa only [imagPart_def, Function.comp_def, Complex.imCLM_apply] using
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_comp_fst hF)

/-- Vertical partial derivative of `realPart F` with respect to `y`. -/
lemma hasDerivAt_realPart_snd {F : ℂ → ℂ} {x y : ℝ}
    (hF : DifferentiableAt ℂ F ((x : ℂ) + (y : ℂ) * Complex.I)) :
    HasDerivAt (fun s : ℝ ↦ realPart F x s)
      (-(deriv F ((x : ℂ) + (y : ℂ) * Complex.I)).im) y := by
  simpa only [realPart_def, Function.comp_def, Complex.reCLM_apply, Complex.I_mul_re] using
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_comp_snd hF)

/-- Vertical partial derivative of `imagPart F` with respect to `y`. -/
lemma hasDerivAt_imagPart_snd {F : ℂ → ℂ} {x y : ℝ}
    (hF : DifferentiableAt ℂ F ((x : ℂ) + (y : ℂ) * Complex.I)) :
    HasDerivAt (fun s : ℝ ↦ imagPart F x s)
      (deriv F ((x : ℂ) + (y : ℂ) * Complex.I)).re y := by
  simpa only [imagPart_def, Function.comp_def, Complex.imCLM_apply, Complex.I_mul_im] using
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_comp_snd hF)

/-- The Cauchy--Riemann equations at `(x, y)` for any function `F : ℂ → ℂ` complex-differentiable
at `x + i y`, together with the identification of `∂_x U` and `∂_x V` with `(F'(x + i y)).re`
and `(F'(x + i y)).im`. -/
theorem cauchyRiemann_x_y {F : ℂ → ℂ} {x y : ℝ}
    (hF : DifferentiableAt ℂ F ((x : ℂ) + (y : ℂ) * Complex.I)) :
    deriv (fun t : ℝ ↦ realPart F t y) x = deriv (fun s : ℝ ↦ imagPart F x s) y ∧
    deriv (fun s : ℝ ↦ realPart F x s) y = -deriv (fun t : ℝ ↦ imagPart F t y) x ∧
    (deriv F ((x : ℂ) + (y : ℂ) * Complex.I)).re = deriv (fun t : ℝ ↦ realPart F t y) x ∧
    (deriv F ((x : ℂ) + (y : ℂ) * Complex.I)).im = deriv (fun t : ℝ ↦ imagPart F t y) x := by
  have h1 := (hasDerivAt_realPart_fst hF).deriv
  have h2 := (hasDerivAt_imagPart_fst hF).deriv
  have h3 := (hasDerivAt_realPart_snd hF).deriv
  have h4 := (hasDerivAt_imagPart_snd hF).deriv
  exact ⟨h1.trans h4.symm, by rw [h3, h2], h1.symm, h2.symm⟩

/-! ### Complex-step formula from the Cauchy--Riemann equations -/

/-- Local-neighborhood complex-step identity from the Cauchy--Riemann equations: if `F` is
complex-differentiable at `x` and real-valued on a real neighborhood of `x`, then `V(x, 0) = 0`,
`F'(x)` is real, `∂_x U(x, 0) = ∂_y V(x, 0)`, and `ℑ(F(x + i h)) / h → F'(x)` as `h → 0`
(`h ≠ 0`). -/
theorem complexStep_eq_of_eventually_real {F : ℂ → ℂ} {x : ℝ}
    (hF : DifferentiableAt ℂ F (x : ℂ)) (hreal : ∀ᶠ t : ℝ in 𝓝 x, (F (t : ℂ)).im = 0) :
    imagPart F x 0 = 0 ∧
    (deriv F (x : ℂ)).im = 0 ∧
    HasDerivAt (fun t : ℝ ↦ (F (t : ℂ)).re) (deriv F (x : ℂ)).re x ∧
    deriv (fun t : ℝ ↦ realPart F t 0) x = deriv (fun h : ℝ ↦ imagPart F x h) 0 ∧
    Tendsto (fun h : ℝ ↦ (F ((x : ℂ) + (h : ℂ) * Complex.I)).im / h) (𝓝[≠] 0)
      (𝓝 (deriv (fun t : ℝ ↦ realPart F t 0) x)) ∧
    Tendsto (fun h : ℝ ↦ (F ((x : ℂ) + (h : ℂ) * Complex.I)).im / h) (𝓝[≠] 0)
      (𝓝 (deriv F (x : ℂ)).re) ∧
    Tendsto (fun h : ℝ ↦ (((F ((x : ℂ) + (h : ℂ) * Complex.I)).im / h : ℝ) : ℂ))
      (𝓝[≠] 0) (𝓝 (deriv F (x : ℂ))) := by
  have hFz : DifferentiableAt ℂ F ((x : ℂ) + (0 : ℝ) * Complex.I) := by simpa using hF
  have hV0 : imagPart F x 0 = 0 := by simpa [imagPart_zero] using hreal.self_of_nhds
  have ha : HasDerivAt (fun t : ℝ ↦ (F (t : ℂ)).im) (deriv F (x : ℂ)).im x := by
    simpa [imagPart_def] using hasDerivAt_imagPart_fst hFz
  have him_deriv : (deriv F (x : ℂ)).im = 0 :=
    ha.unique ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hreal)
  have hcr := cauchyRiemann_x_y hFz
  simp only [Complex.ofReal_zero, zero_mul, add_zero] at hcr
  have htend_re : Tendsto (fun h : ℝ ↦ (F ((x : ℂ) + (h : ℂ) * Complex.I)).im / h)
      (𝓝[≠] 0) (𝓝 (deriv F (x : ℂ)).re) := by
    have hs := hasDerivAt_iff_tendsto_slope.mp (by simpa using hasDerivAt_imagPart_snd hFz)
    have hFx0 : (F (x : ℂ)).im = 0 := by simpa [imagPart_zero] using hV0
    refine hs.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h _
    simp [slope, vsub_eq_sub, sub_zero, imagPart_def, hFx0, div_eq_inv_mul]
  have hderiv_eq : ((deriv F (x : ℂ)).re : ℂ) = deriv F (x : ℂ) :=
    Complex.ext rfl (by simpa using him_deriv.symm)
  exact ⟨hV0, him_deriv, hF.hasDerivAt.real_of_complex, hcr.1, hcr.2.2.1 ▸ htend_re, htend_re,
    hderiv_eq ▸ Complex.continuous_ofReal.continuousAt.tendsto.comp htend_re⟩

/-- Complex-step approximation from the Cauchy--Riemann equations on an open domain `Ω ⊆ ℂ`:
for `F` holomorphic on `Ω` and real-valued on `Ω ∩ ℝ`, at every `x ∈ ℝ` with `(x : ℂ) ∈ Ω`,
`∂_x F(x) = ∂_x U(x, 0) = ∂_y V(x, 0) = lim_{h → 0} ℑ(F(x + i h)) / h`. -/
theorem complexStep_eq_of_cauchyRiemann {F : ℂ → ℂ} {Ω : Set ℂ} {x : ℝ}
    (hΩ : IsOpen Ω) (hF : DifferentiableOn ℂ F Ω)
    (hreal : ∀ t : ℝ, (t : ℂ) ∈ Ω → (F (t : ℂ)).im = 0) (hx : (x : ℂ) ∈ Ω) :
    imagPart F x 0 = 0 ∧
    (deriv F (x : ℂ)).im = 0 ∧
    HasDerivAt (fun t : ℝ ↦ (F (t : ℂ)).re) (deriv F (x : ℂ)).re x ∧
    deriv (fun t : ℝ ↦ realPart F t 0) x = deriv (fun h : ℝ ↦ imagPart F x h) 0 ∧
    Tendsto (fun h : ℝ ↦ (F ((x : ℂ) + (h : ℂ) * Complex.I)).im / h) (𝓝[≠] 0)
      (𝓝 (deriv (fun t : ℝ ↦ realPart F t 0) x)) ∧
    Tendsto (fun h : ℝ ↦ (F ((x : ℂ) + (h : ℂ) * Complex.I)).im / h) (𝓝[≠] 0)
      (𝓝 (deriv F (x : ℂ)).re) ∧
    Tendsto (fun h : ℝ ↦ (((F ((x : ℂ) + (h : ℂ) * Complex.I)).im / h : ℝ) : ℂ))
      (𝓝[≠] 0) (𝓝 (deriv F (x : ℂ))) :=
  complexStep_eq_of_eventually_real (hF.differentiableAt (hΩ.mem_nhds hx))
    (Filter.Eventually.mono
      ((Complex.continuous_ofReal.continuousAt (x := x)).preimage_mem_nhds (hΩ.mem_nhds hx))
      fun t ht ↦ hreal t ht)

/-! ### Complex-step differentiation as Cauchy reconstruction -/

/-- Complex-step differentiation as a harmonic Cauchy boundary-value problem: for `F` holomorphic
on an open set `Ω ⊆ ℂ`, real-valued on `Ω ∩ ℝ`, with normal Cauchy datum `∂_y V(t, 0) = g(t)` on
`Ω ∩ ℝ`, we have `V(x, 0) = 0`, `∂_x F(x) = g(x)`, and `ℑ(F(x + i h)) / h → g(x)` as `h → 0⁺`
and as `h → 0`. -/
theorem complexStep_cauchy_reconstruction {F : ℂ → ℂ} {Ω : Set ℂ} {g : ℝ → ℝ} {x : ℝ}
    (hΩ : IsOpen Ω) (hF : DifferentiableOn ℂ F Ω)
    (hreal : ∀ t : ℝ, (t : ℂ) ∈ Ω → (F (t : ℂ)).im = 0)
    (hg : ∀ t : ℝ, (t : ℂ) ∈ Ω → deriv (fun y : ℝ ↦ imagPart F t y) 0 = g t)
    (hx : (x : ℂ) ∈ Ω) :
    imagPart F x 0 = 0 ∧
    deriv (fun t : ℝ ↦ realPart F t 0) x = g x ∧
    deriv F (x : ℂ) = (g x : ℂ) ∧
    Tendsto (fun h : ℝ ↦ (F ((x : ℂ) + (h : ℂ) * Complex.I)).im / h) (𝓝[>] 0) (𝓝 (g x)) ∧
    Tendsto (fun h : ℝ ↦ (F ((x : ℂ) + (h : ℂ) * Complex.I)).im / h) (𝓝[≠] 0) (𝓝 (g x)) ∧
    Tendsto (fun h : ℝ ↦ (((F ((x : ℂ) + (h : ℂ) * Complex.I)).im / h : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 (g x : ℂ)) := by
  obtain ⟨hV0, him, _, hcr, htend_u, _, htend_c⟩ :=
    complexStep_eq_of_cauchyRiemann hΩ hF hreal hx
  have hgx : deriv (fun t : ℝ ↦ realPart F t 0) x = g x := hcr.trans (hg x hx)
  have hFx : DifferentiableAt ℂ F ((x : ℂ) + (0 : ℝ) * Complex.I) := by
    simpa using hF.differentiableAt (hΩ.mem_nhds hx)
  have hre : (deriv F (x : ℂ)).re = g x := by
    have h1 := (cauchyRiemann_x_y hFx).2.2.1
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at h1
    exact h1.trans hgx
  have hderiv : deriv F (x : ℂ) = (g x : ℂ) := Complex.ext hre (by simpa using him)
  have htend_ne : Tendsto (fun h : ℝ ↦ (F ((x : ℂ) + (h : ℂ) * Complex.I)).im / h)
      (𝓝[≠] 0) (𝓝 (g x)) := by simpa only [hgx] using htend_u
  have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) := nhdsWithin_mono 0 fun _ hz ↦ ne_of_gt hz
  exact ⟨hV0, hgx, hderiv, htend_ne.mono_left hle, htend_ne,
    by simpa only [hderiv] using htend_c.mono_left hle⟩

/-- Uniqueness for the compatible holomorphic Cauchy problem: if `Ω ⊆ ℂ` is open and connected,
`F₁` and `F₂` are holomorphic on `Ω`, real-valued on `Ω ∩ ℝ`, and share the same normal Cauchy
datum `∂_y V₁(t, 0) = ∂_y V₂(t, 0)` on a nonempty open real interval `(a, b) ⊆ Ω ∩ ℝ`, then
`F₁ = F₂ + C` on `Ω` for some real constant `C : ℝ`. -/
theorem eq_add_const_of_cauchy_data {F₁ F₂ : ℂ → ℂ} {Ω : Set ℂ} {a b : ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsPreconnected Ω)
    (hF₁ : DifferentiableOn ℂ F₁ Ω) (hF₂ : DifferentiableOn ℂ F₂ Ω)
    (hreal₁ : ∀ t : ℝ, (t : ℂ) ∈ Ω → (F₁ (t : ℂ)).im = 0)
    (hreal₂ : ∀ t : ℝ, (t : ℂ) ∈ Ω → (F₂ (t : ℂ)).im = 0)
    (hab : a < b) (hIoo : ∀ t ∈ Ioo a b, (t : ℂ) ∈ Ω)
    (hdata : ∀ t ∈ Ioo a b,
      deriv (fun y : ℝ ↦ imagPart F₁ t y) 0 = deriv (fun y : ℝ ↦ imagPart F₂ t y) 0) :
    ∃ C : ℝ, ∀ z ∈ Ω, F₁ z = F₂ z + (C : ℂ) := by
  let G : ℂ → ℂ := fun z ↦ F₁ z - F₂ z
  have hG : DifferentiableOn ℂ G Ω := hF₁.sub hF₂
  have hG_an : AnalyticOnNhd ℂ (deriv G) Ω := (hG.analyticOnNhd hΩ_open).deriv
  have hderiv_zero_Ioo : ∀ t ∈ Ioo a b, deriv G (t : ℂ) = 0 := by
    intro t ht
    have hmem : (t : ℂ) ∈ Ω := hIoo t ht
    have him₁ := (complexStep_eq_of_cauchyRiemann hΩ_open hF₁ hreal₁ hmem).2.1
    have him₂ := (complexStep_eq_of_cauchyRiemann hΩ_open hF₂ hreal₂ hmem).2.1
    have hF₁d : DifferentiableAt ℂ F₁ (t : ℂ) := hF₁.differentiableAt (hΩ_open.mem_nhds hmem)
    have hF₂d : DifferentiableAt ℂ F₂ (t : ℂ) := hF₂.differentiableAt (hΩ_open.mem_nhds hmem)
    have hre₁ : (deriv F₁ (t : ℂ)).re = deriv (fun y : ℝ ↦ imagPart F₁ t y) 0 := by
      simpa using (hasDerivAt_imagPart_snd (y := 0) (by simpa using hF₁d)).deriv.symm
    have hre₂ : (deriv F₂ (t : ℂ)).re = deriv (fun y : ℝ ↦ imagPart F₂ t y) 0 := by
      simpa using (hasDerivAt_imagPart_snd (y := 0) (by simpa using hF₂d)).deriv.symm
    have hdeq : deriv F₁ (t : ℂ) = deriv F₂ (t : ℂ) :=
      Complex.ext (hre₁.trans ((hdata t ht).trans hre₂.symm)) (him₁.trans him₂.symm)
    have hsub : deriv G (t : ℂ) = deriv F₁ (t : ℂ) - deriv F₂ (t : ℂ) :=
      (hF₁d.hasDerivAt.sub hF₂d.hasDerivAt).deriv
    rw [hsub, hdeq, sub_self]
  let t₀ : ℝ := (a + b) / 2
  have ht₀ : t₀ ∈ Ioo a b := ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
  have hfreq : ∃ᶠ z in 𝓝[≠] (t₀ : ℂ), deriv G z = 0 := by
    rw [Filter.frequently_iff]
    intro U hU
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hU
    rcases hU with ⟨V, hV, hVU⟩
    have hpre : Complex.ofReal ⁻¹' V ∩ Ioo a b ∈ 𝓝 t₀ :=
      Filter.inter_mem ((Complex.continuous_ofReal.continuousAt (x := t₀)).preimage_mem_nhds hV)
        (isOpen_Ioo.mem_nhds ht₀)
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hpre
    obtain ⟨ht_V, ht_Ioo⟩ := hball (by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ_pos)]
      linarith : t₀ + δ / 2 ∈ Metric.ball t₀ δ)
    have ht_ne : ((t₀ + δ / 2 : ℝ) : ℂ) ≠ (t₀ : ℂ) :=
      fun heq ↦ by linarith [Complex.ofReal_injective heq]
    exact ⟨_, hVU ⟨ht_V, ht_ne⟩, hderiv_zero_Ioo _ ht_Ioo⟩
  have hderiv_zero : EqOn (deriv G) 0 Ω :=
    hG_an.eqOn_zero_of_preconnected_of_frequently_eq_zero hΩ_conn (hIoo t₀ ht₀) hfreq
  obtain ⟨c, hc⟩ := hΩ_open.exists_is_const_of_deriv_eq_zero hΩ_conn hG hderiv_zero
  have hc_im : c.im = 0 := by
    have hmem : (t₀ : ℂ) ∈ Ω := hIoo t₀ ht₀
    have hct := congrArg Complex.im (hc (t₀ : ℂ) hmem)
    simp only [G, Complex.sub_im, hreal₁ t₀ hmem, hreal₂ t₀ hmem, sub_self] at hct
    exact hct.symm
  refine ⟨c.re, fun z hz ↦ ?_⟩
  have hGz : F₁ z - F₂ z = c := hc z hz
  have hc_eq : c = (c.re : ℂ) := Complex.ext rfl hc_im
  rw [sub_eq_iff_eq_add, add_comm, hc_eq] at hGz
  exact hGz

end Papers.arxiv_2608_17924
