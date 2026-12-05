module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Lesniewski, "Consistent histories
   and the ultrametric on infinite tensor products", arXiv:2609.37375 (v1),
   https://arxiv.org/abs/2609.37375. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The Cosine-Power Estimate (Lemma 2.2 and Appendix A)

This module formalizes Lemma 2.2 and Appendix A
(`app:cosine-power`) of Andrew Lesniewski, *"Consistent histories and the ultrametric on infinite
tensor products of Hilbert spaces"* (`arXiv:2609.37375v1`):

$$(1 - e^{-1}) \min\Bigl(1, \frac{p x^2}{2}\Bigr) \le 1 - (\cos x)^p \le
\min\Bigl(1, \frac{p x^2}{2}\Bigr) \qquad (p \ge 1,\ |x| \le \pi / 2),$$

together with optimality of both constants $1 - e^{-1}$ and $1$.
-/

@[expose] public section

namespace Papers.arxiv_2609_37375

open Filter Set
open scoped Real Topology

/-- For all $x \in \mathbb{R}$, $1 - \cos x \le x^2 / 2$. -/
private theorem one_sub_cos_le_half_sq (x : ℝ) : 1 - Real.cos x ≤ x ^ 2 / 2 := by
  linarith [Real.one_sub_sq_div_two_le_cos (x := x)]

/-- For $|x| \le \pi / 2$, $0 \le \cos x$. -/
theorem cos_nonneg_of_abs_le_pi_div_two {x : ℝ} (hx : |x| ≤ Real.pi / 2) :
    0 ≤ Real.cos x := by
  rw [abs_le] at hx
  exact Real.cos_nonneg_of_mem_Icc hx

/-- Bernoulli's inequality applied to $t = \cos x$ for $p \ge 1$ and $|x| \le \pi / 2$:
$1 - p (1 - \cos x) \le (\cos x)^p$. -/
theorem cos_rpow_ge_one_sub {p x : ℝ} (hp : 1 ≤ p) (hx : |x| ≤ Real.pi / 2) :
    1 - p * (1 - Real.cos x) ≤ (Real.cos x) ^ p := by
  have hcos : 0 ≤ Real.cos x := cos_nonneg_of_abs_le_pi_div_two hx
  have hs : -1 ≤ Real.cos x - 1 := by linarith
  have hbern := one_add_mul_self_le_rpow_one_add hs hp
  have h1 : 1 + (Real.cos x - 1) = Real.cos x := by ring
  have h2 : 1 + p * (Real.cos x - 1) = 1 - p * (1 - Real.cos x) := by ring
  rwa [h1, h2] at hbern

/-- Gaussian upper bound on cosine: for $|x| \le \pi / 2$, $\cos x \le e^{-x^2 / 2}$. -/
theorem cos_le_exp_neg_half_sq {x : ℝ} (hx : |x| ≤ Real.pi / 2) :
    Real.cos x ≤ Real.exp (-(x ^ 2 / 2)) := by
  suffices hpos : ∀ {y : ℝ}, 0 ≤ y → y ≤ Real.pi / 2 →
      Real.cos y ≤ Real.exp (-(y ^ 2 / 2)) by
    have habs : |x| ≤ Real.pi / 2 := hx
    have h0 : 0 ≤ |x| := abs_nonneg x
    have h := hpos h0 habs
    simpa [Real.cos_abs, sq_abs] using h
  intro y hy0 hypi
  let g : ℝ → ℝ := fun t => Real.exp (t ^ 2 / 2) * Real.cos t
  have hg_deriv : ∀ t : ℝ,
      HasDerivAt g (Real.exp (t ^ 2 / 2) * (t * Real.cos t - Real.sin t)) t := by
    intro t
    have h1 : HasDerivAt (fun u : ℝ => u ^ 2 / 2) t t := by
      convert (hasDerivAt_pow 2 t).div_const 2 using 1
      ring
    have h2 : HasDerivAt (fun u : ℝ => Real.exp (u ^ 2 / 2)) (Real.exp (t ^ 2 / 2) * t) t :=
      h1.exp
    have h3 : HasDerivAt Real.cos (-Real.sin t) t := Real.hasDerivAt_cos t
    convert h2.mul h3 using 1
    ring
  have hg_anti : AntitoneOn g (Icc 0 (Real.pi / 2)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 (Real.pi / 2))
    · exact fun t _ => (hg_deriv t).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (hg_deriv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hg_deriv t).deriv]
      have hcos_pos : 0 < Real.cos t :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
      have htan : t < Real.tan t := Real.lt_tan ht.1 ht.2
      rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hcos_pos] at htan
      have hexp_pos : 0 ≤ Real.exp (t ^ 2 / 2) := (Real.exp_pos _).le
      exact mul_nonpos_of_nonneg_of_nonpos hexp_pos (by linarith)
  have hle : g y ≤ g 0 :=
    hg_anti ⟨le_rfl, by positivity⟩ ⟨hy0, hypi⟩ hy0
  have hg0 : g 0 = 1 := by simp [g]
  rw [hg0] at hle
  have hexp : 0 < Real.exp (-(y ^ 2 / 2)) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_left hle hexp.le
  calc
    Real.cos y = Real.exp (-(y ^ 2 / 2)) * g y := by
      dsimp [g]
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-(y ^ 2 / 2)) * 1 := hmul
    _ = Real.exp (-(y ^ 2 / 2)) := mul_one _

/-- Sharp piecewise-linear lower bound for $1 - e^{-v}$ on $[0, \infty)$:
$(1 - e^{-1}) \min(1, v) \le 1 - e^{-v}$ for $v \ge 0$. -/
theorem one_sub_exp_neg_ge {v : ℝ} (hv : 0 ≤ v) :
    (1 - Real.exp (-1)) * min 1 v ≤ 1 - Real.exp (-v) := by
  rcases le_total 1 v with hv1 | hv1
  · rw [min_eq_left hv1, mul_one]
    have hexp : Real.exp (-v) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    linarith
  · rw [min_eq_right hv1]
    have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ))
      (Set.mem_univ (-1 : ℝ)) (by linarith : 0 ≤ 1 - v) hv (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
    have harg : v * (-1 : ℝ) = -v := by ring
    rw [harg] at hconv
    linarith

/-- **Cosine-power estimate**:
For $p \ge 1$ and $|x| \le \pi / 2$,
$$(1 - e^{-1}) \min\Bigl(1, \frac{p x^2}{2}\Bigr) \le 1 - (\cos x)^p \le
\min\Bigl(1, \frac{p x^2}{2}\Bigr).$$ -/
theorem cosine_power_estimate {p x : ℝ} (hp : 1 ≤ p) (hx : |x| ≤ Real.pi / 2) :
    (1 - Real.exp (-1)) * min 1 (p * x ^ 2 / 2) ≤ 1 - (Real.cos x) ^ p ∧
      1 - (Real.cos x) ^ p ≤ min 1 (p * x ^ 2 / 2) := by
  have hcos_nn : 0 ≤ Real.cos x := cos_nonneg_of_abs_le_pi_div_two hx
  have hp_nn : 0 ≤ p := by linarith
  constructor
  · have h1 : (Real.cos x) ^ p ≤ (Real.exp (-(x ^ 2 / 2))) ^ p :=
      Real.rpow_le_rpow hcos_nn (cos_le_exp_neg_half_sq hx) hp_nn
    have h2 : (Real.exp (-(x ^ 2 / 2))) ^ p = Real.exp (-(p * x ^ 2 / 2)) := by
      rw [← Real.exp_mul]
      congr 1
      ring
    rw [h2] at h1
    have hv : 0 ≤ p * x ^ 2 / 2 := by positivity
    have h3 := one_sub_exp_neg_ge hv
    linarith
  · refine le_min ?_ ?_
    · have hrpow_nn : 0 ≤ (Real.cos x) ^ p := Real.rpow_nonneg hcos_nn p
      linarith
    · have h1 := cos_rpow_ge_one_sub hp hx
      have h2 := mul_le_mul_of_nonneg_left (one_sub_cos_le_half_sq x) hp_nn
      linarith

/-- Optimality of the upper constant $1$ in the cosine-power estimate: any constant $c$ satisfying
$1 - \cos x \le c \min(1, x^2 / 2)$ for all $|x| \le \pi / 2$ satisfies $1 \le c$. -/
theorem cosine_power_upper_const_optimal {c : ℝ}
    (hc : ∀ x : ℝ, |x| ≤ Real.pi / 2 → 1 - Real.cos x ≤ c * min 1 (x ^ 2 / 2)) :
    1 ≤ c := by
  by_contra hlt
  push Not at hlt
  let x : ℝ := min 1 (Real.sqrt (6 * (1 - c)))
  have hx_pos : 0 < x := by
    apply lt_min zero_lt_one
    apply Real.sqrt_pos.mpr
    linarith
  have hx_le_one : x ≤ 1 := min_le_left _ _
  have hx_abs : |x| ≤ Real.pi / 2 := by
    rw [abs_of_pos hx_pos]
    linarith [Real.two_le_pi]
  have hmin : min 1 (x ^ 2 / 2) = x ^ 2 / 2 := by
    apply min_eq_right
    have : x ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ hx_pos.le hx_le_one 2
    linarith
  have hcos : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
    have := Real.sin_sq_eq_half_sub (x / 2)
    ring_nf at this ⊢
    linarith
  have hsin : x / 2 - (x / 2) ^ 3 / 6 ≤ Real.sin (x / 2) :=
    Real.sin_ge_sub_cube (by positivity)
  have hsub_pos : 0 ≤ x / 2 - (x / 2) ^ 3 / 6 := by
    have hx3 : x ^ 3 ≤ x := by
      calc
        x ^ 3 = x * x ^ 2 := by ring
        _ ≤ x * 1 ^ 2 := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hx_pos.le hx_le_one 2) hx_pos.le
        _ = x := by ring
    linarith
  have hsin_sq : (x / 2 - (x / 2) ^ 3 / 6) ^ 2 ≤ Real.sin (x / 2) ^ 2 :=
    pow_le_pow_left₀ hsub_pos hsin 2
  have hlower : (x ^ 2 / 2) * (1 - x ^ 2 / 12) ≤ 1 - Real.cos x := by
    rw [hcos]
    have hnonneg : 0 ≤ (x ^ 2 / 2) * (x ^ 4 / 576) := by positivity
    calc
      (x ^ 2 / 2) * (1 - x ^ 2 / 12)
        ≤ (x ^ 2 / 2) * (1 - x ^ 2 / 12) + (x ^ 2 / 2) * (x ^ 4 / 576) :=
          le_add_of_nonneg_right hnonneg
      _ = 2 * (x / 2 - (x / 2) ^ 3 / 6) ^ 2 := by ring
      _ ≤ 2 * Real.sin (x / 2) ^ 2 := by linarith
  have hupper := hc x hx_abs
  rw [hmin] at hupper
  have hx2_pos : 0 < x ^ 2 / 2 := by positivity
  have hle_c : 1 - x ^ 2 / 12 ≤ c := by
    have := le_trans hlower hupper
    rwa [mul_comm c, mul_le_mul_iff_right₀ hx2_pos] at this
  have hx_sq : x ^ 2 ≤ 6 * (1 - c) := by
    have hle : x ≤ Real.sqrt (6 * (1 - c)) := min_le_right _ _
    calc
      x ^ 2 ≤ (Real.sqrt (6 * (1 - c))) ^ 2 := pow_le_pow_left₀ hx_pos.le hle 2
      _ = 6 * (1 - c) := Real.sq_sqrt (by linarith)
  linarith

/-- As $x \to 0$ with $x \neq 0$ and $p = 2 / x^2$, $(\cos x)^{2 / x^2} \to e^{-1}$. -/
theorem tendsto_cos_rpow_two_div_sq :
    Tendsto (fun x : ℝ => (Real.cos x) ^ (2 / x ^ 2)) (𝓝[≠] 0) (𝓝 (Real.exp (-1))) := by
  have hlower_tendsto :
      Tendsto (fun x : ℝ => Real.exp (-(1 / (1 - x ^ 2 / 2)))) (𝓝[≠] 0) (𝓝 (Real.exp (-1))) := by
    have hcont : ContinuousAt (fun x : ℝ => Real.exp (-(1 / (1 - x ^ 2 / 2)))) 0 := by
      refine Real.continuous_exp.continuousAt.comp
        (ContinuousAt.neg (ContinuousAt.div continuousAt_const ?_ ?_))
      · exact continuousAt_const.sub ((continuousAt_id.pow 2).div_const 2)
      · norm_num
    have h0 : Real.exp (-(1 / (1 - (0 : ℝ) ^ 2 / 2))) = Real.exp (-1) := by norm_num
    rw [← h0]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_tendsto tendsto_const_nhds ?_ ?_
  · rw [eventually_nhdsWithin_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with x hx_ball hx_ne
    rw [mem_compl_singleton_iff] at hx_ne
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hx_ball
    have hx_sq_pos : 0 < x ^ 2 := sq_pos_of_ne_zero hx_ne
    have hx_sq_lt : x ^ 2 < 1 := by
      rw [← sq_abs]
      exact pow_lt_one₀ (abs_nonneg x) hx_ball two_ne_zero
    have ht_pos : 0 < 1 - x ^ 2 / 2 := by linarith
    have hexp_bound : Real.exp (-((x ^ 2 / 2) / (1 - x ^ 2 / 2))) ≤ 1 - x ^ 2 / 2 := by
      have h1 := Real.add_one_le_exp ((x ^ 2 / 2) / (1 - x ^ 2 / 2))
      have h2 : (x ^ 2 / 2) / (1 - x ^ 2 / 2) + 1 = (1 - x ^ 2 / 2)⁻¹ := by
        rw [div_add_one ht_pos.ne', add_sub_cancel, one_div]
      rw [h2] at h1
      have h3 := inv_anti₀ (inv_pos.mpr ht_pos) h1
      rwa [inv_inv, ← Real.exp_neg] at h3
    have hcos_ge : Real.exp (-((x ^ 2 / 2) / (1 - x ^ 2 / 2))) ≤ Real.cos x :=
      hexp_bound.trans (Real.one_sub_sq_div_two_le_cos (x := x))
    have hrpow := Real.rpow_le_rpow (Real.exp_pos _).le hcos_ge (by positivity : 0 ≤ 2 / x ^ 2)
    have hexp_eq :
        (Real.exp (-((x ^ 2 / 2) / (1 - x ^ 2 / 2)))) ^ (2 / x ^ 2) =
          Real.exp (-(1 / (1 - x ^ 2 / 2))) := by
      rw [← Real.exp_mul]
      congr 1
      have : x ^ 2 ≠ 0 := hx_sq_pos.ne'
      field_simp
    rwa [hexp_eq] at hrpow
  · rw [eventually_nhdsWithin_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with x hx_ball hx_ne
    rw [mem_compl_singleton_iff] at hx_ne
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hx_ball
    have hx_pi : |x| ≤ Real.pi / 2 := by linarith [Real.two_le_pi]
    have hcos_nn : 0 ≤ Real.cos x := cos_nonneg_of_abs_le_pi_div_two hx_pi
    have hrpow := Real.rpow_le_rpow hcos_nn (cos_le_exp_neg_half_sq hx_pi)
      (by positivity : 0 ≤ 2 / x ^ 2)
    have hexp_eq : (Real.exp (-(x ^ 2 / 2))) ^ (2 / x ^ 2) = Real.exp (-1) := by
      rw [← Real.exp_mul]
      congr 1
      have : x ^ 2 ≠ 0 := pow_ne_zero 2 hx_ne
      field_simp
    rwa [hexp_eq] at hrpow

/-- Along $p = 2 / x^2$ as $x \to 0$ ($x \neq 0$), the ratio
$(1 - (\cos x)^p) / \min(1, p x^2 / 2)$ tends to $1 - e^{-1}$. -/
theorem tendsto_cosine_power_lower_ratio :
    Tendsto (fun x : ℝ =>
      (1 - (Real.cos x) ^ (2 / x ^ 2)) / min 1 ((2 / x ^ 2) * x ^ 2 / 2))
      (𝓝[≠] 0) (𝓝 (1 - Real.exp (-1))) := by
  have h1 : Tendsto (fun x : ℝ => 1 - (Real.cos x) ^ (2 / x ^ 2))
      (𝓝[≠] 0) (𝓝 (1 - Real.exp (-1))) :=
    tendsto_const_nhds.sub tendsto_cos_rpow_two_div_sq
  refine h1.congr' ?_
  rw [eventuallyEq_nhdsWithin_iff]
  filter_upwards with x hx_ne
  rw [mem_compl_singleton_iff] at hx_ne
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx_ne
  have hmul : (2 / x ^ 2) * x ^ 2 / 2 = 1 := by field_simp
  simp [hmul]

/-- Optimality of the lower constant $1 - e^{-1}$ in the cosine-power estimate: any constant $c$
satisfying $c \min(1, p x^2 / 2) \le 1 - (\cos x)^p$ for all $p \ge 1$ and $|x| \le \pi / 2$
satisfies $c \le 1 - e^{-1}$. -/
theorem cosine_power_lower_const_optimal {c : ℝ}
    (hc : ∀ p x : ℝ, 1 ≤ p → |x| ≤ Real.pi / 2 →
      c * min 1 (p * x ^ 2 / 2) ≤ 1 - (Real.cos x) ^ p) :
    c ≤ 1 - Real.exp (-1) := by
  have hev : ∀ᶠ x : ℝ in 𝓝[≠] 0,
      c ≤ (1 - (Real.cos x) ^ (2 / x ^ 2)) / min 1 ((2 / x ^ 2) * x ^ 2 / 2) := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with x hx_ball hx_ne
    rw [mem_compl_singleton_iff] at hx_ne
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hx_ball
    have hx2_pos : 0 < x ^ 2 := sq_pos_of_ne_zero hx_ne
    have hx2_le : x ^ 2 ≤ 1 := by
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg x) hx_ball.le
    have hp : 1 ≤ 2 / x ^ 2 := by
      rw [one_le_div hx2_pos]
      linarith
    have hx_pi : |x| ≤ Real.pi / 2 := by linarith [Real.two_le_pi]
    have hmul : (2 / x ^ 2) * x ^ 2 / 2 = 1 := by
      have : x ^ 2 ≠ 0 := hx2_pos.ne'
      field_simp
    have h := hc (2 / x ^ 2) x hp hx_pi
    simpa [hmul] using h
  exact le_of_tendsto_of_tendsto tendsto_const_nhds tendsto_cosine_power_lower_ratio hev

end Papers.arxiv_2609_37375
