module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillermo Federico Umbricht, Diana Rubio,
   "Regularization operators for identifying the unknown source in the time-fractional
   convection-diffusion-reaction equation", arXiv:2604.03055 (v1),
   https://arxiv.org/abs/2604.03055, DOI: https://doi.org/10.1016/j.jco.2025.102013. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2604_03055.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Appendix Inequalities and Inverse Source Symbol Estimates

This module establishes the complex-analytic and real-calculus inequalities from the appendix of
`arXiv:2604.03055v1`, together with the principal-branch representation of $(i\xi)^\alpha$,
algebraic and continuity properties of the characteristic symbols $z(\xi)$, $h(\xi)$, and
$\Lambda(\xi)$, the pure-diffusion specialization, and the two-sided asymptotic bounds and
high-frequency divergence of the inverse source symbol $\Lambda(\xi)$ under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2604.03055».norm_inv_one_sub_cexp_neg_le`,
  `Papers.«arxiv-2604.03055».re_cpow_half_eq`,
  `Papers.«arxiv-2604.03055».sqrt_re_le_re_cpow_half`: complex exponential denominator estimate
  and principal square-root real-part lower bound on the open right half-plane.
* `Papers.«arxiv-2604.03055».auxPiecewiseG`,
  `Papers.«arxiv-2604.03055».strictMonoOn_auxPiecewiseG`,
  `Papers.«arxiv-2604.03055».strictAntiOn_auxPiecewiseG`,
  `Papers.«arxiv-2604.03055».auxPiecewiseG_lt_two`,
  `Papers.«arxiv-2604.03055».inv_one_sub_rexp_neg_lt_two_mul_max`: piecewise real auxiliary
  function $g(x)$ on $(0, \infty)$, its monotonicity regimes, sharp bound at $x = 1$, strict
  upper bound $g(x) < 2$, and consequence for $(1 - e^{-N})^{-1}$.
* `Papers.«arxiv-2604.03055».cpow_I_mul_ofReal_of_nonneg`,
  `Papers.«arxiv-2604.03055».cpow_I_mul_ofReal_of_neg`,
  `Papers.«arxiv-2604.03055».charRootH_quad_eq`,
  `Papers.«arxiv-2604.03055».spatialDecayN_le_re_charRootH_mul`,
  `Papers.«arxiv-2604.03055».continuous_invSourceSymbol`,
  `Papers.«arxiv-2604.03055».invSourceSymbol_special_case`: principal-branch trigonometric form
  of $(i\xi)^\alpha$, characteristic quadratic identity, positivity and continuity of the
  frequency symbols, and pure-diffusion specialization at $x_0 = \omega = 1$, $\beta = \nu = 0$.
* `Papers.«arxiv-2604.03055».norm_invSourceSymbol_bounds`,
  `Papers.«arxiv-2604.03055».norm_invSourceSymbol_le`,
  `Papers.«arxiv-2604.03055».half_abs_rpow_le_norm_invSourceSymbol`,
  `Papers.«arxiv-2604.03055».tendsto_norm_invSourceSymbol_cocompact`: two-sided modulus bounds
  and high-frequency divergence $|\Lambda(\xi)| \to \infty$ as $|\xi| \to \infty$.

## Source correspondence

* `Paper_GU_DR_17DIC2025.tex` (`arXiv:2604.03055v1`):
  * Appendix A, `\label{lemma1}` (lines 1303--1330): `norm_one_sub_cexp_neg_sq`,
    `one_sub_rexp_neg_le_norm_one_sub_cexp_neg`, `one_sub_cexp_neg_ne_zero`,
    `norm_inv_one_sub_cexp_neg_le`, `re_cpow_half_eq`, `sqrt_re_le_re_cpow_half`.
  * Appendix A, `\label{lemma2}` (lines 1332--1367): `auxPiecewiseG`,
    `strictMonoOn_auxPiecewiseG`, `strictAntiOn_auxPiecewiseG`, `auxPiecewiseG_le_at_one`,
    `one_div_one_sub_exp_neg_one_lt_two`, `auxPiecewiseG_lt_two`,
    `inv_one_sub_rexp_neg_le_const_mul_max`, `inv_one_sub_rexp_neg_lt_two_mul_max`.
  * Section 2.2, Remark 1 (lines 439--441) and Section 2.3, `\label{lim}`, `\label{i_xi_alpha}`
    (lines 466--486): `cpow_I_mul_ofReal_of_nonneg`, `cpow_I_mul_ofReal_of_neg`,
    `freqZ_special_case`, `charRootH_special_case`, `invSourceSymbol_special_case`,
    `half_abs_rpow_le_norm_invSourceSymbol`, `tendsto_norm_invSourceSymbol_cocompact`.
  * Section 2.3, Proposition 1, `\label{D_ineq}` (lines 491--530):
    `norm_invSourceSymbol_bounds`, `norm_invSourceSymbol_le`.
-/

public section
noncomputable section

namespace Papers.arxiv_2604_03055

open MeasureTheory Real Set Filter Complex
open scoped Topology

/-! ### Complex Exponential and Principal Square-Root Bounds -/

/-- Euler-formula expansion of $|1 - e^{-z}|^2$ in terms of $\mathrm{Re}(z)$ and
$\mathrm{Im}(z)$. -/
theorem norm_one_sub_cexp_neg_sq {z : ℂ} :
    ‖1 - Complex.exp (-z)‖ ^ 2 =
      (1 - Real.exp (-z.re)) ^ 2 + 2 * Real.exp (-z.re) * (1 - Real.cos z.im) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [sub_re, one_re, exp_re, neg_re, Real.cos_neg, sub_im, one_im, exp_im, neg_im,
    Real.sin_neg, zero_sub, mul_neg, neg_neg]
  have htrig : Real.cos z.im ^ 2 + Real.sin z.im ^ 2 = 1 := Real.cos_sq_add_sin_sq z.im
  linear_combination Real.exp (-z.re) ^ 2 * htrig

/-- For $\mathrm{Re}(z) > 0$, the modulus $|1 - e^{-z}|$ is bounded below by the positive quantity
$1 - e^{-\mathrm{Re}(z)}$. -/
theorem one_sub_rexp_neg_le_norm_one_sub_cexp_neg {z : ℂ} (hz : 0 < z.re) :
    1 - Real.exp (-z.re) ≤ ‖1 - Complex.exp (-z)‖ := by
  have hpos : 0 < 1 - Real.exp (-z.re) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hz))
  have hcos : 0 ≤ 1 - Real.cos z.im := sub_nonneg.mpr (Real.cos_le_one z.im)
  have hsq : (1 - Real.exp (-z.re)) ^ 2 ≤ ‖1 - Complex.exp (-z)‖ ^ 2 := by
    rw [norm_one_sub_cexp_neg_sq]
    have hexp : 0 ≤ 2 * Real.exp (-z.re) * (1 - Real.cos z.im) := by positivity
    linarith
  rw [← Real.sqrt_sq hpos.le, ← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt hsq

/-- For $\mathrm{Re}(z) > 0$, the denominator $1 - e^{-z}$ is nonzero. -/
theorem one_sub_cexp_neg_ne_zero {z : ℂ} (hz : 0 < z.re) :
    1 - Complex.exp (-z) ≠ 0 := by
  have hpos : 0 < 1 - Real.exp (-z.re) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hz))
  exact norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le hpos
    (one_sub_rexp_neg_le_norm_one_sub_cexp_neg hz)))

/-- Upper bound on the modulus of $(1 - e^{-z})^{-1}$ for $\mathrm{Re}(z) > 0$. -/
theorem norm_inv_one_sub_cexp_neg_le {z : ℂ} (hz : 0 < z.re) :
    ‖1 / (1 - Complex.exp (-z))‖ ≤ 1 / (1 - Real.exp (-z.re)) := by
  rw [norm_div, norm_one]
  have hpos : 0 < 1 - Real.exp (-z.re) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hz))
  exact one_div_le_one_div_of_le hpos (one_sub_rexp_neg_le_norm_one_sub_cexp_neg hz)

private theorem cpow_half_sq (z : ℂ) : (z ^ (1 / 2 : ℂ)) ^ 2 = z := by
  rw [show (1 / 2 : ℂ) = ((2 : ℕ) : ℂ)⁻¹ by norm_num]
  exact Complex.cpow_nat_inv_pow z two_ne_zero

private theorem re_cpow_half_nonneg (z : ℂ) : 0 ≤ (z ^ (1 / 2 : ℂ)).re := by
  by_cases hz : z = 0
  · subst hz; rw [Complex.zero_cpow (by norm_num)]; simp
  · rw [Complex.cpow_def_of_ne_zero hz, Complex.exp_re]
    have him : (Complex.log z * (1 / 2 : ℂ)).im = z.arg / 2 := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring]
      simp [Complex.mul_im, Complex.log_im]
      ring
    rw [him]
    have hcos : 0 ≤ Real.cos (z.arg / 2) :=
      Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [Complex.neg_pi_lt_arg z], by linarith [Complex.arg_le_pi z]⟩
    positivity

private theorem re_cpow_half_sq_eq (z : ℂ) :
    ((z ^ (1 / 2 : ℂ)).re) ^ 2 = (z.re + ‖z‖) / 2 := by
  set w : ℂ := z ^ (1 / 2 : ℂ)
  have hw_sq : w ^ 2 = z := cpow_half_sq z
  have hre : w.re ^ 2 - w.im ^ 2 = z.re := by
    simpa [sq, Complex.mul_re] using congrArg Complex.re hw_sq
  have hnorm : w.re ^ 2 + w.im ^ 2 = ‖z‖ := by
    have h : ‖w ^ 2‖ = ‖z‖ := congrArg norm hw_sq
    rw [norm_pow, Complex.sq_norm, Complex.normSq_apply] at h
    linarith
  linarith

/-- Explicit formula for the real part of the principal square root $z^{1/2}$ when
$\mathrm{Re}(z) > 0$. -/
theorem re_cpow_half_eq {z : ℂ} (hz : 0 < z.re) :
    (z ^ (1 / 2 : ℂ)).re = √((z.re + ‖z‖) / 2) := by
  have hz_ne : z ≠ 0 := by intro h; simp [h] at hz
  have hnonneg : 0 ≤ (z ^ (1 / 2 : ℂ)).re := by
    rw [Complex.cpow_def_of_ne_zero hz_ne, Complex.exp_re]
    have him : (Complex.log z * (1 / 2 : ℂ)).im = z.arg / 2 := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring]
      simp [Complex.mul_im, Complex.log_im]
      ring
    rw [him]
    have hcos : 0 ≤ Real.cos (z.arg / 2) :=
      Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [Complex.neg_pi_lt_arg z], by linarith [Complex.arg_le_pi z]⟩
    positivity
  rw [← re_cpow_half_sq_eq z, Real.sqrt_sq hnonneg]

/-- For $\mathrm{Re}(z) \ge 0$, the real part of the principal square root satisfies
$\sqrt{\mathrm{Re}(z)} \le \mathrm{Re}(z^{1/2})$. -/
theorem sqrt_re_le_re_cpow_half_of_nonneg {z : ℂ} (hz : 0 ≤ z.re) :
    √z.re ≤ (z ^ (1 / 2 : ℂ)).re := by
  have hle : z.re ≤ ‖z‖ := (le_abs_self z.re).trans (Complex.abs_re_le_norm z)
  have hsq : (√z.re) ^ 2 ≤ ((z ^ (1 / 2 : ℂ)).re) ^ 2 := by
    rw [Real.sq_sqrt hz, re_cpow_half_sq_eq]
    linarith
  exact le_of_sq_le_sq hsq (re_cpow_half_nonneg z)

/-- For $\mathrm{Re}(z) > 0$, the real part of the principal square root satisfies
$\sqrt{\mathrm{Re}(z)} \le \mathrm{Re}(z^{1/2})$. -/
theorem sqrt_re_le_re_cpow_half {z : ℂ} (hz : 0 < z.re) :
    √z.re ≤ (z ^ (1 / 2 : ℂ)).re :=
  sqrt_re_le_re_cpow_half_of_nonneg hz.le

/-! ### Piecewise Real Auxiliary Function and Spatial-Decay Multiplier Bound -/

/-- Auxiliary piecewise real function $g(x)$ equal to $x / (1 - e^{-x})$ on $(-\infty, 1)$ and
$1 / (1 - e^{-x})$ on $[1, \infty)$. -/
def auxPiecewiseG (x : ℝ) : ℝ :=
  if x < 1 then x / (1 - Real.exp (-x)) else 1 / (1 - Real.exp (-x))

theorem auxPiecewiseG_def (x : ℝ) :
    auxPiecewiseG x =
      if x < 1 then x / (1 - Real.exp (-x)) else 1 / (1 - Real.exp (-x)) := by
  unfold auxPiecewiseG; rfl

theorem auxPiecewiseG_of_lt_one {x : ℝ} (hx : x < 1) :
    auxPiecewiseG x = x / (1 - Real.exp (-x)) := by
  rw [auxPiecewiseG_def]; split_ifs; rfl

theorem auxPiecewiseG_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    auxPiecewiseG x = 1 / (1 - Real.exp (-x)) := by
  rw [auxPiecewiseG_def]; split_ifs with h
  · exfalso; linarith
  · rfl

private theorem strictMonoOn_div_one_sub_exp_neg :
    StrictMonoOn (fun x : ℝ ↦ x / (1 - Real.exp (-x))) (Ioc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioc 0 1) ?_ ?_
  · refine ContinuousOn.div continuousOn_id (continuousOn_const.sub ?_) fun x hx ↦ ?_
    · exact Real.continuous_exp.comp_continuousOn continuousOn_neg
    · exact ne_of_gt (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx.1)))
  · intro x hx
    rw [interior_Ioc] at hx
    have hden_pos : 0 < 1 - Real.exp (-x) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx.1))
    have hd := (hasDerivAt_id x).div (((hasDerivAt_neg x).exp).const_sub (1 : ℝ)) hden_pos.ne'
    change HasDerivAt (𝕜 := ℝ) (fun y : ℝ ↦ y / (1 - Real.exp (-y))) _ x at hd
    rw [hd.deriv]
    have hexp : x + 1 < Real.exp x := Real.add_one_lt_exp hx.1.ne'
    have hlt : (1 + x) * Real.exp (-x) < 1 := by
      calc
        (1 + x) * Real.exp (-x) = (x + 1) * Real.exp (-x) := by ring
        _ < Real.exp x * Real.exp (-x) := mul_lt_mul_of_pos_right hexp (Real.exp_pos (-x))
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    exact div_pos (by dsimp only [id_eq]; linarith) (sq_pos_of_pos hden_pos)

/-- The auxiliary function $g$ is strictly increasing on $(0, 1)$. -/
theorem strictMonoOn_auxPiecewiseG : StrictMonoOn auxPiecewiseG (Ioo 0 1) :=
  (strictMonoOn_div_one_sub_exp_neg.mono Ioo_subset_Ioc_self).congr fun _ hx ↦
    (auxPiecewiseG_of_lt_one hx.2).symm

/-- The auxiliary function $g$ is strictly decreasing on $[1, \infty)$. -/
theorem strictAntiOn_auxPiecewiseG : StrictAntiOn auxPiecewiseG (Ici 1) := by
  intro x hx y hy hxy
  rw [auxPiecewiseG_of_one_le hx, auxPiecewiseG_of_one_le hy]
  have hx_den : 0 < 1 - Real.exp (-x) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (lt_of_lt_of_le zero_lt_one hx)))
  have hexp : Real.exp (-y) < Real.exp (-x) := Real.exp_lt_exp.mpr (neg_lt_neg hxy)
  exact one_div_lt_one_div_of_lt hx_den (by linarith)

/-- For all $x > 0$, $g(x)$ attains its global maximum $1 / (1 - e^{-1})$ at $x = 1$. -/
theorem auxPiecewiseG_le_at_one {x : ℝ} (hx : 0 < x) :
    auxPiecewiseG x ≤ 1 / (1 - Real.exp (-1)) := by
  rcases lt_or_ge x 1 with hlt | hge
  · rw [auxPiecewiseG_of_lt_one hlt]
    exact (strictMonoOn_div_one_sub_exp_neg ⟨hx, hlt.le⟩ ⟨zero_lt_one, le_rfl⟩ hlt).le
  · have ha := strictAntiOn_auxPiecewiseG.antitoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr hge) hge
    rwa [auxPiecewiseG_of_one_le le_rfl] at ha

/-- Numerical bound $(1 - e^{-1})^{-1} < 2$. -/
theorem one_div_one_sub_exp_neg_one_lt_two : 1 / (1 - Real.exp (-1)) < 2 := by
  have hexp : Real.exp (-1) < 1 / 2 := Real.exp_neg_one_lt_half
  rw [div_lt_iff₀ (by linarith)]
  linarith

/-- For every $x > 0$, the auxiliary piecewise function satisfies $g(x) < 2$. -/
theorem auxPiecewiseG_lt_two {x : ℝ} (hx : 0 < x) : auxPiecewiseG x < 2 :=
  lt_of_le_of_lt (auxPiecewiseG_le_at_one hx) one_div_one_sub_exp_neg_one_lt_two

/-- Sharp constant upper bound on $(1 - e^{-N})^{-1}$ in terms of $\max(1, 1 / N)$ for $N > 0$. -/
theorem inv_one_sub_rexp_neg_le_const_mul_max {N : ℝ} (hN : 0 < N) :
    1 / (1 - Real.exp (-N)) ≤ 1 / (1 - Real.exp (-1)) * max 1 (1 / N) := by
  have hg := auxPiecewiseG_le_at_one hN
  rcases lt_or_ge N 1 with hlt | hge
  · rw [auxPiecewiseG_of_lt_one hlt] at hg
    rw [max_eq_right (one_le_one_div hN hlt.le)]
    have hmul := mul_le_mul_of_nonneg_right hg (one_div_nonneg.mpr hN.le)
    have hEq : N / (1 - Real.exp (-N)) * (1 / N) = 1 / (1 - Real.exp (-N)) := by
      field_simp [hN.ne']
    rwa [hEq] at hmul
  · rw [auxPiecewiseG_of_one_le hge] at hg
    rw [max_eq_left (div_le_one_of_le₀ hge hN.le), mul_one]
    exact hg

/-- Strict upper bound $(1 - e^{-N})^{-1} < 2 \max(1, 1 / N)$ for $N > 0$. -/
theorem inv_one_sub_rexp_neg_lt_two_mul_max {N : ℝ} (hN : 0 < N) :
    1 / (1 - Real.exp (-N)) < 2 * max 1 (1 / N) := by
  have hmax_pos : 0 < max (1 : ℝ) (1 / N) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  exact (inv_one_sub_rexp_neg_le_const_mul_max hN).trans_lt
    (mul_lt_mul_of_pos_right one_div_one_sub_exp_neg_one_lt_two hmax_pos)

/-! ### Principal Branch of $(i\xi)^\alpha$, Symbol Properties, and Pure-Diffusion Case -/

/-- Trigonometric principal-branch formula for $(i\xi)^\alpha$ when $\alpha > 0$ and
$\xi \ge 0$. -/
theorem cpow_I_mul_ofReal_of_nonneg {α ξ : ℝ} (hα : 0 < α) (hξ : 0 ≤ ξ) :
    (Complex.I * (ξ : ℂ)) ^ (α : ℂ) =
      (|ξ| ^ α : ℝ) * (Real.cos (α * Real.pi / 2) + Complex.I * Real.sin (α * Real.pi / 2)) := by
  rcases eq_or_lt_of_le hξ with rfl | hξ_pos
  · simp [Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hα.ne'), Real.zero_rpow hα.ne']
  · have hu_ne : Complex.I * (ξ : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hξ_pos.ne')
    rw [Complex.cpow_def_of_ne_zero hu_ne]
    have harg : (Complex.I * (ξ : ℂ)).arg = Real.pi / 2 := by
      rw [mul_comm, Complex.arg_real_mul Complex.I hξ_pos, Complex.arg_I]
    have hnorm : ‖Complex.I * (ξ : ℂ)‖ = |ξ| := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have habs_pos : 0 < |ξ| := abs_pos.mpr hξ_pos.ne'
    have hre_exp : (Complex.log (Complex.I * (ξ : ℂ)) * (α : ℂ)).re = Real.log |ξ| * α := by
      rw [← hnorm]; simp [Complex.mul_re, Complex.log_re]
    have him_exp : (Complex.log (Complex.I * (ξ : ℂ)) * (α : ℂ)).im = α * Real.pi / 2 := by
      simp [Complex.mul_im, Complex.log_im, harg]; ring
    apply Complex.ext
    · rw [Complex.exp_re, hre_exp, him_exp, ← Real.rpow_def_of_pos habs_pos]
      simp only [mul_re, ofReal_re, ofReal_im, add_re, I_re, I_im, mul_zero, zero_mul, sub_zero,
        add_zero]
    · rw [Complex.exp_im, hre_exp, him_exp, ← Real.rpow_def_of_pos habs_pos]
      simp only [mul_im, ofReal_re, ofReal_im, add_im, I_re, I_im, mul_zero, one_mul, zero_mul,
        add_zero, zero_add]

/-- Trigonometric principal-branch formula for $(i\xi)^\alpha$ when $\alpha > 0$ and $\xi < 0$. -/
theorem cpow_I_mul_ofReal_of_neg {α ξ : ℝ} (hα : 0 < α) (hξ : ξ < 0) :
    (Complex.I * (ξ : ℂ)) ^ (α : ℂ) =
      (|ξ| ^ α : ℝ) * (Real.cos (α * Real.pi / 2) - Complex.I * Real.sin (α * Real.pi / 2)) := by
  have hneg_pos : 0 < -ξ := neg_pos.mpr hξ
  set u : ℂ := Complex.I * ((-ξ : ℝ) : ℂ)
  have hu_conj : starRingEnd ℂ u = Complex.I * (ξ : ℂ) := by simp [u, mul_neg]
  have hu_arg : u.arg ≠ Real.pi := by
    have harg : u.arg = Real.pi / 2 := by
      rw [show u = ((-ξ : ℝ) : ℂ) * Complex.I by simp [u, mul_comm],
        Complex.arg_real_mul Complex.I hneg_pos, Complex.arg_I]
    rw [harg]; linarith [Real.pi_pos]
  have hconj := congrArg (starRingEnd ℂ) (Complex.cpow_conj u (α : ℂ) hu_arg)
  rw [Complex.conj_ofReal, starRingEnd_self_apply] at hconj
  rw [← hu_conj, ← hconj, cpow_I_mul_ofReal_of_nonneg hα hneg_pos.le, abs_neg]
  simp only [map_mul, map_add, conj_ofReal, conj_I, neg_mul, sub_eq_add_neg]

/-- Modulus identity $|(i\xi)^\alpha| = |\xi|^\alpha$ for $\alpha > 0$ and all
$\xi \in \mathbb{R}$. -/
theorem norm_cpow_I_mul_ofReal {α ξ : ℝ} (hα : 0 < α) :
    ‖(Complex.I * (ξ : ℂ)) ^ (α : ℂ)‖ = |ξ| ^ α := by
  rcases le_or_gt 0 ξ with hξ | hξ
  · rw [cpow_I_mul_ofReal_of_nonneg hα hξ, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg ξ) α)]
    have hunit : ‖(Real.cos (α * Real.pi / 2) : ℂ) +
        Complex.I * (Real.sin (α * Real.pi / 2) : ℂ)‖ = 1 := by
      rw [mul_comm Complex.I, Complex.ofReal_cos, Complex.ofReal_sin,
        Complex.norm_cos_add_sin_mul_I]
    rw [hunit, mul_one]
  · rw [cpow_I_mul_ofReal_of_neg hα hξ, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg ξ) α)]
    have hunit : ‖(Real.cos (α * Real.pi / 2) : ℂ) -
        Complex.I * (Real.sin (α * Real.pi / 2) : ℂ)‖ = 1 := by
      have hrewrite :
          (Real.cos (α * Real.pi / 2) : ℂ) - Complex.I * (Real.sin (α * Real.pi / 2) : ℂ) =
            Complex.cos ((-(α * Real.pi / 2) : ℝ) : ℂ) +
              Complex.sin ((-(α * Real.pi / 2) : ℝ) : ℂ) * Complex.I := by
        rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
        push_cast; ring
      rw [hrewrite, Complex.norm_cos_add_sin_mul_I]
    rw [hunit, mul_one]

/-- Explicit real part $\mathrm{Re}((i\xi)^\alpha) = |\xi|^\alpha \cos(\alpha\pi / 2)$ for
$\alpha > 0$. -/
theorem re_cpow_I_mul_ofReal_eq {α ξ : ℝ} (hα : 0 < α) :
    ((Complex.I * (ξ : ℂ)) ^ (α : ℂ)).re = |ξ| ^ α * Real.cos (α * Real.pi / 2) := by
  rcases le_or_gt 0 ξ with hξ | hξ
  · rw [cpow_I_mul_ofReal_of_nonneg hα hξ]
    simp only [mul_re, ofReal_re, ofReal_im, add_re, I_re, I_im, mul_zero, zero_mul, sub_zero,
      add_zero]
  · rw [cpow_I_mul_ofReal_of_neg hα hξ]
    simp only [mul_re, ofReal_re, ofReal_im, sub_re, I_re, I_im, mul_zero, zero_mul, sub_zero]

/-- For $0 < \alpha \le 1$, the real part of $(i\xi)^\alpha$ is nonnegative for all
$\xi \in \mathbb{R}$. -/
theorem re_cpow_I_mul_ofReal_nonneg {α ξ : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    0 ≤ ((Complex.I * (ξ : ℂ)) ^ (α : ℂ)).re := by
  rw [re_cpow_I_mul_ofReal_eq hα₀]
  exact mul_nonneg (Real.rpow_nonneg (abs_nonneg ξ) α)
    (Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩)

/-- For $0 < \alpha \le 1$, the reaction-frequency symbol satisfies $\nu \le \mathrm{Re}(z(\xi))$.
-/
theorem nu_le_re_freqZ {ν α ξ : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    ν ≤ (freqZ ν α ξ).re := by
  rw [freqZ_def]
  simp only [add_re, ofReal_re, le_add_iff_nonneg_right]
  exact re_cpow_I_mul_ofReal_nonneg hα₀ hα₁

/-- For $\nu > 0$ and $0 < \alpha \le 1$, $\mathrm{Re}(z(\xi)) > 0$. -/
theorem re_freqZ_pos {ν α ξ : ℝ} (hν : 0 < ν) (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    0 < (freqZ ν α ξ).re :=
  lt_of_lt_of_le hν (nu_le_re_freqZ hα₀ hα₁)

/-- For $\nu > 0$ and $0 < \alpha \le 1$, the symbol $z(\xi)$ never vanishes. -/
theorem freqZ_ne_zero {ν α ξ : ℝ} (hν : 0 < ν) (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    freqZ ν α ξ ≠ 0 := by
  intro h
  have hpos := re_freqZ_pos (ξ := ξ) hν hα₀ hα₁
  rw [h] at hpos
  simp at hpos

/-- For $\nu \ge 0$ and $0 < \alpha \le 1$, $|\xi|^\alpha \le |z(\xi)|$. -/
theorem abs_rpow_le_norm_freqZ {ν α ξ : ℝ} (hν : 0 ≤ ν) (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    |ξ| ^ α ≤ ‖freqZ ν α ξ‖ := by
  set w : ℂ := (Complex.I * (ξ : ℂ)) ^ (α : ℂ)
  have hw_re : 0 ≤ w.re := re_cpow_I_mul_ofReal_nonneg hα₀ hα₁
  rw [← norm_cpow_I_mul_ofReal (ξ := ξ) hα₀, ← Real.sqrt_sq (norm_nonneg w),
    ← Real.sqrt_sq (norm_nonneg (freqZ ν α ξ))]
  apply Real.sqrt_le_sqrt
  rw [freqZ_def, show (Complex.I * (ξ : ℂ)) ^ (α : ℂ) = w from rfl,
    Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [add_re, ofReal_re, add_im, ofReal_im, zero_add]
  nlinarith

/-- For $0 < \alpha \le 1$, $\nu \le |z(\xi)|$. -/
theorem nu_le_norm_freqZ {ν α ξ : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    ν ≤ ‖freqZ ν α ξ‖ :=
  (nu_le_re_freqZ hα₀ hα₁).trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))

/-- Triangle-inequality upper bound $|z(\xi)| \le \nu + |\xi|^\alpha$ for $\nu \ge 0$ and
$\alpha > 0$. -/
theorem norm_freqZ_le {ν α ξ : ℝ} (hν : 0 ≤ ν) (hα : 0 < α) :
    ‖freqZ ν α ξ‖ ≤ ν + |ξ| ^ α := by
  rw [freqZ_def]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hν, norm_cpow_I_mul_ofReal hα]

/-- The characteristic decay root $h(\xi)$ satisfies the spatial symbol quadratic equation
$\omega h(\xi)^2 + \beta h(\xi) - z(\xi) = 0$ whenever $\omega \ne 0$. -/
theorem charRootH_quad_eq {ω β ν α ξ : ℝ} (hω : ω ≠ 0) :
    (ω : ℂ) * charRootH ω β ν α ξ ^ 2 + (β : ℂ) * charRootH ω β ν α ξ - freqZ ν α ξ = 0 := by
  rw [charRootH_def]
  set Δ : ℂ := (β : ℂ) ^ 2 + 4 * (ω : ℂ) * freqZ ν α ξ
  have hΔ : (Δ ^ (1 / 2 : ℂ)) ^ 2 = Δ := cpow_half_sq Δ
  have hωC : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  calc
    (ω : ℂ) * ((-(β : ℂ) + Δ ^ (1 / 2 : ℂ)) / (2 * (ω : ℂ))) ^ 2 +
        (β : ℂ) * ((-(β : ℂ) + Δ ^ (1 / 2 : ℂ)) / (2 * (ω : ℂ))) - freqZ ν α ξ
      = ((Δ ^ (1 / 2 : ℂ)) ^ 2 - (β : ℂ) ^ 2) / (4 * (ω : ℂ)) - freqZ ν α ξ := by
          field_simp [hωC]; ring
    _ = 0 := by rw [hΔ]; simp only [Δ]; field_simp [hωC]; ring

private theorem re_charRootH_mul_ofReal {ω : ℝ} (hω : ω ≠ 0) (β ν x₀ α ξ : ℝ) :
    (charRootH ω β ν α ξ * (x₀ : ℂ)).re =
      x₀ / (2 * ω) *
        (-(β : ℂ) + ((β : ℂ) ^ 2 + 4 * (ω : ℂ) * freqZ ν α ξ) ^ (1 / 2 : ℂ)).re := by
  rw [charRootH_def]
  set S : ℂ := -(β : ℂ) + ((β : ℂ) ^ 2 + 4 * (ω : ℂ) * freqZ ν α ξ) ^ (1 / 2 : ℂ)
  set r : ℝ := x₀ / (2 * ω)
  have hdiv : S / (2 * (ω : ℂ)) * (x₀ : ℂ) = (r : ℂ) * S := by
    simp only [r, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
    have hωC : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
    field_simp [hωC]
  rw [hdiv]
  simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]

/-- Uniform zero-frequency lower bound $N(\omega, \beta, \nu, x_0) \le \mathrm{Re}(h(\xi) x_0)$
for $\omega, \nu > 0$, $x_0 \ge 0$, and $0 < \alpha \le 1$. -/
theorem spatialDecayN_le_re_charRootH_mul {ω β ν x₀ α ξ : ℝ} (hω : 0 < ω) (hν : 0 < ν)
    (hx₀ : 0 ≤ x₀) (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    spatialDecayN ω β ν x₀ ≤ (charRootH ω β ν α ξ * (x₀ : ℂ)).re := by
  rw [spatialDecayN_def, re_charRootH_mul_ofReal hω.ne']
  set Δ : ℂ := (β : ℂ) ^ 2 + 4 * (ω : ℂ) * freqZ ν α ξ
  have hΔ_re : β ^ 2 + 4 * ω * ν ≤ Δ.re := by
    have hre : Δ.re = β ^ 2 + 4 * ω * (freqZ ν α ξ).re := by simp [Δ, sq]
    rw [hre]; nlinarith [nu_le_re_freqZ (ν := ν) (ξ := ξ) hα₀ hα₁]
  have hΔ_pos : 0 < Δ.re := lt_of_lt_of_le (by positivity) hΔ_re
  have hsqrt : √(β ^ 2 + 4 * ω * ν) ≤ (Δ ^ (1 / 2 : ℂ)).re :=
    (Real.sqrt_le_sqrt hΔ_re).trans (sqrt_re_le_re_cpow_half hΔ_pos)
  simp only [add_re, neg_re, ofReal_re]
  exact mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hx₀ (by positivity))

/-- For $\omega, \beta, \nu > 0$ and $0 < \alpha \le 1$, the characteristic root has strictly
positive real part $\mathrm{Re}(h(\xi)) > 0$. -/
theorem re_charRootH_pos {ω β ν α ξ : ℝ} (hω : 0 < ω) (hβ : 0 < β) (hν : 0 < ν)
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    0 < (charRootH ω β ν α ξ).re := by
  have hle := spatialDecayN_le_re_charRootH_mul (β := β) (ξ := ξ) hω hν zero_le_one hα₀ hα₁
  simpa using lt_of_lt_of_le (spatialDecayN_pos hω hβ hν zero_lt_one) hle

/-- For $\omega, \beta, \nu, x_0 > 0$ and $0 < \alpha \le 1$, the exponential denominator
$1 - e^{-h(\xi) x_0}$ never vanishes. -/
theorem one_sub_cexp_neg_charRootH_ne_zero {ω β ν x₀ α ξ : ℝ} (hω : 0 < ω) (hβ : 0 < β)
    (hν : 0 < ν) (hx₀ : 0 < x₀) (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    1 - Complex.exp (-charRootH ω β ν α ξ * (x₀ : ℂ)) ≠ 0 := by
  have hre_pos : 0 < (charRootH ω β ν α ξ * (x₀ : ℂ)).re :=
    lt_of_lt_of_le (spatialDecayN_pos hω hβ hν hx₀)
      (spatialDecayN_le_re_charRootH_mul hω hν hx₀.le hα₀ hα₁)
  simpa [neg_mul] using one_sub_cexp_neg_ne_zero hre_pos

/-- For $\omega, \beta, \nu, x_0 > 0$ and $0 < \alpha \le 1$, the inverse source symbol
$\Lambda(\xi)$ never vanishes. -/
theorem invSourceSymbol_ne_zero {ω β ν x₀ α ξ : ℝ} (hω : 0 < ω) (hβ : 0 < β) (hν : 0 < ν)
    (hx₀ : 0 < x₀) (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    invSourceSymbol ω β ν x₀ α ξ ≠ 0 := by
  rw [invSourceSymbol_def]
  exact div_ne_zero (freqZ_ne_zero hν hα₀ hα₁)
    (one_sub_cexp_neg_charRootH_ne_zero hω hβ hν hx₀ hα₀ hα₁)

/-- Continuity of the reaction-frequency symbol $\xi \mapsto z(\xi)$ on $\mathbb{R}$ for
$\alpha > 0$. -/
theorem continuous_freqZ {ν α : ℝ} (hα : 0 < α) : Continuous (freqZ ν α) := by
  rw [show freqZ ν α = fun ξ : ℝ ↦ (ν : ℂ) + (Complex.I * (ξ : ℂ)) ^ (α : ℂ) by
    ext ξ; exact freqZ_def ν α ξ]
  have hf : Continuous (fun ξ : ℝ ↦ Complex.I * (ξ : ℂ)) :=
    continuous_const.mul Complex.continuous_ofReal
  refine continuous_const.add (continuous_iff_continuousAt.mpr fun ξ ↦ ?_)
  have hcpow : ContinuousAt (fun w : ℂ ↦ w ^ (α : ℂ)) (Complex.I * (ξ : ℂ)) :=
    Complex.continuousAt_cpow_const_of_re_pos (Or.inl (by simp)) (by simpa using hα)
  exact ContinuousAt.comp (g := fun w : ℂ ↦ w ^ (α : ℂ))
    (f := fun y : ℝ ↦ Complex.I * (y : ℂ)) hcpow hf.continuousAt

/-- Continuity of the characteristic root $\xi \mapsto h(\xi)$ on $\mathbb{R}$ for
$\omega, \nu > 0$ and $0 < \alpha \le 1$. -/
theorem continuous_charRootH {ω β ν α : ℝ} (hω : 0 < ω) (hν : 0 < ν) (hα₀ : 0 < α)
    (hα₁ : α ≤ 1) : Continuous (charRootH ω β ν α) := by
  rw [show charRootH ω β ν α = fun ξ : ℝ ↦
      (-(β : ℂ) + ((β : ℂ) ^ 2 + 4 * (ω : ℂ) * freqZ ν α ξ) ^ (1 / 2 : ℂ)) / (2 * (ω : ℂ)) by
    ext ξ; exact charRootH_def ω β ν α ξ]
  have hinner : Continuous (fun ξ : ℝ ↦ (β : ℂ) ^ 2 + 4 * (ω : ℂ) * freqZ ν α ξ) :=
    continuous_const.add (continuous_const.mul (continuous_freqZ hα₀))
  have hsqrt : Continuous (fun ξ : ℝ ↦ ((β : ℂ) ^ 2 + 4 * (ω : ℂ) * freqZ ν α ξ) ^ (1 / 2 : ℂ)) :=
    continuous_iff_continuousAt.mpr fun ξ ↦ by
      have hslit : (β : ℂ) ^ 2 + 4 * (ω : ℂ) * freqZ ν α ξ ∈ Complex.slitPlane := by
        rw [Complex.slitPlane_eq_union]; left
        change 0 < ((β : ℂ) ^ 2 + 4 * (ω : ℂ) * freqZ ν α ξ).re
        have hre : ((β : ℂ) ^ 2 + 4 * (ω : ℂ) * freqZ ν α ξ).re =
            β ^ 2 + 4 * ω * (freqZ ν α ξ).re := by simp [sq]
        rw [hre]
        have hz_pos := re_freqZ_pos (ξ := ξ) hν hα₀ hα₁
        positivity
      exact ContinuousAt.comp (g := fun w : ℂ ↦ w ^ (1 / 2 : ℂ))
        (f := fun y : ℝ ↦ (β : ℂ) ^ 2 + 4 * (ω : ℂ) * freqZ ν α y)
        (continuousAt_cpow_const hslit) hinner.continuousAt
  exact (continuous_const.add hsqrt).div_const _

/-- Continuity of the inverse source symbol $\xi \mapsto \Lambda(\xi)$ on $\mathbb{R}$ for
$\omega, \beta, \nu, x_0 > 0$ and $0 < \alpha \le 1$. -/
theorem continuous_invSourceSymbol {ω β ν x₀ α : ℝ} (hω : 0 < ω) (hβ : 0 < β) (hν : 0 < ν)
    (hx₀ : 0 < x₀) (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    Continuous (invSourceSymbol ω β ν x₀ α) := by
  rw [show invSourceSymbol ω β ν x₀ α = fun ξ : ℝ ↦
      freqZ ν α ξ / (1 - Complex.exp (-charRootH ω β ν α ξ * (x₀ : ℂ))) by
    ext ξ; exact invSourceSymbol_def ω β ν x₀ α ξ]
  have hch := continuous_charRootH (β := β) hω hν hα₀ hα₁
  have hden : Continuous (fun ξ : ℝ ↦ 1 - Complex.exp (-charRootH ω β ν α ξ * (x₀ : ℂ))) :=
    continuous_const.sub (Complex.continuous_exp.comp (hch.neg.mul continuous_const))
  exact (continuous_freqZ hα₀).div hden fun ξ ↦
    one_sub_cexp_neg_charRootH_ne_zero hω hβ hν hx₀ hα₀ hα₁

/-- Pure-diffusion specialization $z(\xi) = (i\xi)^\alpha$ at $\nu = 0$. -/
theorem freqZ_special_case (α ξ : ℝ) :
    freqZ 0 α ξ = (Complex.I * (ξ : ℂ)) ^ (α : ℂ) := by
  rw [freqZ_def]; simp

/-- Pure-diffusion specialization $h(\xi) = (i\xi)^{\alpha / 2}$ at $\omega = 1$, $\beta = 0$,
$\nu = 0$ for $0 < \alpha \le 1$. -/
theorem charRootH_special_case {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (ξ : ℝ) :
    charRootH 1 0 0 α ξ = (Complex.I * (ξ : ℂ)) ^ ((α / 2 : ℝ) : ℂ) := by
  rw [charRootH_def, freqZ_special_case]
  by_cases hξ : ξ = 0
  · subst hξ
    have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα₀.ne'
    have hα2_ne : (α : ℂ) / 2 ≠ 0 := div_ne_zero hα_ne two_ne_zero
    simp [Complex.zero_cpow hα_ne, Complex.zero_cpow hα2_ne]
  · set u : ℂ := Complex.I * (ξ : ℂ)
    have hu_ne : u ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hξ)
    set A : ℂ := (4 * u ^ (α : ℂ)) ^ (1 / 2 : ℂ)
    set B : ℂ := 2 * u ^ ((α / 2 : ℝ) : ℂ)
    have hA_sq : A ^ 2 = 4 * u ^ (α : ℂ) := cpow_half_sq _
    have hB_sq : B ^ 2 = 4 * u ^ (α : ℂ) := by
      have hu_pow : (u ^ ((α / 2 : ℝ) : ℂ)) ^ 2 = u ^ (α : ℂ) := by
        rw [Complex.cpow_def_of_ne_zero hu_ne, Complex.cpow_def_of_ne_zero hu_ne,
          ← Complex.exp_nat_mul]
        congr 1; push_cast; ring
      calc
        B ^ 2 = 4 * (u ^ ((α / 2 : ℝ) : ℂ)) ^ 2 := by simp [B]; ring
        _ = 4 * u ^ (α : ℂ) := by rw [hu_pow]
    have hfac : (A - B) * (A + B) = 0 := by
      calc (A - B) * (A + B) = A ^ 2 - B ^ 2 := by ring
        _ = 0 := by rw [hA_sq, hB_sq, sub_self]
    have hB_re : 0 < B.re := by
      have hre : B.re = 2 * (|ξ| ^ (α / 2) * Real.cos ((α / 2) * Real.pi / 2)) := by
        simp only [B, u, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]
        rw [re_cpow_I_mul_ofReal_eq (by positivity : 0 < α / 2)]
      rw [hre]
      have hrpow : 0 < |ξ| ^ (α / 2) := Real.rpow_pos_of_pos (abs_pos.mpr hξ) _
      have hcos : 0 < Real.cos ((α / 2) * Real.pi / 2) :=
        Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
      positivity
    have hsum_ne : A + B ≠ 0 := by
      intro h0
      have hre0 : (A + B).re = 0 := by simp [h0]
      linarith [re_cpow_half_nonneg (4 * u ^ (α : ℂ)), show (A + B).re = A.re + B.re from rfl]
    have hAB : A = B := sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hsum_ne)
    calc
      (-(0 : ℂ) + ((0 : ℂ) ^ 2 + 4 * (1 : ℂ) * u ^ (α : ℂ)) ^ (1 / 2 : ℂ)) / (2 * (1 : ℂ))
        = A / 2 := by simp [A]
      _ = B / 2 := by rw [hAB]
      _ = u ^ ((α / 2 : ℝ) : ℂ) := by simp [B]

/-- Pure-diffusion specialization
$\Lambda(\xi) = (i\xi)^\alpha / (1 - e^{-(i\xi)^{\alpha / 2}})$ at $x_0 = 1$, $\omega = 1$,
$\beta = 0$, $\nu = 0$ for $0 < \alpha \le 1$. -/
theorem invSourceSymbol_special_case {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (ξ : ℝ) :
    invSourceSymbol 1 0 0 1 α ξ =
      (Complex.I * (ξ : ℂ)) ^ (α : ℂ) /
        (1 - Complex.exp (-((Complex.I * (ξ : ℂ)) ^ ((α / 2 : ℝ) : ℂ)))) := by
  rw [invSourceSymbol_def, freqZ_special_case, charRootH_special_case hα₀ hα₁]; simp

/-! ### Two-Sided Modulus Bounds and High-Frequency Divergence of $\Lambda(\xi)$ -/

/-- Upper bound $|\Lambda(\xi)| \le (\nu + |\xi|^\alpha) / (1 - e^{-N})$ for all
$\xi \in \mathbb{R}$. -/
theorem norm_invSourceSymbol_le {ω β ν x₀ α ξ : ℝ} (hω : 0 < ω) (hβ : 0 < β) (hν : 0 < ν)
    (hx₀ : 0 < x₀) (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    ‖invSourceSymbol ω β ν x₀ α ξ‖ ≤
      (ν + |ξ| ^ α) / (1 - Real.exp (-spatialDecayN ω β ν x₀)) := by
  rw [invSourceSymbol_def, div_eq_mul_one_div, norm_mul]
  have hN_pos : 0 < spatialDecayN ω β ν x₀ := spatialDecayN_pos hω hβ hν hx₀
  have hN_le : spatialDecayN ω β ν x₀ ≤ (charRootH ω β ν α ξ * (x₀ : ℂ)).re :=
    spatialDecayN_le_re_charRootH_mul hω hν hx₀.le hα₀ hα₁
  have hN_den : 0 < 1 - Real.exp (-spatialDecayN ω β ν x₀) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hN_pos))
  have hden_bound :
      ‖1 / (1 - Complex.exp (-charRootH ω β ν α ξ * (x₀ : ℂ)))‖ ≤
        1 / (1 - Real.exp (-spatialDecayN ω β ν x₀)) := by
    have h1 : ‖1 / (1 - Complex.exp (-charRootH ω β ν α ξ * (x₀ : ℂ)))‖ ≤
        1 / (1 - Real.exp (-(charRootH ω β ν α ξ * (x₀ : ℂ)).re)) := by
      simpa [neg_mul] using norm_inv_one_sub_cexp_neg_le (lt_of_lt_of_le hN_pos hN_le)
    have hexp := Real.exp_le_exp.mpr (neg_le_neg hN_le)
    exact h1.trans (one_div_le_one_div_of_le hN_den (by linarith))
  calc
    ‖freqZ ν α ξ‖ * ‖1 / (1 - Complex.exp (-charRootH ω β ν α ξ * (x₀ : ℂ)))‖
      ≤ (ν + |ξ| ^ α) * (1 / (1 - Real.exp (-spatialDecayN ω β ν x₀))) :=
        mul_le_mul (norm_freqZ_le hν.le hα₀) hden_bound (norm_nonneg _) (by positivity)
    _ = (ν + |ξ| ^ α) / (1 - Real.exp (-spatialDecayN ω β ν x₀)) := by ring

/-- Exact two-sided modulus bounds on the inverse source symbol $\Lambda(\xi)$ across all
frequencies $\xi \in \mathbb{R}$. -/
theorem norm_invSourceSymbol_bounds {ω β ν x₀ α ξ : ℝ} (hω : 0 < ω) (hβ : 0 < β) (hν : 0 < ν)
    (hx₀ : 0 < x₀) (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    ‖(Complex.I * (ξ : ℂ)) ^ (α : ℂ) + (ν : ℂ)‖ /
        (1 + Real.exp (-(x₀ / (2 * ω) *
          (-(β : ℂ) + ((β : ℂ) ^ 2 + 4 * (ω : ℂ) * (ν : ℂ) +
            4 * (ω : ℂ) * (Complex.I * (ξ : ℂ)) ^ (α : ℂ)) ^ (1 / 2 : ℂ)).re))) ≤
        ‖invSourceSymbol ω β ν x₀ α ξ‖ ∧
      ‖invSourceSymbol ω β ν x₀ α ξ‖ ≤
        (ν + |ξ| ^ α) / (1 - Real.exp (-spatialDecayN ω β ν x₀)) := by
  refine ⟨?_, norm_invSourceSymbol_le hω hβ hν hx₀ hα₀ hα₁⟩
  rw [invSourceSymbol_def, norm_div, show ‖(Complex.I * (ξ : ℂ)) ^ (α : ℂ) + (ν : ℂ)‖ =
    ‖freqZ ν α ξ‖ by rw [freqZ_def, add_comm]]
  have hden_pos : 0 < ‖1 - Complex.exp (-charRootH ω β ν α ξ * (x₀ : ℂ))‖ :=
    norm_pos_iff.mpr (one_sub_cexp_neg_charRootH_ne_zero hω hβ hν hx₀ hα₀ hα₁)
  refine div_le_div_of_nonneg_left (norm_nonneg _) hden_pos ?_
  have htri : ‖1 - Complex.exp (-charRootH ω β ν α ξ * (x₀ : ℂ))‖ ≤
      1 + Real.exp (-(charRootH ω β ν α ξ * (x₀ : ℂ)).re) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, Complex.norm_exp, neg_mul, neg_re]
  have halg : (β : ℂ) ^ 2 + 4 * (ω : ℂ) * freqZ ν α ξ =
      (β : ℂ) ^ 2 + 4 * (ω : ℂ) * (ν : ℂ) + 4 * (ω : ℂ) * (Complex.I * (ξ : ℂ)) ^ (α : ℂ) := by
    rw [freqZ_def]; ring
  rwa [re_charRootH_mul_ofReal hω.ne', halg] at htri

/-- Polynomial growth lower bound $|\xi|^\alpha / 2 \le |\Lambda(\xi)|$ for all
$\xi \in \mathbb{R}$. -/
theorem half_abs_rpow_le_norm_invSourceSymbol {ω β ν x₀ α ξ : ℝ} (hω : 0 < ω) (hβ : 0 < β)
    (hν : 0 < ν) (hx₀ : 0 < x₀) (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    |ξ| ^ α / 2 ≤ ‖invSourceSymbol ω β ν x₀ α ξ‖ := by
  refine le_trans ?_ (norm_invSourceSymbol_bounds (ξ := ξ) hω hβ hν hx₀ hα₀ hα₁).1
  have hnum : |ξ| ^ α ≤ ‖(Complex.I * (ξ : ℂ)) ^ (α : ℂ) + (ν : ℂ)‖ := by
    rw [add_comm, ← freqZ_def]; exact abs_rpow_le_norm_freqZ hν.le hα₀ hα₁
  have halg : (β : ℂ) ^ 2 + 4 * (ω : ℂ) * freqZ ν α ξ =
      (β : ℂ) ^ 2 + 4 * (ω : ℂ) * (ν : ℂ) + 4 * (ω : ℂ) * (Complex.I * (ξ : ℂ)) ^ (α : ℂ) := by
    rw [freqZ_def]; ring
  set E : ℝ := x₀ / (2 * ω) *
    (-(β : ℂ) + ((β : ℂ) ^ 2 + 4 * (ω : ℂ) * (ν : ℂ) +
      4 * (ω : ℂ) * (Complex.I * (ξ : ℂ)) ^ (α : ℂ)) ^ (1 / 2 : ℂ)).re
  have hE_pos : 0 < E := by
    have hE_eq : (charRootH ω β ν α ξ * (x₀ : ℂ)).re = E := by
      rw [re_charRootH_mul_ofReal hω.ne', halg]
    rw [← hE_eq]
    exact lt_of_lt_of_le (spatialDecayN_pos hω hβ hν hx₀)
      (spatialDecayN_le_re_charRootH_mul hω hν hx₀.le hα₀ hα₁)
  have hden_le : 1 + Real.exp (-E) ≤ 2 := by
    linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hE_pos)]
  have hden_pos : 0 < 1 + Real.exp (-E) := by positivity
  exact (div_le_div_of_nonneg_left (Real.rpow_nonneg (abs_nonneg ξ) α) hden_pos hden_le).trans
    (div_le_div_of_nonneg_right hnum hden_pos.le)

/-- High-frequency divergence $|\Lambda(\xi)| \to \infty$ as $|\xi| \to \infty$. -/
theorem tendsto_norm_invSourceSymbol_cocompact {ω β ν x₀ α : ℝ} (hω : 0 < ω) (hβ : 0 < β)
    (hν : 0 < ν) (hx₀ : 0 < x₀) (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    Tendsto (fun ξ : ℝ ↦ ‖invSourceSymbol ω β ν x₀ α ξ‖) (cocompact ℝ) atTop := by
  refine tendsto_atTop_mono
    (fun ξ ↦ half_abs_rpow_le_norm_invSourceSymbol hω hβ hν hx₀ hα₀ hα₁) ?_
  have habs : Tendsto (fun ξ : ℝ ↦ |ξ|) (cocompact ℝ) atTop := by
    simpa [dist_zero_right, Real.norm_eq_abs] using tendsto_dist_right_cocompact_atTop (0 : ℝ)
  have hrpow : Tendsto (fun x : ℝ ↦ x ^ α) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨max 1 ((max b 1) ^ (1 / α)), fun x hx ↦ ?_⟩
    have hb1 : 0 < max b 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hle : (max b 1) ^ (1 / α) ≤ x := (le_max_right _ _).trans hx
    calc
      b ≤ max b 1 := le_max_left _ _
      _ = ((max b 1) ^ (1 / α)) ^ α := by
          rw [← Real.rpow_mul hb1.le, one_div_mul_cancel hα₀.ne', Real.rpow_one]
      _ ≤ x ^ α := Real.rpow_le_rpow (by positivity) hle hα₀.le
  exact (hrpow.comp habs).atTop_div_const two_pos

end Papers.arxiv_2604_03055
