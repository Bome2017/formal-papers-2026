module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Kruchinin, Vladimir Kruchinin, "A
   Family of Generating Functions for Reciprocal Binomial Coefficients and Its Applications",
   arXiv:2602.07822, https://arxiv.org/abs/2602.07822. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2602_07822.MainGeneratingFunction

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Analytic Convergence of $A(x, y)$ and Integral Derivation of $F_{\mathrm{aux}}$

Formalization of Section 3.1 (lines 191--279) and Section 3.4.1 / 3.4.5 (lines 537--583,
631--643) of Dmitry Kruchinin and Vladimir Kruchinin, *"A Family of Generating Functions for
Reciprocal Binomial Coefficients and Its Applications"* (`arXiv:2602.07822`,
`ReciprecalBinomial_26_AAM_v3_engl.tex`).

## Main declarations

- **Section 3.1 (integral derivation of $F_{\mathrm{aux}}$)**:
  `integral_pow_add_sub_one`, `auxF_summable_real`, `auxF_tsum_eq_integral`,
  `auxF_partial_fraction`, `auxF_integral_closed_form`, `auxF_real_zero_left`,
  `auxF_real_diag`, `auxF_real_diag_tsum`.
- **Section 3.4.1 (analytic $A(x, y)$ & convergence)**:
  `Papers.arxiv_2602_07822.genFunAReal`, `genFunAReal_def`,
  `Papers.arxiv_2602_07822.genFunAComplex`, `genFunAComplex_def`,
  `genFunA_complex_summable`, `genFunA_real_summable`, `genFunA_complex_hasSum`,
  `genFunAComplex_ofReal`, `genFunA_real_hasSum`.
- **Shared bivariate convergence helpers**:
  `recipBinom_nonneg`, `recipBinom_le_one`, `reCLM_biv_summable`, `reCLM_biv_hasSum`.
- **Domain specializations & compiled-source discrepancies**:
  `conv_domain_y_one`, `conv_domain_diag`, `conv_domain_half_one`, `conv_domain_half_half`,
  `erratum_conv_asympt_inverted`, `erratum_conv_x_one_diverges`.

## Source correspondence & errata

- Sections 3.1 (lines 191--279) & 3.4 (lines 537--583, 631--643):
  `integral_pow_add_sub_one`..`auxF_real_diag_tsum`, `genFunAReal`..`genFunA_real_hasSum`, and
  `conv_domain_y_one`..`erratum_conv_x_one_diverges`.
- Erratum 4: `erratum_conv_asympt_inverted` (lines 558, 565 inverted $\rho(\alpha)$ at $(3/4, 1)$)
  and `erratum_conv_x_one_diverges` (line 580 omitted $|x| < 1$ at $(1, 0)$).
-/

public section

open Filter MeasureTheory Set
open scoped Polynomial PowerSeries Real Topology

namespace Papers.arxiv_2602_07822

/-! ### Section 3.1: Analytic Integral Derivation of $F_{\mathrm{aux}}(x, y)$ -/

section AuxFIntegral

private lemma setIntegral_pow_Ioc (m : ℕ) : ∫ t in Ioc (0 : ℝ) 1, t ^ m = (m + 1 : ℝ)⁻¹ := by
  rw [← intervalIntegral.integral_of_le zero_le_one, integral_pow]; simp [one_div]

private lemma norm_mul_Ioc_lt_one {a t : ℝ} (ha : |a| < 1) (ht : t ∈ Ioc (0 : ℝ) 1) :
    ‖a * t‖ < 1 := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos ht.1]
  exact (mul_le_of_le_one_right (abs_nonneg a) ht.2).trans_lt ha

private lemma hasDerivAt_one_sub_mul (a t : ℝ) : HasDerivAt (fun s : ℝ ↦ 1 - a * s) (-a) t := by
  simpa using ((hasDerivAt_id t).const_mul a).const_sub (1 : ℝ)

/-- Beta-moment identity $\int_0^1 t^{n + k - 1}\,dt = (n + k)^{-1}$ for $k \ge 1$. -/
theorem integral_pow_add_sub_one (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ∫ t in (0 : ℝ)..1, t ^ (n + k - 1) = (n + k : ℝ)⁻¹ := by
  rw [integral_pow, show ((n + k - 1 : ℕ) : ℝ) + 1 = (n : ℝ) + (k : ℝ) from by
    exact_mod_cast (by omega : n + k - 1 + 1 = n + k), one_pow, zero_pow (by omega), sub_zero,
    one_div]

private lemma summable_auxF_norm_real {x y : ℝ} (hx : |x| < 1) (hy : |y| < 1) :
    Summable fun p : ℕ × ℕ ↦ ‖|x| ^ p.1 * ((p.2 + 1 : ℝ) * |y| ^ (p.2 + 1))‖ := by
  have h1 : Summable fun n : ℕ ↦ |x| ^ n := summable_geometric_of_lt_one (abs_nonneg x) hx
  have hy_norm : ‖|y|‖ < 1 := by rwa [Real.norm_of_nonneg (abs_nonneg y)]
  have h2_lin : Summable fun k : ℕ ↦ (k : ℝ) * |y| ^ k :=
    (summable_pow_mul_geometric_of_norm_lt_one 1 hy_norm).congr fun k ↦ by rw [pow_one]
  have h2 : Summable fun k : ℕ ↦ (k + 1 : ℝ) * |y| ^ (k + 1) :=
    ((summable_nat_add_iff 1).mpr h2_lin).congr fun k ↦ by push_cast; rfl
  exact (h1.mul_of_nonneg h2 (fun _ ↦ by positivity) (fun _ ↦ by positivity)).congr fun _ ↦
    (Real.norm_of_nonneg (by positivity)).symm

/-- Absolute summability of the bivariate series for $F_{\mathrm{aux}}(x, y)$ on $|x| < 1$,
$|y| < 1$. -/
theorem auxF_summable_real {x y : ℝ} (hx : |x| < 1) (hy : |y| < 1) :
    Summable fun p : ℕ × ℕ ↦
      ((bivCoeff p.1 (p.2 + 1) auxF : ℚ) : ℝ) * x ^ p.1 * y ^ (p.2 + 1) := by
  refine Summable.of_norm_bounded (summable_auxF_norm_real hx hy) fun p ↦ ?_
  rw [bivCoeff_auxF, ite_eq_right (Nat.succ_ne_zero p.2)]; push_cast
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow, Real.norm_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)]
  have hle : ((p.2 : ℝ) + 1) / ((p.1 : ℝ) + ((p.2 : ℝ) + 1)) ≤ (p.2 : ℝ) + 1 :=
    div_le_self (by positivity)
      (by linarith [Nat.cast_nonneg (α := ℝ) p.1, Nat.cast_nonneg (α := ℝ) p.2])
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (by positivity))
    (by positivity)).trans_eq (by ring)

/-- Integral representation $F_{\mathrm{aux}}(x, y) = y \int_0^1 \frac{dt}{(1 - xt)(1 - yt)^2}$
on $|x| < 1, |y| < 1$ via summation-integration interchange. -/
theorem auxF_tsum_eq_integral {x y : ℝ} (hx : |x| < 1) (hy : |y| < 1) :
    (∑' p : ℕ × ℕ, ((bivCoeff p.1 (p.2 + 1) auxF : ℚ) : ℝ) * x ^ p.1 * y ^ (p.2 + 1)) =
      y * ∫ t in (0 : ℝ)..1, 1 / ((1 - x * t) * (1 - y * t) ^ 2) := by
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  let F : ℕ × ℕ → ℝ → ℝ := fun p t ↦ ((p.2 + 1 : ℝ) * x ^ p.1 * y ^ (p.2 + 1)) * t ^ (p.1 + p.2)
  have hF_int : ∀ p : ℕ × ℕ, Integrable (F p) μ := fun p ↦
    (continuous_const.mul (continuous_pow (p.1 + p.2))).integrableOn_Ioc
  have hF_norm : ∀ p : ℕ × ℕ,
      ∫ t, ‖F p t‖ ∂μ ≤ ‖|x| ^ p.1 * ((p.2 + 1 : ℝ) * |y| ^ (p.2 + 1))‖ := fun p ↦ by
    have hcongr : ∀ t ∈ Ioc (0 : ℝ) 1,
        ‖F p t‖ = ((p.2 + 1 : ℝ) * |x| ^ p.1 * |y| ^ (p.2 + 1)) * t ^ (p.1 + p.2) := fun t ht ↦ by
      dsimp only [F]; rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_pow,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ p.2 + 1), abs_of_pos ht.1]
    change ∫ t in Ioc (0 : ℝ) 1, ‖F p t‖ ≤ _
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr, integral_const_mul, setIntegral_pow_Ioc,
      Real.norm_of_nonneg (by positivity), Nat.cast_add]
    exact (mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀
      (by linarith [Nat.cast_nonneg (α := ℝ) p.1, Nat.cast_nonneg (α := ℝ) p.2]))).trans_eq
      (by ring)
  have hhas := MeasureTheory.hasSum_integral_of_summable_integral_norm hF_int
    ((summable_auxF_norm_real hx hy).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hF_norm)
  have hterm : (fun p : ℕ × ℕ ↦ ∫ t, F p t ∂μ) = fun p : ℕ × ℕ ↦
      ((bivCoeff p.1 (p.2 + 1) auxF : ℚ) : ℝ) * x ^ p.1 * y ^ (p.2 + 1) := funext fun p ↦ by
    change ∫ t in Ioc (0 : ℝ) 1, F p t = _; dsimp only [F]
    rw [integral_const_mul, setIntegral_pow_Ioc, bivCoeff_auxF, ite_eq_right (Nat.succ_ne_zero p.2)]
    push_cast; ring
  have hpt : ∀ t ∈ Ioc (0 : ℝ) 1,
      (∑' p : ℕ × ℕ, F p t) = y / ((1 - x * t) * (1 - y * t) ^ 2) := fun t ht ↦ by
    have hxt := norm_mul_Ioc_lt_one hx ht; have hyt := norm_mul_Ioc_lt_one hy ht
    let f₂ : ℕ → ℝ := fun k ↦ (k + 1 : ℝ) * y ^ (k + 1) * t ^ k
    have h1yt : 1 - y * t ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ by rw [← h, norm_one] at hyt; exact lt_irrefl 1 hyt
    have hf₂_sum : HasSum f₂ (y / (1 - y * t) ^ 2) := by
      have hs := ((hasSum_coe_mul_geometric_of_norm_lt_one hyt).mul_left y).add
        ((hasSum_geometric_of_norm_lt_one hyt).mul_left y)
      rw [show y * (y * t / (1 - y * t) ^ 2) + y * (1 - y * t)⁻¹ = y / (1 - y * t) ^ 2 by
        field_simp [h1yt]; ring] at hs
      exact hs.congr_fun fun k ↦ by dsimp only [f₂]; rw [mul_pow, pow_succ]; ring
    have hyt_norm : ‖|y| * t‖ < 1 := by simpa [Real.norm_eq_abs, abs_mul, abs_of_pos ht.1] using hyt
    have hf₂ : Summable fun k ↦ ‖f₂ k‖ :=
      (((hasSum_coe_mul_geometric_of_norm_lt_one hyt_norm).summable.add
        (hasSum_geometric_of_norm_lt_one hyt_norm).summable).mul_left |y|).congr fun k ↦ by
          dsimp only [f₂]; rw [Real.norm_eq_abs, abs_mul, abs_mul,
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ k + 1), abs_pow, abs_pow, abs_of_pos ht.1,
            mul_pow, pow_succ |y| k]; ring
    rw [show (fun p : ℕ × ℕ ↦ F p t) = fun p : ℕ × ℕ ↦ (x * t) ^ p.1 * f₂ p.2 from
        funext fun p ↦ by dsimp only [F, f₂]; rw [mul_pow, pow_add]; ring,
      ← tsum_mul_tsum_of_summable_norm (hasSum_geometric_of_norm_lt_one hxt).summable.norm hf₂,
      tsum_geometric_of_norm_lt_one hxt, hf₂_sum.tsum_eq, inv_mul_eq_div, div_div,
      mul_comm ((1 - y * t) ^ 2)]
  rw [hterm] at hhas
  rw [hhas.tsum_eq, intervalIntegral.integral_of_le zero_le_one, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by rw [hpt t ht]; ring

/-- Partial fraction decomposition of $\frac{1}{(1 - xt)(1 - yt)^2}$ for $x \ne y$. -/
theorem auxF_partial_fraction {x y t : ℝ} (hxy : x ≠ y) (hxt : 1 - x * t ≠ 0)
    (hyt : 1 - y * t ≠ 0) :
    1 / ((1 - x * t) * (1 - y * t) ^ 2) =
      (x ^ 2 / (x - y) ^ 2) / (1 - x * t) + (-x * y / (x - y) ^ 2) / (1 - y * t) +
        (-y / (x - y)) / (1 - y * t) ^ 2 := by
  have hsub : x - y ≠ 0 := sub_ne_zero.mpr hxy
  apply mul_left_cancel₀ (by positivity : (x - y) ^ 2 * (1 - x * t) * (1 - y * t) ^ 2 ≠ 0)
  rw [mul_add, mul_add]; simp only [div_eq_mul_inv]; field_simp [hsub, hxt, hyt]; ring

private lemma one_sub_mul_pos_on_unit {a t : ℝ} (ha : |a| < 1) (ht : t ∈ uIcc (0 : ℝ) 1) :
    0 < 1 - a * t := by
  rw [uIcc_of_le zero_le_one] at ht
  have : a * t ≤ |a| := (le_abs_self _).trans <| by
    rw [abs_mul, abs_of_nonneg ht.1]; exact mul_le_of_le_one_right (abs_nonneg a) ht.2
  linarith

private lemma one_sub_mul_ne {a t : ℝ} (ha : |a| < 1) (ht : t ∈ uIcc (0 : ℝ) 1) : 1 - a * t ≠ 0 :=
  (one_sub_mul_pos_on_unit ha ht).ne'

private lemma integral_inv_one_sub_mul {a : ℝ} (ha : |a| < 1) :
    ∫ t in (0 : ℝ)..1, (1 - a * t)⁻¹ = if a = 0 then 1 else -Real.log (1 - a) / a := by
  by_cases ha0 : a = 0
  · subst ha0; simp
  · have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ -Real.log (1 - a * s) / a) (1 - a * t)⁻¹ t := fun t ht ↦
      (((hasDerivAt_one_sub_mul a t).log (one_sub_mul_ne ha ht)).neg.div_const a).congr_deriv
        (by field_simp [ha0])
    rw [ite_eq_right ha0, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (ContinuousOn.inv₀ (by fun_prop) fun t ht ↦ one_sub_mul_ne ha ht).intervalIntegrable]; simp

private lemma integral_inv_one_sub_mul_sq {a : ℝ} (ha : |a| < 1) :
    ∫ t in (0 : ℝ)..1, ((1 - a * t) ^ 2)⁻¹ = (1 - a)⁻¹ := by
  by_cases ha0 : a = 0
  · subst ha0; simp
  · have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ (a * (1 - a * s))⁻¹) (((1 - a * t) ^ 2)⁻¹) t := fun t ht ↦
      (((hasDerivAt_one_sub_mul a t).const_mul a).inv
        (mul_ne_zero ha0 (one_sub_mul_ne ha ht))).congr_deriv
        (by field_simp [ha0, one_sub_mul_ne ha ht])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (ContinuousOn.inv₀ (by fun_prop)
      fun t ht ↦ pow_ne_zero 2 (one_sub_mul_ne ha ht)).intervalIntegrable]
    have h1a : 1 - a ≠ 0 := by linarith [(abs_lt.mp ha).2]
    simp only [mul_one, mul_zero, sub_zero]; field_simp [ha0, h1a]; ring

/-- Analytic closed form of $F_{\mathrm{aux}}(x, y)$ on $|x| < 1, |y| < 1, x \ne y$:
$y \int_0^1 \frac{dt}{(1 - xt)(1 - yt)^2} = \frac{xy}{(x - y)^2} \log\frac{1 - y}{1 - x} -
\frac{y^2}{(x - y)(1 - y)}$. -/
theorem auxF_integral_closed_form {x y : ℝ} (hx : |x| < 1) (hy : |y| < 1) (hxy : x ≠ y) :
    y * ∫ t in (0 : ℝ)..1, 1 / ((1 - x * t) * (1 - y * t) ^ 2) =
      (x * y / (x - y) ^ 2) * Real.log ((1 - y) / (1 - x)) -
        y ^ 2 / ((x - y) * (1 - y)) := by
  have h1x : 0 < 1 - x := by linarith [(abs_lt.mp hx).2]
  have h1y : 0 < 1 - y := by linarith [(abs_lt.mp hy).2]
  let A : ℝ := x ^ 2 / (x - y) ^ 2; let B : ℝ := -x * y / (x - y) ^ 2; let C : ℝ := -y / (x - y)
  have hcongr : ∫ t in (0 : ℝ)..1, 1 / ((1 - x * t) * (1 - y * t) ^ 2) =
      ∫ t in (0 : ℝ)..1, (A * (1 - x * t)⁻¹ + B * (1 - y * t)⁻¹ + C * ((1 - y * t) ^ 2)⁻¹) :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [auxF_partial_fraction hxy (one_sub_mul_ne hx ht) (one_sub_mul_ne hy ht)]
      dsimp only [A, B, C]; ring
  have hi1 : IntervalIntegrable (fun t : ℝ ↦ A * (1 - x * t)⁻¹) volume 0 1 :=
    ((ContinuousOn.inv₀ (by fun_prop) fun t ht ↦ one_sub_mul_ne hx ht).const_mul
      A).intervalIntegrable
  have hi2 : IntervalIntegrable (fun t : ℝ ↦ B * (1 - y * t)⁻¹) volume 0 1 :=
    ((ContinuousOn.inv₀ (by fun_prop) fun t ht ↦ one_sub_mul_ne hy ht).const_mul
      B).intervalIntegrable
  have hi3 : IntervalIntegrable (fun t : ℝ ↦ C * ((1 - y * t) ^ 2)⁻¹) volume 0 1 :=
    ((ContinuousOn.inv₀ (by fun_prop) fun t ht ↦ pow_ne_zero 2 (one_sub_mul_ne hy ht)).const_mul
      C).intervalIntegrable
  rw [hcongr, intervalIntegral.integral_add (hi1.add hi2) hi3,
    intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_inv_one_sub_mul hx, integral_inv_one_sub_mul hy, integral_inv_one_sub_mul_sq hy,
    Real.log_div h1y.ne' h1x.ne']
  dsimp only [A, B, C]
  by_cases hx0 : x = 0
  · subst hx0; simp only [ite_eq_right hxy.symm]
    field_simp [hxy.symm, h1y.ne']; ring
  · rw [ite_eq_right hx0]
    by_cases hy0 : y = 0
    · subst hy0; simp
    · rw [ite_eq_right hy0]; field_simp [hx0, hy0, sub_ne_zero.mpr hxy, h1y.ne']; ring

/-- Boundary check at $x = 0$: for $|y| < 1$, the analytic series of $F_{\mathrm{aux}}(0, y)$
evaluates to $\frac{y}{1 - y} = \sum_{k \ge 0} y^{k + 1}$. -/
theorem auxF_real_zero_left {y : ℝ} (hy : |y| < 1) :
    (∑' p : ℕ × ℕ, ((bivCoeff p.1 (p.2 + 1) auxF : ℚ) : ℝ) * (0 : ℝ) ^ p.1 * y ^ (p.2 + 1)) =
      y / (1 - y) ∧ (∑' k : ℕ, y ^ (k + 1)) = y / (1 - y) := by
  refine ⟨?_, by simp_rw [pow_succ']; rw [tsum_mul_left,
    tsum_geometric_of_norm_lt_one (by simpa [Real.norm_eq_abs] using hy), div_eq_mul_inv]⟩
  rw [auxF_tsum_eq_integral (by norm_num) hy]
  by_cases hy0 : y = 0
  · subst hy0; simp
  · rw [auxF_integral_closed_form (by norm_num) hy (Ne.symm hy0)]
    have h1y : 1 - y ≠ 0 := by linarith [(abs_lt.mp hy).2]
    field_simp [hy0, h1y]; ring

/-- Diagonal integral check $x = y$: for $|x| < 1$,
$x \int_0^1 \frac{dt}{(1 - xt)^3} = \frac{x(2 - x)}{2(1 - x)^2}$. -/
theorem auxF_real_diag {x : ℝ} (hx : |x| < 1) :
    x * ∫ t in (0 : ℝ)..1, 1 / (1 - x * t) ^ 3 = x * (2 - x) / (2 * (1 - x) ^ 2) := by
  by_cases hx0 : x = 0
  · subst hx0; simp
  · have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ (2 * x * (1 - x * s) ^ 2)⁻¹) (1 / (1 - x * t) ^ 3) t :=
      fun t ht ↦ ((((hasDerivAt_one_sub_mul x t).pow 2).const_mul (2 * x)).inv (mul_ne_zero
        (mul_ne_zero two_ne_zero hx0) (pow_ne_zero 2 (one_sub_mul_ne hx ht)))).congr_deriv
        (by dsimp only [Pi.pow_apply]; field_simp [hx0, one_sub_mul_ne hx ht]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (continuousOn_const.div (by fun_prop)
      fun t ht ↦ pow_ne_zero 3 (one_sub_mul_ne hx ht)).intervalIntegrable]
    have h1x : 1 - x ≠ 0 := by linarith [(abs_lt.mp hx).2]
    simp only [mul_one, mul_zero, sub_zero, one_pow]; field_simp [hx0, h1x]; ring

/-- Diagonal analytic evaluation of $F_{\mathrm{aux}}(x, x)$ for $|x| < 1$:
$F_{\mathrm{aux}}(x, x) = \frac{x(2 - x)}{2(1 - x)^2}$. -/
theorem auxF_real_diag_tsum {x : ℝ} (hx : |x| < 1) :
    (∑' p : ℕ × ℕ, ((bivCoeff p.1 (p.2 + 1) auxF : ℚ) : ℝ) * x ^ p.1 * x ^ (p.2 + 1)) =
      x * (2 - x) / (2 * (1 - x) ^ 2) := by
  rw [auxF_tsum_eq_integral hx hx]
  simpa [pow_succ'] using auxF_real_diag hx

end AuxFIntegral

/-! ### Section 3.4.1: Real & Complex Analytic $A(x, y)$ and Convergence -/

section AnalyticGenFunA

/-- Real analytic closed form of $A(x, y)$:
$A(x, y) = -\frac{y \log((1 - x)(1 - xy))}{(1 + y - xy)^2} + \frac{x y^2}{(1 - xy)(1 + y - xy)} +
\frac{1}{1 - x}$. -/
noncomputable def genFunAReal (x y : ℝ) : ℝ :=
  -(y * Real.log ((1 - x) * (1 - x * y))) / (1 + y - x * y) ^ 2 +
    x * y ^ 2 / ((1 - x * y) * (1 + y - x * y)) + (1 - x)⁻¹

/-- Definitional unfolding of `Papers.arxiv_2602_07822.genFunAReal`. -/
theorem genFunAReal_def (x y : ℝ) :
    genFunAReal x y = -(y * Real.log ((1 - x) * (1 - x * y))) / (1 + y - x * y) ^ 2 +
      x * y ^ 2 / ((1 - x * y) * (1 + y - x * y)) + (1 - x)⁻¹ := by rfl

/-- Complex analytic closed form of $A(x, y)$, using principal complex logarithms
`Complex.log (1 - x) + Complex.log (1 - x * y)` so branch cuts match the Taylor series on
$\|x\| < 1, \|xy\| < 1$. -/
noncomputable def genFunAComplex (x y : ℂ) : ℂ :=
  -(y * (Complex.log (1 - x) + Complex.log (1 - x * y))) / (1 + y - x * y) ^ 2 +
    x * y ^ 2 / ((1 - x * y) * (1 + y - x * y)) + (1 - x)⁻¹

/-- Definitional unfolding of `Papers.arxiv_2602_07822.genFunAComplex`. -/
theorem genFunAComplex_def (x y : ℂ) :
    genFunAComplex x y =
      -(y * (Complex.log (1 - x) + Complex.log (1 - x * y))) / (1 + y - x * y) ^ 2 +
        x * y ^ 2 / ((1 - x * y) * (1 + y - x * y)) + (1 - x)⁻¹ := by rfl

/-- Nonnegativity of `recipBinom n m`. -/
theorem recipBinom_nonneg (n m : ℕ) : (0 : ℚ) ≤ recipBinom n m := by
  rw [recipBinom_def]; positivity

/-- Upper bound `recipBinom n m ≤ 1`. -/
theorem recipBinom_le_one (n m : ℕ) : recipBinom n m ≤ 1 := by
  by_cases h : m ≤ n
  · rw [recipBinom_def]; exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.choose_pos h)
  · rw [recipBinom_of_lt (not_le.mp h)]; norm_num

private lemma reCLM_biv_term (F : MvPowerSeries (Fin 2) ℚ) (x y : ℝ) (n m : ℕ) :
    Complex.reCLM (((bivCoeff n m F : ℚ) : ℂ) * (x : ℂ) ^ n * (y : ℂ) ^ m) =
      ((bivCoeff n m F : ℚ) : ℝ) * x ^ n * y ^ m := by
  rw [show ((bivCoeff n m F : ℚ) : ℂ) * (x : ℂ) ^ n * (y : ℂ) ^ m =
    ((((bivCoeff n m F : ℚ) : ℝ) * x ^ n * y ^ m : ℝ) : ℂ) by push_cast; rfl,
    Complex.reCLM_apply, Complex.ofReal_re]

/-- Transfer bivariate and row-grouped `Summable` from `ℂ` to `ℝ` along real arguments for any
rational bivariate power series `F`. -/
theorem reCLM_biv_summable (F : MvPowerSeries (Fin 2) ℚ) {x y : ℝ} (b : ℕ → ℕ)
    (h1 : Summable fun p : ℕ × ℕ ↦
      ((bivCoeff p.1 p.2 F : ℚ) : ℂ) * (x : ℂ) ^ p.1 * (y : ℂ) ^ p.2)
    (h2 : Summable fun n : ℕ ↦
      ∑ m ∈ Finset.range (b n), ((bivCoeff n m F : ℚ) : ℂ) * (x : ℂ) ^ n * (y : ℂ) ^ m) :
    Summable (fun p : ℕ × ℕ ↦ ((bivCoeff p.1 p.2 F : ℚ) : ℝ) * x ^ p.1 * y ^ p.2) ∧
    Summable (fun n : ℕ ↦ ∑ m ∈ Finset.range (b n), ((bivCoeff n m F : ℚ) : ℝ) * x ^ n * y ^ m) :=
  ⟨(Complex.reCLM.summable h1).congr fun p ↦ reCLM_biv_term F x y p.1 p.2,
    (Complex.reCLM.summable h2).congr fun n ↦ by
      rw [map_sum]; exact Finset.sum_congr rfl fun m _ ↦ reCLM_biv_term F x y n m⟩

/-- Transfer bivariate and row-grouped `HasSum` from `ℂ` to `ℝ` along real arguments for any
rational bivariate power series `F`. -/
theorem reCLM_biv_hasSum (F : MvPowerSeries (Fin 2) ℚ) {x y : ℝ} (b : ℕ → ℕ)
    {Sc : ℂ} {Sr : ℝ} (hre : Complex.reCLM Sc = Sr)
    (h1 : HasSum (fun p : ℕ × ℕ ↦
      ((bivCoeff p.1 p.2 F : ℚ) : ℂ) * (x : ℂ) ^ p.1 * (y : ℂ) ^ p.2) Sc)
    (h2 : HasSum (fun n : ℕ ↦
      ∑ m ∈ Finset.range (b n), ((bivCoeff n m F : ℚ) : ℂ) * (x : ℂ) ^ n * (y : ℂ) ^ m) Sc) :
    HasSum (fun p : ℕ × ℕ ↦ ((bivCoeff p.1 p.2 F : ℚ) : ℝ) * x ^ p.1 * y ^ p.2) Sr ∧
    HasSum (fun n : ℕ ↦ ∑ m ∈ Finset.range (b n), ((bivCoeff n m F : ℚ) : ℝ) * x ^ n * y ^ m) Sr :=
  ⟨(hre ▸ Complex.reCLM.hasSum h1).congr_fun fun p ↦ (reCLM_biv_term F x y p.1 p.2).symm,
    (hre ▸ Complex.reCLM.hasSum h2).congr_fun fun n ↦ by
      rw [map_sum]; exact Finset.sum_congr rfl fun m _ ↦ (reCLM_biv_term F x y n m).symm⟩

private lemma summable_row_of_biv {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (f : ℕ → ℕ → E) (hf : Summable fun p : ℕ × ℕ ↦ f p.1 p.2) (bound : ℕ → ℕ)
    (hvan : ∀ n m, bound n ≤ m → f n m = 0) :
    Summable fun n : ℕ ↦ ∑ m ∈ Finset.range (bound n), f n m :=
  hf.prod.congr fun n ↦ tsum_eq_sum (s := Finset.range (bound n)) fun m hm ↦
    hvan n m (not_lt.mp (Finset.mem_range.not.mp hm))

private lemma real_dom_to_complex {x y : ℝ} (hx : |x| < 1) (hxy : |x * y| < 1) :
    ‖(x : ℂ)‖ < 1 ∧ ‖(x : ℂ) * (y : ℂ)‖ < 1 :=
  ⟨by simpa [Complex.norm_real, Real.norm_eq_abs] using hx,
    by rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]; exact hxy⟩

private lemma real_den_to_complex {x y : ℝ} (hd : 1 + y - x * y ≠ 0) :
    (1 : ℂ) + (y : ℂ) - (x : ℂ) * (y : ℂ) ≠ 0 := by exact_mod_cast hd

private lemma pow_mul_pow_le_max_pow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {n m : ℕ}
    (hmn : m ≤ n) : a ^ n * b ^ m ≤ (max a (a * b)) ^ n := by
  have h1 : a ≤ max a (a * b) := le_max_left _ _
  have h2 : a * b ≤ max a (a * b) := le_max_right _ _
  rw [← Nat.sub_add_cancel hmn, pow_add a (n - m) m, mul_assoc, ← mul_pow, pow_add (max _ _) _ m]
  exact mul_le_mul (pow_le_pow_left₀ ha h1 _) (pow_le_pow_left₀ (mul_nonneg ha hb) h2 _)
    (pow_nonneg (mul_nonneg ha hb) _) (pow_nonneg (ha.trans h1) _)

private lemma summable_triangle_max_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun p : ℕ × ℕ ↦ if p.2 ≤ p.1 then r ^ p.1 else 0 := by
  rw [summable_prod_of_nonneg (fun p ↦ by split_ifs <;> positivity)]
  refine ⟨fun n ↦ summable_of_ne_finset_zero (s := Finset.range (n + 1)) fun m hm ↦
    ite_eq_right (by simp only [Finset.mem_range, not_lt] at hm; omega), ?_⟩
  have hrow : ∀ n : ℕ, (∑' m : ℕ, if m ≤ n then r ^ n else 0) = ((n : ℝ) + 1) * r ^ n := fun n ↦ by
    rw [tsum_eq_sum (s := Finset.range (n + 1)) fun m hm ↦
        ite_eq_right (by simp only [Finset.mem_range, not_lt] at hm; omega),
      Finset.sum_congr rfl fun _ hm ↦ ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))]
    simp [add_mul]
  simp_rw [hrow]
  exact ((summable_pow_mul_geometric_of_norm_lt_one 1 (by rwa [Real.norm_of_nonneg hr0])).congr
    fun n ↦ by simp : Summable fun n : ℕ ↦ (n : ℝ) * r ^ n).add
      (summable_geometric_of_lt_one hr0 hr1) |>.congr fun n ↦ by ring

/-- Absolute summability of the bivariate complex series for $A(x, y)$ on $\|x\| < 1$,
$\|xy\| < 1$, as well as its row-grouped series. -/
theorem genFunA_complex_summable {x y : ℂ} (hx : ‖x‖ < 1) (hxy : ‖x * y‖ < 1) :
    Summable (fun p : ℕ × ℕ ↦ (recipBinom p.1 p.2 : ℂ) * x ^ p.1 * y ^ p.2) ∧
    Summable (fun n : ℕ ↦ ∑ m ∈ Finset.range (n + 1), (recipBinom n m : ℂ) * x ^ n * y ^ m) := by
  let r : ℝ := max ‖x‖ (‖x‖ * ‖y‖)
  have hdom : ∀ p : ℕ × ℕ, ‖(recipBinom p.1 p.2 : ℂ) * x ^ p.1 * y ^ p.2‖ ≤
      if p.2 ≤ p.1 then r ^ p.1 else 0 := fun p ↦ by
    by_cases hp : p.2 ≤ p.1
    · rw [ite_eq_left hp, norm_mul, norm_mul, norm_pow, norm_pow]
      have hrb0 : (0 : ℝ) ≤ recipBinom p.1 p.2 := by exact_mod_cast recipBinom_nonneg p.1 p.2
      have hrb1 : (recipBinom p.1 p.2 : ℝ) ≤ 1 := by exact_mod_cast recipBinom_le_one p.1 p.2
      rw [show (recipBinom p.1 p.2 : ℂ) = ((recipBinom p.1 p.2 : ℝ) : ℂ) by norm_cast,
        Complex.norm_of_nonneg hrb0]
      calc (recipBinom p.1 p.2 : ℝ) * ‖x‖ ^ p.1 * ‖y‖ ^ p.2
          ≤ 1 * ‖x‖ ^ p.1 * ‖y‖ ^ p.2 := by gcongr
        _ ≤ r ^ p.1 := by simpa using pow_mul_pow_le_max_pow (norm_nonneg x) (norm_nonneg y) hp
    · rw [recipBinom_of_lt (not_le.mp hp), Rat.cast_zero, zero_mul, zero_mul, norm_zero,
        ite_eq_right hp]
  have hs := Summable.of_norm_bounded (summable_triangle_max_pow
    ((norm_nonneg x).trans (le_max_left _ _)) (max_lt hx (by rwa [← norm_mul]))) hdom
  exact ⟨hs, summable_row_of_biv _ hs (· + 1) fun n m hm ↦ by
    rw [recipBinom_of_lt hm, Rat.cast_zero, zero_mul, zero_mul]⟩

/-- Absolute summability of the bivariate real series for $A(x, y)$ on $|x| < 1, |xy| < 1$,
together with its row-grouped series. -/
theorem genFunA_real_summable {x y : ℝ} (hx : |x| < 1) (hxy : |x * y| < 1) :
    Summable (fun p : ℕ × ℕ ↦ (recipBinom p.1 p.2 : ℝ) * x ^ p.1 * y ^ p.2) ∧
    Summable (fun n : ℕ ↦ ∑ m ∈ Finset.range (n + 1), (recipBinom n m : ℝ) * x ^ n * y ^ m) := by
  obtain ⟨hxC, hxyC⟩ := real_dom_to_complex hx hxy
  obtain ⟨h1, h2⟩ := genFunA_complex_summable hxC hxyC
  simpa only [bivCoeff_genFunA] using reCLM_biv_summable genFunA (· + 1)
    (by simpa only [bivCoeff_genFunA] using h1) (by simpa only [bivCoeff_genFunA] using h2)

/-- Reciprocal-binomial row recurrence:
$(1 + y)(n + 1) R_{n+1}(y) - y(n + 2) R_n(y) = (n + 1)(1 + y^{n+2})$. -/
theorem row_recurrence_recipBinom (n : ℕ) (y : ℂ) :
    (1 + y) * ((n : ℂ) + 1) * (∑ m ∈ Finset.range (n + 2), (recipBinom (n + 1) m : ℂ) * y ^ m) -
      y * ((n : ℂ) + 2) * (∑ m ∈ Finset.range (n + 1), (recipBinom n m : ℂ) * y ^ m) =
      ((n : ℂ) + 1) * (1 + y ^ (n + 2)) := by
  have hfn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn1 : ((n : ℚ) + 1) ≠ 0 := by positivity
  let S : ℂ := ∑ m ∈ Finset.range (n + 1), (recipBinom n m : ℂ) * y ^ m
  let D : ℂ := ∑ m ∈ Finset.range (n + 1), (m : ℂ) * (recipBinom n m : ℂ) * y ^ m
  let S' : ℂ := ∑ m ∈ Finset.range (n + 2), (recipBinom (n + 1) m : ℂ) * y ^ m
  have hA : ((n : ℂ) + 1) * S' = y * (D + S) + ((n : ℂ) + 1) := by
    dsimp only [S', D, S]
    rw [Finset.sum_range_succ' _ (n + 1), recipBinom_zero_right, Rat.cast_one, pow_zero, mul_one,
      mul_add, mul_one, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hq : ((n : ℂ) + 1) * (recipBinom (n + 1) (m + 1) : ℂ) =
        ((m : ℂ) + 1) * (recipBinom n m : ℂ) := by exact_mod_cast (by
      rw [recipBinom_eq_factorial_div (Nat.succ_le_succ hm'), recipBinom_eq_factorial_div hm',
        Nat.succ_sub_succ_eq_sub, Nat.factorial_succ m, Nat.factorial_succ n]
      push_cast; field_simp [hfn, hn1] :
      ((n : ℚ) + 1) * recipBinom (n + 1) (m + 1) = ((m : ℚ) + 1) * recipBinom n m)
    rw [pow_succ', ← mul_assoc, ← mul_assoc, hq]; ring
  have hB : ((n : ℂ) + 1) * S' = ((n : ℂ) + 1) * S - D + ((n : ℂ) + 1) * y ^ (n + 1) := by
    dsimp only [S', D, S]
    rw [Finset.sum_range_succ _ (n + 1), recipBinom_self, Rat.cast_one, one_mul, mul_add,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hq : ((n : ℂ) + 1) * (recipBinom (n + 1) m : ℂ) =
        ((n : ℂ) + 1 - m) * (recipBinom n m : ℂ) := by exact_mod_cast (by
      rw [recipBinom_eq_factorial_div (Nat.le_succ_of_le hm'), recipBinom_eq_factorial_div hm',
        Nat.succ_sub hm', Nat.factorial_succ (n - m), Nat.factorial_succ n]
      push_cast [Nat.cast_sub hm']; field_simp [hfn, hn1]; ring :
      ((n : ℚ) + 1) * recipBinom (n + 1) m = ((n : ℚ) + 1 - m) * recipBinom n m)
    rw [← mul_assoc, hq]; ring
  rw [pow_succ y (n + 1)]; linear_combination hA + y * hB

/-- Closed-form `HasSum` evaluation for the row-grouped series of $I(x, y)$ on
$\|x\| < 1, \|xy\| < 1, 1 + y - xy \ne 0$. -/
theorem complex_hasSum_row_I {x y : ℂ} (hx : ‖x‖ < 1) (hxy : ‖x * y‖ < 1)
    (hd : 1 + y - x * y ≠ 0) :
    HasSum (fun n : ℕ ↦
      (∑ m ∈ Finset.range (n + 1), (recipBinom n m : ℂ) * y ^ m) * x ^ (n + 1) / (n + 1 : ℂ))
      (-(Complex.log (1 - x) + Complex.log (1 - x * y)) / (1 + y - x * y)) := by
  let Rrow : ℕ → ℂ := fun n ↦ ∑ m ∈ Finset.range (n + 1), (recipBinom n m : ℂ) * y ^ m
  let u : ℕ → ℂ := fun n ↦ Rrow n * x ^ (n + 1) / (n + 1 : ℂ)
  have hu_summ : Summable u := by
    obtain ⟨_, hrow⟩ := genFunA_complex_summable hx hxy
    refine Summable.of_norm_bounded (hrow.mul_left x).norm fun n ↦ ?_
    have hmul : x * ∑ m ∈ Finset.range (n + 1), (recipBinom n m : ℂ) * x ^ n * y ^ m =
        Rrow n * x ^ (n + 1) := by
      dsimp only [Rrow]; rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [pow_succ]; ring
    have hnc : ‖(n + 1 : ℂ)‖ = (n + 1 : ℝ) := by rw [← Nat.cast_add_one, Complex.norm_natCast]; simp
    dsimp only [u]; rw [← hmul, norm_div, hnc]
    exact div_le_self (norm_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hu_shift : HasSum (fun n ↦ u (n + 1)) ((∑' n, u n) - x) := by
    simpa [u, Rrow, Finset.sum_range_one] using (hasSum_nat_add_iff' 1).mpr hu_summ.hasSum
  have htail : ∀ {z : ℂ}, ‖z‖ < 1 →
      HasSum (fun n : ℕ ↦ z ^ (n + 2) / (n + 2 : ℂ)) (-Complex.log (1 - z) - z) := fun hz ↦ by
    simpa [Finset.sum_range_one, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using
      (hasSum_nat_add_iff' 1).mpr (Complex.hasSum_taylorSeries_neg_log' hz)
  have hrec : ∀ n : ℕ, (1 + y) * u (n + 1) - x * y * u n =
      x ^ (n + 2) / (n + 2 : ℂ) + (x * y) ^ (n + 2) / (n + 2 : ℂ) := fun n ↦ by
    have hn1 : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
    have hn2 : ((n : ℂ) + 2) ≠ 0 := by exact_mod_cast (show n + 2 ≠ 0 by omega)
    have hr := row_recurrence_recipBinom n y
    dsimp only [u, Rrow] at hr ⊢; push_cast
    rw [show ((n : ℂ) + 1 + 1) = (n : ℂ) + 2 by ring]; field_simp [hn1, hn2]
    rw [mul_pow, pow_succ x (n + 1)]; linear_combination (x ^ (n + 1) * x) * hr
  have heq := ((hu_shift.mul_left (1 + y)).sub (hu_summ.hasSum.mul_left (x * y))).unique
    (((htail hx).add (htail hxy)).congr_fun hrec)
  have hU : ∑' n, u n = -(Complex.log (1 - x) + Complex.log (1 - x * y)) / (1 + y - x * y) := by
    rw [eq_div_iff hd, mul_comm]; linear_combination heq
  exact hU ▸ hu_summ.hasSum

/-- Closed-form `HasSum` evaluation of the complex bivariate and row-grouped series for $A(x, y)$
on $\|x\| < 1, \|xy\| < 1, 1 + y - xy \ne 0$. -/
theorem genFunA_complex_hasSum {x y : ℂ} (hx : ‖x‖ < 1) (hxy : ‖x * y‖ < 1)
    (hd : 1 + y - x * y ≠ 0) :
    HasSum (fun p : ℕ × ℕ ↦ (recipBinom p.1 p.2 : ℂ) * x ^ p.1 * y ^ p.2)
      (genFunAComplex x y) ∧
    HasSum (fun n : ℕ ↦ ∑ m ∈ Finset.range (n + 1), (recipBinom n m : ℂ) * x ^ n * y ^ m)
      (genFunAComplex x y) := by
  obtain ⟨hs_prod, hs_row⟩ := genFunA_complex_summable hx hxy
  let Rrow : ℕ → ℂ := fun n ↦ ∑ m ∈ Finset.range (n + 1), (recipBinom n m : ℂ) * y ^ m
  let c : ℕ → ℂ := fun n ↦ ∑ m ∈ Finset.range (n + 1), (recipBinom n m : ℂ) * x ^ n * y ^ m
  have hc_eq : ∀ n, c n = Rrow n * x ^ n := fun n ↦ by
    dsimp only [c, Rrow]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun m _ ↦ by ring
  let S : ℂ := ∑' n, c n
  have hc_shift : HasSum (fun n ↦ c (n + 1)) (S - 1) := by
    simpa [c, Finset.sum_range_one] using (hasSum_nat_add_iff' 1).mpr hs_row.hasSum
  have hgx : HasSum (fun n : ℕ ↦ x ^ (n + 1)) (x / (1 - x)) := by
    simpa [pow_succ', div_eq_mul_inv] using (hasSum_geometric_of_norm_lt_one hx).mul_left x
  have hgxy : HasSum (fun n : ℕ ↦ y * (x * y) ^ (n + 1)) (x * y ^ 2 / (1 - x * y)) :=
    ((hasSum_geometric_of_norm_lt_one hxy).mul_left (x * y ^ 2)).congr_fun fun n ↦ by
      rw [pow_succ']; ring
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr fun h ↦ by rw [← h, norm_one] at hx; exact lt_irrefl 1 hx
  have h1xy : 1 - x * y ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    rw [← h, norm_one] at hxy; exact lt_irrefl 1 hxy
  have hrec' : ∀ n : ℕ, (1 + y) * c (n + 1) - x * y * c n -
      y * (Rrow n * x ^ (n + 1) / (n + 1 : ℂ)) = x ^ (n + 1) + y * (x * y) ^ (n + 1) := fun n ↦ by
    rw [hc_eq (n + 1), hc_eq n]
    have hn1 : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
    have hr := row_recurrence_recipBinom n y
    dsimp only [Rrow] at hr ⊢; field_simp [hn1]; rw [pow_succ y (n + 1)] at hr
    rw [mul_pow, pow_succ x n]; linear_combination (x ^ n * x) * hr
  have heq := (((hc_shift.mul_left (1 + y)).sub (hs_row.hasSum.mul_left (x * y))).sub
    ((complex_hasSum_row_I hx hxy hd).mul_left y)).unique ((hgx.add hgxy).congr_fun hrec')
  have hS : S = genFunAComplex x y := by
    rw [genFunAComplex_def]; apply mul_left_cancel₀ hd
    have hlin : (1 + y - x * y) * S = -(y * (Complex.log (1 - x) + Complex.log (1 - x * y))) /
        (1 + y - x * y) + x * y ^ 2 / (1 - x * y) + (1 + y - x * y) * (1 - x)⁻¹ := by
      rw [show (1 + y - x * y) * (1 - x)⁻¹ = 1 + y + x / (1 - x) by field_simp [h1x]; ring]
      dsimp only [S]; linear_combination heq
    rw [hlin]
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hd h1xy) h1x)
    have hL : (1 + y - x * y) * (1 - x * y) * (1 - x) *
        (-(y * (Complex.log (1 - x) + Complex.log (1 - x * y))) / (1 + y - x * y) +
          x * y ^ 2 / (1 - x * y) + (1 + y - x * y) * (1 - x)⁻¹) =
        -(y * (Complex.log (1 - x) + Complex.log (1 - x * y))) * (1 - x * y) * (1 - x) +
          x * y ^ 2 * (1 + y - x * y) * (1 - x) +
          (1 + y - x * y) ^ 2 * (1 - x * y) := by
      rw [mul_add, mul_add]
      have hd1 : (1 + y - x * y) * (1 - x * y) * (1 - x) *
          (-(y * (Complex.log (1 - x) + Complex.log (1 - x * y))) / (1 + y - x * y)) =
          -(y * (Complex.log (1 - x) + Complex.log (1 - x * y))) * (1 - x * y) * (1 - x) := by
        rw [div_eq_mul_inv]; linear_combination -((y * (Complex.log (1 - x) +
          Complex.log (1 - x * y))) * (1 - x * y) * (1 - x)) * (mul_inv_cancel₀ hd)
      have hd2 : (1 + y - x * y) * (1 - x * y) * (1 - x) * (x * y ^ 2 / (1 - x * y)) =
          x * y ^ 2 * (1 + y - x * y) * (1 - x) := by
        rw [div_eq_mul_inv]; linear_combination
          (x * y ^ 2 * (1 + y - x * y) * (1 - x)) * (mul_inv_cancel₀ h1xy)
      have hd3 : (1 + y - x * y) * (1 - x * y) * (1 - x) * ((1 + y - x * y) * (1 - x)⁻¹) =
          (1 + y - x * y) ^ 2 * (1 - x * y) := by
        linear_combination ((1 + y - x * y) ^ 2 * (1 - x * y)) * (mul_inv_cancel₀ h1x)
      rw [hd1, hd2, hd3]
    have hR : (1 + y - x * y) * (1 - x * y) * (1 - x) *
        ((1 + y - x * y) *
          (-(y * (Complex.log (1 - x) + Complex.log (1 - x * y))) / (1 + y - x * y) ^ 2 +
            x * y ^ 2 / ((1 - x * y) * (1 + y - x * y)) + (1 - x)⁻¹)) =
        -(y * (Complex.log (1 - x) + Complex.log (1 - x * y))) * (1 - x * y) * (1 - x) +
          x * y ^ 2 * (1 + y - x * y) * (1 - x) +
          (1 + y - x * y) ^ 2 * (1 - x * y) := by
      rw [mul_add, mul_add, mul_add, mul_add]
      have hd1 : (1 + y - x * y) * (1 - x * y) * (1 - x) * ((1 + y - x * y) *
          (-(y * (Complex.log (1 - x) + Complex.log (1 - x * y))) / (1 + y - x * y) ^ 2)) =
          -(y * (Complex.log (1 - x) + Complex.log (1 - x * y))) * (1 - x * y) * (1 - x) := by
        rw [div_eq_mul_inv]; linear_combination -((y * (Complex.log (1 - x) +
          Complex.log (1 - x * y))) * (1 - x * y) * (1 - x)) *
          (mul_inv_cancel₀ (pow_ne_zero 2 hd))
      have hd2 : (1 + y - x * y) * (1 - x * y) * (1 - x) * ((1 + y - x * y) *
          (x * y ^ 2 / ((1 - x * y) * (1 + y - x * y)))) =
          x * y ^ 2 * (1 + y - x * y) * (1 - x) := by
        rw [div_eq_mul_inv]; linear_combination (x * y ^ 2 * (1 + y - x * y) * (1 - x)) *
          (mul_inv_cancel₀ (mul_ne_zero h1xy hd))
      have hd3 : (1 + y - x * y) * (1 - x * y) * (1 - x) * ((1 + y - x * y) * (1 - x)⁻¹) =
          (1 + y - x * y) ^ 2 * (1 - x * y) := by
        linear_combination ((1 + y - x * y) ^ 2 * (1 - x * y)) * (mul_inv_cancel₀ h1x)
      rw [hd1, hd2, hd3]
    calc _ = (1 + y - x * y) * (1 - x * y) * (1 - x) * _ := by ring
      _ = _ := hL.trans hR.symm
  have hprod : ∑' p : ℕ × ℕ, (recipBinom p.1 p.2 : ℂ) * x ^ p.1 * y ^ p.2 = S := by
    rw [hs_prod.tsum_prod]
    exact tsum_congr fun n ↦ tsum_eq_sum (s := Finset.range (n + 1)) fun m hm ↦ by
      rw [recipBinom_of_lt (Finset.mem_range.not.mp hm |> not_lt.mp), Rat.cast_zero, zero_mul,
        zero_mul]
  exact ⟨(hprod.trans hS) ▸ hs_prod.hasSum, hS ▸ hs_row.hasSum⟩

/-- Agreement of `genFunAComplex` with `(genFunAReal x y : ℂ)` on the real convergence domain
$|x| < 1, |xy| < 1$. -/
theorem genFunAComplex_ofReal {x y : ℝ} (hx : |x| < 1) (hxy : |x * y| < 1) :
    genFunAComplex (x : ℂ) (y : ℂ) = (genFunAReal x y : ℂ) := by
  have h1x : 0 < 1 - x := by linarith [(abs_lt.mp hx).2]
  have h1xy : 0 < 1 - x * y := by linarith [(abs_lt.mp hxy).2]
  rw [genFunAComplex_def, genFunAReal_def,
    show (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; rfl,
    show (1 : ℂ) - (x : ℂ) * (y : ℂ) = ((1 - x * y : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_log h1x.le, ← Complex.ofReal_log h1xy.le, ← Complex.ofReal_add,
    ← Real.log_mul h1x.ne' h1xy.ne']; push_cast; rfl

/-- Closed-form `HasSum` evaluation of the real bivariate and row-grouped series for $A(x, y)$
on $|x| < 1, |xy| < 1, 1 + y - xy \ne 0$. -/
theorem genFunA_real_hasSum {x y : ℝ} (hx : |x| < 1) (hxy : |x * y| < 1)
    (hd : 1 + y - x * y ≠ 0) :
    HasSum (fun p : ℕ × ℕ ↦ (recipBinom p.1 p.2 : ℝ) * x ^ p.1 * y ^ p.2) (genFunAReal x y) ∧
    HasSum (fun n : ℕ ↦ ∑ m ∈ Finset.range (n + 1), (recipBinom n m : ℝ) * x ^ n * y ^ m)
      (genFunAReal x y) := by
  obtain ⟨hxC, hxyC⟩ := real_dom_to_complex hx hxy
  obtain ⟨h1, h2⟩ := genFunA_complex_hasSum hxC hxyC (real_den_to_complex hd)
  have hre : Complex.reCLM (genFunAComplex (x : ℂ) (y : ℂ)) = genFunAReal x y := by
    rw [genFunAComplex_ofReal hx hxy, Complex.reCLM_apply, Complex.ofReal_re]
  simpa only [bivCoeff_genFunA] using reCLM_biv_hasSum genFunA (· + 1) hre
    (by simpa only [bivCoeff_genFunA] using h1) (by simpa only [bivCoeff_genFunA] using h2)

end AnalyticGenFunA

/-! ### Section 3.4: Domain Specializations & Compiled-Source Discrepancies -/

section DomainSpecializationsAndErrata

/-- Convergence domain specialization at $y = 1$: $|x| < 1$ implies
$|x| < 1 \land |x \cdot 1| < 1 \land 1 + 1 - x \cdot 1 \ne 0$. -/
theorem conv_domain_y_one {x : ℝ} (hx : |x| < 1) :
    |x| < 1 ∧ |x * (1 : ℝ)| < 1 ∧ 1 + (1 : ℝ) - x * 1 ≠ 0 :=
  ⟨hx, by simpa using hx, by linarith [(abs_lt.mp hx).2]⟩

/-- Diagonal convergence domain specialization $x = y$:
$|x| < \frac{\sqrt{5} - 1}{2}$ implies $|x| < 1 \land |x^2| < 1 \land 1 + x - x^2 \ne 0$. -/
theorem conv_domain_diag {x : ℝ} (hx : |x| < (Real.sqrt 5 - 1) / 2) :
    |x| < 1 ∧ |x * x| < 1 ∧ 1 + x - x * x ≠ 0 := by
  let φ : ℝ := (Real.sqrt 5 - 1) / 2
  have hsqrt5_gt : 1 < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hsqrt5_lt : Real.sqrt 5 < 3 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hφ0 : 0 < φ := by dsimp only [φ]; linarith
  have hφ1 : φ < 1 := by dsimp only [φ]; linarith
  have hx1 : |x| < 1 := hx.trans hφ1
  have hφsq : φ ^ 2 + φ = 1 := by
    rw [show φ ^ 2 + φ = ((Real.sqrt 5) ^ 2 - 2 * Real.sqrt 5 + 1) / 4 + (Real.sqrt 5 - 1) / 2
      from by dsimp only [φ]; ring, Real.sq_sqrt (by norm_num)]; ring
  have hsq : |x| ^ 2 < φ ^ 2 := sq_lt_sq' (by linarith [abs_nonneg x, hφ0]) hx
  have hsum : |x| ^ 2 + |x| < 1 := by change |x| < φ at hx; linarith
  have hsub : |x * x - x| < 1 := (abs_sub _ _).trans_lt (by simpa [abs_mul, sq] using hsum)
  have hxx : |x * x| < 1 := by
    rw [abs_mul]; exact (mul_lt_mul' hx1.le hx1 (abs_nonneg x) zero_lt_one).trans_eq (one_mul 1)
  exact ⟨hx1, hxx, by linarith [(abs_lt.mp hsub).2]⟩

/-- Convergence domain verification at $(x, y) = (1/2, 1)$. -/
theorem conv_domain_half_one :
    |(1 / 2 : ℝ)| < 1 ∧ |(1 / 2 : ℝ) * 1| < 1 ∧ 1 + (1 : ℝ) - (1 / 2 : ℝ) * 1 ≠ 0 := by norm_num

/-- Convergence domain verification at $(x, y) = (1/2, 1/2)$. -/
theorem conv_domain_half_half :
    |(1 / 2 : ℝ)| < 1 ∧ |(1 / 2 : ℝ) * (1 / 2)| < 1 ∧
      1 + (1 / 2 : ℝ) - (1 / 2 : ℝ) * (1 / 2) ≠ 0 := by norm_num

/-- **Erratum 4 (lines 558, 565)**: the printed asymptotic criterion
$|x| \max_{0 \le \alpha \le 1} (|y|^\alpha / \rho(\alpha)) < 1$ inverts $\rho(\alpha)$. At
$x = 3/4, y = 1, \alpha = 1/2$, $\rho(1/2) = 1/2$ and $|x| (|y|^{1/2} / \rho(1/2)) = 3/2 \ge 1$,
even though the real series for $A(3/4, 1)$ converges absolutely to `genFunAReal (3 / 4) 1`. -/
theorem erratum_conv_asympt_inverted :
    let ρ : ℝ → ℝ := fun α ↦ α ^ α * (1 - α) ^ (1 - α)
    let x : ℝ := 3 / 4; let y : ℝ := 1; let α : ℝ := 1 / 2
    α ∈ Icc (0 : ℝ) 1 ∧ ρ α = 1 / 2 ∧ 1 ≤ |x| * (|y| ^ α / ρ α) ∧
    (Summable (fun p : ℕ × ℕ ↦ (recipBinom p.1 p.2 : ℝ) * x ^ p.1 * y ^ p.2) ∧
      HasSum (fun p : ℕ × ℕ ↦ (recipBinom p.1 p.2 : ℝ) * x ^ p.1 * y ^ p.2)
        (genFunAReal x y)) := by
  intro ρ x y α
  have hρ : ρ α = 1 / 2 := by
    dsimp only [ρ, α]; rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.rpow_add (by norm_num)]
    norm_num
  refine ⟨⟨by norm_num, by norm_num⟩, hρ, by rw [hρ]; norm_num [x, y],
    (genFunA_real_summable (x := x) (y := y) (by norm_num) (by norm_num)).1,
    (genFunA_real_hasSum (x := x) (y := y) (by norm_num) (by norm_num) (by norm_num)).1⟩

/-- **Erratum 4 (line 580)**: the specialization "$x = 1: |y| < 1$" omits $|x| < 1$.
At $x = 1, y = 0$, we have $|y| < 1$ and $|1 + y - xy| > 0$, yet every row sum
$\sum_{m = 0}^n \binom{n}{m}^{-1} 1^n 0^m$ equals $1$, so neither the row-grouped series nor the
bivariate series is `Summable`. -/
theorem erratum_conv_x_one_diverges :
    let x : ℝ := 1; let y : ℝ := 0
    |y| < 1 ∧ 0 < |1 + y - x * y| ∧
    (∀ n : ℕ, (∑ m ∈ Finset.range (n + 1), (recipBinom n m : ℝ) * x ^ n * y ^ m) = 1) ∧
    ¬ Summable (fun n : ℕ ↦
      ∑ m ∈ Finset.range (n + 1), (recipBinom n m : ℝ) * x ^ n * y ^ m) ∧
    ¬ Summable (fun p : ℕ × ℕ ↦ (recipBinom p.1 p.2 : ℝ) * x ^ p.1 * y ^ p.2) := by
  intro x y
  have hrow : ∀ n : ℕ, (∑ m ∈ Finset.range (n + 1), (recipBinom n m : ℝ) * x ^ n * y ^ m) = 1 :=
    fun n ↦ by rw [Finset.sum_eq_single 0 (fun _ _ hb ↦ by simp [y, hb]) (by simp)]; simp [x, y]
  refine ⟨by norm_num [y], by norm_num [x, y], hrow, ?_, ?_⟩
  · intro hs
    exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds.congr fun n ↦ (hrow n).symm)
      hs.tendsto_atTop_zero)
  · intro hbiv
    have hsub : Summable (fun _ : ℕ ↦ (1 : ℝ)) :=
      (hbiv.comp_injective (fun _ _ h ↦ (Prod.mk.inj h).1 : Function.Injective (·, 0))).congr
        fun n ↦ by simp [x, y]
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hsub.tendsto_atTop_zero)

end DomainSpecializationsAndErrata

end Papers.arxiv_2602_07822
