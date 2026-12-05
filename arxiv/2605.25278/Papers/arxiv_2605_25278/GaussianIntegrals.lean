module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shivang Rawat, Flaviano Morone, David J.
   Heeger, Stefano Martiniani, "Exact Variance and Fano Factor for Arbitrary Level Crossings in
   Stationary Gaussian Processes", arXiv:2605.25278, https://arxiv.org/abs/2605.25278. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Prod
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
public import TauCeti.Analysis.SpecialFunctions.OwensT

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import TauCeti.Probability.Distributions.Gaussian.OwensT

/-!
# Asymmetric Bivariate Gaussian and Owen's `T` Integrals for Level-Crossing Variance

Closed-form evaluations and quantitative moment bounds for the asymmetric one- and two-dimensional
Gaussian integrals in `arXiv:2605.25278` (Appendix E) that govern the exact variance and Fano
factor of arbitrary level crossings and upcrossings of stationary Gaussian processes.

After rotating the bivariate velocity coordinates `(y₁, y₂)` by `π / 4` and completing the square,
the Rice second-factorial-moment velocity integrals reduce to integrating `(y ^ 2 - x ^ 2)` over
the cone `{|x| < y}` (for upcrossings) and `|y ^ 2 - x ^ 2|` over `ℝ²` (for total crossings)
against the shifted anisotropic Gaussian weight `exp (-α * (x - γ) ^ 2 - β * y ^ 2)` with
`0 < α`, `0 < β`, and `γ ∈ ℝ`. Evaluating these integrals by integration by parts and parametric
differentiation yields closed forms in terms of `TauCeti.Real.erf`, `TauCeti.Real.erfc`, and
Owen's `T` function `Real.owensT`, which specialize at `γ = 0` (zero-level / mean-level crossings)
to elementary `Real.arctan` expressions.

## Main declarations

* `Papers.arxiv_2605_25278.integral_Ioi_abs_sq_sub_sq_mul_exp`: inner half-line
  velocity integral `∫ y in Set.Ioi |x|, (y ^ 2 - x ^ 2) * exp (-α * (x - γ) ^ 2 - β * y ^ 2)` in
  terms of `TauCeti.Real.erfc`.
* `Papers.arxiv_2605_25278.integral_abs_mul_exp_shifted_sq`: full-line shifted
  absolute-moment Gaussian integral `∫ x, |x| * exp (-α * (x - γ) ^ 2 - β * x ^ 2)`.
* `Papers.arxiv_2605_25278.integral_two_mul_sq_sub_one_mul_exp`: full-line shifted
  quadratic Gaussian integral `∫ x, (2 * x ^ 2 - 1) * exp (-(α / β) * (x - γ * √β) ^ 2)`.
* `Papers.arxiv_2605_25278.integral_Ioi_exp_shifted_linear_comb`: half-line
  exponential-linear auxiliary integral arising from integration by parts.
* `Papers.arxiv_2605_25278.integral_Ioi_exp_neg_sq_mul_erf_add_erf`: half-line
  Gaussian integral of shifted error-function sums in terms of `Real.owensT`.
* `Papers.arxiv_2605_25278.integrable_prod_abs_sq_sub_sq_mul_exp` and
  `Papers.arxiv_2605_25278.integral_sq_sub_sq_mul_exp`: joint product-measure
  integrability and signed bivariate Gaussian moment over `ℝ²`.
* `Papers.arxiv_2605_25278.integral_main`,
  `Papers.arxiv_2605_25278.integral_main_prod`, and
  `Papers.arxiv_2605_25278.integral_main_zero`: closed form of the asymmetric
  cone Gaussian integral over `{|x| < y}` for general `γ` and for `γ = 0`.
* `Papers.arxiv_2605_25278.integral_crossing`,
  `Papers.arxiv_2605_25278.integral_crossing_prod`,
  `Papers.arxiv_2605_25278.integral_crossing_zero`, and
  `Papers.arxiv_2605_25278.arctan_sub_pi_div_four_eq`: closed form of the
  asymmetric absolute-difference Gaussian integral over `ℝ²` for general `γ`, its specialization
  at `γ = 0`, and the arctangent shift identity `arctan a - π / 4 = arctan ((a - 1) / (a + 1))`.
* `Papers.arxiv_2605_25278.sqrt_mul_integral_crossing_le`: uniform upper bound
  `√(α * β) * ∫ x, ∫ y, |y ^ 2 - x ^ 2| * exp (-α * (x - γ) ^ 2 - β * y ^ 2) ≤
  8 * (1 / α + 1 / β + γ ^ 2)` for Geman–Piterbarg variance integrability.

## Source correspondence (`arxiv.tex`, `arXiv:2605.25278`)

* `\label{thrm:integral_main}` (Theorem E.2) and its zero-shift corollary (Corollary E.3):
  `integral_main`, `integral_main_prod`, `integral_main_zero`.
* `\label{thrm:integral_crossing}` (Theorem E.4), its zero-shift corollary (Corollary E.5), and
  the zero-level crossing simplification (Eq. 1256): `integral_crossing`, `integral_crossing_prod`,
  `integral_crossing_zero`, `arctan_sub_pi_div_four_eq`, `sqrt_mul_integral_crossing_le`.
* `\label{lemma:inner_integral}` (Lemma E.6): `integral_Ioi_abs_sq_sub_sq_mul_exp`.
* `\label{lemma:I1}` (Lemma E.7): `integral_abs_mul_exp_shifted_sq`.
* `\label{lemma:I21}` (Lemma E.8): `integral_two_mul_sq_sub_one_mul_exp`.
* `\label{lemma:I2221}` (Lemma E.9): `integral_Ioi_exp_shifted_linear_comb`.
* `\label{lemma:I2222}` (Lemma E.10): `integral_Ioi_exp_neg_sq_mul_erf_add_erf`.
* `\label{lemma:for_crossing}` (Lemma E.11): `integrable_prod_abs_sq_sub_sq_mul_exp`,
  `integral_sq_sub_sq_mul_exp`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Filter Set Real ProbabilityTheory
open scoped Topology

namespace Papers.arxiv_2605_25278

/-! ### Algebraic, calculus, and Gaussian moment helper lemmas -/

private lemma rpow_three_halves_eq_mul_sqrt {x : ℝ} (hx : 0 ≤ x) :
    x ^ (3 / 2 : ℝ) = x * √x := by
  rcases hx.eq_or_lt with rfl | hpos
  · norm_num
  · rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hpos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]

private lemma eq_of_hasDerivAt_eq {f g f' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hg : ∀ x, HasDerivAt g (f' x) x) (h0 : f 0 = g 0)
    (x : ℝ) : f x = g x := by
  have hd : ∀ t, HasDerivAt (f - g) 0 t := fun t ↦ by
    simpa only [sub_self] using (hf t).sub (hg t)
  have hc := is_const_of_deriv_eq_zero (fun t ↦ (hd t).differentiableAt)
    (fun t ↦ (hd t).deriv) x 0
  simp only [Pi.sub_apply] at hc
  linarith

private lemma tendsto_exp_neg_quad_atTop {p : ℝ} (hp : 0 < p) (q : ℝ) :
    Tendsto (fun x : ℝ ↦ Real.exp (-p * x ^ 2 - 2 * q * x)) atTop (𝓝 0) := by
  have hrew : ∀ᶠ x : ℝ in atTop, -p * x ^ 2 - 2 * q * x ≤ -(p / 2) * x := by
    filter_upwards [eventually_ge_atTop (max 1 ((4 * |q| + p) / p))] with x hx
    have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
    have hxp : 4 * |q| + p ≤ x * p := (div_le_iff₀ hp).mp ((le_max_right _ _).trans hx)
    nlinarith [neg_abs_le q]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
    (hrew.mono fun x hx ↦ Real.exp_le_exp.mpr hx) ?_
  exact Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (by linarith : -(p / 2) < 0))

private lemma tendsto_mul_exp_neg_mul_sq_atTop {b : ℝ} (hb : 0 < b) :
    Tendsto (fun x : ℝ ↦ x * Real.exp (-b * x ^ 2)) atTop (𝓝 0) := by
  have ho := rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg hb 1
  have ht : Tendsto (fun x : ℝ ↦ Real.exp (-(1 / 2) * x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
  exact (ho.tendsto_zero_of_tendsto ht).congr' <| by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
    rw [Real.rpow_one]

private lemma tendsto_mul_exp_neg_mul_sq_atBot {b : ℝ} (hb : 0 < b) :
    Tendsto (fun x : ℝ ↦ x * Real.exp (-b * x ^ 2)) atBot (𝓝 0) := by
  have h : Tendsto (fun x : ℝ ↦ -((-x) * Real.exp (-b * (-x) ^ 2))) atBot (𝓝 0) := by
    simpa using ((tendsto_mul_exp_neg_mul_sq_atTop hb).comp tendsto_neg_atBot_atTop).neg
  exact h.congr fun x ↦ by ring_nf

private lemma integrable_sq_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : ℝ ↦ x ^ 2 * Real.exp (-b * x ^ 2)) := by
  simpa using integrable_rpow_mul_exp_neg_mul_sq hb (s := 2) (by norm_num)

private lemma integral_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ, x * Real.exp (-b * x ^ 2) = 0 := by
  let F : ℝ → ℝ := fun x ↦ -(1 / (2 * b)) * Real.exp (-b * x ^ 2)
  have hderiv : ∀ x : ℝ, HasDerivAt F (x * Real.exp (-b * x ^ 2)) x := fun x ↦ by
    refine ((((hasDerivAt_pow 2 x).const_mul (-b)).exp).const_mul (-(1 / (2 * b)))).congr_deriv ?_
    field_simp [hb.ne']; ring
  have htop : Tendsto F atTop (𝓝 0) := by
    simpa [F] using (Real.tendsto_exp_atBot.comp
      ((tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg (neg_lt_zero.mpr hb))).const_mul
      (-(1 / (2 * b)))
  have hbot : Tendsto F atBot (𝓝 0) :=
    (htop.comp tendsto_neg_atBot_atTop).congr fun x ↦ by simp [F]
  rw [MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv
    (integrable_mul_exp_neg_mul_sq hb) hbot htop, sub_self]

private lemma integral_sq_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2) = √(Real.pi / b) / (2 * b) := by
  let F : ℝ → ℝ := fun x ↦ -(1 / (2 * b)) * (x * Real.exp (-b * x ^ 2))
  have hderiv : ∀ x : ℝ, HasDerivAt F
      (x ^ 2 * Real.exp (-b * x ^ 2) - (1 / (2 * b)) * Real.exp (-b * x ^ 2)) x := fun x ↦ by
    refine (((hasDerivAt_id' x).mul (((hasDerivAt_pow 2 x).const_mul (-b)).exp)).const_mul
      (-(1 / (2 * b)))).congr_deriv ?_
    field_simp [hb.ne']; ring
  have hint1 := integrable_sq_mul_exp_neg_mul_sq hb
  have hint2 := (integrable_exp_neg_mul_sq hb).const_mul (1 / (2 * b))
  have htop : Tendsto F atTop (𝓝 0) := by
    simpa [F] using (tendsto_mul_exp_neg_mul_sq_atTop hb).const_mul (-(1 / (2 * b)))
  have hbot : Tendsto F atBot (𝓝 0) := by
    simpa [F] using (tendsto_mul_exp_neg_mul_sq_atBot hb).const_mul (-(1 / (2 * b)))
  have heq := MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv (hint1.sub hint2) hbot htop
  rw [integral_sub hint1 hint2, integral_const_mul, integral_gaussian b, sub_self] at heq
  linarith [show (1 / (2 * b)) * √(Real.pi / b) = √(Real.pi / b) / (2 * b) by ring]

private lemma integrable_quad_mul_exp_shifted_sq {a : ℝ} (ha : 0 < a) (m c₀ c₁ c₂ : ℝ) :
    Integrable (fun x : ℝ ↦ (c₀ + c₁ * x + c₂ * x ^ 2) * Real.exp (-a * (x - m) ^ 2)) := by
  have hg : Integrable (fun u : ℝ ↦
      ((c₀ + c₁ * m + c₂ * m ^ 2) * Real.exp (-a * u ^ 2) +
        (c₁ + 2 * c₂ * m) * (u * Real.exp (-a * u ^ 2))) +
        c₂ * (u ^ 2 * Real.exp (-a * u ^ 2))) :=
    (((integrable_exp_neg_mul_sq ha).const_mul _).fun_add
      ((integrable_mul_exp_neg_mul_sq ha).const_mul _)).fun_add
      ((integrable_sq_mul_exp_neg_mul_sq ha).const_mul _)
  refine (hg.comp_sub_right m).congr (ae_of_all _ fun x ↦ ?_)
  dsimp only [Function.comp_def]; ring

private lemma integral_quad_mul_exp_shifted_sq {a : ℝ} (ha : 0 < a) (m c₀ c₁ c₂ : ℝ) :
    ∫ x : ℝ, (c₀ + c₁ * x + c₂ * x ^ 2) * Real.exp (-a * (x - m) ^ 2) =
      √(Real.pi / a) * (c₀ + c₁ * m + c₂ * m ^ 2 + c₂ / (2 * a)) := by
  rw [← MeasureTheory.integral_add_right_eq_self
    (fun x : ℝ ↦ (c₀ + c₁ * x + c₂ * x ^ 2) * Real.exp (-a * (x - m) ^ 2)) m]
  have hcongr : (fun u : ℝ ↦
      (c₀ + c₁ * (u + m) + c₂ * (u + m) ^ 2) * Real.exp (-a * (u + m - m) ^ 2)) =
      fun u : ℝ ↦ ((c₀ + c₁ * m + c₂ * m ^ 2) * Real.exp (-a * u ^ 2) +
        (c₁ + 2 * c₂ * m) * (u * Real.exp (-a * u ^ 2))) +
        c₂ * (u ^ 2 * Real.exp (-a * u ^ 2)) := by
    ext u; rw [add_sub_cancel_right]; ring
  have h1 := (integrable_exp_neg_mul_sq ha).const_mul (c₀ + c₁ * m + c₂ * m ^ 2)
  have h2 := (integrable_mul_exp_neg_mul_sq ha).const_mul (c₁ + 2 * c₂ * m)
  have h3 := (integrable_sq_mul_exp_neg_mul_sq ha).const_mul c₂
  rw [hcongr, integral_add (h1.fun_add h2) h3, integral_add h1 h2, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_gaussian a,
    integral_mul_exp_neg_mul_sq ha, integral_sq_mul_exp_neg_mul_sq ha]
  ring

private lemma integrableOn_linear_mul_exp_quad {p : ℝ} (hp : 0 < p) (q c₀ c₁ : ℝ) :
    IntegrableOn (fun x : ℝ ↦ (c₀ + c₁ * x) * Real.exp (-p * x ^ 2 - 2 * q * x)) (Set.Ioi 0) := by
  have hrew : (fun x : ℝ ↦ (c₀ + c₁ * x) * Real.exp (-p * x ^ 2 - 2 * q * x)) =
      fun x : ℝ ↦ Real.exp (q ^ 2 / p) *
        ((c₀ + c₁ * x + 0 * x ^ 2) * Real.exp (-p * (x - (-q / p)) ^ 2)) := by
    ext x
    rw [show -p * x ^ 2 - 2 * q * x = q ^ 2 / p + (-p * (x - (-q / p)) ^ 2) by
      field_simp [hp.ne']; ring, Real.exp_add]
    ring
  rw [hrew]
  exact ((integrable_quad_mul_exp_shifted_sq hp (-q / p) c₀ c₁ 0).const_mul _).integrableOn

private lemma integral_Ioi_linear_mul_exp_quad {p : ℝ} (hp : 0 < p) (q c₀ c₁ : ℝ) :
    ∫ x in Set.Ioi (0 : ℝ), (c₀ + c₁ * x) * Real.exp (-p * x ^ 2 - 2 * q * x) =
      c₁ / (2 * p) + (c₀ - c₁ * q / p) * Real.exp (q ^ 2 / p) *
        (√Real.pi / (2 * √p)) * TauCeti.Real.erfc (q / √p) := by
  have hsp : 0 < √p := Real.sqrt_pos.mpr hp
  have hπ : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  let F : ℝ → ℝ := fun x ↦
    -(c₁ / (2 * p)) * Real.exp (-p * x ^ 2 - 2 * q * x) -
      (c₀ - c₁ * q / p) * Real.exp (q ^ 2 / p) * (√Real.pi / (2 * √p)) *
        TauCeti.Real.erfc (√p * x + q / √p)
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt F ((c₀ + c₁ * x) * Real.exp (-p * x ^ 2 - 2 * q * x)) x := fun x _ ↦ by
    have hquad : HasDerivAt (fun t : ℝ ↦ -p * t ^ 2 - 2 * q * t) (-2 * p * x - 2 * q) x := by
      convert ((hasDerivAt_pow 2 x).const_mul (-p)).sub ((hasDerivAt_id' x).const_mul (2 * q))
        using 1
      ring
    have hd1 : HasDerivAt (fun t : ℝ ↦ -(c₁ / (2 * p)) * Real.exp (-p * t ^ 2 - 2 * q * t))
        ((c₁ * x + c₁ * q / p) * Real.exp (-p * x ^ 2 - 2 * q * x)) x := by
      refine (hquad.exp.const_mul (-(c₁ / (2 * p)))).congr_deriv ?_
      field_simp [hp.ne']; ring
    have hd2 : HasDerivAt (fun t : ℝ ↦ (c₀ - c₁ * q / p) * Real.exp (q ^ 2 / p) *
          (√Real.pi / (2 * √p)) * TauCeti.Real.erfc (√p * t + q / √p))
        (-((c₀ - c₁ * q / p) * Real.exp (-p * x ^ 2 - 2 * q * x))) x := by
      have hlin : HasDerivAt (fun t : ℝ ↦ √p * t + q / √p) √p x := by
        simpa using ((hasDerivAt_id' x).const_mul √p).add_const (q / √p)
      have herfc := ((TauCeti.Real.hasDerivAt_erfc (√p * x + q / √p)).comp x hlin).const_mul
        ((c₀ - c₁ * q / p) * Real.exp (q ^ 2 / p) * (√Real.pi / (2 * √p)))
      refine herfc.congr_deriv ?_
      have hexp : q ^ 2 / p + -(√p * x + q / √p) ^ 2 = -p * x ^ 2 - 2 * q * x := by
        rw [add_sq, mul_pow, div_pow, Real.sq_sqrt hp.le]
        field_simp [hp.ne', hsp.ne']; ring
      rw [← hexp, Real.exp_add]
      field_simp [hsp.ne', hπ.ne']
    exact (hd1.sub hd2).congr_deriv (by ring)
  have htop : Tendsto F atTop (𝓝 0) := by
    have ht1 : Tendsto (fun x : ℝ ↦ -(c₁ / (2 * p)) * Real.exp (-p * x ^ 2 - 2 * q * x))
        atTop (𝓝 0) := by
      simpa using (tendsto_exp_neg_quad_atTop hp q).const_mul (-(c₁ / (2 * p)))
    have ht2 : Tendsto (fun x : ℝ ↦ (c₀ - c₁ * q / p) * Real.exp (q ^ 2 / p) *
        (√Real.pi / (2 * √p)) * TauCeti.Real.erfc (√p * x + q / √p)) atTop (𝓝 0) := by
      have harg : Tendsto (fun x : ℝ ↦ √p * x + q / √p) atTop atTop :=
        (Tendsto.const_mul_atTop hsp tendsto_id).atTop_add tendsto_const_nhds
      simpa using (TauCeti.Real.tendsto_erfc_atTop.comp harg).const_mul _
    simpa [F] using ht1.sub ht2
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (integrableOn_linear_mul_exp_quad hp q c₀ c₁) htop]
  dsimp only [F]
  simp only [sq, mul_zero, sub_zero, Real.exp_zero, mul_one, zero_add]
  ring

/-! ### Auxiliary Gaussian and `erfc` integrals (Lemmas E.6–E.11) -/

/-- Half-line Gaussian velocity integral with quadratic weight `(y ^ 2 - x ^ 2)` over `(|x|, ∞)`
in terms of `TauCeti.Real.erfc`. Since `exp (-α * (x - γ) ^ 2)` factors out of the `y`-integral,
the identity holds for arbitrary `α : ℝ` and `0 < β`. -/
theorem integral_Ioi_abs_sq_sub_sq_mul_exp (α : ℝ) {β : ℝ} (hβ : 0 < β) (γ x : ℝ) :
    ∫ y in Set.Ioi |x|, (y ^ 2 - x ^ 2) * Real.exp (-α * (x - γ) ^ 2 - β * y ^ 2) =
      (1 / (2 * β)) * |x| * Real.exp (-α * (x - γ) ^ 2 - β * x ^ 2) -
        (√Real.pi / (4 * β ^ (3 / 2 : ℝ))) * (2 * β * x ^ 2 - 1) *
          Real.exp (-α * (x - γ) ^ 2) * TauCeti.Real.erfc (√β * |x|) := by
  have hsβ : 0 < √β := Real.sqrt_pos.mpr hβ
  have hπ : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hb32 : β ^ (3 / 2 : ℝ) = β * √β := rpow_three_halves_eq_mul_sqrt hβ.le
  let F : ℝ → ℝ := fun y ↦
    -(1 / (2 * β)) * (y * Real.exp (-β * y ^ 2)) +
      (√Real.pi / (4 * β ^ (3 / 2 : ℝ))) * (2 * β * x ^ 2 - 1) * TauCeti.Real.erfc (√β * y)
  have hderiv : ∀ y ∈ Set.Ici |x|, HasDerivAt F ((y ^ 2 - x ^ 2) * Real.exp (-β * y ^ 2)) y :=
      fun y _ ↦ by
    have hd1 : HasDerivAt (fun t : ℝ ↦ -(1 / (2 * β)) * (t * Real.exp (-β * t ^ 2)))
        ((y ^ 2 - 1 / (2 * β)) * Real.exp (-β * y ^ 2)) y := by
      refine (((hasDerivAt_id' y).mul (((hasDerivAt_pow 2 y).const_mul (-β)).exp)).const_mul
        (-(1 / (2 * β)))).congr_deriv ?_
      field_simp [hβ.ne']; ring
    have hd2 : HasDerivAt (fun t : ℝ ↦
        (√Real.pi / (4 * β ^ (3 / 2 : ℝ))) * (2 * β * x ^ 2 - 1) * TauCeti.Real.erfc (√β * t))
        ((1 / (2 * β) - x ^ 2) * Real.exp (-β * y ^ 2)) y := by
      have herfc := ((TauCeti.Real.hasDerivAt_erfc (√β * y)).comp y
        (by simpa using (hasDerivAt_id' y).const_mul √β)).const_mul
        ((√Real.pi / (4 * β ^ (3 / 2 : ℝ))) * (2 * β * x ^ 2 - 1))
      refine herfc.congr_deriv ?_
      rw [hb32, mul_pow, Real.sq_sqrt hβ.le]
      field_simp [hβ.ne', hsβ.ne', hπ.ne']; ring
    exact (hd1.add hd2).congr_deriv (by ring)
  have hint : IntegrableOn (fun y : ℝ ↦ (y ^ 2 - x ^ 2) * Real.exp (-β * y ^ 2)) (Set.Ioi |x|) := by
    refine (integrable_quad_mul_exp_shifted_sq hβ 0 (-x ^ 2) 0 1).integrableOn.congr_fun
      (fun y _ ↦ ?_) measurableSet_Ioi
    dsimp only; rw [sub_zero]; ring
  have htop : Tendsto F atTop (𝓝 0) := by
    have ht1 : Tendsto (fun y : ℝ ↦ -(1 / (2 * β)) * (y * Real.exp (-β * y ^ 2))) atTop (𝓝 0) := by
      simpa using (tendsto_mul_exp_neg_mul_sq_atTop hβ).const_mul (-(1 / (2 * β)))
    have ht2 : Tendsto (fun y : ℝ ↦ (√Real.pi / (4 * β ^ (3 / 2 : ℝ))) * (2 * β * x ^ 2 - 1) *
        TauCeti.Real.erfc (√β * y)) atTop (𝓝 0) := by
      simpa using (TauCeti.Real.tendsto_erfc_atTop.comp
        (Tendsto.const_mul_atTop hsβ tendsto_id)).const_mul _
    simpa [F] using ht1.add ht2
  have hinner := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htop
  have hfactor : (fun y : ℝ ↦ (y ^ 2 - x ^ 2) * Real.exp (-α * (x - γ) ^ 2 - β * y ^ 2)) =
      fun y : ℝ ↦ Real.exp (-α * (x - γ) ^ 2) * ((y ^ 2 - x ^ 2) * Real.exp (-β * y ^ 2)) := by
    ext y
    rw [show -α * (x - γ) ^ 2 - β * y ^ 2 = -α * (x - γ) ^ 2 + (-β * y ^ 2) by ring, Real.exp_add]
    ring
  rw [hfactor, integral_const_mul, hinner]
  dsimp only [F]
  rw [sq_abs, show -α * (x - γ) ^ 2 - β * x ^ 2 = -α * (x - γ) ^ 2 + (-β * x ^ 2) by ring,
    Real.exp_add]
  ring

/-- Full-line absolute first-moment Gaussian integral with shifted quadratic exponent
`-α * (x - γ) ^ 2 - β * x ^ 2` for `0 < α`, `0 < β`, and `γ : ℝ`. -/
theorem integral_abs_mul_exp_shifted_sq {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (γ : ℝ) :
    ∫ x : ℝ, |x| * Real.exp (-α * (x - γ) ^ 2 - β * x ^ 2) =
      (Real.exp (-α * γ ^ 2) / (α + β) ^ (3 / 2 : ℝ)) *
        (√(α + β) + √Real.pi * α * γ * Real.exp (α ^ 2 * γ ^ 2 / (α + β)) *
          TauCeti.Real.erf (α * γ / √(α + β))) := by
  have hαβ : 0 < α + β := add_pos hα hβ
  have hsαβ : 0 < √(α + β) := Real.sqrt_pos.mpr hαβ
  let f : ℝ → ℝ := fun x ↦ |x| * Real.exp (-α * (x - γ) ^ 2 - β * x ^ 2)
  have hf_int : Integrable f := by
    refine (integrable_mul_exp_neg_mul_sq hβ).norm.mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun x ↦ ?_)
    dsimp only [f]
    rw [Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (x - γ)])) (abs_nonneg x)
  rw [← integral_add_compl measurableSet_Ioi hf_int, compl_Ioi,
    ← integral_comp_neg_Ioi 0 f, neg_zero]
  have hi1 : ∫ x in Set.Ioi (0 : ℝ), f x =
      Real.exp (-α * γ ^ 2) *
        ∫ x in Set.Ioi (0 : ℝ), (0 + 1 * x) * Real.exp (-(α + β) * x ^ 2 - 2 * (-α * γ) * x) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    dsimp only [f]
    rw [abs_of_pos hx, ← mul_assoc, mul_comm (Real.exp (-α * γ ^ 2)), mul_assoc, ← Real.exp_add]
    congr 2 <;> ring
  have hi2 : ∫ x in Set.Ioi (0 : ℝ), f (-x) =
      Real.exp (-α * γ ^ 2) *
        ∫ x in Set.Ioi (0 : ℝ), (0 + 1 * x) * Real.exp (-(α + β) * x ^ 2 - 2 * (α * γ) * x) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    dsimp only [f]
    rw [abs_neg, abs_of_pos hx, ← mul_assoc, mul_comm (Real.exp (-α * γ ^ 2)), mul_assoc,
      ← Real.exp_add]
    congr 2 <;> ring
  rw [hi1, hi2, integral_Ioi_linear_mul_exp_quad hαβ (-α * γ) 0 1,
    integral_Ioi_linear_mul_exp_quad hαβ (α * γ) 0 1,
    show (-α * γ) / √(α + β) = -(α * γ / √(α + β)) by ring, TauCeti.Real.erfc_neg,
    TauCeti.Real.erfc_def, rpow_three_halves_eq_mul_sqrt hαβ.le,
    show (-α * γ) ^ 2 = α ^ 2 * γ ^ 2 by ring, show (α * γ) ^ 2 = α ^ 2 * γ ^ 2 by ring]
  field_simp [hαβ.ne', hsαβ.ne']
  ring

/-- Full-line shifted Gaussian integral of `(2 * x ^ 2 - 1) * exp (-(α / β) * (x - γ * √β) ^ 2)`
for `0 < α`, `0 < β`, and `γ : ℝ`. -/
theorem integral_two_mul_sq_sub_one_mul_exp {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (γ : ℝ) :
    ∫ x : ℝ, (2 * x ^ 2 - 1) * Real.exp (-(α / β) * (x - γ * √β) ^ 2) =
      √Real.pi * √(β / α) * (β / α + 2 * β * γ ^ 2 - 1) := by
  have hαβ : 0 < α / β := div_pos hα hβ
  have hcongr : (fun x : ℝ ↦ (2 * x ^ 2 - 1) * Real.exp (-(α / β) * (x - γ * √β) ^ 2)) =
      fun x : ℝ ↦ (-1 + 0 * x + 2 * x ^ 2) * Real.exp (-(α / β) * (x - γ * √β) ^ 2) :=
    funext fun _ ↦ by ring
  rw [hcongr, integral_quad_mul_exp_shifted_sq hαβ (γ * √β) (-1) 0 2,
    show Real.pi / (α / β) = Real.pi * (β / α) by field_simp,
    Real.sqrt_mul Real.pi_pos.le, mul_pow, Real.sq_sqrt hβ.le]
  field_simp [hα.ne', hβ.ne']
  ring

private lemma exp_shifted_linear_comb_split {α β : ℝ} (hβ : 0 < β) (γ x : ℝ) :
    Real.exp (-(α / β) * (x + γ * √β) ^ 2 - x ^ 2) *
        (γ * √β - (x + γ * √β) * Real.exp (4 * α * γ * x / √β) - x) =
      Real.exp (-α * γ ^ 2) *
          ((γ * √β + (-1) * x) *
            Real.exp (-((α + β) / β) * x ^ 2 - 2 * (α * γ / √β) * x)) +
        Real.exp (-α * γ ^ 2) *
          ((-(γ * √β) + (-1) * x) *
            Real.exp (-((α + β) / β) * x ^ 2 - 2 * (-(α * γ / √β)) * x)) := by
  have hsβ : 0 < √β := Real.sqrt_pos.mpr hβ
  have hexp1 : -α * γ ^ 2 + (-((α + β) / β) * x ^ 2 - 2 * (α * γ / √β) * x) =
      -(α / β) * (x + γ * √β) ^ 2 - x ^ 2 := by
    rw [add_sq, mul_pow, Real.sq_sqrt hβ.le]
    field_simp [hβ.ne', hsβ.ne']
    linear_combination 2 * α * γ * x * Real.mul_self_sqrt hβ.le
  have hexp2 : -α * γ ^ 2 + (-((α + β) / β) * x ^ 2 - 2 * (-(α * γ / √β)) * x) =
      (-(α / β) * (x + γ * √β) ^ 2 - x ^ 2) + 4 * α * γ * x / √β := by
    rw [add_sq, mul_pow, Real.sq_sqrt hβ.le]
    field_simp [hβ.ne', hsβ.ne']
    linear_combination 2 * α * γ * x * Real.mul_self_sqrt hβ.le
  have hrw1 : Real.exp (-α * γ ^ 2) *
      ((γ * √β + (-1) * x) * Real.exp (-((α + β) / β) * x ^ 2 - 2 * (α * γ / √β) * x)) =
      (γ * √β - x) * Real.exp (-(α / β) * (x + γ * √β) ^ 2 - x ^ 2) := by
    rw [← mul_assoc, mul_comm (Real.exp (-α * γ ^ 2)), mul_assoc, ← Real.exp_add, hexp1]; ring
  have hrw2 : Real.exp (-α * γ ^ 2) *
      ((-(γ * √β) + (-1) * x) * Real.exp (-((α + β) / β) * x ^ 2 - 2 * (-(α * γ / √β)) * x)) =
      -(x + γ * √β) * Real.exp (-(α / β) * (x + γ * √β) ^ 2 - x ^ 2) *
        Real.exp (4 * α * γ * x / √β) := by
    rw [← mul_assoc, mul_comm (Real.exp (-α * γ ^ 2)), mul_assoc, ← Real.exp_add, hexp2,
      Real.exp_add]; ring
  rw [hrw1, hrw2]; ring

private lemma integrableOn_exp_shifted_linear_comb {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (γ : ℝ) :
    IntegrableOn
      (fun x : ℝ ↦ Real.exp (-(α / β) * (x + γ * √β) ^ 2 - x ^ 2) *
        (γ * √β - (x + γ * √β) * Real.exp (4 * α * γ * x / √β) - x))
      (Set.Ioi 0) := by
  have hp : 0 < (α + β) / β := div_pos (add_pos hα hβ) hβ
  have h1 : IntegrableOn (fun x : ℝ ↦ Real.exp (-α * γ ^ 2) *
      ((γ * √β + (-1) * x) * Real.exp (-((α + β) / β) * x ^ 2 - 2 * (α * γ / √β) * x)))
      (Set.Ioi 0) :=
    (integrableOn_linear_mul_exp_quad hp (α * γ / √β) (γ * √β) (-1)).const_mul _
  have h2 : IntegrableOn (fun x : ℝ ↦ Real.exp (-α * γ ^ 2) *
      ((-(γ * √β) + (-1) * x) * Real.exp (-((α + β) / β) * x ^ 2 - 2 * (-(α * γ / √β)) * x)))
      (Set.Ioi 0) :=
    (integrableOn_linear_mul_exp_quad hp (-(α * γ / √β)) (-(γ * √β)) (-1)).const_mul _
  have hsum : IntegrableOn (fun x : ℝ ↦
      Real.exp (-α * γ ^ 2) *
          ((γ * √β + (-1) * x) * Real.exp (-((α + β) / β) * x ^ 2 - 2 * (α * γ / √β) * x)) +
        Real.exp (-α * γ ^ 2) *
          ((-(γ * √β) + (-1) * x) *
            Real.exp (-((α + β) / β) * x ^ 2 - 2 * (-(α * γ / √β)) * x)))
      (Set.Ioi 0) := h1.fun_add h2
  exact hsum.congr_fun (fun x _ ↦ (exp_shifted_linear_comb_split hβ γ x).symm) measurableSet_Ioi

/-- Half-line integral of the exponential-linear combination arising in the integration-by-parts
evaluation of the asymmetric velocity cone integral for `0 < α`, `0 < β`, and `γ : ℝ`. -/
theorem integral_Ioi_exp_shifted_linear_comb {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (γ : ℝ) :
    ∫ x in Set.Ioi (0 : ℝ),
        Real.exp (-(α / β) * (x + γ * √β) ^ 2 - x ^ 2) *
          (γ * √β - (x + γ * √β) * Real.exp (4 * α * γ * x / √β) - x) =
      -(β * Real.exp (-α * γ ^ 2) / (α + β) ^ (3 / 2 : ℝ)) *
        (√(α + β) + √Real.pi * γ * (2 * α + β) * Real.exp (α ^ 2 * γ ^ 2 / (α + β)) *
          TauCeti.Real.erf (α * γ / √(α + β))) := by
  have hαβ : 0 < α + β := add_pos hα hβ
  have hsβ : 0 < √β := Real.sqrt_pos.mpr hβ
  have hsαβ : 0 < √(α + β) := Real.sqrt_pos.mpr hαβ
  have hsb2 : (√β) ^ 2 = β := Real.sq_sqrt hβ.le
  let p : ℝ := (α + β) / β
  have hp : 0 < p := div_pos hαβ hβ
  have hsp_eq : √p = √(α + β) / √β := Real.sqrt_div hαβ.le β
  have h1 : IntegrableOn (fun x : ℝ ↦ Real.exp (-α * γ ^ 2) *
      ((γ * √β + (-1) * x) * Real.exp (-p * x ^ 2 - 2 * (α * γ / √β) * x))) (Set.Ioi 0) :=
    (integrableOn_linear_mul_exp_quad hp (α * γ / √β) (γ * √β) (-1)).const_mul _
  have h2 : IntegrableOn (fun x : ℝ ↦ Real.exp (-α * γ ^ 2) *
      ((-(γ * √β) + (-1) * x) * Real.exp (-p * x ^ 2 - 2 * (-(α * γ / √β)) * x))) (Set.Ioi 0) :=
    (integrableOn_linear_mul_exp_quad hp (-(α * γ / √β)) (-(γ * √β)) (-1)).const_mul _
  simp_rw [exp_shifted_linear_comb_split hβ γ]
  change (∫ x in Set.Ioi (0 : ℝ),
      Real.exp (-α * γ ^ 2) * ((γ * √β + (-1) * x) * Real.exp (-p * x ^ 2 - 2 * (α * γ / √β) * x)) +
        Real.exp (-α * γ ^ 2) *
          ((-(γ * √β) + (-1) * x) * Real.exp (-p * x ^ 2 - 2 * (-(α * γ / √β)) * x))) = _
  rw [integral_add h1 h2, integral_const_mul, integral_const_mul,
    integral_Ioi_linear_mul_exp_quad hp (α * γ / √β) (γ * √β) (-1),
    integral_Ioi_linear_mul_exp_quad hp (-(α * γ / √β)) (-(γ * √β)) (-1)]
  have harg1 : (α * γ / √β) / √p = α * γ / √(α + β) := by
    rw [hsp_eq]; field_simp [hsβ.ne', hsαβ.ne']
  have harg2 : (-(α * γ / √β)) / √p = -(α * γ / √(α + β)) := by rw [neg_div, harg1]
  have hq2 : (α * γ / √β) ^ 2 / p = α ^ 2 * γ ^ 2 / (α + β) := by
    dsimp only [p]; rw [div_pow, hsb2]; field_simp [hβ.ne', hαβ.ne']
  have hq2' : (-(α * γ / √β)) ^ 2 / p = α ^ 2 * γ ^ 2 / (α + β) := by rw [neg_sq, hq2]
  have hc1 : γ * √β - (-1) * (α * γ / √β) / p = γ * √β * (2 * α + β) / (α + β) := by
    dsimp only [p]; field_simp [hβ.ne', hsβ.ne', hαβ.ne']; rw [hsb2]; ring
  have hc2 : -(γ * √β) - (-1) * (-(α * γ / √β)) / p = -(γ * √β * (2 * α + β) / (α + β)) := by
    dsimp only [p]; field_simp [hβ.ne', hsβ.ne', hαβ.ne']; rw [hsb2]; ring
  have hsp_mul : √β * (√Real.pi / (2 * √p)) = β * √Real.pi / (2 * √(α + β)) := by
    rw [hsp_eq]; field_simp [hsβ.ne', hsαβ.ne']; rw [hsb2]
  have hdiv_p : (-1 : ℝ) / (2 * p) = -β / (2 * (α + β)) := by
    dsimp only [p]; field_simp [hβ.ne', hαβ.ne']
  rw [harg1, harg2, hq2, hq2', hc1, hc2, hdiv_p, rpow_three_halves_eq_mul_sqrt hαβ.le,
    TauCeti.Real.erfc_neg, TauCeti.Real.erfc_def,
    show γ * √β * (2 * α + β) / (α + β) * Real.exp (α ^ 2 * γ ^ 2 / (α + β)) *
        (√Real.pi / (2 * √p)) =
      (γ * (2 * α + β) / (α + β)) * Real.exp (α ^ 2 * γ ^ 2 / (α + β)) *
        (√β * (√Real.pi / (2 * √p))) by ring,
    show -(γ * √β * (2 * α + β) / (α + β)) * Real.exp (α ^ 2 * γ ^ 2 / (α + β)) *
        (√Real.pi / (2 * √p)) =
      -((γ * (2 * α + β) / (α + β)) * Real.exp (α ^ 2 * γ ^ 2 / (α + β)) *
        (√β * (√Real.pi / (2 * √p)))) by ring,
    hsp_mul]
  field_simp [hαβ.ne', hsαβ.ne']
  ring

private lemma integral_Ioi_exp_neg_sq_mul_erf_linear (a : ℝ) :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x ^ 2) * TauCeti.Real.erf (a * x) =
      Real.arctan a / √Real.pi := by
  have hπ : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  let g : ℝ → ℝ := fun b ↦ ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x ^ 2) * TauCeti.Real.erf (b * x)
  have hg_deriv : ∀ b : ℝ, HasDerivAt g ((1 / (1 + b ^ 2)) / √Real.pi) b := fun b ↦ by
    have h1b : 0 < 1 + b ^ 2 := by positivity
    let F : ℝ → ℝ → ℝ := fun u x ↦ Real.exp (-x ^ 2) * TauCeti.Real.erf (u * x)
    let F' : ℝ → ℝ → ℝ := fun u x ↦ (2 / √Real.pi) * x * Real.exp (-(1 + u ^ 2) * x ^ 2)
    let bound : ℝ → ℝ := fun x ↦ (2 / √Real.pi) * |x| * Real.exp (-x ^ 2)
    have hF_meas : ∀ᶠ u in 𝓝 b, AEStronglyMeasurable (F u) (volume.restrict (Set.Ioi 0)) :=
      Eventually.of_forall fun u ↦ (Continuous.aestronglyMeasurable (by fun_prop)).restrict
    have hF_int : Integrable (F b) (volume.restrict (Set.Ioi 0)) := by
      refine (integrable_exp_neg_mul_sq one_pos).integrableOn.mono'
        (Continuous.aestronglyMeasurable (by fun_prop)).restrict (ae_of_all _ fun x ↦ ?_)
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), neg_one_mul]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (TauCeti.Real.abs_erf_lt_one _).le
    have hbound_int : Integrable bound (volume.restrict (Set.Ioi 0)) := by
      have h : IntegrableOn (fun x : ℝ ↦ (2 / √Real.pi) * ‖x * Real.exp (-1 * x ^ 2)‖)
          (Set.Ioi 0) :=
        ((integrable_mul_exp_neg_mul_sq one_pos).norm.const_mul (2 / √Real.pi)).integrableOn
      refine h.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
      dsimp only [bound]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), neg_one_mul, mul_assoc]
    have hdom := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := F') (bound := bound) (s := Set.univ) Filter.univ_mem hF_meas hF_int
      (Continuous.aestronglyMeasurable (by fun_prop)).restrict
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x (hx : 0 < x) u _ ↦ by
        dsimp only [F', bound]
        rw [Real.norm_of_nonneg (by positivity), abs_of_pos hx]
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg u, sq_nonneg x])) (by positivity))
      hbound_int
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x _ u _ ↦ by
        dsimp only [F, F']
        refine (((TauCeti.Real.hasDerivAt_erf (u * x)).comp u
          ((hasDerivAt_id' u).mul_const x)).const_mul (Real.exp (-x ^ 2))).congr_deriv ?_
        have hexp : Real.exp (-x ^ 2) * Real.exp (-(u * x) ^ 2) =
            Real.exp (-(1 + u ^ 2) * x ^ 2) := by
          rw [← Real.exp_add]; congr 1; ring
        linear_combination (2 / √Real.pi) * x * hexp)).2
    have heval : ∫ x in Set.Ioi (0 : ℝ), F' b x = (1 / (1 + b ^ 2)) / √Real.pi := by
      have hrew : (fun x : ℝ ↦ F' b x) =
          fun x : ℝ ↦
            (2 / √Real.pi) * ((0 + 1 * x) * Real.exp (-(1 + b ^ 2) * x ^ 2 - 2 * 0 * x)) := by
        ext x; dsimp only [F']
        rw [show -(1 + b ^ 2) * x ^ 2 - 2 * 0 * x = -(1 + b ^ 2) * x ^ 2 by ring]
        ring
      rw [hrew, integral_const_mul, integral_Ioi_linear_mul_exp_quad h1b 0 0 1]
      simp only [zero_div, mul_zero, sub_zero, zero_mul, TauCeti.Real.erfc_zero, add_zero]
      field_simp [h1b.ne', hπ.ne']
    exact heval ▸ hdom
  have hr_deriv : ∀ b : ℝ, HasDerivAt (fun b ↦ Real.arctan b / √Real.pi)
      ((1 / (1 + b ^ 2)) / √Real.pi) b := fun b ↦ (Real.hasDerivAt_arctan b).div_const √Real.pi
  have hg0 : g 0 = Real.arctan 0 / √Real.pi := by
    simp [g, TauCeti.Real.erf_zero, Real.arctan_zero]
  exact eq_of_hasDerivAt_eq hg_deriv hr_deriv hg0 a

private lemma integral_Ioi_exp_neg_sq_mul_erf_shift_pair (a c : ℝ) :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x ^ 2) *
        (TauCeti.Real.erf (a * x + c) + TauCeti.Real.erf (a * x - c)) =
      4 * √Real.pi * Real.owensT (√(2 / (1 + a ^ 2)) * c) a := by
  have hπ : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have h1a : 0 < 1 + a ^ 2 := by positivity
  let s : ℝ := √(1 + a ^ 2)
  have hs : 0 < s := Real.sqrt_pos.mpr h1a
  let k : ℝ := √(2 / (1 + a ^ 2))
  let J : ℝ → ℝ := fun u ↦ ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x ^ 2) *
    (TauCeti.Real.erf (a * x + u) + TauCeti.Real.erf (a * x - u))
  let R : ℝ → ℝ := fun u ↦ 4 * √Real.pi * Real.owensT (k * u) a
  let d : ℝ → ℝ := fun u ↦
    -(2 / s) * Real.exp (-u ^ 2 / (1 + a ^ 2)) * TauCeti.Real.erf (a * u / s)
  have hJ_deriv : ∀ u : ℝ, HasDerivAt J (d u) u := fun u ↦ by
    let F : ℝ → ℝ → ℝ := fun v x ↦
      Real.exp (-x ^ 2) * (TauCeti.Real.erf (a * x + v) + TauCeti.Real.erf (a * x - v))
    let F' : ℝ → ℝ → ℝ := fun v x ↦
      (2 / √Real.pi) * Real.exp (-x ^ 2 - (a * x + v) ^ 2) -
        (2 / √Real.pi) * Real.exp (-x ^ 2 - (a * x - v) ^ 2)
    let bound : ℝ → ℝ := fun x ↦ (4 / √Real.pi) * Real.exp (-x ^ 2)
    have hF_meas : ∀ᶠ v in 𝓝 u, AEStronglyMeasurable (F v) (volume.restrict (Set.Ioi 0)) :=
      Eventually.of_forall fun v ↦ (Continuous.aestronglyMeasurable (by fun_prop)).restrict
    have hF_int : Integrable (F u) (volume.restrict (Set.Ioi 0)) := by
      refine ((integrable_exp_neg_mul_sq one_pos).const_mul 2).integrableOn.mono'
        (Continuous.aestronglyMeasurable (by fun_prop)).restrict (ae_of_all _ fun x ↦ ?_)
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), neg_one_mul]
      have hsum : |TauCeti.Real.erf (a * x + u) + TauCeti.Real.erf (a * x - u)| ≤ 2 :=
        (abs_add_le _ _).trans
          (by linarith [(TauCeti.Real.abs_erf_lt_one (a * x + u)).le,
            (TauCeti.Real.abs_erf_lt_one (a * x - u)).le])
      linarith [mul_le_mul_of_nonneg_left hsum (Real.exp_pos (-x ^ 2)).le]
    have hdom := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := F') (bound := bound) (s := Set.univ) Filter.univ_mem hF_meas hF_int
      (Continuous.aestronglyMeasurable (by fun_prop)).restrict
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x _ v _ ↦ by
        dsimp only [F', bound]
        have he1 : Real.exp (-x ^ 2 - (a * x + v) ^ 2) ≤ Real.exp (-x ^ 2) :=
          Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (a * x + v)])
        have he2 : Real.exp (-x ^ 2 - (a * x - v) ^ 2) ≤ Real.exp (-x ^ 2) :=
          Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (a * x - v)])
        rw [Real.norm_eq_abs]
        refine (abs_sub _ _).trans ?_
        rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]
        have h1 : (2 / √Real.pi) * Real.exp (-x ^ 2 - (a * x + v) ^ 2) ≤
            (2 / √Real.pi) * Real.exp (-x ^ 2) := mul_le_mul_of_nonneg_left he1 (by positivity)
        have h2 : (2 / √Real.pi) * Real.exp (-x ^ 2 - (a * x - v) ^ 2) ≤
            (2 / √Real.pi) * Real.exp (-x ^ 2) := mul_le_mul_of_nonneg_left he2 (by positivity)
        calc (2 / √Real.pi) * Real.exp (-x ^ 2 - (a * x + v) ^ 2) +
                (2 / √Real.pi) * Real.exp (-x ^ 2 - (a * x - v) ^ 2)
            ≤ (2 / √Real.pi) * Real.exp (-x ^ 2) + (2 / √Real.pi) * Real.exp (-x ^ 2) :=
              add_le_add h1 h2
          _ = (4 / √Real.pi) * Real.exp (-x ^ 2) := by ring)
      (((integrable_exp_neg_mul_sq one_pos).const_mul (4 / √Real.pi)).integrableOn.congr_fun
        (fun x _ ↦ by dsimp only [bound]; rw [neg_one_mul]) measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x _ v _ ↦ by
        dsimp only [F, F']
        have hd1 := (TauCeti.Real.hasDerivAt_erf (a * x + v)).comp v
          ((hasDerivAt_id' v).const_add (a * x))
        have hd2 := (TauCeti.Real.hasDerivAt_erf (a * x - v)).comp v
          ((hasDerivAt_id' v).const_sub (a * x))
        refine ((hd1.add hd2).const_mul (Real.exp (-x ^ 2))).congr_deriv ?_
        have he1 : Real.exp (-x ^ 2) * Real.exp (-(a * x + v) ^ 2) =
            Real.exp (-x ^ 2 - (a * x + v) ^ 2) := by rw [← Real.exp_add]; congr 1
        have he2 : Real.exp (-x ^ 2) * Real.exp (-(a * x - v) ^ 2) =
            Real.exp (-x ^ 2 - (a * x - v) ^ 2) := by rw [← Real.exp_add]; congr 1
        linear_combination (2 / √Real.pi) * he1 - (2 / √Real.pi) * he2)).2
    have heval : ∫ x in Set.Ioi (0 : ℝ), F' u x = d u := by
      have hi1 : IntegrableOn (fun x : ℝ ↦ (2 / √Real.pi) * Real.exp (-u ^ 2) *
          ((1 + 0 * x) * Real.exp (-(1 + a ^ 2) * x ^ 2 - 2 * (a * u) * x))) (Set.Ioi 0) :=
        (integrableOn_linear_mul_exp_quad h1a (a * u) 1 0).const_mul _
      have hi2 : IntegrableOn (fun x : ℝ ↦ (2 / √Real.pi) * Real.exp (-u ^ 2) *
          ((1 + 0 * x) * Real.exp (-(1 + a ^ 2) * x ^ 2 - 2 * (-(a * u)) * x))) (Set.Ioi 0) :=
        (integrableOn_linear_mul_exp_quad h1a (-(a * u)) 1 0).const_mul _
      have hrew : (fun x : ℝ ↦ F' u x) = fun x : ℝ ↦
          (2 / √Real.pi) * Real.exp (-u ^ 2) *
              ((1 + 0 * x) * Real.exp (-(1 + a ^ 2) * x ^ 2 - 2 * (a * u) * x)) -
            (2 / √Real.pi) * Real.exp (-u ^ 2) *
              ((1 + 0 * x) * Real.exp (-(1 + a ^ 2) * x ^ 2 - 2 * (-(a * u)) * x)) := by
        ext x; dsimp only [F']
        have he1 : Real.exp (-u ^ 2) * Real.exp (-(1 + a ^ 2) * x ^ 2 - 2 * (a * u) * x) =
            Real.exp (-x ^ 2 - (a * x + u) ^ 2) := by rw [← Real.exp_add]; congr 1; ring
        have he2 : Real.exp (-u ^ 2) * Real.exp (-(1 + a ^ 2) * x ^ 2 - 2 * (-(a * u)) * x) =
            Real.exp (-x ^ 2 - (a * x - u) ^ 2) := by rw [← Real.exp_add]; congr 1; ring
        linear_combination -(2 / √Real.pi) * he1 + (2 / √Real.pi) * he2
      rw [hrew, integral_sub hi1 hi2, integral_const_mul, integral_const_mul,
        integral_Ioi_linear_mul_exp_quad h1a (a * u) 1 0,
        integral_Ioi_linear_mul_exp_quad h1a (-(a * u)) 1 0]
      dsimp only [d, s]
      simp only [zero_div, zero_mul, sub_zero, zero_add, one_mul, neg_div, neg_sq,
        TauCeti.Real.erfc_def, TauCeti.Real.erf_neg]
      have hexp_merge : Real.exp (-u ^ 2) * Real.exp ((a * u) ^ 2 / (1 + a ^ 2)) =
          Real.exp (-u ^ 2 / (1 + a ^ 2)) := by
        rw [← Real.exp_add]; congr 1; field_simp [h1a.ne']; ring
      have hfact : ∀ c₁ e₁ e₂ A B : ℝ,
          c₁ * e₁ * (e₂ * A * B) = c₁ * (e₁ * e₂) * A * B := fun _ _ _ _ _ ↦ by ring
      rw [hfact, hfact, hexp_merge]
      field_simp [hs.ne', hπ.ne']
      ring
    exact heval ▸ hdom
  have hR_deriv : ∀ u : ℝ, HasDerivAt R (d u) u := fun u ↦ by
    have howen := ((Real.hasDerivAt_owensT_left (k * u) a).comp u
      (by simpa using (hasDerivAt_id' u).const_mul k)).const_mul (4 * √Real.pi)
    refine howen.congr_deriv ?_
    dsimp only [d]
    rw [TauCeti.Probability.gaussianPDFReal_zero_one,
      TauCeti.Probability.cdf_gaussianReal_zero_one]
    have hk_eq : k = √2 / s := Real.sqrt_div zero_le_two (1 + a ^ 2)
    have hs2_pos : 0 < √2 := Real.sqrt_pos.mpr two_pos
    have harg : a * (k * u) / √2 = a * u / s := by rw [hk_eq]; field_simp [hs.ne', hs2_pos.ne']
    have hexp : -((k * u) ^ 2 / 2) = -u ^ 2 / (1 + a ^ 2) := by
      dsimp only [k]; rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp [h1a.ne']
    rw [harg, hexp, Real.sqrt_mul zero_le_two Real.pi, hk_eq]
    field_simp [hs.ne', hs2_pos.ne', hπ.ne']; ring
  have h0 : J 0 = R 0 := by
    dsimp only [J, R]
    simp only [add_zero, sub_zero, mul_zero, Real.owensT_zero_left]
    have htwo : (fun x : ℝ ↦ Real.exp (-x ^ 2) *
        (TauCeti.Real.erf (a * x) + TauCeti.Real.erf (a * x))) =
        fun x : ℝ ↦ 2 * (Real.exp (-x ^ 2) * TauCeti.Real.erf (a * x)) := funext fun _ ↦ by ring
    rw [htwo, integral_const_mul, integral_Ioi_exp_neg_sq_mul_erf_linear a]
    have hπ2 : (√Real.pi) ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    field_simp [Real.pi_pos.ne', hπ.ne']
    rw [hπ2]; ring
  exact eq_of_hasDerivAt_eq hJ_deriv hR_deriv h0 c

/-- Half-line Gaussian integral of the symmetric shifted error-function sum
`exp (-x ^ 2) * (erf (√(α / β) * (x + γ * √β)) + erf (√(α / β) * (x - γ * √β)))` in terms of
Owen's `T` function `Real.owensT` for `0 < α`, `0 < β`, and `γ : ℝ`. -/
theorem integral_Ioi_exp_neg_sq_mul_erf_add_erf {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (γ : ℝ) :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x ^ 2) *
        (TauCeti.Real.erf (√(α / β) * (x + γ * √β)) +
          TauCeti.Real.erf (√(α / β) * (x - γ * √β))) =
      4 * √Real.pi * Real.owensT (√(2 * α * β / (α + β)) * γ) √(α / β) := by
  have hαβ : 0 < α + β := add_pos hα hβ
  have hsβ : 0 < √β := Real.sqrt_pos.mpr hβ
  have hmul : √(α / β) * √β = √α := by rw [Real.sqrt_div hα.le β, div_mul_cancel₀ _ hsβ.ne']
  have hc1 : ∀ x : ℝ, √(α / β) * (x + γ * √β) = √(α / β) * x + γ * √α := fun x ↦ by
    linear_combination γ * hmul
  have hc2 : ∀ x : ℝ, √(α / β) * (x - γ * √β) = √(α / β) * x - γ * √α := fun x ↦ by
    linear_combination -γ * hmul
  simp_rw [hc1, hc2]
  rw [integral_Ioi_exp_neg_sq_mul_erf_shift_pair √(α / β) (γ * √α)]
  congr 2
  have h1 : 2 / (1 + √(α / β) ^ 2) = 2 * β / (α + β) := by
    rw [Real.sq_sqrt (div_pos hα hβ).le]; field_simp [hβ.ne', hαβ.ne']; ring
  rw [h1, mul_comm _ (γ * √α), mul_assoc, ← Real.sqrt_mul hα.le, mul_comm γ]
  congr 2; ring

/-- Joint product-measure integrability of `|y ^ 2 - x ^ 2| * exp (-α * (x - γ) ^ 2 - β * y ^ 2)`
on `ℝ × ℝ` for `0 < α`, `0 < β`, and `γ : ℝ`. -/
theorem integrable_prod_abs_sq_sub_sq_mul_exp {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (γ : ℝ) :
    Integrable
      (fun p : ℝ × ℝ ↦ |p.2 ^ 2 - p.1 ^ 2| * Real.exp (-α * (p.1 - γ) ^ 2 - β * p.2 ^ 2))
      volume := by
  have hx0 : Integrable (fun x : ℝ ↦ Real.exp (-α * (x - γ) ^ 2)) := by
    simpa using integrable_quad_mul_exp_shifted_sq hα γ 1 0 0
  have hx2 : Integrable (fun x : ℝ ↦ x ^ 2 * Real.exp (-α * (x - γ) ^ 2)) := by
    simpa using integrable_quad_mul_exp_shifted_sq hα γ 0 0 1
  have hy0 : Integrable (fun y : ℝ ↦ Real.exp (-β * y ^ 2)) := integrable_exp_neg_mul_sq hβ
  have hy2 : Integrable (fun y : ℝ ↦ y ^ 2 * Real.exp (-β * y ^ 2)) :=
    integrable_sq_mul_exp_neg_mul_sq hβ
  have hdom : Integrable (fun p : ℝ × ℝ ↦
      (p.1 ^ 2 * Real.exp (-α * (p.1 - γ) ^ 2)) * Real.exp (-β * p.2 ^ 2) +
        Real.exp (-α * (p.1 - γ) ^ 2) * (p.2 ^ 2 * Real.exp (-β * p.2 ^ 2))) volume :=
    (hx2.mul_prod hy0).fun_add (hx0.mul_prod hy2)
  refine hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity),
    show -α * (p.1 - γ) ^ 2 - β * p.2 ^ 2 = -α * (p.1 - γ) ^ 2 + (-β * p.2 ^ 2) by ring,
    Real.exp_add]
  have habs : |p.2 ^ 2 - p.1 ^ 2| ≤ p.1 ^ 2 + p.2 ^ 2 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (sq_nonneg p.2), abs_of_nonneg (sq_nonneg p.1), add_comm]
  calc |p.2 ^ 2 - p.1 ^ 2| * (Real.exp (-α * (p.1 - γ) ^ 2) * Real.exp (-β * p.2 ^ 2))
      ≤ (p.1 ^ 2 + p.2 ^ 2) * (Real.exp (-α * (p.1 - γ) ^ 2) * Real.exp (-β * p.2 ^ 2)) :=
        mul_le_mul_of_nonneg_right habs (by positivity)
    _ = (p.1 ^ 2 * Real.exp (-α * (p.1 - γ) ^ 2)) * Real.exp (-β * p.2 ^ 2) +
          Real.exp (-α * (p.1 - γ) ^ 2) * (p.2 ^ 2 * Real.exp (-β * p.2 ^ 2)) := by ring

private lemma integrable_prod_sq_sub_sq_mul_exp {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (γ : ℝ) :
    Integrable
      (fun p : ℝ × ℝ ↦ (p.2 ^ 2 - p.1 ^ 2) * Real.exp (-α * (p.1 - γ) ^ 2 - β * p.2 ^ 2))
      volume := by
  refine (integrable_prod_abs_sq_sub_sq_mul_exp hα hβ γ).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]

/-- Signed bivariate Gaussian moment of `(y ^ 2 - x ^ 2) * exp (-α * (x - γ) ^ 2 - β * y ^ 2)`
over `ℝ²` for `0 < α`, `0 < β`, and `γ : ℝ`. -/
theorem integral_sq_sub_sq_mul_exp {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (γ : ℝ) :
    ∫ x : ℝ, ∫ y : ℝ, (y ^ 2 - x ^ 2) * Real.exp (-α * (x - γ) ^ 2 - β * y ^ 2) =
      (Real.pi / 2) * ((α - β - 2 * α * β * γ ^ 2) / (α * β) ^ (3 / 2 : ℝ)) := by
  have hinner : ∀ x : ℝ,
      ∫ y : ℝ, (y ^ 2 - x ^ 2) * Real.exp (-α * (x - γ) ^ 2 - β * y ^ 2) =
        √(Real.pi / β) * ((1 / (2 * β) + 0 * x + (-1) * x ^ 2) * Real.exp (-α * (x - γ) ^ 2)) := by
    intro x
    have hf : (fun y : ℝ ↦ (y ^ 2 - x ^ 2) * Real.exp (-α * (x - γ) ^ 2 - β * y ^ 2)) =
        fun y : ℝ ↦ Real.exp (-α * (x - γ) ^ 2) *
          ((-x ^ 2 + 0 * y + 1 * y ^ 2) * Real.exp (-β * (y - 0) ^ 2)) := by
      ext y
      rw [sub_zero, show -α * (x - γ) ^ 2 - β * y ^ 2 = -α * (x - γ) ^ 2 + (-β * y ^ 2) by ring,
        Real.exp_add]
      ring
    rw [hf, integral_const_mul, integral_quad_mul_exp_shifted_sq hβ 0 (-x ^ 2) 0 1]; ring
  simp_rw [hinner]
  rw [integral_const_mul, integral_quad_mul_exp_shifted_sq hα γ (1 / (2 * β)) 0 (-1)]
  have hprod : 0 < α * β := mul_pos hα hβ
  rw [rpow_three_halves_eq_mul_sqrt hprod.le, Real.sqrt_div Real.pi_pos.le β,
    Real.sqrt_div Real.pi_pos.le α, Real.sqrt_mul hα.le β]
  have hsα : 0 < √α := Real.sqrt_pos.mpr hα
  have hsβ : 0 < √β := Real.sqrt_pos.mpr hβ
  have hπ2 : √Real.pi * √Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
  field_simp [hα.ne', hβ.ne', hsα.ne', hsβ.ne']
  linear_combination (α - β - 2 * α * β * γ ^ 2) * hπ2

/-! ### Main cone and total-crossing bivariate Gaussian integrals (Theorems E.2–E.5) -/

private def coneIbpPiece (a m k : ℝ) : ℝ :=
  -(1 / a) * ((k + m) * Real.exp (-a * (k - m) ^ 2)) +
    (√Real.pi / (2 * a * √a)) * (1 - a + 2 * a * m ^ 2) * TauCeti.Real.erf (√a * (k - m))

private lemma hasDerivAt_coneIbpPiece {a : ℝ} (ha : 0 < a) (m k : ℝ) :
    HasDerivAt (coneIbpPiece a m) ((2 * k ^ 2 - 1) * Real.exp (-a * (k - m) ^ 2)) k := by
  have hsa : 0 < √a := Real.sqrt_pos.mpr ha
  have hπ : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hd1 : HasDerivAt (fun t : ℝ ↦ -(1 / a) * ((t + m) * Real.exp (-a * (t - m) ^ 2)))
      ((2 * k ^ 2 - 2 * m ^ 2 - 1 / a) * Real.exp (-a * (k - m) ^ 2)) k := by
    have hsq : HasDerivAt (fun t : ℝ ↦ -a * (t - m) ^ 2) (-2 * a * (k - m)) k := by
      convert (((hasDerivAt_id' k).sub_const m).pow 2).const_mul (-a) using 1; ring
    refine ((((hasDerivAt_id' k).add_const m).mul hsq.exp).const_mul (-(1 / a))).congr_deriv ?_
    field_simp [ha.ne']; ring
  have hd2 : HasDerivAt (fun t : ℝ ↦ (√Real.pi / (2 * a * √a)) * (1 - a + 2 * a * m ^ 2) *
        TauCeti.Real.erf (√a * (t - m)))
      ((1 / a - 1 + 2 * m ^ 2) * Real.exp (-a * (k - m) ^ 2)) k := by
    have hlin : HasDerivAt (fun t : ℝ ↦ √a * (t - m)) √a k := by
      simpa using ((hasDerivAt_id' k).sub_const m).const_mul √a
    refine (((TauCeti.Real.hasDerivAt_erf (√a * (k - m))).comp k hlin).const_mul
      ((√Real.pi / (2 * a * √a)) * (1 - a + 2 * a * m ^ 2))).congr_deriv ?_
    rw [mul_pow, Real.sq_sqrt ha.le]
    field_simp [ha.ne', hsa.ne', hπ.ne']
  exact (hd1.add hd2).congr_deriv (by ring)

private lemma tendsto_coneIbpPiece_atTop {a : ℝ} (ha : 0 < a) (m : ℝ) :
    Tendsto (coneIbpPiece a m) atTop
      (𝓝 ((√Real.pi / (2 * a * √a)) * (1 - a + 2 * a * m ^ 2))) := by
  have hsa : 0 < √a := Real.sqrt_pos.mpr ha
  have hshift : Tendsto (fun t : ℝ ↦ t - m) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-m) tendsto_id
  have ht1 : Tendsto (fun t : ℝ ↦ -(1 / a) * ((t + m) * Real.exp (-a * (t - m) ^ 2)))
      atTop (𝓝 0) := by
    have hu1 : Tendsto (fun u : ℝ ↦ u * Real.exp (-a * u ^ 2)) atTop (𝓝 0) :=
      tendsto_mul_exp_neg_mul_sq_atTop ha
    have hu0 : Tendsto (fun u : ℝ ↦ (2 * m) * Real.exp (-a * u ^ 2)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        ((tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg (neg_lt_zero.mpr ha))).const_mul
        (2 * m)
    have hsum : Tendsto (fun t : ℝ ↦ -(1 / a) *
        ((t - m) * Real.exp (-a * (t - m) ^ 2) + (2 * m) * Real.exp (-a * (t - m) ^ 2)))
        atTop (𝓝 0) := by
      simpa using ((hu1.add hu0).comp hshift).const_mul (-(1 / a))
    exact hsum.congr fun t ↦ by ring
  have ht2 : Tendsto (fun t : ℝ ↦ (√Real.pi / (2 * a * √a)) * (1 - a + 2 * a * m ^ 2) *
      TauCeti.Real.erf (√a * (t - m)))
      atTop (𝓝 ((√Real.pi / (2 * a * √a)) * (1 - a + 2 * a * m ^ 2))) := by
    simpa using (TauCeti.Real.tendsto_erf_atTop.comp (Tendsto.const_mul_atTop hsa hshift)).const_mul
      ((√Real.pi / (2 * a * √a)) * (1 - a + 2 * a * m ^ 2))
  have hadd := ht1.add ht2
  rw [zero_add] at hadd
  exact hadd.congr fun t ↦ by dsimp only [coneIbpPiece]

private lemma cone_ibp_v_mul_exp_eq {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (γ k : ℝ) :
    (2 / √Real.pi * Real.exp (-k ^ 2)) *
        (coneIbpPiece (α / β) (γ * √β) k + coneIbpPiece (α / β) (-(γ * √β)) k) =
      (2 / √Real.pi) * (β / α) *
          (Real.exp (-(α / β) * (k + γ * √β) ^ 2 - k ^ 2) *
            (γ * √β - (k + γ * √β) * Real.exp (4 * α * γ * k / √β) - k)) +
        (1 / ((α / β) * √(α / β))) * (1 - α / β + 2 * (α / β) * (γ * √β) ^ 2) *
          (Real.exp (-k ^ 2) *
            (TauCeti.Real.erf (√(α / β) * (k + γ * √β)) +
              TauCeti.Real.erf (√(α / β) * (k - γ * √β)))) := by
  have hsβ : 0 < √β := Real.sqrt_pos.mpr hβ
  have hπ : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  dsimp only [coneIbpPiece]
  have hexp_diff : -(α / β) * (k + γ * √β) ^ 2 - k ^ 2 + 4 * α * γ * k / √β =
      -k ^ 2 + (-(α / β) * (k - γ * √β) ^ 2) := by
    rw [add_sq, sub_sq, mul_pow, Real.sq_sqrt hβ.le]
    field_simp [hβ.ne', hsβ.ne']
    linear_combination -4 * α * k * γ * Real.mul_self_sqrt hβ.le
  have he1 : Real.exp (-k ^ 2) * Real.exp (-(α / β) * (k - γ * √β) ^ 2) =
      Real.exp (-(α / β) * (k + γ * √β) ^ 2 - k ^ 2) * Real.exp (4 * α * γ * k / √β) := by
    rw [← Real.exp_add, ← Real.exp_add, hexp_diff]
  have he2 : Real.exp (-k ^ 2) * Real.exp (-(α / β) * (k + γ * √β) ^ 2) =
      Real.exp (-(α / β) * (k + γ * √β) ^ 2 - k ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hdiv_inv : 1 / (α / β) = β / α := one_div_div α β
  rw [neg_sq, show k - -(γ * √β) = k + γ * √β by ring, hdiv_inv]
  have hc_erf : (2 / √Real.pi) * (√Real.pi / (2 * (α / β) * √(α / β))) =
      1 / ((α / β) * √(α / β)) := by field_simp [hα.ne', hβ.ne', hπ.ne']
  linear_combination
    -(2 / √Real.pi) * (β / α) * (k + γ * √β) * he1 -
      (2 / √Real.pi) * (β / α) * (k - γ * √β) * he2 +
      Real.exp (-k ^ 2) * (1 - α / β + 2 * (α / β) * (γ * √β) ^ 2) *
        (TauCeti.Real.erf (√(α / β) * (k - γ * √β)) +
          TauCeti.Real.erf (√(α / β) * (k + γ * √β))) * hc_erf

private lemma integral_Ioi_erf_mul_cone_quad {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (γ : ℝ) :
    ∫ k in Set.Ioi (0 : ℝ),
        TauCeti.Real.erf k *
          ((2 * k ^ 2 - 1) * Real.exp (-(α / β) * (k - γ * √β) ^ 2) +
            (2 * k ^ 2 - 1) * Real.exp (-(α / β) * (k + γ * √β) ^ 2)) =
      (√Real.pi / ((α / β) * √(α / β))) * (1 - α / β + 2 * (α / β) * (γ * √β) ^ 2) -
        ((2 / √Real.pi) * (β / α) *
            (-(β * Real.exp (-α * γ ^ 2) / (α + β) ^ (3 / 2 : ℝ)) *
              (√(α + β) + √Real.pi * γ * (2 * α + β) * Real.exp (α ^ 2 * γ ^ 2 / (α + β)) *
                TauCeti.Real.erf (α * γ / √(α + β)))) +
          (1 / ((α / β) * √(α / β))) * (1 - α / β + 2 * (α / β) * (γ * √β) ^ 2) *
            (4 * √Real.pi * Real.owensT (√(2 * α * β / (α + β)) * γ) √(α / β))) := by
  let a : ℝ := α / β
  have ha : 0 < a := div_pos hα hβ
  let m : ℝ := γ * √β
  let v : ℝ → ℝ := fun k ↦ coneIbpPiece a m k + coneIbpPiece a (-m) k
  let vp : ℝ → ℝ := fun k ↦
    (2 * k ^ 2 - 1) * Real.exp (-a * (k - m) ^ 2) +
      (2 * k ^ 2 - 1) * Real.exp (-a * (k + m) ^ 2)
  let L : ℝ := (√Real.pi / (a * √a)) * (1 - a + 2 * a * m ^ 2)
  have hv_deriv : ∀ k ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ TauCeti.Real.erf t * v t)
        ((2 / √Real.pi * Real.exp (-k ^ 2)) * v k + TauCeti.Real.erf k * vp k) k := fun k _ ↦ by
    have hdv : HasDerivAt v (vp k) k := by
      dsimp only [v, vp]
      convert (hasDerivAt_coneIbpPiece ha m k).add (hasDerivAt_coneIbpPiece ha (-m) k) using 2
      rw [sub_neg_eq_add]
    exact (TauCeti.Real.hasDerivAt_erf k).mul hdv
  have hv_top : Tendsto (fun t : ℝ ↦ TauCeti.Real.erf t * v t) atTop (𝓝 L) := by
    have hvt : Tendsto v atTop (𝓝 L) := by
      convert (tendsto_coneIbpPiece_atTop ha m).add (tendsto_coneIbpPiece_atTop ha (-m)) using 2
      dsimp only [L]; rw [neg_sq]; ring
    simpa [one_mul] using TauCeti.Real.tendsto_erf_atTop.mul hvt
  have hiA := (integrableOn_exp_shifted_linear_comb hα hβ γ).const_mul ((2 / √Real.pi) * (β / α))
  have hiB : IntegrableOn (fun k : ℝ ↦
      (1 / (a * √a)) * (1 - a + 2 * a * m ^ 2) *
        (Real.exp (-k ^ 2) *
          (TauCeti.Real.erf (√(α / β) * (k + γ * √β)) +
            TauCeti.Real.erf (√(α / β) * (k - γ * √β))))) (Set.Ioi 0) := by
    refine (((integrable_exp_neg_mul_sq one_pos).const_mul 2).integrableOn.mono'
      (Continuous.aestronglyMeasurable (by fun_prop)).restrict
      (ae_of_all _ fun k ↦ ?_)).const_mul _
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), neg_one_mul]
    have hsum :
        |TauCeti.Real.erf (√(α / β) * (k + γ * √β)) +
            TauCeti.Real.erf (√(α / β) * (k - γ * √β))| ≤ 2 :=
      (abs_add_le _ _).trans
        (by linarith [(TauCeti.Real.abs_erf_lt_one (√(α / β) * (k + γ * √β))).le,
          (TauCeti.Real.abs_erf_lt_one (√(α / β) * (k - γ * √β))).le])
    linarith [mul_le_mul_of_nonneg_left hsum (Real.exp_pos (-k ^ 2)).le]
  have hint_ibp1 : IntegrableOn (fun k : ℝ ↦ (2 / √Real.pi * Real.exp (-k ^ 2)) * v k)
      (Set.Ioi 0) := by
    have hsum : IntegrableOn (fun k : ℝ ↦
        (2 / √Real.pi) * (β / α) *
            (Real.exp (-(α / β) * (k + γ * √β) ^ 2 - k ^ 2) *
              (γ * √β - (k + γ * √β) * Real.exp (4 * α * γ * k / √β) - k)) +
          (1 / (a * √a)) * (1 - a + 2 * a * m ^ 2) *
            (Real.exp (-k ^ 2) *
              (TauCeti.Real.erf (√(α / β) * (k + γ * √β)) +
                TauCeti.Real.erf (√(α / β) * (k - γ * √β))))) (Set.Ioi 0) := hiA.fun_add hiB
    exact hsum.congr_fun (fun k _ ↦ (cone_ibp_v_mul_exp_eq hα hβ γ k).symm) measurableSet_Ioi
  have hint_ibp2 : IntegrableOn (fun k : ℝ ↦ TauCeti.Real.erf k * vp k) (Set.Ioi 0) := by
    have hvp : Integrable vp :=
      ((integrable_quad_mul_exp_shifted_sq ha m (-1) 0 2).fun_add
        (integrable_quad_mul_exp_shifted_sq ha (-m) (-1) 0 2)).congr
        (ae_of_all _ fun k ↦ by dsimp only [vp]; rw [sub_neg_eq_add]; ring)
    refine hvp.norm.integrableOn.mono' (Continuous.aestronglyMeasurable (by fun_prop)).restrict
      (ae_of_all _ fun k ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm]
    exact mul_le_of_le_one_right (abs_nonneg _) (TauCeti.Real.abs_erf_lt_one k).le
  have hibp := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hv_deriv
    (hint_ibp1.fun_add hint_ibp2) hv_top
  rw [TauCeti.Real.erf_zero, zero_mul, sub_zero, integral_add hint_ibp1 hint_ibp2] at hibp
  have hI222 : (∫ k in Set.Ioi (0 : ℝ), (2 / √Real.pi * Real.exp (-k ^ 2)) * v k) =
      (2 / √Real.pi) * (β / α) *
          (-(β * Real.exp (-α * γ ^ 2) / (α + β) ^ (3 / 2 : ℝ)) *
            (√(α + β) + √Real.pi * γ * (2 * α + β) * Real.exp (α ^ 2 * γ ^ 2 / (α + β)) *
              TauCeti.Real.erf (α * γ / √(α + β)))) +
        (1 / (a * √a)) * (1 - a + 2 * a * m ^ 2) *
          (4 * √Real.pi * Real.owensT (√(2 * α * β / (α + β)) * γ) √(α / β)) := by
    simp_rw [show ∀ k, (2 / √Real.pi * Real.exp (-k ^ 2)) * v k = _ from
      cone_ibp_v_mul_exp_eq hα hβ γ]
    change (∫ k in Set.Ioi (0 : ℝ),
        (2 / √Real.pi) * (β / α) *
            (Real.exp (-(α / β) * (k + γ * √β) ^ 2 - k ^ 2) *
              (γ * √β - (k + γ * √β) * Real.exp (4 * α * γ * k / √β) - k)) +
          (1 / (a * √a)) * (1 - a + 2 * a * m ^ 2) *
            (Real.exp (-k ^ 2) *
              (TauCeti.Real.erf (√(α / β) * (k + γ * √β)) +
                TauCeti.Real.erf (√(α / β) * (k - γ * √β))))) = _
    rw [integral_add hiA hiB, integral_const_mul, integral_const_mul,
      integral_Ioi_exp_shifted_linear_comb hα hβ γ,
      integral_Ioi_exp_neg_sq_mul_erf_add_erf hα hβ γ]
  change ∫ k in Set.Ioi (0 : ℝ), TauCeti.Real.erf k * vp k = L - _
  linarith

private lemma integral_erfc_abs_quad_eq {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (γ : ℝ) :
    ∫ x : ℝ, (2 * β * x ^ 2 - 1) * Real.exp (-α * (x - γ) ^ 2) *
        TauCeti.Real.erfc (√β * |x|) =
      (1 / √β) *
        ((2 / √Real.pi) * (β / α) *
            (-(β * Real.exp (-α * γ ^ 2) / (α + β) ^ (3 / 2 : ℝ)) *
              (√(α + β) + √Real.pi * γ * (2 * α + β) * Real.exp (α ^ 2 * γ ^ 2 / (α + β)) *
                TauCeti.Real.erf (α * γ / √(α + β)))) +
          (1 / ((α / β) * √(α / β))) * (1 - α / β + 2 * (α / β) * (γ * √β) ^ 2) *
            (4 * √Real.pi * Real.owensT (√(2 * α * β / (α + β)) * γ) √(α / β))) := by
  have hsα : 0 < √α := Real.sqrt_pos.mpr hα
  have hsβ : 0 < √β := Real.sqrt_pos.mpr hβ
  let a : ℝ := α / β
  have ha : 0 < a := div_pos hα hβ
  let m : ℝ := γ * √β
  have hscale : (∫ x : ℝ, (2 * β * x ^ 2 - 1) * Real.exp (-α * (x - γ) ^ 2) *
        TauCeti.Real.erfc (√β * |x|)) =
      (1 / √β) * ∫ k : ℝ, (2 * k ^ 2 - 1) * Real.exp (-a * (k - m) ^ 2) *
        TauCeti.Real.erfc |k| := by
    let g : ℝ → ℝ := fun k ↦
      (2 * k ^ 2 - 1) * Real.exp (-a * (k - m) ^ 2) * TauCeti.Real.erfc |k|
    have hcomp := Measure.integral_comp_mul_left g √β
    rw [abs_of_pos (inv_pos.mpr hsβ), smul_eq_mul, ← one_div] at hcomp
    rw [← hcomp]; congr 1; ext x; dsimp only [g, a, m]
    have h1 : 2 * (√β * x) ^ 2 - 1 = 2 * β * x ^ 2 - 1 := by
      rw [mul_pow, Real.sq_sqrt hβ.le, ← mul_assoc]
    have h2 : -(α / β) * (√β * x - γ * √β) ^ 2 = -α * (x - γ) ^ 2 := by
      rw [show √β * x - γ * √β = √β * (x - γ) by ring, mul_pow, Real.sq_sqrt hβ.le]
      field_simp [hβ.ne']
    rw [h1, h2, abs_mul, abs_of_pos hsβ]
  have hint21 : Integrable (fun k : ℝ ↦ (2 * k ^ 2 - 1) * Real.exp (-a * (k - m) ^ 2)) :=
    (integrable_quad_mul_exp_shifted_sq ha m (-1) 0 2).congr (ae_of_all _ fun k ↦ by ring)
  have hint22 (μ' : ℝ) : Integrable (fun k : ℝ ↦
      (2 * k ^ 2 - 1) * Real.exp (-a * (k - μ') ^ 2) * TauCeti.Real.erf |k|) := by
    have hq : Integrable (fun k : ℝ ↦ (2 * k ^ 2 - 1) * Real.exp (-a * (k - μ') ^ 2)) :=
      (integrable_quad_mul_exp_shifted_sq ha μ' (-1) 0 2).congr (ae_of_all _ fun k ↦ by ring)
    refine hq.norm.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun k ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (TauCeti.Real.abs_erf_lt_one |k|).le
  have hsplit : (∫ k : ℝ, (2 * k ^ 2 - 1) * Real.exp (-a * (k - m) ^ 2) *
        TauCeti.Real.erfc |k|) =
      (∫ k : ℝ, (2 * k ^ 2 - 1) * Real.exp (-a * (k - m) ^ 2)) -
        ∫ k : ℝ, (2 * k ^ 2 - 1) * Real.exp (-a * (k - m) ^ 2) * TauCeti.Real.erf |k| := by
    have hrew : (fun k : ℝ ↦ (2 * k ^ 2 - 1) * Real.exp (-a * (k - m) ^ 2) *
        TauCeti.Real.erfc |k|) = fun k : ℝ ↦
        (2 * k ^ 2 - 1) * Real.exp (-a * (k - m) ^ 2) -
          (2 * k ^ 2 - 1) * Real.exp (-a * (k - m) ^ 2) * TauCeti.Real.erf |k| := by
      ext k; rw [TauCeti.Real.erfc_def]; ring
    rw [hrew, integral_sub hint21 (hint22 m)]
  have hfold : (∫ k : ℝ, (2 * k ^ 2 - 1) * Real.exp (-a * (k - m) ^ 2) *
        TauCeti.Real.erf |k|) =
      ∫ k in Set.Ioi (0 : ℝ),
        TauCeti.Real.erf k *
          ((2 * k ^ 2 - 1) * Real.exp (-a * (k - m) ^ 2) +
            (2 * k ^ 2 - 1) * Real.exp (-a * (k + m) ^ 2)) := by
    have hrefl : IntegrableOn (fun k : ℝ ↦
        (2 * (-k) ^ 2 - 1) * Real.exp (-a * (-k - m) ^ 2) * TauCeti.Real.erf |-k|)
        (Set.Ioi 0) := by
      refine (hint22 (-m)).integrableOn.congr_fun (fun k _ ↦ ?_) measurableSet_Ioi
      dsimp only; rw [neg_sq, abs_neg, show -k - m = -(k + m) by ring,
        show k - -m = k + m by ring, neg_sq]
    rw [← integral_add_compl measurableSet_Ioi (hint22 m), compl_Ioi,
      ← integral_comp_neg_Ioi 0
        (fun k : ℝ ↦ (2 * k ^ 2 - 1) * Real.exp (-a * (k - m) ^ 2) * TauCeti.Real.erf |k|),
      neg_zero, ← integral_add (hint22 m).integrableOn hrefl]
    refine setIntegral_congr_fun measurableSet_Ioi fun k (hk : 0 < k) ↦ ?_
    rw [abs_neg, abs_of_pos hk, neg_sq, show -k - m = -(k + m) by ring, neg_sq]; ring
  have hcancel_L : √Real.pi * √(β / α) * (β / α + 2 * β * γ ^ 2 - 1) =
      (√Real.pi / (a * √a)) * (1 - a + 2 * a * m ^ 2) := by
    dsimp only [a, m]
    rw [Real.sqrt_div hβ.le α, Real.sqrt_div hα.le β, mul_pow, Real.sq_sqrt hβ.le]
    field_simp [hα.ne', hβ.ne', hsα.ne', hsβ.ne']; ring
  rw [hscale, hsplit, integral_two_mul_sq_sub_one_mul_exp hα hβ γ, hfold,
    integral_Ioi_erf_mul_cone_quad hα hβ γ, hcancel_L]
  dsimp only [a, m]
  ring

/-- Closed-form evaluation of the asymmetric bivariate Gaussian cone integral
`∫ x : ℝ, ∫ y in Set.Ioi |x|, (y ^ 2 - x ^ 2) * exp (-α * (x - γ) ^ 2 - β * y ^ 2)` in terms of
`TauCeti.Real.erf` and `Real.owensT` for `0 < α`, `0 < β`, and `γ : ℝ`. -/
theorem integral_main {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (γ : ℝ) :
    ∫ x : ℝ, ∫ y in Set.Ioi |x|, (y ^ 2 - x ^ 2) * Real.exp (-α * (x - γ) ^ 2 - β * y ^ 2) =
      (Real.exp (-α * γ ^ 2) / (2 * α * β)) *
          (1 + √Real.pi * γ * √(α + β) * Real.exp (α ^ 2 * γ ^ 2 / (α + β)) *
            TauCeti.Real.erf (α * γ / √(α + β))) +
        Real.pi * ((α - β - 2 * α * β * γ ^ 2) / (α * β) ^ (3 / 2 : ℝ)) *
          Real.owensT (γ * √(2 * α * β / (α + β))) √(α / β) := by
  have hαβ : 0 < α + β := add_pos hα hβ
  have hsα : 0 < √α := Real.sqrt_pos.mpr hα
  have hsβ : 0 < √β := Real.sqrt_pos.mpr hβ
  have hsαβ : 0 < √(α + β) := Real.sqrt_pos.mpr hαβ
  have hπ : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  simp_rw [integral_Ioi_abs_sq_sub_sq_mul_exp α hβ γ]
  have hint_I1 : Integrable (fun x : ℝ ↦
      (1 / (2 * β)) * |x| * Real.exp (-α * (x - γ) ^ 2 - β * x ^ 2)) := by
    have h : Integrable (fun x : ℝ ↦ |x| * Real.exp (-α * (x - γ) ^ 2 - β * x ^ 2)) := by
      refine (integrable_mul_exp_neg_mul_sq hβ).norm.mono'
        (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, abs_mul,
        abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (x - γ)])) (abs_nonneg x)
    exact (h.const_mul (1 / (2 * β))).congr (ae_of_all _ fun x ↦ by ring)
  have hint_I2 : Integrable (fun x : ℝ ↦
      (√Real.pi / (4 * β ^ (3 / 2 : ℝ))) * (2 * β * x ^ 2 - 1) *
        Real.exp (-α * (x - γ) ^ 2) * TauCeti.Real.erfc (√β * |x|)) := by
    have hdom := (integrable_quad_mul_exp_shifted_sq hα γ 1 0 (2 * β)).const_mul
      (2 * (√Real.pi / (4 * β ^ (3 / 2 : ℝ))))
    refine hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_pos (by positivity : 0 < √Real.pi / (4 * β ^ (3 / 2 : ℝ))),
      abs_of_pos (Real.exp_pos _), abs_of_pos (TauCeti.Real.erfc_pos _)]
    have hpoly : |2 * β * x ^ 2 - 1| ≤ 1 + 0 * x + 2 * β * x ^ 2 := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (by positivity), abs_one]; linarith
    have herfc2 : TauCeti.Real.erfc (√β * |x|) ≤ 2 := (TauCeti.Real.erfc_lt_two _).le
    have herfc0 : 0 ≤ TauCeti.Real.erfc (√β * |x|) := (TauCeti.Real.erfc_pos _).le
    have h1 : √Real.pi / (4 * β ^ (3 / 2 : ℝ)) * |2 * β * x ^ 2 - 1| * Real.exp (-α * (x - γ) ^ 2) ≤
        √Real.pi / (4 * β ^ (3 / 2 : ℝ)) * (1 + 0 * x + 2 * β * x ^ 2) *
          Real.exp (-α * (x - γ) ^ 2) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpoly (by positivity)) (Real.exp_pos _).le
    have hpos_rhs : 0 ≤ √Real.pi / (4 * β ^ (3 / 2 : ℝ)) * (1 + 0 * x + 2 * β * x ^ 2) *
        Real.exp (-α * (x - γ) ^ 2) := by
      have hp : 0 ≤ 1 + 0 * x + 2 * β * x ^ 2 := by nlinarith [sq_nonneg x]
      exact mul_nonneg (mul_nonneg (by positivity) hp) (Real.exp_pos _).le
    exact (mul_le_mul h1 herfc2 herfc0 hpos_rhs).trans_eq (by ring)
  rw [integral_sub hint_I1 hint_I2,
    show (∫ x : ℝ, (1 / (2 * β)) * |x| * Real.exp (-α * (x - γ) ^ 2 - β * x ^ 2)) =
      (1 / (2 * β)) * ∫ x : ℝ, |x| * Real.exp (-α * (x - γ) ^ 2 - β * x ^ 2) by
      simp_rw [mul_assoc]; exact integral_const_mul _ _,
    show (∫ x : ℝ, (√Real.pi / (4 * β ^ (3 / 2 : ℝ))) * (2 * β * x ^ 2 - 1) *
        Real.exp (-α * (x - γ) ^ 2) * TauCeti.Real.erfc (√β * |x|)) =
      (√Real.pi / (4 * β ^ (3 / 2 : ℝ))) *
        ∫ x : ℝ, (2 * β * x ^ 2 - 1) * Real.exp (-α * (x - γ) ^ 2) *
          TauCeti.Real.erfc (√β * |x|) by
      simp_rw [mul_assoc]; exact integral_const_mul _ _,
    integral_abs_mul_exp_shifted_sq hα hβ γ, integral_erfc_abs_quad_eq hα hβ γ,
    rpow_three_halves_eq_mul_sqrt hβ.le, rpow_three_halves_eq_mul_sqrt hαβ.le,
    rpow_three_halves_eq_mul_sqrt (mul_pos hα hβ).le,
    Real.sqrt_mul hα.le β, mul_comm (√(2 * α * β / (α + β))) γ,
    Real.sqrt_div hα.le β, mul_pow, Real.sq_sqrt hβ.le]
  have hsβ2 : (√β) ^ 2 = β := Real.sq_sqrt hβ.le
  have hsαβ2 : (√(α + β)) ^ 2 = α + β := Real.sq_sqrt hαβ.le
  have hπ2 : (√Real.pi) ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  have hcoef : (√Real.pi / (4 * (β * √β))) * (1 / √β) = √Real.pi / (4 * β ^ 2) := by
    field_simp [hβ.ne', hsβ.ne']; rw [hsβ2]
  have h_erf_part :
      (1 / (2 * β)) * ((Real.exp (-α * γ ^ 2) / ((α + β) * √(α + β))) *
          (√(α + β) + √Real.pi * α * γ * Real.exp (α ^ 2 * γ ^ 2 / (α + β)) *
            TauCeti.Real.erf (α * γ / √(α + β)))) -
        (√Real.pi / (4 * (β * √β))) * ((1 / √β) * ((2 / √Real.pi) * (β / α) *
          (-(β * Real.exp (-α * γ ^ 2) / ((α + β) * √(α + β))) *
            (√(α + β) + √Real.pi * γ * (2 * α + β) * Real.exp (α ^ 2 * γ ^ 2 / (α + β)) *
              TauCeti.Real.erf (α * γ / √(α + β)))))) =
      (Real.exp (-α * γ ^ 2) / (2 * α * β)) *
          (1 + √Real.pi * γ * √(α + β) * Real.exp (α ^ 2 * γ ^ 2 / (α + β)) *
            TauCeti.Real.erf (α * γ / √(α + β))) := by
    rw [← mul_assoc (√Real.pi / (4 * (β * √β))), hcoef]
    field_simp [hα.ne', hβ.ne', hαβ.ne', hsαβ.ne', hπ.ne']
    linear_combination
      -4 * (α + β) * γ * √Real.pi * Real.exp (α ^ 2 * γ ^ 2 / (α + β)) *
        TauCeti.Real.erf (α * γ / √(α + β)) * Real.mul_self_sqrt hαβ.le
  have h_owens_part : ∀ t : ℝ,
      -((√Real.pi / (4 * (β * √β))) * ((1 / √β) *
          ((1 / (α / β * (√α / √β))) * (1 - α / β + 2 * (α / β) * (γ ^ 2 * β)) *
            (4 * √Real.pi * t)))) =
      Real.pi * ((α - β - 2 * α * β * γ ^ 2) / (α * β * (√α * √β))) * t := fun t ↦ by
    rw [← mul_assoc (√Real.pi / (4 * (β * √β))), hcoef]
    field_simp [hα.ne', hβ.ne', hsα.ne', hsβ.ne']
    rw [hsβ2, hπ2]; ring
  linear_combination h_erf_part +
    h_owens_part (Real.owensT (γ * √(2 * α * β / (α + β))) (√α / √β))

/-- Product-measure cone formulation of `integral_main` over `{p : ℝ × ℝ | |p.1| < p.2}` for
`0 < α`, `0 < β`, and `γ : ℝ`. -/
theorem integral_main_prod {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (γ : ℝ) :
    ∫ p in {p : ℝ × ℝ | |p.1| < p.2},
        (p.2 ^ 2 - p.1 ^ 2) * Real.exp (-α * (p.1 - γ) ^ 2 - β * p.2 ^ 2) =
      (Real.exp (-α * γ ^ 2) / (2 * α * β)) *
          (1 + √Real.pi * γ * √(α + β) * Real.exp (α ^ 2 * γ ^ 2 / (α + β)) *
            TauCeti.Real.erf (α * γ / √(α + β))) +
        Real.pi * ((α - β - 2 * α * β * γ ^ 2) / (α * β) ^ (3 / 2 : ℝ)) *
          Real.owensT (γ * √(2 * α * β / (α + β))) √(α / β) := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | |p.1| < p.2}
  let F : ℝ × ℝ → ℝ := fun p ↦
    (p.2 ^ 2 - p.1 ^ 2) * Real.exp (-α * (p.1 - γ) ^ 2 - β * p.2 ^ 2)
  have hS : MeasurableSet S :=
    (isOpen_lt (continuous_abs.comp continuous_fst) continuous_snd).measurableSet
  have hF : Integrable F (volume.prod volume) := integrable_prod_sq_sub_sq_mul_exp hα hβ γ
  rw [show (∫ p in S, F p) = ∫ p : ℝ × ℝ, S.indicator F p ∂(volume.prod volume) from
      (integral_indicator hS).symm,
    integral_prod (S.indicator F) (hF.indicator hS), ← integral_main hα hβ γ]
  congr 1; ext x
  rw [← integral_indicator measurableSet_Ioi]
  refine MeasureTheory.integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  by_cases hxy : |x| < y
  · simp [S, F, hxy]
  · simp [S, F, hxy]

/-- Zero-shift specialization (`γ = 0`) of the bivariate Gaussian cone integral `integral_main`
for `0 < α` and `0 < β` in terms of `Real.arctan`. -/
theorem integral_main_zero {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∫ x : ℝ, ∫ y in Set.Ioi |x|, (y ^ 2 - x ^ 2) * Real.exp (-α * x ^ 2 - β * y ^ 2) =
      (√(α * β) + (α - β) * Real.arctan √(α / β)) / (2 * (α * β) ^ (3 / 2 : ℝ)) := by
  have h0 := integral_main hα hβ 0
  simp only [sub_zero, zero_pow two_ne_zero, mul_zero, Real.exp_zero, zero_mul, zero_div,
    TauCeti.Real.erf_zero, add_zero, mul_one, Real.owensT_zero_left] at h0
  rw [h0]
  have hprod : 0 < α * β := mul_pos hα hβ
  have hsprod : 0 < √(α * β) := Real.sqrt_pos.mpr hprod
  rw [rpow_three_halves_eq_mul_sqrt hprod.le]
  field_simp [hα.ne', hβ.ne', hsprod.ne', Real.pi_pos.ne']

/-- Closed-form evaluation of the asymmetric bivariate Gaussian crossing integral
`∫ x : ℝ, ∫ y : ℝ, |y ^ 2 - x ^ 2| * exp (-α * (x - γ) ^ 2 - β * y ^ 2)` over `ℝ²` in terms of
`TauCeti.Real.erf` and `Real.owensT` for `0 < α`, `0 < β`, and `γ : ℝ`. -/
theorem integral_crossing {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (γ : ℝ) :
    ∫ x : ℝ, ∫ y : ℝ, |y ^ 2 - x ^ 2| * Real.exp (-α * (x - γ) ^ 2 - β * y ^ 2) =
      (2 * Real.exp (-α * γ ^ 2) / (α * β)) *
          (1 + √Real.pi * γ * √(α + β) * Real.exp (α ^ 2 * γ ^ 2 / (α + β)) *
            TauCeti.Real.erf (α * γ / √(α + β))) +
        4 * Real.pi * ((α - β - 2 * α * β * γ ^ 2) / (α * β) ^ (3 / 2 : ℝ)) *
          (Real.owensT (γ * √(2 * α * β / (α + β))) √(α / β) - 1 / 8) := by
  let f : ℝ → ℝ → ℝ := fun x y ↦
    (y ^ 2 - x ^ 2) * Real.exp (-α * (x - γ) ^ 2 - β * y ^ 2)
  let g : ℝ → ℝ → ℝ := fun x y ↦
    max (y ^ 2 - x ^ 2) 0 * Real.exp (-α * (x - γ) ^ 2 - β * y ^ 2)
  have hf_1d : ∀ x : ℝ, Integrable (f x) := fun x ↦ by
    have h := (integrable_quad_mul_exp_shifted_sq hβ 0 (-x ^ 2) 0 1).const_mul
      (Real.exp (-α * (x - γ) ^ 2))
    refine h.congr (ae_of_all _ fun y ↦ ?_)
    dsimp only [f]
    rw [sub_zero, show -α * (x - γ) ^ 2 - β * y ^ 2 = -α * (x - γ) ^ 2 + (-β * y ^ 2) by ring,
      Real.exp_add]; ring
  have hg_1d : ∀ x : ℝ, Integrable (g x) := fun x ↦ by
    refine (hf_1d x).norm.mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun y ↦ ?_)
    dsimp only [f, g]
    rw [Real.norm_of_nonneg (mul_nonneg (le_max_right _ _) (Real.exp_pos _).le),
      Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (max_le (le_abs_self _) (abs_nonneg _)) (Real.exp_pos _).le
  have hg_eval : ∀ x : ℝ, ∫ y : ℝ, g x y = 2 * ∫ y in Set.Ioi |x|, f x y := fun x ↦ by
    rw [← integral_add_compl measurableSet_Ioi (hg_1d x), compl_Ioi,
      ← integral_comp_neg_Ioi 0 (g x), neg_zero]
    have heven : ∫ y in Set.Ioi (0 : ℝ), g x (-y) = ∫ y in Set.Ioi (0 : ℝ), g x y :=
      setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by dsimp only [g]; rw [neg_sq]
    rw [heven, ← two_mul]
    congr 1
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
    congr 1; ext y
    by_cases hy0 : 0 < y
    · by_cases hxy : |x| < y
      · have hsq : x ^ 2 ≤ y ^ 2 := by
          nlinarith [hxy, abs_nonneg x, le_abs_self x, neg_le_abs x]
        simp [Set.mem_Ioi.mpr hy0, Set.mem_Ioi.mpr hxy, g, f,
          max_eq_left (sub_nonneg.mpr hsq)]
      · have hsq : y ^ 2 ≤ x ^ 2 := by
          nlinarith [hy0, not_lt.mp hxy, le_abs_self x, neg_le_abs x, sq_abs x]
        simp [Set.mem_Ioi.mpr hy0, hxy, g, max_eq_right (sub_nonpos.mpr hsq)]
    · have hnot : ¬ |x| < y := fun h ↦ hy0 ((abs_nonneg x).trans_lt h)
      simp [hy0, hnot]
  have hinner : ∀ x : ℝ,
      ∫ y : ℝ, |y ^ 2 - x ^ 2| * Real.exp (-α * (x - γ) ^ 2 - β * y ^ 2) =
        4 * (∫ y in Set.Ioi |x|, f x y) - ∫ y : ℝ, f x y := fun x ↦ by
    have hpt : (fun y : ℝ ↦ |y ^ 2 - x ^ 2| * Real.exp (-α * (x - γ) ^ 2 - β * y ^ 2)) =
        fun y : ℝ ↦ 2 * g x y - f x y := by
      ext y; dsimp only [f, g]
      rcases le_total 0 (y ^ 2 - x ^ 2) with hu | hu
      · rw [abs_of_nonneg hu, max_eq_left hu]; ring
      · rw [abs_of_nonpos hu, max_eq_right hu]; ring
    rw [hpt, integral_sub ((hg_1d x).const_mul 2) (hf_1d x), integral_const_mul, hg_eval x]; ring
  simp_rw [hinner]
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | |p.1| < p.2}
  have hS : MeasurableSet S :=
    (isOpen_lt (continuous_abs.comp continuous_fst) continuous_snd).measurableSet
  have hF_prod : Integrable (fun p : ℝ × ℝ ↦ f p.1 p.2) (volume.prod volume) :=
    integrable_prod_sq_sub_sq_mul_exp hα hβ γ
  have hint_cone : Integrable (fun x : ℝ ↦ ∫ y in Set.Ioi |x|, f x y) := by
    refine (hF_prod.indicator hS).integral_prod_left.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [← integral_indicator measurableSet_Ioi]
    refine MeasureTheory.integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    by_cases hxy : |x| < y
    · simp [S, f, hxy]
    · simp [S, f, hxy]
  rw [integral_sub (hint_cone.const_mul 4) hF_prod.integral_prod_left, integral_const_mul,
    integral_main hα hβ γ, integral_sq_sub_sq_mul_exp hα hβ γ]
  ring

/-- Product-measure formulation of `integral_crossing` over `ℝ × ℝ` for `0 < α`, `0 < β`,
and `γ : ℝ`. -/
theorem integral_crossing_prod {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (γ : ℝ) :
    ∫ p : ℝ × ℝ, |p.2 ^ 2 - p.1 ^ 2| * Real.exp (-α * (p.1 - γ) ^ 2 - β * p.2 ^ 2) =
      (2 * Real.exp (-α * γ ^ 2) / (α * β)) *
          (1 + √Real.pi * γ * √(α + β) * Real.exp (α ^ 2 * γ ^ 2 / (α + β)) *
            TauCeti.Real.erf (α * γ / √(α + β))) +
        4 * Real.pi * ((α - β - 2 * α * β * γ ^ 2) / (α * β) ^ (3 / 2 : ℝ)) *
          (Real.owensT (γ * √(2 * α * β / (α + β))) √(α / β) - 1 / 8) := by
  change (∫ p : ℝ × ℝ, _ ∂(volume.prod volume)) = _
  rw [integral_prod _ (integrable_prod_abs_sq_sub_sq_mul_exp hα hβ γ), integral_crossing hα hβ γ]

/-- Zero-shift specialization (`γ = 0`) of the bivariate Gaussian crossing integral
`integral_crossing` for `0 < α` and `0 < β` in terms of `Real.arctan`. -/
theorem integral_crossing_zero {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∫ x : ℝ, ∫ y : ℝ, |y ^ 2 - x ^ 2| * Real.exp (-α * x ^ 2 - β * y ^ 2) =
      (2 / (α * β) ^ (3 / 2 : ℝ)) *
        (√(α * β) + (α - β) * (Real.arctan √(α / β) - Real.pi / 4)) := by
  have h0 := integral_crossing hα hβ 0
  simp only [sub_zero, zero_pow two_ne_zero, mul_zero, Real.exp_zero, zero_mul, zero_div,
    TauCeti.Real.erf_zero, add_zero, mul_one, Real.owensT_zero_left] at h0
  rw [h0]
  have hprod : 0 < α * β := mul_pos hα hβ
  have hsprod : 0 < √(α * β) := Real.sqrt_pos.mpr hprod
  rw [rpow_three_halves_eq_mul_sqrt hprod.le]
  field_simp [hα.ne', hβ.ne', hsprod.ne', Real.pi_pos.ne']
  ring

/-- Arctangent shift identity `arctan a - π / 4 = arctan ((a - 1) / (a + 1))` for `0 ≤ a`. -/
theorem arctan_sub_pi_div_four_eq {a : ℝ} (ha : 0 ≤ a) :
    Real.arctan a - Real.pi / 4 = Real.arctan ((a - 1) / (a + 1)) := by
  have h := Real.arctan_add (x := a) (y := -1) (by linarith)
  rw [Real.arctan_neg, Real.arctan_one, ← sub_eq_add_neg] at h
  exact h.trans (congrArg Real.arctan (by ring))

/-- Uniform upper bound `√(α * β) * ∫ x, ∫ y, |y ^ 2 - x ^ 2| * exp (-α * (x - γ) ^ 2 - β * y ^ 2)
≤ 8 * (1 / α + 1 / β + γ ^ 2)` for `0 < α`, `0 < β`, and `γ : ℝ`, used to dominate the
level-crossing variance integrand in Geman–Piterbarg integrability arguments. -/
theorem sqrt_mul_integral_crossing_le {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (γ : ℝ) :
    √(α * β) *
        (∫ x : ℝ, ∫ y : ℝ, |y ^ 2 - x ^ 2| * Real.exp (-α * (x - γ) ^ 2 - β * y ^ 2)) ≤
      8 * (1 / α + 1 / β + γ ^ 2) := by
  have hf_int : Integrable
      (fun p : ℝ × ℝ ↦ |p.2 ^ 2 - p.1 ^ 2| * Real.exp (-α * (p.1 - γ) ^ 2 - β * p.2 ^ 2))
      (volume.prod volume) := integrable_prod_abs_sq_sub_sq_mul_exp hα hβ γ
  have hx0 : Integrable (fun x : ℝ ↦ Real.exp (-α * (x - γ) ^ 2)) := by
    simpa using integrable_quad_mul_exp_shifted_sq hα γ 1 0 0
  have hx2 : Integrable (fun x : ℝ ↦ (x - γ) ^ 2 * Real.exp (-α * (x - γ) ^ 2)) :=
    (integrable_quad_mul_exp_shifted_sq hα γ (γ ^ 2) (-2 * γ) 1).congr (ae_of_all _ fun _ ↦ by ring)
  have hy0 : Integrable (fun y : ℝ ↦ Real.exp (-β * y ^ 2)) := integrable_exp_neg_mul_sq hβ
  have hy2 : Integrable (fun y : ℝ ↦ y ^ 2 * Real.exp (-β * y ^ 2)) :=
    integrable_sq_mul_exp_neg_mul_sq hβ
  let G : ℝ × ℝ → ℝ := fun p ↦
    (2 * ((p.1 - γ) ^ 2 * Real.exp (-α * (p.1 - γ) ^ 2)) * Real.exp (-β * p.2 ^ 2) +
      Real.exp (-α * (p.1 - γ) ^ 2) * (p.2 ^ 2 * Real.exp (-β * p.2 ^ 2))) +
      (2 * γ ^ 2 * Real.exp (-α * (p.1 - γ) ^ 2)) * Real.exp (-β * p.2 ^ 2)
  have hi1 := (hx2.const_mul 2).mul_prod hy0
  have hi2 := hx0.mul_prod hy2
  have hi3 := (hx0.const_mul (2 * γ ^ 2)).mul_prod hy0
  have hG_int : Integrable G (volume.prod volume) := (hi1.fun_add hi2).fun_add hi3
  have hle_pt : ∀ p : ℝ × ℝ,
      |p.2 ^ 2 - p.1 ^ 2| * Real.exp (-α * (p.1 - γ) ^ 2 - β * p.2 ^ 2) ≤ G p := fun p ↦ by
    have habs : |p.2 ^ 2 - p.1 ^ 2| ≤ 2 * (p.1 - γ) ^ 2 + p.2 ^ 2 + 2 * γ ^ 2 := by
      have h1 : |p.2 ^ 2 - p.1 ^ 2| ≤ p.2 ^ 2 + p.1 ^ 2 := by
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg (sq_nonneg p.2), abs_of_nonneg (sq_nonneg p.1)]
      nlinarith [sq_nonneg (p.1 - 2 * γ)]
    rw [show -α * (p.1 - γ) ^ 2 - β * p.2 ^ 2 = -α * (p.1 - γ) ^ 2 + (-β * p.2 ^ 2) by ring,
      Real.exp_add]
    exact (mul_le_mul_of_nonneg_right habs (by positivity)).trans_eq (by dsimp only [G]; ring)
  have hint_le : (∫ x : ℝ, ∫ y : ℝ, |y ^ 2 - x ^ 2| * Real.exp (-α * (x - γ) ^ 2 - β * y ^ 2)) ≤
      ∫ p : ℝ × ℝ, G p ∂(volume.prod volume) := by
    rw [← integral_prod _ hf_int]
    exact integral_mono hf_int hG_int hle_pt
  have hG_eval : ∫ p : ℝ × ℝ, G p ∂(volume.prod volume) =
      (Real.pi / √(α * β)) * (1 / α + 1 / (2 * β) + 2 * γ ^ 2) := by
    dsimp only [G]
    rw [integral_add (hi1.fun_add hi2) hi3, integral_add hi1 hi2,
      integral_prod_mul (μ := volume) (ν := volume)
        (fun x ↦ 2 * ((x - γ) ^ 2 * Real.exp (-α * (x - γ) ^ 2)))
        (fun y ↦ Real.exp (-β * y ^ 2)),
      integral_prod_mul (μ := volume) (ν := volume)
        (fun x ↦ Real.exp (-α * (x - γ) ^ 2))
        (fun y ↦ y ^ 2 * Real.exp (-β * y ^ 2)),
      integral_prod_mul (μ := volume) (ν := volume)
        (fun x ↦ 2 * γ ^ 2 * Real.exp (-α * (x - γ) ^ 2))
        (fun y ↦ Real.exp (-β * y ^ 2)),
      integral_const_mul, integral_const_mul,
      MeasureTheory.integral_sub_right_eq_self (fun u ↦ u ^ 2 * Real.exp (-α * u ^ 2)) γ,
      MeasureTheory.integral_sub_right_eq_self (fun u ↦ Real.exp (-α * u ^ 2)) γ,
      integral_sq_mul_exp_neg_mul_sq hα, integral_gaussian α,
      integral_sq_mul_exp_neg_mul_sq hβ, integral_gaussian β,
      Real.sqrt_div Real.pi_pos.le α, Real.sqrt_div Real.pi_pos.le β, Real.sqrt_mul hα.le β]
    have hsα : 0 < √α := Real.sqrt_pos.mpr hα
    have hsβ : 0 < √β := Real.sqrt_pos.mpr hβ
    field_simp [hα.ne', hβ.ne', hsα.ne', hsβ.ne']
    rw [Real.sq_sqrt Real.pi_pos.le]
  have hsprod : 0 < √(α * β) := Real.sqrt_pos.mpr (mul_pos hα hβ)
  calc √(α * β) * (∫ x : ℝ, ∫ y : ℝ, |y ^ 2 - x ^ 2| * Real.exp (-α * (x - γ) ^ 2 - β * y ^ 2))
      ≤ √(α * β) * ∫ p : ℝ × ℝ, G p ∂(volume.prod volume) :=
        mul_le_mul_of_nonneg_left hint_le hsprod.le
    _ = Real.pi * (1 / α + 1 / (2 * β) + 2 * γ ^ 2) := by rw [hG_eval]; field_simp [hsprod.ne']
    _ ≤ 8 * (1 / α + 1 / β + γ ^ 2) := by
        have hπ4 : Real.pi < 4 := Real.pi_lt_four
        have h1α : 0 < 1 / α := one_div_pos.mpr hα
        have h1β : 0 < 1 / β := one_div_pos.mpr hβ
        have hg2 : 0 ≤ γ ^ 2 := sq_nonneg γ
        rw [show 1 / (2 * β) = (1 / 2) * (1 / β) by ring]
        nlinarith

end Papers.arxiv_2605_25278
