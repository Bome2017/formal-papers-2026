module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cetin Hakimoglu-Brown, "Collapsing Fifty
   Dilogarithm Arguments to Five Terms over $\mathbb{Q}\bigl(u,\sqrt{4-3u^{2}}\bigr)$",
   arXiv:2608.23792 (v1), https://arxiv.org/abs/2608.23792. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ComplexDilogarithm
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Parametric Sextic Integrals, Nonsingular Domain, and Complex Four-Term Relation

This module formalizes the parametric sextic integral pair, the nonsingular parameter domain
$\Omega$, and the complex four-term dilogarithm relation in Lean under standard Lean axioms:
* the principal complex square root formula $z^{1/2} = \exp\bigl(\frac{1}{2}\log z\bigr)$ and its
  squaring identity $(z^{1/2})^2 = z$;
* the cubic profile $g(x) = x(1 - x^2)$, the parametric sextic integrals $w_1(h)$ and $w_2(h)$,
  their interval integrability away from poles on $[0, 1]$, and the equality $w_1(h) = w_2(h)$ via
  the logarithmic primitive $F_h(y) = \int_0^y \frac{\log s}{1 + h^2 s^2}\,ds$;
* the nonsingular domain $\Omega = \mathbb{C} \setminus \bigl(i[\frac{3\sqrt{3}}{2}, \infty) \cup
  -i[\frac{3\sqrt{3}}{2}, \infty)\bigr)$, the sharp upper bound $g(x) \le \frac{2}{3\sqrt{3}}$ on
  $[0, 1]$, nonsingularity at real roots of $3u^4 - 15u^2 + 16 = 0$, imaginary Clausen parameters
  $u = ik$, and off-real parameters $\mathrm{Im}\,u \neq 0$, together with the sextic difference
  factorization;
* the complex Landen relation $\mathrm{Li}_2(w) + \mathrm{Li}_2\bigl(\frac{w}{w - 1}\bigr) =
  -\frac{1}{2}\log^2(1 - w)$ for $1 - w \in \mathbb{C} \setminus (-\infty, 0]$ and the complex
  four-term relation for $\mathrm{Li}_2$ on the doubly slit plane.

## Main declarations

* `Papers.arxiv_2608_23792.cpow_half_eq_exp_half_log`,
  `Papers.arxiv_2608_23792.cpow_half_sq`
* `Papers.arxiv_2608_23792.cubicProfile`, `Papers.arxiv_2608_23792.sexticIntegralW1`,
  `Papers.arxiv_2608_23792.sexticIntegralW2`,
  `Papers.arxiv_2608_23792.intervalIntegrable_sexticIntegralW1`,
  `Papers.arxiv_2608_23792.intervalIntegrable_sexticIntegralW2`,
  `Papers.arxiv_2608_23792.sexticIntegralW1_eq_sexticIntegralW2`
* `Papers.arxiv_2608_23792.cubicProfile_nonneg`,
  `Papers.arxiv_2608_23792.cubicProfile_inv_sqrt_three`,
  `Papers.arxiv_2608_23792.cubicProfile_le_max`,
  `Papers.arxiv_2608_23792.nonsingularDomainOmega`,
  `Papers.arxiv_2608_23792.mem_nonsingularDomainOmega_iff`,
  `Papers.arxiv_2608_23792.mem_nonsingularDomainOmega_iff_forall_ne_zero`,
  `Papers.arxiv_2608_23792.div_cubicProfile_mem_nonsingularDomainOmega_iff`,
  `Papers.arxiv_2608_23792.max_cubicProfile_lt_abs_of_quartic`,
  `Papers.arxiv_2608_23792.clausen_param_eq_and_mem_nonsingularDomainOmega`,
  `Papers.arxiv_2608_23792.sextic_diff_factorization`,
  `Papers.arxiv_2608_23792.div_cubicProfile_mem_nonsingularDomainOmega_of_im_ne_zero`
* `Papers.arxiv_2608_23792.polylog_two_add_polylog_two_div_sub_one`,
  `Papers.arxiv_2608_23792.polylog_two_four_term`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2608.23792`), Section
 (Subsections  and ):
* Display `\eqref{eq:w1w2}` and Lemma : `cubicProfile`, `sexticIntegralW1`,
  `sexticIntegralW2`, `intervalIntegrable_sexticIntegralW1`,
  `intervalIntegrable_sexticIntegralW2`, `sexticIntegralW1_eq_sexticIntegralW2`
* Displays `\eqref{eq:Omega}`, `\eqref{eq:nonsing}`, `\eqref{eq:factor}`:
  `cubicProfile_nonneg`, `cubicProfile_inv_sqrt_three`, `cubicProfile_le_max`,
  `nonsingularDomainOmega`, `mem_nonsingularDomainOmega_iff`,
  `mem_nonsingularDomainOmega_iff_forall_ne_zero`,
  `div_cubicProfile_mem_nonsingularDomainOmega_iff`, `max_cubicProfile_lt_abs_of_quartic`,
  `clausen_param_eq_and_mem_nonsingularDomainOmega`, `sextic_diff_factorization`
* Display `\eqref{eq:fourterm}`: `polylog_two_four_term`

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2608_23792

open Complex Filter MeasureTheory Set TauCeti.Polylog
open scoped Real Topology

/-! ### Principal Square Root and the Sextic Integral Pair -/

/-- Principal complex square root representation: for $z \neq 0$,
$z^{1/2} = \exp\bigl(\frac{1}{2}\log z\bigr)$. -/
theorem cpow_half_eq_exp_half_log {z : ℂ} (hz : z ≠ 0) :
    z ^ (1 / 2 : ℂ) = Complex.exp ((1 / 2 : ℂ) * Complex.log z) := by
  rw [Complex.cpow_def_of_ne_zero hz, mul_comm]

/-- Squaring the principal complex square root recovers $z$ for every $z \in \mathbb{C}$. -/
theorem cpow_half_sq (z : ℂ) : (z ^ (1 / 2 : ℂ)) ^ 2 = z := by
  by_cases hz : z = 0
  · subst hz; simp
  · rw [cpow_half_eq_exp_half_log hz, ← Complex.exp_nat_mul]
    have hexp : (2 : ℕ) * ((1 / 2 : ℂ) * Complex.log z) = Complex.log z := by push_cast; ring
    rw [hexp, Complex.exp_log hz]

/-- The cubic profile $g(x) = x(1 - x^2)$ appearing in the denominator of the sextic integral
pair. -/
def cubicProfile (x : ℝ) : ℝ :=
  x * (1 - x ^ 2)

/-- Definitional unfolding of `cubicProfile`. -/
theorem cubicProfile_def (x : ℝ) : cubicProfile x = x * (1 - x ^ 2) := by
  rfl

/-- The cubic profile vanishes at $0$. -/
@[simp, grind =]
theorem cubicProfile_zero : cubicProfile 0 = 0 := by
  simp [cubicProfile]

/-- The cubic profile vanishes at $1$. -/
@[simp, grind =]
theorem cubicProfile_one : cubicProfile 1 = 0 := by
  simp [cubicProfile]

/-- The first parametric sextic integral
$w_1(h) = \int_0^1 \frac{(3x^2 - 1)\log x}{1 + h^2 g(x)^2}\,dx$. -/
noncomputable def sexticIntegralW1 (h : ℂ) : ℂ :=
  ∫ x : ℝ in (0 : ℝ)..1,
    (((3 * x ^ 2 - 1) * Real.log x : ℝ) : ℂ) / (1 + h ^ 2 * (cubicProfile x : ℂ) ^ 2)

/-- Definitional unfolding of `sexticIntegralW1`. -/
theorem sexticIntegralW1_def (h : ℂ) :
    sexticIntegralW1 h =
      ∫ x : ℝ in (0 : ℝ)..1,
        (((3 * x ^ 2 - 1) * Real.log x : ℝ) : ℂ) / (1 + h ^ 2 * (cubicProfile x : ℂ) ^ 2) := by
  rfl

/-- The second parametric sextic integral
$w_2(h) = \int_0^1 \frac{(1 - 3x^2)\log(1 - x^2)}{1 + h^2 g(x)^2}\,dx$. -/
noncomputable def sexticIntegralW2 (h : ℂ) : ℂ :=
  ∫ x : ℝ in (0 : ℝ)..1,
    (((1 - 3 * x ^ 2) * Real.log (1 - x ^ 2) : ℝ) : ℂ) / (1 + h ^ 2 * (cubicProfile x : ℂ) ^ 2)

/-- Definitional unfolding of `sexticIntegralW2`. -/
theorem sexticIntegralW2_def (h : ℂ) :
    sexticIntegralW2 h =
      ∫ x : ℝ in (0 : ℝ)..1,
        (((1 - 3 * x ^ 2) * Real.log (1 - x ^ 2) : ℝ) : ℂ) /
          (1 + h ^ 2 * (cubicProfile x : ℂ) ^ 2) := by
  rfl

private lemma continuous_cubicProfile : Continuous cubicProfile := by
  rw [show cubicProfile = fun x ↦ x * (1 - x ^ 2) from funext cubicProfile_def]
  fun_prop

private lemma intervalIntegrable_ofReal {f : ℝ → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun x ↦ (f x : ℂ)) volume a b :=
  ⟨Complex.ofRealCLM.integrable_comp hf.1, Complex.ofRealCLM.integrable_comp hf.2⟩

private lemma intervalIntegrable_log_one_sub_sq :
    IntervalIntegrable (fun x : ℝ ↦ Real.log (1 - x ^ 2)) volume 0 1 := by
  have h1 : IntervalIntegrable (fun x : ℝ ↦ Real.log (1 - x)) volume 0 1 := by
    have hlog : IntervalIntegrable Real.log volume 0 1 := intervalIntegral.intervalIntegrable_log'
    simpa using (hlog.comp_sub_left 1).symm
  have h2 : ContinuousOn (fun x : ℝ ↦ Real.log (1 + x)) (Set.Icc 0 1) :=
    ContinuousOn.log (by fun_prop) fun x hx ↦ by linarith [hx.1]
  refine (h1.add (h2.intervalIntegrable_of_Icc zero_le_one)).congr_ae ?_
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
  have hne : ∀ᵐ x : ℝ ∂(volume : Measure ℝ), x ≠ 1 := by rw [ae_iff]; simp
  filter_upwards [hne] with x hx1 hx
  rw [Set.uIoc_of_le zero_le_one] at hx
  rw [← Real.log_mul (sub_pos.mpr (lt_of_le_of_ne hx.2 hx1)).ne' (by linarith [hx.1])]
  congr 1; ring

/-- When $1 + h^2 g(x)^2 \neq 0$ for all $x \in [0, 1]$, the integrand of $w_1(h)$ is interval
integrable on $[0, 1]$. -/
theorem intervalIntegrable_sexticIntegralW1 {h : ℂ}
    (hh : ∀ x ∈ Set.Icc (0 : ℝ) 1, 1 + h ^ 2 * (cubicProfile x : ℂ) ^ 2 ≠ 0) :
    IntervalIntegrable
      (fun x : ℝ ↦
        (((3 * x ^ 2 - 1) * Real.log x : ℝ) : ℂ) / (1 + h ^ 2 * (cubicProfile x : ℂ) ^ 2))
      volume 0 1 := by
  have hlog : IntervalIntegrable (fun x : ℝ ↦ Real.log x) volume 0 1 :=
    intervalIntegral.intervalIntegrable_log'
  have hnum := intervalIntegrable_ofReal (f := fun x ↦ (3 * x ^ 2 - 1) * Real.log x)
    (by simpa [mul_comm] using hlog.continuousOn_mul (by fun_prop))
  have hden : ContinuousOn (fun x : ℝ ↦ (1 + h ^ 2 * (cubicProfile x : ℂ) ^ 2)⁻¹)
      (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact ContinuousOn.inv₀
      (continuous_const.add (continuous_const.mul
        ((Complex.continuous_ofReal.comp continuous_cubicProfile).pow 2))).continuousOn hh
  simpa [div_eq_mul_inv] using hnum.mul_continuousOn hden

/-- When $1 + h^2 g(x)^2 \neq 0$ for all $x \in [0, 1]$, the integrand of $w_2(h)$ is interval
integrable on $[0, 1]$. -/
theorem intervalIntegrable_sexticIntegralW2 {h : ℂ}
    (hh : ∀ x ∈ Set.Icc (0 : ℝ) 1, 1 + h ^ 2 * (cubicProfile x : ℂ) ^ 2 ≠ 0) :
    IntervalIntegrable
      (fun x : ℝ ↦
        (((1 - 3 * x ^ 2) * Real.log (1 - x ^ 2) : ℝ) : ℂ) /
          (1 + h ^ 2 * (cubicProfile x : ℂ) ^ 2))
      volume 0 1 := by
  have hnum := intervalIntegrable_ofReal (f := fun x ↦ (1 - 3 * x ^ 2) * Real.log (1 - x ^ 2))
    (by simpa [mul_comm] using intervalIntegrable_log_one_sub_sq.continuousOn_mul (by fun_prop))
  have hden : ContinuousOn (fun x : ℝ ↦ (1 + h ^ 2 * (cubicProfile x : ℂ) ^ 2)⁻¹)
      (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact ContinuousOn.inv₀
      (continuous_const.add (continuous_const.mul
        ((Complex.continuous_ofReal.comp continuous_cubicProfile).pow 2))).continuousOn hh
  simpa [div_eq_mul_inv] using hnum.mul_continuousOn hden

/-! ### Nonsingular Domain and Factorization -/

/-- On $[0, 1]$, the cubic profile $g(x) = x(1 - x^2)$ is nonnegative. -/
theorem cubicProfile_nonneg {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ cubicProfile x :=
  mul_nonneg hx.1 (by nlinarith [hx.1, hx.2])

/-- Value of $g(x) = x(1 - x^2)$ at its critical point $x = 1 / \sqrt{3}$:
$g(1 / \sqrt{3}) = \frac{2}{3\sqrt{3}}$. -/
theorem cubicProfile_inv_sqrt_three :
    cubicProfile (1 / Real.sqrt 3) = 2 / (3 * Real.sqrt 3) := by
  rw [cubicProfile_def, div_pow, Real.sq_sqrt (by norm_num)]
  have hne : Real.sqrt 3 ≠ 0 := by positivity
  field_simp [hne]; ring

/-- Sharp upper bound for $g(x) = x(1 - x^2)$ on $[0, 1]$:
$g(x) \le \frac{2}{3\sqrt{3}}$. -/
theorem cubicProfile_le_max {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    cubicProfile x ≤ 2 / (3 * Real.sqrt 3) := by
  rw [cubicProfile_def]
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hdiff : 2 / (3 * Real.sqrt 3) - x * (1 - x ^ 2) =
      (x - 1 / Real.sqrt 3) ^ 2 * (x + 2 / Real.sqrt 3) := by
    field_simp [hs3_pos.ne']
    linear_combination (2 - 3 * Real.sqrt 3 * x) * hs3
  linarith [mul_nonneg (sq_nonneg (x - 1 / Real.sqrt 3)) (by positivity [hx.1] :
    0 ≤ x + 2 / Real.sqrt 3)]

/-- Equality of the two sextic integrals: whenever $1 + h^2 g(x)^2 \neq 0$ for all $x \in [0, 1]$,
$w_1(h) = w_2(h)$. -/
theorem sexticIntegralW1_eq_sexticIntegralW2 {h : ℂ}
    (hh : ∀ x ∈ Set.Icc (0 : ℝ) 1, 1 + h ^ 2 * (cubicProfile x : ℂ) ^ 2 ≠ 0) :
    sexticIntegralW1 h = sexticIntegralW2 h := by
  let ymax : ℝ := 2 / (3 * Real.sqrt 3)
  have hymax_pos : 0 < ymax := by positivity
  have himg : Set.Icc (0 : ℝ) ymax ⊆ cubicProfile '' Set.Icc (0 : ℝ) 1 := by
    refine (isPreconnected_Icc.image _ continuous_cubicProfile.continuousOn).Icc_subset
      ⟨0, ⟨le_rfl, zero_le_one⟩, cubicProfile_zero⟩ ⟨1 / Real.sqrt 3, ⟨by positivity, ?_⟩,
        cubicProfile_inv_sqrt_three⟩
    rw [div_le_one (Real.sqrt_pos.mpr (by norm_num))]
    exact Real.le_sqrt_of_sq_le (by norm_num)
  have hh_y : ∀ s ∈ Set.Icc (0 : ℝ) ymax, 1 + h ^ 2 * (s : ℂ) ^ 2 ≠ 0 := by
    intro s hs; rcases himg hs with ⟨x, hx, rfl⟩; exact hh x hx
  let k : ℝ → ℂ := fun s ↦ (Real.log s : ℂ) / (1 + h ^ 2 * (s : ℂ) ^ 2)
  have hk_int_y : ∀ y ∈ Set.Icc (0 : ℝ) ymax, IntervalIntegrable k volume 0 y := by
    intro y hy
    have hlog : IntervalIntegrable (fun s : ℝ ↦ (Real.log s : ℂ)) volume 0 y :=
      intervalIntegrable_ofReal intervalIntegral.intervalIntegrable_log'
    have hden : ContinuousOn (fun s : ℝ ↦ (1 + h ^ 2 * (s : ℂ) ^ 2)⁻¹) (Set.uIcc 0 y) := by
      rw [Set.uIcc_of_le hy.1]
      exact ContinuousOn.inv₀
        (continuous_const.add (continuous_const.mul (Complex.continuous_ofReal.pow 2))).continuousOn
        fun s hs ↦ hh_y s ⟨hs.1, hs.2.trans hy.2⟩
    simpa [k, div_eq_mul_inv] using hlog.mul_continuousOn hden
  let Fh : ℝ → ℂ := fun y ↦ ∫ s : ℝ in (0 : ℝ)..y, k s
  have hFh_cont : ContinuousOn Fh (Set.Icc (0 : ℝ) ymax) := by
    have hk_icc : IntegrableOn k (Set.uIcc 0 ymax) := by
      rw [Set.uIcc_of_le hymax_pos.le]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le hymax_pos.le eNorm_ne_top).mp
        (hk_int_y ymax ⟨hymax_pos.le, le_rfl⟩)
    simpa [Set.uIcc_of_le hymax_pos.le] using
      intervalIntegral.continuousOn_primitive_interval hk_icc
  have hV_open : IsOpen {s : ℝ | 0 < s ∧ 1 + h ^ 2 * (s : ℂ) ^ 2 ≠ 0} :=
    (isOpen_lt continuous_const continuous_id).inter
      (isOpen_ne.preimage
        (continuous_const.add (continuous_const.mul (Complex.continuous_ofReal.pow 2))))
  have hk_contV : ContinuousOn k {s : ℝ | 0 < s ∧ 1 + h ^ 2 * (s : ℂ) ^ 2 ≠ 0} :=
    ContinuousOn.div
      (Complex.continuous_ofReal.comp_continuousOn
        (ContinuousOn.log continuousOn_id fun s hs ↦ hs.1.ne'))
      (continuous_const.add (continuous_const.mul (Complex.continuous_ofReal.pow 2))).continuousOn
      fun s hs ↦ hs.2
  have hcomp_cont : ContinuousOn (fun x : ℝ ↦ -Fh (cubicProfile x)) (Set.Icc (0 : ℝ) 1) :=
    (hFh_cont.comp continuous_cubicProfile.continuousOn
      fun x hx ↦ ⟨cubicProfile_nonneg hx, cubicProfile_le_max hx⟩).neg
  have hcomp_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ -Fh (cubicProfile x))
        ((((3 * x ^ 2 - 1) * Real.log x : ℝ) : ℂ) / (1 + h ^ 2 * (cubicProfile x : ℂ) ^ 2) -
          (((1 - 3 * x ^ 2) * Real.log (1 - x ^ 2) : ℝ) : ℂ) /
            (1 + h ^ 2 * (cubicProfile x : ℂ) ^ 2)) x := by
    intro x hx
    have hx1 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hxg_pos : 0 < cubicProfile x := mul_pos hx.1 hx1
    have hxg_le : cubicProfile x ≤ ymax := cubicProfile_le_max ⟨hx.1.le, hx.2.le⟩
    have hyV : cubicProfile x ∈ {s : ℝ | 0 < s ∧ 1 + h ^ 2 * (s : ℂ) ^ 2 ≠ 0} :=
      ⟨hxg_pos, hh_y (cubicProfile x) ⟨hxg_pos.le, hxg_le⟩⟩
    have hcont_at : ContinuousAt k (cubicProfile x) :=
      hk_contV.continuousAt (hV_open.mem_nhds hyV)
    have hFh_deriv : HasDerivAt Fh (k (cubicProfile x)) (cubicProfile x) :=
      intervalIntegral.integral_hasDerivAt_right
        (hk_int_y (cubicProfile x) ⟨hxg_pos.le, hxg_le⟩)
        (hk_contV.stronglyMeasurableAtFilter hV_open (cubicProfile x) hyV)
        hcont_at
    have hg_deriv : HasDerivAt cubicProfile (1 - 3 * x ^ 2) x := by
      have hd : HasDerivAt (fun t : ℝ ↦ t - t ^ 3) (1 - 3 * x ^ 2) x :=
        ((hasDerivAt_id' x).sub (hasDerivAt_pow 3 x)).congr_deriv (by ring)
      exact hd.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t ↦ by rw [cubicProfile_def]; ring)
    refine ((hFh_deriv.scomp x hg_deriv).neg).congr_deriv ?_
    dsimp only [k]
    rw [cubicProfile_def, Real.log_mul hx.1.ne' hx1.ne', Complex.real_smul]
    push_cast; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcomp_cont
    hcomp_deriv ((intervalIntegrable_sexticIntegralW1 hh).sub
      (intervalIntegrable_sexticIntegralW2 hh))
  rw [cubicProfile_one, cubicProfile_zero, sub_self,
    intervalIntegral.integral_sub (intervalIntegrable_sexticIntegralW1 hh)
      (intervalIntegrable_sexticIntegralW2 hh)] at hftc
  rw [sexticIntegralW1_def, sexticIntegralW2_def]
  exact sub_eq_zero.mp hftc

/-- The nonsingular domain
$\Omega = \mathbb{C} \setminus \bigl(i[\frac{3\sqrt{3}}{2}, \infty) \cup
-i[\frac{3\sqrt{3}}{2}, \infty)\bigr)$ on which $1 + h^2 g(x)^2$ has no zeros in $[0, 1]$. -/
def nonsingularDomainOmega : Set ℂ :=
  (Set.range (fun t : Set.Ici (3 * Real.sqrt 3 / 2) ↦ Complex.I * ((t : ℝ) : ℂ)) ∪
    Set.range (fun t : Set.Ici (3 * Real.sqrt 3 / 2) ↦ -Complex.I * ((t : ℝ) : ℂ)))ᶜ

/-- Definitional unfolding of `nonsingularDomainOmega`. -/
theorem nonsingularDomainOmega_def :
    nonsingularDomainOmega =
      (Set.range (fun t : Set.Ici (3 * Real.sqrt 3 / 2) ↦ Complex.I * ((t : ℝ) : ℂ)) ∪
        Set.range (fun t : Set.Ici (3 * Real.sqrt 3 / 2) ↦ -Complex.I * ((t : ℝ) : ℂ)))ᶜ := by
  rfl

/-- Coordinate characterization of $\Omega$: $h \in \Omega$ if and only if it is not the case that
$\mathrm{Re}\,h = 0$ and $|\mathrm{Im}\,h| \ge \frac{3\sqrt{3}}{2}$. -/
theorem mem_nonsingularDomainOmega_iff (h : ℂ) :
    h ∈ nonsingularDomainOmega ↔ ¬ (h.re = 0 ∧ 3 * Real.sqrt 3 / 2 ≤ |h.im|) := by
  rw [nonsingularDomainOmega_def, Set.mem_compl_iff, Set.mem_union, Set.mem_range, Set.mem_range]
  refine not_congr ⟨?_, ?_⟩
  · rintro (⟨⟨t, ht⟩, rfl⟩ | ⟨⟨t, ht⟩, rfl⟩) <;>
      simp [le_trans ht (le_abs_self (t : ℝ))]
  · rintro ⟨hre, him⟩
    rcases le_total 0 h.im with hnonneg | hnonpos
    · exact Or.inl ⟨⟨h.im, by rwa [abs_of_nonneg hnonneg] at him⟩,
        Complex.ext (by simp [hre]) (by simp)⟩
    · exact Or.inr ⟨⟨-h.im, by rwa [abs_of_nonpos hnonpos] at him⟩,
        Complex.ext (by simp [hre]) (by simp)⟩

/-- Analytic characterization of $\Omega$: $h \in \Omega$ if and only if
$1 + h^2 g(x)^2 \neq 0$ for all $x \in [0, 1]$. -/
theorem mem_nonsingularDomainOmega_iff_forall_ne_zero (h : ℂ) :
    h ∈ nonsingularDomainOmega ↔
      ∀ x ∈ Set.Icc (0 : ℝ) 1, 1 + h ^ 2 * (cubicProfile x : ℂ) ^ 2 ≠ 0 := by
  rw [mem_nonsingularDomainOmega_iff]
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  constructor
  · intro hmem x hx hzero
    apply hmem
    have hgx_max : cubicProfile x ≤ 2 / (3 * Real.sqrt 3) := cubicProfile_le_max hx
    have hgx_pos : 0 < cubicProfile x := lt_of_le_of_ne (cubicProfile_nonneg hx) fun hg0 ↦ by
      rw [← hg0] at hzero; norm_num at hzero
    have hsq : h ^ 2 * (cubicProfile x : ℂ) ^ 2 = -1 := by linear_combination hzero
    have him0 : (2 * h.re * h.im) * cubicProfile x ^ 2 = 0 := by
      have := congrArg Complex.im hsq
      simp only [sq, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.neg_im, Complex.one_im] at this
      linarith
    have hre_neg : (h.re ^ 2 - h.im ^ 2) * cubicProfile x ^ 2 = -1 := by
      have := congrArg Complex.re hsq
      simp only [sq, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.neg_re, Complex.one_re] at this
      linarith
    have hre0 : h.re = 0 := by
      rcases mul_eq_zero.mp him0 with hreim | hgx2
      · rcases mul_eq_zero.mp hreim with h2re | him_z
        · linarith
        · exfalso; rw [him_z] at hre_neg; nlinarith [sq_nonneg (h.re * cubicProfile x)]
      · exfalso; nlinarith [hgx_pos]
    refine ⟨hre0, ?_⟩
    rw [hre0] at hre_neg
    have habs_eq : |h.im| * cubicProfile x = 1 := by
      have hsq1 : (|h.im| * cubicProfile x) ^ 2 = 1 := by rw [mul_pow, sq_abs]; nlinarith
      rcases sq_eq_one_iff.mp hsq1 with h1 | h1
      · exact h1
      · exfalso; nlinarith [abs_nonneg h.im, hgx_pos]
    rw [show (3 * Real.sqrt 3 / 2 : ℝ) = 1 / (2 / (3 * Real.sqrt 3)) by field_simp [hs3_pos.ne'],
      div_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg h.im]
  · rintro hforall ⟨hre, him⟩
    have him_pos : 0 < |h.im| := lt_of_lt_of_le (by positivity) him
    let y : ℝ := 1 / |h.im|
    have hy_mem : y ∈ Set.Icc (0 : ℝ) (2 / (3 * Real.sqrt 3)) := ⟨by positivity, by
      rw [show (2 / (3 * Real.sqrt 3) : ℝ) = 1 / (3 * Real.sqrt 3 / 2) by field_simp [hs3_pos.ne']]
      exact one_div_le_one_div_of_le (by positivity) him⟩
    have himg : Set.Icc (0 : ℝ) (2 / (3 * Real.sqrt 3)) ⊆ cubicProfile '' Set.Icc (0 : ℝ) 1 := by
      refine (isPreconnected_Icc.image _ continuous_cubicProfile.continuousOn).Icc_subset
        ⟨0, ⟨le_rfl, zero_le_one⟩, cubicProfile_zero⟩ ⟨1 / Real.sqrt 3, ⟨by positivity, ?_⟩,
          cubicProfile_inv_sqrt_three⟩
      rw [div_le_one hs3_pos]; exact Real.le_sqrt_of_sq_le (by norm_num)
    rcases himg hy_mem with ⟨x, hx, hgx⟩
    apply hforall x hx
    rw [show h = Complex.I * (h.im : ℂ) from Complex.ext (by simp [hre]) (by simp), hgx]
    have hy_sq : (h.im : ℂ) ^ 2 * (y : ℂ) ^ 2 = 1 := by
      exact_mod_cast (show h.im ^ 2 * y ^ 2 = 1 by dsimp [y]; rw [← sq_abs h.im]; field_simp)
    calc 1 + (Complex.I * (h.im : ℂ)) ^ 2 * (y : ℂ) ^ 2
        = 1 + Complex.I ^ 2 * ((h.im : ℂ) ^ 2 * (y : ℂ) ^ 2) := by ring
      _ = 0 := by rw [Complex.I_sq, hy_sq]; ring

/-- For a real parameter $u$ with $u(1 - u^2) \neq 0$, the substitution
$h = i / (u(1 - u^2))$ lies in $\Omega$ if and only if $|u(1 - u^2)| > \frac{2}{3\sqrt{3}}$. -/
theorem div_cubicProfile_mem_nonsingularDomainOmega_iff {u : ℝ} (hu : u * (1 - u ^ 2) ≠ 0) :
    Complex.I / ((u * (1 - u ^ 2) : ℝ) : ℂ) ∈ nonsingularDomainOmega ↔
      2 / (3 * Real.sqrt 3) < |u * (1 - u ^ 2)| := by
  rw [mem_nonsingularDomainOmega_iff]
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hdiv : Complex.I / ((u * (1 - u ^ 2) : ℝ) : ℂ) =
      Complex.I * (((u * (1 - u ^ 2))⁻¹ : ℝ) : ℂ) := by push_cast; rw [div_eq_mul_inv]
  rw [hdiv]
  simp only [Complex.mul_re, Complex.I_re, Complex.ofReal_re, zero_mul, Complex.I_im,
    Complex.ofReal_im, mul_zero, sub_self, Complex.mul_im, one_mul, zero_add, true_and, not_le,
    abs_inv]
  rw [inv_lt_comm₀ (abs_pos.mpr hu) (by positivity)]
  field_simp [hs3_pos.ne']

/-- At any real root $u$ of the $\mathbb{Q}(\sqrt{33})$ ladder quartic $3u^4 - 15u^2 + 16 = 0$,
$|u(1 - u^2)| > \frac{2}{3\sqrt{3}}$, so the corresponding sextic integrals are nonsingular. -/
theorem max_cubicProfile_lt_abs_of_quartic {u : ℝ} (hu : 3 * u ^ 4 - 15 * u ^ 2 + 16 = 0) :
    2 / (3 * Real.sqrt 3) < |u * (1 - u ^ 2)| := by
  have hv_disc : (6 * u ^ 2 - 15) ^ 2 = 33 := by linear_combination 12 * hu
  have hv_lb : 109 / 72 < u ^ 2 := by nlinarith [hv_disc]
  have hpoly : 4 < 27 * (u ^ 2 * (1 - u ^ 2) ^ 2) := by
    have : 27 * (u ^ 2 * (1 - u ^ 2) ^ 2) - 4 =
        (9 * u ^ 2 + 27) * (3 * u ^ 4 - 15 * u ^ 2 + 16) + (288 * u ^ 2 - 436) := by ring
    rw [hu, mul_zero, zero_add] at this
    linarith [this, hv_lb]
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq_lt : (2 / (3 * Real.sqrt 3)) ^ 2 < |u * (1 - u ^ 2)| ^ 2 := by
    rw [sq_abs, mul_pow, show (2 / (3 * Real.sqrt 3)) ^ 2 = 4 / 27 by
      field_simp [hs3_pos.ne']; rw [Real.sq_sqrt (by norm_num)]; ring]
    linarith
  nlinarith [abs_nonneg (u * (1 - u ^ 2)), hs3_pos]

/-- At the imaginary Clausen parameters $u = ik$ ($k \in \mathbb{R}$, $k \neq 0$),
$i / (u(1 - u^2)) = \frac{1}{k(1 + k^2)}$ is real and automatically belongs to $\Omega$. -/
theorem clausen_param_eq_and_mem_nonsingularDomainOmega {k : ℝ} (hk : k ≠ 0) :
    Complex.I / ((Complex.I * (k : ℂ)) * (1 - (Complex.I * (k : ℂ)) ^ 2)) =
        ((1 / (k * (1 + k ^ 2)) : ℝ) : ℂ) ∧
      ((1 / (k * (1 + k ^ 2)) : ℝ) : ℂ) ∈ nonsingularDomainOmega := by
  refine ⟨?_, ?_⟩
  · have hden : (Complex.I * (k : ℂ)) * (1 - (Complex.I * (k : ℂ)) ^ 2) =
        Complex.I * ((k : ℂ) * (1 + (k : ℂ) ^ 2)) := by rw [mul_pow, Complex.I_sq]; ring
    have hk_ne : (k : ℂ) * (1 + (k : ℂ) ^ 2) ≠ 0 := by
      exact_mod_cast mul_ne_zero hk (by positivity : 1 + k ^ 2 ≠ 0)
    rw [hden, div_eq_iff (mul_ne_zero Complex.I_ne_zero hk_ne)]
    rw [show (((1 / (k * (1 + k ^ 2)) : ℝ) : ℂ)) = 1 / ((k : ℂ) * (1 + (k : ℂ) ^ 2)) by
      push_cast; rfl]
    rw [mul_comm, ← div_eq_mul_one_div, mul_div_cancel_right₀ _ hk_ne]
  · rw [mem_nonsingularDomainOmega_iff]
    rintro ⟨-, hle⟩
    simp only [Complex.ofReal_im, abs_zero] at hle
    linarith [show (0 : ℝ) < 3 * Real.sqrt 3 / 2 by positivity]

/-- Sextic difference factorization over any commutative ring:
$u^2(1 - u^2)^2 - x^2(1 - x^2)^2 = (u^2 + ux + x^2 - 1)(u^2 - ux + x^2 - 1)(u^2 - x^2)$. -/
theorem sextic_diff_factorization {R : Type*} [CommRing R] (u x : R) :
    u ^ 2 * (1 - u ^ 2) ^ 2 - x ^ 2 * (1 - x ^ 2) ^ 2 =
      (u ^ 2 + u * x + x ^ 2 - 1) * (u ^ 2 - u * x + x ^ 2 - 1) * (u ^ 2 - x ^ 2) := by
  ring

/-- Whenever $\mathrm{Im}\,u \neq 0$, the complex parameter $h = i / (u(1 - u^2))$ belongs to
$\Omega$, so the sextic integrand has no poles on $[0, 1]$. -/
theorem div_cubicProfile_mem_nonsingularDomainOmega_of_im_ne_zero {u : ℂ}
    (hu : u.im ≠ 0) :
    Complex.I / (u * (1 - u ^ 2)) ∈ nonsingularDomainOmega := by
  rw [mem_nonsingularDomainOmega_iff_forall_ne_zero]
  intro x hx hzero
  have hu0 : u ≠ 0 := fun h ↦ hu (by simp [h])
  have h1u2 : 1 - u ^ 2 ≠ 0 := by
    intro h
    rcases sq_eq_one_iff.mp (sub_eq_zero.mp h).symm with rfl | rfl <;> simp at hu
  have hq0 : u * (1 - u ^ 2) ≠ 0 := mul_ne_zero hu0 h1u2
  have hdiff0 : u ^ 2 * (1 - u ^ 2) ^ 2 - (x : ℂ) ^ 2 * (1 - (x : ℂ) ^ 2) ^ 2 = 0 := by
    have h1 : 1 + (Complex.I / (u * (1 - u ^ 2))) ^ 2 * (cubicProfile x : ℂ) ^ 2 =
        (u ^ 2 * (1 - u ^ 2) ^ 2 - (x : ℂ) ^ 2 * (1 - (x : ℂ) ^ 2) ^ 2) /
          (u * (1 - u ^ 2)) ^ 2 := by
      rw [cubicProfile_def]; push_cast; field_simp [hq0]; rw [Complex.I_sq]; ring
    rw [h1, div_eq_zero_iff] at hzero
    exact hzero.resolve_right (pow_ne_zero 2 hq0)
  rw [sextic_diff_factorization] at hdiff0
  rcases mul_eq_zero.mp hdiff0 with hquad | hlin
  · have hquad_false : ∀ s : ℝ, (s = 1 ∨ s = -1) →
        u ^ 2 + (s : ℂ) * u * (x : ℂ) + (x : ℂ) ^ 2 - 1 ≠ 0 := by
      intro s hs hq
      have him := congrArg Complex.im hq
      have hre := congrArg Complex.re hq
      simp only [Complex.sub_im, Complex.add_im, sq, Complex.mul_im, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.one_im, Complex.zero_im] at him
      simp only [Complex.sub_re, Complex.add_re, sq, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.zero_re] at hre
      have hsx : s * x = -2 * u.re := by
        have : u.im * (s * x + 2 * u.re) = 0 := by linear_combination him
        rcases mul_eq_zero.mp this with him_z | hlin_z
        · exact absurd him_z hu
        · linarith
      have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
      have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
      have h4re : 4 * u.re ^ 2 ≤ 1 := by
        calc 4 * u.re ^ 2 = (s * x) ^ 2 := by rw [hsx]; ring
          _ = s ^ 2 * x ^ 2 := by ring
          _ ≤ 1 := by rw [hs2]; linarith
      have h3re : 3 * u.re ^ 2 - u.im ^ 2 - 1 = 0 := by
        have hx2_eq : x * x = 4 * u.re ^ 2 := by
          calc x * x = s ^ 2 * x ^ 2 := by rw [hs2]; ring
            _ = (s * x) ^ 2 := by ring
            _ = 4 * u.re ^ 2 := by rw [hsx]; ring
        linear_combination hre - u.re * hsx - hx2_eq
      nlinarith [sq_pos_of_ne_zero hu]
    rcases mul_eq_zero.mp hquad with hq1 | hq2
    · exact hquad_false 1 (Or.inl rfl) (by simpa using hq1)
    · exact hquad_false (-1) (Or.inr rfl) (by simpa [sub_eq_add_neg] using hq2)
  · have hux : (u - (x : ℂ)) * (u + (x : ℂ)) = 0 := by linear_combination hlin
    rcases mul_eq_zero.mp hux with h1 | h2
    · exact hu (by simpa using congrArg Complex.im h1)
    · exact hu (by simpa using congrArg Complex.im h2)

/-! ### Complex Landen Transformation and Four-Term Relation -/

/-- Any subset of $\mathbb{C}$ that is star-convex over $\mathbb{R}$ around one of its points is
preconnected. -/
theorem isPreconnected_of_starConvex {x : ℂ} {s : Set ℂ} (hx : x ∈ s)
    (hs : StarConvex ℝ x s) : IsPreconnected s := by
  have hpath : IsPathConnected s :=
    ⟨x, hx, fun y hy ↦ ⟨⟨⟨fun t ↦ (1 - (t : ℝ)) • x + (t : ℝ) • y, by fun_prop⟩,
      by simp, by simp⟩, fun t ↦ hs hy (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel 1 _)⟩⟩
  exact hpath.isConnected.isPreconnected

private lemma inv_mem_slitPlane {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    z⁻¹ ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff] at hz ⊢
  rw [Complex.inv_re, Complex.inv_im]
  rcases hz with hre | him
  · exact Or.inl (div_pos hre (Complex.normSq_pos.mpr (Complex.slitPlane_ne_zero (Or.inl hre))))
  · exact Or.inr (div_ne_zero (neg_ne_zero.mpr him)
      (Complex.normSq_pos.mpr (Complex.slitPlane_ne_zero (Or.inr him))).ne')

/-- For $1 - z \in \mathbb{C} \setminus (-\infty, 0]$ and $t \in [0, 1]$, the rescaled complement
$1 - t z$ remains in $\mathbb{C} \setminus (-\infty, 0]$. -/
theorem one_sub_mul_mem_slitPlane {z : ℂ} (hz : 1 - z ∈ Complex.slitPlane)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1 - (t : ℂ) * z ∈ Complex.slitPlane := by
  have h := StarConvex.add_smul_mem starConvex_one_slitPlane
    (show 1 + (-z) ∈ Complex.slitPlane by simpa [sub_eq_add_neg] using hz) ht0 ht1
  simpa [sub_eq_add_neg, Complex.real_smul] using h

/-- Complex Landen transformation for the principal dilogarithm on
$1 - w \in \mathbb{C} \setminus (-\infty, 0]$:
$\mathrm{Li}_2(w) + \mathrm{Li}_2\bigl(\frac{w}{w - 1}\bigr) = -\frac{1}{2}\log^2(1 - w)$. -/
theorem polylog_two_add_polylog_two_div_sub_one {w : ℂ}
    (hw : 1 - w ∈ Complex.slitPlane) :
    polylog 2 w + polylog 2 (w / (w - 1)) =
      -(1 / 2 : ℂ) * (Complex.log (1 - w)) ^ 2 := by
  let S : Set ℂ := {z : ℂ | 1 - z ∈ Complex.slitPlane}
  let g : ℂ → ℂ := fun z ↦
    polylog 2 z + polylog 2 (z / (z - 1)) + (1 / 2 : ℂ) * (Complex.log (1 - z)) ^ 2
  have hS_open : IsOpen S :=
    Complex.isOpen_slitPlane.preimage (continuous_const.sub continuous_id)
  have hS_conn : IsPreconnected S := by
    have heq : S = (fun z : ℂ ↦ 1 - z) '' Complex.slitPlane := by
      ext z; simp only [S, Set.mem_ofPred_eq, Set.mem_image]
      exact ⟨fun hz ↦ ⟨1 - z, hz, sub_sub_cancel 1 z⟩, by rintro ⟨x, hx, rfl⟩; simpa using hx⟩
    rw [heq]
    exact (isPreconnected_of_starConvex (by simp [Complex.mem_slitPlane_iff])
      starConvex_one_slitPlane).image _ (continuous_const.sub continuous_id).continuousOn
  have hg_deriv : ∀ z ∈ S, HasDerivAt g 0 z := by
    intro z hz
    have h1z_ne : 1 - z ≠ 0 := Complex.slitPlane_ne_zero hz
    have hz1_ne : z - 1 ≠ 0 := fun h ↦ h1z_ne (by linear_combination -h)
    have hinv_slit : 1 - z / (z - 1) ∈ Complex.slitPlane := by
      rw [show 1 - z / (z - 1) = (1 - z)⁻¹ by field_simp [h1z_ne, hz1_ne]; ring]
      exact inv_mem_slitPlane hz
    by_cases hz0 : z = 0
    · subst hz0
      have hfrac : HasDerivAt (fun u : ℂ ↦ u / (u - 1)) (-1) 0 :=
        ((hasDerivAt_id' (0 : ℂ)).div
          ((hasDerivAt_id' (0 : ℂ)).sub_const 1) (by norm_num)).congr_deriv (by norm_num)
      have hd2 := (show HasDerivAt (polylog 2) 1 ((0 : ℂ) / (0 - 1)) by
        simpa using hasDerivAt_polylog_two_zero).comp (0 : ℂ) hfrac
      have hlog : HasDerivAt (fun u : ℂ ↦ Complex.log (1 - u)) (-1) 0 :=
        (((hasDerivAt_id' (0 : ℂ)).const_sub 1).clog hz).congr_deriv (by norm_num)
      refine ((hasDerivAt_polylog_two_zero.add hd2).add
        ((hlog.pow 2).const_mul (1 / 2 : ℂ))).congr_deriv ?_
      simp [Complex.log_one]
    · have hd1 := hasDerivAt_polylog_two hz hz0
      have hfrac : HasDerivAt (fun u : ℂ ↦ u / (u - 1)) (-1 / (z - 1) ^ 2) z :=
        ((hasDerivAt_id' z).div ((hasDerivAt_id' z).sub_const 1) hz1_ne).congr_deriv
          (by field_simp [hz1_ne]; ring)
      have hd2 := (hasDerivAt_polylog_two hinv_slit (div_ne_zero hz0 hz1_ne)).comp z hfrac
      have hlog : HasDerivAt (fun u : ℂ ↦ Complex.log (1 - u)) (-1 / (1 - z)) z :=
        ((hasDerivAt_id' z).const_sub 1).clog hz
      refine ((hd1.add hd2).add ((hlog.pow 2).const_mul (1 / 2 : ℂ))).congr_deriv ?_
      rw [show 1 - z / (z - 1) = (1 - z)⁻¹ by field_simp [h1z_ne, hz1_ne]; ring,
        Complex.log_inv _ (Complex.slitPlane_arg_ne_pi hz)]
      field_simp [hz0, h1z_ne, hz1_ne]; ring
  have hconst : g w = g 0 :=
    hS_open.is_const_of_deriv_eq_zero hS_conn
      (fun z hz ↦ (hg_deriv z hz).differentiableAt.differentiableWithinAt)
      (fun z hz ↦ (hg_deriv z hz).deriv) hw (by simp [S, Complex.mem_slitPlane_iff])
  rw [show g 0 = 0 by simp [g, polylog_zero, Complex.log_one]] at hconst
  dsimp only [g] at hconst
  linear_combination hconst

private lemma starConvex_doublySlitPlane :
    StarConvex ℝ ((1 / 2 : ℝ) : ℂ)
      {z : ℂ | z ∈ Complex.slitPlane ∧ 1 - z ∈ Complex.slitPlane} := by
  intro z hz a b ha hb hab
  have him : (a • ((1 / 2 : ℝ) : ℂ) + b • z).im = b * z.im := by simp [Complex.real_smul]
  have hre : (a • ((1 / 2 : ℝ) : ℂ) + b • z).re = a * (1 / 2 : ℝ) + b * z.re := by
    simp [Complex.real_smul]
  by_cases hbz : b * z.im = 0
  · rcases mul_eq_zero.mp hbz with rfl | hzim
    · have ha1 : a = 1 := by linarith
      subst ha1
      simp only [one_smul, zero_smul, add_zero, Set.mem_ofPred_eq, Complex.mem_slitPlane_iff]
      exact ⟨Or.inl (by norm_num), Or.inl (by norm_num)⟩
    · have hz_re0 : 0 < z.re :=
        (Complex.mem_slitPlane_iff.mp hz.1).resolve_right (not_not.mpr hzim)
      have hz_re1 : z.re < 1 := by
        have h := (Complex.mem_slitPlane_iff.mp hz.2).resolve_right (by simp [hzim])
        simp only [Complex.sub_re, Complex.one_re] at h; linarith
      exact ⟨Or.inl (by rw [hre]; nlinarith),
        Or.inl (by simp only [Complex.sub_re, Complex.one_re, hre]; nlinarith)⟩
  · exact ⟨Or.inr (by rwa [him]),
      Or.inr (by simp only [Complex.sub_im, Complex.one_im, zero_sub, neg_ne_zero]; rwa [him])⟩

private lemma four_term_slit_aux {x : ℂ} (hx : x ∈ Complex.slitPlane)
    (h1x : 1 - x ∈ Complex.slitPlane) :
    1 + x ∈ Complex.slitPlane ∧
      2 * x / (1 + x) ∈ Complex.slitPlane ∧
      2 / (1 + x) ∈ Complex.slitPlane ∧
      (1 + x) / (1 - x) ∈ Complex.slitPlane := by
  by_cases hxim : x.im = 0
  · have hx_re0 : 0 < x.re :=
      (Complex.mem_slitPlane_iff.mp hx).resolve_right (not_not.mpr hxim)
    have hx_re1 : x.re < 1 := by
      have h := (Complex.mem_slitPlane_iff.mp h1x).resolve_right (by simp [hxim])
      simp only [Complex.sub_re, Complex.one_re] at h; linarith
    rw [show x = (x.re : ℂ) from Complex.ext rfl (by simp [hxim])]
    refine ⟨Or.inl (by simp; linarith),
      Or.inl (by rw [show (2 : ℂ) * (x.re : ℂ) / (1 + (x.re : ℂ)) =
        ((2 * x.re / (1 + x.re) : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]; positivity),
      Or.inl (by rw [show (2 : ℂ) / (1 + (x.re : ℂ)) =
        ((2 / (1 + x.re) : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]; positivity),
      Or.inl (by rw [show (1 + (x.re : ℂ)) / (1 - (x.re : ℂ)) =
        (((1 + x.re) / (1 - x.re) : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
                 exact div_pos (by linarith) (by linarith))⟩
  · have h1px : 1 + x ∈ Complex.slitPlane := Or.inr (by simp [hxim])
    have hns1px : 0 < Complex.normSq (1 + x) :=
      Complex.normSq_pos.mpr (Complex.slitPlane_ne_zero h1px)
    have hns1mx : 0 < Complex.normSq (1 - x) :=
      Complex.normSq_pos.mpr (Complex.slitPlane_ne_zero h1x)
    refine ⟨h1px, Or.inr ?_, Or.inr ?_, Or.inr ?_⟩
    · rw [Complex.div_im, ← sub_div,
        show (2 * x).im * (1 + x).re - (2 * x).re * (1 + x).im = 2 * x.im by simp; ring]
      exact div_ne_zero (mul_ne_zero two_ne_zero hxim) hns1px.ne'
    · rw [Complex.div_im, ← sub_div,
        show (2 : ℂ).im * (1 + x).re - (2 : ℂ).re * (1 + x).im = -2 * x.im by simp]
      exact div_ne_zero (mul_ne_zero (by norm_num) hxim) hns1px.ne'
    · rw [Complex.div_im, ← sub_div,
        show (1 + x).im * (1 - x).re - (1 + x).re * (1 - x).im = 2 * x.im by simp; ring]
      exact div_ne_zero (mul_ne_zero two_ne_zero hxim) hns1mx.ne'

private lemma doublySlit_log_identities {w : ℂ} (hw1 : w ∈ Complex.slitPlane)
    (hw2 : 1 - w ∈ Complex.slitPlane) :
    Complex.log ((1 + w) / (1 - w)) = Complex.log (1 + w) - Complex.log (1 - w) ∧
      Complex.log (2 * w / (1 + w)) = Complex.log w + Complex.log (2 / (1 + w)) := by
  let D : Set ℂ := {z : ℂ | z ∈ Complex.slitPlane ∧ 1 - z ∈ Complex.slitPlane}
  have hD_open : IsOpen D := Complex.isOpen_slitPlane.inter
    (Complex.isOpen_slitPlane.preimage (continuous_const.sub continuous_id))
  have hhalf_mem : ((1 / 2 : ℝ) : ℂ) ∈ D := ⟨Or.inl (by norm_num), Or.inl (by norm_num)⟩
  have hD_conn : IsPreconnected D :=
    isPreconnected_of_starConvex hhalf_mem starConvex_doublySlitPlane
  have hconst_D : ∀ f : ℂ → ℂ, (∀ z ∈ D, HasDerivAt f 0 z) → f ((1 / 2 : ℝ) : ℂ) = 0 →
      ∀ z ∈ D, f z = 0 := by
    intro f hdf hf0 z hz
    rw [hD_open.is_const_of_deriv_eq_zero hD_conn
      (fun u hu ↦ (hdf u hu).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ (hdf u hu).deriv) hz hhalf_mem, hf0]
  refine ⟨sub_eq_zero.mp (hconst_D (fun z ↦
      Complex.log ((1 + z) / (1 - z)) - (Complex.log (1 + z) - Complex.log (1 - z))) ?_ ?_ w
      ⟨hw1, hw2⟩),
    sub_eq_zero.mp (hconst_D (fun z ↦
      Complex.log (2 * z / (1 + z)) - (Complex.log z + Complex.log (2 / (1 + z)))) ?_ ?_ w
      ⟨hw1, hw2⟩)⟩
  · intro z hz
    obtain ⟨h1pz, _, _, hquo⟩ := four_term_slit_aux hz.1 hz.2
    have h1pz0 : 1 + z ≠ 0 := Complex.slitPlane_ne_zero h1pz
    have h1mz0 : 1 - z ≠ 0 := Complex.slitPlane_ne_zero hz.2
    have hd_quo : HasDerivAt (fun u : ℂ ↦ (1 + u) / (1 - u)) (2 / (1 - z) ^ 2) z :=
      (((hasDerivAt_id' z).const_add 1).div
        ((hasDerivAt_id' z).const_sub 1) h1mz0).congr_deriv (by field_simp [h1mz0]; ring)
    refine ((hd_quo.clog hquo).sub ((((hasDerivAt_id' z).const_add 1).clog h1pz).sub
      (((hasDerivAt_id' z).const_sub 1).clog hz.2))).congr_deriv ?_
    field_simp [h1pz0, h1mz0]; ring
  · have hlog3 : Real.log 3 = Real.log (3 / 2) - Real.log (1 / 2) := by
      rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
    rw [show (1 + ((1 / 2 : ℝ) : ℂ)) / (1 - ((1 / 2 : ℝ) : ℂ)) = ((3 : ℝ) : ℂ) by
        push_cast; norm_num,
      show 1 + ((1 / 2 : ℝ) : ℂ) = ((3 / 2 : ℝ) : ℂ) by push_cast; norm_num,
      show 1 - ((1 / 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; norm_num,
      ← Complex.ofReal_log (by norm_num), ← Complex.ofReal_log (by norm_num),
      ← Complex.ofReal_log (by norm_num), hlog3]
    push_cast; ring
  · intro z hz
    obtain ⟨h1pz, h2z, h2_div, _⟩ := four_term_slit_aux hz.1 hz.2
    have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz.1
    have h1pz0 : 1 + z ≠ 0 := Complex.slitPlane_ne_zero h1pz
    have hd_a : HasDerivAt (fun u : ℂ ↦ 2 * u / (1 + u)) (2 / (1 + z) ^ 2) z :=
      (((hasDerivAt_id' z).const_mul 2).div
        ((hasDerivAt_id' z).const_add 1) h1pz0).congr_deriv (by field_simp [h1pz0]; ring)
    have hd_b : HasDerivAt (fun u : ℂ ↦ 2 / (1 + u)) (-2 / (1 + z) ^ 2) z :=
      ((hasDerivAt_const z (2 : ℂ)).div
        ((hasDerivAt_id' z).const_add 1) h1pz0).congr_deriv (by field_simp [h1pz0]; ring)
    refine ((hd_a.clog h2z).sub ((Complex.hasDerivAt_log hz.1).add
      (hd_b.clog h2_div))).congr_deriv ?_
    field_simp [hz0, h1pz0]; ring
  · have hlog23 : Real.log (2 / 3) = Real.log (1 / 2) + Real.log (4 / 3) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    rw [show (2 : ℂ) * ((1 / 2 : ℝ) : ℂ) / (1 + ((1 / 2 : ℝ) : ℂ)) = ((2 / 3 : ℝ) : ℂ) by
        push_cast; norm_num,
      show (2 : ℂ) / (1 + ((1 / 2 : ℝ) : ℂ)) = ((4 / 3 : ℝ) : ℂ) by push_cast; norm_num,
      ← Complex.ofReal_log (by norm_num), ← Complex.ofReal_log (by norm_num),
      ← Complex.ofReal_log (by norm_num), hlog23]
    push_cast; ring

/-- Complex four-term relation for the principal dilogarithm on the doubly slit plane
$\{x \in \mathbb{C} : x \in \mathbb{C} \setminus (-\infty, 0] \text{ and }
1 - x \in \mathbb{C} \setminus (-\infty, 0]\}$:
$\mathrm{Li}_2(x) - \mathrm{Li}_2(-x) + \mathrm{Li}_2\bigl(\frac{1 - x}{1 + x}\bigr) -
\mathrm{Li}_2\bigl(\frac{x - 1}{1 + x}\bigr) = \frac{\pi^2}{4} +
\log x\,\log\bigl(\frac{1 + x}{1 - x}\bigr)$. -/
theorem polylog_two_four_term {x : ℂ} (hx : x ∈ Complex.slitPlane)
    (h1x : 1 - x ∈ Complex.slitPlane) :
    polylog 2 x - polylog 2 (-x) + polylog 2 ((1 - x) / (1 + x)) -
        polylog 2 ((x - 1) / (1 + x)) =
      (Real.pi ^ 2 / 4 : ℂ) + Complex.log x * Complex.log ((1 + x) / (1 - x)) := by
  let D : Set ℂ := {w : ℂ | w ∈ Complex.slitPlane ∧ 1 - w ∈ Complex.slitPlane}
  have hD_open : IsOpen D := Complex.isOpen_slitPlane.inter
    (Complex.isOpen_slitPlane.preimage (continuous_const.sub continuous_id))
  have hhalf_mem : ((1 / 2 : ℝ) : ℂ) ∈ D := ⟨Or.inl (by norm_num), Or.inl (by norm_num)⟩
  have hD_conn : IsPreconnected D :=
    isPreconnected_of_starConvex hhalf_mem starConvex_doublySlitPlane
  let g : ℂ → ℂ := fun w ↦
    polylog 2 w - polylog 2 (-w) + polylog 2 ((1 - w) / (1 + w)) -
      polylog 2 ((w - 1) / (1 + w)) - Complex.log w * Complex.log ((1 + w) / (1 - w))
  have hg_deriv : ∀ w ∈ D, HasDerivAt g 0 w := by
    intro w hw
    obtain ⟨h1pw, h2w, h2_div, hquo⟩ := four_term_slit_aux hw.1 hw.2
    obtain ⟨hlog_div, hlog_mul⟩ := doublySlit_log_identities hw.1 hw.2
    have hw0 : w ≠ 0 := Complex.slitPlane_ne_zero hw.1
    have h1mw0 : 1 - w ≠ 0 := Complex.slitPlane_ne_zero hw.2
    have hwm10 : w - 1 ≠ 0 := fun h ↦ h1mw0 (by linear_combination -h)
    have h1pw0 : 1 + w ≠ 0 := Complex.slitPlane_ne_zero h1pw
    have hd1 := hasDerivAt_polylog_two hw.2 hw0
    have hd2 := (hasDerivAt_polylog_two (by simpa [sub_neg_eq_add] using h1pw)
      (neg_ne_zero.mpr hw0)).comp w (hasDerivAt_id' w).neg
    have hq1_slit : 1 - (1 - w) / (1 + w) ∈ Complex.slitPlane := by
      rwa [show 1 - (1 - w) / (1 + w) = 2 * w / (1 + w) by field_simp [h1pw0]; ring]
    have hq2_slit : 1 - (w - 1) / (1 + w) ∈ Complex.slitPlane := by
      rwa [show 1 - (w - 1) / (1 + w) = 2 / (1 + w) by field_simp [h1pw0]; ring]
    have hd_q1 : HasDerivAt (fun z : ℂ ↦ (1 - z) / (1 + z)) (-2 / (1 + w) ^ 2) w :=
      (((hasDerivAt_id' w).const_sub 1).div
        ((hasDerivAt_id' w).const_add 1) h1pw0).congr_deriv (by field_simp [h1pw0]; ring)
    have hd_q2 : HasDerivAt (fun z : ℂ ↦ (z - 1) / (1 + z)) (2 / (1 + w) ^ 2) w :=
      (((hasDerivAt_id' w).sub_const 1).div
        ((hasDerivAt_id' w).const_add 1) h1pw0).congr_deriv (by field_simp [h1pw0]; ring)
    have hd3 := (hasDerivAt_polylog_two hq1_slit (div_ne_zero h1mw0 h1pw0)).comp w hd_q1
    have hd4 := (hasDerivAt_polylog_two hq2_slit (div_ne_zero hwm10 h1pw0)).comp w hd_q2
    have hd_quo : HasDerivAt (fun z : ℂ ↦ (1 + z) / (1 - z)) (2 / (1 - w) ^ 2) w :=
      (((hasDerivAt_id' w).const_add 1).div
        ((hasDerivAt_id' w).const_sub 1) h1mw0).congr_deriv (by field_simp [h1mw0]; ring)
    have hd5 := (Complex.hasDerivAt_log hw.1).mul (hd_quo.clog hquo)
    refine ((((hd1.sub hd2).add hd3).sub hd4).sub hd5).congr_deriv ?_
    rw [show 1 - -w = 1 + w by ring,
      show 1 - (1 - w) / (1 + w) = 2 * w / (1 + w) by field_simp [h1pw0]; ring,
      show 1 - (w - 1) / (1 + w) = 2 / (1 + w) by field_simp [h1pw0]; ring,
      hlog_mul, hlog_div]
    field_simp [hw0, h1mw0, hwm10, h1pw0]; ring
  have hg_const : ∀ w ∈ D, g w = g x := fun w hw ↦
    hD_open.is_const_of_deriv_eq_zero hD_conn
      (fun z hz ↦ (hg_deriv z hz).differentiableAt.differentiableWithinAt)
      (fun z hz ↦ (hg_deriv z hz).deriv) hw ⟨hx, h1x⟩
  have hlim_const : Tendsto (fun t : ℝ ↦ g (t : ℂ)) (𝓝[>] 0) (𝓝 (g x)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    refine (hg_const (t : ℂ) ⟨Or.inl (by simpa using ht.1), Or.inl ?_⟩).symm
    simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re]; linarith [ht.2]
  have h0_cont : ContinuousAt (polylog 2) 0 :=
    continuousOn_polylog_two_closedBall.continuousAt (Metric.closedBall_mem_nhds 0 zero_lt_one)
  have hlim1 : Tendsto (fun t : ℝ ↦ polylog 2 (t : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have h0' := h0_cont; rw [ContinuousAt, polylog_zero] at h0'
    exact (h0'.comp Complex.continuous_ofReal.continuousAt).mono_left nhdsWithin_le_nhds
  have hlim2 : Tendsto (fun t : ℝ ↦ polylog 2 (-(t : ℂ))) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun t : ℝ ↦ -(t : ℂ)) 0 := Complex.continuous_ofReal.neg.continuousAt
    have h0' := h0_cont; rw [ContinuousAt, polylog_zero] at h0'
    exact (h0'.comp (show Tendsto (fun t : ℝ ↦ -(t : ℂ)) (𝓝 0) (𝓝 0) by
      simpa using hc.tendsto)).mono_left nhdsWithin_le_nhds
  have hlim3 : Tendsto (fun t : ℝ ↦ polylog 2 ((1 - (t : ℂ)) / (1 + (t : ℂ))))
      (𝓝[>] 0) (𝓝 (Real.pi ^ 2 / 6 : ℂ)) := by
    have h1 : ContinuousWithinAt (polylog 2) (Metric.closedBall 0 1) 1 :=
      continuousOn_polylog_two_closedBall 1 (by simp)
    rw [ContinuousWithinAt, polylog_two_one] at h1
    refine h1.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_)
    · have hc : ContinuousAt (fun t : ℝ ↦ (1 - (t : ℂ)) / (1 + (t : ℂ))) 0 :=
        ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      rw [Metric.mem_closedBall, dist_zero_right,
        show (1 - (t : ℂ)) / (1 + (t : ℂ)) = (((1 - t) / (1 + t) : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_of_nonneg (div_nonneg (by linarith [ht.2]) (by linarith [ht.1])),
        div_le_one (by linarith [ht.1])]
      linarith [ht.1]
  have hlim4 : Tendsto (fun t : ℝ ↦ polylog 2 (((t : ℂ) - 1) / (1 + (t : ℂ))))
      (𝓝[>] 0) (𝓝 (-(Real.pi ^ 2 / 12 : ℂ))) := by
    have hm1 : ContinuousAt (polylog 2) (-1) :=
      continuousOn_polylog_two_slit.continuousAt
        ((Complex.isOpen_slitPlane.preimage (continuous_const.sub continuous_id)).mem_nhds
          (show 1 - (-1 : ℂ) ∈ Complex.slitPlane by simp [Complex.mem_slitPlane_iff]))
    rw [ContinuousAt, polylog_two_neg_one] at hm1
    have hc : ContinuousAt (fun t : ℝ ↦ ((t : ℂ) - 1) / (1 + (t : ℂ))) 0 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
    exact (hm1.comp (show Tendsto (fun t : ℝ ↦ ((t : ℂ) - 1) / (1 + (t : ℂ))) (𝓝 0) (𝓝 (-1)) by
      simpa using hc.tendsto)).mono_left nhdsWithin_le_nhds
  have hlim5 : Tendsto (fun t : ℝ ↦
      Complex.log (t : ℂ) * Complex.log ((1 + (t : ℂ)) / (1 - (t : ℂ)))) (𝓝[>] 0) (𝓝 0) := by
    have hmul : Tendsto (fun t : ℝ ↦ t * Real.log t) (𝓝[>] 0) (𝓝 0) := by
      have h : ContinuousAt (fun t : ℝ ↦ t * Real.log t) 0 := Real.continuous_mul_log.continuousAt
      rw [ContinuousAt, zero_mul] at h
      exact h.mono_left nhdsWithin_le_nhds
    have hslope : Tendsto (fun t : ℝ ↦ Real.log ((1 + t) / (1 - t)) / t) (𝓝[>] 0) (𝓝 2) := by
      have hderiv : HasDerivAt (fun t : ℝ ↦ Real.log ((1 + t) / (1 - t))) 2 0 :=
        ((((hasDerivAt_id' (0 : ℝ)).const_add 1).div
          ((hasDerivAt_id' (0 : ℝ)).const_sub 1) (by norm_num)).log
          (by norm_num)).congr_deriv (by norm_num)
      refine ((hasDerivAt_iff_tendsto_slope_zero.mp hderiv).mono_left
        (nhdsWithin_mono (0 : ℝ) fun _ ht ↦ ne_of_gt (Set.mem_Ioi.mp ht))).congr fun t ↦ ?_
      simp [div_eq_inv_mul]
    have hreal : Tendsto (fun t : ℝ ↦ ((Real.log t * Real.log ((1 + t) / (1 - t)) : ℝ) : ℂ))
        (𝓝[>] 0) (𝓝 0) := by
      have hp : Tendsto (fun t : ℝ ↦ (t * Real.log t) * (Real.log ((1 + t) / (1 - t)) / t))
          (𝓝[>] 0) (𝓝 0) := by simpa only [zero_mul] using hmul.mul hslope
      have hp' : Tendsto (fun t : ℝ ↦ Real.log t * Real.log ((1 + t) / (1 - t)))
          (𝓝[>] 0) (𝓝 0) :=
        hp.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht; field_simp [ne_of_gt ht])
      simpa only [Function.comp_def, Complex.ofReal_zero] using
        (Complex.continuous_ofReal.tendsto 0).comp hp'
    refine hreal.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    rw [show (1 + (t : ℂ)) / (1 - (t : ℂ)) = (((1 + t) / (1 - t) : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_mul, Complex.ofReal_log ht.1.le,
      Complex.ofReal_log (div_nonneg (by linarith [ht.1]) (by linarith [ht.2]))]
  have hgx : g x = (Real.pi ^ 2 / 6 : ℂ) - (-(Real.pi ^ 2 / 12 : ℂ)) :=
    tendsto_nhds_unique hlim_const
      (by simpa only [sub_zero, zero_add] using
        (((hlim1.sub hlim2).add hlim3).sub hlim4).sub hlim5)
  dsimp only [g] at hgx
  linear_combination hgx

end Papers.arxiv_2608_23792
