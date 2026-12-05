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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2608_23792.SexticIntegrals

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Complex Dilogarithm Blocks, Radical Determinations, and Normalized Antiderivative

This module defines the seven complex dilogarithm-logarithm blocks $A, B, J, C, H, D, K$, the
two-term dilogarithm combination $M$, the principal-branch radical determinations
$r(u) = \sqrt{4 - 3u^2}$ and $i\sqrt{3u^2 - 4}$, and the normalized $w_1$ antiderivative
$F(u, x)$ in Lean under standard Lean axioms:
* the upper-right half-quadrant domain $\mathrm{blockDomain} = \{u \in \mathbb{C} :
  \mathrm{Im}\,u > 0,\ \mathrm{Re}\,u \ge 0\}$, positivity of $\mathrm{Re}\,r(u)$ off the real
  axis, nonpositivity of $\mathrm{Im}\,r(u)$ on `blockDomain`, the branch relation
  $i\sqrt{3u^2 - 4} = -\sqrt{4 - 3u^2}$, imaginary-axis evaluation $r(iy) = \sqrt{4 + 3y^2}$ for
  $y > 0$, and complex differentiability $r'(u) = -3u / r(u)$ on $\mathrm{Im}\,u > 0$;
* the blocks `blockA` through `blockK` and `blockM`, slit-plane membership of their principal
  logarithm and dilogarithm arguments on `blockDomain`, and algebraic characterization of the
  branch-cut locus $\mathrm{Im}(r(u) + u) = 0$;
* the normalized antiderivative `antiderivF`, its interior derivative matching the rescaled $w_1$
  sextic integrand on $(0, 1)$, and endpoint evaluation
  $-w_1\bigl(i / (u(1 - u^2))\bigr) / (u(1 - u^2)) = K(u)$.

## Main declarations

* `Papers.arxiv_2608_23792.blockDomain`, `Papers.arxiv_2608_23792.mem_blockDomain_iff`
* `Papers.arxiv_2608_23792.radR`, `Papers.arxiv_2608_23792.radIR`,
  `Papers.arxiv_2608_23792.radR_sq`, `Papers.arxiv_2608_23792.radR_re_pos`,
  `Papers.arxiv_2608_23792.radR_im_nonpos`, `Papers.arxiv_2608_23792.radIR_eq_neg_radR`,
  `Papers.arxiv_2608_23792.radR_mul_I_ofReal`, `Papers.arxiv_2608_23792.hasDerivAt_radR`
* `Papers.arxiv_2608_23792.blockA`, `Papers.arxiv_2608_23792.blockB`,
  `Papers.arxiv_2608_23792.blockJ`, `Papers.arxiv_2608_23792.blockC`,
  `Papers.arxiv_2608_23792.blockH`, `Papers.arxiv_2608_23792.blockD`,
  `Papers.arxiv_2608_23792.blockK`, `Papers.arxiv_2608_23792.blockM`,
  `Papers.arxiv_2608_23792.blockDomain_slit_basic`
* `Papers.arxiv_2608_23792.antiderivF`, `Papers.arxiv_2608_23792.hasDerivAt_antiderivF`,
  `Papers.arxiv_2608_23792.neg_mul_deriv_antiderivF`,
  `Papers.arxiv_2608_23792.neg_sexticIntegralW1_div_eq_blockK`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2608.23792`), Section
, Subsection :
* Displays `\eqref{eq:blocks}`, `\eqref{eq:Mblock}`: `blockDomain`, `radR`, `radIR`,
  `radIR_eq_neg_radR`, `blockA`, `blockB`, `blockJ`, `blockC`, `blockH`, `blockD`, `blockK`,
  `blockM`
* Display `\eqref{eq:antider}` and the $w_1$ endpoint evaluation in Proposition
  : `antiderivF`, `hasDerivAt_antiderivF`, `neg_mul_deriv_antiderivF`,
  `neg_sexticIntegralW1_div_eq_blockK`

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2608_23792

open Complex Filter MeasureTheory Set TauCeti.Polylog
open scoped Real Topology

/-! ### Half-Quadrant Domain and Principal Radical Determinations -/

/-- The upper-right half-quadrant domain $\{u \in \mathbb{C} : \mathrm{Im}\,u > 0,\
\mathrm{Re}\,u \ge 0\}$ for the complex block recombination. -/
def blockDomain : Set ℂ :=
  {u : ℂ | 0 < u.im ∧ 0 ≤ u.re}

/-- Definitional unfolding of `blockDomain`. -/
theorem blockDomain_def : blockDomain = {u : ℂ | 0 < u.im ∧ 0 ≤ u.re} := by
  rfl

/-- Coordinate membership in `blockDomain`. -/
@[simp, grind =]
theorem mem_blockDomain_iff {u : ℂ} : u ∈ blockDomain ↔ 0 < u.im ∧ 0 ≤ u.re := by
  rfl

/-- Principal square-root radical $r(u) = \sqrt{4 - 3u^2} = (4 - 3u^2)^{1/2}$. -/
noncomputable def radR (u : ℂ) : ℂ :=
  (4 - 3 * u ^ 2) ^ (1 / 2 : ℂ)

/-- Definitional unfolding of `radR`. -/
theorem radR_def (u : ℂ) : radR u = (4 - 3 * u ^ 2) ^ (1 / 2 : ℂ) := by
  rfl

/-- Complementary radical determination $i\sqrt{3u^2 - 4} = i(3u^2 - 4)^{1/2}$. -/
noncomputable def radIR (u : ℂ) : ℂ :=
  Complex.I * ((3 * u ^ 2 - 4) ^ (1 / 2 : ℂ))

/-- Definitional unfolding of `radIR`. -/
theorem radIR_def (u : ℂ) : radIR u = Complex.I * ((3 * u ^ 2 - 4) ^ (1 / 2 : ℂ)) := by
  rfl

/-- Algebraic defining relation $r(u)^2 = 4 - 3u^2$ for the principal radical `radR`. -/
theorem radR_sq (u : ℂ) : (radR u) ^ 2 = 4 - 3 * u ^ 2 := by
  rw [radR_def]
  exact cpow_half_sq (4 - 3 * u ^ 2)

/-- Whenever $\mathrm{Im}\,u \neq 0$, the radicand $4 - 3u^2$ lies in the slit plane
$\mathbb{C} \setminus (-\infty, 0]$. -/
theorem four_sub_three_sq_mem_slitPlane {u : ℂ} (hu : u.im ≠ 0) :
    4 - 3 * u ^ 2 ∈ Complex.slitPlane := by
  by_cases hre : u.re = 0
  · left
    have : (4 - 3 * u ^ 2).re = 4 + 3 * u.im ^ 2 := by
      simp only [Complex.sub_re, sq, Complex.mul_re, Complex.mul_im, hre]; norm_num
    rw [this]; positivity
  · right
    have : (4 - 3 * u ^ 2).im = -6 * u.re * u.im := by simp [sq]; ring
    rw [this]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hre) hu

/-- Whenever $\mathrm{Im}\,u \neq 0$, the principal radical $r(u) = \sqrt{4 - 3u^2}$ has strictly
positive real part. -/
theorem radR_re_pos {u : ℂ} (hu : u.im ≠ 0) : 0 < (radR u).re := by
  have hslit := four_sub_three_sq_mem_slitPlane hu
  have hz0 : 4 - 3 * u ^ 2 ≠ 0 := Complex.slitPlane_ne_zero hslit
  rw [radR_def, cpow_half_eq_exp_half_log hz0, Complex.exp_re]
  have him : ((1 / 2 : ℂ) * Complex.log (4 - 3 * u ^ 2)).im =
      Complex.arg (4 - 3 * u ^ 2) / 2 := by
    simp [Complex.mul_im, Complex.log_im]; ring
  rw [him]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩)
  · linarith [Complex.neg_pi_lt_arg (4 - 3 * u ^ 2)]
  · have hlt : Complex.arg (4 - 3 * u ^ 2) < Real.pi :=
      lt_of_le_of_ne (Complex.arg_le_pi _) (Complex.slitPlane_arg_ne_pi hslit)
    linarith

/-- On `blockDomain` ($\mathrm{Im}\,u > 0$, $\mathrm{Re}\,u \ge 0$), the imaginary part of $r(u)$
is nonpositive. -/
theorem radR_im_nonpos {u : ℂ} (hu : u ∈ blockDomain) : (radR u).im ≤ 0 := by
  have hre_pos := radR_re_pos hu.1.ne'
  have him := congrArg Complex.im (radR_sq u)
  have h1 : ((radR u) ^ 2).im = 2 * (radR u).re * (radR u).im := by simp [sq]; ring
  have h2 : (4 - 3 * u ^ 2).im = -6 * u.re * u.im := by simp [sq]; ring
  rw [h1, h2] at him
  have hprod : 2 * (radR u).re * (radR u).im ≤ 0 := by nlinarith [hu.1, hu.2, him]
  nlinarith

/-- On `blockDomain` ($\mathrm{Im}\,u > 0$, $\mathrm{Re}\,u \ge 0$), the two radical determinations
satisfy $i\sqrt{3u^2 - 4} = -\sqrt{4 - 3u^2}$. -/
theorem radIR_eq_neg_radR {u : ℂ} (hu : u ∈ blockDomain) : radIR u = -radR u := by
  have hsq : (radIR u) ^ 2 = (-radR u) ^ 2 := by
    rw [radIR_def, mul_pow, Complex.I_sq, cpow_half_sq, neg_sq, radR_sq]; ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with heq | hneg
  · exact heq
  · exfalso
    rw [neg_neg] at hneg
    have hw0 : 3 * u ^ 2 - 4 ≠ 0 := fun h ↦
      Complex.slitPlane_ne_zero (four_sub_three_sq_mem_slitPlane hu.1.ne')
        (by linear_combination -h)
    have hw_im : 0 ≤ (3 * u ^ 2 - 4).im := by
      have : (3 * u ^ 2 - 4).im = 6 * u.re * u.im := by simp [sq]; ring
      rw [this]; exact mul_nonneg (mul_nonneg (by norm_num) hu.2) hu.1.le
    have harg0 : 0 ≤ Complex.arg (3 * u ^ 2 - 4) := Complex.arg_nonneg_iff.mpr hw_im
    have harg_pi : Complex.arg (3 * u ^ 2 - 4) ≤ Real.pi := Complex.arg_le_pi _
    have hir_re : (radIR u).re ≤ 0 := by
      rw [radIR_def, cpow_half_eq_exp_half_log hw0, Complex.mul_re, Complex.I_re, zero_mul,
        Complex.I_im, one_mul, zero_sub, Complex.exp_im]
      have him : ((1 / 2 : ℂ) * Complex.log (3 * u ^ 2 - 4)).im =
          Complex.arg (3 * u ^ 2 - 4) / 2 := by simp [Complex.mul_im, Complex.log_im]; ring
      rw [him, neg_nonpos]
      exact mul_nonneg (Real.exp_nonneg _)
        (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
    linarith [radR_re_pos hu.1.ne', congrArg Complex.re hneg]

/-- Evaluation of the principal radical along the positive imaginary ray: for $y > 0$,
$r(iy) = \sqrt{4 + 3y^2}$. -/
theorem radR_mul_I_ofReal {y : ℝ} (hy : 0 < y) :
    radR (Complex.I * (y : ℂ)) = ((Real.sqrt (4 + 3 * y ^ 2) : ℝ) : ℂ) := by
  have hpos : 0 < 4 + 3 * y ^ 2 := by positivity
  have hsq : radR (Complex.I * (y : ℂ)) ^ 2 = (((Real.sqrt (4 + 3 * y ^ 2) : ℝ) : ℂ)) ^ 2 := by
    rw [radR_sq, mul_pow, Complex.I_sq]
    have h1 : (((Real.sqrt (4 + 3 * y ^ 2) : ℝ) : ℂ)) ^ 2 = ((4 + 3 * y ^ 2 : ℝ) : ℂ) := by
      exact_mod_cast Real.sq_sqrt hpos.le
    rw [h1]; push_cast; ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with heq | hneg
  · exact heq
  · exfalso
    have hre := radR_re_pos (u := Complex.I * (y : ℂ)) (by simp [hy.ne'])
    rw [hneg, Complex.neg_re, Complex.ofReal_re] at hre
    linarith [Real.sqrt_pos.mpr hpos]

/-- Complex derivative of `radR` on the upper half-plane $\mathrm{Im}\,u > 0$:
$r'(u) = -3u / r(u)$. -/
theorem hasDerivAt_radR {u : ℂ} (hu : 0 < u.im) :
    HasDerivAt radR (-3 * u / radR u) u := by
  have hslit := four_sub_three_sq_mem_slitPlane hu.ne'
  have h0 : 4 - 3 * u ^ 2 ≠ 0 := Complex.slitPlane_ne_zero hslit
  have hr0 : radR u ≠ 0 := fun h ↦ h0 (by rw [← radR_sq u, h]; norm_num)
  have hd_inner : HasDerivAt (fun z : ℂ ↦ 4 - 3 * z ^ 2) (-6 * u) u := by
    simpa using (((hasDerivAt_pow 2 u).const_mul 3).const_sub 4).congr_deriv (by ring)
  have hd_log := hd_inner.clog hslit
  have hd_exp := (hd_log.const_mul (1 / 2 : ℂ)).cexp
  have heq : radR =ᶠ[𝓝 u]
      fun z : ℂ ↦ Complex.exp ((1 / 2 : ℂ) * Complex.log (4 - 3 * z ^ 2)) := by
    have hopen : IsOpen {z : ℂ | 4 - 3 * z ^ 2 ∈ Complex.slitPlane} :=
      Complex.isOpen_slitPlane.preimage (by fun_prop)
    filter_upwards [hopen.mem_nhds hslit] with z hz
    rw [radR_def, cpow_half_eq_exp_half_log (Complex.slitPlane_ne_zero hz)]
  refine (hd_exp.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [← cpow_half_eq_exp_half_log h0, ← radR_def]
  field_simp [h0, hr0]
  have hsq : radR u ^ 2 = 4 - 3 * u ^ 2 := radR_sq u
  rw [show radR u ^ 2 * 6 * u = (4 - 3 * u ^ 2) * (6 * u) by rw [hsq]; ring,
    show 4 - u ^ 2 * 3 = 4 - 3 * u ^ 2 by ring, mul_div_cancel_left₀ _ h0]
  ring

/-! ### The Seven Complex Blocks and Two-Term Combination $M$ -/

/-- Block $A(u) = \mathrm{Li}_2\bigl(\frac{r + u^2 - 2}{u(u + 1)}\bigr) -
\mathrm{Li}_2\bigl(\frac{r + u^2 - 2}{(u - 1)u}\bigr)$. -/
noncomputable def blockA (u : ℂ) : ℂ :=
  polylog 2 ((radR u + u ^ 2 - 2) / (u * (u + 1))) -
    polylog 2 ((radR u + u ^ 2 - 2) / ((u - 1) * u))

/-- Definitional unfolding of `blockA`. -/
theorem blockA_def (u : ℂ) :
    blockA u =
      polylog 2 ((radR u + u ^ 2 - 2) / (u * (u + 1))) -
        polylog 2 ((radR u + u ^ 2 - 2) / ((u - 1) * u)) := by
  rfl

/-- Block $B(u) = \frac{1}{2}\log^2\bigl(\frac{-i\sqrt{3u^2 - 4} + u + 2}{4}\bigr) -
\frac{1}{2}\log^2\bigl(\frac{-i\sqrt{3u^2 - 4} - u^2 + 2}{u(u + 1)}\bigr) +
\frac{1}{2}\log^2\bigl(\frac{i\sqrt{3u^2 - 4} + u + 2}{4}\bigr) - \frac{\pi^2}{6}$. -/
noncomputable def blockB (u : ℂ) : ℂ :=
  (1 / 2 : ℂ) * Complex.log ((-radIR u + u + 2) / 4) ^ 2 -
    (1 / 2 : ℂ) * Complex.log ((-radIR u - u ^ 2 + 2) / (u * (u + 1))) ^ 2 +
    (1 / 2 : ℂ) * Complex.log ((radIR u + u + 2) / 4) ^ 2 - (Real.pi ^ 2 / 6 : ℂ)

/-- Definitional unfolding of `blockB`. -/
theorem blockB_def (u : ℂ) :
    blockB u =
      (1 / 2 : ℂ) * Complex.log ((-radIR u + u + 2) / 4) ^ 2 -
        (1 / 2 : ℂ) * Complex.log ((-radIR u - u ^ 2 + 2) / (u * (u + 1))) ^ 2 +
        (1 / 2 : ℂ) * Complex.log ((radIR u + u + 2) / 4) ^ 2 - (Real.pi ^ 2 / 6 : ℂ) := by
  rfl

/-- Block $J(u) = \frac{1}{4}\log^2\bigl(\frac{-4}{-i\sqrt{3u^2 - 4} + u + 2}\bigr) +
\frac{1}{4}\log^2\bigl(\frac{-4}{i\sqrt{3u^2 - 4} + u + 2}\bigr) -
\frac{1}{4}\log^2\bigl(\frac{-4}{-i\sqrt{3u^2 - 4} - u + 2}\bigr) -
\frac{1}{4}\log^2\bigl(\frac{-4}{i\sqrt{3u^2 - 4} - u + 2}\bigr)$. -/
noncomputable def blockJ (u : ℂ) : ℂ :=
  (1 / 4 : ℂ) * Complex.log (-4 / (-radIR u + u + 2)) ^ 2 +
    (1 / 4 : ℂ) * Complex.log (-4 / (radIR u + u + 2)) ^ 2 -
    (1 / 4 : ℂ) * Complex.log (-4 / (-radIR u - u + 2)) ^ 2 -
    (1 / 4 : ℂ) * Complex.log (-4 / (radIR u - u + 2)) ^ 2

/-- Definitional unfolding of `blockJ`. -/
theorem blockJ_def (u : ℂ) :
    blockJ u =
      (1 / 4 : ℂ) * Complex.log (-4 / (-radIR u + u + 2)) ^ 2 +
        (1 / 4 : ℂ) * Complex.log (-4 / (radIR u + u + 2)) ^ 2 -
        (1 / 4 : ℂ) * Complex.log (-4 / (-radIR u - u + 2)) ^ 2 -
        (1 / 4 : ℂ) * Complex.log (-4 / (radIR u - u + 2)) ^ 2 := by
  rfl

/-- Block $C(u) = -\frac{1}{2}\log\bigl(\frac{-i\sqrt{3u^2 - 4} + u + 2}{4}\bigr)
\log\bigl(\frac{i\sqrt{3u^2 - 4} - u + 2}{4}\bigr) -
\frac{1}{2}\log\bigl(\frac{i\sqrt{3u^2 - 4} + u + 2}{4}\bigr)
\log\bigl(\frac{-i\sqrt{3u^2 - 4} - u + 2}{4}\bigr) + \frac{\pi^2}{6}$. -/
noncomputable def blockC (u : ℂ) : ℂ :=
  -(1 / 2 : ℂ) * Complex.log ((-radIR u + u + 2) / 4) * Complex.log ((radIR u - u + 2) / 4) -
    (1 / 2 : ℂ) * Complex.log ((radIR u + u + 2) / 4) * Complex.log ((-radIR u - u + 2) / 4) +
    (Real.pi ^ 2 / 6 : ℂ)

/-- Definitional unfolding of `blockC`. -/
theorem blockC_def (u : ℂ) :
    blockC u =
      -(1 / 2 : ℂ) * Complex.log ((-radIR u + u + 2) / 4) *
          Complex.log ((radIR u - u + 2) / 4) -
        (1 / 2 : ℂ) * Complex.log ((radIR u + u + 2) / 4) *
          Complex.log ((-radIR u - u + 2) / 4) +
        (Real.pi ^ 2 / 6 : ℂ) := by
  rfl

/-- Block $H(u) = \frac{1}{4}\log^2\bigl(\frac{2}{u - 1}\bigr) -
\frac{1}{4}\log^2\bigl(\frac{-2}{u + 1}\bigr) +
\frac{1}{2}\log\bigl(\frac{1 - u}{2}\bigr)\log\bigl(\frac{u + 1}{2}\bigr) -
\frac{\pi i}{2}\log\bigl(\frac{u + 1}{u - 1}\bigr) -
\log 2\,\log\bigl(\frac{u + 1}{u - 1}\bigr) - \frac{\pi^2}{12}$. -/
noncomputable def blockH (u : ℂ) : ℂ :=
  (1 / 4 : ℂ) * Complex.log (2 / (u - 1)) ^ 2 -
    (1 / 4 : ℂ) * Complex.log (-2 / (u + 1)) ^ 2 +
    (1 / 2 : ℂ) * Complex.log ((1 - u) / 2) * Complex.log ((u + 1) / 2) -
    ((Real.pi : ℂ) * Complex.I / 2) * Complex.log ((u + 1) / (u - 1)) -
    (Real.log 2 : ℂ) * Complex.log ((u + 1) / (u - 1)) - (Real.pi ^ 2 / 12 : ℂ)

/-- Definitional unfolding of `blockH`. -/
theorem blockH_def (u : ℂ) :
    blockH u =
      (1 / 4 : ℂ) * Complex.log (2 / (u - 1)) ^ 2 -
        (1 / 4 : ℂ) * Complex.log (-2 / (u + 1)) ^ 2 +
        (1 / 2 : ℂ) * Complex.log ((1 - u) / 2) * Complex.log ((u + 1) / 2) -
        ((Real.pi : ℂ) * Complex.I / 2) * Complex.log ((u + 1) / (u - 1)) -
        (Real.log 2 : ℂ) * Complex.log ((u + 1) / (u - 1)) - (Real.pi ^ 2 / 12 : ℂ) := by
  rfl

/-- Block $D(u) = \mathrm{Li}_2\bigl(\frac{1 - u}{2}\bigr) +
\log 2\,\log\bigl(\frac{u - 1}{u + 1}\bigr) +
\bigl(2\log 2 + \frac{\pi i}{2}\bigr)\log\bigl(\frac{u + 1}{u - 1}\bigr)$. -/
noncomputable def blockD (u : ℂ) : ℂ :=
  polylog 2 ((1 - u) / 2) + (Real.log 2 : ℂ) * Complex.log ((u - 1) / (u + 1)) +
    (2 * (Real.log 2 : ℂ) + (Real.pi : ℂ) * Complex.I / 2) * Complex.log ((u + 1) / (u - 1))

/-- Definitional unfolding of `blockD`. -/
theorem blockD_def (u : ℂ) :
    blockD u =
      polylog 2 ((1 - u) / 2) + (Real.log 2 : ℂ) * Complex.log ((u - 1) / (u + 1)) +
        (2 * (Real.log 2 : ℂ) + (Real.pi : ℂ) * Complex.I / 2) *
          Complex.log ((u + 1) / (u - 1)) := by
  rfl

/-- Block $K(u) = \frac{1}{2}\mathrm{Li}_2\bigl(\frac{2}{-r + u}\bigr) -
\frac{1}{2}\mathrm{Li}_2\bigl(\frac{2}{r - u}\bigr) -
\frac{1}{2}\mathrm{Li}_2\bigl(\frac{-2}{r + u}\bigr) +
\frac{1}{2}\mathrm{Li}_2\bigl(\frac{2}{r + u}\bigr) +
\frac{1}{2}\mathrm{Li}_2\bigl(\frac{-1}{u}\bigr) -
\frac{1}{2}\mathrm{Li}_2\bigl(\frac{1}{u}\bigr)$. -/
noncomputable def blockK (u : ℂ) : ℂ :=
  (1 / 2 : ℂ) * polylog 2 (2 / (-radR u + u)) -
    (1 / 2 : ℂ) * polylog 2 (2 / (radR u - u)) -
    (1 / 2 : ℂ) * polylog 2 (-2 / (radR u + u)) +
    (1 / 2 : ℂ) * polylog 2 (2 / (radR u + u)) +
    (1 / 2 : ℂ) * polylog 2 (-1 / u) -
    (1 / 2 : ℂ) * polylog 2 (1 / u)

/-- Definitional unfolding of `blockK`. -/
theorem blockK_def (u : ℂ) :
    blockK u =
      (1 / 2 : ℂ) * polylog 2 (2 / (-radR u + u)) -
        (1 / 2 : ℂ) * polylog 2 (2 / (radR u - u)) -
        (1 / 2 : ℂ) * polylog 2 (-2 / (radR u + u)) +
        (1 / 2 : ℂ) * polylog 2 (2 / (radR u + u)) +
        (1 / 2 : ℂ) * polylog 2 (-1 / u) -
        (1 / 2 : ℂ) * polylog 2 (1 / u) := by
  rfl

/-- Two-term dilogarithm combination
$M(u) = -\mathrm{Li}_2\bigl(\frac{r - u + 2}{4}\bigr) -
\mathrm{Li}_2\bigl(\frac{-r - u + 2}{4}\bigr)$. -/
noncomputable def blockM (u : ℂ) : ℂ :=
  -polylog 2 ((radR u - u + 2) / 4) - polylog 2 ((-radR u - u + 2) / 4)

/-- Definitional unfolding of `blockM`. -/
theorem blockM_def (u : ℂ) :
    blockM u = -polylog 2 ((radR u - u + 2) / 4) - polylog 2 ((-radR u - u + 2) / 4) := by
  rfl

/-! ### Cut-Locus Algebra and Slit-Plane Membership on `blockDomain` -/

/-- Real-and-imaginary component relations relating $\mathrm{Im}(r(u) + u)$,
$\mathrm{Re}\,r(u) - 3\,\mathrm{Re}\,u$, and $3(\mathrm{Re}\,u)^2 - (\mathrm{Im}\,u)^2 - 1$ for
every $u \in \mathbb{C}$. -/
theorem radR_add_u_im_rel (u : ℂ) :
    (radR u).re * (radR u + u).im = u.im * ((radR u).re - 3 * u.re) ∧
      ((radR u).re - 3 * u.re) * ((radR u).re + 3 * u.re) * ((radR u).re ^ 2 + u.im ^ 2) =
        4 * (radR u).re ^ 2 * (1 - (3 * u.re ^ 2 - u.im ^ 2)) := by
  have hsq_re := congrArg Complex.re (radR_sq u)
  have hsq_im := congrArg Complex.im (radR_sq u)
  simp only [sq, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at hsq_re hsq_im
  have hre4 : ((4 : ℂ)).re = 4 := by norm_num
  have him4 : ((4 : ℂ)).im = 0 := by norm_num
  have hre3 : ((3 : ℂ)).re = 3 := by norm_num
  have him3 : ((3 : ℂ)).im = 0 := by norm_num
  rw [hre4, hre3, him3] at hsq_re
  rw [him4, hre3, him3] at hsq_im
  refine ⟨?_, ?_⟩
  · simp only [Complex.add_im]; linarith
  · have hprod : ((radR u).re * (radR u).im) ^ 2 = (-3 * u.re * u.im) ^ 2 := by
      have : (radR u).re * (radR u).im = -3 * u.re * u.im := by linarith
      rw [this]
    nlinarith [hsq_re, hprod]

/-- On `blockDomain`, vanishing of $\mathrm{Im}(r(u) + u)$ forces $u$ onto the branch-cut
hyperbola $3(\mathrm{Re}\,u)^2 - (\mathrm{Im}\,u)^2 = 1$ with
$\mathrm{Re}\,r(u) = 3\,\mathrm{Re}\,u$, $\mathrm{Re}\,u > \frac{1}{2}$, and
$r(u) + u = 4\,\mathrm{Re}\,u$. -/
theorem radR_add_u_cut_props {u : ℂ} (hu : u ∈ blockDomain)
    (h0 : (radR u + u).im = 0) :
    3 * u.re ^ 2 - u.im ^ 2 = 1 ∧ (radR u).re = 3 * u.re ∧ 1 / 2 < u.re ∧
      radR u + u = ((4 * u.re : ℝ) : ℂ) := by
  obtain ⟨h1, h2⟩ := radR_add_u_im_rel u
  have hr_pos := radR_re_pos hu.1.ne'
  rw [h0, mul_zero] at h1
  have hr_eq : (radR u).re = 3 * u.re := by
    rcases mul_eq_zero.mp h1.symm with him0 | hsub
    · exact absurd him0 hu.1.ne'
    · linarith
  have hcut : 3 * u.re ^ 2 - u.im ^ 2 = 1 := by
    rw [hr_eq, sub_self, zero_mul, zero_mul] at h2
    have hr2_pos : 0 < 4 * (3 * u.re) ^ 2 := by rw [← hr_eq]; positivity
    nlinarith
  have hre_half : 1 / 2 < u.re := by
    have : 1 < 3 * u.re ^ 2 := by nlinarith [hcut, sq_pos_of_ne_zero hu.1.ne']
    nlinarith [hu.2]
  refine ⟨hcut, hr_eq, hre_half, Complex.ext ?_ ?_⟩
  · simp [hr_eq]; ring
  · simpa using h0

/-- Slit-plane membership on `blockDomain` for the four shifted radical arguments
$(\pm r(u) + u \pm 2) / 4$, the middle $B$-block quotient, and the six complements
$1 - \alpha_j(u)$ appearing in `blockK` and `antiderivF`. -/
theorem blockDomain_slit_basic {u : ℂ} (hu : u ∈ blockDomain) :
    (radR u + u + 2) / 4 ∈ Complex.slitPlane ∧
      (radR u + u - 2) / 4 ∈ Complex.slitPlane ∧
      (-radR u + u + 2) / 4 ∈ Complex.slitPlane ∧
      (-radR u + u - 2) / 4 ∈ Complex.slitPlane ∧
      (radR u - u ^ 2 + 2) / (u * (u + 1)) ∈ Complex.slitPlane ∧
      1 - 2 / (-radR u + u) ∈ Complex.slitPlane ∧
      1 - 2 / (radR u - u) ∈ Complex.slitPlane ∧
      1 - (-2 / (radR u + u)) ∈ Complex.slitPlane ∧
      1 - 2 / (radR u + u) ∈ Complex.slitPlane ∧
      1 - (-1 / u) ∈ Complex.slitPlane ∧
      1 - 1 / u ∈ Complex.slitPlane := by
  have hr_im := radR_im_nonpos hu
  have humr_im : 0 < (u - radR u).im := by simp only [Complex.sub_im]; linarith [hu.1]
  have humr_ne : u - radR u ≠ 0 := fun h ↦ humr_im.ne' (by simp [h])
  have hu_ne : u ≠ 0 := fun h ↦ hu.1.ne' (by simp [h])
  have hu1_ne : u + 1 ≠ 0 := fun h ↦ hu.1.ne' (by simpa using congrArg Complex.im h)
  have hvp : (-radR u + u + 2) / 4 ∈ Complex.slitPlane :=
    Or.inr (by
      rw [show ((-radR u + u + 2) / 4).im = (-(radR u).im + u.im) / 4 by
        simp [Complex.div_ofNat_im]]
      linarith [hu.1, hr_im])
  have hnvm : (-radR u + u - 2) / 4 ∈ Complex.slitPlane :=
    Or.inr (by
      rw [show ((-radR u + u - 2) / 4).im = (-(radR u).im + u.im) / 4 by
        simp [Complex.div_ofNat_im]]
      linarith [hu.1, hr_im])
  have hwp_nwm_k34 : (radR u + u + 2) / 4 ∈ Complex.slitPlane ∧
      (radR u + u - 2) / 4 ∈ Complex.slitPlane ∧
      1 - (-2 / (radR u + u)) ∈ Complex.slitPlane ∧
      1 - 2 / (radR u + u) ∈ Complex.slitPlane := by
    by_cases him0 : (radR u + u).im = 0
    · obtain ⟨_, _, hre_half, hru_eq⟩ := radR_add_u_cut_props hu him0
      rw [hru_eq]
      refine ⟨Or.inl (by simp; linarith), Or.inl (by simp; linarith),
        Or.inl ?_, Or.inl ?_⟩
      · rw [show 1 - (-2 : ℂ) / ((4 * u.re : ℝ) : ℂ) =
          ((1 + 1 / (2 * u.re) : ℝ) : ℂ) by
            push_cast; field_simp [(by linarith : u.re ≠ 0)]; ring,
          Complex.ofReal_re]
        positivity
      · rw [show 1 - (2 : ℂ) / ((4 * u.re : ℝ) : ℂ) =
          ((1 - 1 / (2 * u.re) : ℝ) : ℂ) by
            push_cast; field_simp [(by linarith : u.re ≠ 0)]; ring,
          Complex.ofReal_re]
        rw [sub_pos, div_lt_one (by linarith)]; linarith
    · have hru_ne : radR u + u ≠ 0 := fun h ↦ him0 (by simp [h])
      have hns_ru : 0 < Complex.normSq (radR u + u) := Complex.normSq_pos.mpr hru_ne
      have h2_im : (2 / (radR u + u)).im ≠ 0 := by
        rw [Complex.div_im, ← sub_div,
          show (2 : ℂ).im * (radR u + u).re - (2 : ℂ).re * (radR u + u).im =
            -2 * (radR u + u).im by simp]
        exact div_ne_zero (mul_ne_zero (by norm_num) him0) hns_ru.ne'
      refine ⟨Or.inr (by rw [show ((radR u + u + 2) / 4).im = (radR u + u).im / 4 by
            simp [Complex.div_ofNat_im]]; exact div_ne_zero him0 (by norm_num)),
        Or.inr (by rw [show ((radR u + u - 2) / 4).im = (radR u + u).im / 4 by
            simp [Complex.div_ofNat_im]]; exact div_ne_zero him0 (by norm_num)),
        Or.inr (by
          rw [neg_div, sub_neg_eq_add, Complex.add_im, Complex.one_im, zero_add]
          exact h2_im),
        Or.inr (by rw [Complex.sub_im, Complex.one_im, zero_sub, neg_ne_zero]; exact h2_im)⟩
  have hzB2 : (radR u - u ^ 2 + 2) / (u * (u + 1)) ∈ Complex.slitPlane := by
    let zM1 : ℂ := (radR u - u + 2) / 4
    have h1m : 1 - zM1 = (-radR u + u + 2) / 4 := by dsimp [zM1]; ring
    have h1m_ne : 1 - zM1 ≠ 0 := h1m ▸ Complex.slitPlane_ne_zero hvp
    have hrel : (radR u - u ^ 2 + 2) / (u * (u + 1)) = zM1 / (1 - zM1) := by
      rw [div_eq_div_iff (mul_ne_zero hu_ne hu1_ne) h1m_ne, h1m]
      dsimp [zM1]
      linear_combination -(radR_sq u) / 4
    rw [hrel]
    right
    rw [Complex.div_im, ← sub_div,
      show zM1.im * (1 - zM1).re - zM1.re * (1 - zM1).im = zM1.im by simp; ring]
    have hzM1_im : zM1.im < 0 := by
      rw [show zM1.im = ((radR u).im - u.im) / 4 by dsimp [zM1]; simp [Complex.div_ofNat_im]]
      linarith [hu.1, hr_im]
    exact div_ne_zero hzM1_im.ne (Complex.normSq_pos.mpr h1m_ne).ne'
  have h2_umr_im : (2 / (-radR u + u)).im < 0 := by
    have hns : 0 < Complex.normSq (-radR u + u) :=
      Complex.normSq_pos.mpr (by simpa [neg_add_eq_sub] using humr_ne)
    rw [Complex.div_im, ← sub_div,
      show (2 : ℂ).im * (-radR u + u).re - (2 : ℂ).re * (-radR u + u).im =
        -2 * (u - radR u).im by simp; ring]
    exact div_neg_of_neg_of_pos (by linarith) hns
  have h1_u_im : (1 / u).im < 0 := by
    rw [one_div, Complex.inv_im]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hu.1) (Complex.normSq_pos.mpr hu_ne)
  refine ⟨hwp_nwm_k34.1, hwp_nwm_k34.2.1, hvp, hnvm, hzB2,
    Or.inr (by rw [Complex.sub_im, Complex.one_im, zero_sub, neg_ne_zero]; exact h2_umr_im.ne),
    Or.inr (by rw [show 2 / (radR u - u) = -(2 / (-radR u + u)) by
      rw [← div_neg]; congr 1; ring]; rw [sub_neg_eq_add, Complex.add_im, Complex.one_im,
      zero_add]; exact h2_umr_im.ne),
    hwp_nwm_k34.2.2.1, hwp_nwm_k34.2.2.2,
    Or.inr (by
      rw [neg_div, sub_neg_eq_add]
      simp only [Complex.add_im, Complex.one_im, zero_add]; exact h1_u_im.ne),
    Or.inr (by simp only [Complex.sub_im, Complex.one_im, zero_sub, neg_ne_zero]; exact h1_u_im.ne)⟩

/-- On `blockDomain`, $u \neq 0$, $1 - u^2 \neq 0$, and $u(1 - u^2) \neq 0$. -/
theorem blockDomain_q_ne_zero {u : ℂ} (hu : u ∈ blockDomain) :
    u ≠ 0 ∧ 1 - u ^ 2 ≠ 0 ∧ u * (1 - u ^ 2) ≠ 0 := by
  have hu_ne : u ≠ 0 := fun h ↦ hu.1.ne' (by simp [h])
  have h1u2_ne : 1 - u ^ 2 ≠ 0 := by
    intro h; rcases sq_eq_one_iff.mp (sub_eq_zero.mp h).symm with rfl | rfl <;>
      exact hu.1.ne' (by simp)
  exact ⟨hu_ne, h1u2_ne, mul_ne_zero hu_ne h1u2_ne⟩

/-! ### Normalized Antiderivative of $w_1$ and Endpoint Evaluation to $K$ -/

/-- Normalized antiderivative $F(u, x)$ of the $w_1$ integrand with respect to $x \in (0, 1)$. -/
noncomputable def antiderivF (u : ℂ) (x : ℝ) : ℂ :=
  (1 / (2 * u - 2 * u ^ 3)) *
    (polylog 2 (-2 * (x : ℂ) / (u - radR u)) - polylog 2 (2 * (x : ℂ) / (u - radR u)) +
      polylog 2 (-2 * (x : ℂ) / (u + radR u)) - polylog 2 (2 * (x : ℂ) / (u + radR u)) -
      polylog 2 (-(x : ℂ) / u) + polylog 2 ((x : ℂ) / u) +
      (Real.log x : ℂ) * Complex.log ((radR u - u - 2 * (x : ℂ)) / (radR u - u)) -
      (Real.log x : ℂ) * Complex.log ((radR u + u - 2 * (x : ℂ)) / (radR u + u)) -
      (Real.log x : ℂ) * Complex.log ((radR u - u + 2 * (x : ℂ)) / (radR u - u)) +
      (Real.log x : ℂ) * Complex.log ((radR u + u + 2 * (x : ℂ)) / (radR u + u)) +
      (Real.log x : ℂ) * Complex.log ((u - (x : ℂ)) / u) -
      (Real.log x : ℂ) * Complex.log ((u + (x : ℂ)) / u))

/-- Definitional unfolding of `antiderivF`. -/
theorem antiderivF_def (u : ℂ) (x : ℝ) :
    antiderivF u x =
      (1 / (2 * u - 2 * u ^ 3)) *
        (polylog 2 (-2 * (x : ℂ) / (u - radR u)) - polylog 2 (2 * (x : ℂ) / (u - radR u)) +
          polylog 2 (-2 * (x : ℂ) / (u + radR u)) - polylog 2 (2 * (x : ℂ) / (u + radR u)) -
          polylog 2 (-(x : ℂ) / u) + polylog 2 ((x : ℂ) / u) +
          (Real.log x : ℂ) * Complex.log ((radR u - u - 2 * (x : ℂ)) / (radR u - u)) -
          (Real.log x : ℂ) * Complex.log ((radR u + u - 2 * (x : ℂ)) / (radR u + u)) -
          (Real.log x : ℂ) * Complex.log ((radR u - u + 2 * (x : ℂ)) / (radR u - u)) +
          (Real.log x : ℂ) * Complex.log ((radR u + u + 2 * (x : ℂ)) / (radR u + u)) +
          (Real.log x : ℂ) * Complex.log ((u - (x : ℂ)) / u) -
          (Real.log x : ℂ) * Complex.log ((u + (x : ℂ)) / u)) := by
  rfl

private noncomputable def dilogLogPair (α : ℂ) (x : ℝ) : ℂ :=
  polylog 2 ((x : ℂ) * α) + (Real.log x : ℂ) * Complex.log (1 - (x : ℂ) * α)

private lemma hasDerivAt_dilogLogPair {α : ℂ} {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hα : 1 - α ∈ Complex.slitPlane) :
    HasDerivAt (dilogLogPair α) (-α * (Real.log x : ℂ) / (1 - (x : ℂ) * α)) x := by
  have hx_slit := one_sub_mul_mem_slitPlane hα hx.1.le hx.2.le
  have hx0 : x ≠ 0 := hx.1.ne'
  have hxC0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0
  have h1x_ne : 1 - (x : ℂ) * α ≠ 0 := Complex.slitPlane_ne_zero hx_slit
  have hd_mul : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * α) α x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).mul_const α
  have hd_logx : HasDerivAt (fun t : ℝ ↦ (Real.log t : ℂ)) (1 / (x : ℂ)) x :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (Real.hasDerivAt_log hx0)).congr_deriv
      (by simp [one_div])
  have hd_clog : HasDerivAt (fun t : ℝ ↦ Complex.log (1 - (t : ℂ) * α))
      (-α / (1 - (x : ℂ) * α)) x := (hd_mul.const_sub 1).clog_real hx_slit
  by_cases hα0 : α = 0
  · subst hα0
    rw [show dilogLogPair 0 = fun _ ↦ 0 by
      funext t; simp [dilogLogPair, polylog_zero, Complex.log_one]]
    simpa using hasDerivAt_const x (0 : ℂ)
  · have hd_li2 : HasDerivAt (fun t : ℝ ↦ polylog 2 ((t : ℂ) * α))
        ((-Complex.log (1 - (x : ℂ) * α) / ((x : ℂ) * α)) * α) x := by
      have h := ((hasDerivAt_polylog_two hx_slit (mul_ne_zero hxC0 hα0)).hasFDerivAt.restrictScalars
        ℝ).comp_hasDerivAt x hd_mul
      simpa [Function.comp_def, smul_eq_mul, mul_comm] using h
    refine (hd_li2.add (hd_logx.mul hd_clog)).congr_deriv ?_
    field_simp [hxC0, hα0, h1x_ne]; ring

private lemma tendsto_dilogLogPair_zero {α : ℂ} :
    Tendsto (dilogLogPair α) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ ↦ polylog 2 ((t : ℂ) * α)) (𝓝[>] 0) (𝓝 0) := by
    have h0 : ContinuousAt (polylog 2) 0 :=
      continuousOn_polylog_two_closedBall.continuousAt (Metric.closedBall_mem_nhds 0 zero_lt_one)
    rw [ContinuousAt, polylog_zero] at h0
    have hc : ContinuousAt (fun t : ℝ ↦ (t : ℂ) * α) 0 := by fun_prop
    exact (h0.comp (show Tendsto (fun t : ℝ ↦ (t : ℂ) * α) (𝓝 0) (𝓝 0) by
      simpa using hc.tendsto)).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun t : ℝ ↦ (Real.log t : ℂ) * Complex.log (1 - (t : ℂ) * α))
      (𝓝[>] 0) (𝓝 0) := by
    have hmul : Tendsto (fun t : ℝ ↦ ((t * Real.log t : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
      have h : ContinuousAt (fun t : ℝ ↦ t * Real.log t) 0 := Real.continuous_mul_log.continuousAt
      rw [ContinuousAt, zero_mul] at h
      simpa only [Function.comp_def, Complex.ofReal_zero] using
        (Complex.continuous_ofReal.tendsto 0).comp (h.mono_left nhdsWithin_le_nhds)
    have hslope : Tendsto (fun t : ℝ ↦ Complex.log (1 - (t : ℂ) * α) / (t : ℂ))
        (𝓝[>] 0) (𝓝 (-α)) := by
      have hd : HasDerivAt (fun t : ℝ ↦ Complex.log (1 - (t : ℂ) * α)) (-α) 0 := by
        have hsub : HasDerivAt (fun t : ℝ ↦ 1 - (t : ℂ) * α) (-α) 0 := by
          simpa using ((Complex.ofRealCLM.hasDerivAt (x := 0)).mul_const α).const_sub 1
        simpa using hsub.clog_real (by simp [Complex.mem_slitPlane_iff])
      refine ((hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left
        (nhdsWithin_mono (0 : ℝ) fun _ ht ↦ ne_of_gt (Set.mem_Ioi.mp ht))).congr fun t ↦ ?_
      simp [Complex.real_smul, div_eq_inv_mul]
    have hp : Tendsto (fun t : ℝ ↦ ((t * Real.log t : ℝ) : ℂ) *
        (Complex.log (1 - (t : ℂ) * α) / (t : ℂ))) (𝓝[>] 0) (𝓝 0) := by
      simpa using hmul.mul hslope
    refine hp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
    push_cast; field_simp [htC]
  rw [show dilogLogPair α = fun t : ℝ ↦
      polylog 2 ((t : ℂ) * α) + (Real.log t : ℂ) * Complex.log (1 - (t : ℂ) * α) from rfl]
  simpa using h1.add h2

private lemma tendsto_dilogLogPair_one {α : ℂ} (hα : 1 - α ∈ Complex.slitPlane) :
    Tendsto (dilogLogPair α) (𝓝[<] 1) (𝓝 (polylog 2 α)) := by
  have hopen : IsOpen {z : ℂ | 1 - z ∈ Complex.slitPlane} :=
    Complex.isOpen_slitPlane.preimage (continuous_const.sub continuous_id)
  have h1 : ContinuousAt (fun t : ℝ ↦ polylog 2 ((t : ℂ) * α)) 1 :=
    (continuousOn_polylog_two_slit.continuousAt
      (hopen.mem_nhds (by simpa using hα))).comp
      (by fun_prop : ContinuousAt (fun t : ℝ ↦ (t : ℂ) * α) 1)
  have h2 : ContinuousAt (fun t : ℝ ↦ (Real.log t : ℂ) * Complex.log (1 - (t : ℂ) * α)) 1 :=
    (Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log one_ne_zero)).mul
      ((Complex.differentiableAt_log (by simpa using hα)).continuousAt.comp (by fun_prop))
  rw [show dilogLogPair α = fun t : ℝ ↦
      polylog 2 ((t : ℂ) * α) + (Real.log t : ℂ) * Complex.log (1 - (t : ℂ) * α) from rfl]
  simpa [Real.log_one] using (h1.tendsto.add h2.tendsto).mono_left nhdsWithin_le_nhds

private lemma antiderivF_eq_pairs {u : ℂ} (hu : u ∈ blockDomain) (x : ℝ) :
    antiderivF u x =
      (1 / (2 * u - 2 * u ^ 3)) *
        (dilogLogPair (-2 / (u - radR u)) x - dilogLogPair (2 / (u - radR u)) x +
          dilogLogPair (-2 / (u + radR u)) x - dilogLogPair (2 / (u + radR u)) x -
          dilogLogPair (-1 / u) x + dilogLogPair (1 / u) x) := by
  have hu_ne : u ≠ 0 := fun h ↦ hu.1.ne' (by simp [h])
  have humr_ne : u - radR u ≠ 0 := fun h ↦ by
    have := radR_im_nonpos hu; have him := congrArg Complex.im h; simp at him; linarith [hu.1]
  have hrmu_ne : radR u - u ≠ 0 := fun h ↦ humr_ne (by linear_combination -h)
  have hupr_ne : u + radR u ≠ 0 := by
    intro h
    obtain ⟨_, _, hre_half, hcut_eq⟩ := radR_add_u_cut_props hu (by rw [add_comm]; simp [h])
    rw [add_comm, h] at hcut_eq
    have := congrArg Complex.re hcut_eq; simp at this; linarith
  have hrpu_ne : radR u + u ≠ 0 := by rw [add_comm]; exact hupr_ne
  rw [antiderivF_def]
  congr 1
  simp only [dilogLogPair]
  have e1 : 1 - (x : ℂ) * (-2 / (u - radR u)) = (radR u - u - 2 * (x : ℂ)) / (radR u - u) := by
    field_simp [humr_ne, hrmu_ne]; ring
  have e2 : 1 - (x : ℂ) * (2 / (u - radR u)) = (radR u - u + 2 * (x : ℂ)) / (radR u - u) := by
    field_simp [humr_ne, hrmu_ne]; ring
  have e3 : 1 - (x : ℂ) * (-2 / (u + radR u)) = (radR u + u + 2 * (x : ℂ)) / (radR u + u) := by
    field_simp [hupr_ne, hrpu_ne]; ring
  have e4 : 1 - (x : ℂ) * (2 / (u + radR u)) = (radR u + u - 2 * (x : ℂ)) / (radR u + u) := by
    field_simp [hupr_ne, hrpu_ne]; ring
  have e5 : 1 - (x : ℂ) * (-1 / u) = (u + (x : ℂ)) / u := by field_simp [hu_ne]; ring
  have e6 : 1 - (x : ℂ) * (1 / u) = (u - (x : ℂ)) / u := by field_simp [hu_ne]
  rw [e1, e2, e3, e4, e5, e6,
    show (x : ℂ) * (-2 / (u - radR u)) = -2 * (x : ℂ) / (u - radR u) by ring,
    show (x : ℂ) * (2 / (u - radR u)) = 2 * (x : ℂ) / (u - radR u) by ring,
    show (x : ℂ) * (-2 / (u + radR u)) = -2 * (x : ℂ) / (u + radR u) by ring,
    show (x : ℂ) * (2 / (u + radR u)) = 2 * (x : ℂ) / (u + radR u) by ring,
    show (x : ℂ) * (-1 / u) = -(x : ℂ) / u by ring,
    show (x : ℂ) * (1 / u) = (x : ℂ) / u by ring]
  ring

/-- Derivative of `antiderivF u` on $(0, 1)$ for $u \in \mathrm{blockDomain}$. -/
theorem hasDerivAt_antiderivF {u : ℂ} (hu : u ∈ blockDomain) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (antiderivF u)
      ((((3 * x ^ 2 - 1) * Real.log x : ℝ) : ℂ) /
        ((u * (1 - u ^ 2)) ^ 2 *
          (1 + (Complex.I / (u * (1 - u ^ 2))) ^ 2 * (cubicProfile x : ℂ) ^ 2))) x := by
  obtain ⟨_, _, _, _, _, hk1, hk2, hk3, hk4, hk5, hk6⟩ := blockDomain_slit_basic hu
  have hk1' : 1 - 2 / (u - radR u) ∈ Complex.slitPlane := by
    simpa [sub_eq_add_neg, add_comm] using hk1
  have hk2' : 1 - (-2 / (u - radR u)) ∈ Complex.slitPlane := by
    convert hk2 using 2; rw [neg_div, ← div_neg]; congr 1; ring
  have hk3' : 1 - (-2 / (u + radR u)) ∈ Complex.slitPlane := by simpa [add_comm] using hk3
  have hk4' : 1 - 2 / (u + radR u) ∈ Complex.slitPlane := by simpa [add_comm] using hk4
  rw [show antiderivF u = fun t : ℝ ↦
      (1 / (2 * u - 2 * u ^ 3)) *
        (dilogLogPair (-2 / (u - radR u)) t - dilogLogPair (2 / (u - radR u)) t +
          dilogLogPair (-2 / (u + radR u)) t - dilogLogPair (2 / (u + radR u)) t -
          dilogLogPair (-1 / u) t + dilogLogPair (1 / u) t) from
    funext (antiderivF_eq_pairs hu)]
  have hd := ((((((hasDerivAt_dilogLogPair hx hk2').sub (hasDerivAt_dilogLogPair hx hk1')).add
    (hasDerivAt_dilogLogPair hx hk3')).sub (hasDerivAt_dilogLogPair hx hk4')).sub
    (hasDerivAt_dilogLogPair hx hk5)).add (hasDerivAt_dilogLogPair hx hk6)).const_mul
    (1 / (2 * u - 2 * u ^ 3))
  refine hd.congr_deriv ?_
  obtain ⟨hu_ne, _, hq_ne⟩ := blockDomain_q_ne_zero hu
  have h2q_ne : 2 * u - 2 * u ^ 3 ≠ 0 := by
    rw [show 2 * u - 2 * u ^ 3 = 2 * (u * (1 - u ^ 2)) by ring]
    exact mul_ne_zero two_ne_zero hq_ne
  have humr_ne : u - radR u ≠ 0 := fun h ↦ by
    have := radR_im_nonpos hu; have him := congrArg Complex.im h; simp at him; linarith [hu.1]
  have hupr_ne : u + radR u ≠ 0 := by
    intro h
    obtain ⟨_, _, hre_half, hcut_eq⟩ := radR_add_u_cut_props hu (by rw [add_comm]; simp [h])
    rw [add_comm, h] at hcut_eq
    have := congrArg Complex.re hcut_eq; simp at this; linarith
  have d1_ne := Complex.slitPlane_ne_zero (one_sub_mul_mem_slitPlane hk2' hx.1.le hx.2.le)
  have d2_ne := Complex.slitPlane_ne_zero (one_sub_mul_mem_slitPlane hk1' hx.1.le hx.2.le)
  have d3_ne := Complex.slitPlane_ne_zero (one_sub_mul_mem_slitPlane hk3' hx.1.le hx.2.le)
  have d4_ne := Complex.slitPlane_ne_zero (one_sub_mul_mem_slitPlane hk4' hx.1.le hx.2.le)
  have d5_ne := Complex.slitPlane_ne_zero (one_sub_mul_mem_slitPlane hk5 hx.1.le hx.2.le)
  have d6_ne := Complex.slitPlane_ne_zero (one_sub_mul_mem_slitPlane hk6 hx.1.le hx.2.le)
  have hden_ne : 1 + (Complex.I / (u * (1 - u ^ 2))) ^ 2 * (cubicProfile x : ℂ) ^ 2 ≠ 0 :=
    (mem_nonsingularDomainOmega_iff_forall_ne_zero _).mp
      (div_cubicProfile_mem_nonsingularDomainOmega_of_im_ne_zero hu.1.ne') x ⟨hx.1.le, hx.2.le⟩
  have hsextic_ne : u ^ 2 * (1 - u ^ 2) ^ 2 - (x : ℂ) ^ 2 * (1 - (x : ℂ) ^ 2) ^ 2 ≠ 0 := by
    intro h0; apply hden_ne
    rw [cubicProfile_def]; push_cast; field_simp [hq_ne]; rw [Complex.I_sq]; linear_combination h0
  have hden_rewrite : (u * (1 - u ^ 2)) ^ 2 *
      (1 + (Complex.I / (u * (1 - u ^ 2))) ^ 2 * (cubicProfile x : ℂ) ^ 2) =
      u ^ 2 * (1 - u ^ 2) ^ 2 - (x : ℂ) ^ 2 * (1 - (x : ℂ) ^ 2) ^ 2 := by
    rw [cubicProfile_def]; push_cast; field_simp [hq_ne]; rw [Complex.I_sq]; ring
  rw [hden_rewrite]
  have p1_ne : u - radR u + 2 * (x : ℂ) ≠ 0 := fun h ↦ d1_ne (by
    field_simp [humr_ne]; linear_combination h)
  have p2_ne : u - radR u - 2 * (x : ℂ) ≠ 0 := fun h ↦ d2_ne (by
    field_simp [humr_ne]; linear_combination h)
  have p3_ne : u + radR u + 2 * (x : ℂ) ≠ 0 := fun h ↦ d3_ne (by
    field_simp [hupr_ne]; linear_combination h)
  have p4_ne : u + radR u - 2 * (x : ℂ) ≠ 0 := fun h ↦ d4_ne (by
    field_simp [hupr_ne]; linear_combination h)
  have p5_ne : u + (x : ℂ) ≠ 0 := fun h ↦ d5_ne (by field_simp [hu_ne]; linear_combination h)
  have p6_ne : u - (x : ℂ) ≠ 0 := fun h ↦ d6_ne (by field_simp [hu_ne]; linear_combination h)
  have s1 : (-(-2 / (u - radR u)) * (Real.log x : ℂ)) /
      (1 - (x : ℂ) * (-2 / (u - radR u))) =
      2 * (Real.log x : ℂ) / (u - radR u + 2 * (x : ℂ)) := by
    field_simp [humr_ne, d1_ne, p1_ne]; ring
  have s2 : (-(2 / (u - radR u)) * (Real.log x : ℂ)) /
      (1 - (x : ℂ) * (2 / (u - radR u))) =
      -2 * (Real.log x : ℂ) / (u - radR u - 2 * (x : ℂ)) := by
    field_simp [humr_ne, d2_ne, p2_ne]
  have s3 : (-(-2 / (u + radR u)) * (Real.log x : ℂ)) /
      (1 - (x : ℂ) * (-2 / (u + radR u))) =
      2 * (Real.log x : ℂ) / (u + radR u + 2 * (x : ℂ)) := by
    field_simp [hupr_ne, d3_ne, p3_ne]; ring
  have s4 : (-(2 / (u + radR u)) * (Real.log x : ℂ)) /
      (1 - (x : ℂ) * (2 / (u + radR u))) =
      -2 * (Real.log x : ℂ) / (u + radR u - 2 * (x : ℂ)) := by
    field_simp [hupr_ne, d4_ne, p4_ne]
  have s5 : (-(-1 / u) * (Real.log x : ℂ)) / (1 - (x : ℂ) * (-1 / u)) =
      (Real.log x : ℂ) / (u + (x : ℂ)) := by field_simp [hu_ne, d5_ne, p5_ne]; ring
  have s6 : (-(1 / u) * (Real.log x : ℂ)) / (1 - (x : ℂ) * (1 / u)) =
      -(Real.log x : ℂ) / (u - (x : ℂ)) := by field_simp [hu_ne, d6_ne, p6_ne]
  rw [s1, s2, s3, s4, s5, s6]
  have q1_ne : u ^ 2 + u * (x : ℂ) + (x : ℂ) ^ 2 - 1 ≠ 0 := fun h ↦
    hsextic_ne (by rw [sextic_diff_factorization, h, zero_mul, zero_mul])
  have q2_ne : u ^ 2 - u * (x : ℂ) + (x : ℂ) ^ 2 - 1 ≠ 0 := fun h ↦
    hsextic_ne (by rw [sextic_diff_factorization, h, mul_zero, zero_mul])
  have c1 : 2 * (Real.log x : ℂ) / (u - radR u + 2 * (x : ℂ)) +
      2 * (Real.log x : ℂ) / (u + radR u + 2 * (x : ℂ)) =
      (u + 2 * (x : ℂ)) * (Real.log x : ℂ) / (u ^ 2 + u * (x : ℂ) + (x : ℂ) ^ 2 - 1) := by
    rw [div_add_div _ _ p1_ne p3_ne, div_eq_div_iff (mul_ne_zero p1_ne p3_ne) q1_ne]
    linear_combination (u + 2 * (x : ℂ)) * (Real.log x : ℂ) * radR_sq u
  have c2 : 2 * (Real.log x : ℂ) / (u - radR u - 2 * (x : ℂ)) +
      2 * (Real.log x : ℂ) / (u + radR u - 2 * (x : ℂ)) =
      (u - 2 * (x : ℂ)) * (Real.log x : ℂ) / (u ^ 2 - u * (x : ℂ) + (x : ℂ) ^ 2 - 1) := by
    rw [div_add_div _ _ p2_ne p4_ne, div_eq_div_iff (mul_ne_zero p2_ne p4_ne) q2_ne]
    linear_combination (u - 2 * (x : ℂ)) * (Real.log x : ℂ) * radR_sq u
  have c_sum :
      2 * (Real.log x : ℂ) / (u - radR u + 2 * (x : ℂ)) -
        (-2 * (Real.log x : ℂ) / (u - radR u - 2 * (x : ℂ))) +
        2 * (Real.log x : ℂ) / (u + radR u + 2 * (x : ℂ)) -
        (-2 * (Real.log x : ℂ) / (u + radR u - 2 * (x : ℂ))) =
      (u + 2 * (x : ℂ)) * (Real.log x : ℂ) / (u ^ 2 + u * (x : ℂ) + (x : ℂ) ^ 2 - 1) +
        (u - 2 * (x : ℂ)) * (Real.log x : ℂ) / (u ^ 2 - u * (x : ℂ) + (x : ℂ) ^ 2 - 1) := by
    linear_combination c1 + c2
  rw [c_sum, sextic_diff_factorization,
    show u ^ 2 - (x : ℂ) ^ 2 = (u + (x : ℂ)) * (u - (x : ℂ)) by ring]
  have hx_sq : (u + (x : ℂ)) * (u - (x : ℂ)) ≠ 0 := mul_ne_zero p5_ne p6_ne
  rw [show (((3 * x ^ 2 - 1) * Real.log x : ℝ) : ℂ) = (3 * (x : ℂ) ^ 2 - 1) * (Real.log x : ℂ) by
    push_cast; ring]
  have q1_ne' : u * (u + (x : ℂ)) + (x : ℂ) ^ 2 - 1 ≠ 0 := by
    simpa only [show u ^ 2 + u * (x : ℂ) + (x : ℂ) ^ 2 - 1 =
      u * (u + (x : ℂ)) + (x : ℂ) ^ 2 - 1 by ring] using q1_ne
  have q2_ne' : u * (u - (x : ℂ)) + (x : ℂ) ^ 2 - 1 ≠ 0 := by
    simpa only [show u ^ 2 - u * (x : ℂ) + (x : ℂ) ^ 2 - 1 =
      u * (u - (x : ℂ)) + (x : ℂ) ^ 2 - 1 by ring] using q2_ne
  rw [show u ^ 2 + u * (x : ℂ) + (x : ℂ) ^ 2 - 1 = u * (u + (x : ℂ)) + (x : ℂ) ^ 2 - 1 by ring,
    show u ^ 2 - u * (x : ℂ) + (x : ℂ) ^ 2 - 1 = u * (u - (x : ℂ)) + (x : ℂ) ^ 2 - 1 by ring]
  field_simp [h2q_ne, q1_ne', q2_ne', p5_ne, p6_ne, hx_sq]
  ring

/-- Normalized derivative relation `-q * F'(x) = -(1/q) * (3x^2 - 1) log x / (1 + h^2 g(x)^2)` on
$(0, 1)$ for $u \in \mathrm{blockDomain}$, where $q = u(1 - u^2)$ and $h = i / q$. -/
theorem neg_mul_deriv_antiderivF {u : ℂ} (hu : u ∈ blockDomain) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    -(u * (1 - u ^ 2)) * deriv (antiderivF u) x =
      -(1 / (u * (1 - u ^ 2))) * (((3 * x ^ 2 - 1) * Real.log x : ℝ) : ℂ) /
        (1 + (Complex.I / (u * (1 - u ^ 2))) ^ 2 * (cubicProfile x : ℂ) ^ 2) := by
  rw [(hasDerivAt_antiderivF hu hx).deriv]
  obtain ⟨_, _, hq_ne⟩ := blockDomain_q_ne_zero hu
  have hden_ne : 1 + (Complex.I / (u * (1 - u ^ 2))) ^ 2 * (cubicProfile x : ℂ) ^ 2 ≠ 0 :=
    (mem_nonsingularDomainOmega_iff_forall_ne_zero _).mp
      (div_cubicProfile_mem_nonsingularDomainOmega_of_im_ne_zero hu.1.ne') x ⟨hx.1.le, hx.2.le⟩
  field_simp [hq_ne, hden_ne]

/-- Endpoint evaluation of the normalized first sextic integral: for $u \in \mathrm{blockDomain}$,
$-w_1\bigl(i / (u(1 - u^2))\bigr) / (u(1 - u^2)) = K(u)$. -/
theorem neg_sexticIntegralW1_div_eq_blockK {u : ℂ} (hu : u ∈ blockDomain) :
    -sexticIntegralW1 (Complex.I / (u * (1 - u ^ 2))) / (u * (1 - u ^ 2)) = blockK u := by
  obtain ⟨_, _, _, _, _, hk1, hk2, hk3, hk4, hk5, hk6⟩ := blockDomain_slit_basic hu
  have hk1' : 1 - 2 / (u - radR u) ∈ Complex.slitPlane := by
    simpa [sub_eq_add_neg, add_comm] using hk1
  have hk2' : 1 - (-2 / (u - radR u)) ∈ Complex.slitPlane := by
    convert hk2 using 2; rw [neg_div, ← div_neg]; congr 1; ring
  have hk3' : 1 - (-2 / (u + radR u)) ∈ Complex.slitPlane := by simpa [add_comm] using hk3
  have hk4' : 1 - 2 / (u + radR u) ∈ Complex.slitPlane := by simpa [add_comm] using hk4
  obtain ⟨_, _, hq_ne⟩ := blockDomain_q_ne_zero hu
  have hh_omega : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      1 + (Complex.I / (u * (1 - u ^ 2))) ^ 2 * (cubicProfile x : ℂ) ^ 2 ≠ 0 :=
    (mem_nonsingularDomainOmega_iff_forall_ne_zero _).mp
      (div_cubicProfile_mem_nonsingularDomainOmega_of_im_ne_zero hu.1.ne')
  have hlim0 : Tendsto (antiderivF u) (𝓝[>] 0) (𝓝 0) := by
    rw [show antiderivF u = fun t : ℝ ↦
        (1 / (2 * u - 2 * u ^ 3)) *
          (dilogLogPair (-2 / (u - radR u)) t - dilogLogPair (2 / (u - radR u)) t +
            dilogLogPair (-2 / (u + radR u)) t - dilogLogPair (2 / (u + radR u)) t -
            dilogLogPair (-1 / u) t + dilogLogPair (1 / u) t) from
      funext (antiderivF_eq_pairs hu)]
    simpa using tendsto_const_nhds.mul
      ((((((tendsto_dilogLogPair_zero.sub tendsto_dilogLogPair_zero).add
        tendsto_dilogLogPair_zero).sub tendsto_dilogLogPair_zero).sub
        tendsto_dilogLogPair_zero).add tendsto_dilogLogPair_zero))
  have hlim1 : Tendsto (antiderivF u) (𝓝[<] 1)
      (𝓝 ((1 / (2 * u - 2 * u ^ 3)) *
        (polylog 2 (-2 / (u - radR u)) - polylog 2 (2 / (u - radR u)) +
          polylog 2 (-2 / (u + radR u)) - polylog 2 (2 / (u + radR u)) -
          polylog 2 (-1 / u) + polylog 2 (1 / u)))) := by
    rw [show antiderivF u = fun t : ℝ ↦
        (1 / (2 * u - 2 * u ^ 3)) *
          (dilogLogPair (-2 / (u - radR u)) t - dilogLogPair (2 / (u - radR u)) t +
            dilogLogPair (-2 / (u + radR u)) t - dilogLogPair (2 / (u + radR u)) t -
            dilogLogPair (-1 / u) t + dilogLogPair (1 / u) t) from
      funext (antiderivF_eq_pairs hu)]
    exact tendsto_const_nhds.mul
      ((((((tendsto_dilogLogPair_one hk2').sub (tendsto_dilogLogPair_one hk1')).add
        (tendsto_dilogLogPair_one hk3')).sub (tendsto_dilogLogPair_one hk4')).sub
        (tendsto_dilogLogPair_one hk5)).add (tendsto_dilogLogPair_one hk6))
  have hint : IntervalIntegrable
      (fun x : ℝ ↦
        (((3 * x ^ 2 - 1) * Real.log x : ℝ) : ℂ) /
          ((u * (1 - u ^ 2)) ^ 2 *
            (1 + (Complex.I / (u * (1 - u ^ 2))) ^ 2 * (cubicProfile x : ℂ) ^ 2)))
      volume 0 1 := by
    refine ((intervalIntegrable_sexticIntegralW1 hh_omega).const_mul
      ((1 / (u * (1 - u ^ 2)) ^ 2 : ℂ))).congr_ae ?_
    filter_upwards with x
    field_simp [hq_ne]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
    (fun x hx ↦ hasDerivAt_antiderivF hu hx) hint hlim0 hlim1
  have hint_eq : ∫ x : ℝ in (0 : ℝ)..1,
      (((3 * x ^ 2 - 1) * Real.log x : ℝ) : ℂ) /
        ((u * (1 - u ^ 2)) ^ 2 *
          (1 + (Complex.I / (u * (1 - u ^ 2))) ^ 2 * (cubicProfile x : ℂ) ^ 2)) =
      (1 / (u * (1 - u ^ 2)) ^ 2) * sexticIntegralW1 (Complex.I / (u * (1 - u ^ 2))) := by
    rw [sexticIntegralW1_def, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    field_simp [hq_ne]
  rw [hint_eq, sub_zero] at hftc
  have h2q : 2 * u - 2 * u ^ 3 = 2 * (u * (1 - u ^ 2)) := by ring
  rw [h2q] at hftc
  have hw1_div : -sexticIntegralW1 (Complex.I / (u * (1 - u ^ 2))) / (u * (1 - u ^ 2)) =
      -(u * (1 - u ^ 2)) * ((1 / (u * (1 - u ^ 2)) ^ 2) *
        sexticIntegralW1 (Complex.I / (u * (1 - u ^ 2)))) := by
    field_simp [hq_ne]
  rw [hw1_div, hftc, blockK_def]
  rw [show (-2 : ℂ) / (u - radR u) = 2 / (radR u - u) by rw [neg_div, ← div_neg]; congr 1; ring,
    show (2 : ℂ) / (u - radR u) = 2 / (-radR u + u) by congr 1; ring,
    show (-2 : ℂ) / (u + radR u) = -2 / (radR u + u) by congr 1; ring,
    show (2 : ℂ) / (u + radR u) = 2 / (radR u + u) by congr 1; ring]
  field_simp [hq_ne]; ring

end Papers.arxiv_2608_23792
