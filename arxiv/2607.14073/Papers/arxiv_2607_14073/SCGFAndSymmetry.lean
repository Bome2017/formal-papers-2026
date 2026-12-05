module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandeep Jangid, Soumyabrata Saha, Kapil
   Sharma, Jitendra Kethepalli, Benjamin Guiselin, Jacopo De Nardis, Tridib Sadhu, "An exactly
   solvable macroscopic fluctuation theory of single-file diffusion", arXiv:2607.14073 (v1),
   https://arxiv.org/abs/2607.14073. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FunctionSpace.QuadraticNFunction
public import Papers.arxiv_2607_14073.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntegralEqImproper

/-!
# Scaled Cumulant-Generating Functions and Fluctuation Symmetries

Point-particle local-height SCGFs $\chi_{\mathcal{A}}$ and $\chi_{\mathcal{Q}}$, improper-integral
differentiability and exact partial derivatives, saddle-point and Legendre-transform reductions
(`realConvexConjugate` and `TauCeti.fenchelConjugate`), hard-rod GCEMS constants $c_0, c_1$,
and pointwise, critical-point, critical-value, and Legendre-conjugate fluctuation symmetries.

## Main declarations

- `chiAnnealed`, `chiQuenchedIntegrand`, `chiQuenched`, `integrableOn_log_one_add_erfcHalf`:
  annealed and quenched local-height SCGFs and kernel integrability.
- `hasDerivAt_chiAnnealed_xi`, `hasDerivAt_chiAnnealed_B`, `hasDerivAt_chiQuenched_xi`,
  `hasDerivAt_chiQuenched_B`, `chiQuenched_uniform_eq`,
  `existsUnique_chiQuenched_hasDerivAt_B_zero`: partial derivatives, uniform translation
  invariance, and unique $B$-saddle existence.
- `localHeightTrial`, `tracerTrial`, `currentTrial`, `tracerFourVarTrial`,
  `tracerFourVarTrial_critical_iff`: trial functionals and four-variable saddle reduction.
- `tracerAnnealedLDF`, `muAnnealedTracer`, `muAnnealedTracer_eq_sSup_sInf`,
  `bddAbove_tracerAnnealedLDF_iff`, `coe_muAnnealedTracer_eq_fenchelConjugate`: exact minimax and
  Legendre-conjugate characterization on $[-\bar{r}_-, \bar{r}_+]$.
- `gcemsConstant_hardRod_zero`, `gcemsConstant_hardRod_one`, `localHeightTrial_gcems_symm`,
  `currentTrial_gcems_symm`, `tracerTrial_gcems_symm`,
  `sSup_criticalValues_localHeight_gcems_symm`, `sSup_criticalValues_current_gcems_symm`,
  `muAnnealedTracer_gcems_symm`, `hardRod_gcems_domain_witness`: GCEMS constants and symmetries.

## Source correspondence

- `arXiv:2607.14073v1` (`letter.tex`, Eqs. (2)--(5), (E.1)--(E.3), (E.9)--(E.10);
  `supplement.tex`, Section 2).

## Formalization notes

None in this module; see `Papers/arxiv_2607_14073/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2607_14073

open MeasureTheory Set Filter Topology Real PaperLib.Analysis.FunctionSpace
open scoped Interval

/-! ## Point-Particle Local-Height SCGFs & Partial Derivatives -/

/-- Annealed point-particle local-height SCGF
$\chi_{\mathcal{A}}(\xi, B) = \bar{r}_-(\mathrm{e}^B - 1)\int_\xi^\infty H(u)\,\mathrm{d}u +
\bar{r}_+(\mathrm{e}^{-B} - 1)\int_{-\xi}^\infty H(u)\,\mathrm{d}u$ (`letter.tex`, Eq. (3a)). -/
def chiAnnealed (rMinus rPlus ξ B : ℝ) : ℝ :=
  rMinus * (Real.exp B - 1) * erfcHalfTail ξ +
    rPlus * (Real.exp (-B) - 1) * erfcHalfTail (-ξ)

theorem chiAnnealed_def (rMinus rPlus ξ B : ℝ) :
    chiAnnealed rMinus rPlus ξ B =
      rMinus * (Real.exp B - 1) * erfcHalfTail ξ +
        rPlus * (Real.exp (-B) - 1) * erfcHalfTail (-ξ) := by
  rw [chiAnnealed]

@[simp]
theorem chiAnnealed_zero_B (rMinus rPlus ξ : ℝ) : chiAnnealed rMinus rPlus ξ 0 = 0 := by
  simp [chiAnnealed_def]

@[simp]
theorem chiAnnealed_zero_dens (ξ B : ℝ) : chiAnnealed 0 0 ξ B = 0 := by
  simp [chiAnnealed_def]

/-- Exact $\xi$-partial derivative of $\chi_{\mathcal{A}}(\xi, B)$. -/
theorem hasDerivAt_chiAnnealed_xi (rMinus rPlus ξ B : ℝ) :
    HasDerivAt (fun x ↦ chiAnnealed rMinus rPlus x B)
      (-rMinus * (Real.exp B - 1) * erfcHalf ξ +
        rPlus * (Real.exp (-B) - 1) * erfcHalf (-ξ)) ξ := by
  have h1 := (hasDerivAt_erfcHalfTail ξ).const_mul (rMinus * (Real.exp B - 1))
  have h2 := ((hasDerivAt_erfcHalfTail (-ξ)).comp ξ (hasDerivAt_neg ξ)).const_mul
    (rPlus * (Real.exp (-B) - 1))
  refine ((h1.add h2).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)).congr_deriv
    (by ring)
  dsimp; rw [chiAnnealed_def]

/-- Exact $B$-partial derivative of $\chi_{\mathcal{A}}(\xi, B)$. -/
theorem hasDerivAt_chiAnnealed_B (rMinus rPlus ξ B : ℝ) :
    HasDerivAt (fun b ↦ chiAnnealed rMinus rPlus ξ b)
      (rMinus * Real.exp B * erfcHalfTail ξ -
        rPlus * Real.exp (-B) * erfcHalfTail (-ξ)) B := by
  have h1 := (((Real.hasDerivAt_exp B).sub_const 1).const_mul rMinus).mul_const (erfcHalfTail ξ)
  have h2 := ((((Real.hasDerivAt_exp (-B)).comp B (hasDerivAt_neg B)).sub_const 1).const_mul
    rPlus).mul_const (erfcHalfTail (-ξ))
  refine ((h1.add h2).congr_of_eventuallyEq (Eventually.of_forall fun b ↦ ?_)).congr_deriv
    (by ring)
  dsimp; rw [chiAnnealed_def]

/-- Logarithmic kernel $\ln(1 + (\mathrm{e}^B - 1)H(u))$ in the quenched local-height SCGF
(`letter.tex`, Eq. (3b)). -/
def chiQuenchedIntegrand (B u : ℝ) : ℝ :=
  Real.log (1 + (Real.exp B - 1) * erfcHalf u)

theorem chiQuenchedIntegrand_def (B u : ℝ) :
    chiQuenchedIntegrand B u = Real.log (1 + (Real.exp B - 1) * erfcHalf u) := by
  rw [chiQuenchedIntegrand]

@[simp]
theorem chiQuenchedIntegrand_zero (u : ℝ) : chiQuenchedIntegrand 0 u = 0 := by
  simp [chiQuenchedIntegrand_def]

theorem min_exp_one_le_one_add_exp_sub_one_mul_erfcHalf (B u : ℝ) :
    min (Real.exp B) 1 ≤ 1 + (Real.exp B - 1) * erfcHalf u := by
  have ha := mul_le_mul_of_nonneg_right (min_le_right (Real.exp B) 1)
    (sub_nonneg.mpr (erfcHalf_le_one u))
  have hb := mul_le_mul_of_nonneg_right (min_le_left (Real.exp B) 1) (erfcHalf_nonneg u)
  linarith

theorem one_add_exp_sub_one_mul_erfcHalf_pos (B u : ℝ) :
    0 < 1 + (Real.exp B - 1) * erfcHalf u :=
  lt_of_lt_of_le (lt_min (Real.exp_pos B) zero_lt_one)
    (min_exp_one_le_one_add_exp_sub_one_mul_erfcHalf B u)

/-- Uniform Gaussian-tail domination bound $|\ln(1 + (\mathrm{e}^B - 1)H(u))| \le
(\mathrm{e}^{|B|} - 1)H(u)$. -/
theorem abs_chiQuenchedIntegrand_le (B u : ℝ) :
    |chiQuenchedIntegrand B u| ≤ (Real.exp |B| - 1) * erfcHalf u := by
  rw [chiQuenchedIntegrand_def]
  have hpos := one_add_exp_sub_one_mul_erfcHalf_pos B u
  have hH0 := erfcHalf_nonneg u
  rcases le_or_gt 0 B with hB | hB
  · have hge : 1 ≤ 1 + (Real.exp B - 1) * erfcHalf u := by
      linarith [mul_nonneg (sub_nonneg.mpr (Real.one_le_exp hB)) hH0]
    rw [abs_of_nonneg (Real.log_nonneg hge), abs_of_nonneg hB]
    linarith [Real.log_le_sub_one_of_pos hpos]
  · have hexp_lt : Real.exp B < 1 := Real.exp_lt_one_iff.mpr hB
    have hle1 : 1 + (Real.exp B - 1) * erfcHalf u ≤ 1 := by
      linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hexp_lt.le) hH0]
    rw [abs_of_nonpos (Real.log_nonpos hpos.le hle1), abs_of_neg hB, ← Real.log_inv]
    have hinv_le := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    have hmin : Real.exp B ≤ 1 + (Real.exp B - 1) * erfcHalf u := by
      simpa [min_eq_left hexp_lt.le] using min_exp_one_le_one_add_exp_sub_one_mul_erfcHalf B u
    have hdiff_eq : (1 + (Real.exp B - 1) * erfcHalf u)⁻¹ - 1 =
        (1 - Real.exp B) * erfcHalf u / (1 + (Real.exp B - 1) * erfcHalf u) := by
      field_simp [hpos.ne']; ring
    have hdiv_le := div_le_div_of_nonneg_left
      (mul_nonneg (sub_nonneg.mpr hexp_lt.le) hH0) (Real.exp_pos B) hmin
    have hrhs : (1 - Real.exp B) * erfcHalf u / Real.exp B = (Real.exp (-B) - 1) * erfcHalf u := by
      rw [Real.exp_neg]; field_simp [(Real.exp_pos B).ne']
    linarith

@[fun_prop]
theorem continuous_chiQuenchedIntegrand (B : ℝ) : Continuous (chiQuenchedIntegrand B) := by
  rw [funext (chiQuenchedIntegrand_def B)]
  exact Continuous.log (by fun_prop) fun u ↦ (one_add_exp_sub_one_mul_erfcHalf_pos B u).ne'

theorem integrableOn_chiQuenchedIntegrand (B ξ : ℝ) :
    IntegrableOn (chiQuenchedIntegrand B) (Ioi ξ) := by
  refine ((integrableOn_erfcHalf_Ioi ξ).const_mul (Real.exp |B| - 1)).mono'
    (continuous_chiQuenchedIntegrand B).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
  simpa [Real.norm_eq_abs] using abs_chiQuenchedIntegrand_le B u

/-- Improper integrability of $\ln(1 + (\mathrm{e}^B - 1)H(u))$ on $(\xi, \infty)$. -/
theorem integrableOn_log_one_add_erfcHalf (B ξ : ℝ) :
    IntegrableOn (fun u ↦ Real.log (1 + (Real.exp B - 1) * erfcHalf u)) (Ioi ξ) := by
  simpa only [← chiQuenchedIntegrand_def] using integrableOn_chiQuenchedIntegrand B ξ

/-- Quenched point-particle local-height SCGF
$\chi_{\mathcal{Q}}(\xi, B) = \bar{r}_-\int_\xi^\infty \ln(1 + (\mathrm{e}^B - 1)H(u))\,\mathrm{d}u
+ \bar{r}_+\int_{-\xi}^\infty \ln(1 + (\mathrm{e}^{-B} - 1)H(u))\,\mathrm{d}u$ (`letter.tex`,
Eq. (3b)). -/
def chiQuenched (rMinus rPlus ξ B : ℝ) : ℝ :=
  rMinus * (∫ u in Ioi ξ, chiQuenchedIntegrand B u) +
    rPlus * (∫ u in Ioi (-ξ), chiQuenchedIntegrand (-B) u)

theorem chiQuenched_def (rMinus rPlus ξ B : ℝ) :
    chiQuenched rMinus rPlus ξ B =
      rMinus * (∫ u in Ioi ξ, chiQuenchedIntegrand B u) +
        rPlus * (∫ u in Ioi (-ξ), chiQuenchedIntegrand (-B) u) := by
  rw [chiQuenched]

theorem chiQuenched_eq (rMinus rPlus ξ B : ℝ) :
    chiQuenched rMinus rPlus ξ B =
      rMinus * (∫ u in Ioi ξ, Real.log (1 + (Real.exp B - 1) * erfcHalf u)) +
        rPlus * (∫ u in Ioi (-ξ), Real.log (1 + (Real.exp (-B) - 1) * erfcHalf u)) := by
  rw [chiQuenched_def]; simp_rw [chiQuenchedIntegrand_def]

@[simp]
theorem chiQuenched_zero_B (rMinus rPlus ξ : ℝ) : chiQuenched rMinus rPlus ξ 0 = 0 := by
  simp [chiQuenched_def]

/-- Exact $\xi$-partial derivative of $\chi_{\mathcal{Q}}(\xi, B)$. -/
theorem hasDerivAt_chiQuenched_xi (rMinus rPlus ξ B : ℝ) :
    HasDerivAt (fun x ↦ chiQuenched rMinus rPlus x B)
      (-rMinus * chiQuenchedIntegrand B ξ + rPlus * chiQuenchedIntegrand (-B) (-ξ)) ξ := by
  have hd1 := ((integrableOn_chiQuenchedIntegrand B (ξ - 1)).hasDerivAt_integral_Ioi
    (continuous_chiQuenchedIntegrand B).continuousAt (by linarith : ξ - 1 < ξ)).const_mul rMinus
  have hd2 := (((integrableOn_chiQuenchedIntegrand (-B) (-ξ - 1)).hasDerivAt_integral_Ioi
    (continuous_chiQuenchedIntegrand (-B)).continuousAt
    (by linarith : -ξ - 1 < -ξ)).comp ξ (hasDerivAt_neg ξ)).const_mul rPlus
  refine ((hd1.add hd2).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)).congr_deriv
    (by ring)
  dsimp; rw [chiQuenched_def]

private lemma norm_exp_mul_erfcHalf_div_le (B b u : ℝ) (hb : b ∈ Metric.ball B 1) :
    ‖Real.exp b * erfcHalf u / (1 + (Real.exp b - 1) * erfcHalf u)‖ ≤
      Real.exp (2 * (|B| + 1)) * erfcHalf u := by
  have hb_abs : |b| ≤ |B| + 1 := by
    have hdist : |b - B| < 1 := Real.dist_eq b B ▸ Metric.mem_ball.mp hb
    linarith [abs_sub_abs_le_abs_sub b B]
  have hlow : Real.exp (-(|B| + 1)) ≤ 1 + (Real.exp b - 1) * erfcHalf u :=
    le_trans (le_min (Real.exp_le_exp.mpr (by linarith [neg_le_abs b]))
      (Real.exp_le_one_iff.mpr (by linarith [abs_nonneg B])))
      (min_exp_one_le_one_add_exp_sub_one_mul_erfcHalf b u)
  have hupp : Real.exp b ≤ Real.exp (|B| + 1) :=
    Real.exp_le_exp.mpr (le_trans (le_abs_self b) hb_abs)
  rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (Real.exp_pos b).le (erfcHalf_nonneg u))
    (one_add_exp_sub_one_mul_erfcHalf_pos b u).le)]
  calc Real.exp b * erfcHalf u / (1 + (Real.exp b - 1) * erfcHalf u)
      ≤ Real.exp (|B| + 1) * erfcHalf u / Real.exp (-(|B| + 1)) :=
        div_le_div₀ (mul_nonneg (Real.exp_pos _).le (erfcHalf_nonneg u))
          (mul_le_mul_of_nonneg_right hupp (erfcHalf_nonneg u)) (Real.exp_pos _) hlow
    _ = Real.exp (2 * (|B| + 1)) * erfcHalf u := by
        rw [Real.exp_neg, div_inv_eq_mul, mul_right_comm, ← Real.exp_add]; ring_nf

theorem integrableOn_erfcHalf_div_one_add (B ξ : ℝ) :
    IntegrableOn (fun u ↦ erfcHalf u / (1 + (Real.exp B - 1) * erfcHalf u)) (Ioi ξ) := by
  have hmin : 0 < min (Real.exp B) 1 := lt_min (Real.exp_pos B) zero_lt_one
  refine ((integrableOn_erfcHalf_Ioi ξ).const_mul (min (Real.exp B) 1)⁻¹).mono'
    (Continuous.aestronglyMeasurable (continuous_erfcHalf.div (by fun_prop)
      fun u ↦ (one_add_exp_sub_one_mul_erfcHalf_pos B u).ne')) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
  rw [Real.norm_of_nonneg (div_nonneg (erfcHalf_nonneg u)
    (one_add_exp_sub_one_mul_erfcHalf_pos B u).le), div_eq_mul_inv, mul_comm (erfcHalf u)]
  exact mul_le_mul_of_nonneg_right
    (inv_anti₀ hmin (min_exp_one_le_one_add_exp_sub_one_mul_erfcHalf B u)) (erfcHalf_nonneg u)

private lemma integrableOn_exp_mul_erfcHalf_div (B ξ : ℝ) :
    IntegrableOn (fun u ↦ Real.exp B * erfcHalf u / (1 + (Real.exp B - 1) * erfcHalf u))
      (Ioi ξ) := by
  have h : IntegrableOn
      (fun u ↦ Real.exp B * (erfcHalf u / (1 + (Real.exp B - 1) * erfcHalf u))) (Ioi ξ) :=
    (integrableOn_erfcHalf_div_one_add B ξ).const_mul (Real.exp B)
  simpa only [mul_div_assoc] using h

private lemma hasDerivAt_integral_chiQuenchedIntegrand_B (ξ B : ℝ) :
    HasDerivAt (fun b ↦ ∫ u in Ioi ξ, chiQuenchedIntegrand b u)
      (Real.exp B * (∫ u in Ioi ξ, erfcHalf u / (1 + (Real.exp B - 1) * erfcHalf u))) B := by
  let F' : ℝ → ℝ → ℝ := fun b u ↦
    Real.exp b * erfcHalf u / (1 + (Real.exp b - 1) * erfcHalf u)
  have hmeas' : AEStronglyMeasurable (F' B) (volume.restrict (Ioi ξ)) :=
    Continuous.aestronglyMeasurable ((continuous_const.mul continuous_erfcHalf).div (by fun_prop)
      fun u ↦ (one_add_exp_sub_one_mul_erfcHalf_pos B u).ne')
  have hdiff : ∀ᵐ u ∂(volume.restrict (Ioi ξ)),
      ∀ b ∈ Metric.ball B 1, HasDerivAt (fun t ↦ chiQuenchedIntegrand t u) (F' b u) b := by
    filter_upwards with u b _
    have hd := ((((Real.hasDerivAt_exp b).sub_const 1).mul_const (erfcHalf u)).const_add 1).log
      (one_add_exp_sub_one_mul_erfcHalf_pos b u).ne'
    exact hd.congr_of_eventuallyEq (Eventually.of_forall fun t ↦
      (chiQuenchedIntegrand_def t u).symm)
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds B zero_lt_one)
    (Eventually.of_forall fun b ↦ (continuous_chiQuenchedIntegrand b).aestronglyMeasurable)
    (integrableOn_chiQuenchedIntegrand B ξ) hmeas'
    (Eventually.of_forall fun u b hb ↦ norm_exp_mul_erfcHalf_div_le B b u hb)
    ((integrableOn_erfcHalf_Ioi ξ).const_mul _) hdiff).2
  refine hmain.congr_deriv ?_
  dsimp [F']; simp_rw [mul_div_assoc]; rw [integral_const_mul]

/-- Exact $B$-partial derivative of $\chi_{\mathcal{Q}}(\xi, B)$ (`letter.tex`, Eq. (3b)). -/
theorem hasDerivAt_chiQuenched_B (rMinus rPlus ξ B : ℝ) :
    HasDerivAt (fun b ↦ chiQuenched rMinus rPlus ξ b)
      (rMinus * Real.exp B *
          (∫ u in Ioi ξ, erfcHalf u / (1 + (Real.exp B - 1) * erfcHalf u)) -
        rPlus * Real.exp (-B) *
          (∫ u in Ioi (-ξ), erfcHalf u / (1 + (Real.exp (-B) - 1) * erfcHalf u))) B := by
  have h1 := (hasDerivAt_integral_chiQuenchedIntegrand_B ξ B).const_mul rMinus
  have h2 := ((hasDerivAt_integral_chiQuenchedIntegrand_B (-ξ) (-B)).comp B
    (hasDerivAt_neg B)).const_mul rPlus
  refine ((h1.add h2).congr_of_eventuallyEq (Eventually.of_forall fun b ↦ ?_)).congr_deriv
    (by ring)
  dsimp; rw [chiQuenched_def]

/-- Translation invariance of the uniform quenched local-height SCGF:
$\chi_{\mathcal{Q}}(r, r, \xi, B) = -r\,\xi\,B + \chi_{\mathcal{Q}}(r, r, 0, B)$. -/
theorem chiQuenched_uniform_eq (r ξ B : ℝ) :
    chiQuenched r r ξ B = -r * ξ * B + chiQuenched r r 0 B := by
  let f : ℝ → ℝ := fun x ↦ chiQuenched r r x B + r * x * B
  have hdiff : ∀ x : ℝ, HasDerivAt f 0 x := fun x ↦ by
    have hd1 := hasDerivAt_chiQuenched_xi r r x B
    have hd2 : HasDerivAt (fun t ↦ r * t * B) (r * 1 * B) x :=
      ((hasDerivAt_id x).const_mul r).mul_const B
    have hlog : chiQuenchedIntegrand (-B) (-x) = -B + chiQuenchedIntegrand B x := by
      rw [chiQuenchedIntegrand_def, chiQuenchedIntegrand_def, erfcHalf_neg]
      have hfac : 1 + (Real.exp (-B) - 1) * (1 - erfcHalf x) =
          Real.exp (-B) * (1 + (Real.exp B - 1) * erfcHalf x) := by
        rw [Real.exp_neg]; field_simp [(Real.exp_pos B).ne']; ring
      rw [hfac, Real.log_mul (Real.exp_pos (-B)).ne'
        (one_add_exp_sub_one_mul_erfcHalf_pos B x).ne', Real.log_exp]
    exact (hd1.add hd2).congr_deriv (by rw [hlog]; ring)
  have hconst := is_const_of_deriv_eq_zero (fun x ↦ (hdiff x).differentiableAt)
    (fun x ↦ (hdiff x).deriv) ξ 0
  dsimp [f] at hconst; linarith

/-- Strict monotonicity of $\partial_B \chi_{\mathcal{Q}}(\xi, B)$ in $B$ whenever
$\bar{r}_- > 0$ or $\bar{r}_+ > 0$. -/
theorem strictMono_chiQuenched_deriv_B {rMinus rPlus : ℝ} (hm : 0 ≤ rMinus) (hp : 0 ≤ rPlus)
    (hne : 0 < rMinus ∨ 0 < rPlus) (ξ : ℝ) :
    StrictMono (fun B : ℝ ↦
      rMinus * Real.exp B * (∫ u in Ioi ξ, erfcHalf u / (1 + (Real.exp B - 1) * erfcHalf u)) -
        rPlus * Real.exp (-B) *
          (∫ u in Ioi (-ξ), erfcHalf u / (1 + (Real.exp (-B) - 1) * erfcHalf u))) := by
  let g : ℝ → ℝ → ℝ := fun B u ↦
    Real.exp B * erfcHalf u / (1 + (Real.exp B - 1) * erfcHalf u)
  have hg_lt : ∀ {B₁ B₂ u : ℝ}, B₁ < B₂ → g B₁ u < g B₂ u := fun {B₁ B₂ u} hB ↦ by
    dsimp [g]; rw [div_lt_div_iff₀ (one_add_exp_sub_one_mul_erfcHalf_pos B₁ u)
      (one_add_exp_sub_one_mul_erfcHalf_pos B₂ u)]
    nlinarith [mul_pos (mul_pos (erfcHalf_pos u) (sub_pos.mpr (erfcHalf_lt_one u)))
      (sub_pos.mpr (Real.exp_lt_exp.mpr hB))]
  have hint_lt : ∀ {B₁ B₂ x : ℝ}, B₁ < B₂ → (∫ u in Ioi x, g B₁ u) < ∫ u in Ioi x, g B₂ u :=
    fun {B₁ B₂ x} hB ↦ by
    have hi1 := integrableOn_exp_mul_erfcHalf_div B₁ x
    have hi2 := integrableOn_exp_mul_erfcHalf_div B₂ x
    have hpos_int : 0 < ∫ u in Ioi x, (g B₂ u - g B₁ u) := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae
        (Eventually.of_forall fun u ↦ sub_nonneg.mpr (hg_lt hB).le) (hi2.sub hi1)]
      have hsupp : Function.support (fun u ↦ g B₂ u - g B₁ u) ∩ Ioi x = Ioi x := by
        ext u; simp [(sub_pos.mpr (hg_lt hB)).ne']
      rw [hsupp, Real.volume_Ioi]; exact ENNReal.zero_lt_top
    rw [integral_sub hi2 hi1] at hpos_int; linarith
  intro B₁ B₂ hB
  have heq : ∀ r x B : ℝ, r * Real.exp B *
      (∫ u in Ioi x, erfcHalf u / (1 + (Real.exp B - 1) * erfcHalf u)) =
      r * (∫ u in Ioi x, g B u) := fun r x B ↦ by
    dsimp [g]; simp_rw [mul_div_assoc]; rw [integral_const_mul]; ring
  simp_rw [heq]
  rcases hne with hm_pos | hp_pos
  · linarith [mul_lt_mul_of_pos_left (hint_lt (x := ξ) hB) hm_pos,
      mul_le_mul_of_nonneg_left (hint_lt (x := -ξ) (neg_lt_neg hB)).le hp]
  · linarith [mul_le_mul_of_nonneg_left (hint_lt (x := ξ) hB).le hm,
      mul_lt_mul_of_pos_left (hint_lt (x := -ξ) (neg_lt_neg hB)) hp_pos]

private lemma continuous_chiQuenched_deriv_B_term (x : ℝ) :
    Continuous (fun B : ℝ ↦
      Real.exp B * (∫ u in Ioi x, erfcHalf u / (1 + (Real.exp B - 1) * erfcHalf u))) := by
  rw [continuous_iff_continuousAt]; intro B₀
  have hcont_int : ContinuousAt
      (fun B : ℝ ↦ ∫ u in Ioi x, Real.exp B * erfcHalf u / (1 + (Real.exp B - 1) * erfcHalf u))
      B₀ := by
    refine continuousAt_of_dominated (μ := volume.restrict (Ioi x))
      (bound := fun u ↦ Real.exp (2 * (|B₀| + 1)) * erfcHalf u)
      (Eventually.of_forall fun B ↦ Continuous.aestronglyMeasurable
        ((continuous_const.mul continuous_erfcHalf).div (by fun_prop)
          fun u ↦ (one_add_exp_sub_one_mul_erfcHalf_pos B u).ne'))
      ?_ ((integrableOn_erfcHalf_Ioi x).const_mul _) ?_
    · filter_upwards [Metric.ball_mem_nhds B₀ zero_lt_one] with B hB
      exact Eventually.of_forall fun u ↦ norm_exp_mul_erfcHalf_div_le B₀ B u hB
    · exact Eventually.of_forall fun u ↦ ((continuous_exp.mul continuous_const).div
        (continuous_const.add ((continuous_exp.sub continuous_const).mul continuous_const))
        fun B ↦ (one_add_exp_sub_one_mul_erfcHalf_pos B u).ne').continuousAt
  refine hcont_int.congr (Eventually.of_forall fun B ↦ ?_)
  simp_rw [mul_div_assoc]
  exact integral_const_mul (Real.exp B) fun u ↦
    erfcHalf u / (1 + (Real.exp B - 1) * erfcHalf u)

/-- Existence and uniqueness of the $B$-critical point of $\chi_{\mathcal{Q}}(\xi, B)$ whenever
$0 < \bar{r}_-$ and $0 < \bar{r}_+$. -/
theorem existsUnique_chiQuenched_hasDerivAt_B_zero {rMinus rPlus : ℝ}
    (hm : 0 < rMinus) (hp : 0 < rPlus) (ξ : ℝ) :
    ∃! B : ℝ, HasDerivAt (fun b ↦ chiQuenched rMinus rPlus ξ b) 0 B := by
  let g : ℝ → ℝ → ℝ := fun B x ↦
    Real.exp B * (∫ u in Ioi x, erfcHalf u / (1 + (Real.exp B - 1) * erfcHalf u))
  let dB : ℝ → ℝ := fun B ↦ rMinus * g B ξ - rPlus * g (-B) (-ξ)
  have hd_eq : ∀ B : ℝ, HasDerivAt (fun b ↦ chiQuenched rMinus rPlus ξ b) (dB B) B := fun B ↦ by
    simpa only [dB, g, mul_assoc] using hasDerivAt_chiQuenched_B rMinus rPlus ξ B
  have hmono : StrictMono dB := by
    simpa only [dB, g, mul_assoc] using strictMono_chiQuenched_deriv_B hm.le hp.le (Or.inl hm) ξ
  have hcont : Continuous dB :=
    (continuous_const.mul (continuous_chiQuenched_deriv_B_term ξ)).sub
      (continuous_const.mul ((continuous_chiQuenched_deriv_B_term (-ξ)).comp continuous_neg))
  have hpos_large : ∀ (a b x : ℝ), 0 < a → 0 < b → ∃ B₀ : ℝ, 0 ≤ B₀ ∧
      0 < a * g B₀ x - b * g (-B₀) (-x) := fun a b x ha hb ↦ by
    let C : ℝ := b * erfcHalfTail (-x) / (1 - erfcHalf (-x))
    have h1x : 0 < 1 - erfcHalf (-x) := sub_pos.mpr (erfcHalf_lt_one (-x))
    have hC_nn : 0 ≤ C := div_nonneg (mul_nonneg hb.le (erfcHalfTail_pos (-x)).le) h1x.le
    let L : ℝ := 2 * (C / a + 1)
    let B₀ : ℝ := max 0 (Real.log (1 / erfcHalf (x + L)))
    have hB₀ : 0 ≤ B₀ := le_max_left _ _
    have hexp_ge : 1 / erfcHalf (x + L) ≤ Real.exp B₀ := by
      rw [← Real.exp_log (one_div_pos.mpr (erfcHalf_pos (x + L)))]
      exact Real.exp_le_exp.mpr (le_max_right _ _)
    have h_low : L / 2 ≤ g B₀ x := by
      let F : ℝ → ℝ := fun u ↦ Real.exp B₀ * erfcHalf u / (1 + (Real.exp B₀ - 1) * erfcHalf u)
      have hF_int : IntegrableOn F (Ioi x) := integrableOn_exp_mul_erfcHalf_div B₀ x
      have h_le_on : ∀ u ∈ Ioo x (x + L), (1 / 2 : ℝ) ≤ F u := fun u hu ↦ by
        have hHu_ge : erfcHalf (x + L) ≤ erfcHalf u := strictAnti_erfcHalf.antitone hu.2.le
        have h1' : 1 ≤ Real.exp B₀ * erfcHalf (x + L) := by
          linarith [(div_le_iff₀ (erfcHalf_pos (x + L))).mp hexp_ge]
        have h1_le : 1 ≤ Real.exp B₀ * erfcHalf u := by
          linarith [mul_le_mul_of_nonneg_left hHu_ge (Real.exp_pos B₀).le]
        have hden_le : 1 + (Real.exp B₀ - 1) * erfcHalf u ≤ 2 * (Real.exp B₀ * erfcHalf u) := by
          linarith [sub_nonneg.mpr (erfcHalf_le_one u), erfcHalf_nonneg u]
        dsimp [F]; rw [le_div_iff₀ (one_add_exp_sub_one_mul_erfcHalf_pos B₀ u)]; linarith
      have hmono_int := setIntegral_mono_on (integrableOn_const (hs := by simp) :
          IntegrableOn (fun _ : ℝ ↦ (1 / 2 : ℝ)) (Ioo x (x + L)))
        (hF_int.mono_set Ioo_subset_Ioi_self) measurableSet_Ioo h_le_on
      have hset_le : ∫ u in Ioo x (x + L), F u ≤ ∫ u in Ioi x, F u :=
        setIntegral_mono_set hF_int (Eventually.of_forall fun u ↦ div_nonneg
          (mul_nonneg (Real.exp_pos B₀).le (erfcHalf_nonneg u))
          (one_add_exp_sub_one_mul_erfcHalf_pos B₀ u).le)
          (ae_of_all _ fun _ hx ↦ Ioo_subset_Ioi_self hx)
      have hL : 0 < L := by dsimp [L]; positivity
      have hval_const : ∫ _ in Ioo x (x + L), (1 / 2 : ℝ) = L / 2 := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (by linarith)]; ring
      have hg_eq : g B₀ x = ∫ u in Ioi x, F u := by
        dsimp [g, F]; simp_rw [mul_div_assoc]
        exact (integral_const_mul (Real.exp B₀) fun u ↦
          erfcHalf u / (1 + (Real.exp B₀ - 1) * erfcHalf u)).symm
      linarith
    have h_upp : b * g (-B₀) (-x) ≤ C := by
      have hint_le : (∫ u in Ioi (-x), erfcHalf u / (1 + (Real.exp (-B₀) - 1) * erfcHalf u)) ≤
          erfcHalfTail (-x) / (1 - erfcHalf (-x)) := by
        have h1 := setIntegral_mono_on (integrableOn_erfcHalf_div_one_add (-B₀) (-x))
          ((integrableOn_erfcHalf_Ioi (-x)).div_const _) measurableSet_Ioi fun u hu ↦ by
            have hHu := strictAnti_erfcHalf.antitone (mem_Ioi.mp hu).le
            have h0 := mul_nonneg (Real.exp_pos (-B₀)).le (erfcHalf_nonneg u)
            exact div_le_div_of_nonneg_left (erfcHalf_nonneg u) h1x (by linarith)
        rwa [integral_div, ← erfcHalfTail_def] at h1
      have hg_le := mul_le_mul (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hB₀)) hint_le
        (integral_nonneg fun u ↦ div_nonneg (erfcHalf_nonneg u)
          (one_add_exp_sub_one_mul_erfcHalf_pos (-B₀) u).le) zero_le_one
      have hc : b * g (-B₀) (-x) ≤ b * (erfcHalfTail (-x) / (1 - erfcHalf (-x))) := by
        dsimp [g]; nlinarith
      linarith [show b * (erfcHalfTail (-x) / (1 - erfcHalf (-x))) = C by dsimp [C]; ring]
    refine ⟨B₀, hB₀, ?_⟩
    have haL : C + a ≤ a * (L / 2) := by
      have : L / 2 = C / a + 1 := by dsimp [L]; ring
      rw [this, mul_add, mul_div_cancel₀ _ ha.ne', mul_one]
    linarith [mul_le_mul_of_nonneg_left h_low ha.le]
  obtain ⟨Bpos, hBpos_nn, hBpos⟩ := hpos_large rMinus rPlus ξ hm hp
  obtain ⟨Bneg, hBneg_nn, hBneg⟩ := hpos_large rPlus rMinus (-ξ) hp hm
  have hBneg_lt : dB (-Bneg) < 0 := by
    have : dB (-Bneg) = -(rPlus * g Bneg (-ξ) - rMinus * g (-Bneg) ξ) := by
      dsimp [dB]; simp only [neg_neg]; ring
    rw [neg_neg] at hBneg; linarith
  obtain ⟨B₀, _, hB₀⟩ := intermediate_value_Icc (by linarith : -Bneg ≤ Bpos) hcont.continuousOn
    ⟨hBneg_lt.le, hBpos.le⟩
  refine ⟨B₀, by simpa [hB₀] using hd_eq B₀, fun B hB ↦ ?_⟩
  exact hmono.injective ((hB.unique (hd_eq B)).symm.trans hB₀.symm)

/-! ## Trial Functionals, Saddle-Point Reductions & Legendre Transforms -/

/-- Local-height trial functional $(\xi - \zeta)B + \chi(\xi, \lambda - aB)$ (`letter.tex`,
Eq. (E.2)). -/
def localHeightTrial (χ : ℝ → ℝ → ℝ) (a ζ lam ξ B : ℝ) : ℝ :=
  (ξ - ζ) * B + χ ξ (lam - a * B)

theorem localHeightTrial_def (χ : ℝ → ℝ → ℝ) (a ζ lam ξ B : ℝ) :
    localHeightTrial χ a ζ lam ξ B = (ξ - ζ) * B + χ ξ (lam - a * B) := by
  rw [localHeightTrial]

/-- Tracer-position trial functional $\xi\lambda + \chi(\xi, B)$ (`letter.tex`, Eq. (2a)). -/
def tracerTrial (χ : ℝ → ℝ → ℝ) (lam ξ B : ℝ) : ℝ :=
  ξ * lam + χ ξ B

theorem tracerTrial_def (χ : ℝ → ℝ → ℝ) (lam ξ B : ℝ) :
    tracerTrial χ lam ξ B = ξ * lam + χ ξ B := by
  rw [tracerTrial]

/-- Integrated-current trial functional $\xi B + \chi(\xi, \lambda - aB)$ (`letter.tex`,
Eq. (2b)). -/
def currentTrial (χ : ℝ → ℝ → ℝ) (a lam ξ B : ℝ) : ℝ :=
  ξ * B + χ ξ (lam - a * B)

theorem currentTrial_def (χ : ℝ → ℝ → ℝ) (a lam ξ B : ℝ) :
    currentTrial χ a lam ξ B = ξ * B + χ ξ (lam - a * B) := by
  rw [currentTrial]

/-- Integrated-current trial agrees with the local-height trial at $\zeta = 0$ (`letter.tex`,
Eqs. (2b), (E.10)). -/
theorem currentTrial_eq_localHeightTrial_zero (χ : ℝ → ℝ → ℝ) (a lam ξ B : ℝ) :
    currentTrial χ a lam ξ B = localHeightTrial χ a 0 lam ξ B := by
  rw [currentTrial_def, localHeightTrial_def, sub_zero]

/-- Four-variable tracer Legendre-saddle objective $\Xi B + (\lambda - B)\zeta +
\chi(\Xi, \Lambda - aB)$ (`supplement.tex`, Eq. (35)). -/
def tracerFourVarTrial (χ : ℝ → ℝ → ℝ) (a lam ζ Ξ B Λ : ℝ) : ℝ :=
  Ξ * B + (lam - B) * ζ + χ Ξ (Λ - a * B)

theorem tracerFourVarTrial_def (χ : ℝ → ℝ → ℝ) (a lam ζ Ξ B Λ : ℝ) :
    tracerFourVarTrial χ a lam ζ Ξ B Λ = Ξ * B + (lam - B) * ζ + χ Ξ (Λ - a * B) := by
  rw [tracerFourVarTrial]

theorem tracerFourVarTrial_eq_add_localHeightTrial (χ : ℝ → ℝ → ℝ) (a lam ζ Ξ B Λ : ℝ) :
    tracerFourVarTrial χ a lam ζ Ξ B Λ = ζ * lam + localHeightTrial χ a ζ Λ Ξ B := by
  rw [tracerFourVarTrial_def, localHeightTrial_def]; ring

theorem hasDerivAt_tracerFourVarTrial_zeta (χ : ℝ → ℝ → ℝ) (a lam ζ Ξ B Λ : ℝ) :
    HasDerivAt (fun z ↦ tracerFourVarTrial χ a lam z Ξ B Λ) (lam - B) ζ := by
  have hd := (((hasDerivAt_id ζ).const_mul (lam - B)).const_add (Ξ * B)).add_const
    (χ Ξ (Λ - a * B))
  refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)).congr_deriv (by ring)
  dsimp; rw [tracerFourVarTrial_def]

theorem tracerFourVarTrial_at_lam (χ : ℝ → ℝ → ℝ) (a lam ζ Ξ Λ : ℝ) :
    tracerFourVarTrial χ a lam ζ Ξ lam Λ = tracerTrial χ lam Ξ (Λ - a * lam) := by
  rw [tracerFourVarTrial_def, tracerTrial_def]; ring

/-- Critical-point predicate for a two-variable objective $F(\xi, B)$ (`letter.tex`, Eq. (2)). -/
def IsCriticalPoint2 (F : ℝ → ℝ → ℝ) (ξ B : ℝ) : Prop :=
  HasDerivAt (fun x ↦ F x B) 0 ξ ∧ HasDerivAt (fun b ↦ F ξ b) 0 B

theorem isCriticalPoint2_def (F : ℝ → ℝ → ℝ) (ξ B : ℝ) :
    IsCriticalPoint2 F ξ B ↔
      HasDerivAt (fun x ↦ F x B) 0 ξ ∧ HasDerivAt (fun b ↦ F ξ b) 0 B := by
  rw [IsCriticalPoint2]

@[simp]
theorem isCriticalPoint2_iff (F : ℝ → ℝ → ℝ) (ξ B : ℝ) :
    IsCriticalPoint2 F ξ B ↔
      HasDerivAt (fun x ↦ F x B) 0 ξ ∧ HasDerivAt (fun b ↦ F ξ b) 0 B := by
  rw [isCriticalPoint2_def]

/-- Exact critical-point equivalence reducing the four-variable tracer Legendre-saddle problem to
`tracerTrial` (`supplement.tex`, Eqs. (35)--(38)). -/
theorem tracerFourVarTrial_critical_iff (χ : ℝ → ℝ → ℝ) (a lam ζ Ξ B Λ : ℝ) :
    (HasDerivAt (fun z ↦ tracerFourVarTrial χ a lam z Ξ B Λ) 0 ζ ∧
      HasDerivAt (fun x ↦ tracerFourVarTrial χ a lam ζ x B Λ) 0 Ξ ∧
      HasDerivAt (fun b ↦ tracerFourVarTrial χ a lam ζ Ξ b Λ) 0 B ∧
      HasDerivAt (fun l ↦ tracerFourVarTrial χ a lam ζ Ξ B l) 0 Λ) ↔
    (B = lam ∧ ζ = Ξ ∧ IsCriticalPoint2 (tracerTrial χ lam) Ξ (Λ - a * lam)) := by
  constructor
  · rintro ⟨hz, hx, hb, hl⟩
    have hB : B = lam := by
      linarith [hz.unique (hasDerivAt_tracerFourVarTrial_zeta χ a lam ζ Ξ B Λ)]
    subst hB
    have hχ_B : HasDerivAt (fun β ↦ χ Ξ β) 0 (Λ - a * B) := by
      have hl' : HasDerivAt (fun l ↦ χ Ξ (l - a * B)) 0 Λ := by
        refine ((hl.sub_const (Ξ * B + (B - B) * ζ)).congr_of_eventuallyEq
          (Eventually.of_forall fun l ↦ ?_)).congr_deriv (by ring)
        dsimp; rw [tracerFourVarTrial_def]; ring
      exact ((hl'.comp_of_eq (Λ - a * B) ((hasDerivAt_id _).add_const (a * B))
        (by simp)).congr_of_eventuallyEq (Eventually.of_forall fun β ↦ by
        dsimp; ring_nf)).congr_deriv (by ring)
    have hζ : ζ = Ξ := by
      have hlin := (((hasDerivAt_id B).const_mul Ξ).add
        (((hasDerivAt_const B B).sub (hasDerivAt_id B)).mul_const ζ)).congr_deriv
        (by ring : Ξ * 1 + (0 - 1) * ζ = Ξ - ζ)
      have hc := (hχ_B.comp B
        ((hasDerivAt_const B Λ).sub ((hasDerivAt_id B).const_mul a))).congr_deriv
        (by ring : 0 * (0 - a * 1) = 0)
      linarith [hb.unique ((hlin.add hc).congr_of_eventuallyEq
        (Eventually.of_forall fun b ↦ (tracerFourVarTrial_def χ a B ζ Ξ b Λ).symm))]
    have hx_tr : HasDerivAt (fun x ↦ tracerTrial χ B x (Λ - a * B)) 0 Ξ :=
      ((hx.sub_const ((B - B) * ζ)).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by
        dsimp; rw [tracerFourVarTrial_def, tracerTrial_def]; ring)).congr_deriv (by ring)
    have hb_tr : HasDerivAt (fun β ↦ tracerTrial χ B Ξ β) 0 (Λ - a * B) :=
      (hχ_B.const_add (Ξ * B)).congr_of_eventuallyEq
        (Eventually.of_forall fun β ↦ (tracerTrial_def χ B Ξ β).symm)
    exact ⟨rfl, hζ, (isCriticalPoint2_iff _ _ _).mpr ⟨hx_tr, hb_tr⟩⟩
  · rintro ⟨hB, hζ, hcrit⟩; subst B; subst ζ
    rcases (isCriticalPoint2_iff _ _ _).mp hcrit with ⟨hx_tr, hb_tr⟩
    have hχ_x : HasDerivAt (fun x ↦ χ x (Λ - a * lam)) (-lam) Ξ :=
      ((hx_tr.sub ((hasDerivAt_id Ξ).mul_const lam)).congr_of_eventuallyEq
        (Eventually.of_forall fun x ↦ by dsimp; rw [tracerTrial_def]; ring)).congr_deriv (by ring)
    have hχ_B : HasDerivAt (fun β ↦ χ Ξ β) 0 (Λ - a * lam) :=
      ((hb_tr.sub_const (Ξ * lam)).congr_of_eventuallyEq
        (Eventually.of_forall fun β ↦ by dsimp; rw [tracerTrial_def]; ring)).congr_deriv (by ring)
    refine ⟨by simpa [sub_self] using hasDerivAt_tracerFourVarTrial_zeta χ a lam Ξ Ξ lam Λ,
      (((((hasDerivAt_id Ξ).mul_const lam).add_const ((lam - lam) * Ξ)).add
        hχ_x).congr_of_eventuallyEq (Eventually.of_forall fun x ↦
          (tracerFourVarTrial_def χ a lam Ξ x lam Λ).symm)).congr_deriv (by ring),
      ?_, ?_⟩
    · have hlin := (((hasDerivAt_id lam).const_mul Ξ).add
        (((hasDerivAt_const lam lam).sub (hasDerivAt_id lam)).mul_const Ξ)).congr_deriv
        (by ring : Ξ * 1 + (0 - 1) * Ξ = 0)
      have hc := (hχ_B.comp lam ((hasDerivAt_const lam Λ).sub ((hasDerivAt_id lam).const_mul a)))
      exact ((hlin.add hc).congr_of_eventuallyEq
        (Eventually.of_forall fun b ↦ (tracerFourVarTrial_def χ a lam Ξ Ξ b Λ).symm)).congr_deriv
        (by ring)
    · exact (((hχ_B.comp Λ ((hasDerivAt_id Λ).sub_const (a * lam))).const_add
        (Ξ * lam + (lam - lam) * Ξ)).congr_of_eventuallyEq (Eventually.of_forall fun l ↦
          (tracerFourVarTrial_def χ a lam Ξ Ξ lam l).symm)).congr_deriv (by ring)

/-! ## Annealed Tracer LDF, Minimax & `realConvexConjugate` -/

/-- Annealed point-particle tracer LDF
$\phi_{\mathcal{A}}^{\mathrm{tp}}(\xi) = \big(\sqrt{\bar{r}_- T(\xi)} -
\sqrt{\bar{r}_+ T(-\xi)}\big)^2$ (`supplement.tex`, Eq. (31)). -/
def tracerAnnealedLDF (rMinus rPlus ξ : ℝ) : ℝ :=
  (Real.sqrt (rMinus * erfcHalfTail ξ) - Real.sqrt (rPlus * erfcHalfTail (-ξ))) ^ 2

theorem tracerAnnealedLDF_def (rMinus rPlus ξ : ℝ) :
    tracerAnnealedLDF rMinus rPlus ξ =
      (Real.sqrt (rMinus * erfcHalfTail ξ) - Real.sqrt (rPlus * erfcHalfTail (-ξ))) ^ 2 := by
  rw [tracerAnnealedLDF]

theorem tracerAnnealedLDF_nonneg (rMinus rPlus ξ : ℝ) : 0 ≤ tracerAnnealedLDF rMinus rPlus ξ := by
  rw [tracerAnnealedLDF_def]; positivity

private lemma tracerAnnealedLDF_swap (rMinus rPlus ξ : ℝ) :
    tracerAnnealedLDF rPlus rMinus (-ξ) = tracerAnnealedLDF rMinus rPlus ξ := by
  rw [tracerAnnealedLDF_def, tracerAnnealedLDF_def, neg_neg, sub_sq, sub_sq]; ring

/-- Global minimum of $B \mapsto \chi_{\mathcal{A}}(\xi, B)$ for $\bar{r}_-, \bar{r}_+ > 0$. -/
theorem chiAnnealed_hasLeast_B {rMinus rPlus : ℝ} (hm : 0 < rMinus) (hp : 0 < rPlus) (ξ : ℝ) :
    IsLeast (Set.range fun B : ℝ ↦ chiAnnealed rMinus rPlus ξ B)
      (-tracerAnnealedLDF rMinus rPlus ξ) := by
  let α := rMinus * erfcHalfTail ξ; let β := rPlus * erfcHalfTail (-ξ)
  have hα : 0 < α := mul_pos hm (erfcHalfTail_pos ξ)
  have hβ : 0 < β := mul_pos hp (erfcHalfTail_pos (-ξ))
  let B₀ := (1 / 2 : ℝ) * Real.log (β / α)
  have hα_sq := Real.sq_sqrt hα.le; have hβ_sq := Real.sq_sqrt hβ.le
  refine ⟨⟨B₀, ?_⟩, ?_⟩
  · dsimp only; rw [chiAnnealed_def, tracerAnnealedLDF_def]
    have hexp1 : Real.exp B₀ = Real.sqrt (β / α) := by
      rw [show B₀ = Real.log (β / α) * (1 / 2) by ring, Real.exp_mul,
        Real.exp_log (div_pos hβ hα), Real.sqrt_eq_rpow]
    have hexp2 : Real.exp (-B₀) = Real.sqrt (α / β) := by
      rw [Real.exp_neg, hexp1, ← Real.sqrt_inv, inv_div]
    rw [hexp1, hexp2, Real.sqrt_div hβ.le, Real.sqrt_div hα.le]
    have hsα : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
    have hsβ : Real.sqrt β ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
    have hmul : rMinus * (Real.sqrt β / Real.sqrt α - 1) * erfcHalfTail ξ +
        rPlus * (Real.sqrt α / Real.sqrt β - 1) * erfcHalfTail (-ξ) =
        α * (Real.sqrt β / Real.sqrt α - 1) + β * (Real.sqrt α / Real.sqrt β - 1) := by
      dsimp [α, β]; ring
    rw [hmul, show Real.sqrt (rMinus * erfcHalfTail ξ) = Real.sqrt α from rfl,
      show Real.sqrt (rPlus * erfcHalfTail (-ξ)) = Real.sqrt β from rfl]
    field_simp [hsα, hsβ]; nlinarith [hα_sq, hβ_sq]
  · rintro _ ⟨B, rfl⟩; dsimp only; rw [chiAnnealed_def, tracerAnnealedLDF_def]
    have hsq : 0 ≤ (Real.sqrt α * Real.exp (B / 2) - Real.sqrt β * Real.exp (-B / 2)) ^ 2 :=
      sq_nonneg _
    have h1 : Real.exp (B / 2) ^ 2 = Real.exp B := by rw [← Real.exp_nat_mul]; ring_nf
    have h2 : Real.exp (-B / 2) ^ 2 = Real.exp (-B) := by rw [← Real.exp_nat_mul]; ring_nf
    have h3 : Real.exp (B / 2) * Real.exp (-B / 2) = 1 := by
      rw [← Real.exp_add, show B / 2 + -B / 2 = 0 by ring, Real.exp_zero]
    have hpow : (Real.sqrt α * Real.exp (B / 2) - Real.sqrt β * Real.exp (-B / 2)) ^ 2 =
        α * Real.exp B + β * Real.exp (-B) - 2 * Real.sqrt α * Real.sqrt β := by
      rw [sub_sq, mul_pow, mul_pow, hα_sq, hβ_sq, h1, h2]
      linear_combination -(2 * Real.sqrt α * Real.sqrt β) * h3
    have hr : rMinus * (Real.exp B - 1) * erfcHalfTail ξ +
        rPlus * (Real.exp (-B) - 1) * erfcHalfTail (-ξ) =
        α * Real.exp B + β * Real.exp (-B) - α - β := by dsimp [α, β]; ring
    have hsub : -(Real.sqrt α - Real.sqrt β) ^ 2 = 2 * Real.sqrt α * Real.sqrt β - α - β := by
      nlinarith [hα_sq, hβ_sq]
    rw [hr, show Real.sqrt (rMinus * erfcHalfTail ξ) = Real.sqrt α from rfl,
      show Real.sqrt (rPlus * erfcHalfTail (-ξ)) = Real.sqrt β from rfl, hsub]; linarith

theorem sInf_tracerTrial_chiAnnealed_B {rMinus rPlus : ℝ} (hm : 0 < rMinus) (hp : 0 < rPlus)
    (lam ξ : ℝ) :
    sInf (Set.range fun B : ℝ ↦ tracerTrial (chiAnnealed rMinus rPlus) lam ξ B) =
      ξ * lam - tracerAnnealedLDF rMinus rPlus ξ := by
  rcases chiAnnealed_hasLeast_B hm hp ξ with ⟨⟨B₀, hB₀⟩, hlb⟩
  refine IsLeast.csInf_eq ⟨⟨B₀, by dsimp at hB₀ ⊢; rw [tracerTrial_def, hB₀]; ring⟩, ?_⟩
  rintro _ ⟨B, rfl⟩; dsimp only; rw [tracerTrial_def]; linarith [hlb ⟨B, rfl⟩]

/-- Annealed tracer-position SCGF defined as the Legendre--Fenchel conjugate
`realConvexConjugate (tracerAnnealedLDF rMinus rPlus) lam` (`letter.tex`, Eq. (2a)). -/
def muAnnealedTracer (rMinus rPlus lam : ℝ) : ℝ :=
  realConvexConjugate (tracerAnnealedLDF rMinus rPlus) lam

theorem muAnnealedTracer_def (rMinus rPlus lam : ℝ) :
    muAnnealedTracer rMinus rPlus lam =
      realConvexConjugate (tracerAnnealedLDF rMinus rPlus) lam := by
  rw [muAnnealedTracer]

theorem muAnnealedTracer_eq_sSup_sInf {rMinus rPlus : ℝ} (hm : 0 < rMinus) (hp : 0 < rPlus)
    (lam : ℝ) :
    muAnnealedTracer rMinus rPlus lam =
      sSup (Set.range fun ξ : ℝ ↦
        sInf (Set.range fun B : ℝ ↦ tracerTrial (chiAnnealed rMinus rPlus) lam ξ B)) := by
  rw [muAnnealedTracer_def, realConvexConjugate_apply]
  congr 1; ext y; simp only [Set.mem_range]
  exact ⟨fun ⟨ξ, hξ⟩ ↦ ⟨ξ, by rwa [sInf_tracerTrial_chiAnnealed_B hm hp]⟩,
    fun ⟨ξ, hξ⟩ ↦ ⟨ξ, by rwa [sInf_tracerTrial_chiAnnealed_B hm hp] at hξ⟩⟩

private lemma mul_erfcHalfTail_le_exp_of_nonneg {ξ : ℝ} (hξ : 0 ≤ ξ) :
    ξ * erfcHalfTail ξ ≤ Real.exp (-ξ ^ 2 / 4) := by
  have hd : ∀ u ∈ Ici ξ, HasDerivAt (fun t : ℝ ↦ -Real.exp (-t ^ 2 / 4))
      ((1 / 2 : ℝ) * (u * Real.exp (-u ^ 2 / 4))) u := fun u _ ↦ by
    have hsq : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 4) (-u / 2) u :=
      (((hasDerivAt_pow 2 u).neg).div_const 4).congr_deriv (by ring)
    exact ((Real.hasDerivAt_exp _).comp u hsq).neg.congr_deriv (by ring)
  have hnn : ∀ u ∈ Ioi ξ, 0 ≤ (1 / 2 : ℝ) * (u * Real.exp (-u ^ 2 / 4)) := fun u hu ↦
    mul_nonneg (by positivity) (mul_nonneg (le_trans hξ (mem_Ioi.mp hu).le) (Real.exp_pos _).le)
  have hlim : Tendsto (fun t : ℝ ↦ -Real.exp (-t ^ 2 / 4)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ -t ^ 2 / 4) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const
        (by positivity : (0 : ℝ) < 4))).congr fun t ↦ by dsimp; ring
    simpa only [Function.comp_apply, neg_zero] using (Real.tendsto_exp_atBot.comp h1).neg
  have heval : ∫ u in Ioi ξ, (1 / 2 : ℝ) * (u * Real.exp (-u ^ 2 / 4)) = Real.exp (-ξ ^ 2 / 4) := by
    linarith [integral_Ioi_of_hasDerivAt_of_nonneg' hd hnn hlim]
  rw [erfcHalfTail_def, ← integral_const_mul, ← heval]
  refine setIntegral_mono_on ((integrableOn_erfcHalf_Ioi ξ).const_mul ξ)
    (integrableOn_Ioi_deriv_of_nonneg' hd hnn hlim) measurableSet_Ioi fun u hu ↦ ?_
  have h1 := mul_le_mul_of_nonneg_left
    (erfcHalf_le_half_exp_neg_sq (le_trans hξ (mem_Ioi.mp hu).le)) hξ
  have h2 := mul_le_mul_of_nonneg_right (mem_Ioi.mp hu).le
    (by positivity : 0 ≤ (1 / 2 : ℝ) * Real.exp (-u ^ 2 / 4))
  linarith

private lemma erfcHalfTail_mul_neg_le (ξ : ℝ) :
    erfcHalfTail ξ * erfcHalfTail (-ξ) ≤ 1 / π + 1 := by
  have h0 : ∀ x : ℝ, 0 ≤ x → erfcHalfTail x * erfcHalfTail (-x) ≤ 1 / π + 1 := fun x hx ↦ by
    have hanti : erfcHalfTail x ≤ 1 / √π := erfcHalfTail_zero ▸ strictAnti_erfcHalfTail.antitone hx
    have hneg : erfcHalfTail (-x) = x + erfcHalfTail x := by linarith [erfcHalfTail_neg_sub x]
    have hsq : erfcHalfTail x * erfcHalfTail x ≤ 1 / π := by
      have hle := mul_le_mul hanti hanti (erfcHalfTail_pos x).le (by positivity)
      rwa [one_div_mul_one_div, Real.mul_self_sqrt Real.pi_pos.le] at hle
    have hx_le : erfcHalfTail x * x ≤ 1 := by
      rw [mul_comm]; exact (mul_erfcHalfTail_le_exp_of_nonneg hx).trans
        (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x]))
    rw [hneg, mul_add]; linarith
  rcases le_total 0 ξ with hξ | hξ
  · exact h0 ξ hξ
  · rw [mul_comm]; simpa [neg_neg] using h0 (-ξ) (neg_nonneg.mpr hξ)

private lemma not_bddAbove_of_gt {rMinus rPlus lam : ℝ} (hm : 0 ≤ rMinus) (hp : 0 ≤ rPlus)
    (hlt : rPlus < lam) :
    ¬ BddAbove (Set.range fun ξ : ℝ ↦ ξ * lam - tracerAnnealedLDF rMinus rPlus ξ) := by
  rintro ⟨M, hM⟩
  let C := (rMinus + rPlus) / √π
  have hC0 : 0 ≤ C := by dsimp [C]; positivity
  let ξ := (max M 0 + C + 1) / (lam - rPlus)
  have hξ_nn : 0 ≤ ξ := div_nonneg (by linarith [le_max_right M 0]) (sub_pos.mpr hlt).le
  have hanti : erfcHalfTail ξ ≤ 1 / √π := erfcHalfTail_zero ▸ strictAnti_erfcHalfTail.antitone hξ_nn
  have htail : erfcHalfTail (-ξ) = ξ + erfcHalfTail ξ := by linarith [erfcHalfTail_neg_sub ξ]
  have hsum :
      tracerAnnealedLDF rMinus rPlus ξ ≤ rMinus * erfcHalfTail ξ + rPlus * erfcHalfTail (-ξ) := by
    rw [tracerAnnealedLDF_def, sub_sq, Real.sq_sqrt (mul_nonneg hm (erfcHalfTail_pos ξ).le),
      Real.sq_sqrt (mul_nonneg hp (erfcHalfTail_pos (-ξ)).le)]
    linarith [mul_nonneg (Real.sqrt_nonneg (rMinus * erfcHalfTail ξ))
      (Real.sqrt_nonneg (rPlus * erfcHalfTail (-ξ)))]
  rw [htail] at hsum
  have hmul := mul_le_mul_of_nonneg_left hanti (add_nonneg hm hp)
  have hC : (rMinus + rPlus) * (1 / √π) = C := by dsimp [C]; ring
  have h_mul : (lam - rPlus) * ξ = max M 0 + C + 1 := by
    dsimp [ξ]; field_simp [(sub_pos.mpr hlt).ne']
  linarith [hM ⟨ξ, rfl⟩, le_max_left M 0]

/-- Exact finite-support criterion for the annealed tracer-position SCGF:
$\sup_\xi (\xi\lambda - \phi_{\mathcal{A}}^{\mathrm{tp}}(\xi))$ is finite if and only if
$-\bar{r}_- \le \lambda \le \bar{r}_+$ (`letter.tex`, line 118). -/
theorem bddAbove_tracerAnnealedLDF_iff {rMinus rPlus : ℝ} (hm : 0 ≤ rMinus) (hp : 0 ≤ rPlus)
    (lam : ℝ) :
    BddAbove (Set.range fun ξ : ℝ ↦ ξ * lam - tracerAnnealedLDF rMinus rPlus ξ) ↔
      -rMinus ≤ lam ∧ lam ≤ rPlus := by
  constructor
  · intro hbdd; refine ⟨?_, ?_⟩
    · by_contra hlt; apply not_bddAbove_of_gt hp hm (by linarith : rMinus < -lam)
      rcases hbdd with ⟨M, hM⟩
      exact ⟨M, by rintro _ ⟨ξ, rfl⟩; simpa [tracerAnnealedLDF_swap] using hM ⟨-ξ, rfl⟩⟩
    · by_contra hlt; exact not_bddAbove_of_gt hm hp (not_le.mp hlt) hbdd
  · rintro ⟨hl, hr⟩
    refine ⟨2 * Real.sqrt (rMinus * rPlus * (1 / π + 1)), ?_⟩
    rintro _ ⟨ξ, rfl⟩; dsimp only; rw [tracerAnnealedLDF_def]
    have hα := mul_nonneg hm (erfcHalfTail_pos ξ).le
    have hβ := mul_nonneg hp (erfcHalfTail_pos (-ξ)).le
    have hmul_eq : rMinus * erfcHalfTail ξ * (rPlus * erfcHalfTail (-ξ)) =
        rMinus * rPlus * (erfcHalfTail ξ * erfcHalfTail (-ξ)) := by ring
    have hexp : (Real.sqrt (rMinus * erfcHalfTail ξ) - Real.sqrt (rPlus * erfcHalfTail (-ξ))) ^ 2 =
        rMinus * erfcHalfTail ξ + rPlus * erfcHalfTail (-ξ) -
          2 * Real.sqrt (rMinus * rPlus * (erfcHalfTail ξ * erfcHalfTail (-ξ))) := by
      rw [sub_sq, Real.sq_sqrt hα, Real.sq_sqrt hβ, mul_assoc 2, ← Real.sqrt_mul hα, hmul_eq]; ring
    have h2_le : 2 * Real.sqrt (rMinus * rPlus * (erfcHalfTail ξ * erfcHalfTail (-ξ))) ≤
        2 * Real.sqrt (rMinus * rPlus * (1 / π + 1)) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
        (erfcHalfTail_mul_neg_le ξ) (mul_nonneg hm hp))) zero_le_two
    rw [hexp]
    rcases le_total 0 ξ with hξ | hξ
    · have htail : erfcHalfTail (-ξ) = ξ + erfcHalfTail ξ := by linarith [erfcHalfTail_neg_sub ξ]
      have hlin := mul_le_mul_of_nonneg_left hr hξ
      have hnn := mul_nonneg (add_nonneg hm hp) (erfcHalfTail_pos ξ).le
      have hdiff : rMinus * erfcHalfTail ξ + rPlus * erfcHalfTail (-ξ) - ξ * lam =
          (rMinus + rPlus) * erfcHalfTail ξ + (ξ * rPlus - ξ * lam) := by rw [htail]; ring
      linarith
    · have htail : erfcHalfTail ξ = -ξ + erfcHalfTail (-ξ) := by
        have := erfcHalfTail_neg_sub (-ξ); rw [neg_neg] at this; linarith
      have hlin : ξ * lam ≤ (-ξ) * rMinus := by
        linarith [mul_le_mul_of_nonneg_right hl (neg_nonneg.mpr hξ)]
      have hnn := mul_nonneg (add_nonneg hm hp) (erfcHalfTail_pos (-ξ)).le
      have hdiff : rMinus * erfcHalfTail ξ + rPlus * erfcHalfTail (-ξ) - ξ * lam =
          (rMinus + rPlus) * erfcHalfTail (-ξ) + ((-ξ) * rMinus - ξ * lam) := by rw [htail]; ring
      linarith

/-- Bridge from `muAnnealedTracer` to `TauCeti.fenchelConjugate` whenever
$-\bar{r}_- \le \lambda \le \bar{r}_+$. -/
theorem coe_muAnnealedTracer_eq_fenchelConjugate {rMinus rPlus lam : ℝ} (hm : 0 ≤ rMinus)
    (hp : 0 ≤ rPlus) (hlo : -rMinus ≤ lam) (hhi : lam ≤ rPlus) :
    ((muAnnealedTracer rMinus rPlus lam : ℝ) : EReal) =
      TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ)
        (fun ξ : ℝ ↦ (tracerAnnealedLDF rMinus rPlus ξ : EReal)) lam := by
  rw [muAnnealedTracer_def]
  exact coe_realConvexConjugate_eq_fenchelConjugate
    ((bddAbove_tracerAnnealedLDF_iff hm hp lam).mpr ⟨hlo, hhi⟩)

private lemma sSup_image_add_const {S : Set ℝ} (hne : S.Nonempty) (hbdd : BddAbove S) (c : ℝ) :
    sSup ((fun y : ℝ ↦ c + y) '' S) = c + sSup S := by
  have hbdd' : BddAbove ((fun y : ℝ ↦ c + y) '' S) := by
    rcases hbdd with ⟨M, hM⟩
    exact ⟨c + M, by rintro _ ⟨y, hy, rfl⟩; linarith [hM hy]⟩
  refine le_antisymm (csSup_le (hne.image _) ?_) ?_
  · rintro _ ⟨y, hy, rfl⟩; linarith [le_csSup hbdd hy]
  · rw [add_comm, ← le_sub_iff_add_le]; refine csSup_le hne fun y hy ↦ ?_
    rw [le_sub_iff_add_le, add_comm]; exact le_csSup hbdd' ⟨y, hy, rfl⟩

/-- Local-height Legendre symmetry: if $\mu_{\mathrm{lhs}}(\lambda) = \mu_{\mathrm{rhs}}(c_0 -
\lambda) - c_1\zeta$, then `realConvexConjugate` satisfies
$\phi_{\mathrm{lhs}}(\kappa) - \phi_{\mathrm{rhs}}(-\kappa) = c_0\kappa + c_1\zeta$
(`supplement.tex`, Eqs. (28)--(33)). -/
theorem realConvexConjugate_lh_symm {μLhs μRhs : ℝ → ℝ} {c₀ c₁ ζ κ : ℝ}
    (hsymm : ∀ lam : ℝ, μLhs lam = μRhs (c₀ - lam) - c₁ * ζ)
    (hbdd : BddAbove (Set.range fun lam : ℝ ↦ lam * κ - μLhs lam)) :
    realConvexConjugate μLhs κ - realConvexConjugate μRhs (-κ) = c₀ * κ + c₁ * ζ := by
  rw [realConvexConjugate_apply, realConvexConjugate_apply]
  have hset : (Set.range fun lam : ℝ ↦ lam * κ - μLhs lam) =
      (fun y : ℝ ↦ c₀ * κ + c₁ * ζ + y) '' (Set.range fun u : ℝ ↦ u * (-κ) - μRhs u) := by
    ext z; simp only [Set.mem_range, Set.mem_image]; constructor
    · rintro ⟨lam, rfl⟩
      exact ⟨(c₀ - lam) * (-κ) - μRhs (c₀ - lam), ⟨c₀ - lam, rfl⟩, by rw [hsymm lam]; ring⟩
    · rintro ⟨y, ⟨u, rfl⟩, rfl⟩
      exact ⟨c₀ - u, by rw [hsymm (c₀ - u), sub_sub_cancel]; ring⟩
  have hbdd_neg : BddAbove (Set.range fun u : ℝ ↦ u * (-κ) - μRhs u) := by
    rcases hbdd with ⟨M, hM⟩
    refine ⟨M - (c₀ * κ + c₁ * ζ), ?_⟩; rintro _ ⟨u, rfl⟩
    have h1 := hM ⟨c₀ - u, rfl⟩; dsimp only at h1 ⊢
    rw [hsymm (c₀ - u), sub_sub_cancel] at h1; linarith
  rw [hset, sSup_image_add_const (Set.range_nonempty _) hbdd_neg]; ring

/-- Legendre-conjugate fluctuation symmetry: if $\mu(\lambda) = \mu(c - \lambda)$, then
`realConvexConjugate` satisfies $\phi(\mathfrak{o}) - \phi(-\mathfrak{o}) = c\mathfrak{o}$
(`supplement.tex`, Eq. (31)). -/
theorem realConvexConjugate_symm_shift {μ : ℝ → ℝ} {c o : ℝ}
    (hsymm : ∀ lam : ℝ, μ lam = μ (c - lam))
    (hbdd : BddAbove (Set.range fun lam : ℝ ↦ lam * o - μ lam)) :
    realConvexConjugate μ o - realConvexConjugate μ (-o) = c * o := by
  simpa using realConvexConjugate_lh_symm (c₀ := c) (c₁ := 0) (ζ := 0) (κ := o)
    (fun lam ↦ by simpa using hsymm lam) hbdd

/-- `TauCeti.fenchelConjugate` form of the GCEMS symmetry for an even-shifted real function
$\mu(\lambda) = \mu(c - \lambda)$ (`supplement.tex`, Eq. (31)). -/
theorem fenchelConjugate_symm_shift {μ : ℝ → ℝ} {c o : ℝ}
    (hsymm : ∀ lam : ℝ, μ lam = μ (c - lam))
    (hbdd : BddAbove (Set.range fun lam : ℝ ↦ lam * o - μ lam)) :
    (TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (fun lam : ℝ ↦ (μ lam : EReal)) o).toReal -
      (TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (fun lam : ℝ ↦ (μ lam : EReal)) (-o)).toReal =
      c * o := by
  have hbdd_neg : BddAbove (Set.range fun u : ℝ ↦ u * (-o) - μ u) := by
    rcases hbdd with ⟨M, hM⟩
    refine ⟨M - c * o, ?_⟩; rintro _ ⟨u, rfl⟩
    have h1 := hM ⟨c - u, rfl⟩; dsimp only at h1 ⊢
    rw [hsymm (c - u), sub_sub_cancel] at h1; linarith
  rw [← realConvexConjugate_eq_toReal_fenchelConjugate hbdd,
    ← realConvexConjugate_eq_toReal_fenchelConjugate hbdd_neg]
  exact realConvexConjugate_symm_shift hsymm hbdd

/-! ## Exact Hard-Rod GCEMS Constants & Fluctuation Symmetries -/

private lemma pos_on_uIcc_of_endpoints {a ρMinus ρPlus : ℝ}
    (hρm : 0 < ρMinus) (hρp : 0 < ρPlus) (hm : 0 < 1 - a * ρMinus) (hp : 0 < 1 - a * ρPlus)
    {w : ℝ} (hw : w ∈ uIcc ρMinus ρPlus) : 0 < w ∧ 0 < 1 - a * w := by
  have hcases : ∀ {u v : ℝ}, u ≤ w → w ≤ v → 0 < u → 0 < 1 - a * u → 0 < 1 - a * v →
      0 < w ∧ 0 < 1 - a * w := fun h1 h2 hu hmu hmv ↦ ⟨lt_of_lt_of_le hu h1, by
    rcases le_total 0 a with ha | ha <;> nlinarith⟩
  rcases mem_uIcc.mp hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hcases h1 h2 hρm hm hp
  · exact hcases h1 h2 hρp hp hm

/-- Closed-form evaluation of the zeroth GCEMS constant for extended Brownian hard rods:
$c_0 = \int_{\bar{\rho}_-}^{\bar{\rho}_+} \frac{2D_a(w)}{\sigma_a(w)}\,\mathrm{d}w =
\ln\frac{\bar{r}_+}{\bar{r}_-} + a(\bar{r}_+ - \bar{r}_-)$ (`letter.tex`, Eq. (4)). -/
theorem gcemsConstant_hardRod_zero (a ρMinus ρPlus : ℝ)
    (hρm : 0 < ρMinus) (hρp : 0 < ρPlus) (hm : 0 < 1 - a * ρMinus) (hp : 0 < 1 - a * ρPlus) :
    gcemsConstant (hardRodDiffusivity a) hardRodMobility 0 ρMinus ρPlus =
      Real.log (renormDensity a ρPlus / renormDensity a ρMinus) +
        a * (renormDensity a ρPlus - renormDensity a ρMinus) := by
  rw [gcemsConstant_def]
  let F : ℝ → ℝ := fun w ↦ Real.log (w / (1 - a * w)) + 1 / (1 - a * w)
  have hderiv : ∀ w ∈ uIcc ρMinus ρPlus,
      HasDerivAt F (w ^ 0 * (2 * hardRodDiffusivity a w / hardRodMobility w)) w := fun w hw ↦ by
    rcases pos_on_uIcc_of_endpoints hρm hρp hm hp hw with ⟨hw0, hwa⟩
    have hlin := (((hasDerivAt_id w).const_mul a).const_sub 1).congr_deriv (by ring : -(a * 1) = -a)
    have hlog2 := ((Real.hasDerivAt_log hwa.ne').comp w hlin).congr_deriv
      (by ring : (1 - a * w)⁻¹ * -a = -(a / (1 - a * w)))
    have hrec := (hlin.inv hwa.ne').congr_deriv (by ring : -(-a) / (1 - a * w) ^ 2 =
      a / (1 - a * w) ^ 2)
    have hopen : IsOpen {t : ℝ | 0 < t ∧ 0 < 1 - a * t} :=
      (isOpen_lt continuous_const continuous_id).inter
        (isOpen_lt continuous_const (continuous_const.sub (continuous_const.mul continuous_id)))
    have hcongr : (fun t ↦ Real.log t - Real.log (1 - a * t) + (1 - a * t)⁻¹) =ᶠ[𝓝 w] F := by
      filter_upwards [hopen.mem_nhds ⟨hw0, hwa⟩] with t ht
      dsimp [F]; rw [Real.log_div ht.1.ne' ht.2.ne', one_div]
    have hval : w⁻¹ - -(a / (1 - a * w)) + a / (1 - a * w) ^ 2 =
        w ^ 0 * (2 * hardRodDiffusivity a w / hardRodMobility w) := by
      rw [hardRodDiffusivity_def, hardRodMobility_def, pow_zero, one_mul,
        mul_div_mul_left _ _ two_ne_zero, div_div, mul_comm ((1 - a * w) ^ 2) w,
        eq_comm, div_eq_iff (mul_ne_zero hw0.ne' (pow_ne_zero 2 hwa.ne'))]
      have h1 : w⁻¹ * (w * (1 - a * w) ^ 2) = (1 - a * w) ^ 2 := by
        rw [← mul_assoc, inv_mul_cancel₀ hw0.ne', one_mul]
      have h2 : a / (1 - a * w) * (w * (1 - a * w) ^ 2) = a * w * (1 - a * w) := by
        rw [sq, ← mul_assoc, ← mul_assoc, mul_right_comm (a / (1 - a * w)) w,
          div_mul_cancel₀ _ hwa.ne']
      have h3 : a / (1 - a * w) ^ 2 * (w * (1 - a * w) ^ 2) = a * w := by
        rw [mul_left_comm, div_mul_cancel₀ _ (pow_ne_zero 2 hwa.ne')]; ring
      linear_combination -(1 * h1) - h2 - h3
    exact (((Real.hasDerivAt_log hw0.ne').sub hlog2).add hrec).congr_of_eventuallyEq
      hcongr.symm |>.congr_deriv hval
  have hcont : ContinuousOn
      (fun w ↦ w ^ 0 * (2 * hardRodDiffusivity a w / hardRodMobility w)) (uIcc ρMinus ρPlus) := by
    intro w hw; rcases pos_on_uIcc_of_endpoints hρm hρp hm hp hw with ⟨hw0, hwa⟩
    have hfun : (fun t ↦ t ^ 0 * (2 * hardRodDiffusivity a t / hardRodMobility t)) =
        fun t ↦ 1 / (t * (1 - a * t) ^ 2) := funext fun t ↦ by
      rw [hardRodDiffusivity_def, hardRodMobility_def, pow_zero, one_mul,
        mul_div_mul_left _ _ two_ne_zero, div_div, mul_comm ((1 - a * t) ^ 2) t]
    rw [hfun]
    exact (continuousAt_const.div (continuousAt_id.mul
      ((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).pow 2))
      (mul_ne_zero hw0.ne' (pow_ne_zero 2 hwa.ne'))).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  have h1m := (one_div (1 - a * ρMinus)).trans (one_add_mul_renormDensity hm.ne').symm
  have h1p := (one_div (1 - a * ρPlus)).trans (one_add_mul_renormDensity hp.ne').symm
  have hrm : 0 < renormDensity a ρMinus := by rw [renormDensity_def]; exact div_pos hρm hm
  have hrp : 0 < renormDensity a ρPlus := by rw [renormDensity_def]; exact div_pos hρp hp
  dsimp [F]; rw [← renormDensity_def, ← renormDensity_def, h1m, h1p,
    Real.log_div hrp.ne' hrm.ne']; ring

/-- Closed-form evaluation of the first GCEMS constant for extended Brownian hard rods:
$c_1 = \int_{\bar{\rho}_-}^{\bar{\rho}_+} w \frac{2D_a(w)}{\sigma_a(w)}\,\mathrm{d}w =
\bar{r}_+ - \bar{r}_-$ (`letter.tex`, Eq. (4)). -/
theorem gcemsConstant_hardRod_one (a ρMinus ρPlus : ℝ)
    (hρm : 0 < ρMinus) (hρp : 0 < ρPlus) (hm : 0 < 1 - a * ρMinus) (hp : 0 < 1 - a * ρPlus) :
    gcemsConstant (hardRodDiffusivity a) hardRodMobility 1 ρMinus ρPlus =
      renormDensity a ρPlus - renormDensity a ρMinus := by
  rw [gcemsConstant_def]
  have hderiv : ∀ w ∈ uIcc ρMinus ρPlus,
      HasDerivAt (renormDensity a) (w ^ 1 * (2 * hardRodDiffusivity a w / hardRodMobility w)) w :=
    fun w hw ↦ by
    rcases pos_on_uIcc_of_endpoints hρm hρp hm hp hw with ⟨hw0, hwa⟩
    have hlin := (((hasDerivAt_id w).const_mul a).const_sub 1).congr_deriv (by ring : -(a * 1) = -a)
    refine ((hasDerivAt_id w).div hlin hwa.ne').congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ renormDensity_def a t) |>.congr_deriv ?_
    rw [hardRodDiffusivity_def, hardRodMobility_def, pow_one, id_eq,
      mul_div_mul_left _ _ two_ne_zero, div_div, mul_comm ((1 - a * w) ^ 2) w, mul_one_div,
      eq_div_iff (mul_ne_zero hw0.ne' (pow_ne_zero 2 hwa.ne')),
      mul_left_comm, div_mul_cancel₀ _ (pow_ne_zero 2 hwa.ne')]; ring
  have hcont : ContinuousOn
      (fun w ↦ w ^ 1 * (2 * hardRodDiffusivity a w / hardRodMobility w)) (uIcc ρMinus ρPlus) := by
    intro w hw; rcases pos_on_uIcc_of_endpoints hρm hρp hm hp hw with ⟨hw0, hwa⟩
    have hfun : (fun t ↦ t ^ 1 * (2 * hardRodDiffusivity a t / hardRodMobility t)) =
        fun t ↦ t / (t * (1 - a * t) ^ 2) := funext fun t ↦ by
      rw [hardRodDiffusivity_def, hardRodMobility_def, pow_one,
        mul_div_mul_left _ _ two_ne_zero, div_div, mul_comm ((1 - a * t) ^ 2) t, mul_one_div]
    rw [hfun]
    exact (continuousAt_id.div (continuousAt_id.mul
      ((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).pow 2))
      (mul_ne_zero hw0.ne' (pow_ne_zero 2 hwa.ne'))).continuousWithinAt
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable

/-- Fundamental reflection identity for $\chi_{\mathcal{A}}$ under $\xi \mapsto -\xi$ and
$\mu \mapsto \ln(\bar{r}_+ / \bar{r}_-) - \mu$. -/
theorem chiAnnealed_gcems_symm {rMinus rPlus : ℝ} (hm : 0 < rMinus) (hp : 0 < rPlus) (ξ μ : ℝ) :
    chiAnnealed rMinus rPlus (-ξ) (Real.log (rPlus / rMinus) - μ) =
      chiAnnealed rMinus rPlus ξ μ + (rPlus - rMinus) * ξ := by
  rw [chiAnnealed_def, chiAnnealed_def, neg_neg]
  have hexp1 : Real.exp (Real.log (rPlus / rMinus) - μ) = (rPlus / rMinus) * Real.exp (-μ) := by
    rw [Real.exp_sub, Real.exp_log (div_pos hp hm), Real.exp_neg, div_eq_mul_inv]
  have hexp2 : Real.exp (-(Real.log (rPlus / rMinus) - μ)) = (rMinus / rPlus) * Real.exp μ := by
    rw [neg_sub, Real.exp_sub, Real.exp_log (div_pos hp hm), div_div_eq_mul_div,
      mul_div_assoc, mul_comm (Real.exp μ)]
  have hrm : rMinus * (rPlus / rMinus * Real.exp (-μ) - 1) = rPlus * Real.exp (-μ) - rMinus := by
    field_simp [hm.ne']
  have hrp : rPlus * (rMinus / rPlus * Real.exp μ - 1) = rMinus * Real.exp μ - rPlus := by
    field_simp [hp.ne']
  rw [hexp1, hexp2, hrm, hrp]
  linear_combination (rPlus - rMinus) * erfcHalfTail_neg_sub ξ

/-- Pointwise GCEMS symmetry for the annealed local-height trial (`letter.tex`, Eq. (E.3)). -/
theorem localHeightTrial_gcems_symm {rMinus rPlus : ℝ} (hm : 0 < rMinus) (hp : 0 < rPlus)
    (a ζ lam ξ B : ℝ) :
    localHeightTrial (chiAnnealed rMinus rPlus) a (-ζ)
        (Real.log (rPlus / rMinus) + a * (rPlus - rMinus) - lam) (-ξ) ((rPlus - rMinus) - B) -
        (rPlus - rMinus) * ζ =
      localHeightTrial (chiAnnealed rMinus rPlus) a ζ lam ξ B := by
  rw [localHeightTrial_def, localHeightTrial_def,
    show Real.log (rPlus / rMinus) + a * (rPlus - rMinus) - lam - a * ((rPlus - rMinus) - B) =
      Real.log (rPlus / rMinus) - (lam - a * B) by ring,
    chiAnnealed_gcems_symm hm hp ξ (lam - a * B)]; ring

/-- Density-parameterized pointwise GCEMS symmetry using `gcemsConstant` (`letter.tex`,
Eqs. (4), (E.3)). -/
theorem localHeightTrial_gcems_symm_of_dens {a ρMinus ρPlus : ℝ}
    (hρm : 0 < ρMinus) (hρp : 0 < ρPlus) (hm : 0 < 1 - a * ρMinus) (hp : 0 < 1 - a * ρPlus)
    (ζ lam ξ B : ℝ) :
    localHeightTrial (chiAnnealed (renormDensity a ρMinus) (renormDensity a ρPlus)) a (-ζ)
        (gcemsConstant (hardRodDiffusivity a) hardRodMobility 0 ρMinus ρPlus - lam) (-ξ)
        (gcemsConstant (hardRodDiffusivity a) hardRodMobility 1 ρMinus ρPlus - B) -
        gcemsConstant (hardRodDiffusivity a) hardRodMobility 1 ρMinus ρPlus * ζ =
      localHeightTrial (chiAnnealed (renormDensity a ρMinus) (renormDensity a ρPlus)) a ζ lam ξ
        B := by
  rw [gcemsConstant_hardRod_zero a ρMinus ρPlus hρm hρp hm hp,
    gcemsConstant_hardRod_one a ρMinus ρPlus hρm hρp hm hp]
  exact localHeightTrial_gcems_symm (by rw [renormDensity_def]; exact div_pos hρm hm)
    (by rw [renormDensity_def]; exact div_pos hρp hp) a ζ lam ξ B

/-- Pointwise GCEMS symmetry for the annealed integrated-current trial (`letter.tex`,
Eq. (4), $n = 0$). -/
theorem currentTrial_gcems_symm {rMinus rPlus : ℝ} (hm : 0 < rMinus) (hp : 0 < rPlus)
    (a lam ξ B : ℝ) :
    currentTrial (chiAnnealed rMinus rPlus) a
        (Real.log (rPlus / rMinus) + a * (rPlus - rMinus) - lam) (-ξ) ((rPlus - rMinus) - B) =
      currentTrial (chiAnnealed rMinus rPlus) a lam ξ B := by
  rw [currentTrial_eq_localHeightTrial_zero, currentTrial_eq_localHeightTrial_zero]
  simpa using localHeightTrial_gcems_symm hm hp a 0 lam ξ B

/-- Pointwise GCEMS symmetry for the annealed tracer-position trial (`letter.tex`,
Eq. (4), $n = 1$). -/
theorem tracerTrial_gcems_symm {rMinus rPlus : ℝ} (hm : 0 < rMinus) (hp : 0 < rPlus)
    (lam ξ B : ℝ) :
    tracerTrial (chiAnnealed rMinus rPlus) ((rPlus - rMinus) - lam) (-ξ)
        (Real.log (rPlus / rMinus) - B) =
      tracerTrial (chiAnnealed rMinus rPlus) lam ξ B := by
  rw [tracerTrial_def, tracerTrial_def, chiAnnealed_gcems_symm hm hp ξ B]; ring

private lemma isCriticalPoint2_reflect_iff {F G : ℝ → ℝ → ℝ} {c₁ d : ℝ}
    (hrel : ∀ x b : ℝ, G (-x) (c₁ - b) - d = F x b) (ξ B : ℝ) :
    IsCriticalPoint2 F ξ B ↔ IsCriticalPoint2 G (-ξ) (c₁ - B) := by
  rw [isCriticalPoint2_iff, isCriticalPoint2_iff]; constructor
  · rintro ⟨hx, hb⟩; refine ⟨?_, ?_⟩
    · exact ((hx.add_const d).comp_of_eq (-ξ) (hasDerivAt_neg (-ξ))
        (neg_neg ξ).symm).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
        dsimp; rw [← hrel (-y) B, neg_neg]; ring) |>.congr_deriv (by ring)
    · have hlin : HasDerivAt (fun b ↦ c₁ - b) (-1) (c₁ - B) :=
        ((hasDerivAt_const (c₁ - B) c₁).sub (hasDerivAt_id (c₁ - B))).congr_deriv (by ring)
      exact ((hb.add_const d).comp_of_eq (c₁ - B) hlin
        (sub_sub_cancel c₁ B).symm).congr_of_eventuallyEq (Eventually.of_forall fun b ↦ by
        dsimp; rw [← hrel ξ (c₁ - b), sub_sub_cancel]; ring) |>.congr_deriv (by ring)
  · rintro ⟨hx, hb⟩; refine ⟨?_, ?_⟩
    · exact ((hx.comp ξ (hasDerivAt_neg ξ)).sub_const d).congr_of_eventuallyEq
        (Eventually.of_forall fun x ↦ (hrel x B).symm) |>.congr_deriv (by ring)
    · have hlin : HasDerivAt (fun b ↦ c₁ - b) (-1) B :=
        ((hasDerivAt_const B c₁).sub (hasDerivAt_id B)).congr_deriv (by ring)
      exact ((hb.comp B hlin).sub_const d).congr_of_eventuallyEq
        (Eventually.of_forall fun b ↦ (hrel ξ b).symm) |>.congr_deriv (by ring)

/-- Bijection of critical points for the annealed local-height trial under GCEMS reflection. -/
theorem isCriticalPoint2_localHeightTrial_gcems_iff {rMinus rPlus : ℝ}
    (hm : 0 < rMinus) (hp : 0 < rPlus) (a ζ lam ξ B : ℝ) :
    IsCriticalPoint2 (localHeightTrial (chiAnnealed rMinus rPlus) a ζ lam) ξ B ↔
      IsCriticalPoint2 (localHeightTrial (chiAnnealed rMinus rPlus) a (-ζ)
        (Real.log (rPlus / rMinus) + a * (rPlus - rMinus) - lam)) (-ξ) ((rPlus - rMinus) - B) :=
  isCriticalPoint2_reflect_iff (localHeightTrial_gcems_symm hm hp a ζ lam) ξ B

/-- Bijection of critical points for the annealed integrated-current trial under GCEMS reflection.
-/
theorem isCriticalPoint2_currentTrial_gcems_iff {rMinus rPlus : ℝ}
    (hm : 0 < rMinus) (hp : 0 < rPlus) (a lam ξ B : ℝ) :
    IsCriticalPoint2 (currentTrial (chiAnnealed rMinus rPlus) a lam) ξ B ↔
      IsCriticalPoint2 (currentTrial (chiAnnealed rMinus rPlus) a
        (Real.log (rPlus / rMinus) + a * (rPlus - rMinus) - lam)) (-ξ) ((rPlus - rMinus) - B) :=
  isCriticalPoint2_reflect_iff
    (fun x b ↦ by rw [sub_zero]; exact currentTrial_gcems_symm hm hp a lam x b) ξ B

/-- Bijection of critical points for the annealed tracer-position trial under GCEMS reflection. -/
theorem isCriticalPoint2_tracerTrial_gcems_iff {rMinus rPlus : ℝ}
    (hm : 0 < rMinus) (hp : 0 < rPlus) (lam ξ B : ℝ) :
    IsCriticalPoint2 (tracerTrial (chiAnnealed rMinus rPlus) lam) ξ B ↔
      IsCriticalPoint2 (tracerTrial (chiAnnealed rMinus rPlus) ((rPlus - rMinus) - lam)) (-ξ)
        (Real.log (rPlus / rMinus) - B) :=
  isCriticalPoint2_reflect_iff
    (fun x b ↦ by rw [sub_zero]; exact tracerTrial_gcems_symm hm hp lam x b) ξ B

/-- Critical-value set relation for the annealed local-height trial under GCEMS reflection
(`letter.tex`, Eq. (E.3)). -/
theorem criticalValues_localHeight_gcems_image {rMinus rPlus : ℝ}
    (hm : 0 < rMinus) (hp : 0 < rPlus) (a ζ lam : ℝ) :
    {v : ℝ | ∃ ξ B : ℝ,
      IsCriticalPoint2 (localHeightTrial (chiAnnealed rMinus rPlus) a ζ lam) ξ B ∧
        v = localHeightTrial (chiAnnealed rMinus rPlus) a ζ lam ξ B} =
      (fun w : ℝ ↦ -((rPlus - rMinus) * ζ) + w) '' {v : ℝ | ∃ ξ B : ℝ,
        IsCriticalPoint2 (localHeightTrial (chiAnnealed rMinus rPlus) a (-ζ)
          (Real.log (rPlus / rMinus) + a * (rPlus - rMinus) - lam)) ξ B ∧
          v = localHeightTrial (chiAnnealed rMinus rPlus) a (-ζ)
            (Real.log (rPlus / rMinus) + a * (rPlus - rMinus) - lam) ξ B} := by
  ext v; simp only [Set.mem_ofPred_eq, Set.mem_image]; constructor
  · rintro ⟨ξ, B, hcrit, rfl⟩
    refine ⟨_, ⟨-ξ, (rPlus - rMinus) - B,
      (isCriticalPoint2_localHeightTrial_gcems_iff hm hp a ζ lam ξ B).mp hcrit, rfl⟩, ?_⟩
    linarith [localHeightTrial_gcems_symm hm hp a ζ lam ξ B]
  · rintro ⟨w, ⟨ξ', B', hcrit', rfl⟩, rfl⟩
    have hb :=
      isCriticalPoint2_localHeightTrial_gcems_iff hm hp a ζ lam (-ξ') ((rPlus - rMinus) - B')
    have heq := localHeightTrial_gcems_symm hm hp a ζ lam (-ξ') ((rPlus - rMinus) - B')
    rw [neg_neg, sub_sub_cancel] at hb heq
    exact ⟨-ξ', (rPlus - rMinus) - B', hb.mpr hcrit', by linarith⟩

/-- Extremum/saddle GCEMS symmetry for the annealed local-height SCGF:
$\mu_{\mathcal{A}}^{\mathrm{lh}}(\zeta, \lambda) =
\mu_{\mathcal{A}}^{\mathrm{lh}}(-\zeta, c_0 - \lambda) - c_1\zeta$ (`letter.tex`, Eq. (E.3)).
-/
theorem sSup_criticalValues_localHeight_gcems_symm {rMinus rPlus : ℝ}
    (hm : 0 < rMinus) (hp : 0 < rPlus) (a ζ lam : ℝ)
    (hne : {v : ℝ | ∃ ξ B : ℝ,
      IsCriticalPoint2 (localHeightTrial (chiAnnealed rMinus rPlus) a (-ζ)
        (Real.log (rPlus / rMinus) + a * (rPlus - rMinus) - lam)) ξ B ∧
        v = localHeightTrial (chiAnnealed rMinus rPlus) a (-ζ)
          (Real.log (rPlus / rMinus) + a * (rPlus - rMinus) - lam) ξ B}.Nonempty)
    (hbdd : BddAbove {v : ℝ | ∃ ξ B : ℝ,
      IsCriticalPoint2 (localHeightTrial (chiAnnealed rMinus rPlus) a (-ζ)
        (Real.log (rPlus / rMinus) + a * (rPlus - rMinus) - lam)) ξ B ∧
        v = localHeightTrial (chiAnnealed rMinus rPlus) a (-ζ)
          (Real.log (rPlus / rMinus) + a * (rPlus - rMinus) - lam) ξ B}) :
    sSup {v : ℝ | ∃ ξ B : ℝ,
      IsCriticalPoint2 (localHeightTrial (chiAnnealed rMinus rPlus) a ζ lam) ξ B ∧
        v = localHeightTrial (chiAnnealed rMinus rPlus) a ζ lam ξ B} =
      sSup {v : ℝ | ∃ ξ B : ℝ,
        IsCriticalPoint2 (localHeightTrial (chiAnnealed rMinus rPlus) a (-ζ)
          (Real.log (rPlus / rMinus) + a * (rPlus - rMinus) - lam)) ξ B ∧
          v = localHeightTrial (chiAnnealed rMinus rPlus) a (-ζ)
            (Real.log (rPlus / rMinus) + a * (rPlus - rMinus) - lam) ξ B} -
        (rPlus - rMinus) * ζ := by
  rw [criticalValues_localHeight_gcems_image hm hp a ζ lam, sSup_image_add_const hne hbdd]; ring

/-- Extremum/saddle GCEMS symmetry for the annealed integrated-current SCGF:
$\mu_{\mathcal{A}}^{\mathrm{ic}}(\lambda) = \mu_{\mathcal{A}}^{\mathrm{ic}}(c_0 - \lambda)$
(`letter.tex`, Eq. (4), $n = 0$). -/
theorem sSup_criticalValues_current_gcems_symm {rMinus rPlus : ℝ}
    (hm : 0 < rMinus) (hp : 0 < rPlus) (a lam : ℝ) :
    sSup {v : ℝ | ∃ ξ B : ℝ,
      IsCriticalPoint2 (currentTrial (chiAnnealed rMinus rPlus) a lam) ξ B ∧
        v = currentTrial (chiAnnealed rMinus rPlus) a lam ξ B} =
      sSup {v : ℝ | ∃ ξ B : ℝ,
        IsCriticalPoint2 (currentTrial (chiAnnealed rMinus rPlus) a
          (Real.log (rPlus / rMinus) + a * (rPlus - rMinus) - lam)) ξ B ∧
          v = currentTrial (chiAnnealed rMinus rPlus) a
            (Real.log (rPlus / rMinus) + a * (rPlus - rMinus) - lam) ξ B} := by
  congr 1; ext v; simp only [Set.mem_ofPred_eq]; constructor
  · rintro ⟨ξ, B, hcrit, rfl⟩
    exact ⟨-ξ, (rPlus - rMinus) - B,
      (isCriticalPoint2_currentTrial_gcems_iff hm hp a lam ξ B).mp hcrit,
      (currentTrial_gcems_symm hm hp a lam ξ B).symm⟩
  · rintro ⟨ξ', B', hcrit', rfl⟩
    have hb := isCriticalPoint2_currentTrial_gcems_iff hm hp a lam (-ξ') ((rPlus - rMinus) - B')
    have heq := currentTrial_gcems_symm hm hp a lam (-ξ') ((rPlus - rMinus) - B')
    rw [neg_neg, sub_sub_cancel] at hb heq
    exact ⟨-ξ', (rPlus - rMinus) - B', hb.mpr hcrit', heq⟩

/-- Point-particle ($a = 0$) explicit critical point for `localHeightTrial`:
$(\zeta, -\partial_\xi \chi_{\mathcal{A}}(\zeta, \lambda))$ is a critical point with value
$\chi_{\mathcal{A}}(\zeta, \lambda)$, showing nonemptiness of the critical-value set. -/
theorem isCriticalPoint2_localHeightTrial_zero (rMinus rPlus ζ lam : ℝ) :
    IsCriticalPoint2 (localHeightTrial (chiAnnealed rMinus rPlus) 0 ζ lam) ζ
      (rMinus * (Real.exp lam - 1) * erfcHalf ζ -
        rPlus * (Real.exp (-lam) - 1) * erfcHalf (-ζ)) := by
  let B₀ := rMinus * (Real.exp lam - 1) * erfcHalf ζ -
    rPlus * (Real.exp (-lam) - 1) * erfcHalf (-ζ)
  rw [isCriticalPoint2_iff]; constructor
  · have hlin := (((hasDerivAt_id ζ).sub_const ζ).mul_const B₀).congr_deriv (by ring : 1 * B₀ = B₀)
    refine ((hlin.add (hasDerivAt_chiAnnealed_xi rMinus rPlus ζ lam)).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ ?_)).congr_deriv (by dsimp [B₀]; ring)
    dsimp; rw [localHeightTrial_def, zero_mul, sub_zero]
  · have hlin := ((hasDerivAt_id B₀).const_mul (ζ - ζ)).congr_deriv (by ring : (ζ - ζ) * 1 = 0)
    exact (hlin.add_const _).congr_of_eventuallyEq (Eventually.of_forall fun b ↦ by
      dsimp; rw [localHeightTrial_def, zero_mul, sub_zero])

/-- GCEMS fluctuation symmetry of the annealed tracer LDF:
$\phi_{\mathcal{A}}^{\mathrm{tp}}(\xi) - \phi_{\mathcal{A}}^{\mathrm{tp}}(-\xi) =
(\bar{r}_+ - \bar{r}_-)\xi = c_1\xi$ (`supplement.tex`, Eq. (31)). -/
theorem tracerAnnealedLDF_gcems_symm {rMinus rPlus : ℝ} (hm : 0 ≤ rMinus) (hp : 0 ≤ rPlus)
    (ξ : ℝ) :
    tracerAnnealedLDF rMinus rPlus ξ - tracerAnnealedLDF rMinus rPlus (-ξ) =
      (rPlus - rMinus) * ξ := by
  rw [tracerAnnealedLDF_def, tracerAnnealedLDF_def, neg_neg]
  have h1 := mul_nonneg hm (erfcHalfTail_pos ξ).le
  have h2 := mul_nonneg hp (erfcHalfTail_pos (-ξ)).le
  have h3 := mul_nonneg hm (erfcHalfTail_pos (-ξ)).le
  have h4 := mul_nonneg hp (erfcHalfTail_pos ξ).le
  rw [sub_sq, sub_sq, Real.sq_sqrt h1, Real.sq_sqrt h2, Real.sq_sqrt h3, Real.sq_sqrt h4,
    mul_assoc 2, ← Real.sqrt_mul h1, mul_assoc 2, ← Real.sqrt_mul h3,
    show rMinus * erfcHalfTail ξ * (rPlus * erfcHalfTail (-ξ)) =
      rMinus * erfcHalfTail (-ξ) * (rPlus * erfcHalfTail ξ) by ring]
  linear_combination (rPlus - rMinus) * erfcHalfTail_neg_sub ξ

/-- Exact GCEMS fluctuation symmetry of the annealed tracer-position SCGF:
$\mu_{\mathcal{A}}^{\mathrm{tp}}(\lambda) =
\mu_{\mathcal{A}}^{\mathrm{tp}}(c_1 - \lambda)$ (`letter.tex`, Eq. (4), $n = 1$). -/
theorem muAnnealedTracer_gcems_symm {rMinus rPlus : ℝ} (hm : 0 ≤ rMinus) (hp : 0 ≤ rPlus)
    (lam : ℝ) :
    muAnnealedTracer rMinus rPlus lam =
      muAnnealedTracer rMinus rPlus ((rPlus - rMinus) - lam) := by
  rw [muAnnealedTracer_def, muAnnealedTracer_def, realConvexConjugate_apply,
    realConvexConjugate_apply]
  congr 1; ext z; simp only [Set.mem_range]; constructor
  · rintro ⟨ξ, rfl⟩; exact ⟨-ξ, by linarith [tracerAnnealedLDF_gcems_symm hm hp ξ]⟩
  · rintro ⟨ξ, rfl⟩
    have hsym := tracerAnnealedLDF_gcems_symm hm hp (-ξ)
    rw [neg_neg] at hsym; exact ⟨-ξ, by linarith⟩

/-- Density-parameterized GCEMS fluctuation symmetry of `muAnnealedTracer` using
`gcemsConstant (hardRodDiffusivity a) hardRodMobility 1 ρMinus ρPlus`. -/
theorem muAnnealedTracer_gcems_symm_of_dens {a ρMinus ρPlus : ℝ}
    (hρm : 0 < ρMinus) (hρp : 0 < ρPlus) (hm : 0 < 1 - a * ρMinus) (hp : 0 < 1 - a * ρPlus)
    (lam : ℝ) :
    muAnnealedTracer (renormDensity a ρMinus) (renormDensity a ρPlus) lam =
      muAnnealedTracer (renormDensity a ρMinus) (renormDensity a ρPlus)
        (gcemsConstant (hardRodDiffusivity a) hardRodMobility 1 ρMinus ρPlus - lam) := by
  rw [gcemsConstant_hardRod_one a ρMinus ρPlus hρm hρp hm hp]
  exact muAnnealedTracer_gcems_symm (by rw [renormDensity_def]; exact (div_pos hρm hm).le)
    (by rw [renormDensity_def]; exact (div_pos hρp hp).le) lam

/-- Non-degenerate domain check: for $a = 1$, $\bar{\rho}_- = 1/5$, $\bar{\rho}_+ = 1/3$,
$\bar{r}_- = 1/4$, $\bar{r}_+ = 1/2$, $c_0 = \ln 2 + 1/4$, $c_1 = 1/4$, and $\lambda = 1/8$, all
GCEMS and finite-support hypotheses hold jointly. -/
theorem hardRod_gcems_domain_witness :
    gcemsConstant (hardRodDiffusivity 1) hardRodMobility 0 (1 / 5) (1 / 3) = Real.log 2 + 1 / 4 ∧
      gcemsConstant (hardRodDiffusivity 1) hardRodMobility 1 (1 / 5) (1 / 3) = 1 / 4 ∧
      BddAbove (Set.range fun ξ : ℝ ↦
        ξ * (1 / 8) - tracerAnnealedLDF (renormDensity 1 (1 / 5)) (renormDensity 1 (1 / 3)) ξ) ∧
      muAnnealedTracer (renormDensity 1 (1 / 5)) (renormDensity 1 (1 / 3)) (1 / 8) =
        muAnnealedTracer (renormDensity 1 (1 / 5)) (renormDensity 1 (1 / 3))
          (gcemsConstant (hardRodDiffusivity 1) hardRodMobility 1 (1 / 5) (1 / 3) - 1 / 8) := by
  have hrm : renormDensity 1 (1 / 5) = 1 / 4 := by rw [renormDensity_def]; norm_num
  have hrp : renormDensity 1 (1 / 3) = 1 / 2 := by rw [renormDensity_def]; norm_num
  have hc0 := gcemsConstant_hardRod_zero 1 (1 / 5) (1 / 3) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hc1 := gcemsConstant_hardRod_one 1 (1 / 5) (1 / 3) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  rw [hrm, hrp] at hc0 hc1
  refine ⟨by rw [hc0]; norm_num, by rw [hc1]; norm_num, ?_, ?_⟩
  · rw [bddAbove_tracerAnnealedLDF_iff (by rw [hrm]; norm_num) (by rw [hrp]; norm_num), hrm, hrp]
    norm_num
  · exact muAnnealedTracer_gcems_symm_of_dens (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (1 / 8)

end Papers.arxiv_2607_14073
