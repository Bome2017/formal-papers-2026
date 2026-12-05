module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domingos S. P. Salazar, "Riccati Reductions
   for Modified Bessel Ratios: Bernstein Positivity, Exact Certificates, and Transfer
   Obstructions", arXiv:2607.05538, https://arxiv.org/abs/2607.05538. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2607_05538.Preliminaries

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Transfer Obstruction for Quotients of Power Series

This module formalizes the second-coefficient obstruction for rescaled analytic quotients
`f(x) / g(x) = g(t x) / g(x)` and the explicit entire power-series counterexample refuting
Baricz's coefficient-ratio complete-monotonicity transfer problem:

1. For any real function `g` analytic at `0` with quadratic expansion
   `g(x) = 1 + p x + q x ^ 2 + O(x ^ 3)`, and any `t ∈ (0, 1)` with `f(x) = g(t x)`, the quotient
   `f(x) / g(x)` is analytic at `0` and admits the quadratic expansion
   `f(x) / g(x) = 1 + p (t - 1) x + (1 - t) (p ^ 2 - q (1 + t)) x ^ 2 + O(x ^ 3)`, with exact
   second derivative `(f / g)''(0) = 2 (1 - t) (p ^ 2 - q (1 + t))`. Whenever `p ^ 2 < q (1 + t)`,
   `(f / g)''(0) < 0` and `f / g` fails to be completely monotone on `(0, ε)` for every `ε > 0`
   (as well as on `(0, ∞)`).
2. Setting `g(x) = 1 + x / 4 + x ^ 2 + ∑_{n ≥ 3} x ^ n / n! = e ^ x - 3 x / 4 + x ^ 2 / 2` and
   `f(x) = g(x / 2)`, both `f` and `g` extend to entire holomorphic functions on `ℂ`, every Taylor
   coefficient `b_n` of `g` is strictly positive, `g` and `f` are strictly positive on all of `ℝ`,
   and the coefficient ratio sequence `a_n / b_n = 2 ^ (-n)` is strictly completely monotone (and a
   Hausdorff moment sequence represented by the Dirac point mass at `1 / 2`), yet
   `(f / g)''(0) = -23 / 16 < 0` and `f / g` is not completely monotone on `(0, ε)` for any `ε > 0`.
   Consequently, Baricz's Problem 4.3(c) on complete-monotonicity transfer from power-series
   coefficient ratios to quotients has a negative answer.

## Main declarations

* `Papers.arxiv_2607_05538.apply_zero_eq_one_of_sub_quad_isBigO`,
  `Papers.arxiv_2607_05538.analyticAt_div_comp_mul`,
  `Papers.arxiv_2607_05538.div_comp_mul_sub_quad_isBigO`,
  `Papers.arxiv_2607_05538.deriv2_div_comp_mul_zero`,
  `Papers.arxiv_2607_05538.deriv2_div_comp_mul_zero_lt_zero`,
  `Papers.arxiv_2607_05538.not_completelyMonotoneOn_div_comp_mul`,
  `Papers.arxiv_2607_05538.not_isCompletelyMonotoneOnIoi_div_comp_mul`: second-coefficient
  asymptotic expansion, exact second derivative at `0`, and local/global failure of complete
  monotonicity for `x ↦ g (t * x) / g x`.
* `Papers.arxiv_2607_05538.transferDenomCoeff`, `Papers.arxiv_2607_05538.transferNumerCoeff`,
  `Papers.arxiv_2607_05538.transferDenom`, `Papers.arxiv_2607_05538.transferNumer`,
  `Papers.arxiv_2607_05538.transferDenomComplex`,
  `Papers.arxiv_2607_05538.transferNumerComplex`: coefficient sequences and real/complex entire
  power-series functions of the transfer counterexample.
* `Papers.arxiv_2607_05538.backDiff_iterate_transferRatio`,
  `Papers.arxiv_2607_05538.isStrictlyCompletelyMonotoneSeq_transferRatio`,
  `Papers.arxiv_2607_05538.isCompletelyMonotoneSeq_transferRatio`,
  `Papers.arxiv_2607_05538.representsHausdorffMoment_transferRatio`: strict complete monotonicity,
  iterated backwards differences `2 ^ (-n - k)`, and Dirac Hausdorff moment representation of the
  coefficient ratio sequence `a_n / b_n = 2 ^ (-n)`.
* `Papers.arxiv_2607_05538.deriv2_transferNumer_div_transferDenom_zero`,
  `Papers.arxiv_2607_05538.not_completelyMonotoneOn_transferQuotient`,
  `Papers.arxiv_2607_05538.not_isCompletelyMonotoneOnIoi_transferQuotient`,
  `Papers.arxiv_2607_05538.not_baricz_coefficient_ratio_transfer`,
  `Papers.arxiv_2607_05538.not_baricz_coefficient_ratio_transfer_cm`,
  `Papers.arxiv_2607_05538.not_baricz_coefficient_ratio_transfer_entire`: exact negative second
  derivative `-23 / 16` at `0`, failure of complete monotonicity on every `(0, ε)`, and refutations
  of Baricz's coefficient-ratio transfer problem.

## Source correspondence

* `paper_v008.tex` (`\label{sec:transfer}`):
  - `\label{prop:second-coeff}`: `apply_zero_eq_one_of_sub_quad_isBigO`,
    `analyticAt_div_comp_mul`, `div_comp_mul_sub_quad_isBigO`, `deriv2_div_comp_mul_zero`,
    `deriv2_div_comp_mul_zero_lt_zero`, `not_completelyMonotoneOn_div_comp_mul`,
    `not_isCompletelyMonotoneOnIoi_div_comp_mul`.
  - `\label{cx:transfer}` (and Baricz Problem 4.3(c)): `transferDenomCoeff`,
    `transferDenomCoeff_def`, `transferDenomCoeff_pos`, `transferNumerCoeff`,
    `transferNumerCoeff_def`, `transferNumerCoeff_pos`, `transferNumerCoeff_div_transferDenomCoeff`,
    `backDiff_iterate_transferRatio`, `isStrictlyCompletelyMonotoneSeq_transferRatio`,
    `isCompletelyMonotoneSeq_transferRatio`, `representsHausdorffMoment_transferRatio`,
    `transferDenom`, `transferDenom_def`, `hasSum_transferDenom`, `transferDenom_eq_exp`,
    `transferDenom_pos`, `analyticAt_transferDenom`, `transferNumer`, `transferNumer_def`,
    `hasSum_transferNumer`, `transferNumer_eq_transferDenom_half`, `transferNumer_pos`,
    `transferDenomComplex`, `transferDenomComplex_def`, `hasSum_transferDenomComplex`,
    `transferDenomComplex_eq_exp`, `differentiable_transferDenomComplex`,
    `transferDenomComplex_ofReal`, `transferNumerComplex`, `transferNumerComplex_def`,
    `hasSum_transferNumerComplex`, `transferNumerComplex_eq_transferDenomComplex_half`,
    `differentiable_transferNumerComplex`, `transferNumerComplex_ofReal`,
    `transferDenom_sub_quad_isBigO`, `deriv2_transferNumer_div_transferDenom_zero`,
    `not_completelyMonotoneOn_transferQuotient`,
    `not_completelyMonotoneOn_transferQuotient_witness_one`,
    `not_isCompletelyMonotoneOnIoi_transferQuotient`,
    `not_baricz_coefficient_ratio_transfer`, `not_baricz_coefficient_ratio_transfer_cm`,
    `not_baricz_coefficient_ratio_transfer_entire`.

## Formalization notes

None.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Set
open scoped Topology ContDiff unitInterval Nat

namespace Papers.arxiv_2607_05538

/-! ### 1. Second-coefficient obstruction for rescaled analytic quotients -/

/-- Any function `g : ℝ → ℝ` satisfying `g(x) = 1 + p x + q x ^ 2 + O(x ^ 3)` as `x → 0` takes the
value `g 0 = 1`. -/
theorem apply_zero_eq_one_of_sub_quad_isBigO {g : ℝ → ℝ} {p q : ℝ}
    (hg_exp : (fun x : ℝ ↦ g x - (1 + p * x + q * x ^ 2)) =O[𝓝 0] (fun x : ℝ ↦ x ^ 3)) :
    g 0 = 1 := by
  have hnorm : (fun x : ℝ ↦ g x - (1 + p * x + q * x ^ 2)) =O[𝓝 (0 : ℝ)]
      (fun x : ℝ ↦ ‖x - 0‖ ^ 3) :=
    hg_exp.trans (isBigO_of_le _ fun x ↦ by simp)
  have h0 : (fun x : ℝ ↦ g x - (1 + p * x + q * x ^ 2)) 0 = 0 :=
    hnorm.eq_zero_of_norm_pow (by decide)
  dsimp only at h0
  linarith

private lemma deriv2_zero_of_sub_quad_isBigO {h : ℝ → ℝ} {a₀ a₁ a₂ : ℝ}
    (hh_an : AnalyticAt ℝ h 0)
    (hh_exp : (fun x : ℝ ↦ h x - (a₀ + a₁ * x + a₂ * x ^ 2)) =O[𝓝 0] (fun x : ℝ ↦ x ^ 3)) :
    deriv (deriv h) 0 = 2 * a₂ := by
  obtain ⟨r, hr, hball⟩ := hh_an.exists_ball_analyticOnNhd
  let s : Set ℝ := Metric.ball 0 r
  have hs_open : IsOpen s := Metric.isOpen_ball
  have h0s : (0 : ℝ) ∈ s := Metric.mem_ball_self hr
  have hs_nhds : s ∈ 𝓝 (0 : ℝ) := hs_open.mem_nhds h0s
  have hcd2 : ContDiffOn ℝ (2 : ℕ) h s := hball.analyticOn.contDiffOn hs_open.uniqueDiffOn
  have htay_within := taylor_isLittleO (convex_ball 0 r) h0s hcd2
  rw [nhdsWithin_eq_nhds.mpr hs_nhds] at htay_within
  have htay : (fun x : ℝ ↦ h x - taylorWithinEval h 2 s 0 x) =o[𝓝 0] (fun x : ℝ ↦ x ^ 2) := by
    simpa only [sub_zero] using htay_within
  have hexp_o2 : (fun x : ℝ ↦ h x - (a₀ + a₁ * x + a₂ * x ^ 2)) =o[𝓝 0] (fun x : ℝ ↦ x ^ 2) :=
    hh_exp.trans_isLittleO (isLittleO_pow_pow (by decide : 2 < 3))
  have hh0 : h 0 = a₀ := by
    have hnorm : (fun x : ℝ ↦ h x - (a₀ + a₁ * x + a₂ * x ^ 2)) =O[𝓝 (0 : ℝ)]
        (fun x : ℝ ↦ ‖x - 0‖ ^ 3) :=
      hh_exp.trans (isBigO_of_le _ fun x ↦ by simp)
    have h0 := hnorm.eq_zero_of_norm_pow (by decide)
    linarith
  have hd0 : deriv h 0 = a₁ := by
    have hexp_o1 : (fun x : ℝ ↦ h x - (a₀ + a₁ * x + a₂ * x ^ 2)) =o[𝓝 0] (fun x : ℝ ↦ x) := by
      simpa only [pow_one] using hh_exp.trans_isLittleO (isLittleO_pow_pow (by decide : 1 < 3))
    have hquad_o1 : (fun x : ℝ ↦ a₂ * x ^ 2) =o[𝓝 0] (fun x : ℝ ↦ x) :=
      (isLittleO_pow_id (by decide : 1 < 2)).const_mul_left a₂
    have hlin_o1 : (fun x : ℝ ↦ h x - a₀ - x * a₁) =o[𝓝 0] (fun x : ℝ ↦ x) := by
      convert hexp_o1.add hquad_o1 using 1
      ext x
      ring
    have hd_at : HasDerivAt h a₁ 0 := by
      rw [hasDerivAt_iff_isLittleO]
      simpa [hh0] using hlin_o1
    exact hd_at.deriv
  have hit1 : iteratedDerivWithin 1 h s 0 = deriv h 0 := by
    rw [iteratedDerivWithin_of_isOpen hs_open h0s, iteratedDeriv_one]
  have hit2 : iteratedDerivWithin 2 h s 0 = deriv (deriv h) 0 := by
    rw [iteratedDerivWithin_of_isOpen hs_open h0s, iteratedDeriv_succ, iteratedDeriv_one]
  have htay_eval : ∀ x : ℝ,
      taylorWithinEval h 2 s 0 x = a₀ + a₁ * x + (deriv (deriv h) 0 / 2) * x ^ 2 := fun x ↦ by
    rw [taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval, hit1, hit2, hh0, hd0]
    simp only [Nat.factorial]
    norm_num
    ring
  let d : ℝ := deriv (deriv h) 0 / 2 - a₂
  have hd_o2 : (fun x : ℝ ↦ d * x ^ 2) =o[𝓝 0] (fun x : ℝ ↦ x ^ 2) := by
    convert hexp_o2.sub htay using 1
    ext x
    rw [htay_eval x]
    dsimp only [d]
    ring
  have hd_zero : d = 0 := by
    by_contra hd_ne
    have hhalf : 0 < |d| / 2 := half_pos (abs_pos.mpr hd_ne)
    obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.eventually_nhds_iff.mp (isLittleO_iff.mp hd_o2 hhalf)
    have hx_mem : dist (ρ / 2) 0 < ρ := by
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hρ_pos)]
      exact half_lt_self hρ_pos
    have hbd := hρ hx_mem
    have hsq_pos : 0 < (ρ / 2) ^ 2 := sq_pos_of_pos (half_pos hρ_pos)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos hsq_pos] at hbd
    nlinarith
  dsimp only [d] at hd_zero
  linarith

/-- If `g : ℝ → ℝ` is analytic at `0` with `g 0 ≠ 0`, then for every `t : ℝ` the rescaled quotient
`x ↦ g (t * x) / g x` is analytic at `0`. -/
theorem analyticAt_div_comp_mul {g : ℝ → ℝ} (hg_an : AnalyticAt ℝ g 0) (hg0 : g 0 ≠ 0) (t : ℝ) :
    AnalyticAt ℝ (fun x : ℝ ↦ g (t * x) / g x) 0 := by
  have hnum : AnalyticAt ℝ (fun x : ℝ ↦ g (t * x)) 0 := by
    have h0 : AnalyticAt ℝ g (t * 0) := by simpa using hg_an
    exact h0.comp (analyticAt_const.mul analyticAt_id)
  exact hnum.div hg_an hg0

/-- Second-coefficient asymptotic expansion (`\label{prop:second-coeff}`, eq. (798)): if `g` is
analytic at `0` and `g(x) = 1 + p x + q x ^ 2 + O(x ^ 3)` as `x → 0`, then for every `t : ℝ`,
`g(t x) / g(x) = 1 + p (t - 1) x + (1 - t) (p ^ 2 - q (1 + t)) x ^ 2 + O(x ^ 3)` as `x → 0`. -/
theorem div_comp_mul_sub_quad_isBigO {g : ℝ → ℝ} {p q t : ℝ}
    (hg_an : AnalyticAt ℝ g 0)
    (hg_exp : (fun x : ℝ ↦ g x - (1 + p * x + q * x ^ 2)) =O[𝓝 0] (fun x : ℝ ↦ x ^ 3)) :
    (fun x : ℝ ↦
      g (t * x) / g x - (1 + p * (t - 1) * x + (1 - t) * (p ^ 2 - q * (1 + t)) * x ^ 2))
      =O[𝓝 0] (fun x : ℝ ↦ x ^ 3) := by
  have hg0 : g 0 = 1 := apply_zero_eq_one_of_sub_quad_isBigO hg_exp
  let P : ℝ → ℝ := fun x ↦ 1 + p * x + q * x ^ 2
  let Q : ℝ → ℝ := fun x ↦ 1 + p * (t - 1) * x + (1 - t) * (p ^ 2 - q * (1 + t)) * x ^ 2
  let R : ℝ → ℝ := fun x ↦ g x - P x
  have hRt : (fun x : ℝ ↦ R (t * x)) =O[𝓝 0] (fun x : ℝ ↦ x ^ 3) := by
    have hcomp : (fun x : ℝ ↦ R (t * x)) =O[𝓝 0] (fun x : ℝ ↦ (t * x) ^ 3) := by
      have htend : Tendsto (fun x : ℝ ↦ t * x) (𝓝 0) (𝓝 0) :=
        ((continuous_const.mul continuous_id).tendsto 0).trans (by simp)
      exact hg_exp.comp_tendsto htend
    have hpow : (fun x : ℝ ↦ (t * x) ^ 3) =O[𝓝 0] (fun x : ℝ ↦ x ^ 3) := by
      simpa [mul_pow] using (isBigO_refl (fun x : ℝ ↦ x ^ 3) (𝓝 0)).const_mul_left (t ^ 3)
    exact hcomp.trans hpow
  have hQ_bdd : Q =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
    have hQ_cont : Continuous Q := by dsimp only [Q]; fun_prop
    exact hQ_cont.continuousAt.isBigO
  have hQR : (fun x : ℝ ↦ Q x * R x) =O[𝓝 0] (fun x : ℝ ↦ x ^ 3) := by
    simpa using hQ_bdd.mul hg_exp
  let L : ℝ → ℝ := fun x ↦
    -(p * (1 - t) * (p ^ 2 - q * (1 + t)) + q * p * (t - 1) +
      q * (1 - t) * (p ^ 2 - q * (1 + t)) * x)
  have hL_bdd : L =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
    have hL_cont : Continuous L := by dsimp only [L]; fun_prop
    exact hL_cont.continuousAt.isBigO
  have hpoly : (fun x : ℝ ↦ P (t * x) - P x * Q x) =O[𝓝 0] (fun x : ℝ ↦ x ^ 3) := by
    have hid : ∀ x : ℝ, P (t * x) - P x * Q x = L x * x ^ 3 := fun x ↦ by
      dsimp only [P, Q, L]
      ring
    simpa [hid] using hL_bdd.mul (isBigO_refl (fun x : ℝ ↦ x ^ 3) (𝓝 0))
  have hnum : (fun x : ℝ ↦ g (t * x) - g x * Q x) =O[𝓝 0] (fun x : ℝ ↦ x ^ 3) := by
    have hdecomp : ∀ x : ℝ,
        g (t * x) - g x * Q x = (P (t * x) - P x * Q x) + R (t * x) - Q x * R x := fun x ↦ by
      dsimp only [R]
      ring
    simpa [hdecomp] using (hpoly.add hRt).sub hQR
  have hinv_cont : ContinuousAt (fun x : ℝ ↦ (g x)⁻¹) 0 :=
    hg_an.continuousAt.inv₀ (by rw [hg0]; exact one_ne_zero)
  have hinv_bdd : (fun x : ℝ ↦ (g x)⁻¹) =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) := hinv_cont.isBigO
  have hne : ∀ᶠ x in 𝓝 (0 : ℝ), g x ≠ 0 :=
    hg_an.continuousAt.eventually_ne (by rw [hg0]; exact one_ne_zero)
  refine ((hnum.mul hinv_bdd).congr' ?_ (Eventually.of_forall fun x ↦ mul_one (x ^ 3)))
  filter_upwards [hne] with x hx
  dsimp only [Q]
  field_simp [hx]

/-- Exact second derivative at `0` of the rescaled quotient `x ↦ g (t * x) / g x`
(`\label{prop:second-coeff}`): `(f / g)''(0) = 2 * (1 - t) * (p ^ 2 - q * (1 + t))`. -/
theorem deriv2_div_comp_mul_zero {g : ℝ → ℝ} {p q t : ℝ}
    (hg_an : AnalyticAt ℝ g 0)
    (hg_exp : (fun x : ℝ ↦ g x - (1 + p * x + q * x ^ 2)) =O[𝓝 0] (fun x : ℝ ↦ x ^ 3)) :
    deriv (deriv (fun x : ℝ ↦ g (t * x) / g x)) 0 = 2 * (1 - t) * (p ^ 2 - q * (1 + t)) := by
  have hg0 : g 0 ≠ 0 := by rw [apply_zero_eq_one_of_sub_quad_isBigO hg_exp]; exact one_ne_zero
  have h_an : AnalyticAt ℝ (fun x : ℝ ↦ g (t * x) / g x) 0 := analyticAt_div_comp_mul hg_an hg0 t
  have h_exp := div_comp_mul_sub_quad_isBigO (t := t) hg_an hg_exp
  rw [deriv2_zero_of_sub_quad_isBigO h_an h_exp]
  ring

/-- When `0 < t < 1` and `p ^ 2 < q * (1 + t)`, the second derivative at `0` of
`x ↦ g (t * x) / g x` is strictly negative (`\label{prop:second-coeff}`). -/
theorem deriv2_div_comp_mul_zero_lt_zero {g : ℝ → ℝ} {p q t : ℝ}
    (hg_an : AnalyticAt ℝ g 0)
    (hg_exp : (fun x : ℝ ↦ g x - (1 + p * x + q * x ^ 2)) =O[𝓝 0] (fun x : ℝ ↦ x ^ 3))
    (_ht0 : 0 < t) (ht1 : t < 1) (hpq : p ^ 2 < q * (1 + t)) :
    deriv (deriv (fun x : ℝ ↦ g (t * x) / g x)) 0 < 0 := by
  rw [deriv2_div_comp_mul_zero hg_an hg_exp]
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hsub : p ^ 2 - q * (1 + t) < 0 := sub_neg.mpr hpq
  nlinarith

/-- Second-coefficient obstruction to local complete monotonicity (`\label{prop:second-coeff}`): if
`g` is analytic at `0` with `g(x) = 1 + p x + q x ^ 2 + O(x ^ 3)`, `0 < t < 1`, and
`p ^ 2 < q (1 + t)`, then `x ↦ g (t * x) / g x` is not completely monotone on `(0, ε)` for any
`ε > 0`. -/
theorem not_completelyMonotoneOn_div_comp_mul {g : ℝ → ℝ} {p q t ε : ℝ}
    (hg_an : AnalyticAt ℝ g 0)
    (hg_exp : (fun x : ℝ ↦ g x - (1 + p * x + q * x ^ 2)) =O[𝓝 0] (fun x : ℝ ↦ x ^ 3))
    (ht0 : 0 < t) (ht1 : t < 1) (hpq : p ^ 2 < q * (1 + t)) (hε : 0 < ε) :
    ¬ TauCeti.CompletelyMonotoneOn (fun x : ℝ ↦ g (t * x) / g x) (Ioo 0 ε) := by
  let h : ℝ → ℝ := fun x ↦ g (t * x) / g x
  have hg0 : g 0 ≠ 0 := by rw [apply_zero_eq_one_of_sub_quad_isBigO hg_exp]; exact one_ne_zero
  have hh_an : AnalyticAt ℝ h 0 := analyticAt_div_comp_mul hg_an hg0 t
  have hcont : ContinuousAt (deriv (deriv h)) 0 := (hh_an.deriv.deriv).continuousAt
  have hd2_neg : deriv (deriv h) 0 < 0 := deriv2_div_comp_mul_zero_lt_zero hg_an hg_exp ht0 ht1 hpq
  have hev : ∀ᶠ x in 𝓝 (0 : ℝ), deriv (deriv h) x < 0 :=
    hcont.tendsto.eventually (gt_mem_nhds hd2_neg)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
  let x₀ : ℝ := min (ε / 2) (δ / 2)
  have hx₀_pos : 0 < x₀ := lt_min (half_pos hε) (half_pos hδ_pos)
  have hx₀_lt_ε : x₀ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hx₀_lt_δ : dist x₀ 0 < δ := by
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hx₀_pos]
    exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ_pos)
  exact not_completelyMonotoneOn_Ioo_of_deriv2_neg ⟨hx₀_pos, hx₀_lt_ε⟩ (hδ hx₀_lt_δ)

/-- Under the hypotheses of Proposition 6.1 (`\label{prop:second-coeff}`), `x ↦ g (t * x) / g x` is
not completely monotone on the open half-line `(0, ∞)`. -/
theorem not_isCompletelyMonotoneOnIoi_div_comp_mul {g : ℝ → ℝ} {p q t : ℝ}
    (hg_an : AnalyticAt ℝ g 0)
    (hg_exp : (fun x : ℝ ↦ g x - (1 + p * x + q * x ^ 2)) =O[𝓝 0] (fun x : ℝ ↦ x ^ 3))
    (ht0 : 0 < t) (ht1 : t < 1) (hpq : p ^ 2 < q * (1 + t)) :
    ¬ TauCeti.IsCompletelyMonotoneOnIoi (fun x : ℝ ↦ g (t * x) / g x) := by
  let h : ℝ → ℝ := fun x ↦ g (t * x) / g x
  have hg0 : g 0 ≠ 0 := by rw [apply_zero_eq_one_of_sub_quad_isBigO hg_exp]; exact one_ne_zero
  have hh_an : AnalyticAt ℝ h 0 := analyticAt_div_comp_mul hg_an hg0 t
  have hcont : ContinuousAt (deriv (deriv h)) 0 := (hh_an.deriv.deriv).continuousAt
  have hd2_neg : deriv (deriv h) 0 < 0 := deriv2_div_comp_mul_zero_lt_zero hg_an hg_exp ht0 ht1 hpq
  have hev : ∀ᶠ x in 𝓝 (0 : ℝ), deriv (deriv h) x < 0 :=
    hcont.tendsto.eventually (gt_mem_nhds hd2_neg)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
  have hx₀_pos : 0 < δ / 2 := half_pos hδ_pos
  have hx₀_lt_δ : dist (δ / 2) 0 < δ := by
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hx₀_pos]
    exact half_lt_self hδ_pos
  exact not_isCompletelyMonotoneOnIoi_of_deriv2_neg hx₀_pos (hδ hx₀_lt_δ)

/-! ### 2. Entire power-series counterexample to Baricz's coefficient-ratio transfer problem -/

/-- Taylor coefficient sequence `b_n` of the denominator
`g(x) = 1 + x / 4 + x ^ 2 + ∑_{n ≥ 3} x ^ n / n!` in `\label{cx:transfer}`: `b_0 = 1`,
`b_1 = 1 / 4`, `b_2 = 1`, and `b_n = 1 / n!` for `n ≥ 3`. -/
def transferDenomCoeff : ℕ → ℝ
  | 0 => 1
  | 1 => 1 / 4
  | 2 => 1
  | n + 3 => ((n + 3)! : ℝ)⁻¹

/-- Equation-level unfolding of `transferDenomCoeff`. -/
theorem transferDenomCoeff_def (n : ℕ) :
    transferDenomCoeff n =
      match n with
      | 0 => 1
      | 1 => 1 / 4
      | 2 => 1
      | m + 3 => ((m + 3)! : ℝ)⁻¹ := by
  cases n with
  | zero => rfl
  | succ n =>
    cases n with
    | zero => rfl
    | succ n =>
      cases n with
      | zero => rfl
      | succ m => rfl

/-- Evaluation `transferDenomCoeff 0 = 1`. -/
@[simp, grind =]
theorem transferDenomCoeff_zero : transferDenomCoeff 0 = 1 := by rfl

/-- Evaluation `transferDenomCoeff 1 = 1 / 4`. -/
@[simp, grind =]
theorem transferDenomCoeff_one : transferDenomCoeff 1 = 1 / 4 := by rfl

/-- Evaluation `transferDenomCoeff 2 = 1`. -/
@[simp, grind =]
theorem transferDenomCoeff_two : transferDenomCoeff 2 = 1 := by rfl

/-- Evaluation `transferDenomCoeff (n + 3) = ((n + 3)!)⁻¹`. -/
@[simp, grind =]
theorem transferDenomCoeff_add_three (n : ℕ) :
    transferDenomCoeff (n + 3) = ((n + 3)! : ℝ)⁻¹ := by rfl

/-- Every Taylor coefficient `b_n = transferDenomCoeff n` is strictly positive. -/
theorem transferDenomCoeff_pos (n : ℕ) : 0 < transferDenomCoeff n := by
  match n with
  | 0 => norm_num
  | 1 => norm_num
  | 2 => norm_num
  | m + 3 =>
    rw [transferDenomCoeff_add_three]
    positivity

/-- Taylor coefficient sequence `a_n = 2 ^ (-n) * b_n` of the numerator `f(x) = g(x / 2)` in
`\label{cx:transfer}`. -/
def transferNumerCoeff (n : ℕ) : ℝ :=
  (2 : ℝ)⁻¹ ^ n * transferDenomCoeff n

/-- Function-level unfolding of `transferNumerCoeff`. -/
theorem transferNumerCoeff_def :
    transferNumerCoeff = fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n * transferDenomCoeff n := by rfl

/-- Pointwise evaluation `transferNumerCoeff n = 2⁻¹ ^ n * transferDenomCoeff n`. -/
@[simp, grind =]
theorem transferNumerCoeff_apply (n : ℕ) :
    transferNumerCoeff n = (2 : ℝ)⁻¹ ^ n * transferDenomCoeff n := by rfl

/-- Every Taylor coefficient `a_n = transferNumerCoeff n` is strictly positive. -/
theorem transferNumerCoeff_pos (n : ℕ) : 0 < transferNumerCoeff n := by
  rw [transferNumerCoeff_apply]
  exact mul_pos (by positivity) (transferDenomCoeff_pos n)

/-- The coefficient ratio `a_n / b_n` equals `2 ^ (-n)` for all `n : ℕ`. -/
theorem transferNumerCoeff_div_transferDenomCoeff (n : ℕ) :
    transferNumerCoeff n / transferDenomCoeff n = (2 : ℝ)⁻¹ ^ n := by
  rw [transferNumerCoeff_apply, mul_div_cancel_right₀ _ (transferDenomCoeff_pos n).ne']

/-- Explicit iterated backwards difference formula (`\label{cx:transfer}`, eq. (835)):
`Δ ^ k (a_n / b_n) = 2 ^ (-n - k)` for all `k, n : ℕ`. -/
theorem backDiff_iterate_transferRatio (k n : ℕ) :
    (backDiff^[k] (fun m : ℕ ↦ transferNumerCoeff m / transferDenomCoeff m)) n =
      (2 : ℝ)⁻¹ ^ (n + k) := by
  simp only [transferNumerCoeff_div_transferDenomCoeff]
  rw [backDiff_iterate_pow, show (1 - (2 : ℝ)⁻¹) = (2 : ℝ)⁻¹ by norm_num, ← pow_add, add_comm]

/-- The coefficient ratio sequence `n ↦ a_n / b_n = 2 ^ (-n)` is strictly completely monotone
(`\label{cx:transfer}`). -/
theorem isStrictlyCompletelyMonotoneSeq_transferRatio :
    IsStrictlyCompletelyMonotoneSeq (fun n : ℕ ↦ transferNumerCoeff n / transferDenomCoeff n) := by
  simp only [transferNumerCoeff_div_transferDenomCoeff]
  exact isStrictlyCompletelyMonotoneSeq_pow (by norm_num) (by norm_num)

/-- The coefficient ratio sequence `n ↦ a_n / b_n = 2 ^ (-n)` is completely monotone. -/
theorem isCompletelyMonotoneSeq_transferRatio :
    TauCeti.IsCompletelyMonotoneSeq (fun n : ℕ ↦ transferNumerCoeff n / transferDenomCoeff n) :=
  isStrictlyCompletelyMonotoneSeq_transferRatio.isCompletelyMonotoneSeq

/-- The coefficient ratio sequence `n ↦ a_n / b_n = 2 ^ (-n)` is the Hausdorff moment sequence of
the Dirac point mass at `1 / 2 ∈ [0, 1]` (`\label{cx:transfer}`). -/
theorem representsHausdorffMoment_transferRatio :
    TauCeti.RepresentsHausdorffMoment
      (Measure.dirac ⟨(2 : ℝ)⁻¹, ⟨by norm_num, by norm_num⟩⟩)
      (fun n : ℕ ↦ transferNumerCoeff n / transferDenomCoeff n) := by
  simp only [transferNumerCoeff_div_transferDenomCoeff]
  exact TauCeti.RepresentsHausdorffMoment.dirac ⟨(2 : ℝ)⁻¹, ⟨by norm_num, by norm_num⟩⟩

/-- Real power-series denominator `g(x) = ∑' n, b_n x ^ n` of `\label{cx:transfer}`. -/
def transferDenom (x : ℝ) : ℝ :=
  ∑' n : ℕ, transferDenomCoeff n * x ^ n

/-- Function-level unfolding of `transferDenom`. -/
theorem transferDenom_def :
    transferDenom = fun x : ℝ ↦ ∑' n : ℕ, transferDenomCoeff n * x ^ n := by rfl

/-- Pointwise evaluation of `transferDenom` as its defining `tsum`. -/
theorem transferDenom_apply (x : ℝ) :
    transferDenom x = ∑' n : ℕ, transferDenomCoeff n * x ^ n := by rfl

/-- Real power-series numerator `f(x) = ∑' n, a_n x ^ n` of `\label{cx:transfer}`. -/
def transferNumer (x : ℝ) : ℝ :=
  ∑' n : ℕ, transferNumerCoeff n * x ^ n

/-- Function-level unfolding of `transferNumer`. -/
theorem transferNumer_def :
    transferNumer = fun x : ℝ ↦ ∑' n : ℕ, transferNumerCoeff n * x ^ n := by rfl

/-- Pointwise evaluation of `transferNumer` as its defining `tsum`. -/
theorem transferNumer_apply (x : ℝ) :
    transferNumer x = ∑' n : ℕ, transferNumerCoeff n * x ^ n := by rfl

/-- Complex entire extension `g(z) = ∑' n, b_n z ^ n` of the denominator in `\label{cx:transfer}`.
-/
def transferDenomComplex (z : ℂ) : ℂ :=
  ∑' n : ℕ, (transferDenomCoeff n : ℂ) * z ^ n

/-- Function-level unfolding of `transferDenomComplex`. -/
theorem transferDenomComplex_def :
    transferDenomComplex = fun z : ℂ ↦ ∑' n : ℕ, (transferDenomCoeff n : ℂ) * z ^ n := by rfl

/-- Pointwise evaluation of `transferDenomComplex` as its defining `tsum`. -/
theorem transferDenomComplex_apply (z : ℂ) :
    transferDenomComplex z = ∑' n : ℕ, (transferDenomCoeff n : ℂ) * z ^ n := by rfl

/-- Complex entire extension `f(z) = ∑' n, a_n z ^ n` of the numerator in `\label{cx:transfer}`. -/
def transferNumerComplex (z : ℂ) : ℂ :=
  ∑' n : ℕ, (transferNumerCoeff n : ℂ) * z ^ n

/-- Function-level unfolding of `transferNumerComplex`. -/
theorem transferNumerComplex_def :
    transferNumerComplex = fun z : ℂ ↦ ∑' n : ℕ, (transferNumerCoeff n : ℂ) * z ^ n := by rfl

/-- Pointwise evaluation of `transferNumerComplex` as its defining `tsum`. -/
theorem transferNumerComplex_apply (z : ℂ) :
    transferNumerComplex z = ∑' n : ℕ, (transferNumerCoeff n : ℂ) * z ^ n := by rfl

/-- For every `x : ℝ`, the power series `∑ b_n x ^ n` converges to
`Real.exp x - 3 / 4 * x + 1 / 2 * x ^ 2`. -/
theorem hasSum_transferDenom (x : ℝ) :
    HasSum (fun n : ℕ ↦ transferDenomCoeff n * x ^ n)
      (Real.exp x - 3 / 4 * x + 1 / 2 * x ^ 2) := by
  have hexp : HasSum (fun n : ℕ ↦ x ^ n / (n ! : ℝ)) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp x
  let d : ℕ → ℝ := fun n ↦ transferDenomCoeff n * x ^ n - x ^ n / (n ! : ℝ)
  have hd_supp : ∀ n ∉ ({0, 1, 2} : Finset ℕ), d n = 0 := by
    intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 3 := ⟨n - 3, by omega⟩
    simp only [d, transferDenomCoeff_add_three]
    ring
  have hd_fin : HasSum d (∑ i ∈ ({0, 1, 2} : Finset ℕ), d i) :=
    hasSum_sum_of_ne_finset_zero hd_supp
  have hd_eval : ∑ i ∈ ({0, 1, 2} : Finset ℕ), d i = -3 / 4 * x + 1 / 2 * x ^ 2 := by
    simp only [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
      Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton, d,
      transferDenomCoeff_zero, transferDenomCoeff_one, transferDenomCoeff_two, Nat.factorial]
    norm_num
    ring
  rw [hd_eval] at hd_fin
  have hsum := hexp.add hd_fin
  have hfun : (fun n : ℕ ↦ x ^ n / (n ! : ℝ) + d n) = fun n ↦ transferDenomCoeff n * x ^ n := by
    ext n
    dsimp only [d]
    ring
  have hval : Real.exp x + (-3 / 4 * x + 1 / 2 * x ^ 2) =
      Real.exp x - 3 / 4 * x + 1 / 2 * x ^ 2 := by ring
  rwa [hfun, hval] at hsum

/-- Closed-form exponential identity `transferDenom x = Real.exp x - 3 / 4 * x + 1 / 2 * x ^ 2` for
all `x : ℝ`. -/
theorem transferDenom_eq_exp (x : ℝ) :
    transferDenom x = Real.exp x - 3 / 4 * x + 1 / 2 * x ^ 2 :=
  (hasSum_transferDenom x).tsum_eq

/-- Evaluation `transferDenom 0 = 1`. -/
@[simp, grind =]
theorem transferDenom_zero : transferDenom 0 = 1 := by
  rw [transferDenom_eq_exp]
  simp

/-- The denominator `transferDenom x` is strictly positive for every `x : ℝ` (so `f / g` has no real
poles anywhere on `ℝ`). -/
theorem transferDenom_pos (x : ℝ) : 0 < transferDenom x := by
  rw [transferDenom_eq_exp]
  rcases le_or_gt 0 x with hx | hx
  · have hexp : x + 1 ≤ Real.exp x := Real.add_one_le_exp x
    have hsq : 0 ≤ x ^ 2 := sq_nonneg x
    linarith
  · have hexp : 0 < Real.exp x := Real.exp_pos x
    have hsq : 0 ≤ x ^ 2 := sq_nonneg x
    linarith

private lemma hasSum_transferNumer_aux (x : ℝ) :
    HasSum (fun n : ℕ ↦ transferNumerCoeff n * x ^ n) (transferDenom (x / 2)) := by
  rw [transferDenom_eq_exp]
  have h := hasSum_transferDenom (x / 2)
  have hfun : (fun n : ℕ ↦ transferDenomCoeff n * (x / 2) ^ n) =
      (fun n : ℕ ↦ transferNumerCoeff n * x ^ n) := by
    ext n
    rw [transferNumerCoeff_apply]
    ring
  rwa [hfun] at h

/-- Scaling relation `transferNumer x = transferDenom (x / 2)` for all `x : ℝ`. -/
theorem transferNumer_eq_transferDenom_half (x : ℝ) :
    transferNumer x = transferDenom (x / 2) :=
  (hasSum_transferNumer_aux x).tsum_eq

/-- For every `x : ℝ`, the numerator power series `∑ a_n x ^ n` converges to `transferNumer x`. -/
theorem hasSum_transferNumer (x : ℝ) :
    HasSum (fun n : ℕ ↦ transferNumerCoeff n * x ^ n) (transferNumer x) := by
  rw [transferNumer_eq_transferDenom_half]
  exact hasSum_transferNumer_aux x

/-- Closed-form exponential identity
`transferNumer x = Real.exp (x / 2) - 3 / 8 * x + 1 / 8 * x ^ 2` for all `x : ℝ`. -/
theorem transferNumer_eq_exp (x : ℝ) :
    transferNumer x = Real.exp (x / 2) - 3 / 8 * x + 1 / 8 * x ^ 2 := by
  rw [transferNumer_eq_transferDenom_half, transferDenom_eq_exp]
  ring

/-- The numerator `transferNumer x` is strictly positive for every `x : ℝ`. -/
theorem transferNumer_pos (x : ℝ) : 0 < transferNumer x := by
  rw [transferNumer_eq_transferDenom_half]
  exact transferDenom_pos (x / 2)

/-- For every `z : ℂ`, the complex power series `∑ b_n z ^ n` converges to
`Complex.exp z - 3 / 4 * z + 1 / 2 * z ^ 2`. -/
theorem hasSum_transferDenomComplex (z : ℂ) :
    HasSum (fun n : ℕ ↦ (transferDenomCoeff n : ℂ) * z ^ n)
      (Complex.exp z - 3 / 4 * z + 1 / 2 * z ^ 2) := by
  have hexp : HasSum (fun n : ℕ ↦ z ^ n / (n ! : ℂ)) (Complex.exp z) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp z
  let d : ℕ → ℂ := fun n ↦ (transferDenomCoeff n : ℂ) * z ^ n - z ^ n / (n ! : ℂ)
  have hd_supp : ∀ n ∉ ({0, 1, 2} : Finset ℕ), d n = 0 := by
    intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 3 := ⟨n - 3, by omega⟩
    simp only [d, transferDenomCoeff_add_three, Complex.ofReal_inv, Complex.ofReal_natCast]
    ring
  have hd_fin : HasSum d (∑ i ∈ ({0, 1, 2} : Finset ℕ), d i) :=
    hasSum_sum_of_ne_finset_zero hd_supp
  have hd_eval : ∑ i ∈ ({0, 1, 2} : Finset ℕ), d i = -3 / 4 * z + 1 / 2 * z ^ 2 := by
    simp only [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
      Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton, d,
      transferDenomCoeff_zero, transferDenomCoeff_one, transferDenomCoeff_two, Nat.factorial]
    push_cast
    ring
  rw [hd_eval] at hd_fin
  have hsum := hexp.add hd_fin
  have hfun : (fun n : ℕ ↦ z ^ n / (n ! : ℂ) + d n) =
      fun n ↦ (transferDenomCoeff n : ℂ) * z ^ n := by
    ext n
    dsimp only [d]
    ring
  have hval : Complex.exp z + (-3 / 4 * z + 1 / 2 * z ^ 2) =
      Complex.exp z - 3 / 4 * z + 1 / 2 * z ^ 2 := by ring
  rwa [hfun, hval] at hsum

/-- Closed-form complex identity
`transferDenomComplex z = Complex.exp z - 3 / 4 * z + 1 / 2 * z ^ 2` for all `z : ℂ`. -/
theorem transferDenomComplex_eq_exp (z : ℂ) :
    transferDenomComplex z = Complex.exp z - 3 / 4 * z + 1 / 2 * z ^ 2 :=
  (hasSum_transferDenomComplex z).tsum_eq

/-- The complex denominator `transferDenomComplex` is an entire holomorphic function on `ℂ`. -/
theorem differentiable_transferDenomComplex : Differentiable ℂ transferDenomComplex := by
  have heq : transferDenomComplex = fun z : ℂ ↦ Complex.exp z - 3 / 4 * z + 1 / 2 * z ^ 2 :=
    funext transferDenomComplex_eq_exp
  rw [heq]
  fun_prop

/-- Compatibility of `transferDenomComplex` with `transferDenom` on the real axis. -/
@[simp, norm_cast]
theorem transferDenomComplex_ofReal (x : ℝ) :
    transferDenomComplex (x : ℂ) = (transferDenom x : ℂ) := by
  rw [transferDenomComplex_eq_exp, transferDenom_eq_exp]
  push_cast
  ring

private lemma hasSum_transferNumerComplex_aux (z : ℂ) :
    HasSum (fun n : ℕ ↦ (transferNumerCoeff n : ℂ) * z ^ n)
      (transferDenomComplex (z / 2)) := by
  rw [transferDenomComplex_eq_exp]
  have h := hasSum_transferDenomComplex (z / 2)
  have hfun : (fun n : ℕ ↦ (transferDenomCoeff n : ℂ) * (z / 2) ^ n) =
      (fun n : ℕ ↦ (transferNumerCoeff n : ℂ) * z ^ n) := by
    ext n
    rw [transferNumerCoeff_apply]
    push_cast
    ring
  rwa [hfun] at h

/-- Complex scaling relation `transferNumerComplex z = transferDenomComplex (z / 2)` for all
`z : ℂ`. -/
theorem transferNumerComplex_eq_transferDenomComplex_half (z : ℂ) :
    transferNumerComplex z = transferDenomComplex (z / 2) :=
  (hasSum_transferNumerComplex_aux z).tsum_eq

/-- For every `z : ℂ`, the complex numerator power series `∑ a_n z ^ n` converges to
`transferNumerComplex z`. -/
theorem hasSum_transferNumerComplex (z : ℂ) :
    HasSum (fun n : ℕ ↦ (transferNumerCoeff n : ℂ) * z ^ n) (transferNumerComplex z) := by
  rw [transferNumerComplex_eq_transferDenomComplex_half]
  exact hasSum_transferNumerComplex_aux z

/-- The complex numerator `transferNumerComplex` is an entire holomorphic function on `ℂ`. -/
theorem differentiable_transferNumerComplex : Differentiable ℂ transferNumerComplex := by
  have heq : transferNumerComplex = fun z : ℂ ↦ transferDenomComplex (z / 2) :=
    funext transferNumerComplex_eq_transferDenomComplex_half
  rw [heq]
  exact differentiable_transferDenomComplex.comp (differentiable_id.div_const 2)

/-- Compatibility of `transferNumerComplex` with `transferNumer` on the real axis. -/
@[simp, norm_cast]
theorem transferNumerComplex_ofReal (x : ℝ) :
    transferNumerComplex (x : ℂ) = (transferNumer x : ℂ) := by
  rw [transferNumerComplex_eq_transferDenomComplex_half, transferNumer_eq_transferDenom_half,
    ← Complex.ofReal_ofNat, ← Complex.ofReal_div, transferDenomComplex_ofReal]

/-- The real denominator `transferDenom` is real-analytic at every point `x : ℝ`. -/
theorem analyticAt_transferDenom (x : ℝ) : AnalyticAt ℝ transferDenom x := by
  have heq : transferDenom = fun y : ℝ ↦ Real.exp y - 3 / 4 * y + 1 / 2 * y ^ 2 :=
    funext transferDenom_eq_exp
  rw [heq]
  fun_prop

/-- Quadratic expansion `transferDenom x = 1 + (1 / 4) * x + x ^ 2 + O(x ^ 3)` at `0`. -/
theorem transferDenom_sub_quad_isBigO :
    (fun x : ℝ ↦ transferDenom x - (1 + (1 / 4) * x + 1 * x ^ 2)) =O[𝓝 0] (fun x : ℝ ↦ x ^ 3) := by
  have hexp := Real.exp_sub_sum_range_isBigO_pow 3
  refine hexp.congr' ?_ EventuallyEq.rfl
  refine Eventually.of_forall fun x ↦ ?_
  dsimp only
  rw [transferDenom_eq_exp]
  simp only [Finset.sum_range_succ, Nat.factorial]
  norm_num
  ring

/-- Exact second derivative `(f / g)''(0) = -23 / 16` for the counterexample quotient
`x ↦ transferNumer x / transferDenom x` (`\label{cx:transfer}`, eq. (844)). -/
theorem deriv2_transferNumer_div_transferDenom_zero :
    deriv (deriv (fun x : ℝ ↦ transferNumer x / transferDenom x)) 0 = -23 / 16 := by
  have hfun : (fun x : ℝ ↦ transferNumer x / transferDenom x) =
      (fun x : ℝ ↦ transferDenom ((1 / 2 : ℝ) * x) / transferDenom x) := by
    ext x
    rw [transferNumer_eq_transferDenom_half, one_div_mul_eq_div]
  rw [hfun, deriv2_div_comp_mul_zero (analyticAt_transferDenom 0) transferDenom_sub_quad_isBigO]
  norm_num

/-- For every `ε > 0`, the quotient `x ↦ transferNumer x / transferDenom x` is not completely
monotone on `(0, ε)` (`\label{cx:transfer}`). -/
theorem not_completelyMonotoneOn_transferQuotient {ε : ℝ} (hε : 0 < ε) :
    ¬ TauCeti.CompletelyMonotoneOn (fun x : ℝ ↦ transferNumer x / transferDenom x) (Ioo 0 ε) := by
  have hfun : (fun x : ℝ ↦ transferNumer x / transferDenom x) =
      (fun x : ℝ ↦ transferDenom ((1 / 2 : ℝ) * x) / transferDenom x) := by
    ext x
    rw [transferNumer_eq_transferDenom_half, one_div_mul_eq_div]
  rw [hfun]
  exact not_completelyMonotoneOn_div_comp_mul (analyticAt_transferDenom 0)
    transferDenom_sub_quad_isBigO (by norm_num) (by norm_num) (by norm_num) hε

/-- Concrete interval witness at `ε = 1` (`\label{cx:transfer}`): the quotient
`x ↦ transferNumer x / transferDenom x` is not completely monotone on `(0, 1)`. -/
theorem not_completelyMonotoneOn_transferQuotient_witness_one :
    ¬ TauCeti.CompletelyMonotoneOn (fun x : ℝ ↦ transferNumer x / transferDenom x) (Ioo 0 1) :=
  not_completelyMonotoneOn_transferQuotient one_pos

/-- The quotient `x ↦ transferNumer x / transferDenom x` is not completely monotone on `(0, ∞)`. -/
theorem not_isCompletelyMonotoneOnIoi_transferQuotient :
    ¬ TauCeti.IsCompletelyMonotoneOnIoi (fun x : ℝ ↦ transferNumer x / transferDenom x) := by
  have hfun : (fun x : ℝ ↦ transferNumer x / transferDenom x) =
      (fun x : ℝ ↦ transferDenom ((1 / 2 : ℝ) * x) / transferDenom x) := by
    ext x
    rw [transferNumer_eq_transferDenom_half, one_div_mul_eq_div]
  rw [hfun]
  exact not_isCompletelyMonotoneOnIoi_div_comp_mul (analyticAt_transferDenom 0)
    transferDenom_sub_quad_isBigO (by norm_num) (by norm_num) (by norm_num)

/-- Negative solution to Baricz's Problem 4.3(c) (`\label{cx:transfer}`): there exist power series
`f(x) = ∑ a_n x ^ n` and `g(x) = ∑ b_n x ^ n` converging on `(-r, r)` (`r > 0`) with `b_n > 0` for
all `n` and strictly completely monotone ratio sequence `a_n / b_n`, whose quotient `f / g` is not
completely monotone on `(0, r)`. -/
theorem not_baricz_coefficient_ratio_transfer :
    ¬ ∀ (a b : ℕ → ℝ) (f g : ℝ → ℝ) (r : ℝ), 0 < r →
      (∀ x ∈ Ioo (-r) r, HasSum (fun n ↦ a n * x ^ n) (f x) ∧
        HasSum (fun n ↦ b n * x ^ n) (g x)) →
      (∀ n : ℕ, 0 < b n) →
      IsStrictlyCompletelyMonotoneSeq (fun n ↦ a n / b n) →
      TauCeti.CompletelyMonotoneOn (fun x ↦ f x / g x) (Ioo 0 r) := by
  intro h
  exact not_completelyMonotoneOn_transferQuotient one_pos
    (h transferNumerCoeff transferDenomCoeff transferNumer transferDenom 1 one_pos
      (fun x _ ↦ ⟨hasSum_transferNumer x, transferDenom_eq_exp x ▸ hasSum_transferDenom x⟩)
      transferDenomCoeff_pos isStrictlyCompletelyMonotoneSeq_transferRatio)

/-- Negative solution to the non-strict completely-monotone sequence variant of Baricz's
Problem 4.3(c) (`\label{cx:transfer}`). -/
theorem not_baricz_coefficient_ratio_transfer_cm :
    ¬ ∀ (a b : ℕ → ℝ) (f g : ℝ → ℝ) (r : ℝ), 0 < r →
      (∀ x ∈ Ioo (-r) r, HasSum (fun n ↦ a n * x ^ n) (f x) ∧
        HasSum (fun n ↦ b n * x ^ n) (g x)) →
      (∀ n : ℕ, 0 < b n) →
      TauCeti.IsCompletelyMonotoneSeq (fun n ↦ a n / b n) →
      TauCeti.CompletelyMonotoneOn (fun x ↦ f x / g x) (Ioo 0 r) := by
  intro h
  exact not_baricz_coefficient_ratio_transfer fun a b f g r hr hsum hb hstrict ↦
    h a b f g r hr hsum hb hstrict.isCompletelyMonotoneSeq

/-- Global entire-series refutation of Baricz's Problem 4.3(c) on `(0, ∞)`: even for power series
converging everywhere on `ℝ` with `b_n > 0`, `g(x) > 0` for all `x ∈ ℝ`, and strictly completely
monotone coefficient ratios `a_n / b_n`, the quotient `f / g` need not be completely monotone on
`(0, ∞)`. -/
theorem not_baricz_coefficient_ratio_transfer_entire :
    ¬ ∀ (a b : ℕ → ℝ) (f g : ℝ → ℝ),
      (∀ x : ℝ, HasSum (fun n ↦ a n * x ^ n) (f x) ∧
        HasSum (fun n ↦ b n * x ^ n) (g x)) →
      (∀ n : ℕ, 0 < b n) →
      (∀ x : ℝ, 0 < g x) →
      IsStrictlyCompletelyMonotoneSeq (fun n ↦ a n / b n) →
      TauCeti.IsCompletelyMonotoneOnIoi (fun x ↦ f x / g x) := by
  intro h
  exact not_isCompletelyMonotoneOnIoi_transferQuotient
    (h transferNumerCoeff transferDenomCoeff transferNumer transferDenom
      (fun x ↦ ⟨hasSum_transferNumer x, transferDenom_eq_exp x ▸ hasSum_transferDenom x⟩)
      transferDenomCoeff_pos transferDenom_pos isStrictlyCompletelyMonotoneSeq_transferRatio)

end Papers.arxiv_2607_05538

end
