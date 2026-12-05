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

public import PaperLib.Analysis.SpecialFunctions.BesselInterlacing
public import Papers.arxiv_2607_05538.Preliminaries

import PaperLib.Analysis.SpecialFunctions.Airy
import PaperLib.Analysis.SpecialFunctions.BesselProduct
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
import Mathlib.Analysis.Calculus.SmoothSeries
import TauCeti.Analysis.CompletelyMonotone.Bernstein.Limits
import TauCeti.Analysis.CompletelyMonotone.Bernstein.Power
import TauCeti.Analysis.CompletelyMonotone.Closure
import TauCeti.Analysis.CompletelyMonotone.Composition
import TauCeti.Analysis.CompletelyMonotone.Reciprocal

/-!
# Bernstein Positivity from the Zero Expansion

This module formalizes the zero-expansion partial-fraction representation, the Yang–Tian
fractional-power Bernstein positivity theorem, and the sharpness of the exponent bound `τ ≤ 1 / 2`
for the modified Bessel ratio `W_ν(z) = z I_ν(z) / I_{ν + 1}(z)` (`ν > -1`):

1. **Scaled reciprocal modified Bessel ratio and square-root reparametrization**: `besselW` and
   `besselG`, their origin values `2 * (ν + 1)`, positivity, smoothness, genuine quotient identity
   `besselW ν z = z * I_ν(z) / I_{ν + 1}(z)` on `(0, ∞)`, affine logarithmic-derivative shift
   `besselW ν z = z * r_{ν + 1}(z) + (ν + 1)`, and contiguous parameter-shift relation.
2. **Zero partial-fraction expansion and Bernstein positivity of `G_ν`**: series representations of
   `besselG ν s` and `deriv (besselG ν) s` over the squared positive zeros `j_{ν + 1, k + 1} ^ 2`
   of `J_{ν + 1}`, finite right-hand derivative limit `G_ν'(0^+) = 2 ∑_k j_{ν + 1, k + 1}^{-2}`,
   and proofs that `besselG ν` is a Bernstein function and `deriv (besselG ν)` is completely
   monotone on `(0, ∞)`.
3. **Power-Bernstein theorem for `W_ν`**: for `-1 < ν` and `0 < τ ≤ 1 / 2`, `x ↦ besselW ν (x ^ τ)`
   is a Bernstein function, and the derivative of the raw quotient
   `x ↦ x ^ τ * I_ν(x ^ τ) / I_{ν + 1}(x ^ τ)` is completely monotone on `(0, ∞)`.
4. **Sharpness of the exponent range and bidirectional characterization**: for `-1 < ν` and
   `1 / 2 < τ`, `deriv (x ↦ besselW ν (x ^ τ))` tends to `0` as `x → 0^+` while remaining strictly
   positive on `(0, ∞)`, refuting complete monotonicity of the derivative and the Bernstein
   property; together with the positive regime this yields the exact equivalences `τ ≤ 1 / 2` (for
   `0 < τ`) and `0 ≤ τ ≤ 1 / 2` (for all real `τ`), witnessed concretely at `ν = 0, τ = 1 / 2` and
   `ν = 0, τ = 1`.

## Main declarations

* `Papers.arxiv_2607_05538.besselW`, `Papers.arxiv_2607_05538.besselG`,
  `Papers.arxiv_2607_05538.besselW_eq_mul_besselI_div`,
  `Papers.arxiv_2607_05538.besselW_eq_mul_besselILogDeriv_add`: reciprocal modified Bessel ratio
  `W_ν`, square-root reparametrization `G_ν`, quotient identity, and logarithmic-derivative shift.
* `Papers.arxiv_2607_05538.besselG_eq_tsum`, `Papers.arxiv_2607_05538.deriv_besselG_eq_tsum`,
  `Papers.arxiv_2607_05538.tendsto_deriv_besselG_nhdsGT_zero`,
  `Papers.arxiv_2607_05538.isBernsteinFunction_besselG`,
  `Papers.arxiv_2607_05538.isCompletelyMonotoneOnIoi_deriv_besselG`: partial-fraction series over
  squared Bessel zeros, right-hand derivative limit at `0`, and Bernstein positivity of `G_ν`.
* `Papers.arxiv_2607_05538.isBernsteinFunction_besselW_rpow`,
  `Papers.arxiv_2607_05538.isCompletelyMonotoneOnIoi_deriv_mul_besselI_div_rpow`: fractional-power
  Bernstein theorem for `W_ν` when `0 < τ ≤ 1 / 2`.
* `Papers.arxiv_2607_05538.not_isCompletelyMonotoneOnIoi_deriv_besselW_rpow_of_half_lt`,
  `Papers.arxiv_2607_05538.not_isBernsteinFunction_besselW_rpow_of_half_lt`,
  `Papers.arxiv_2607_05538.not_isCompletelyMonotoneOnIoi_deriv_mul_besselI_div_rpow_of_half_lt`,
  `Papers.arxiv_2607_05538.isBernsteinFunction_besselW_rpow_iff`,
  `Papers.arxiv_2607_05538.isBernsteinFunction_besselW_rpow_iff_mem_Icc`,
  `Papers.arxiv_2607_05538.isCompletelyMonotoneOnIoi_deriv_mul_besselI_div_rpow_iff`: sharpness
  for `τ > 1 / 2` and bidirectional exponent characterizations.

## Source correspondence

* `paper_v008.tex` (`\label{sec:bernstein-positivity}`):
  - Introductory definitions and recurrence shift: `besselW`, `besselW_def`, `besselW_neg_right`,
    `besselW_abs_right`, `besselW_zero_right`, `besselW_pos`, `contDiff_besselW`,
    `continuous_besselW`, `besselW_eq_mul_besselI_div`, `besselW_eq_div_besselIShiftRatio`,
    `besselW_eq_mul_besselILogDeriv_add`, `besselW_eq_add_sq_mul_besselIRatioDiv`, `besselG`,
    `besselG_def`, `besselG_zero_right`, `besselG_pos`, `continuous_besselG`,
    `continuousOn_besselG`, `besselG_sq`, `besselG_eq_add_mul_besselIRatioDiv`.
  - `\label{prop:partial-fraction}` (`\label{eq:G-partial-fraction}`): `hasSum_besselG_sub`,
    `summable_partialFraction_besselG`, `besselG_eq_tsum`, `mul_besselILogDeriv_eq_add_tsum`,
    `besselW_eq_tsum`, `summable_deriv_besselG`, `hasDerivAt_besselG`, `deriv_besselG_eq_tsum`,
    `deriv_besselG_pos`, `hasDerivWithinAt_besselG_zero`, `tendsto_deriv_besselG_nhdsGT_zero`,
    `tendsto_deriv_besselG_nhdsGT_zero_eq_inv`, `isBernsteinFunction_besselG`,
    `isBernsteinOnIoi_besselG`, `isBernsteinOnIoi_sqrt_mul_besselI_div`,
    `isBernsteinFunction_witness_besselG_zero`, `isCompletelyMonotoneOnIoi_deriv_besselG`.
  - `\label{thm:yang-tian}`: `isBernsteinFunction_besselW_rpow`,
    `isBernsteinOnIoi_mul_besselI_div_rpow`, `isCompletelyMonotoneOnIoi_deriv_besselW_rpow`,
    `isCompletelyMonotoneOnIoi_deriv_mul_besselI_div_rpow`.
  - `\label{prop:sharpness}` and closing remark: `hasDerivAt_besselW_rpow`, `deriv_besselW_rpow`,
    `tendsto_deriv_besselW_rpow_nhdsGT_zero`,
    `not_isCompletelyMonotoneOnIoi_deriv_besselW_rpow_of_half_lt`,
    `not_isBernsteinFunction_besselW_rpow_of_half_lt`,
    `not_isBernsteinOnIoi_mul_besselI_div_rpow_of_half_lt`,
    `not_isCompletelyMonotoneOnIoi_deriv_mul_besselI_div_rpow_of_half_lt`,
    `not_isBernsteinFunction_besselW_rpow_of_neg`, `isBernsteinFunction_besselW_rpow_iff`,
    `isBernsteinFunction_besselW_rpow_iff_mem_Icc`, `isBernsteinOnIoi_mul_besselI_div_rpow_iff`,
    `isCompletelyMonotoneOnIoi_deriv_mul_besselI_div_rpow_iff`,
    `isBernsteinFunction_besselW_sqrt_zero`, `isBernsteinOnIoi_witness_sqrt_zero`,
    `isCompletelyMonotoneOnIoi_deriv_sqrt_mul_besselI_zero_div_one`,
    `not_isBernsteinFunction_besselW_zero`,
    `not_isCompletelyMonotoneOnIoi_deriv_mul_besselI_zero_div_one`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Set
open scoped Topology ContDiff

namespace Papers.arxiv_2607_05538

/-! ### 1. Scaled reciprocal modified Bessel ratio `besselW` and reparametrization `besselG` -/

/-- The scaled reciprocal modified Bessel ratio `W_ν(z) = (Real.besselIRatioDiv ν z)⁻¹`, extending
`z * I_ν(z) / I_{ν + 1}(z)` on `(0, ∞)` real-analytically to an even function on `ℝ` with
`W_ν(0) = 2 * (ν + 1)` for `-1 < ν`. -/
def besselW (ν z : ℝ) : ℝ :=
  (Real.besselIRatioDiv ν z)⁻¹

/-- Unfolds `besselW ν z` to `(Real.besselIRatioDiv ν z)⁻¹`. -/
theorem besselW_def (ν z : ℝ) : besselW ν z = (Real.besselIRatioDiv ν z)⁻¹ := by rfl

/-- Evenness `besselW ν (-z) = besselW ν z`. -/
@[simp, grind =]
theorem besselW_neg_right (ν z : ℝ) : besselW ν (-z) = besselW ν z := by
  rw [besselW_def, besselW_def, Real.besselIRatioDiv_neg]

/-- Absolute-value invariance `besselW ν |z| = besselW ν z`. -/
@[simp, grind =]
theorem besselW_abs_right (ν z : ℝ) : besselW ν |z| = besselW ν z := by
  rcases le_or_gt 0 z with hz | hz
  · rw [abs_of_nonneg hz]
  · rw [abs_of_neg hz, besselW_neg_right]

/-- Origin evaluation `besselW ν 0 = 2 * (ν + 1)` for `-1 < ν`. -/
@[simp, grind =]
theorem besselW_zero_right {ν : ℝ} (hν : -1 < ν) : besselW ν 0 = 2 * (ν + 1) := by
  rw [besselW_def, Real.besselIRatioDiv_zero hν, inv_inv]

/-- Strict positivity `0 < besselW ν z` for `-1 < ν` and all `z : ℝ`. -/
theorem besselW_pos {ν : ℝ} (hν : -1 < ν) (z : ℝ) : 0 < besselW ν z := by
  rw [besselW_def]
  exact inv_pos.mpr (Real.besselIRatioDiv_pos hν z)

/-- Global `C^∞` smoothness of `besselW ν` on `ℝ` when `-1 < ν`. -/
theorem contDiff_besselW {ν : ℝ} (hν : -1 < ν) : ContDiff ℝ ∞ (besselW ν) := by
  have hfun : besselW ν = fun z ↦ (Real.besselIRatioDiv ν z)⁻¹ := funext (besselW_def ν)
  rw [hfun]
  exact (Real.contDiff_besselIRatioDiv hν).inv fun z ↦ (Real.besselIRatioDiv_pos hν z).ne'

/-- Global continuity of `besselW ν` on `ℝ` when `-1 < ν`. -/
theorem continuous_besselW {ν : ℝ} (hν : -1 < ν) : Continuous (besselW ν) :=
  (contDiff_besselW hν).continuous

/-- On `(0, ∞)`, `besselW ν z` coincides with the modified Bessel quotient
`z * I_ν(z) / I_{ν + 1}(z)`. -/
theorem besselW_eq_mul_besselI_div {ν z : ℝ} (hz : 0 < z) :
    besselW ν z = z * Real.besselI ν z / Real.besselI (ν + 1) z := by
  rw [besselW_def, Real.besselIRatioDiv_eq_div ν hz.ne', Real.besselIRatio_eq_div ν hz, inv_div,
    div_div_eq_mul_div]

/-- On `(0, ∞)`, `besselW ν z = z / besselIShiftRatio ν z`. -/
theorem besselW_eq_div_besselIShiftRatio {ν z : ℝ} (hz : 0 < z) :
    besselW ν z = z / besselIShiftRatio ν z := by
  rw [besselW_eq_mul_besselI_div hz, besselIShiftRatio_def, div_div_eq_mul_div]

/-- Affine logarithmic-derivative shift `besselW ν z = z * r_{ν + 1}(z) + (ν + 1)` for `-1 < ν` and
`0 < z`. -/
theorem besselW_eq_mul_besselILogDeriv_add {ν z : ℝ} (hν : -1 < ν) (hz : 0 < z) :
    besselW ν z = z * besselILogDeriv (ν + 1) z + (ν + 1) := by
  have hI1_ne : Real.besselI (ν + 1) z ≠ 0 := (Real.besselI_pos (by linarith) hz).ne'
  have hrec := Real.besselI_sub_besselI (ν + 1) hz.ne'
  rw [add_sub_cancel_right] at hrec
  have hrec' : z * (Real.besselI ν z - Real.besselI (ν + 1 + 1) z) =
      2 * (ν + 1) * Real.besselI (ν + 1) z := by
    rw [hrec]; field_simp [hz.ne']
  rw [besselW_eq_mul_besselI_div hz, besselILogDeriv_def, Real.deriv_besselI (ν + 1) hz.ne']
  field_simp [hz.ne', hI1_ne]
  linear_combination hrec'

/-- Global contiguous relation `besselW ν z = 2 * (ν + 1) + z ^ 2 * Real.besselIRatioDiv (ν + 1) z`
for `-1 < ν` and every `z : ℝ`. -/
theorem besselW_eq_add_sq_mul_besselIRatioDiv {ν : ℝ} (hν : -1 < ν) (z : ℝ) :
    besselW ν z = 2 * (ν + 1) + z ^ 2 * Real.besselIRatioDiv (ν + 1) z := by
  set u : ℝ := (z / 2) ^ 2
  set F1 : ℝ := (Complex.regularizedHGFun 0 {((ν + 1 : ℝ) : ℂ)} (u : ℂ)).re
  set F2 : ℝ := (Complex.regularizedHGFun 0 {((ν + 2 : ℝ) : ℂ)} (u : ℂ)).re
  set F3 : ℝ := (Complex.regularizedHGFun 0 {((ν + 3 : ℝ) : ℂ)} (u : ℂ)).re
  have hu : 0 ≤ u := sq_nonneg (z / 2)
  have hF2_pos : 0 < F2 :=
    Complex.regularizedHGFun_zero_singleton_ofReal_re_pos (by linarith) hu
  have hcontig : F1 = (ν + 1) * F2 + u * F3 := by
    have hc := congrArg Complex.re
      (Complex.regularizedHGFun_zero_singleton_eq_mul_add_mul ((ν + 1 : ℝ) : ℂ) (u : ℂ))
    rw [Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
      show ((ν + 1 : ℝ) : ℂ) + 1 = ((ν + 2 : ℝ) : ℂ) by push_cast; ring,
      show ((ν + 1 : ℝ) : ℂ) + 2 = ((ν + 3 : ℝ) : ℂ) by push_cast; ring] at hc
    exact hc
  have hu_eq : u = z ^ 2 / 4 := by dsimp [u]; ring
  rw [besselW_def, Real.besselIRatioDiv_def, Real.besselIRatioDiv_def,
    show ν + 1 + 1 = ν + 2 by ring, show ν + 1 + 2 = ν + 3 by ring]
  change ((1 / 2) * F2 / F1)⁻¹ = 2 * (ν + 1) + z ^ 2 * ((1 / 2) * F3 / F2)
  rw [hcontig, hu_eq]
  field_simp [hF2_pos.ne']
  ring

/-- Square-root reparametrization `G_ν(s) = besselW ν (√s)` of `besselW ν`. -/
def besselG (ν s : ℝ) : ℝ :=
  besselW ν (Real.sqrt s)

/-- Unfolds `besselG ν s` to `besselW ν (Real.sqrt s)`. -/
theorem besselG_def (ν s : ℝ) : besselG ν s = besselW ν (Real.sqrt s) := by rfl

/-- Origin evaluation `besselG ν 0 = 2 * (ν + 1)` for `-1 < ν`. -/
@[simp, grind =]
theorem besselG_zero_right {ν : ℝ} (hν : -1 < ν) : besselG ν 0 = 2 * (ν + 1) := by
  rw [besselG_def, Real.sqrt_zero, besselW_zero_right hν]

/-- Strict positivity `0 < besselG ν s` for `-1 < ν` and all `s : ℝ`. -/
theorem besselG_pos {ν : ℝ} (hν : -1 < ν) (s : ℝ) : 0 < besselG ν s := by
  rw [besselG_def]
  exact besselW_pos hν (Real.sqrt s)

/-- Global continuity of `besselG ν` on `ℝ` when `-1 < ν`. -/
theorem continuous_besselG {ν : ℝ} (hν : -1 < ν) : Continuous (besselG ν) := by
  have hfun : besselG ν = fun s ↦ besselW ν (Real.sqrt s) := funext (besselG_def ν)
  rw [hfun]
  exact (continuous_besselW hν).comp Real.continuous_sqrt

/-- Continuity of `besselG ν` on `[0, ∞)` when `-1 < ν`. -/
theorem continuousOn_besselG {ν : ℝ} (hν : -1 < ν) : ContinuousOn (besselG ν) (Ici 0) :=
  (continuous_besselG hν).continuousOn

/-- For `0 ≤ z`, `besselG ν (z ^ 2) = besselW ν z`. -/
theorem besselG_sq {ν z : ℝ} (hz : 0 ≤ z) : besselG ν (z ^ 2) = besselW ν z := by
  rw [besselG_def, Real.sqrt_sq hz]

/-- Contiguous identity `besselG ν s = 2 * (ν + 1) + s * Real.besselIRatioDiv (ν + 1) (√s)` for
`-1 < ν` and `0 ≤ s`. -/
theorem besselG_eq_add_mul_besselIRatioDiv {ν s : ℝ} (hν : -1 < ν) (hs : 0 ≤ s) :
    besselG ν s = 2 * (ν + 1) + s * Real.besselIRatioDiv (ν + 1) (Real.sqrt s) := by
  rw [besselG_def, besselW_eq_add_sq_mul_besselIRatioDiv hν, Real.sq_sqrt hs]

/-! ### 2. Zero partial-fraction expansion and Bernstein positivity of `besselG` -/

private lemma hasSum_besselIRatioDiv_sqrt {μ s : ℝ} (hμ : -1 < μ) (hs : 0 ≤ s) :
    HasSum (fun k : ℕ ↦ 2 / (s + Real.besselJOrderZero μ (k + 1) ^ 2))
      (Real.besselIRatioDiv μ (Real.sqrt s)) := by
  have hw : ∀ k : ℕ, -(s : ℂ) ≠ (Real.besselJOrderZero μ (k + 1) : ℂ) ^ 2 := fun k hk ↦ by
    have hre := congrArg Complex.re hk
    simp only [Complex.neg_re, Complex.ofReal_re, ← Complex.ofReal_pow] at hre
    have hj_pos : 0 < Real.besselJOrderZero μ (k + 1) ^ 2 :=
      sq_pos_of_pos (Real.besselJOrderZero_pos hμ (Nat.succ_pos k))
    linarith
  have hhs := Complex.reCLM.hasSum
    ((Complex.hasSum_logDeriv_besselJNormalized hμ hw).mul_left ((-2 : ℝ) : ℂ))
  have hG_ne : Real.Gamma (μ + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hF_ofReal : ∀ b : ℝ,
      Complex.regularizedHGFun 0 {(b : ℂ)} ((s / 4 : ℝ) : ℂ) =
        (((Complex.regularizedHGFun 0 {(b : ℂ)} ((s / 4 : ℝ) : ℂ)).re : ℝ) : ℂ) := fun b ↦
    Complex.ext rfl (Complex.regularizedHGFun_zero_singleton_ofReal_im b (s / 4))
  have hF1_ne : (Complex.regularizedHGFun 0 {((μ + 1 : ℝ) : ℂ)} ((s / 4 : ℝ) : ℂ)).re ≠ 0 :=
    (Complex.regularizedHGFun_zero_singleton_ofReal_re_pos (by linarith) (by positivity)).ne'
  have hval : Complex.reCLM (((-2 : ℝ) : ℂ) *
      (deriv (Complex.besselJNormalized (μ : ℂ)) (-(s : ℂ)) /
        Complex.besselJNormalized (μ : ℂ) (-(s : ℂ)))) =
      Real.besselIRatioDiv μ (Real.sqrt s) := by
    rw [Complex.reCLM_apply, Complex.deriv_besselJNormalized, Complex.besselJNormalized_def,
      show -(-(s : ℂ)) / 4 = ((s / 4 : ℝ) : ℂ) by push_cast; ring,
      show (μ : ℂ) + 1 = ((μ + 1 : ℝ) : ℂ) by push_cast; ring,
      show (μ : ℂ) + 2 = ((μ + 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.Gamma_ofReal, hF_ofReal (μ + 2), hF_ofReal (μ + 1)]
    have hcast : ((-2 : ℝ) : ℂ) *
        (-((Real.Gamma (μ + 1) : ℂ) / 4) *
          (((Complex.regularizedHGFun 0 {((μ + 2 : ℝ) : ℂ)} ((s / 4 : ℝ) : ℂ)).re : ℝ) : ℂ) /
          ((Real.Gamma (μ + 1) : ℂ) *
            (((Complex.regularizedHGFun 0 {((μ + 1 : ℝ) : ℂ)} ((s / 4 : ℝ) : ℂ)).re : ℝ) : ℂ))) =
        (((-2 : ℝ) * (-(Real.Gamma (μ + 1) / 4) *
          (Complex.regularizedHGFun 0 {((μ + 2 : ℝ) : ℂ)} ((s / 4 : ℝ) : ℂ)).re /
          (Real.Gamma (μ + 1) *
            (Complex.regularizedHGFun 0 {((μ + 1 : ℝ) : ℂ)} ((s / 4 : ℝ) : ℂ)).re)) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.ofReal_re, Real.besselIRatioDiv_def,
      show ((Real.sqrt s / 2) ^ 2 : ℝ) = s / 4 by rw [div_pow, Real.sq_sqrt hs]; norm_num]
    field_simp [hG_ne, hF1_ne]
    ring
  rw [hval] at hhs
  refine hhs.congr_fun fun k ↦ ?_
  set j := Real.besselJOrderZero μ (k + 1)
  have hden_pos : 0 < s + j ^ 2 :=
    add_pos_of_nonneg_of_pos hs (sq_pos_of_pos (Real.besselJOrderZero_pos hμ (Nat.succ_pos k)))
  simp only [Complex.reCLM_apply, ← Complex.ofReal_pow]
  rw [show ((j ^ 2 : ℝ) : ℂ) - -(s : ℂ) = ((s + j ^ 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_inv, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
  field_simp [hden_pos.ne']

/-- Partial-fraction `HasSum` expansion of `besselG ν s - 2 * (ν + 1)` over the squared positive
zeros `j_{ν + 1, k + 1} ^ 2` of `J_{ν + 1}` for `-1 < ν` and `0 ≤ s`. -/
theorem hasSum_besselG_sub {ν s : ℝ} (hν : -1 < ν) (hs : 0 ≤ s) :
    HasSum (fun k : ℕ ↦ 2 * (s / (s + Real.besselJOrderZero (ν + 1) (k + 1) ^ 2)))
      (besselG ν s - 2 * (ν + 1)) := by
  have hhs := (hasSum_besselIRatioDiv_sqrt (μ := ν + 1) (by linarith) hs).mul_left s
  have htarget : s * Real.besselIRatioDiv (ν + 1) (Real.sqrt s) = besselG ν s - 2 * (ν + 1) := by
    linarith [besselG_eq_add_mul_besselIRatioDiv hν hs]
  rw [htarget] at hhs
  exact hhs.congr_fun fun k ↦ by ring

/-- Summability of the partial-fraction series `∑_k s / (s + j_{ν + 1, k + 1} ^ 2)` for `-1 < ν`
and `0 ≤ s`. -/
theorem summable_partialFraction_besselG {ν s : ℝ} (hν : -1 < ν) (hs : 0 ≤ s) :
    Summable (fun k : ℕ ↦ s / (s + Real.besselJOrderZero (ν + 1) (k + 1) ^ 2)) := by
  have h := ((hasSum_besselG_sub hν hs).summable.mul_left (1 / 2 : ℝ))
  exact h.congr fun k ↦ by ring

/-- Partial-fraction identity `besselG ν s = 2 * (ν + 1) + 2 * ∑' k, s / (s + j_{ν + 1, k + 1} ^ 2)`
for `-1 < ν` and `0 ≤ s`. -/
theorem besselG_eq_tsum {ν s : ℝ} (hν : -1 < ν) (hs : 0 ≤ s) :
    besselG ν s =
      2 * (ν + 1) + 2 * ∑' k : ℕ, s / (s + Real.besselJOrderZero (ν + 1) (k + 1) ^ 2) := by
  have hsum := (hasSum_besselG_sub hν hs).tsum_eq
  rw [tsum_mul_left] at hsum
  linarith

/-- Logarithmic-derivative zero expansion
`z * r_μ(z) = μ + 2 * ∑' k, z ^ 2 / (z ^ 2 + j_{μ, k + 1} ^ 2)` for `-1 < μ` and `0 < z`. -/
theorem mul_besselILogDeriv_eq_add_tsum {μ z : ℝ} (hμ : -1 < μ) (hz : 0 < z) :
    z * besselILogDeriv μ z =
      μ + 2 * ∑' k : ℕ, z ^ 2 / (z ^ 2 + Real.besselJOrderZero μ (k + 1) ^ 2) := by
  have hhs := (hasSum_besselIRatioDiv_sqrt hμ (sq_nonneg z)).mul_left (z ^ 2)
  have htsum : 2 * ∑' k : ℕ, z ^ 2 / (z ^ 2 + Real.besselJOrderZero μ (k + 1) ^ 2) =
      z ^ 2 * Real.besselIRatioDiv μ z := by
    rw [Real.sqrt_sq hz.le] at hhs
    rw [← tsum_mul_left]
    exact (hhs.congr_fun fun k ↦ by ring).tsum_eq
  rw [htsum, besselILogDeriv_eq_besselIShiftRatio_add hμ hz, besselIShiftRatio_eq_besselIRatio μ hz,
    Real.besselIRatio_def]
  field_simp [hz.ne']
  ring

/-- Global partial-fraction identity for `besselW ν z` across all `z : ℝ` when `-1 < ν`. -/
theorem besselW_eq_tsum {ν : ℝ} (hν : -1 < ν) (z : ℝ) :
    besselW ν z =
      2 * (ν + 1) + 2 * ∑' k : ℕ, z ^ 2 / (z ^ 2 + Real.besselJOrderZero (ν + 1) (k + 1) ^ 2) := by
  have h := besselG_eq_tsum hν (sq_nonneg z)
  rwa [besselG_def, Real.sqrt_sq_eq_abs, besselW_abs_right] at h

private lemma besselJOrderZero_sq_pos {ν : ℝ} (hν : -1 < ν) (k : ℕ) :
    0 < Real.besselJOrderZero (ν + 1) (k + 1) ^ 2 :=
  sq_pos_of_pos (Real.besselJOrderZero_pos (by linarith) (Nat.succ_pos k))

private lemma besselJOrderZero_sq_mono_zero {ν : ℝ} (hν : -1 < ν) (k : ℕ) :
    Real.besselJOrderZero (ν + 1) 1 ^ 2 ≤ Real.besselJOrderZero (ν + 1) (k + 1) ^ 2 :=
  pow_le_pow_left₀ (Real.besselJOrderZero_pos (by linarith) le_rfl).le
    ((Real.strictMono_besselJOrderZero (by linarith)).monotone (Nat.succ_pos k)) 2

private lemma half_sq_lt_add_besselJOrderZero_sq {ν y : ℝ} (hν : -1 < ν)
    (hy : -Real.besselJOrderZero (ν + 1) 1 ^ 2 / 2 < y) (k : ℕ) :
    Real.besselJOrderZero (ν + 1) (k + 1) ^ 2 / 2 <
      y + Real.besselJOrderZero (ν + 1) (k + 1) ^ 2 := by
  linarith [besselJOrderZero_sq_mono_zero hν k]

private lemma norm_partialFraction_deriv_le {ν y : ℝ} (hν : -1 < ν)
    (hy : -Real.besselJOrderZero (ν + 1) 1 ^ 2 / 2 < y) (k : ℕ) :
    ‖Real.besselJOrderZero (ν + 1) (k + 1) ^ 2 /
        (y + Real.besselJOrderZero (ν + 1) (k + 1) ^ 2) ^ 2‖ ≤
      4 * (Real.besselJOrderZero (ν + 1) (k + 1) ^ 2)⁻¹ := by
  set a := Real.besselJOrderZero (ν + 1) (k + 1) ^ 2
  have ha : 0 < a := besselJOrderZero_sq_pos hν k
  have hlo : a / 2 < y + a := half_sq_lt_add_besselJOrderZero_sq hν hy k
  have hya : 0 < y + a := (half_pos ha).trans hlo
  rw [Real.norm_of_nonneg (div_nonneg ha.le (sq_nonneg _))]
  have hsq : (a / 2) ^ 2 ≤ (y + a) ^ 2 := pow_le_pow_left₀ (half_pos ha).le hlo.le 2
  calc a / (y + a) ^ 2
      ≤ a / (a / 2) ^ 2 := div_le_div_of_nonneg_left ha.le (sq_pos_of_pos (half_pos ha)) hsq
    _ = 4 * a⁻¹ := by field_simp [ha.ne']; ring

private lemma summable_four_mul_inv_besselJOrderZero_sq {ν : ℝ} (hν : -1 < ν) :
    Summable (fun k : ℕ ↦ 4 * (Real.besselJOrderZero (ν + 1) (k + 1) ^ 2)⁻¹) :=
  (Real.summable_inv_sq_besselJOrderZero_pow (by linarith : -1 < ν + 1) (m := 1) le_rfl).congr
    (fun k ↦ pow_one _) |>.mul_left 4

private lemma hasDerivAt_tsum_partialFraction {ν y : ℝ} (hν : -1 < ν)
    (hy : -Real.besselJOrderZero (ν + 1) 1 ^ 2 / 2 < y) :
    HasDerivAt (fun z : ℝ ↦ ∑' k : ℕ, z / (z + Real.besselJOrderZero (ν + 1) (k + 1) ^ 2))
      (∑' k : ℕ, Real.besselJOrderZero (ν + 1) (k + 1) ^ 2 /
        (y + Real.besselJOrderZero (ν + 1) (k + 1) ^ 2) ^ 2) y := by
  set a0 := Real.besselJOrderZero (ν + 1) 1 ^ 2
  have ha0 : 0 < a0 := besselJOrderZero_sq_pos hν 0
  refine hasDerivAt_tsum_of_isPreconnected (summable_four_mul_inv_besselJOrderZero_sq hν)
    isOpen_Ioi isPreconnected_Ioi (t := Ioi (-a0 / 2)) (y₀ := 0)
    (fun k z hz ↦ ?_) (fun k z hz ↦ norm_partialFraction_deriv_le hν hz k)
    (by change -a0 / 2 < 0; linarith) (by simp) hy
  set a := Real.besselJOrderZero (ν + 1) (k + 1) ^ 2
  have hza : 0 < z + a :=
    (half_pos (besselJOrderZero_sq_pos hν k)).trans (half_sq_lt_add_besselJOrderZero_sq hν hz k)
  exact (((hasDerivAt_id' z).div ((hasDerivAt_id' z).add_const a) hza.ne').congr_deriv (by ring))

/-- Summability of the termwise derivative series
`∑_k j_{ν + 1, k + 1} ^ 2 / (s + j_{ν + 1, k + 1} ^ 2) ^ 2` for `-1 < ν` and `0 ≤ s`. -/
theorem summable_deriv_besselG {ν s : ℝ} (hν : -1 < ν) (hs : 0 ≤ s) :
    Summable (fun k : ℕ ↦
      Real.besselJOrderZero (ν + 1) (k + 1) ^ 2 /
        (s + Real.besselJOrderZero (ν + 1) (k + 1) ^ 2) ^ 2) := by
  have hs_gt : -Real.besselJOrderZero (ν + 1) 1 ^ 2 / 2 < s := by
    linarith [besselJOrderZero_sq_pos hν 0]
  exact (summable_four_mul_inv_besselJOrderZero_sq hν).of_norm_bounded fun k ↦
    norm_partialFraction_deriv_le hν hs_gt k

/-- Termwise `HasDerivAt` formula for `besselG ν` on `(0, ∞)` when `-1 < ν`. -/
theorem hasDerivAt_besselG {ν s : ℝ} (hν : -1 < ν) (hs : 0 < s) :
    HasDerivAt (besselG ν)
      (2 * ∑' k : ℕ, Real.besselJOrderZero (ν + 1) (k + 1) ^ 2 /
        (s + Real.besselJOrderZero (ν + 1) (k + 1) ^ 2) ^ 2) s := by
  have hs_gt : -Real.besselJOrderZero (ν + 1) 1 ^ 2 / 2 < s := by
    linarith [besselJOrderZero_sq_pos hν 0]
  have hd := ((hasDerivAt_const s (2 * (ν + 1))).add
    ((hasDerivAt_tsum_partialFraction hν hs_gt).const_mul 2)).congr_deriv (zero_add _)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hs] with z hz
  dsimp only [Pi.add_apply]
  exact besselG_eq_tsum hν hz.le

/-- Termwise derivative expansion
`deriv (besselG ν) s = 2 * ∑' k, j_{ν + 1, k + 1} ^ 2 / (s + j_{ν + 1, k + 1} ^ 2) ^ 2`
for `-1 < ν` and `0 < s`. -/
theorem deriv_besselG_eq_tsum {ν s : ℝ} (hν : -1 < ν) (hs : 0 < s) :
    deriv (besselG ν) s =
      2 * ∑' k : ℕ, Real.besselJOrderZero (ν + 1) (k + 1) ^ 2 /
        (s + Real.besselJOrderZero (ν + 1) (k + 1) ^ 2) ^ 2 :=
  (hasDerivAt_besselG hν hs).deriv

/-- Strict positivity `0 < deriv (besselG ν) s` for `-1 < ν` and `0 < s`. -/
theorem deriv_besselG_pos {ν s : ℝ} (hν : -1 < ν) (hs : 0 < s) : 0 < deriv (besselG ν) s := by
  rw [deriv_besselG_eq_tsum hν hs]
  have ha0 : 0 < Real.besselJOrderZero (ν + 1) 1 ^ 2 := besselJOrderZero_sq_pos hν 0
  have htsum : 0 < ∑' k : ℕ, Real.besselJOrderZero (ν + 1) (k + 1) ^ 2 /
      (s + Real.besselJOrderZero (ν + 1) (k + 1) ^ 2) ^ 2 :=
    (summable_deriv_besselG hν hs.le).tsum_pos (fun k ↦ by positivity) 0 (by positivity)
  linarith

/-- Right-hand derivative of `besselG ν` at `0`: for `-1 < ν`,
`HasDerivWithinAt (besselG ν) (2 * ∑' k, (j_{ν + 1, k + 1} ^ 2)⁻¹) (Ici 0) 0`. -/
theorem hasDerivWithinAt_besselG_zero {ν : ℝ} (hν : -1 < ν) :
    HasDerivWithinAt (besselG ν)
      (2 * ∑' k : ℕ, (Real.besselJOrderZero (ν + 1) (k + 1) ^ 2)⁻¹) (Ici 0) 0 := by
  have h0_gt : -Real.besselJOrderZero (ν + 1) 1 ^ 2 / 2 < (0 : ℝ) := by
    linarith [besselJOrderZero_sq_pos hν 0]
  have hd : HasDerivAt
      ((fun _ : ℝ ↦ 2 * (ν + 1)) +
        fun z : ℝ ↦ 2 * ∑' k : ℕ, z / (z + Real.besselJOrderZero (ν + 1) (k + 1) ^ 2))
      (2 * ∑' k : ℕ, (Real.besselJOrderZero (ν + 1) (k + 1) ^ 2)⁻¹) 0 := by
    refine ((hasDerivAt_const (0 : ℝ) (2 * (ν + 1))).add
      ((hasDerivAt_tsum_partialFraction hν h0_gt).const_mul 2)).congr_deriv ?_
    rw [zero_add]
    congr 1
    refine tsum_congr fun k ↦ ?_
    have ha : 0 < Real.besselJOrderZero (ν + 1) (k + 1) ^ 2 := besselJOrderZero_sq_pos hν k
    rw [zero_add]; field_simp [ha.ne']
  exact (hd.hasDerivWithinAt (s := Ici 0)).congr
    (fun z hz ↦ by dsimp only [Pi.add_apply]; exact besselG_eq_tsum hν hz)
    (by dsimp only [Pi.add_apply]; exact besselG_eq_tsum hν le_rfl)

/-- Right-hand limit of `deriv (besselG ν)` at `0`: for `-1 < ν`,
`deriv (besselG ν) s → 2 * ∑' k, (j_{ν + 1, k + 1} ^ 2)⁻¹` as `s → 0^+`. -/
theorem tendsto_deriv_besselG_nhdsGT_zero {ν : ℝ} (hν : -1 < ν) :
    Tendsto (deriv (besselG ν)) (𝓝[>] 0)
      (𝓝 (2 * ∑' k : ℕ, (Real.besselJOrderZero (ν + 1) (k + 1) ^ 2)⁻¹)) := by
  set a0 := Real.besselJOrderZero (ν + 1) 1 ^ 2
  have ha0 : 0 < a0 := besselJOrderZero_sq_pos hν 0
  have hcont_tsum : ContinuousOn
      (fun y : ℝ ↦ ∑' k : ℕ, Real.besselJOrderZero (ν + 1) (k + 1) ^ 2 /
        (y + Real.besselJOrderZero (ν + 1) (k + 1) ^ 2) ^ 2) (Ioi (-a0 / 2)) := by
    refine continuousOn_tsum (fun k ↦ ?_) (summable_four_mul_inv_besselJOrderZero_sq hν)
      (fun k y hy ↦ norm_partialFraction_deriv_le hν hy k)
    refine continuousOn_const.div ((continuousOn_id.add continuousOn_const).pow 2) fun y hy ↦ ?_
    have hya : 0 < y + Real.besselJOrderZero (ν + 1) (k + 1) ^ 2 :=
      (half_pos (besselJOrderZero_sq_pos hν k)).trans (half_sq_lt_add_besselJOrderZero_sq hν hy k)
    exact pow_ne_zero 2 hya.ne'
  have h0_mem : (0 : ℝ) ∈ Ioi (-a0 / 2) := by change -a0 / 2 < 0; linarith
  have hcont0 : ContinuousAt
      (fun y : ℝ ↦ 2 * ∑' k : ℕ, Real.besselJOrderZero (ν + 1) (k + 1) ^ 2 /
        (y + Real.besselJOrderZero (ν + 1) (k + 1) ^ 2) ^ 2) 0 :=
    continuousAt_const.mul (hcont_tsum.continuousAt (isOpen_Ioi.mem_nhds h0_mem))
  have hval0 : (2 * ∑' k : ℕ, Real.besselJOrderZero (ν + 1) (k + 1) ^ 2 /
      ((0 : ℝ) + Real.besselJOrderZero (ν + 1) (k + 1) ^ 2) ^ 2) =
      2 * ∑' k : ℕ, (Real.besselJOrderZero (ν + 1) (k + 1) ^ 2)⁻¹ := by
    congr 1
    refine tsum_congr fun k ↦ ?_
    have ha : 0 < Real.besselJOrderZero (ν + 1) (k + 1) ^ 2 := besselJOrderZero_sq_pos hν k
    rw [zero_add]; field_simp [ha.ne']
  have htend := hcont0.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  rw [hval0] at htend
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (deriv_besselG_eq_tsum hν hs).symm

/-- Closed-form right-hand limit `deriv (besselG ν) s → (2 * (ν + 2))⁻¹` as `s → 0^+` for
`-1 < ν`, via Rayleigh's first zero-sum identity `σ_1(ν + 1) = (4 * (ν + 2))⁻¹`. -/
theorem tendsto_deriv_besselG_nhdsGT_zero_eq_inv {ν : ℝ} (hν : -1 < ν) :
    Tendsto (deriv (besselG ν)) (𝓝[>] 0) (𝓝 (2 * (ν + 2))⁻¹) := by
  have h := tendsto_deriv_besselG_nhdsGT_zero hν
  have hray : (∑' k : ℕ, (Real.besselJOrderZero (ν + 1) (k + 1) ^ 2)⁻¹) = (4 * (ν + 2))⁻¹ := by
    have hr := Real.besselRayleighSum_one (ν := ν + 1) (by linarith)
    rw [Real.besselRayleighSum_def, show ν + 1 + 1 = ν + 2 by ring] at hr
    simpa only [pow_one] using hr
  have hval : 2 * ∑' k : ℕ, (Real.besselJOrderZero (ν + 1) (k + 1) ^ 2)⁻¹ = (2 * (ν + 2))⁻¹ := by
    rw [hray]
    have hν2 : ν + 2 ≠ 0 := by linarith
    field_simp [hν2]; ring
  rwa [hval] at h

private lemma isBernsteinFunction_div_add_const {a : ℝ} (ha : 0 < a) :
    TauCeti.IsBernsteinFunction (fun s : ℝ ↦ s / (s + a)) := by
  rw [TauCeti.isBernsteinFunction_iff]
  refine ⟨continuousOn_id.div (continuousOn_id.add continuousOn_const) fun s (hs : 0 ≤ s) ↦
      by linarith,
    contDiffOn_id.div (contDiffOn_id.add contDiffOn_const) fun s (hs : 0 < s) ↦ by linarith,
    fun s hs ↦ div_nonneg hs (by linarith), ?_⟩
  have hcm : TauCeti.IsCompletelyMonotoneOnIoi (a • ((fun t : ℝ ↦ (a + t)⁻¹) ^ 2)) :=
    (((TauCeti.isCompletelyMonotone_inv_const_add ha).pow 2).smul ha.le).isCompletelyMonotoneOnIoi
  refine hcm.congr fun s (hs : 0 < s) ↦ ?_
  have hsa : s + a ≠ 0 := by linarith
  have hd : HasDerivAt (fun z : ℝ ↦ z / (z + a)) (a / (s + a) ^ 2) s :=
    (((hasDerivAt_id' s).div ((hasDerivAt_id' s).add_const a) hsa).congr_deriv (by ring))
  rw [hd.deriv, Pi.smul_apply, Pi.pow_apply, smul_eq_mul, add_comm a s, div_eq_mul_inv, inv_pow]

/-- For every `-1 < ν`, `besselG ν` is a Bernstein function. -/
theorem isBernsteinFunction_besselG {ν : ℝ} (hν : -1 < ν) :
    TauCeti.IsBernsteinFunction (besselG ν) := by
  have hterm : ∀ k : ℕ,
      TauCeti.IsBernsteinFunction
        (fun s : ℝ ↦ s / (s + Real.besselJOrderZero (ν + 1) (k + 1) ^ 2)) :=
    fun k ↦ isBernsteinFunction_div_add_const (besselJOrderZero_sq_pos hν k)
  have htsum : TauCeti.IsBernsteinFunction
      (fun s : ℝ ↦ ∑' k : ℕ, s / (s + Real.besselJOrderZero (ν + 1) (k + 1) ^ 2)) :=
    TauCeti.IsBernsteinFunction.tsum hterm one_pos (summable_partialFraction_besselG hν zero_le_one)
  have haff := (htsum.smul zero_le_two).const_add (c := 2 * (ν + 1)) (by linarith)
  refine haff.congr fun s (hs : 0 ≤ s) ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  exact besselG_eq_tsum hν hs

/-- For every `-1 < ν`, `deriv (besselG ν)` is completely monotone on `(0, ∞)`. -/
theorem isCompletelyMonotoneOnIoi_deriv_besselG {ν : ℝ} (hν : -1 < ν) :
    TauCeti.IsCompletelyMonotoneOnIoi (deriv (besselG ν)) :=
  (isBernsteinFunction_besselG hν).deriv_isCompletelyMonotoneOnIoi

/-- Open-half-line Bernstein positivity of `besselG ν` (`\label{prop:partial-fraction}`): for every
`-1 < ν`, `IsBernsteinOnIoi (besselG ν)`. -/
theorem isBernsteinOnIoi_besselG {ν : ℝ} (hν : -1 < ν) :
    IsBernsteinOnIoi (besselG ν) :=
  isBernsteinOnIoi_of_isBernsteinFunction (isBernsteinFunction_besselG hν)

/-- Direct modified-Bessel quotient form of `\label{prop:partial-fraction}` on `(0, ∞)`: for every
`-1 < ν`, `s ↦ √s * I_ν(√s) / I_{ν + 1}(√s)` belongs to `IsBernsteinOnIoi`. -/
theorem isBernsteinOnIoi_sqrt_mul_besselI_div {ν : ℝ} (hν : -1 < ν) :
    IsBernsteinOnIoi
      (fun s : ℝ ↦ Real.sqrt s * Real.besselI ν (Real.sqrt s) /
        Real.besselI (ν + 1) (Real.sqrt s)) :=
  (isBernsteinOnIoi_besselG hν).congr fun s (hs : 0 < s) ↦ by
    rw [besselG_def, besselW_eq_mul_besselI_div (Real.sqrt_pos.mpr hs)]

/-- Unconditional concrete witness at `ν = 0` for `\label{prop:partial-fraction}`: `besselG 0` is a
Bernstein function. -/
theorem isBernsteinFunction_witness_besselG_zero :
    TauCeti.IsBernsteinFunction (besselG 0) :=
  isBernsteinFunction_besselG neg_one_lt_zero

/-! ### 3. Power-Bernstein theorem for `W_ν` -/

private lemma eqOn_deriv_mul_besselI_div_rpow (ν τ : ℝ) :
    EqOn (deriv (fun x : ℝ ↦ x ^ τ * Real.besselI ν (x ^ τ) / Real.besselI (ν + 1) (x ^ τ)))
      (deriv (fun x : ℝ ↦ besselW ν (x ^ τ))) (Ioi 0) := by
  have hEq : EqOn (fun x : ℝ ↦ x ^ τ * Real.besselI ν (x ^ τ) / Real.besselI (ν + 1) (x ^ τ))
      (fun x : ℝ ↦ besselW ν (x ^ τ)) (Ioi 0) :=
    fun y (hy : 0 < y) ↦ (besselW_eq_mul_besselI_div (Real.rpow_pos_of_pos hy τ)).symm
  exact fun x hx ↦ (hEq.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx)).deriv_eq

/-- Power-Bernstein theorem for `besselW`: for `-1 < ν` and `0 < τ ≤ 1 / 2`, the function
`x ↦ besselW ν (x ^ τ)` is a Bernstein function. -/
theorem isBernsteinFunction_besselW_rpow {ν τ : ℝ} (hν : -1 < ν) (hτ0 : 0 < τ)
    (hτ1 : τ ≤ 1 / 2) : TauCeti.IsBernsteinFunction (fun x : ℝ ↦ besselW ν (x ^ τ)) := by
  have hcomp : TauCeti.IsBernsteinFunction (besselG ν ∘ fun x : ℝ ↦ x ^ (2 * τ)) :=
    (isBernsteinFunction_besselG hν).comp
      (TauCeti.isBernsteinFunction_rpow (by linarith) (by linarith))
  refine hcomp.congr fun x (hx : 0 ≤ x) ↦ ?_
  dsimp only [Function.comp_apply]
  rw [show 2 * τ = τ * 2 by ring, Real.rpow_mul hx, Real.rpow_two,
    besselG_sq (Real.rpow_nonneg hx τ)]

/-- Complete monotonicity on `(0, ∞)` of `deriv (fun x ↦ besselW ν (x ^ τ))` for `-1 < ν` and
`0 < τ ≤ 1 / 2`. -/
theorem isCompletelyMonotoneOnIoi_deriv_besselW_rpow {ν τ : ℝ} (hν : -1 < ν) (hτ0 : 0 < τ)
    (hτ1 : τ ≤ 1 / 2) :
    TauCeti.IsCompletelyMonotoneOnIoi (deriv (fun x : ℝ ↦ besselW ν (x ^ τ))) :=
  (isBernsteinFunction_besselW_rpow hν hτ0 hτ1).deriv_isCompletelyMonotoneOnIoi

/-- Direct modified-Bessel quotient formulation of the Power-Bernstein theorem on `(0, ∞)`: for
`-1 < ν` and `0 < τ ≤ 1 / 2`, the derivative of `x ↦ x ^ τ * I_ν(x ^ τ) / I_{ν + 1}(x ^ τ)` is
completely monotone on `(0, ∞)`. -/
theorem isCompletelyMonotoneOnIoi_deriv_mul_besselI_div_rpow {ν τ : ℝ} (hν : -1 < ν)
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / 2) :
    TauCeti.IsCompletelyMonotoneOnIoi
      (deriv (fun x : ℝ ↦ x ^ τ * Real.besselI ν (x ^ τ) / Real.besselI (ν + 1) (x ^ τ))) :=
  (isCompletelyMonotoneOnIoi_deriv_besselW_rpow hν hτ0 hτ1).congr
    (eqOn_deriv_mul_besselI_div_rpow ν τ)

/-- Direct open-half-line Power-Bernstein theorem (`\label{thm:yang-tian}`) on the unbundled
modified Bessel quotient: for `-1 < ν` and `0 < τ ≤ 1 / 2`,
`x ↦ x ^ τ * I_ν(x ^ τ) / I_{ν + 1}(x ^ τ)` belongs to `IsBernsteinOnIoi`. -/
theorem isBernsteinOnIoi_mul_besselI_div_rpow {ν τ : ℝ} (hν : -1 < ν)
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / 2) :
    IsBernsteinOnIoi
      (fun x : ℝ ↦ x ^ τ * Real.besselI ν (x ^ τ) / Real.besselI (ν + 1) (x ^ τ)) :=
  (isBernsteinOnIoi_of_isBernsteinFunction (isBernsteinFunction_besselW_rpow hν hτ0 hτ1)).congr
    fun x (hx : 0 < x) ↦ (besselW_eq_mul_besselI_div (Real.rpow_pos_of_pos hx τ)).symm

/-! ### 4. Sharpness of the exponent range, bidirectional characterization, and witnesses -/

/-- `HasDerivAt` formula for `x ↦ besselW ν (x ^ τ)` at every `x > 0` when `-1 < ν` and `τ : ℝ`:
its derivative is `2 * τ * x ^ (2 * τ - 1) * deriv (besselG ν) (x ^ (2 * τ))`. -/
theorem hasDerivAt_besselW_rpow {ν τ x : ℝ} (hν : -1 < ν) (hx : 0 < x) :
    HasDerivAt (fun y : ℝ ↦ besselW ν (y ^ τ))
      (2 * τ * x ^ (2 * τ - 1) * deriv (besselG ν) (x ^ (2 * τ))) x := by
  have hx2τ : 0 < x ^ (2 * τ) := Real.rpow_pos_of_pos hx (2 * τ)
  have hdG : HasDerivAt (besselG ν) (deriv (besselG ν) (x ^ (2 * τ))) (x ^ (2 * τ)) :=
    (hasDerivAt_besselG hν hx2τ).differentiableAt.hasDerivAt
  have hdrpow : HasDerivAt (fun y : ℝ ↦ y ^ (2 * τ)) ((2 * τ) * x ^ (2 * τ - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have hev : (fun y : ℝ ↦ besselG ν (y ^ (2 * τ))) =ᶠ[𝓝 x] fun y : ℝ ↦ besselW ν (y ^ τ) := by
    filter_upwards [eventually_gt_nhds hx] with y hy
    rw [show 2 * τ = τ * 2 by ring, Real.rpow_mul hy.le, Real.rpow_two,
      besselG_sq (Real.rpow_nonneg hy.le τ)]
  exact ((hdG.comp x hdrpow).congr_of_eventuallyEq hev.symm).congr_deriv (by ring)

/-- Derivative formula
`deriv (fun y ↦ besselW ν (y ^ τ)) x = 2 * τ * x ^ (2 * τ - 1) * deriv (besselG ν) (x ^ (2 * τ))`
for `-1 < ν` and `0 < x`. -/
theorem deriv_besselW_rpow {ν τ x : ℝ} (hν : -1 < ν) (hx : 0 < x) :
    deriv (fun y : ℝ ↦ besselW ν (y ^ τ)) x =
      2 * τ * x ^ (2 * τ - 1) * deriv (besselG ν) (x ^ (2 * τ)) :=
  (hasDerivAt_besselW_rpow hν hx).deriv

/-- When `-1 < ν` and `1 / 2 < τ`, `deriv (fun x ↦ besselW ν (x ^ τ)) x → 0` as `x → 0^+`. -/
theorem tendsto_deriv_besselW_rpow_nhdsGT_zero {ν τ : ℝ} (hν : -1 < ν) (hτ : 1 / 2 < τ) :
    Tendsto (deriv (fun x : ℝ ↦ besselW ν (x ^ τ))) (𝓝[>] 0) (𝓝 0) := by
  have h2τ_pos : 0 < 2 * τ := by linarith
  have hsub_pos : 0 < 2 * τ - 1 := by linarith
  have hrpow_gt : Tendsto (fun x : ℝ ↦ x ^ (2 * τ)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc := (Real.continuousAt_rpow_const 0 (2 * τ) (Or.inr h2τ_pos.le)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
      rwa [Real.zero_rpow h2τ_pos.ne'] at hc
    · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      exact Real.rpow_pos_of_pos hx (2 * τ)
  have hdG_lim := (tendsto_deriv_besselG_nhdsGT_zero_eq_inv hν).comp hrpow_gt
  have hpow_lim : Tendsto (fun x : ℝ ↦ 2 * τ * x ^ (2 * τ - 1)) (𝓝[>] 0) (𝓝 0) := by
    have hc := ((Real.continuousAt_rpow_const 0 (2 * τ - 1)
      (Or.inr hsub_pos.le)).tendsto.const_mul (2 * τ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [Real.zero_rpow hsub_pos.ne', mul_zero] at hc
  have hmul : Tendsto (fun x : ℝ ↦ 2 * τ * x ^ (2 * τ - 1) * deriv (besselG ν) (x ^ (2 * τ)))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_apply, zero_mul] using hpow_lim.mul hdG_lim
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (deriv_besselW_rpow hν hx).symm

/-- Sharpness at the derivative level: for `-1 < ν` and `1 / 2 < τ`,
`deriv (fun x ↦ besselW ν (x ^ τ))` is not completely monotone on `(0, ∞)`. -/
theorem not_isCompletelyMonotoneOnIoi_deriv_besselW_rpow_of_half_lt {ν τ : ℝ} (hν : -1 < ν)
    (hτ : 1 / 2 < τ) :
    ¬ TauCeti.IsCompletelyMonotoneOnIoi (deriv (fun x : ℝ ↦ besselW ν (x ^ τ))) := by
  intro hcm
  let F : ℝ → ℝ := fun x ↦ besselW ν (x ^ τ)
  have hpos1 : 0 < deriv F 1 := by
    rw [deriv_besselW_rpow hν one_pos, Real.one_rpow, Real.one_rpow, mul_one]
    exact mul_pos (by linarith) (deriv_besselG_pos hν one_pos)
  have hanti : AntitoneOn (deriv F) (Ioi 0) := antitoneOn_Ioi_of_isCompletelyMonotoneOnIoi hcm
  have hev_ge : ∀ᶠ x : ℝ in 𝓝[>] 0, deriv F 1 ≤ deriv F x := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    exact hanti hx.1 one_pos hx.2.le
  have hle0 : deriv F 1 ≤ 0 :=
    ge_of_tendsto (tendsto_deriv_besselW_rpow_nhdsGT_zero hν hτ) hev_ge
  linarith

/-- Sharpness of the exponent range: for `-1 < ν` and `1 / 2 < τ`, `x ↦ besselW ν (x ^ τ)` is not
a Bernstein function. -/
theorem not_isBernsteinFunction_besselW_rpow_of_half_lt {ν τ : ℝ} (hν : -1 < ν)
    (hτ : 1 / 2 < τ) :
    ¬ TauCeti.IsBernsteinFunction (fun x : ℝ ↦ besselW ν (x ^ τ)) :=
  fun hbf ↦
    not_isCompletelyMonotoneOnIoi_deriv_besselW_rpow_of_half_lt hν hτ
      hbf.deriv_isCompletelyMonotoneOnIoi

/-- Direct modified-Bessel quotient refutation on `(0, ∞)`: for `-1 < ν` and `1 / 2 < τ`, the
derivative of `x ↦ x ^ τ * I_ν(x ^ τ) / I_{ν + 1}(x ^ τ)` is not completely monotone on `(0, ∞)`. -/
theorem not_isCompletelyMonotoneOnIoi_deriv_mul_besselI_div_rpow_of_half_lt {ν τ : ℝ}
    (hν : -1 < ν) (hτ : 1 / 2 < τ) :
    ¬ TauCeti.IsCompletelyMonotoneOnIoi
      (deriv (fun x : ℝ ↦ x ^ τ * Real.besselI ν (x ^ τ) / Real.besselI (ν + 1) (x ^ τ))) :=
  fun hcm ↦
    not_isCompletelyMonotoneOnIoi_deriv_besselW_rpow_of_half_lt hν hτ
      (hcm.congr (eqOn_deriv_mul_besselI_div_rpow ν τ).symm)

/-- For `-1 < ν` and `τ < 0`, `x ↦ besselW ν (x ^ τ)` has strictly negative derivative at `1`,
hence is not a Bernstein function. -/
theorem not_isBernsteinFunction_besselW_rpow_of_neg {ν τ : ℝ} (hν : -1 < ν) (hτ : τ < 0) :
    ¬ TauCeti.IsBernsteinFunction (fun x : ℝ ↦ besselW ν (x ^ τ)) := by
  intro hbf
  have hd_nonneg : 0 ≤ deriv (fun x : ℝ ↦ besselW ν (x ^ τ)) 1 := hbf.deriv_nonneg one_pos
  rw [deriv_besselW_rpow hν one_pos, Real.one_rpow, Real.one_rpow, mul_one] at hd_nonneg
  have hd_neg : 2 * τ * deriv (besselG ν) 1 < 0 :=
    mul_neg_of_neg_of_pos (by linarith) (deriv_besselG_pos hν one_pos)
  linarith

/-- Bidirectional characterization on `(0, ∞)` of positive exponents: for `-1 < ν` and `0 < τ`,
`x ↦ besselW ν (x ^ τ)` is a Bernstein function if and only if `τ ≤ 1 / 2`. -/
theorem isBernsteinFunction_besselW_rpow_iff {ν τ : ℝ} (hν : -1 < ν) (hτ : 0 < τ) :
    TauCeti.IsBernsteinFunction (fun x : ℝ ↦ besselW ν (x ^ τ)) ↔ τ ≤ 1 / 2 :=
  ⟨fun hbf ↦ le_of_not_gt fun hgt ↦ not_isBernsteinFunction_besselW_rpow_of_half_lt hν hgt hbf,
    isBernsteinFunction_besselW_rpow hν hτ⟩

/-- Full real-exponent characterization: for `-1 < ν` and any `τ : ℝ`, `x ↦ besselW ν (x ^ τ)` is a
Bernstein function if and only if `0 ≤ τ ∧ τ ≤ 1 / 2`. -/
theorem isBernsteinFunction_besselW_rpow_iff_mem_Icc {ν τ : ℝ} (hν : -1 < ν) :
    TauCeti.IsBernsteinFunction (fun x : ℝ ↦ besselW ν (x ^ τ)) ↔ 0 ≤ τ ∧ τ ≤ 1 / 2 := by
  refine ⟨fun hbf ↦ ⟨le_of_not_gt fun hlt ↦ not_isBernsteinFunction_besselW_rpow_of_neg hν hlt hbf,
    le_of_not_gt fun hgt ↦ not_isBernsteinFunction_besselW_rpow_of_half_lt hν hgt hbf⟩, ?_⟩
  rintro ⟨hτ0, hτ1⟩
  rcases hτ0.eq_or_lt with rfl | hpos
  · have hconst := TauCeti.isBernsteinFunction_const (besselW_pos hν 1).le
    exact hconst.congr fun x _ ↦ by rw [Real.rpow_zero]
  · exact isBernsteinFunction_besselW_rpow hν hpos hτ1

/-- Bidirectional open-half-line derivative characterization for the raw modified Bessel quotient:
for `-1 < ν` and `0 < τ`, `deriv (fun x ↦ x ^ τ * I_ν(x ^ τ) / I_{ν + 1}(x ^ τ))` is completely
monotone on `(0, ∞)` if and only if `τ ≤ 1 / 2`. -/
theorem isCompletelyMonotoneOnIoi_deriv_mul_besselI_div_rpow_iff {ν τ : ℝ} (hν : -1 < ν)
    (hτ : 0 < τ) :
    TauCeti.IsCompletelyMonotoneOnIoi
      (deriv (fun x : ℝ ↦ x ^ τ * Real.besselI ν (x ^ τ) / Real.besselI (ν + 1) (x ^ τ))) ↔
      τ ≤ 1 / 2 :=
  ⟨fun hcm ↦ le_of_not_gt fun hgt ↦
      not_isCompletelyMonotoneOnIoi_deriv_mul_besselI_div_rpow_of_half_lt hν hgt hcm,
    isCompletelyMonotoneOnIoi_deriv_mul_besselI_div_rpow hν hτ⟩

/-- Direct open-half-line sharpness (`\label{prop:sharpness}`) on the unbundled modified Bessel
quotient: for `-1 < ν` and `1 / 2 < τ`, `x ↦ x ^ τ * I_ν(x ^ τ) / I_{ν + 1}(x ^ τ)` does not belong
to `IsBernsteinOnIoi`. -/
theorem not_isBernsteinOnIoi_mul_besselI_div_rpow_of_half_lt {ν τ : ℝ} (hν : -1 < ν)
    (hτ : 1 / 2 < τ) :
    ¬ IsBernsteinOnIoi
      (fun x : ℝ ↦ x ^ τ * Real.besselI ν (x ^ τ) / Real.besselI (ν + 1) (x ^ τ)) :=
  fun hbf ↦
    not_isCompletelyMonotoneOnIoi_deriv_mul_besselI_div_rpow_of_half_lt hν hτ
      (isBernsteinOnIoi_iff.mp hbf).2.2

/-- Bidirectional open-half-line Bernstein characterization for the raw modified Bessel quotient:
for `-1 < ν` and `0 < τ`, `x ↦ x ^ τ * I_ν(x ^ τ) / I_{ν + 1}(x ^ τ)` belongs to `IsBernsteinOnIoi`
if and only if `τ ≤ 1 / 2`. -/
theorem isBernsteinOnIoi_mul_besselI_div_rpow_iff {ν τ : ℝ} (hν : -1 < ν) (hτ : 0 < τ) :
    IsBernsteinOnIoi
      (fun x : ℝ ↦ x ^ τ * Real.besselI ν (x ^ τ) / Real.besselI (ν + 1) (x ^ τ)) ↔
      τ ≤ 1 / 2 :=
  ⟨fun hbf ↦ le_of_not_gt fun hgt ↦
      not_isBernsteinOnIoi_mul_besselI_div_rpow_of_half_lt hν hgt hbf,
    isBernsteinOnIoi_mul_besselI_div_rpow hν hτ⟩

/-- Unconditional concrete witness at `ν = 0, τ = 1 / 2` inhabiting `IsBernsteinOnIoi` on the raw
modified Bessel quotient `x ↦ √x * I_0(√x) / I_1(√x)`. -/
theorem isBernsteinOnIoi_witness_sqrt_zero :
    IsBernsteinOnIoi
      (fun x : ℝ ↦ Real.sqrt x * Real.besselI 0 (Real.sqrt x) / Real.besselI 1 (Real.sqrt x)) := by
  have h := isBernsteinOnIoi_sqrt_mul_besselI_div neg_one_lt_zero
  rwa [zero_add] at h

/-- Concrete positive witness at `ν = 0, τ = 1 / 2`: `x ↦ besselW 0 (x ^ (1 / 2))` is a Bernstein
function. -/
theorem isBernsteinFunction_besselW_sqrt_zero :
    TauCeti.IsBernsteinFunction (fun x : ℝ ↦ besselW 0 (x ^ (1 / 2 : ℝ))) :=
  isBernsteinFunction_besselW_rpow neg_one_lt_zero (by norm_num) le_rfl

/-- Concrete positive witness for the raw Bessel quotient at `ν = 0, τ = 1 / 2`: the derivative of
`x ↦ √x * I_0(√x) / I_1(√x)` is completely monotone on `(0, ∞)`. -/
theorem isCompletelyMonotoneOnIoi_deriv_sqrt_mul_besselI_zero_div_one :
    TauCeti.IsCompletelyMonotoneOnIoi
      (deriv (fun x : ℝ ↦ Real.sqrt x * Real.besselI 0 (Real.sqrt x) /
        Real.besselI 1 (Real.sqrt x))) := by
  have h := isCompletelyMonotoneOnIoi_deriv_mul_besselI_div_rpow (ν := 0) (τ := 1 / 2)
    neg_one_lt_zero (by norm_num) le_rfl
  rw [zero_add] at h
  have hEq : EqOn (fun x : ℝ ↦ Real.sqrt x * Real.besselI 0 (Real.sqrt x) /
        Real.besselI 1 (Real.sqrt x))
      (fun x : ℝ ↦ x ^ (1 / 2 : ℝ) * Real.besselI 0 (x ^ (1 / 2 : ℝ)) /
        Real.besselI 1 (x ^ (1 / 2 : ℝ))) (Ioi 0) :=
    fun x _ ↦ by simp only [Real.sqrt_eq_rpow]
  exact h.congr fun x hx ↦ (hEq.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx)).deriv_eq

/-- Concrete negative witness at `ν = 0, τ = 1`: `besselW 0` itself is not a Bernstein function. -/
theorem not_isBernsteinFunction_besselW_zero :
    ¬ TauCeti.IsBernsteinFunction (besselW 0) := by
  intro hbf
  have hbf1 : TauCeti.IsBernsteinFunction (fun x : ℝ ↦ besselW 0 (x ^ (1 : ℝ))) :=
    hbf.congr fun x _ ↦ by rw [Real.rpow_one]
  exact not_isBernsteinFunction_besselW_rpow_of_half_lt neg_one_lt_zero (by norm_num) hbf1

/-- Concrete negative witness for the raw Bessel quotient at `ν = 0, τ = 1`: the derivative of
`x ↦ x * I_0(x) / I_1(x)` is not completely monotone on `(0, ∞)`. -/
theorem not_isCompletelyMonotoneOnIoi_deriv_mul_besselI_zero_div_one :
    ¬ TauCeti.IsCompletelyMonotoneOnIoi
      (deriv (fun x : ℝ ↦ x * Real.besselI 0 x / Real.besselI 1 x)) := by
  intro hcm
  have hEq : EqOn (fun x : ℝ ↦ x ^ (1 : ℝ) * Real.besselI 0 (x ^ (1 : ℝ)) /
        Real.besselI (0 + 1) (x ^ (1 : ℝ)))
      (fun x : ℝ ↦ x * Real.besselI 0 x / Real.besselI 1 x) (Ioi 0) :=
    fun x _ ↦ by dsimp only; rw [Real.rpow_one, zero_add]
  exact not_isCompletelyMonotoneOnIoi_deriv_mul_besselI_div_rpow_of_half_lt (ν := 0) (τ := 1)
    neg_one_lt_zero (by norm_num)
    (hcm.congr fun x hx ↦ (hEq.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx)).deriv_eq)

end Papers.arxiv_2607_05538

end
