module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mulyanto, Afif Jalu Pradipta, Ardian Nata
   Atmaja, Bobby Eka Gunara, "Heun Spectrum, Threshold Hierarchy, and One-Loop Quantum Mass of
   the Christ--Lee Kink", arXiv:2609.27178 (v1), https://arxiv.org/abs/2609.27178v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.JostBasis
public import Papers.arxiv_2609_27178.HeunSpectrum

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Heun Bound-State Quantization and Exact First Odd Threshold

Analytic continuation `ν = i σ` of the parity-resolved general-Heun fluctuation modes into the
bound-state sector `0 < σ ≤ 1`, half-line integrability of the localized well `U_ε(x)`,
Jost-basis decomposition and `L²(ℝ)` quantization condition `A_e(σ, ε) = 0 ∨ A_o(σ, ε) = 0`,
nondegeneracy `¬(A_e = 0 ∧ A_o = 0)`, and the exact first odd threshold crossing
`ε₁ = √(√3 - 1)` together with the corresponding bounded non-`L²` threshold mode and literature
parameter translations, all under standard Lean axioms.

## Main declarations

* Bound-state parametrization & parity Heun modes: `boundKappa`, `boundFreq`, `boundFreq_nonneg`,
  `boundFreq_sq`, `fluctOp_eq_boundFreq_sq_iff`, `evenHeunQ_I_mul`, `evenHeunAlpha_I_mul`,
  `evenHeunBeta_I_mul`, `oddHeunQ_I_mul`, `oddHeunAlpha_I_mul`, `oddHeunBeta_I_mul`,
  `evenBoundMode`, `oddBoundMode`, `im_heunG_evenBound`, `im_heunG_oddBound`,
  `ofReal_evenBoundMode`, `ofReal_oddBoundMode`, `contDiff_evenBoundMode`,
  `contDiff_oddBoundMode`, `evenBoundMode_neg`, `evenBoundMode_zero`, `deriv_evenBoundMode_zero`,
  `oddBoundMode_neg`, `oddBoundMode_zero`, `deriv_oddBoundMode_zero`,
  `deriv_deriv_evenBoundMode_sub`, `fluctOp_evenBoundMode`, `deriv_deriv_oddBoundMode_sub`,
  `fluctOp_oddBoundMode`, `scalarWronskian_evenBoundMode_oddBoundMode`,
  `eq_linear_comb_boundModes`.
* Jost quantization & `L²(ℝ)` spectrum: `integrableOn_dimLocalizedWell`,
  `evenBoundGrowCoeff`, `oddBoundGrowCoeff`, `evenBoundMode_eq_jost_comb`,
  `oddBoundMode_eq_jost_comb`, `tendsto_evenBoundGrowCoeff`, `tendsto_oddBoundGrowCoeff`,
  `memLp_evenBoundMode_iff_eq_zero`, `memLp_oddBoundMode_iff_eq_zero`,
  `boundMode_jost_nonzero`, `exists_memLp_fluctOp_boundFreq_iff`.
* Exact first odd threshold & literature parametrizations: `exactEps1`, `exactEps1_pos`,
  `exactEps1_sq`, `heunSingularity_exactEps1`, `two_mul_sq_sub_six_mul_add_three_iff`,
  `one_lt_and_two_mul_sq_sub_six_mul_add_three_iff`, `oddThresholdMode`, `oddThresholdMode_eq`,
  `fluctOp_oddThresholdMode`, `tendsto_oddThresholdMode_atTop`, `bddAbove_abs_oddThresholdMode`,
  `not_memLp_oddThresholdMode`, `doreyBeta1`, `doreyBeta1_gt_three_fourths`, `blaschkeC3`,
  `blaschkeC3_eq`, `blaschkePotential_eq`.

## Source correspondence

- `main.tex` (`arXiv:2609.27178v1`):
  Section 4.1 (`\label{subsec:bound-quantization}`, Eqs. `\label{eq:bound-parametrization}`–
  `\label{eq:Ae-extraction}`) and Section 4.3.1 (`\label{subsubsec:exact-threshold}`,
  Eqs. `\label{eq:exact-eps1}`–`\label{eq:exact-threshold-mode}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_27178

open Filter MeasureTheory Set
open scoped ContDiff Topology

/-! ### 1. Bound-State Parametrization and Parity Heun Modes (`ν = i σ`) -/

/-- Bound-state spatial decay rate `κ = m σ`. -/
noncomputable def boundKappa (m sigma : ℝ) : ℝ := m * sigma
theorem boundKappa_def (m sigma : ℝ) : boundKappa m sigma = m * sigma := by rfl
@[simp] theorem boundKappa_apply (m sigma : ℝ) : boundKappa m sigma = m * sigma := by rfl

/-- Bound-state frequency `ω_σ = m √(1 - σ²)`. -/
noncomputable def boundFreq (m sigma : ℝ) : ℝ := m * Real.sqrt (1 - sigma ^ 2)
theorem boundFreq_def (m sigma : ℝ) : boundFreq m sigma = m * Real.sqrt (1 - sigma ^ 2) := by rfl
@[simp] theorem boundFreq_apply (m sigma : ℝ) :
    boundFreq m sigma = m * Real.sqrt (1 - sigma ^ 2) := by rfl

/-- Nonnegativity `0 ≤ ω_σ` for `0 ≤ m`. -/
theorem boundFreq_nonneg {m : ℝ} (hm : 0 ≤ m) (sigma : ℝ) : 0 ≤ boundFreq m sigma := by
  rw [boundFreq_apply]; positivity

/-- Squared bound-state frequency `ω_σ² = m² (1 - σ²)` for `σ² ≤ 1`. -/
theorem boundFreq_sq {m sigma : ℝ} (hσ : sigma ^ 2 ≤ 1) :
    boundFreq m sigma ^ 2 = m ^ 2 * (1 - sigma ^ 2) := by
  rw [boundFreq_apply, mul_pow, Real.sq_sqrt (by linarith)]

/-- Equivalence between `𝓚̂_ε g(x) = ω_σ² g(x)` and `g''(x) = ((m σ)² - U_ε(x)) g(x)`
(`0 ≤ lam`, `v ≠ 0`, `σ² ≤ 1`). -/
theorem fluctOp_eq_boundFreq_sq_iff {lam v : ℝ} (hlam : 0 ≤ lam) (hv : v ≠ 0) (eps : ℝ)
    {sigma : ℝ} (hσ : sigma ^ 2 ≤ 1) (g : ℝ → ℝ) (x : ℝ) :
    fluctOp lam v eps g x = boundFreq (vacuumMass lam v) sigma ^ 2 * g x ↔
      deriv (deriv g) x = ((vacuumMass lam v * sigma) ^ 2 - dimLocalizedWell lam v eps x) *
        g x := by
  rw [fluctOp_apply, iteratedDeriv_two_shiftedPotential_shiftedKink hlam hv, boundFreq_sq hσ]
  constructor <;> intro h <;> linarith

/-- Explicit evaluation of `evenHeunQ a (i σ) = a (3 / 4 - σ²)`. -/
theorem evenHeunQ_I_mul (a : ℝ) (σ : ℂ) :
    evenHeunQ a (Complex.I * σ) = a * (3 / 4 - σ ^ 2) := by
  rw [evenHeunQ_apply]; linear_combination (a : ℂ) * σ ^ 2 * Complex.I_sq

/-- Explicit evaluation of `evenHeunAlpha (i σ) = -3 / 2 - σ`. -/
theorem evenHeunAlpha_I_mul (σ : ℂ) : evenHeunAlpha (Complex.I * σ) = -3 / 2 - σ := by
  rw [evenHeunAlpha_apply]; linear_combination σ * Complex.I_sq

/-- Explicit evaluation of `evenHeunBeta (i σ) = -3 / 2 + σ`. -/
theorem evenHeunBeta_I_mul (σ : ℂ) : evenHeunBeta (Complex.I * σ) = -3 / 2 + σ := by
  rw [evenHeunBeta_apply]; linear_combination -σ * Complex.I_sq

/-- Explicit evaluation of `oddHeunQ a (i σ) = a (1 - σ²) - 3 / 2`. -/
theorem oddHeunQ_I_mul (a : ℝ) (σ : ℂ) :
    oddHeunQ a (Complex.I * σ) = a * (1 - σ ^ 2) - 3 / 2 := by
  rw [oddHeunQ_apply]; linear_combination (a : ℂ) * σ ^ 2 * Complex.I_sq

/-- Explicit evaluation of `oddHeunAlpha (i σ) = -1 - σ`. -/
theorem oddHeunAlpha_I_mul (σ : ℂ) : oddHeunAlpha (Complex.I * σ) = -1 - σ := by
  rw [oddHeunAlpha_apply]; linear_combination σ * Complex.I_sq

/-- Explicit evaluation of `oddHeunBeta (i σ) = -1 + σ`. -/
theorem oddHeunBeta_I_mul (σ : ℂ) : oddHeunBeta (Complex.I * σ) = -1 + σ := by
  rw [oddHeunBeta_apply]; linear_combination -σ * Complex.I_sq

/-- Exact even-parity Heun mode `E_σ(x)` obtained from `ν = i σ` (`E_σ(0) = 1`, `E_σ'(0) = 0`). -/
noncomputable def evenBoundMode (lam v eps sigma x : ℝ) : ℝ :=
  ((1 + eps ^ 2) / heunDenom eps (vacuumMass lam v) x) ^ ((3 : ℝ) / 2) *
    (Heun.heunG (heunSingularity eps)
      (evenHeunQ (heunSingularity eps) (Complex.I * sigma))
      (evenHeunAlpha (Complex.I * sigma)) (evenHeunBeta (Complex.I * sigma))
      (1 / 2) (1 / 2) (heunCoord (vacuumMass lam v) x)).re
theorem evenBoundMode_def (lam v eps sigma x : ℝ) : evenBoundMode lam v eps sigma x =
    ((1 + eps ^ 2) / heunDenom eps (vacuumMass lam v) x) ^ ((3 : ℝ) / 2) *
      (Heun.heunG (heunSingularity eps)
        (evenHeunQ (heunSingularity eps) (Complex.I * sigma))
        (evenHeunAlpha (Complex.I * sigma)) (evenHeunBeta (Complex.I * sigma))
        (1 / 2) (1 / 2) (heunCoord (vacuumMass lam v) x)).re := by rfl
@[simp] theorem evenBoundMode_apply (lam v eps sigma x : ℝ) : evenBoundMode lam v eps sigma x =
    ((1 + eps ^ 2) / heunDenom eps (vacuumMass lam v) x) ^ ((3 : ℝ) / 2) *
      (Heun.heunG (heunSingularity eps)
        (evenHeunQ (heunSingularity eps) (Complex.I * sigma))
        (evenHeunAlpha (Complex.I * sigma)) (evenHeunBeta (Complex.I * sigma))
        (1 / 2) (1 / 2) (heunCoord (vacuumMass lam v) x)).re := by rfl

/-- Exact odd-parity Heun mode `O_σ(x)` obtained from `ν = i σ` (`O_σ(0) = 0`, `O_σ'(0) = 1`). -/
noncomputable def oddBoundMode (lam v eps sigma x : ℝ) : ℝ :=
  2 / vacuumMass lam v * ((1 + eps ^ 2) / heunDenom eps (vacuumMass lam v) x) ^ ((3 : ℝ) / 2) *
    Real.sinh (vacuumMass lam v * x / 2) *
    (Heun.heunG (heunSingularity eps)
      (oddHeunQ (heunSingularity eps) (Complex.I * sigma))
      (oddHeunAlpha (Complex.I * sigma)) (oddHeunBeta (Complex.I * sigma))
      (3 / 2) (1 / 2) (heunCoord (vacuumMass lam v) x)).re
theorem oddBoundMode_def (lam v eps sigma x : ℝ) : oddBoundMode lam v eps sigma x =
    2 / vacuumMass lam v * ((1 + eps ^ 2) / heunDenom eps (vacuumMass lam v) x) ^ ((3 : ℝ) / 2) *
      Real.sinh (vacuumMass lam v * x / 2) *
      (Heun.heunG (heunSingularity eps)
        (oddHeunQ (heunSingularity eps) (Complex.I * sigma))
        (oddHeunAlpha (Complex.I * sigma)) (oddHeunBeta (Complex.I * sigma))
        (3 / 2) (1 / 2) (heunCoord (vacuumMass lam v) x)).re := by rfl
@[simp] theorem oddBoundMode_apply (lam v eps sigma x : ℝ) : oddBoundMode lam v eps sigma x =
    2 / vacuumMass lam v * ((1 + eps ^ 2) / heunDenom eps (vacuumMass lam v) x) ^ ((3 : ℝ) / 2) *
      Real.sinh (vacuumMass lam v * x / 2) *
      (Heun.heunG (heunSingularity eps)
        (oddHeunQ (heunSingularity eps) (Complex.I * sigma))
        (oddHeunAlpha (Complex.I * sigma)) (oddHeunBeta (Complex.I * sigma))
        (3 / 2) (1 / 2) (heunCoord (vacuumMass lam v) x)).re := by rfl

/-- Real-valuedness of the even bound-state `Heun.heunG` factor along `z ≤ 0`
(`eps ≠ 0`, `sigma : ℝ`). -/
theorem im_heunG_evenBound {eps : ℝ} (heps : eps ≠ 0) (sigma : ℝ) {z : ℝ} (hz : z ≤ 0) :
    (Heun.heunG (heunSingularity eps)
      (evenHeunQ (heunSingularity eps) (Complex.I * sigma))
      (evenHeunAlpha (Complex.I * sigma)) (evenHeunBeta (Complex.I * sigma))
      (1 / 2) (1 / 2) z).im = 0 := by
  refine Heun.im_heunG_eq_zero_of_real (validNegRay_even heps) (Complex.ofReal_im _) ?_
    (by norm_num) (by norm_num) ?_ ?_ hz
  · rw [show evenHeunQ (heunSingularity eps) (Complex.I * sigma) =
        ((heunSingularity eps * (3 / 4 - sigma ^ 2) : ℝ) : ℂ) by
      rw [evenHeunQ_I_mul]; push_cast; rfl]
    exact Complex.ofReal_im _
  · rw [show evenHeunAlpha (Complex.I * sigma) + evenHeunBeta (Complex.I * sigma) = (-3 : ℂ) by
      rw [evenHeunAlpha_I_mul, evenHeunBeta_I_mul]; ring]; norm_num
  · rw [show evenHeunAlpha (Complex.I * sigma) * evenHeunBeta (Complex.I * sigma) =
        ((9 / 4 - sigma ^ 2 : ℝ) : ℂ) by
      rw [evenHeunAlpha_I_mul, evenHeunBeta_I_mul]; push_cast; ring]
    exact Complex.ofReal_im _

/-- Real-valuedness of the odd bound-state `Heun.heunG` factor along `z ≤ 0`
(`eps ≠ 0`, `sigma : ℝ`). -/
theorem im_heunG_oddBound {eps : ℝ} (heps : eps ≠ 0) (sigma : ℝ) {z : ℝ} (hz : z ≤ 0) :
    (Heun.heunG (heunSingularity eps)
      (oddHeunQ (heunSingularity eps) (Complex.I * sigma))
      (oddHeunAlpha (Complex.I * sigma)) (oddHeunBeta (Complex.I * sigma))
      (3 / 2) (1 / 2) z).im = 0 := by
  refine Heun.im_heunG_eq_zero_of_real (validNegRay_odd heps) (Complex.ofReal_im _) ?_
    (by norm_num) (by norm_num) ?_ ?_ hz
  · rw [show oddHeunQ (heunSingularity eps) (Complex.I * sigma) =
        ((heunSingularity eps * (1 - sigma ^ 2) - 3 / 2 : ℝ) : ℂ) by
      rw [oddHeunQ_I_mul]; push_cast; rfl]
    exact Complex.ofReal_im _
  · rw [show oddHeunAlpha (Complex.I * sigma) + oddHeunBeta (Complex.I * sigma) = (-2 : ℂ) by
      rw [oddHeunAlpha_I_mul, oddHeunBeta_I_mul]; ring]; norm_num
  · rw [show oddHeunAlpha (Complex.I * sigma) * oddHeunBeta (Complex.I * sigma) =
        ((1 - sigma ^ 2 : ℝ) : ℂ) by
      rw [oddHeunAlpha_I_mul, oddHeunBeta_I_mul]; push_cast; ring]
    exact Complex.ofReal_im _

/-- Exact complex coercion of `evenBoundMode` without `.re` (`eps ≠ 0`). -/
theorem ofReal_evenBoundMode {eps : ℝ} (heps : eps ≠ 0) (lam v sigma x : ℝ) :
    (evenBoundMode lam v eps sigma x : ℂ) =
      (((1 + eps ^ 2) / heunDenom eps (vacuumMass lam v) x) ^ ((3 : ℝ) / 2) : ℝ) *
        Heun.heunG (heunSingularity eps)
          (evenHeunQ (heunSingularity eps) (Complex.I * sigma))
          (evenHeunAlpha (Complex.I * sigma)) (evenHeunBeta (Complex.I * sigma))
          (1 / 2) (1 / 2) (heunCoord (vacuumMass lam v) x) := by
  rw [evenBoundMode_apply, Complex.ofReal_mul]; congr 1
  exact Complex.ext rfl (im_heunG_evenBound heps sigma (heunCoord_nonpos _ _)).symm

/-- Exact complex coercion of `oddBoundMode` without `.re` (`eps ≠ 0`). -/
theorem ofReal_oddBoundMode {eps : ℝ} (heps : eps ≠ 0) (lam v sigma x : ℝ) :
    (oddBoundMode lam v eps sigma x : ℂ) =
      (2 / vacuumMass lam v *
        ((1 + eps ^ 2) / heunDenom eps (vacuumMass lam v) x) ^ ((3 : ℝ) / 2) *
        Real.sinh (vacuumMass lam v * x / 2) : ℝ) *
        Heun.heunG (heunSingularity eps)
          (oddHeunQ (heunSingularity eps) (Complex.I * sigma))
          (oddHeunAlpha (Complex.I * sigma)) (oddHeunBeta (Complex.I * sigma))
          (3 / 2) (1 / 2) (heunCoord (vacuumMass lam v) x) := by
  rw [oddBoundMode_apply, Complex.ofReal_mul]; congr 1
  exact Complex.ext rfl (im_heunG_oddBound heps sigma (heunCoord_nonpos _ _)).symm

private lemma contDiff_rpow_heunDenom_bound (eps m : ℝ) :
    ContDiff ℝ ∞ (fun x ↦ ((1 + eps ^ 2) / heunDenom eps m x) ^ ((3 : ℝ) / 2)) :=
  (contDiff_const.div (contDiff_heunDenom eps m) fun x ↦ (heunDenom_pos eps m x).ne')
    |>.rpow_const_of_ne fun x ↦ (div_pos (by positivity) (heunDenom_pos eps m x)).ne'

/-- Global `C^∞` smoothness of `evenBoundMode lam v eps sigma` on `ℝ` (`eps ≠ 0`). -/
theorem contDiff_evenBoundMode (lam v : ℝ) {eps : ℝ} (heps : eps ≠ 0) (sigma : ℝ) :
    ContDiff ℝ ∞ (evenBoundMode lam v eps sigma) :=
  (contDiff_rpow_heunDenom_bound eps (vacuumMass lam v)).mul <| Complex.reCLM.contDiff.comp <|
    (Heun.contDiffOn_heunG_Iio (validNegRay_even heps)).comp_contDiff
      (contDiff_heunCoord (vacuumMass lam v)) fun x ↦
        lt_of_le_of_lt (heunCoord_nonpos _ x) (Heun.localRadius_pos _ _ _ _ _ _)

/-- Global `C^∞` smoothness of `oddBoundMode lam v eps sigma` on `ℝ` (`eps ≠ 0`). -/
theorem contDiff_oddBoundMode (lam v : ℝ) {eps : ℝ} (heps : eps ≠ 0) (sigma : ℝ) :
    ContDiff ℝ ∞ (oddBoundMode lam v eps sigma) :=
  ((contDiff_const.mul (contDiff_rpow_heunDenom_bound eps (vacuumMass lam v))).mul
    (by fun_prop)).mul <| Complex.reCLM.contDiff.comp <|
      (Heun.contDiffOn_heunG_Iio (validNegRay_odd heps)).comp_contDiff
        (contDiff_heunCoord (vacuumMass lam v)) fun x ↦
          lt_of_le_of_lt (heunCoord_nonpos _ x) (Heun.localRadius_pos _ _ _ _ _ _)

private lemma deriv_comp_neg_apply_bound (f : ℝ → ℝ) (x : ℝ) :
    deriv (fun t ↦ f (-t)) x = -deriv f (-x) := by
  have h := deriv_comp_mul_left (-1 : ℝ) f x
  simp only [neg_one_mul, neg_smul, one_smul] at h; exact h

/-- Even spatial parity `E_σ(-x) = E_σ(x)` of `evenBoundMode`. -/
theorem evenBoundMode_neg (lam v eps sigma x : ℝ) :
    evenBoundMode lam v eps sigma (-x) = evenBoundMode lam v eps sigma x := by
  simp only [evenBoundMode_apply, heunDenom_neg, heunCoord_neg]

/-- Origin value `E_σ(0) = 1` of `evenBoundMode`. -/
theorem evenBoundMode_zero (lam v eps sigma : ℝ) : evenBoundMode lam v eps sigma 0 = 1 := by
  rw [evenBoundMode_apply, heunDenom_zero, div_self (by positivity), Real.one_rpow,
    heunCoord_zero, Heun.heunG_zero, Complex.one_re, mul_one]

/-- Vanishing origin slope `E_σ'(0) = 0` of `evenBoundMode`. -/
@[simp] theorem deriv_evenBoundMode_zero (lam v eps sigma : ℝ) :
    deriv (evenBoundMode lam v eps sigma) 0 = 0 := by
  have h := deriv_comp_neg_apply_bound (evenBoundMode lam v eps sigma) 0
  have heq : (fun t ↦ evenBoundMode lam v eps sigma (-t)) = evenBoundMode lam v eps sigma := by
    ext t; exact evenBoundMode_neg lam v eps sigma t
  rw [heq, neg_zero] at h; linarith

/-- Odd spatial parity `O_σ(-x) = -O_σ(x)` of `oddBoundMode`. -/
theorem oddBoundMode_neg (lam v eps sigma x : ℝ) :
    oddBoundMode lam v eps sigma (-x) = -oddBoundMode lam v eps sigma x := by
  simp only [oddBoundMode_apply, heunDenom_neg, heunCoord_neg, mul_neg, neg_div, Real.sinh_neg]
  ring

/-- Vanishing origin value `O_σ(0) = 0` of `oddBoundMode`. -/
theorem oddBoundMode_zero (lam v eps sigma : ℝ) : oddBoundMode lam v eps sigma 0 = 0 := by
  simp [oddBoundMode_apply]

/-- Unit origin slope `O_σ'(0) = 1` of `oddBoundMode` (`0 < lam`, `v ≠ 0`). -/
theorem deriv_oddBoundMode_zero {lam v : ℝ} (hlam : 0 < lam) (hv : v ≠ 0) (eps sigma : ℝ) :
    deriv (oddBoundMode lam v eps sigma) 0 = 1 := by
  set m := vacuumMass lam v
  have hm : m ≠ 0 := by
    rw [show m = vacuumMass lam v from rfl, vacuumMass_def]
    exact mul_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne' hv
  set φ : ℝ → ℝ := fun x ↦ 2 / m * ((1 + eps ^ 2) / heunDenom eps m x) ^ ((3 : ℝ) / 2) *
    (Heun.heunG (heunSingularity eps) (oddHeunQ (heunSingularity eps) (Complex.I * sigma))
      (oddHeunAlpha (Complex.I * sigma)) (oddHeunBeta (Complex.I * sigma)) (3 / 2) (1 / 2)
      (heunCoord m x)).re
  have hfun : oddBoundMode lam v eps sigma = fun x ↦ Real.sinh (m * x / 2) * φ x := by
    ext x; simp only [oddBoundMode_apply, m, φ]; ring
  have hlin : HasDerivAt (fun x : ℝ ↦ m * x / 2) (m / 2) 0 := by
    simpa [mul_one] using ((hasDerivAt_id (0 : ℝ)).const_mul m).div_const 2
  have hs : HasDerivAt (fun x ↦ Real.sinh (m * x / 2)) (Real.cosh (m * 0 / 2) * (m / 2)) 0 := by
    change HasDerivAt (Real.sinh ∘ fun x : ℝ ↦ m * x / 2) _ 0
    exact (Real.hasDerivAt_sinh (m * 0 / 2)).comp (0 : ℝ) hlin
  have hz_d : HasDerivAt (heunCoord m) 0 0 := by
    have hfun_z : heunCoord m = fun y ↦ -Real.sinh (m * y / 2) ^ 2 := by
      ext y; exact heunCoord_def m y
    have hs0 : HasDerivAt (fun y ↦ Real.sinh (m * y / 2))
        (Real.cosh (m * 0 / 2) * (m / 2)) 0 := by
      change HasDerivAt (Real.sinh ∘ fun y : ℝ ↦ m * y / 2) _ 0
      exact (Real.hasDerivAt_sinh (m * 0 / 2)).comp (0 : ℝ) hlin
    have h0 : HasDerivAt (fun y ↦ -(Real.sinh (m * y / 2) ^ 2)) 0 0 := by
      convert (hs0.pow 2).neg using 1
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_zero, zero_div, Real.sinh_zero,
        mul_zero, zero_mul, neg_zero]
    rw [hfun_z]; exact h0
  have hH0 := Heun.hasDerivAt_heunG_zero (heunSingularity eps)
    (oddHeunQ (heunSingularity eps) (Complex.I * sigma))
    (oddHeunAlpha (Complex.I * sigma)) (oddHeunBeta (Complex.I * sigma)) (3 / 2) (1 / 2)
  rw [← heunCoord_zero m] at hH0
  have hφ_diff : DifferentiableAt ℝ φ 0 :=
    ((differentiableAt_const (2 / m)).mul
      ((contDiff_rpow_heunDenom_bound eps m).differentiable (by simp) 0)).mul
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (hH0.scomp 0 hz_d)).differentiableAt
  have hφ0 : φ 0 = 2 / m := by
    simp only [φ, heunDenom_zero, div_self (by positivity : (1 + eps ^ 2 : ℝ) ≠ 0),
      Real.one_rpow, heunCoord_zero, Heun.heunG_zero, Complex.one_re, mul_one]
  refine (HasDerivAt.deriv ?_); rw [hfun]; convert hs.mul hφ_diff.hasDerivAt using 1
  simp only [mul_zero, zero_div, Real.cosh_zero, one_mul, Real.sinh_zero, zero_mul, add_zero, hφ0]
  field_simp [hm]

/-- Parameter symmetry `E_{-σ}(x) = E_σ(x)` via `Heun.heunG_comm_alpha_beta`. -/
theorem evenBoundMode_neg_sigma (lam v eps sigma x : ℝ) :
    evenBoundMode lam v eps (-sigma) x = evenBoundMode lam v eps sigma x := by
  simp only [evenBoundMode_apply]
  rw [show evenHeunQ (heunSingularity eps) (Complex.I * ((-sigma : ℝ) : ℂ)) =
      evenHeunQ (heunSingularity eps) (Complex.I * sigma) by
      simp only [evenHeunQ_I_mul]; push_cast; ring,
    show evenHeunAlpha (Complex.I * ((-sigma : ℝ) : ℂ)) = evenHeunBeta (Complex.I * sigma) by
      simp only [evenHeunAlpha_I_mul, evenHeunBeta_I_mul]; push_cast; ring,
    show evenHeunBeta (Complex.I * ((-sigma : ℝ) : ℂ)) = evenHeunAlpha (Complex.I * sigma) by
      simp only [evenHeunAlpha_I_mul, evenHeunBeta_I_mul]; push_cast; ring,
    Heun.heunG_comm_alpha_beta]

/-- Parameter symmetry `O_{-σ}(x) = O_σ(x)` via `Heun.heunG_comm_alpha_beta`. -/
theorem oddBoundMode_neg_sigma (lam v eps sigma x : ℝ) :
    oddBoundMode lam v eps (-sigma) x = oddBoundMode lam v eps sigma x := by
  simp only [oddBoundMode_apply]
  rw [show oddHeunQ (heunSingularity eps) (Complex.I * ((-sigma : ℝ) : ℂ)) =
      oddHeunQ (heunSingularity eps) (Complex.I * sigma) by
      simp only [oddHeunQ_I_mul]; push_cast; ring,
    show oddHeunAlpha (Complex.I * ((-sigma : ℝ) : ℂ)) = oddHeunBeta (Complex.I * sigma) by
      simp only [oddHeunAlpha_I_mul, oddHeunBeta_I_mul]; push_cast; ring,
    show oddHeunBeta (Complex.I * ((-sigma : ℝ) : ℂ)) = oddHeunAlpha (Complex.I * sigma) by
      simp only [oddHeunAlpha_I_mul, oddHeunBeta_I_mul]; push_cast; ring,
    Heun.heunG_comm_alpha_beta]

private lemma deriv_deriv_ofReal_bound {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (x : ℝ) :
    deriv (deriv (fun y ↦ Complex.ofReal (f y))) x = Complex.ofReal (deriv (deriv f) x) := by
  have hd1 : deriv (fun y ↦ Complex.ofReal (f y)) = fun y ↦ Complex.ofReal (deriv f y) := by
    ext y; exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y
      ((hf.differentiable (by norm_num)) y).hasDerivAt).deriv
  rw [hd1]; exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x
    (hf.differentiable_deriv_two x).hasDerivAt).deriv

private lemma mul_factor_z_ne_zero_bound {m f z : ℝ} (hm : m ≠ 0) (hf : f ≠ 0) (hz : z < 0) :
    (m : ℂ) ^ 2 * f * z * (z - 1) ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hm))
    (Complex.ofReal_ne_zero.mpr hf)) (Complex.ofReal_ne_zero.mpr hz.ne))
    (by exact_mod_cast (sub_neg.mpr (lt_trans hz zero_lt_one)).ne)

private lemma contDiffAt_evenFactor {a z : ℝ} (ha : 0 < a) (hz : z < a) :
    ContDiffAt ℝ ∞ (evenHeunFactor a) z := by
  have hf : evenHeunFactor a = fun w ↦ (a / (a - w)) ^ ((3 : ℝ) / 2) :=
    funext (evenHeunFactor_def a)
  rw [hf]
  exact (contDiffAt_const.div (contDiffAt_const.sub contDiffAt_id)
    (sub_pos.mpr hz).ne').rpow_const_of_ne (div_pos ha (sub_pos.mpr hz)).ne'

private lemma evenFactor_pos {a z : ℝ} (ha : 0 < a) (hz : z < a) : 0 < evenHeunFactor a z := by
  rw [evenHeunFactor_apply]; exact Real.rpow_pos_of_pos (div_pos ha (sub_pos.mpr hz)) _

private lemma contDiffAt_oddFactor {a z : ℝ} (ha : 0 < a) (hz : z < 0) :
    ContDiffAt ℝ ∞ (oddHeunFactor a) z := by
  have hf : oddHeunFactor a = fun w ↦ evenHeunFactor a w * Real.sqrt (-w) :=
    funext (oddHeunFactor_def a)
  rw [hf]
  exact (contDiffAt_evenFactor ha (lt_trans hz ha)).mul
    (contDiffAt_id.neg.sqrt (neg_pos.mpr hz).ne')

private lemma oddFactor_pos {a z : ℝ} (ha : 0 < a) (hz : z < 0) : 0 < oddHeunFactor a z := by
  rw [oddHeunFactor_apply]
  exact mul_pos (evenFactor_pos ha (lt_trans hz ha)) (Real.sqrt_pos.mpr (neg_pos.mpr hz))

/-- Global bound-sector ODE `E_σ''(x) = ((m σ)² - U_ε(x)) E_σ(x)` on `ℝ`. -/
theorem deriv_deriv_evenBoundMode_sub {lam v eps : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    (heps : 0 < eps) (sigma x : ℝ) :
    deriv (deriv (evenBoundMode lam v eps sigma)) x =
      ((vacuumMass lam v * sigma) ^ 2 - dimLocalizedWell lam v eps x) *
        evenBoundMode lam v eps sigma x := by
  set E := evenBoundMode lam v eps sigma
  set F : ℝ → ℝ := fun y ↦
    deriv (deriv E) y - ((vacuumMass lam v * sigma) ^ 2 - dimLocalizedWell lam v eps y) * E y
  have hE_cd := contDiff_evenBoundMode lam v heps.ne' sigma
  have hF_ne : ∀ y : ℝ, y ≠ 0 → F y = 0 := by
    intro y hy; set m := vacuumMass lam v; have hm : 0 < m := vacuumMass_pos hlam hv
    have ha0 : 0 < heunSingularity eps := lt_trans zero_lt_one (one_lt_heunSingularity heps.ne')
    set ν : ℂ := Complex.I * sigma
    set H_e := Heun.heunG (heunSingularity eps) (evenHeunQ (heunSingularity eps) ν)
      (evenHeunAlpha ν) (evenHeunBeta ν) (1 / 2) (1 / 2)
    have hEG : (fun t ↦ Complex.ofReal (E t)) = fun t ↦
        (evenHeunFactor (heunSingularity eps) (heunCoord m t) : ℂ) * H_e (heunCoord m t) := by
      ext t; exact (ofReal_evenBoundMode heps.ne' lam v sigma t).trans
        (by rw [rpow_div_heunDenom_eq_evenHeunFactor heps.ne'])
    set z := heunCoord m y; have hz := heunCoord_lt_zero hm.ne' hy
    have hH_cd : ContDiffAt ℝ 2 H_e z :=
      ((Heun.contDiffOn_heunG_Iio (validNegRay_even heps.ne')).contDiffAt
        (isOpen_Iio.mem_nhds (lt_trans hz (Heun.localRadius_pos _ _ _ _ _ _)))).of_le (by simp)
    have hP_cd : ContDiffAt ℝ 2 (fun w ↦ (evenHeunFactor (heunSingularity eps) w : ℂ)) z :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp z
        ((contDiffAt_evenFactor ha0 (lt_trans hz ha0)).of_le (by simp))
    have hpull := schrodinger_comp_heunCoord_eq_heunZOp eps m ν (hP_cd.mul hH_cd) (x := y)
    have hEy : (evenHeunFactor (heunSingularity eps) (heunCoord m y) : ℂ) * H_e (heunCoord m y) =
        Complex.ofReal (E y) := (congr_fun hEG y).symm
    rw [← hEG, hEy, deriv_deriv_ofReal_bound (hE_cd.of_le (by simp))] at hpull
    have hver := heunZOp_evenHeunFactor_div heps.ne' hm.ne' ν hz hH_cd
    rw [Heun.heunOp_heunG_eq_zero (validNegRay_even heps.ne') hz] at hver
    rw [(div_eq_zero_iff.mp hver).resolve_right
      (mul_factor_z_ne_zero_bound hm.ne' (evenFactor_pos ha0 (lt_trans hz ha0)).ne' hz)] at hpull
    have hmν : ((m : ℂ) * ν) ^ 2 = -(((m * sigma : ℝ) : ℂ) ^ 2) := by
      simp only [ν]; push_cast
      linear_combination (m : ℂ) ^ 2 * (sigma : ℂ) ^ 2 * Complex.I_sq
    rw [hmν] at hpull
    have hF_c : Complex.ofReal (F y) = 0 := by
      have hm_def : vacuumMass lam v = m := rfl
      dsimp only [F]; rw [hm_def, dimLocalizedWell_def]
      push_cast at hpull ⊢; linear_combination hpull
    exact Complex.ofReal_eq_zero.mp hF_c
  have hFx : F x = 0 := by
    by_cases hx : x = 0
    · subst hx
      have hF_cont : Continuous F :=
        (((contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hE_cd).2).2).continuous).sub
          ((continuous_const.sub (contDiff_dimLocalizedWell lam v eps).continuous).mul
            hE_cd.continuous)
      have hseq : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact tendsto_nhds_unique (hF_cont.continuousAt.tendsto.comp hseq)
        (tendsto_const_nhds.congr' (Eventually.of_forall fun _ ↦ (hF_ne _ (by positivity)).symm))
    · exact hF_ne x hx
  exact sub_eq_zero.mp hFx

/-- Global bound-sector eigenvalue equation `𝓚̂_ε E_σ(x) = ω_σ² E_σ(x)` on `ℝ` (`σ² ≤ 1`). -/
theorem fluctOp_evenBoundMode {lam v eps : ℝ} (hlam : 0 < lam) (hv : 0 < v) (heps : 0 < eps)
    {sigma : ℝ} (hσ : sigma ^ 2 ≤ 1) (x : ℝ) :
    fluctOp lam v eps (evenBoundMode lam v eps sigma) x =
      boundFreq (vacuumMass lam v) sigma ^ 2 * evenBoundMode lam v eps sigma x :=
  (fluctOp_eq_boundFreq_sq_iff hlam.le hv.ne' eps hσ _ x).mpr
    (deriv_deriv_evenBoundMode_sub hlam hv heps sigma x)

/-- Global bound-sector ODE `O_σ''(x) = ((m σ)² - U_ε(x)) O_σ(x)` on `ℝ`. -/
theorem deriv_deriv_oddBoundMode_sub {lam v eps : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    (heps : 0 < eps) (sigma x : ℝ) :
    deriv (deriv (oddBoundMode lam v eps sigma)) x =
      ((vacuumMass lam v * sigma) ^ 2 - dimLocalizedWell lam v eps x) *
        oddBoundMode lam v eps sigma x := by
  set O := oddBoundMode lam v eps sigma
  set F : ℝ → ℝ := fun y ↦
    deriv (deriv O) y - ((vacuumMass lam v * sigma) ^ 2 - dimLocalizedWell lam v eps y) * O y
  have hO_cd := contDiff_oddBoundMode lam v heps.ne' sigma
  have hF_pos : ∀ y : ℝ, 0 < y → F y = 0 := by
    intro y hy; set m := vacuumMass lam v; have hm : 0 < m := vacuumMass_pos hlam hv
    have ha0 : 0 < heunSingularity eps := lt_trans zero_lt_one (one_lt_heunSingularity heps.ne')
    set ν : ℂ := Complex.I * sigma
    set H_o := Heun.heunG (heunSingularity eps) (oddHeunQ (heunSingularity eps) ν)
      (oddHeunAlpha ν) (oddHeunBeta ν) (3 / 2) (1 / 2)
    set G_o : ℝ → ℂ := fun w ↦ (oddHeunFactor (heunSingularity eps) w : ℂ) * H_o w
    have hOG : (fun t ↦ Complex.ofReal (O t)) =ᶠ[𝓝 y]
        fun t ↦ ((2 / m : ℂ)) • G_o (heunCoord m t) := by
      filter_upwards [isOpen_Ioi.mem_nhds hy] with t ht
      change (O t : ℂ) = (2 / m : ℂ) * G_o (heunCoord m t)
      rw [ofReal_oddBoundMode heps.ne', rpow_div_heunDenom_eq_evenHeunFactor heps.ne',
        ← sqrt_neg_heunCoord_of_nonneg hm.le ht.le]
      simp only [G_o, oddHeunFactor_apply, m, ν, H_o]; push_cast; ring
    have hd2_eq : deriv (deriv (fun t ↦ Complex.ofReal (O t))) y =
        (2 / m : ℂ) * deriv (deriv (fun t ↦ G_o (heunCoord m t))) y := by
      have hd1_smul : deriv (fun t ↦ ((2 / m : ℂ)) • G_o (heunCoord m t)) =
          fun t ↦ ((2 / m : ℂ)) • deriv (fun s ↦ G_o (heunCoord m s)) t := by
        ext t; exact deriv_fun_const_smul_field (2 / m : ℂ) _
      rw [hOG.deriv.deriv.self_of_nhds, hd1_smul, deriv_fun_const_smul_field, smul_eq_mul]
    set z := heunCoord m y; have hz := heunCoord_lt_zero hm.ne' hy.ne'
    have hH_cd : ContDiffAt ℝ 2 H_o z :=
      ((Heun.contDiffOn_heunG_Iio (validNegRay_odd heps.ne')).contDiffAt
        (isOpen_Iio.mem_nhds (lt_trans hz (Heun.localRadius_pos _ _ _ _ _ _)))).of_le (by simp)
    have hQ_cd : ContDiffAt ℝ 2 (fun w ↦ (oddHeunFactor (heunSingularity eps) w : ℂ)) z :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp z ((contDiffAt_oddFactor ha0 hz).of_le (by simp))
    have hpull := schrodinger_comp_heunCoord_eq_heunZOp eps m ν (hQ_cd.mul hH_cd) (x := y)
    have hver := heunZOp_oddHeunFactor_div heps.ne' hm.ne' ν hz hH_cd
    rw [Heun.heunOp_heunG_eq_zero (validNegRay_odd heps.ne') hz] at hver
    rw [(div_eq_zero_iff.mp hver).resolve_right
      (mul_factor_z_ne_zero_bound hm.ne' (oddFactor_pos ha0 hz).ne' hz)] at hpull
    have hmul := congr_arg ((2 / m : ℂ) * ·) hpull; simp only [mul_zero, mul_add] at hmul
    have hOy : Complex.ofReal (O y) = (2 / m : ℂ) * G_o z := by
      simpa only [smul_eq_mul] using hOG.self_of_nhds
    have hmν : ((m : ℂ) * ν) ^ 2 = -(((m * sigma : ℝ) : ℂ) ^ 2) := by
      simp only [ν]; push_cast
      linear_combination (m : ℂ) ^ 2 * (sigma : ℂ) ^ 2 * Complex.I_sq
    have hterm2 : (2 / m : ℂ) *
        ((((m : ℂ) * ν) ^ 2 + (m : ℂ) ^ 2 * localizedWell eps (m * y)) * G_o z) =
        -((vacuumMass lam v * sigma : ℂ) ^ 2 - dimLocalizedWell lam v eps y) *
          Complex.ofReal (O y) := by
      rw [hmν, dimLocalizedWell_def, hOy]; push_cast; ring
    rw [← hd2_eq, deriv_deriv_ofReal_bound (hO_cd.of_le (by simp)), hterm2] at hmul
    exact Complex.ofReal_eq_zero.mp (by dsimp only [F]; push_cast; linear_combination hmul)
  have hd1_even : ∀ y, deriv O (-y) = deriv O y := by
    intro y; have h1 := deriv_comp_neg_apply_bound O y
    have heq : (fun t ↦ O (-t)) = -O := by ext t; exact oddBoundMode_neg lam v eps sigma t
    rw [heq, deriv.neg] at h1; linarith
  have hd2_odd : ∀ y, deriv (deriv O) (-y) = -deriv (deriv O) y := by
    intro y; have h1 := deriv_comp_neg_apply_bound (deriv O) y
    have heq : (fun t ↦ deriv O (-t)) = deriv O := by ext t; exact hd1_even t
    rw [heq] at h1; linarith
  have hFx : F x = 0 := by
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have hpos := hF_pos (-x) (neg_pos.mpr hx); dsimp only [F] at hpos
      rw [hd2_odd x, dimLocalizedWell_neg,
        show O (-x) = -O x from oddBoundMode_neg lam v eps sigma x] at hpos; linarith
    · have h0 := hd2_odd 0; rw [neg_zero] at h0
      dsimp only [F]; rw [show deriv (deriv O) 0 = 0 by linarith,
        show O 0 = 0 from oddBoundMode_zero lam v eps sigma, mul_zero, sub_zero]
    · exact hF_pos x hx
  exact sub_eq_zero.mp hFx

/-- Global bound-sector eigenvalue equation `𝓚̂_ε O_σ(x) = ω_σ² O_σ(x)` on `ℝ` (`σ² ≤ 1`). -/
theorem fluctOp_oddBoundMode {lam v eps : ℝ} (hlam : 0 < lam) (hv : 0 < v) (heps : 0 < eps)
    {sigma : ℝ} (hσ : sigma ^ 2 ≤ 1) (x : ℝ) :
    fluctOp lam v eps (oddBoundMode lam v eps sigma) x =
      boundFreq (vacuumMass lam v) sigma ^ 2 * oddBoundMode lam v eps sigma x :=
  (fluctOp_eq_boundFreq_sq_iff hlam.le hv.ne' eps hσ _ x).mpr
    (deriv_deriv_oddBoundMode_sub hlam hv heps sigma x)

private lemma hasDerivAt_pair_of_bound_ode {lam v eps sigma : ℝ} {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (hsol : ∀ y, deriv (deriv g) y =
      ((vacuumMass lam v * sigma) ^ 2 - dimLocalizedWell lam v eps y) * g y) :
    (∀ y, HasDerivAt g (deriv g y) y) ∧ ∀ y, HasDerivAt (deriv g)
      (((vacuumMass lam v * sigma) ^ 2 - dimLocalizedWell lam v eps y) * g y) y :=
  ⟨fun y ↦ (hg.differentiable (by norm_num) y).hasDerivAt,
    fun y ↦ (hg.differentiable_deriv_two y).hasDerivAt.congr_deriv (hsol y)⟩

/-- Constant unit Wronskian `W(E_σ, O_σ)(x) = 1` across all `x ∈ ℝ` (`0 < lam, v, eps`). -/
theorem scalarWronskian_evenBoundMode_oddBoundMode {lam v eps : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    (heps : 0 < eps) (sigma x : ℝ) :
    TauCeti.scalarWronskian (evenBoundMode lam v eps sigma)
      (deriv (evenBoundMode lam v eps sigma)) (oddBoundMode lam v eps sigma)
      (deriv (oddBoundMode lam v eps sigma)) x = 1 := by
  obtain ⟨hE, hE'⟩ := hasDerivAt_pair_of_bound_ode
    ((contDiff_evenBoundMode lam v heps.ne' sigma).of_le (by simp))
    (deriv_deriv_evenBoundMode_sub hlam hv heps sigma)
  obtain ⟨hO, hO'⟩ := hasDerivAt_pair_of_bound_ode
    ((contDiff_oddBoundMode lam v heps.ne' sigma).of_le (by simp))
    (deriv_deriv_oddBoundMode_sub hlam hv heps sigma)
  rw [TauCeti.scalarWronskian_eq_of_hasDerivAt hO hO' hE hE' x 0,
    TauCeti.scalarWronskian_apply, evenBoundMode_zero, deriv_evenBoundMode_zero,
    oddBoundMode_zero, deriv_oddBoundMode_zero hlam hv.ne' eps sigma]; ring

/-- Global Cauchy basis decomposition for any `C^2` solution of
`g''(x) = ((m σ)² - U_ε(x)) g(x)` (`0 < lam, v, eps`). -/
theorem eq_linear_comb_boundModes_of_ode {lam v eps : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    (heps : 0 < eps) (sigma : ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (hsol : ∀ y, deriv (deriv g) y =
      ((vacuumMass lam v * sigma) ^ 2 - dimLocalizedWell lam v eps y) * g y) (x : ℝ) :
    g x = g 0 * evenBoundMode lam v eps sigma x + deriv g 0 * oddBoundMode lam v eps sigma x := by
  obtain ⟨hE, hE'⟩ := hasDerivAt_pair_of_bound_ode
    ((contDiff_evenBoundMode lam v heps.ne' sigma).of_le (by simp))
    (deriv_deriv_evenBoundMode_sub hlam hv heps sigma)
  obtain ⟨hO, hO'⟩ := hasDerivAt_pair_of_bound_ode
    ((contDiff_oddBoundMode lam v heps.ne' sigma).of_le (by simp))
    (deriv_deriv_oddBoundMode_sub hlam hv heps sigma)
  obtain ⟨hg1, hg2⟩ := hasDerivAt_pair_of_bound_ode hg hsol
  have hW_EO := scalarWronskian_evenBoundMode_oddBoundMode hlam hv heps sigma x
  have hW_gO := TauCeti.scalarWronskian_eq_of_hasDerivAt hO hO' hg1 hg2 x 0
  have hW_Eg := TauCeti.scalarWronskian_eq_of_hasDerivAt hg1 hg2 hE hE' x 0
  rw [TauCeti.scalarWronskian_apply] at hW_EO
  rw [TauCeti.scalarWronskian_apply, TauCeti.scalarWronskian_apply,
    oddBoundMode_zero, deriv_oddBoundMode_zero hlam hv.ne' eps sigma] at hW_gO
  rw [TauCeti.scalarWronskian_apply, TauCeti.scalarWronskian_apply,
    evenBoundMode_zero, deriv_evenBoundMode_zero] at hW_Eg
  linear_combination evenBoundMode lam v eps sigma x * hW_gO +
    oddBoundMode lam v eps sigma x * hW_Eg - g x * hW_EO

/-- Global Cauchy basis decomposition `g(x) = g(0) E_σ(x) + g'(0) O_σ(x)` for any `C^2` solution
of `𝓚̂_ε g = ω_σ² g` (`0 < lam, v, eps`, `σ² ≤ 1`). -/
theorem eq_linear_comb_boundModes {lam v eps : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    (heps : 0 < eps) {sigma : ℝ} (hσ : sigma ^ 2 ≤ 1) {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (hsol : ∀ y, fluctOp lam v eps g y = boundFreq (vacuumMass lam v) sigma ^ 2 * g y) (x : ℝ) :
    g x = g 0 * evenBoundMode lam v eps sigma x + deriv g 0 * oddBoundMode lam v eps sigma x :=
  eq_linear_comb_boundModes_of_ode hlam hv heps sigma hg
    (fun y ↦ (fluctOp_eq_boundFreq_sq_iff hlam.le hv.ne' eps hσ g y).mp (hsol y)) x

/-! ### 2. Half-Line Integrability of `dimLocalizedWell` and Jost Quantization -/

/-- Half-line integrability `U_ε ∈ L¹([0, ∞))` of the dimensional localized well (`0 < eps`). -/
theorem integrableOn_dimLocalizedWell {lam v eps : ℝ} (heps : 0 < eps) :
    IntegrableOn (dimLocalizedWell lam v eps) (Ici 0) := by
  set m := vacuumMass lam v
  by_cases hm : m = 0
  · have h0 : dimLocalizedWell lam v eps = 0 := by
      ext x; simp [dimLocalizedWell_def, show vacuumMass lam v = 0 from hm]
    rw [h0]; exact integrableOn_zero
  · have hm_pos : 0 < |m| := abs_pos.mpr hm
    set C : ℝ := m ^ 2 * (6 * (3 + eps ^ 2) / eps ^ 2)
    have hexp_int : IntegrableOn (fun x ↦ C * Real.exp (-|m| * x)) (Ici 0) :=
      ((integrableOn_exp_mul_Ioi (by linarith : -|m| < 0) 0).congr_set_ae
        Ioi_ae_eq_Ici.symm).const_mul C
    refine hexp_int.mono'
      ((contDiff_dimLocalizedWell lam v eps).continuous.aestronglyMeasurable.mono_measure
        Measure.restrict_le_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x (hx : 0 ≤ x)
    rw [Real.norm_eq_abs, dimLocalizedWell_def,
      abs_of_nonneg (mul_nonneg (sq_nonneg _) (localizedWell_nonneg _ _))]
    have hle := mul_le_mul_of_nonneg_left (localizedWell_le_exp heps (m * x)) (sq_nonneg m)
    rwa [abs_mul, abs_of_nonneg hx, show -(|m| * x) = -|m| * x by ring,
      ← mul_assoc] at hle

/-- Growing Jost branch coefficient `A_e(σ, ε)` of the even bound-state Heun mode `E_σ`. -/
noncomputable def evenBoundGrowCoeff (lam v eps sigma : ℝ) : ℝ :=
  ODE.jostGrowCoeff (vacuumMass lam v * sigma) (evenBoundMode lam v eps sigma)
theorem evenBoundGrowCoeff_def (lam v eps sigma : ℝ) : evenBoundGrowCoeff lam v eps sigma =
    ODE.jostGrowCoeff (vacuumMass lam v * sigma) (evenBoundMode lam v eps sigma) := by rfl

/-- Growing Jost branch coefficient `A_o(σ, ε)` of the odd bound-state Heun mode `O_σ`. -/
noncomputable def oddBoundGrowCoeff (lam v eps sigma : ℝ) : ℝ :=
  ODE.jostGrowCoeff (vacuumMass lam v * sigma) (oddBoundMode lam v eps sigma)
theorem oddBoundGrowCoeff_def (lam v eps sigma : ℝ) : oddBoundGrowCoeff lam v eps sigma =
    ODE.jostGrowCoeff (vacuumMass lam v * sigma) (oddBoundMode lam v eps sigma) := by rfl

private lemma jost_comb_with_coeff {κ : ℝ} {q y : ℝ → ℝ} (hκ : 0 < κ) (hq_cont : Continuous q)
    (hq_int : IntegrableOn q (Ici 0)) (hy : ContDiff ℝ 2 y)
    (hode : ∀ x, deriv (deriv y) x = (κ ^ 2 - q x) * y x) :
    ∃! p : ℝ × ℝ, p.1 = ODE.jostGrowCoeff κ y ∧
      ∀ x, y x = p.1 * ODE.jostGrow κ q x + p.2 * ODE.jostDecay κ q x := by
  obtain ⟨p, hp, hp_uniq⟩ := ODE.existsUnique_jost_comb hκ hq_cont hq_int hy hode
  have hcp := ODE.contDiff_jostGrow hκ hq_cont hq_int
  have hcm := ODE.contDiff_jostDecay hκ hq_cont hq_int
  have hp1 : p.1 = ODE.jostGrowCoeff κ y := by
    have hcoeff := ODE.jostGrowCoeff_eq_wronskian hκ hq_cont hq_int hy hode 0
    have hy0 : y 0 = p.1 * ODE.jostGrow κ q 0 + p.2 * ODE.jostDecay κ q 0 := hp 0
    have hy'0 : deriv y 0 =
        p.1 * deriv (ODE.jostGrow κ q) 0 + p.2 * deriv (ODE.jostDecay κ q) 0 := by
      rw [funext hp]
      exact ((((hcp.differentiable (by norm_num) 0).hasDerivAt.const_mul p.1).add
        ((hcm.differentiable (by norm_num) 0).hasDerivAt.const_mul p.2))).deriv
    have hW := ODE.wronskian_jostGrow_jostDecay hκ hq_cont hq_int 0
    rw [TauCeti.scalarWronskian_apply] at hW
    rw [TauCeti.scalarWronskian_apply, hy0, hy'0] at hcoeff
    rw [hcoeff]; field_simp [show 2 * κ ≠ 0 by positivity]; linear_combination p.1 * hW
  exact ⟨p, ⟨hp1, hp⟩, fun q ⟨_, hq⟩ ↦ hp_uniq q hq⟩

/-- Unique Jost decomposition `E_σ(x) = A_e j_+(x) + B_e j_-(x)` (`0 < lam, v, eps, sigma`). -/
theorem evenBoundMode_eq_jost_comb {lam v eps sigma : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    (heps : 0 < eps) (hσ : 0 < sigma) :
    ∃! p : ℝ × ℝ, p.1 = evenBoundGrowCoeff lam v eps sigma ∧
      ∀ x, evenBoundMode lam v eps sigma x =
        p.1 * ODE.jostGrow (vacuumMass lam v * sigma) (dimLocalizedWell lam v eps) x +
          p.2 * ODE.jostDecay (vacuumMass lam v * sigma) (dimLocalizedWell lam v eps) x :=
  jost_comb_with_coeff (mul_pos (vacuumMass_pos hlam hv) hσ)
    (contDiff_dimLocalizedWell lam v eps).continuous (integrableOn_dimLocalizedWell heps)
    ((contDiff_evenBoundMode lam v heps.ne' sigma).of_le (by simp))
    (deriv_deriv_evenBoundMode_sub hlam hv heps sigma)

/-- Unique Jost decomposition `O_σ(x) = A_o j_+(x) + B_o j_-(x)` (`0 < lam, v, eps, sigma`). -/
theorem oddBoundMode_eq_jost_comb {lam v eps sigma : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    (heps : 0 < eps) (hσ : 0 < sigma) :
    ∃! p : ℝ × ℝ, p.1 = oddBoundGrowCoeff lam v eps sigma ∧
      ∀ x, oddBoundMode lam v eps sigma x =
        p.1 * ODE.jostGrow (vacuumMass lam v * sigma) (dimLocalizedWell lam v eps) x +
          p.2 * ODE.jostDecay (vacuumMass lam v * sigma) (dimLocalizedWell lam v eps) x :=
  jost_comb_with_coeff (mul_pos (vacuumMass_pos hlam hv) hσ)
    (contDiff_dimLocalizedWell lam v eps).continuous (integrableOn_dimLocalizedWell heps)
    ((contDiff_oddBoundMode lam v heps.ne' sigma).of_le (by simp))
    (deriv_deriv_oddBoundMode_sub hlam hv heps sigma)

/-- Asymptotic extraction formula for `A_e(σ, ε)` (`eq:Ae-extraction`). -/
theorem tendsto_evenBoundGrowCoeff {lam v eps sigma : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    (heps : 0 < eps) (hσ : 0 < sigma) :
    Tendsto (fun L ↦ Real.exp (-vacuumMass lam v * sigma * L) / (2 * vacuumMass lam v * sigma) *
        (deriv (evenBoundMode lam v eps sigma) L +
          vacuumMass lam v * sigma * evenBoundMode lam v eps sigma L))
      atTop (𝓝 (evenBoundGrowCoeff lam v eps sigma)) := by
  have hκ : 0 < vacuumMass lam v * sigma := mul_pos (vacuumMass_pos hlam hv) hσ
  have hlim := ODE.tendsto_jostGrowCoeff_wronskian hκ
    (contDiff_dimLocalizedWell lam v eps).continuous (integrableOn_dimLocalizedWell heps)
    ((contDiff_evenBoundMode lam v heps.ne' sigma).of_le (by simp))
    (deriv_deriv_evenBoundMode_sub hlam hv heps sigma) 0
  rw [← ODE.jostGrowCoeff_eq_wronskian hκ (contDiff_dimLocalizedWell lam v eps).continuous
    (integrableOn_dimLocalizedWell heps)
    ((contDiff_evenBoundMode lam v heps.ne' sigma).of_le (by simp))
    (deriv_deriv_evenBoundMode_sub hlam hv heps sigma) 0, ← evenBoundGrowCoeff_def] at hlim
  refine hlim.congr fun L ↦ ?_
  rw [show -vacuumMass lam v * sigma * L = -(vacuumMass lam v * sigma) * L by ring,
    show 2 * vacuumMass lam v * sigma = 2 * (vacuumMass lam v * sigma) by ring]

/-- Asymptotic extraction formula for `A_o(σ, ε)`. -/
theorem tendsto_oddBoundGrowCoeff {lam v eps sigma : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    (heps : 0 < eps) (hσ : 0 < sigma) :
    Tendsto (fun L ↦ Real.exp (-vacuumMass lam v * sigma * L) / (2 * vacuumMass lam v * sigma) *
        (deriv (oddBoundMode lam v eps sigma) L +
          vacuumMass lam v * sigma * oddBoundMode lam v eps sigma L))
      atTop (𝓝 (oddBoundGrowCoeff lam v eps sigma)) := by
  have hκ : 0 < vacuumMass lam v * sigma := mul_pos (vacuumMass_pos hlam hv) hσ
  have hlim := ODE.tendsto_jostGrowCoeff_wronskian hκ
    (contDiff_dimLocalizedWell lam v eps).continuous (integrableOn_dimLocalizedWell heps)
    ((contDiff_oddBoundMode lam v heps.ne' sigma).of_le (by simp))
    (deriv_deriv_oddBoundMode_sub hlam hv heps sigma) 0
  rw [← ODE.jostGrowCoeff_eq_wronskian hκ (contDiff_dimLocalizedWell lam v eps).continuous
    (integrableOn_dimLocalizedWell heps)
    ((contDiff_oddBoundMode lam v heps.ne' sigma).of_le (by simp))
    (deriv_deriv_oddBoundMode_sub hlam hv heps sigma) 0, ← oddBoundGrowCoeff_def] at hlim
  refine hlim.congr fun L ↦ ?_
  rw [show -vacuumMass lam v * sigma * L = -(vacuumMass lam v * sigma) * L by ring,
    show 2 * vacuumMass lam v * sigma = 2 * (vacuumMass lam v * sigma) by ring]

private lemma memLp_two_iff_restrict_Ici_of_sq_neg {f : ℝ → ℝ} (hf : Continuous f)
    (hsq : ∀ x, f (-x) ^ 2 = f x ^ 2) :
    MemLp f 2 volume ↔ MemLp f 2 (volume.restrict (Ici 0)) := by
  rw [memLp_two_iff_integrable_sq hf.aestronglyMeasurable,
    memLp_two_iff_integrable_sq (hf.aestronglyMeasurable.mono_measure Measure.restrict_le_self)]
  refine ⟨fun h ↦ h.integrableOn, fun hIci ↦ ?_⟩
  have hIci' : IntegrableOn (fun x ↦ f x ^ 2) (Ici 0) := hIci
  have hIoi : IntegrableOn (fun x ↦ f x ^ 2) (Ioi 0) := hIci'.mono_set Ioi_subset_Ici_self
  have hIic : IntegrableOn (fun x ↦ f x ^ 2) (Iic 0) := by
    have hneg : IntegrableOn (fun x ↦ f (-x) ^ 2) (Iio 0) := by
      have h := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (Homeomorph.neg ℝ).measurableEmbedding).mpr hIoi
      simpa only [neg_preimage, neg_Ioi, neg_zero, Function.comp_def] using h
    rw [integrableOn_Iic_iff_integrableOn_Iio]
    exact hneg.congr_fun (fun x _ ↦ hsq x) measurableSet_Iio
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic.union hIoi

/-- Square-integrability `E_σ ∈ L²(ℝ)` holds if and only if `A_e(σ, ε) = 0`. -/
theorem memLp_evenBoundMode_iff_eq_zero {lam v eps sigma : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    (heps : 0 < eps) (hσ : 0 < sigma) :
    MemLp (evenBoundMode lam v eps sigma) 2 volume ↔ evenBoundGrowCoeff lam v eps sigma = 0 := by
  have hcd := (contDiff_evenBoundMode lam v heps.ne' sigma).of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)
  rw [memLp_two_iff_restrict_Ici_of_sq_neg hcd.continuous
    (fun x ↦ by rw [evenBoundMode_neg])]
  exact ODE.memLp_two_iff_jostGrowCoeff_eq_zero (mul_pos (vacuumMass_pos hlam hv) hσ)
    (contDiff_dimLocalizedWell lam v eps).continuous (integrableOn_dimLocalizedWell heps)
    hcd (deriv_deriv_evenBoundMode_sub hlam hv heps sigma)

/-- Square-integrability `O_σ ∈ L²(ℝ)` holds if and only if `A_o(σ, ε) = 0`. -/
theorem memLp_oddBoundMode_iff_eq_zero {lam v eps sigma : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    (heps : 0 < eps) (hσ : 0 < sigma) :
    MemLp (oddBoundMode lam v eps sigma) 2 volume ↔ oddBoundGrowCoeff lam v eps sigma = 0 := by
  have hcd := (contDiff_oddBoundMode lam v heps.ne' sigma).of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)
  rw [memLp_two_iff_restrict_Ici_of_sq_neg hcd.continuous
    (fun x ↦ by rw [oddBoundMode_neg, neg_sq])]
  exact ODE.memLp_two_iff_jostGrowCoeff_eq_zero (mul_pos (vacuumMass_pos hlam hv) hσ)
    (contDiff_dimLocalizedWell lam v eps).continuous (integrableOn_dimLocalizedWell heps)
    hcd (deriv_deriv_oddBoundMode_sub hlam hv heps sigma)

/-- Nondegeneracy of 1D parity bound states: `A_e(σ, ε)` and `A_o(σ, ε)` cannot both vanish. -/
theorem boundMode_jost_nonzero {lam v eps sigma : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    (heps : 0 < eps) (hσ : 0 < sigma) :
    ¬(evenBoundGrowCoeff lam v eps sigma = 0 ∧ oddBoundGrowCoeff lam v eps sigma = 0) := by
  rintro ⟨hAe, hAo⟩
  set κ := vacuumMass lam v * sigma
  set q := dimLocalizedWell lam v eps
  have hκ : 0 < κ := mul_pos (vacuumMass_pos hlam hv) hσ
  have hqc : Continuous q := (contDiff_dimLocalizedWell lam v eps).continuous
  have hqi : IntegrableOn q (Ici 0) := integrableOn_dimLocalizedWell heps
  have hWe := ODE.jostGrowCoeff_eq_wronskian hκ hqc hqi
    ((contDiff_evenBoundMode lam v heps.ne' sigma).of_le (by simp))
    (deriv_deriv_evenBoundMode_sub hlam hv heps sigma) 0
  have hWo := ODE.jostGrowCoeff_eq_wronskian hκ hqc hqi
    ((contDiff_oddBoundMode lam v heps.ne' sigma).of_le (by simp))
    (deriv_deriv_oddBoundMode_sub hlam hv heps sigma) 0
  rw [← evenBoundGrowCoeff_def, hAe, TauCeti.scalarWronskian_apply,
    evenBoundMode_zero, deriv_evenBoundMode_zero] at hWe
  rw [← oddBoundGrowCoeff_def, hAo, TauCeti.scalarWronskian_apply,
    oddBoundMode_zero, deriv_oddBoundMode_zero hlam hv.ne' eps sigma] at hWo
  have h2κ : 2 * κ ≠ 0 := by positivity
  have hf'0 : deriv (ODE.jostDecay κ q) 0 = 0 := by
    have h := (div_eq_zero_iff.mp hWe.symm).resolve_right h2κ; linarith
  have hf0 : ODE.jostDecay κ q 0 = 0 := by
    have h := (div_eq_zero_iff.mp hWo.symm).resolve_right h2κ; linarith
  have hW := ODE.wronskian_jostGrow_jostDecay hκ hqc hqi 0
  rw [TauCeti.scalarWronskian_apply, hf'0, hf0, mul_zero, mul_zero, sub_zero] at hW
  linarith

/-- **Heun bound-state quantization (`eq:heun-quantization`).** For `0 < σ ≤ 1`, there exists a
nontrivial `C^2`, `L²(ℝ)` eigenfunction of `fluctOp lam v eps` with eigenvalue `ω_σ²` if and only
if `A_e(σ, ε) = 0 ∨ A_o(σ, ε) = 0`. -/
theorem exists_memLp_fluctOp_boundFreq_iff {lam v eps sigma : ℝ} (hlam : 0 < lam)
    (hv : 0 < v) (heps : 0 < eps) (hσ_pos : 0 < sigma) (hσ_le : sigma ≤ 1) :
    (∃ g : ℝ → ℝ, ContDiff ℝ 2 g ∧ MemLp g 2 volume ∧ (∃ x, g x ≠ 0) ∧
      ∀ x, fluctOp lam v eps g x = boundFreq (vacuumMass lam v) sigma ^ 2 * g x) ↔
      evenBoundGrowCoeff lam v eps sigma = 0 ∨ oddBoundGrowCoeff lam v eps sigma = 0 := by
  have hσ2 : sigma ^ 2 ≤ 1 := by nlinarith
  constructor
  · rintro ⟨g, hg, hgL2, ⟨x₀, hx₀⟩, hsol⟩
    have hcomb : ∀ x, g x = g 0 * evenBoundMode lam v eps sigma x +
        deriv g 0 * oddBoundMode lam v eps sigma x :=
      eq_linear_comb_boundModes hlam hv heps hσ2 hg hsol
    have hg_negL2 : MemLp (fun x ↦ g (-x)) 2 volume := by
      rw [memLp_two_iff_integrable_sq hg.continuous.aestronglyMeasurable] at hgL2
      have hcneg : Continuous (fun x ↦ g (-x)) := hg.continuous.comp continuous_neg
      rw [memLp_two_iff_integrable_sq hcneg.aestronglyMeasurable]
      simpa only [Function.comp_def] using
        ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_emb
          (Homeomorph.neg ℝ).measurableEmbedding).mpr hgL2
    have hcoeff_ne : g 0 ≠ 0 ∨ deriv g 0 ≠ 0 := by
      by_contra h0; push Not at h0
      have hgx₀ := hcomb x₀; rw [h0.1, h0.2, zero_mul, zero_mul, add_zero] at hgx₀
      exact hx₀ hgx₀
    rcases hcoeff_ne with hc1 | hc2
    · left
      have hE_eq : evenBoundMode lam v eps sigma =
          (2 * g 0)⁻¹ • (g + fun x ↦ g (-x)) := by
        ext x; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, hcomb x, hcomb (-x),
          evenBoundMode_neg, oddBoundMode_neg]
        field_simp [hc1]; ring
      rw [← memLp_evenBoundMode_iff_eq_zero hlam hv heps hσ_pos, hE_eq]
      exact (hgL2.add hg_negL2).const_smul _
    · right
      have hO_eq : oddBoundMode lam v eps sigma =
          (2 * deriv g 0)⁻¹ • (g - fun x ↦ g (-x)) := by
        ext x; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hcomb x, hcomb (-x),
          evenBoundMode_neg, oddBoundMode_neg]
        field_simp [hc2]; ring
      rw [← memLp_oddBoundMode_iff_eq_zero hlam hv heps hσ_pos, hO_eq]
      exact (hgL2.sub hg_negL2).const_smul _
  · rintro (hAe | hAo)
    · refine ⟨evenBoundMode lam v eps sigma,
        (contDiff_evenBoundMode lam v heps.ne' sigma).of_le (by simp),
        (memLp_evenBoundMode_iff_eq_zero hlam hv heps hσ_pos).mpr hAe,
        ⟨0, by rw [evenBoundMode_zero]; exact one_ne_zero⟩,
        fluctOp_evenBoundMode hlam hv heps hσ2⟩
    · refine ⟨oddBoundMode lam v eps sigma,
        (contDiff_oddBoundMode lam v heps.ne' sigma).of_le (by simp),
        (memLp_oddBoundMode_iff_eq_zero hlam hv heps hσ_pos).mpr hAo, ?_,
        fluctOp_oddBoundMode hlam hv heps hσ2⟩
      by_contra hall; push Not at hall
      have h0 : oddBoundMode lam v eps sigma = 0 := funext hall
      have hd := deriv_oddBoundMode_zero hlam hv.ne' eps sigma
      rw [h0, deriv_zero] at hd; exact zero_ne_one hd

/-! ### 3. Exact First Odd Threshold `ε₁ = √(√3 - 1)` and Literature Parametrizations -/

/-- Exact first odd threshold parameter `ε₁ = √(√3 - 1)` (`eq:exact-eps1`). -/
noncomputable def exactEps1 : ℝ := Real.sqrt (Real.sqrt 3 - 1)
theorem exactEps1_def : exactEps1 = Real.sqrt (Real.sqrt 3 - 1) := by rfl

/-- Strict positivity `0 < ε₁`. -/
theorem exactEps1_pos : 0 < exactEps1 := by
  rw [exactEps1_def, Real.sqrt_pos, sub_pos]
  exact Real.lt_sqrt_of_sq_lt (by norm_num)

/-- Exact square `ε₁² = √3 - 1` (`eq:exact-eps1`). -/
theorem exactEps1_sq : exactEps1 ^ 2 = Real.sqrt 3 - 1 := by
  rw [exactEps1_def, Real.sq_sqrt]
  linarith [Real.lt_sqrt_of_sq_lt (by norm_num : (1 : ℝ) ^ 2 < 3)]

/-- Exact singular parameter `a₁ = (1 + ε₁²) / ε₁² = (3 + √3) / 2`. -/
theorem heunSingularity_exactEps1 : heunSingularity exactEps1 = (3 + Real.sqrt 3) / 2 := by
  rw [heunSingularity_def, exactEps1_sq]
  have h1 : Real.sqrt 3 - 1 ≠ 0 := by
    linarith [Real.lt_sqrt_of_sq_lt (by norm_num : (1 : ℝ) ^ 2 < 3)]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  field_simp [h1]; linear_combination -h3

/-- Equivalence for the degree-one threshold polynomial truncation system `3 b (a - 1) = 1` and
`3 a b = 2 a - 3` (`a ≠ 1`). -/
theorem oddThreshold_trunc_eq_iff {a b : ℝ} (ha1 : a ≠ 1) :
    (3 * b * (a - 1) = 1 ∧ 3 * a * b = 2 * a - 3) ↔
      (b = (3 * (a - 1))⁻¹ ∧ 2 * a ^ 2 - 6 * a + 3 = 0) := by
  have ha_sub : a - 1 ≠ 0 := sub_ne_zero.mpr ha1
  constructor
  · rintro ⟨hb1, hb2⟩
    have hbinv : b = (3 * (a - 1))⁻¹ := by field_simp [ha_sub]; linarith
    refine ⟨hbinv, ?_⟩
    rw [hbinv] at hb2; field_simp [ha_sub] at hb2; linarith
  · rintro ⟨rfl, hquad⟩
    refine ⟨by field_simp [ha_sub], ?_⟩
    field_simp [ha_sub]; linarith

/-- Roots `(3 ± √3) / 2` of `2 a² - 6 a + 3 = 0`. -/
theorem two_mul_sq_sub_six_mul_add_three_iff (a : ℝ) :
    2 * a ^ 2 - 6 * a + 3 = 0 ↔ a = (3 + Real.sqrt 3) / 2 ∨ a = (3 - Real.sqrt 3) / 2 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hfac : 2 * a ^ 2 - 6 * a + 3 =
      2 * (a - (3 + Real.sqrt 3) / 2) * (a - (3 - Real.sqrt 3) / 2) := by
    calc 2 * a ^ 2 - 6 * a + 3
        = 2 * (a - (3 + Real.sqrt 3) / 2) * (a - (3 - Real.sqrt 3) / 2) +
            (Real.sqrt 3 ^ 2 - 3) / 2 := by ring
      _ = 2 * (a - (3 + Real.sqrt 3) / 2) * (a - (3 - Real.sqrt 3) / 2) := by rw [h3]; ring
  rw [hfac, mul_assoc, mul_eq_zero, or_iff_right two_ne_zero, mul_eq_zero,
    sub_eq_zero, sub_eq_zero]

/-- Uniqueness of `a = (3 + √3) / 2` in the admissible locus `1 < a` (`a = 1 + ε⁻² > 1`). -/
theorem one_lt_and_two_mul_sq_sub_six_mul_add_three_iff (a : ℝ) :
    (1 < a ∧ 2 * a ^ 2 - 6 * a + 3 = 0) ↔ a = (3 + Real.sqrt 3) / 2 := by
  rw [two_mul_sq_sub_six_mul_add_three_iff]
  have hsqrt : 1 < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  constructor
  · rintro ⟨ha, rfl | rfl⟩
    · rfl
    · linarith
  · rintro rfl; exact ⟨by linarith, Or.inl rfl⟩

/-- Uniqueness of `ε₁ = √(√3 - 1)` for `heunSingularity eps = (3 + √3) / 2` (`0 < eps`). -/
theorem heunSingularity_eq_threshold_iff {eps : ℝ} (heps : 0 < eps) :
    heunSingularity eps = (3 + Real.sqrt 3) / 2 ↔ eps = exactEps1 := by
  constructor
  · intro ha
    rw [← heunSingularity_exactEps1, heunSingularity_def, heunSingularity_def] at ha
    have hsq : eps ^ 2 = exactEps1 ^ 2 := by
      have he1 := exactEps1_pos.ne'
      field_simp [heps.ne', he1] at ha
      linarith
    exact (sq_eq_sq₀ heps.le exactEps1_pos.le).mp hsq
  · rintro rfl; exact heunSingularity_exactEps1

/-- Degree-one Heun polynomial truncation `G(a₁, a₁ - 3/2; -1, -1, 3/2, 1/2; z) = 1 + (ε₁² / 3) z`
on `z ≤ 0`. -/
theorem oddThreshold_heunG_linear {z : ℝ} (hz : z ≤ 0) :
    Heun.heunG (heunSingularity exactEps1) (oddHeunQ (heunSingularity exactEps1) 0)
      (oddHeunAlpha 0) (oddHeunBeta 0) (3 / 2) (1 / 2) z =
        1 + ((exactEps1 ^ 2 / 3 : ℝ) : ℂ) * (z : ℂ) := by
  rw [oddHeunAlpha_apply, oddHeunBeta_apply, mul_zero, add_zero, sub_zero]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hb₁ : heunSingularity exactEps1 * (3 / 2) * (exactEps1 ^ 2 / 3) =
      heunSingularity exactEps1 - 3 / 2 := by
    rw [heunSingularity_exactEps1, exactEps1_sq]; calc
      (3 + Real.sqrt 3) / 2 * (3 / 2) * ((Real.sqrt 3 - 1) / 3)
          = ((Real.sqrt 3 ^ 2 - 3) + 2 * Real.sqrt 3) / 4 := by ring
      _ = (3 + Real.sqrt 3) / 2 - 3 / 2 := by rw [h3]; ring
  have hb₂ : ((heunSingularity exactEps1 + 1) * (3 / 2) +
      heunSingularity exactEps1 * (1 / 2) - 3 +
      (heunSingularity exactEps1 - 3 / 2)) * (exactEps1 ^ 2 / 3) = 1 := by
    rw [heunSingularity_exactEps1, exactEps1_sq]; calc
      (((3 + Real.sqrt 3) / 2 + 1) * (3 / 2) + (3 + Real.sqrt 3) / 2 * (1 / 2) - 3 +
          ((3 + Real.sqrt 3) / 2 - 3 / 2)) * ((Real.sqrt 3 - 1) / 3)
          = (Real.sqrt 3 ^ 2 - 1) / 2 := by ring
      _ = 1 := by rw [h3]; norm_num
  refine Heun.heunG_neg_one_eq_linear (validNegRay_odd exactEps1_pos.ne') ?_ ?_ hz
  · rw [oddHeunQ_apply, zero_pow two_ne_zero, zero_add, mul_one]
    have h := congrArg Complex.ofReal hb₁
    push_cast at h ⊢; exact h
  · rw [Heun.eta_apply, oddHeunQ_apply, zero_pow two_ne_zero, zero_add, mul_one]
    have h := congrArg Complex.ofReal hb₂
    push_cast at h ⊢; linear_combination h

/-- Exact odd threshold mode `O_th(x) = O_0(x)` at `ε = ε₁` (`σ = 0`). -/
noncomputable def oddThresholdMode (lam v x : ℝ) : ℝ := oddBoundMode lam v exactEps1 0 x
theorem oddThresholdMode_def (lam v x : ℝ) :
    oddThresholdMode lam v x = oddBoundMode lam v exactEps1 0 x := by rfl

/-- Closed-form polynomial-Heun expression for `oddThresholdMode` (`eq:exact-threshold-mode`). -/
theorem oddThresholdMode_eq (lam v x : ℝ) :
    oddThresholdMode lam v x =
      2 / vacuumMass lam v *
        ((1 + exactEps1 ^ 2) / heunDenom exactEps1 (vacuumMass lam v) x) ^ ((3 : ℝ) / 2) *
        Real.sinh (vacuumMass lam v * x / 2) *
        (1 - exactEps1 ^ 2 / 3 * Real.sinh (vacuumMass lam v * x / 2) ^ 2) := by
  rw [oddThresholdMode_def, oddBoundMode_apply, Complex.ofReal_zero, mul_zero]
  rw [oddThreshold_heunG_linear (heunCoord_nonpos _ _), heunCoord_def]
  have hval : 1 + ((exactEps1 ^ 2 / 3 : ℝ) : ℂ) *
      ((-Real.sinh (vacuumMass lam v * x / 2) ^ 2 : ℝ) : ℂ) =
      ((1 - exactEps1 ^ 2 / 3 * Real.sinh (vacuumMass lam v * x / 2) ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [hval, Complex.ofReal_re]

/-- Smoothness (`C^∞`) of `oddThresholdMode`. -/
theorem contDiff_oddThresholdMode (lam v : ℝ) : ContDiff ℝ ∞ (oddThresholdMode lam v) :=
  contDiff_oddBoundMode lam v exactEps1_pos.ne' 0

/-- Odd spatial parity `O_th(-x) = -O_th(x)`. -/
theorem oddThresholdMode_neg (lam v x : ℝ) :
    oddThresholdMode lam v (-x) = -oddThresholdMode lam v x :=
  oddBoundMode_neg lam v exactEps1 0 x

/-- Exact continuum-threshold eigenvalue equation `𝓚̂_{ε₁} O_th(x) = m² O_th(x)` (`ω = m`). -/
theorem fluctOp_oddThresholdMode {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) (x : ℝ) :
    fluctOp lam v exactEps1 (oddThresholdMode lam v) x =
      vacuumMass lam v ^ 2 * oddThresholdMode lam v x := by
  have hfun : oddThresholdMode lam v = oddBoundMode lam v exactEps1 0 :=
    funext (oddThresholdMode_def lam v)
  rw [hfun]
  have h := fluctOp_oddBoundMode hlam hv exactEps1_pos (by norm_num : (0 : ℝ) ^ 2 ≤ 1) x
  simpa [boundFreq_apply] using h

private lemma oddThresholdMode_exp_form (lam v x : ℝ) :
    oddThresholdMode lam v x = 2 / vacuumMass lam v *
      ((1 + exactEps1 ^ 2) /
        (4 * Real.exp (-(vacuumMass lam v * x)) +
          exactEps1 ^ 2 * (1 + Real.exp (-(vacuumMass lam v * x))) ^ 2)) ^ ((3 : ℝ) / 2) *
      ((1 - Real.exp (-(vacuumMass lam v * x))) *
        (4 * Real.exp (-(vacuumMass lam v * x)) -
          exactEps1 ^ 2 / 3 * (1 - Real.exp (-(vacuumMass lam v * x))) ^ 2)) := by
  rw [oddThresholdMode_eq, heunDenom_def]
  set u := vacuumMass lam v * x / 2
  set s := Real.exp u
  set w := Real.exp (-(vacuumMass lam v * x))
  have hs_pos : 0 < s := Real.exp_pos u
  have hw_pos : 0 < w := Real.exp_pos _
  have hw_eq : s ^ 2 * w = 1 := by
    dsimp [s, w, u]; rw [← Real.exp_nat_mul, ← Real.exp_add]
    rw [show (2 : ℕ) * (vacuumMass lam v * x / 2) + -(vacuumMass lam v * x) = 0 by
      push_cast; ring, Real.exp_zero]
  have hsw : (s / 2) ^ 2 * (4 * w) = 1 := by linear_combination hw_eq
  have hsw2 : s / 2 * w = Real.exp (-u) / 2 := by
    dsimp [s, w, u]; rw [div_mul_eq_mul_div, ← Real.exp_add]; congr 2; ring
  have hsinh : Real.sinh u = s / 2 * (1 - w) := by
    rw [Real.sinh_eq, mul_sub, mul_one, hsw2]; dsimp [s]; ring
  have hcosh : Real.cosh u = s / 2 * (1 + w) := by
    rw [Real.cosh_eq, mul_add, mul_one, hsw2]; dsimp [s]; ring
  set A := 4 * w + exactEps1 ^ 2 * (1 + w) ^ 2
  have hA_pos : 0 < A := by have := exactEps1_pos; positivity
  have hden : 1 + exactEps1 ^ 2 * Real.cosh u ^ 2 = (s / 2) ^ 2 * A := by
    rw [hcosh]; dsimp [A]; linear_combination -hsw
  have hfac2 : Real.sinh u * (1 - exactEps1 ^ 2 / 3 * Real.sinh u ^ 2) =
      (s / 2) ^ 3 * ((1 - w) * (4 * w - exactEps1 ^ 2 / 3 * (1 - w) ^ 2)) := by
    rw [hsinh]; linear_combination -((s / 2) * (1 - w) * hsw)
  have hrpow : ((1 + exactEps1 ^ 2) / ((s / 2) ^ 2 * A)) ^ ((3 : ℝ) / 2) =
      ((1 + exactEps1 ^ 2) / A) ^ ((3 : ℝ) / 2) / (s / 2) ^ 3 := by
    rw [show (1 + exactEps1 ^ 2) / ((s / 2) ^ 2 * A) = ((1 + exactEps1 ^ 2) / A) / (s / 2) ^ 2 by
      field_simp [hs_pos.ne', hA_pos.ne']]
    rw [Real.div_rpow (by positivity) (by positivity)]
    congr 1
    rw [← Real.rpow_natCast (s / 2) 2, ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast (s / 2) 3]
    congr 1; norm_num
  rw [hden, hrpow, mul_assoc (2 / vacuumMass lam v * _) (Real.sinh u), hfac2]
  have hs3 : (s / 2) ^ 3 ≠ 0 := by positivity
  field_simp [hs3]

/-- Finite nonzero asymptotic limit of `oddThresholdMode` as `x → +∞`. -/
theorem tendsto_oddThresholdMode_atTop {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) :
    Tendsto (oddThresholdMode lam v) atTop
      (𝓝 (-(2 / (3 * vacuumMass lam v)) * Real.sqrt 3 ^ ((3 : ℝ) / 2) / exactEps1)) := by
  have hm : 0 < vacuumMass lam v := vacuumMass_pos hlam hv
  set f : ℝ → ℝ := fun w ↦ 2 / vacuumMass lam v *
    ((1 + exactEps1 ^ 2) / (4 * w + exactEps1 ^ 2 * (1 + w) ^ 2)) ^ ((3 : ℝ) / 2) *
    ((1 - w) * (4 * w - exactEps1 ^ 2 / 3 * (1 - w) ^ 2))
  have hf_cont : ContinuousAt f 0 := by
    have hden0 : 4 * (0 : ℝ) + exactEps1 ^ 2 * (1 + 0) ^ 2 ≠ 0 := by
      have := exactEps1_pos; positivity
    have hbase0 : (1 + exactEps1 ^ 2) / (4 * (0 : ℝ) + exactEps1 ^ 2 * (1 + 0) ^ 2) ≠ 0 := by
      have := exactEps1_pos; positivity
    have hden_cont : Continuous (fun w : ℝ ↦ 4 * w + exactEps1 ^ 2 * (1 + w) ^ 2) := by fun_prop
    have htail_cont : Continuous (fun w : ℝ ↦
        (1 - w) * (4 * w - exactEps1 ^ 2 / 3 * (1 - w) ^ 2)) := by fun_prop
    exact (continuousAt_const.mul ((ContinuousAt.rpow_const
      (continuousAt_const.div hden_cont.continuousAt hden0) (Or.inl hbase0)))).mul
      htail_cont.continuousAt
  have hw_lim : Tendsto (fun x : ℝ ↦ Real.exp (-(vacuumMass lam v * x))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hm))
  have hf_lim : Tendsto (fun x : ℝ ↦ f (Real.exp (-(vacuumMass lam v * x)))) atTop (𝓝 (f 0)) :=
    hf_cont.tendsto.comp hw_lim
  have hf0 : f 0 = -(2 / (3 * vacuumMass lam v)) * Real.sqrt 3 ^ ((3 : ℝ) / 2) / exactEps1 := by
    dsimp only [f]
    have he1 : 0 < exactEps1 := exactEps1_pos
    have h1 : 1 + exactEps1 ^ 2 = Real.sqrt 3 := by rw [exactEps1_sq]; ring
    have hrpow : ((1 + exactEps1 ^ 2) / (4 * 0 + exactEps1 ^ 2 * (1 + 0) ^ 2)) ^ ((3 : ℝ) / 2) =
        Real.sqrt 3 ^ ((3 : ℝ) / 2) / exactEps1 ^ 3 := by
      rw [show (4 * (0 : ℝ) + exactEps1 ^ 2 * (1 + 0) ^ 2) = exactEps1 ^ 2 by ring, h1,
        Real.div_rpow (by positivity) (by positivity)]
      congr 1
      rw [← Real.rpow_natCast exactEps1 2, ← Real.rpow_mul he1.le,
        ← Real.rpow_natCast exactEps1 3]
      congr 1; norm_num
    rw [hrpow]; field_simp [he1.ne', hm.ne']; ring
  rw [hf0] at hf_lim
  exact hf_lim.congr fun x ↦ (oddThresholdMode_exp_form lam v x).symm

/-- Nonvanishing of the asymptotic limit of `oddThresholdMode` as `x → +∞`. -/
theorem oddThresholdMode_limit_ne_zero {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) :
    -(2 / (3 * vacuumMass lam v)) * Real.sqrt 3 ^ ((3 : ℝ) / 2) / exactEps1 ≠ 0 := by
  have hm := vacuumMass_pos hlam hv; have he1 := exactEps1_pos
  have hpos : 0 < 2 / (3 * vacuumMass lam v) * Real.sqrt 3 ^ ((3 : ℝ) / 2) / exactEps1 := by
    positivity
  rw [neg_mul, neg_div]; linarith

/-- Global boundedness of `oddThresholdMode` on `ℝ` (`0 < lam, v`). -/
theorem bddAbove_abs_oddThresholdMode {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) :
    BddAbove (range fun x ↦ |oddThresholdMode lam v x|) := by
  set L := -(2 / (3 * vacuumMass lam v)) * Real.sqrt 3 ^ ((3 : ℝ) / 2) / exactEps1
  obtain ⟨R₀, hR₀⟩ := Metric.tendsto_atTop.mp (tendsto_oddThresholdMode_atTop hlam hv) 1 one_pos
  set R := max R₀ 0
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
    (contDiff_oddThresholdMode lam v).continuous.continuousOn
  refine ⟨max M (|L| + 1), ?_⟩
  rintro _ ⟨x, rfl⟩
  by_cases hxR : |x| ≤ R
  · rw [abs_le] at hxR
    exact (by simpa [Real.norm_eq_abs] using hM x hxR : |oddThresholdMode lam v x| ≤ M).trans
      (le_max_left _ _)
  · push Not at hxR
    have hbd : |oddThresholdMode lam v (|x|)| ≤ |L| + 1 := by
      have hd := hR₀ (|x|) ((le_max_left R₀ 0).trans hxR.le)
      rw [Real.dist_eq] at hd
      linarith [abs_sub_abs_le_abs_sub (oddThresholdMode lam v (|x|)) L]
    rcases le_total 0 x with h0x | hx0
    · rw [abs_of_nonneg h0x] at hbd; exact hbd.trans (le_max_right _ _)
    · rw [abs_of_nonpos hx0, oddThresholdMode_neg, abs_neg] at hbd
      exact hbd.trans (le_max_right _ _)

/-- Non-square-integrability `O_th ∉ L²(ℝ)` of the bounded threshold mode (`0 < lam, v`). -/
theorem not_memLp_oddThresholdMode {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) :
    ¬MemLp (oddThresholdMode lam v) 2 volume := by
  intro hmem
  set L := -(2 / (3 * vacuumMass lam v)) * Real.sqrt 3 ^ ((3 : ℝ) / 2) / exactEps1
  have hL_ne : L ≠ 0 := oddThresholdMode_limit_ne_zero hlam hv
  have hL_pos : 0 < |L| / 2 := by positivity
  obtain ⟨X₀, hX₀⟩ := Metric.tendsto_atTop.mp (tendsto_oddThresholdMode_atTop hlam hv)
    (|L| / 2) hL_pos
  have hint_sq : IntegrableOn (fun x ↦ oddThresholdMode lam v x ^ 2) (Ici X₀) :=
    ((memLp_two_iff_integrable_sq
      (contDiff_oddThresholdMode lam v).continuous.aestronglyMeasurable).mp hmem).integrableOn
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ (|L| / 2) ^ 2) (Ici X₀) := by
    refine hint_sq.mono' continuous_const.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x (hx : X₀ ≤ x)
    have hd := hX₀ x hx; rw [Real.dist_eq] at hd
    have habs : |L| / 2 ≤ |oddThresholdMode lam v x| := by
      linarith [abs_sub_abs_le_abs_sub L (oddThresholdMode lam v x),
        abs_sub_comm L (oddThresholdMode lam v x)]
    have hle : (|L| / 2) ^ 2 ≤ oddThresholdMode lam v x ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ hL_pos.le habs 2
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hle
  rw [integrableOn_const_iff, Real.volume_Ici] at hconst_int
  rcases hconst_int with hc | hvol
  · rw [eNorm_eq_zero] at hc; exact (pow_pos hL_pos 2).ne' hc
  · exact lt_irrefl (⊤ : ENNReal) hvol

/-- Dorey et al. (2023) threshold parameter `β₁ = log(1 + 1 / ε₁)`. -/
noncomputable def doreyBeta1 : ℝ := Real.log (1 + 1 / exactEps1)
theorem doreyBeta1_def : doreyBeta1 = Real.log (1 + 1 / exactEps1) := by rfl

/-- Strict positivity `0 < β₁`. -/
theorem doreyBeta1_pos : 0 < doreyBeta1 := by
  rw [doreyBeta1_def]
  exact Real.log_pos (by linarith [one_div_pos.mpr exactEps1_pos])

/-- Rigorous lower bound `3 / 4 < β₁` separating `β₁` from the numerical value `0.73289`. -/
theorem doreyBeta1_gt_three_fourths : (3 : ℝ) / 4 < doreyBeta1 := by
  rw [doreyBeta1_def, Real.lt_log_iff_exp_lt (by have := exactEps1_pos; positivity)]
  have heps_lt : exactEps1 < 87 / 100 := by
    refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
    rw [exactEps1_sq]
    have hsqrt : Real.sqrt 3 < 1733 / 1000 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    linarith
  have h1 : (187 / 87 : ℝ) < 1 + 1 / exactEps1 := by
    have hdiv : (100 / 87 : ℝ) < 1 / exactEps1 := by
      rw [lt_div_iff₀ exactEps1_pos]; linarith
    linarith
  have hexp_lt : Real.exp (3 / 4) < 187 / 87 := by
    refine lt_of_pow_lt_pow_left₀ 4 (by norm_num) ?_
    have hpow : Real.exp ((3 : ℝ) / 4) ^ 4 = Real.exp 1 ^ 3 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; push_cast; norm_num
    rw [hpow]
    have he := Real.exp_one_lt_d9
    have he3 : Real.exp 1 ^ 3 < (2.7182818286 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
    linarith [show (2.7182818286 : ℝ) ^ 3 < (187 / 87 : ℝ) ^ 4 by norm_num]
  exact hexp_lt.trans h1

/-- Blaschke et al. (2026) threshold parameter `c₃ = ε₁⁻²`. -/
noncomputable def blaschkeC3 : ℝ := exactEps1⁻¹ ^ 2
theorem blaschkeC3_def : blaschkeC3 = exactEps1⁻¹ ^ 2 := by rfl

/-- Exact closed form `c₃ = (1 + √3) / 2`. -/
theorem blaschkeC3_eq : blaschkeC3 = (1 + Real.sqrt 3) / 2 := by
  rw [blaschkeC3_def, inv_pow, exactEps1_sq]
  have h1 : Real.sqrt 3 - 1 ≠ 0 := by
    linarith [Real.lt_sqrt_of_sq_lt (by norm_num : (1 : ℝ) ^ 2 < 3)]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  field_simp [h1]; linear_combination -h3

/-- Outer-vacuum mass normalization `m = 2` for `λ = 2`, `v = 1`. -/
theorem vacuumMass_two_one : vacuumMass 2 1 = 2 := by
  rw [vacuumMass_def, mul_one, show (2 : ℝ) * 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Exact identification of the Blaschke et al. (2026) potential
`(1/2) (1 + c φ²) / (1 + c) (φ² - 1)²` with `potential 2 1 (1 / √c) φ` for `0 < c`
(`c = ε⁻²`, outer-vacuum mass `2`). -/
theorem blaschkePotential_eq {c : ℝ} (hc : 0 < c) (φ : ℝ) :
    1 / 2 * (1 + c * φ ^ 2) / (1 + c) * (φ ^ 2 - 1) ^ 2 =
      potential 2 1 (1 / Real.sqrt c) φ := by
  rw [potential_def, one_pow, mul_one, mul_one, div_pow, one_pow, Real.sq_sqrt hc.le]
  have hc1 : 1 + c ≠ 0 := by positivity
  have hcinv : 1 + 1 / c ≠ 0 := by positivity
  field_simp [hc.ne', hc1, hcinv]; ring

end Papers.arxiv_2609_27178
