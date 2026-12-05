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
public import PaperLib.Analysis.ODE.Sturm
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Papers.arxiv_2609_27178.ClassicalKink
public import Papers.arxiv_2609_27178.HeunSpectrum

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exact Translational Zero Mode, SUSY Factorization, and Linear Stability

Exact translational zero mode `g₀(x)` of the Christ–Lee one-kink fluctuation operator `𝓚̂_ε`,
closed-form `L²` norm integral `C₀²`, supersymmetric Darboux factorization `𝓚̂_ε = A† A`,
Picone / Sturm–Picone nonnegativity on compact intervals, and full-line linear stability
(`0 ≤ E` for every `L²` eigenfunction) together with simplicity of the zero mode.

## Main declarations

* Static EOM differentiation: `fluctOp_deriv_shiftedKink`.
* Canonical zero mode: `dimlessZeroMode`, `dimlessZeroMode_def`, `dimlessZeroMode_apply`,
  `zeroMode`, `zeroMode_def`, `zeroMode_apply`, `dimlessZeroMode_zero`, `zeroMode_zero`,
  `dimlessZeroMode_neg`, `zeroMode_neg`, `dimlessZeroMode_pos`, `zeroMode_pos`,
  `contDiff_dimlessZeroMode`, `contDiff_zeroMode`, `dimlessZeroMode_logDeriv_bounded`,
  `zeroMode_logDeriv_bounded`, `deriv_dimlessKink_eq_mul_dimlessZeroMode`,
  `zeroMode_eq_mul_deriv_shiftedKink`, `dimlessFluctOp_dimlessZeroMode_eq_zero`,
  `fluctOp_zeroMode_eq_zero`, `memLp_two_zeroMode`.
* Exact `L²` norm: `zeroModeNormSq`, `zeroModeNormSq_def`, `integrable_zeroMode_sq`,
  `zeroModeNormSq_eq`, `zeroModeNormSq_pos`.
* SUSY factorization & linear stability: `susyA`, `susyA_def`, `susyA_apply`, `susyAdag`,
  `susyAdag_def`, `susyAdag_apply`, `susyA_eq_darbouxTransform`, `susyAdag_comp_susyA_eq_fluctOp`,
  `mul_susyA_eq_piconeQuotient`, `mul_fluctOp_eq_susyA_sq_sub_deriv`, `mul_fluctOp_sub_eq`,
  `isSturmLiouvilleSolOn_fluctOp`, `isSturmLiouvilleSolOn_zeroMode`,
  `eq_zero_on_Icc_of_fluctOp_le_zero`, `eq_zero_of_dirichlet_fluctOp_le_zero`,
  `jostGrowCoeff_zeroMode_eq_zero`, `no_negative_eigenvalue_of_memLp`, `simplicity_of_zeroMode`.

## Source correspondence

- `main.tex` (`arXiv:2609.27178v1`): Section 4.2
  (`\label{subsec:zero-mode}`, Eqs. `\label{eq:static-kink-eom}`–`\label{eq:C0-analytic}`,
  SUSY factorization, and Sturm stability).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_27178

open Filter MeasureTheory Set
open scoped ContDiff Topology

/-! ### 1. Differentiating the Static Kink Field Equation -/

private lemma kinkProfile_neg_eps (lam v eps x : ℝ) :
    kinkProfile lam v (-eps) x = kinkProfile lam v eps (-x) := by
  simp only [kinkProfile_def, mul_neg, neg_div, Real.sinh_neg, Real.cosh_neg, neg_sq]; ring

private lemma potential_neg_eps (lam v eps Φ : ℝ) :
    potential lam v (-eps) Φ = potential lam v eps Φ := by
  rw [potential_def, potential_def]; ring

private lemma static_eom_shiftedKink_all {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    (eps x : ℝ) : -iteratedDeriv 2 (shiftedKink lam v eps) x +
      deriv (shiftedPotential lam v eps) (shiftedKink lam v eps x) = 0 := by
  rcases lt_trichotomy eps 0 with heps | rfl | heps
  · have hpos : 0 < -eps := neg_pos.mpr heps
    have hshift : shiftedKink lam v eps = fun y ↦ shiftedKink lam v (-eps) (-y) := by
      ext y
      rw [shiftedKink_def, shiftedKink_def, kinkProfile_neg_eps, neg_neg]
    have hd1 : deriv (shiftedKink lam v eps) =
        fun y ↦ -deriv (shiftedKink lam v (-eps)) (-y) := by
      ext y; rw [hshift]; simpa using deriv_comp_neg (shiftedKink lam v (-eps)) y
    have hd2 : iteratedDeriv 2 (shiftedKink lam v eps) x =
        iteratedDeriv 2 (shiftedKink lam v (-eps)) (-x) := by
      have hcd := ((contDiff_shiftedKink lam v (-eps)).of_le (by simp : (2 : WithTop ℕ∞) ≤ ⊤))
      have hd_neg : HasDerivAt (fun y ↦ -deriv (shiftedKink lam v (-eps)) (-y))
          (-(deriv (deriv (shiftedKink lam v (-eps))) (-x) * (-1))) x :=
        ((hcd.differentiable_deriv_two (-x)).hasDerivAt.comp x (hasDerivAt_neg x)).neg
      rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, hd_neg.deriv,
        iteratedDeriv_succ, iteratedDeriv_one]; ring
    have hpot : shiftedPotential lam v eps = shiftedPotential lam v (-eps) := by
      ext φ; rw [shiftedPotential_def, shiftedPotential_def, potential_neg_eps]
    have heom := static_eom_shiftedKink hlam hv hpos (-x)
    rw [hd2, hpot]
    simpa [hshift] using heom
  · have hshift : shiftedKink lam v 0 = fun _ ↦ v := by
      ext y; simp [shiftedKink_def, kinkProfile_def]
    rw [hshift, iteratedDeriv_succ, iteratedDeriv_one, deriv_const', deriv_const', neg_zero,
      zero_add, deriv_shiftedPotential, sub_self, deriv_potential]; ring
  · exact static_eom_shiftedKink hlam hv heps x

/-- Differentiating the static kink equation `-f''(x) + 𝒱'(f(x)) = 0` shows that `f'(x)` lies in
the kernel of the fluctuation operator `𝓚̂_ε` (`0 < lam`, `0 < v`). -/
theorem fluctOp_deriv_shiftedKink {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) (eps x : ℝ) :
    fluctOp lam v eps (deriv (shiftedKink lam v eps)) x = 0 := by
  have heq : deriv (deriv (shiftedKink lam v eps)) =
      fun y ↦ deriv (shiftedPotential lam v eps) (shiftedKink lam v eps y) := by
    ext y
    have h := static_eom_shiftedKink_all hlam hv eps y
    rw [iteratedDeriv_succ, iteratedDeriv_one] at h
    linarith
  have hf_cd : ContDiff ℝ 3 (shiftedKink lam v eps) :=
    (contDiff_shiftedKink lam v eps).of_le (by simp)
  have hV_cd : ContDiff ℝ 2 (shiftedPotential lam v eps) :=
    (contDiff_shiftedPotential lam v eps).of_le (by simp)
  have hL : HasDerivAt (deriv (deriv (shiftedKink lam v eps)))
      (deriv (deriv (deriv (shiftedKink lam v eps))) x) x := by
    have hd1 : ContDiff ℝ 2 (deriv (shiftedKink lam v eps)) :=
      (contDiff_succ_iff_deriv (n := 2)).mp hf_cd |>.2.2
    have hd2 : ContDiff ℝ 1 (deriv (deriv (shiftedKink lam v eps))) :=
      (contDiff_succ_iff_deriv (n := 1)).mp hd1 |>.2.2
    exact (hd2.differentiable (by norm_num) x).hasDerivAt
  have hR : HasDerivAt (fun y ↦ deriv (shiftedPotential lam v eps) (shiftedKink lam v eps y))
      (deriv (deriv (shiftedPotential lam v eps)) (shiftedKink lam v eps x) *
        deriv (shiftedKink lam v eps) x) x :=
    (hV_cd.differentiable_deriv_two _).hasDerivAt.comp x
      (((hf_cd.differentiable (by norm_num)) x).hasDerivAt)
  nth_rw 1 [heq] at hL
  have huniq := hL.unique hR
  rw [fluctOp_apply, iteratedDeriv_succ, iteratedDeriv_one]
  linarith

/-! ### 2. Canonical Origin-Normalized Zero Mode `g₀(x)` -/

/-- Dimensionless origin-normalized translational zero mode
`g₀(X) = (1 + ε²)^{3/2} cosh(X / 2) / (1 + ε² cosh²(X / 2))^{3/2}`. -/
noncomputable def dimlessZeroMode (eps X : ℝ) : ℝ :=
  (1 + eps ^ 2) ^ ((3 : ℝ) / 2) * Real.cosh (X / 2) /
    (1 + eps ^ 2 * Real.cosh (X / 2) ^ 2) ^ ((3 : ℝ) / 2)

/-- Function-level unfolding of `dimlessZeroMode`. -/
theorem dimlessZeroMode_def (eps X : ℝ) : dimlessZeroMode eps X =
    (1 + eps ^ 2) ^ ((3 : ℝ) / 2) * Real.cosh (X / 2) /
      (1 + eps ^ 2 * Real.cosh (X / 2) ^ 2) ^ ((3 : ℝ) / 2) := by rfl

/-- Pointwise evaluation of `dimlessZeroMode`. -/
@[simp, grind =]
theorem dimlessZeroMode_apply (eps X : ℝ) : dimlessZeroMode eps X =
    (1 + eps ^ 2) ^ ((3 : ℝ) / 2) * Real.cosh (X / 2) /
      (1 + eps ^ 2 * Real.cosh (X / 2) ^ 2) ^ ((3 : ℝ) / 2) := by rfl

/-- Canonical origin-normalized translational zero mode `g₀(x) = dimlessZeroMode eps (m x)`. -/
noncomputable def zeroMode (lam v eps x : ℝ) : ℝ :=
  dimlessZeroMode eps (vacuumMass lam v * x)

/-- Function-level unfolding of `zeroMode`. -/
theorem zeroMode_def (lam v eps x : ℝ) :
    zeroMode lam v eps x = dimlessZeroMode eps (vacuumMass lam v * x) := by rfl

/-- Pointwise evaluation of `zeroMode`. -/
@[simp]
theorem zeroMode_apply (lam v eps x : ℝ) : zeroMode lam v eps x =
    (1 + eps ^ 2) ^ ((3 : ℝ) / 2) * Real.cosh (vacuumMass lam v * x / 2) /
      (1 + eps ^ 2 * Real.cosh (vacuumMass lam v * x / 2) ^ 2) ^ ((3 : ℝ) / 2) := by
  rfl

/-- Normalization at the origin: `dimlessZeroMode eps 0 = 1`. -/
theorem dimlessZeroMode_zero (eps : ℝ) : dimlessZeroMode eps 0 = 1 := by
  rw [dimlessZeroMode_apply]
  simp only [zero_div, Real.cosh_zero, mul_one, one_pow]
  exact div_self (Real.rpow_pos_of_pos (by positivity) _).ne'

/-- Normalization at the origin: `zeroMode lam v eps 0 = 1`. -/
theorem zeroMode_zero (lam v eps : ℝ) : zeroMode lam v eps 0 = 1 := by
  rw [zeroMode_def, mul_zero, dimlessZeroMode_zero]

/-- Even spatial parity of `dimlessZeroMode`. -/
theorem dimlessZeroMode_neg (eps X : ℝ) : dimlessZeroMode eps (-X) = dimlessZeroMode eps X := by
  simp [dimlessZeroMode_apply, neg_div]

/-- Even spatial parity `g₀(-x) = g₀(x)` of `zeroMode`. -/
theorem zeroMode_neg (lam v eps x : ℝ) : zeroMode lam v eps (-x) = zeroMode lam v eps x := by
  rw [zeroMode_def, zeroMode_def, mul_neg, dimlessZeroMode_neg]

/-- Strict positivity `0 < dimlessZeroMode eps X` everywhere on `ℝ`. -/
theorem dimlessZeroMode_pos (eps X : ℝ) : 0 < dimlessZeroMode eps X := by
  rw [dimlessZeroMode_apply]
  have h1 : 0 < 1 + eps ^ 2 := by positivity
  have h2 : 0 < Real.cosh (X / 2) := Real.cosh_pos _
  have h3 : 0 < 1 + eps ^ 2 * Real.cosh (X / 2) ^ 2 := by positivity
  positivity

/-- Strict positivity `0 < zeroMode lam v eps x` everywhere on `ℝ`. -/
theorem zeroMode_pos (lam v eps x : ℝ) : 0 < zeroMode lam v eps x := by
  rw [zeroMode_def]; exact dimlessZeroMode_pos eps _

/-- Nonvanishing of `dimlessZeroMode` on `ℝ`. -/
theorem dimlessZeroMode_ne_zero (eps X : ℝ) : dimlessZeroMode eps X ≠ 0 :=
  (dimlessZeroMode_pos eps X).ne'

/-- Nonvanishing of `zeroMode` on `ℝ`. -/
theorem zeroMode_ne_zero (lam v eps x : ℝ) : zeroMode lam v eps x ≠ 0 :=
  (zeroMode_pos lam v eps x).ne'

/-- Smoothness (`C^∞`) of `dimlessZeroMode eps`. -/
theorem contDiff_dimlessZeroMode (eps : ℝ) : ContDiff ℝ ∞ (dimlessZeroMode eps) := by
  have h : dimlessZeroMode eps = fun X ↦ (1 + eps ^ 2) ^ ((3 : ℝ) / 2) * Real.cosh (X / 2) /
      (1 + eps ^ 2 * Real.cosh (X / 2) ^ 2) ^ ((3 : ℝ) / 2) := by
    ext X; exact dimlessZeroMode_apply eps X
  rw [h]
  refine (contDiff_const.mul (by fun_prop)).div ?_ fun X ↦
    (Real.rpow_pos_of_pos (by positivity) _).ne'
  exact ContDiff.rpow_const_of_ne (by fun_prop) fun X ↦ by positivity

/-- Smoothness (`C^∞`) of `zeroMode lam v eps`. -/
theorem contDiff_zeroMode (lam v eps : ℝ) : ContDiff ℝ ∞ (zeroMode lam v eps) := by
  have h : zeroMode lam v eps = fun x ↦ dimlessZeroMode eps (vacuumMass lam v * x) := by
    ext x; exact zeroMode_def lam v eps x
  rw [h]; exact (contDiff_dimlessZeroMode eps).comp (by fun_prop)

private lemma rpow_three_halves {a : ℝ} (ha : 0 ≤ a) : a ^ ((3 : ℝ) / 2) = a * Real.sqrt a := by
  rcases eq_or_lt_of_le ha with rfl | ha0
  · simp [Real.zero_rpow (by norm_num : (3 : ℝ) / 2 ≠ 0)]
  · rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add ha0, Real.rpow_one,
      Real.sqrt_eq_rpow]

/-- Exact `HasDerivAt` formula for `dimlessZeroMode eps` in logarithmic-derivative
factored form. -/
theorem hasDerivAt_dimlessZeroMode (eps X : ℝ) :
    HasDerivAt (dimlessZeroMode eps)
      (dimlessZeroMode eps X * (Real.sinh (X / 2) * (1 - 2 * eps ^ 2 * Real.cosh (X / 2) ^ 2) /
        (2 * Real.cosh (X / 2) * (1 + eps ^ 2 * Real.cosh (X / 2) ^ 2)))) X := by
  have hfun : dimlessZeroMode eps = fun Y ↦
      (1 + eps ^ 2) ^ ((3 : ℝ) / 2) * Real.cosh (Y / 2) /
        ((1 + eps ^ 2 * Real.cosh (Y / 2) ^ 2) *
          Real.sqrt (1 + eps ^ 2 * Real.cosh (Y / 2) ^ 2)) := by
    ext Y
    rw [dimlessZeroMode_apply,
      rpow_three_halves (by positivity : 0 ≤ 1 + eps ^ 2 * Real.cosh (Y / 2) ^ 2)]
  have hhalf : HasDerivAt (fun Y : ℝ ↦ Y / 2) (1 / 2) X := by
    simpa using (hasDerivAt_id X).div_const 2
  have hc : HasDerivAt (fun Y ↦ Real.cosh (Y / 2)) (Real.sinh (X / 2) * (1 / 2)) X := by
    change HasDerivAt (Real.cosh ∘ fun Y : ℝ ↦ Y / 2) _ X
    exact (Real.hasDerivAt_cosh (X / 2)).comp X hhalf
  have hDpos : 0 < 1 + eps ^ 2 * Real.cosh (X / 2) ^ 2 := by positivity
  have hD : HasDerivAt (fun Y ↦ 1 + eps ^ 2 * Real.cosh (Y / 2) ^ 2)
      (eps ^ 2 * (Real.sinh (X / 2) * Real.cosh (X / 2))) X := by
    refine (((hc.fun_pow 2).const_mul (eps ^ 2)).const_add 1).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
  have hden := hD.fun_mul (hD.sqrt hDpos.ne')
  have hden_ne : (1 + eps ^ 2 * Real.cosh (X / 2) ^ 2) *
      Real.sqrt (1 + eps ^ 2 * Real.cosh (X / 2) ^ 2) ≠ 0 :=
    mul_ne_zero hDpos.ne' (Real.sqrt_pos.mpr hDpos).ne'
  rw [hfun]
  refine ((hc.const_mul _).fun_div hden hden_ne).congr_deriv ?_
  rw [← hfun, dimlessZeroMode_apply,
    rpow_three_halves (by positivity : 0 ≤ 1 + eps ^ 2 * Real.cosh (X / 2) ^ 2)]
  have hc_ne : Real.cosh (X / 2) ≠ 0 := (Real.cosh_pos _).ne'
  have hs_ne : Real.sqrt (1 + eps ^ 2 * Real.cosh (X / 2) ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr hDpos).ne'
  field_simp [hDpos.ne', hs_ne, hc_ne]
  rw [Real.sq_sqrt hDpos.le]; ring

/-- Logarithmic derivative `g₀'(X) / g₀(X)` of the dimensionless zero mode. -/
theorem deriv_dimlessZeroMode_div (eps X : ℝ) :
    deriv (dimlessZeroMode eps) X / dimlessZeroMode eps X =
      Real.sinh (X / 2) * (1 - 2 * eps ^ 2 * Real.cosh (X / 2) ^ 2) /
        (2 * Real.cosh (X / 2) * (1 + eps ^ 2 * Real.cosh (X / 2) ^ 2)) := by
  rw [(hasDerivAt_dimlessZeroMode eps X).deriv,
    mul_div_cancel_left₀ _ (dimlessZeroMode_ne_zero eps X)]

/-- Uniform bound `|g₀'(X) / g₀(X)| ≤ 1` for the dimensionless zero-mode log-derivative. -/
theorem dimlessZeroMode_logDeriv_bounded (eps X : ℝ) :
    |deriv (dimlessZeroMode eps) X / dimlessZeroMode eps X| ≤ 1 := by
  rw [deriv_dimlessZeroMode_div, abs_div]
  have hcosh : 0 < Real.cosh (X / 2) := Real.cosh_pos _
  have hD : 0 < 1 + eps ^ 2 * Real.cosh (X / 2) ^ 2 := by positivity
  have hsinh_le : |Real.sinh (X / 2)| ≤ Real.cosh (X / 2) := by
    rw [← sq_le_sq₀ (abs_nonneg _) hcosh.le, sq_abs]
    linarith [Real.cosh_sq_sub_sinh_sq (X / 2)]
  have hfac_le : |1 - 2 * eps ^ 2 * Real.cosh (X / 2) ^ 2| ≤
      2 * (1 + eps ^ 2 * Real.cosh (X / 2) ^ 2) := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg eps, sq_nonneg (Real.cosh (X / 2))]
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.cosh (X / 2) *
      (1 + eps ^ 2 * Real.cosh (X / 2) ^ 2))]
  refine (div_le_one (by positivity)).mpr ?_
  calc |Real.sinh (X / 2)| * |1 - 2 * eps ^ 2 * Real.cosh (X / 2) ^ 2|
      ≤ Real.cosh (X / 2) * (2 * (1 + eps ^ 2 * Real.cosh (X / 2) ^ 2)) :=
        mul_le_mul hsinh_le hfac_le (abs_nonneg _) hcosh.le
    _ = 2 * Real.cosh (X / 2) * (1 + eps ^ 2 * Real.cosh (X / 2) ^ 2) := by ring

/-- Logarithmic derivative `g₀'(x) / g₀(x)` of the dimensional zero mode. -/
theorem deriv_zeroMode_div (lam v eps x : ℝ) :
    deriv (zeroMode lam v eps) x / zeroMode lam v eps x = vacuumMass lam v *
      (deriv (dimlessZeroMode eps) (vacuumMass lam v * x) /
        dimlessZeroMode eps (vacuumMass lam v * x)) := by
  have hfun : zeroMode lam v eps = fun y ↦ dimlessZeroMode eps (vacuumMass lam v * y) := by
    ext y; exact zeroMode_def lam v eps y
  rw [hfun, deriv_comp_mul_left, smul_eq_mul]
  dsimp only
  ring

/-- Uniform bound `|g₀'(x) / g₀(x)| ≤ |m|` for the dimensional zero-mode log-derivative. -/
theorem zeroMode_logDeriv_bounded (lam v eps x : ℝ) :
    |deriv (zeroMode lam v eps) x / zeroMode lam v eps x| ≤ |vacuumMass lam v| := by
  rw [deriv_zeroMode_div, abs_mul]
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left (dimlessZeroMode_logDeriv_bounded eps _) (abs_nonneg _)

/-- Exact proportionality `χ_ε'(X) = ε / (2 √(1 + ε²)) * dimlessZeroMode eps X`. -/
theorem deriv_dimlessKink_eq_mul_dimlessZeroMode (eps X : ℝ) :
    deriv (dimlessKink eps) X = eps / (2 * Real.sqrt (1 + eps ^ 2)) * dimlessZeroMode eps X := by
  rw [deriv_dimlessKink, dimlessZeroMode_apply,
    rpow_three_halves (by positivity : 0 ≤ 1 + eps ^ 2),
    rpow_three_halves (by positivity : 0 ≤ 1 + eps ^ 2 * Real.cosh (X / 2) ^ 2)]
  have h1 : Real.sqrt (1 + eps ^ 2) ≠ 0 := by positivity
  have hD : 1 + eps ^ 2 * Real.cosh (X / 2) ^ 2 ≠ 0 := by positivity
  have hsD : Real.sqrt (1 + eps ^ 2 * Real.cosh (X / 2) ^ 2) ≠ 0 := by positivity
  field_simp [h1, hD, hsD]

/-- Exact proportionality between `zeroMode` and `deriv (shiftedKink lam v eps)` for `eps ≠ 0`. -/
theorem zeroMode_eq_mul_deriv_shiftedKink {lam v eps : ℝ} (hlam : 0 < lam) (hv : v ≠ 0)
    (heps : eps ≠ 0) (x : ℝ) :
    zeroMode lam v eps x =
      (2 * Real.sqrt (1 + eps ^ 2) / (v * vacuumMass lam v * eps)) *
        deriv (shiftedKink lam v eps) x := by
  have hm : vacuumMass lam v ≠ 0 := by
    rw [vacuumMass_def]; exact mul_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne' hv
  have hd : deriv (shiftedKink lam v eps) x =
      v * vacuumMass lam v * deriv (dimlessKink eps) (vacuumMass lam v * x) := by
    have hfun : shiftedKink lam v eps =
        fun y ↦ v * dimlessKink eps (vacuumMass lam v * y) + v := by
      ext y; rw [shiftedKink_def, kinkProfile_eq_mul_dimlessKink]
    rw [hfun, deriv_add_const, deriv_const_mul_field, deriv_comp_mul_left]; ring
  rw [hd, deriv_dimlessKink_eq_mul_dimlessZeroMode, ← zeroMode_def]
  have hsq : Real.sqrt (1 + eps ^ 2) ≠ 0 := by positivity
  field_simp [hv, hm, heps, hsq]

/-- Direct verification that `dimlessZeroMode eps` solves `𝓚_ε g₀ = 0` for every `eps : ℝ`. -/
theorem dimlessFluctOp_dimlessZeroMode_eq_zero (eps X : ℝ) :
    dimlessFluctOp eps (dimlessZeroMode eps) X = 0 := by
  set g := dimlessZeroMode eps
  let L : ℝ → ℝ := fun Y ↦ Real.sinh (Y / 2) * (1 - 2 * eps ^ 2 * Real.cosh (Y / 2) ^ 2) /
    (2 * Real.cosh (Y / 2) * (1 + eps ^ 2 * Real.cosh (Y / 2) ^ 2))
  have hd1 : deriv g = fun Y ↦ g Y * L Y := by
    ext Y; exact (hasDerivAt_dimlessZeroMode eps Y).deriv
  have hhalf : HasDerivAt (fun Y : ℝ ↦ Y / 2) (1 / 2) X := by
    simpa using (hasDerivAt_id X).div_const 2
  have hs : HasDerivAt (fun Y ↦ Real.sinh (Y / 2)) (Real.cosh (X / 2) * (1 / 2)) X := by
    change HasDerivAt (Real.sinh ∘ fun Y : ℝ ↦ Y / 2) _ X
    exact (Real.hasDerivAt_sinh (X / 2)).comp X hhalf
  have hc : HasDerivAt (fun Y ↦ Real.cosh (Y / 2)) (Real.sinh (X / 2) * (1 / 2)) X := by
    change HasDerivAt (Real.cosh ∘ fun Y : ℝ ↦ Y / 2) _ X
    exact (Real.hasDerivAt_cosh (X / 2)).comp X hhalf
  have hnum : HasDerivAt (fun Y ↦ Real.sinh (Y / 2) * (1 - 2 * eps ^ 2 * Real.cosh (Y / 2) ^ 2))
      (Real.cosh (X / 2) * (1 / 2) * (1 - 2 * eps ^ 2 * Real.cosh (X / 2) ^ 2) +
        Real.sinh (X / 2) * (-(2 * eps ^ 2 * (2 * Real.cosh (X / 2) *
          (Real.sinh (X / 2) * (1 / 2)))))) X := by
    have hc2 := ((hc.fun_pow 2).const_mul (2 * eps ^ 2)).const_sub 1
    simpa [Nat.cast_ofNat] using hs.fun_mul hc2
  have hden : HasDerivAt
      (fun Y ↦ 2 * Real.cosh (Y / 2) * (1 + eps ^ 2 * Real.cosh (Y / 2) ^ 2))
      (2 * (Real.sinh (X / 2) * (1 / 2)) * (1 + eps ^ 2 * Real.cosh (X / 2) ^ 2) +
        2 * Real.cosh (X / 2) * (eps ^ 2 * (2 * Real.cosh (X / 2) *
          (Real.sinh (X / 2) * (1 / 2))))) X := by
    have hc2 := ((hc.fun_pow 2).const_mul (eps ^ 2)).const_add 1
    simpa [Nat.cast_ofNat] using (hc.const_mul 2).fun_mul hc2
  have hden_ne : 2 * Real.cosh (X / 2) * (1 + eps ^ 2 * Real.cosh (X / 2) ^ 2) ≠ 0 := by
    have := Real.cosh_pos (X / 2); positivity
  have hdL := hnum.fun_div hden hden_ne
  have hd2 := ((hasDerivAt_dimlessZeroMode eps X).fun_mul hdL).deriv
  change deriv (fun Y ↦ g Y * L Y) X = _ at hd2
  rw [← hd1] at hd2
  rw [dimlessFluctOp_apply, hd2, hessianPotential_def, localizedWell_eq_div_cosh, dimlessKink_sq]
  have hD_ne : 1 + eps ^ 2 * Real.cosh (X / 2) ^ 2 ≠ 0 := by positivity
  have hch2 : Real.sinh (X / 2) ^ 2 = Real.cosh (X / 2) ^ 2 - 1 := by
    linear_combination -Real.cosh_sq_sub_sinh_sq (X / 2)
  have hc_ne : Real.cosh (X / 2) ≠ 0 := (Real.cosh_pos _).ne'
  have hzero : -(g X * (Real.sinh (X / 2) * (1 - 2 * eps ^ 2 * Real.cosh (X / 2) ^ 2) /
      (2 * Real.cosh (X / 2) * (1 + eps ^ 2 * Real.cosh (X / 2) ^ 2))) *
      (Real.sinh (X / 2) * (1 - 2 * eps ^ 2 * Real.cosh (X / 2) ^ 2) /
        (2 * Real.cosh (X / 2) * (1 + eps ^ 2 * Real.cosh (X / 2) ^ 2))) +
      g X * (((Real.cosh (X / 2) * (1 / 2) * (1 - 2 * eps ^ 2 * Real.cosh (X / 2) ^ 2) +
        Real.sinh (X / 2) * -(2 * eps ^ 2 * (2 * Real.cosh (X / 2) *
          (Real.sinh (X / 2) * (1 / 2))))) *
        (2 * Real.cosh (X / 2) * (1 + eps ^ 2 * Real.cosh (X / 2) ^ 2)) -
        Real.sinh (X / 2) * (1 - 2 * eps ^ 2 * Real.cosh (X / 2) ^ 2) *
        (2 * (Real.sinh (X / 2) * (1 / 2)) * (1 + eps ^ 2 * Real.cosh (X / 2) ^ 2) +
          2 * Real.cosh (X / 2) * (eps ^ 2 * (2 * Real.cosh (X / 2) *
            (Real.sinh (X / 2) * (1 / 2)))))) /
        (2 * Real.cosh (X / 2) * (1 + eps ^ 2 * Real.cosh (X / 2) ^ 2)) ^ 2)) +
      (1 - 3 * (1 + 2 * eps ^ 2 + 5 * (eps ^ 2 * Real.sinh (X / 2) ^ 2 /
        (1 + eps ^ 2 * Real.cosh (X / 2) ^ 2))) /
        (4 * (1 + eps ^ 2 * Real.cosh (X / 2) ^ 2))) * g X = 0 := by
    field_simp [hc_ne, hD_ne]
    rw [hch2]
    ring
  exact hzero

/-- Exact zero-mode eigenvalue equation `𝓚̂_ε g₀ = 0` for all `0 ≤ lam`, `v ≠ 0`, `eps`, `x`. -/
theorem fluctOp_zeroMode_eq_zero {lam v : ℝ} (hlam : 0 ≤ lam) (hv : v ≠ 0) (eps x : ℝ) :
    fluctOp lam v eps (zeroMode lam v eps) x = 0 := by
  have hfun : zeroMode lam v eps = fun y ↦ dimlessZeroMode eps (vacuumMass lam v * y) := by
    ext y; exact zeroMode_def lam v eps y
  rw [hfun, fluctOp_comp_vacuumMass hlam hv, dimlessFluctOp_dimlessZeroMode_eq_zero, mul_zero]

/-- Exponential tail bound `dimlessZeroMode eps X ≤ C * exp (-|X|)` for `eps ≠ 0`. -/
theorem dimlessZeroMode_le_exp {eps : ℝ} (heps : eps ≠ 0) (X : ℝ) :
    dimlessZeroMode eps X ≤ 4 * (1 + eps ^ 2) ^ ((3 : ℝ) / 2) / |eps| ^ 3 * Real.exp (-|X|) := by
  rw [dimlessZeroMode_apply, rpow_three_halves (by positivity : 0 ≤ 1 + eps ^ 2 * _)]
  set c := Real.cosh (X / 2)
  have hc_pos : 0 < c := Real.cosh_pos _
  have hD_ge : eps ^ 2 * c ^ 2 ≤ 1 + eps ^ 2 * c ^ 2 := le_add_of_nonneg_left zero_le_one
  have hs_ge : |eps| * c ≤ Real.sqrt (1 + eps ^ 2 * c ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, sq_abs]; exact hD_ge
  have hden_ge : |eps| ^ 3 * c ^ 3 ≤
      (1 + eps ^ 2 * c ^ 2) * Real.sqrt (1 + eps ^ 2 * c ^ 2) := by
    have hmul := mul_le_mul hD_ge hs_ge (by positivity) (by positivity)
    calc |eps| ^ 3 * c ^ 3 = eps ^ 2 * c ^ 2 * (|eps| * c) := by rw [← sq_abs eps]; ring
      _ ≤ (1 + eps ^ 2 * c ^ 2) * Real.sqrt (1 + eps ^ 2 * c ^ 2) := hmul
  have hcosh_exp : Real.exp (|X| / 2) / 2 ≤ c := by
    dsimp only [c]
    rw [← Real.cosh_abs, abs_div, Nat.abs_ofNat, Real.cosh_eq]
    linarith [Real.exp_pos (-(|X| / 2))]
  have hc2 : Real.exp |X| / 4 ≤ c ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hcosh_exp 2
    rw [div_pow, ← Real.exp_nat_mul, show (2 : ℕ) * (|X| / 2) = |X| by ring] at h1
    linarith
  have h1 : (1 + eps ^ 2) ^ ((3 : ℝ) / 2) * c /
      ((1 + eps ^ 2 * c ^ 2) * Real.sqrt (1 + eps ^ 2 * c ^ 2)) ≤
      (1 + eps ^ 2) ^ ((3 : ℝ) / 2) * c / (|eps| ^ 3 * c ^ 3) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
  have h2 : (1 + eps ^ 2) ^ ((3 : ℝ) / 2) * c / (|eps| ^ 3 * c ^ 3) =
      (1 + eps ^ 2) ^ ((3 : ℝ) / 2) / (|eps| ^ 3 * c ^ 2) := by
    field_simp [hc_pos.ne', abs_ne_zero.mpr heps]
  have h3 : (1 + eps ^ 2) ^ ((3 : ℝ) / 2) / (|eps| ^ 3 * c ^ 2) ≤
      (1 + eps ^ 2) ^ ((3 : ℝ) / 2) / (|eps| ^ 3 * (Real.exp |X| / 4)) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hc2 (by positivity))
  refine (h1.trans_eq h2 |>.trans h3).trans_eq ?_
  rw [Real.exp_neg]
  have heps_ne : |eps| ≠ 0 := abs_ne_zero.mpr heps
  have hexp_ne : Real.exp |X| ≠ 0 := Real.exp_ne_zero |X|
  field_simp [heps_ne, hexp_ne]

/-- Exponential tail bound `zeroMode lam v eps x ≤ C * exp (-m * |x|)` (`0 ≤ v`, `eps ≠ 0`). -/
theorem zeroMode_le_exp {lam v eps : ℝ} (hv : 0 ≤ v) (heps : eps ≠ 0) (x : ℝ) :
    zeroMode lam v eps x ≤
      4 * (1 + eps ^ 2) ^ ((3 : ℝ) / 2) / |eps| ^ 3 * Real.exp (-(vacuumMass lam v * |x|)) := by
  have hm := vacuumMass_nonneg lam hv
  rw [zeroMode_def, show -(vacuumMass lam v * |x|) = -|vacuumMass lam v * x| by
    rw [abs_mul, abs_of_nonneg hm]]
  exact dimlessZeroMode_le_exp heps (vacuumMass lam v * x)

private lemma integrable_exp_neg_abs {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : ℝ ↦ Real.exp (-c * |x|)) := by
  have hIoi : IntegrableOn (fun x : ℝ ↦ Real.exp (-c * x)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have hpos : IntegrableOn (fun x : ℝ ↦ Real.exp (-c * |x|)) (Ioi 0) :=
    hIoi.congr_fun (fun x hx ↦ by rw [abs_of_pos hx]) measurableSet_Ioi
  have hIio : IntegrableOn (fun x : ℝ ↦ Real.exp (-c * (-x))) (Iio 0) := by
    have := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding).mpr hIoi
    simpa only [neg_preimage, neg_Ioi, neg_zero, Function.comp_def] using this
  have hneg : IntegrableOn (fun x : ℝ ↦ Real.exp (-c * |x|)) (Iic 0) := by
    rw [integrableOn_Iic_iff_integrableOn_Iio]
    exact hIio.congr_fun (fun x hx ↦ by rw [abs_of_neg hx]) measurableSet_Iio
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hneg.union hpos

/-- Square-integrability `g₀² ∈ L¹(ℝ)` of the translational zero mode
(`0 < lam, v`, `eps ≠ 0`). -/
theorem integrable_zeroMode_sq {lam v eps : ℝ} (hlam : 0 < lam) (hv : 0 < v) (heps : eps ≠ 0) :
    Integrable (fun x ↦ zeroMode lam v eps x ^ 2) := by
  set m := vacuumMass lam v
  have hm : 0 < m := vacuumMass_pos hlam hv
  set C := 4 * (1 + eps ^ 2) ^ ((3 : ℝ) / 2) / |eps| ^ 3
  have hexp : Integrable (fun x : ℝ ↦ C ^ 2 * Real.exp (-(2 * m) * |x|)) :=
    (integrable_exp_neg_abs (by positivity : 0 < 2 * m)).const_mul (C ^ 2)
  refine hexp.mono' ((contDiff_zeroMode lam v eps).continuous.pow 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  have h0 : 0 ≤ zeroMode lam v eps x := (zeroMode_pos lam v eps x).le
  have hbd := zeroMode_le_exp (lam := lam) hv.le heps x
  have hsq : zeroMode lam v eps x ^ 2 ≤ (C * Real.exp (-(m * |x|))) ^ 2 :=
    pow_le_pow_left₀ h0 hbd 2
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  refine hsq.trans_eq ?_
  rw [mul_pow, ← Real.exp_nat_mul]
  congr 2; push_cast; ring

/-- `L²(ℝ)` membership `MemLp (zeroMode lam v eps) 2 volume` (`0 < lam, v`, `eps ≠ 0`). -/
theorem memLp_two_zeroMode {lam v eps : ℝ} (hlam : 0 < lam) (hv : 0 < v) (heps : eps ≠ 0) :
    MemLp (zeroMode lam v eps) 2 volume := by
  rw [memLp_two_iff_integrable_sq (contDiff_zeroMode lam v eps).continuous.aestronglyMeasurable]
  exact integrable_zeroMode_sq hlam hv heps

/-! ### 3. Exact Closed-Form Zero-Mode `L²` Norm Integral -/

/-- Squared `L²` norm `C₀² = ∫_{-∞}^{∞} g₀²(x) dx` of the origin-normalized zero mode. -/
noncomputable def zeroModeNormSq (lam v eps : ℝ) : ℝ := ∫ x : ℝ, zeroMode lam v eps x ^ 2

/-- Function-level unfolding of `zeroModeNormSq`. -/
theorem zeroModeNormSq_def (lam v eps : ℝ) :
    zeroModeNormSq lam v eps = ∫ x : ℝ, zeroMode lam v eps x ^ 2 := by rfl

private lemma artanh_neg_of_mem_Ioo {y : ℝ} (hy : y ∈ Ioo (-1) 1) :
    Real.artanh (-y) = -Real.artanh y := by
  have hy' : -y ∈ Ioo (-1) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  rw [Real.artanh_eq_half_log (Ioo_subset_Icc_self hy'),
    Real.artanh_eq_half_log (Ioo_subset_Icc_self hy)]
  have hdiv : (1 + -y) / (1 - -y) = ((1 + y) / (1 - y))⁻¹ := by
    rw [inv_div]; ring_nf
  rw [hdiv, Real.log_inv]; ring

private lemma hasDerivAt_artanh {y : ℝ} (hy : y ∈ Ioo (-1) 1) :
    HasDerivAt Real.artanh (1 / (1 - y ^ 2)) y := by
  have h1p : 0 < 1 + y := by linarith [hy.1]
  have h1m : 0 < 1 - y := by linarith [hy.2]
  have h1y2 : 1 - y ^ 2 ≠ 0 := by nlinarith [hy.1, hy.2]
  have hev : Real.artanh =ᶠ[𝓝 y] fun z ↦ 1 / 2 * Real.log ((1 + z) / (1 - z)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
    exact Real.artanh_eq_half_log (Ioo_subset_Icc_self hz)
  have hp : HasDerivAt (fun z : ℝ ↦ 1 + z) 1 y := (hasDerivAt_id y).const_add 1
  have hm : HasDerivAt (fun z : ℝ ↦ 1 - z) (-1) y := (hasDerivAt_id y).const_sub 1
  have hq : HasDerivAt (fun z : ℝ ↦ (1 + z) / (1 - z))
      ((1 * (1 - y) - (1 + y) * (-1)) / (1 - y) ^ 2) y := hp.fun_div hm h1m.ne'
  refine ((hq.log (div_pos h1p h1m).ne').const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
    hev |>.congr_deriv ?_
  field_simp [h1p.ne', h1m.ne', h1y2]; ring

private lemma hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  have hfun : Real.tanh = fun t ↦ Real.sinh t / Real.cosh t :=
    funext Real.tanh_eq_sinh_div_cosh
  nth_rw 1 [hfun]
  have hcosh := (Real.cosh_pos x).ne'
  refine ((Real.hasDerivAt_sinh x).fun_div (Real.hasDerivAt_cosh x) hcosh).congr_deriv ?_
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp [hcosh]

private lemma tendsto_tanh_atTop : Tendsto Real.tanh atTop (𝓝 1) := by
  have h2 : Tendsto (fun t : ℝ ↦ Real.exp (-2 * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp
      (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))).congr fun _ ↦ by dsimp; ring)
  have hlim : Tendsto (fun t : ℝ ↦ (1 - Real.exp (-2 * t)) / (1 + Real.exp (-2 * t)))
      atTop (𝓝 ((1 - 0) / (1 + 0))) :=
    (tendsto_const_nhds.sub h2).div (tendsto_const_nhds.add h2) (by norm_num)
  rw [sub_zero, add_zero, div_one] at hlim
  refine hlim.congr fun t ↦ ?_
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hexp : Real.exp t ≠ 0 := Real.exp_ne_zero t
  have hadd : Real.exp t + Real.exp (-t) ≠ 0 := by positivity
  have hexp2 : Real.exp (-2 * t) = Real.exp (-t) * Real.exp (-t) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp2, Real.exp_neg]
  field_simp [hexp, hadd]

private lemma tendsto_tanh_atBot : Tendsto Real.tanh atBot (𝓝 (-1)) := by
  have h := tendsto_tanh_atTop.neg.comp tendsto_neg_atBot_atTop
  exact h.congr fun t ↦ by simp [Real.tanh_neg]

private noncomputable def zeroModeNormPrim (eps u : ℝ) : ℝ :=
  let a := 1 + eps ^ 2;
  let s := Real.sqrt a;
  -(a ^ 2 * eps ^ 2 / 2) * u / (a - u ^ 2) ^ 2 +
    a * (eps ^ 2 + 4) / 4 * u / (a - u ^ 2) +
    s * (eps ^ 2 + 4) / 4 * Real.artanh (u / s)

private lemma hasDerivAt_zeroModeNormPrim {eps u : ℝ} (heps : eps ≠ 0)
    (hu : u ∈ Ioo (-1) 1) :
    HasDerivAt (zeroModeNormPrim eps)
      (2 * (1 + eps ^ 2) ^ 3 * (1 - u ^ 2) / ((1 + eps ^ 2 - u ^ 2) ^ 3)) u := by
  set a := 1 + eps ^ 2
  set s := Real.sqrt a
  have ha1 : 1 < a := by dsimp only [a]; linarith [sq_pos_of_ne_zero heps]
  have hs1 : 1 < s := by
    dsimp only [s]; exact Real.lt_sqrt_of_sq_lt (by linarith)
  have hu_sq : u ^ 2 < 1 := by nlinarith [hu.1, hu.2]
  have hau : 0 < a - u ^ 2 := by linarith
  have hus : u / s ∈ Ioo (-1) 1 := by
    have h1 : -1 * s < u := by linarith [hu.1]
    have h2 : u < 1 * s := by linarith [hu.2]
    exact ⟨(lt_div_iff₀ (zero_lt_one.trans hs1)).mpr h1,
      (div_lt_iff₀ (zero_lt_one.trans hs1)).mpr h2⟩
  have hd_au : HasDerivAt (fun w : ℝ ↦ a - w ^ 2) (-2 * u) u := by
    refine (((hasDerivAt_id' u).fun_pow 2).const_sub a).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
  have hd1 : HasDerivAt (fun w : ℝ ↦ -(a ^ 2 * eps ^ 2 / 2) * w / (a - w ^ 2) ^ 2)
      ((-(a ^ 2 * eps ^ 2 / 2) * (a - u ^ 2) ^ 2 -
        (-(a ^ 2 * eps ^ 2 / 2) * u) * (2 * (a - u ^ 2) * (-2 * u))) /
        ((a - u ^ 2) ^ 2) ^ 2) u := by
    have hd_au2 : HasDerivAt (fun w : ℝ ↦ (a - w ^ 2) ^ 2) (2 * (a - u ^ 2) * (-2 * u)) u := by
      refine (hd_au.fun_pow 2).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    refine (((hasDerivAt_id' u).const_mul (-(a ^ 2 * eps ^ 2 / 2))).fun_div hd_au2
      (pow_ne_zero 2 hau.ne')).congr_deriv ?_
    ring
  have hd2 : HasDerivAt (fun w : ℝ ↦ a * (eps ^ 2 + 4) / 4 * w / (a - w ^ 2))
      ((a * (eps ^ 2 + 4) / 4 * (a - u ^ 2) -
        a * (eps ^ 2 + 4) / 4 * u * (-2 * u)) / (a - u ^ 2) ^ 2) u :=
    (((hasDerivAt_id' u).const_mul (a * (eps ^ 2 + 4) / 4)).fun_div hd_au hau.ne').congr_deriv
      (by ring)
  have hd3 : HasDerivAt (fun w : ℝ ↦ s * (eps ^ 2 + 4) / 4 * Real.artanh (w / s))
      (s * (eps ^ 2 + 4) / 4 * (1 / (1 - (u / s) ^ 2) * (1 / s))) u := by
    have hdiv : HasDerivAt (fun w : ℝ ↦ w / s) (1 / s) u := by
      simpa using (hasDerivAt_id' u).div_const s
    exact ((hasDerivAt_artanh hus).comp u hdiv).const_mul (s * (eps ^ 2 + 4) / 4)
  refine ((hd1.fun_add hd2).fun_add hd3).congr_deriv ?_
  have hs_sq : s ^ 2 = a := Real.sq_sqrt (by positivity)
  have hs_ne : s ≠ 0 := (zero_lt_one.trans hs1).ne'
  have ha_ne : a ≠ 0 := (zero_lt_one.trans ha1).ne'
  have h1us : 1 - (u / s) ^ 2 = (a - u ^ 2) / a := by
    rw [div_pow, hs_sq]; field_simp
  rw [h1us, show 1 + eps ^ 2 - u ^ 2 = a - u ^ 2 from rfl]
  field_simp [hau.ne', hs_ne, ha_ne]
  dsimp only [a]; ring

private lemma continuousAt_zeroModeNormPrim {eps u : ℝ}
    (hus : u / Real.sqrt (1 + eps ^ 2) ∈ Ioo (-1) 1) (hden : 1 + eps ^ 2 - u ^ 2 ≠ 0) :
    ContinuousAt (zeroModeNormPrim eps) u := by
  set a := 1 + eps ^ 2
  set s := Real.sqrt a
  have hdiv : ContinuousAt (fun w : ℝ ↦ w / s) u := by fun_prop
  have hcont_art : ContinuousAt (fun w : ℝ ↦ Real.artanh (w / s)) u :=
    ContinuousAt.comp (g := Real.artanh) (f := fun w : ℝ ↦ w / s)
      (hasDerivAt_artanh hus).continuousAt hdiv
  have hfn : zeroModeNormPrim eps = fun w : ℝ ↦
      -(a ^ 2 * eps ^ 2 / 2) * w / (a - w ^ 2) ^ 2 +
        a * (eps ^ 2 + 4) / 4 * w / (a - w ^ 2) +
        s * (eps ^ 2 + 4) / 4 * Real.artanh (w / s) := rfl
  rw [hfn]
  exact (((continuousAt_const.mul continuousAt_id).div
    ((continuousAt_const.sub (continuousAt_id.pow 2)).pow 2) (pow_ne_zero 2 hden)).add
    ((continuousAt_const.mul continuousAt_id).div
      (continuousAt_const.sub (continuousAt_id.pow 2)) hden)).add
    (continuousAt_const.mul hcont_art)

/-- Closed-form zero-mode normalization integral
`C₀² = (1 / 2m) [ (1+ε²)(2-ε²)/ε² + √(1+ε²)(ε²+4) artanh(1/√(1+ε²)) ]`
(`0 < lam, v`, `eps ≠ 0`). -/
theorem zeroModeNormSq_eq {lam v eps : ℝ} (hlam : 0 < lam) (hv : 0 < v) (heps : eps ≠ 0) :
    zeroModeNormSq lam v eps = 1 / (2 * vacuumMass lam v) *
      ((1 + eps ^ 2) * (2 - eps ^ 2) / eps ^ 2 +
        Real.sqrt (1 + eps ^ 2) * (eps ^ 2 + 4) * Real.artanh (1 / Real.sqrt (1 + eps ^ 2))) := by
  set m := vacuumMass lam v
  have hm : 0 < m := vacuumMass_pos hlam hv
  set a := 1 + eps ^ 2
  set s := Real.sqrt a
  have ha1 : 1 < a := by dsimp only [a]; linarith [sq_pos_of_ne_zero heps]
  have hs1 : 1 < s := by dsimp only [s]; exact Real.lt_sqrt_of_sq_lt (by linarith)
  let F : ℝ → ℝ := fun x ↦ 1 / m * zeroModeNormPrim eps (Real.tanh (m * x / 2))
  have hF_deriv : ∀ x : ℝ, HasDerivAt F (zeroMode lam v eps x ^ 2) x := fun x ↦ by
    set X := m * x / 2
    set u := Real.tanh X
    have hu : u ∈ Ioo (-1) 1 := ⟨Real.neg_one_lt_tanh X, Real.tanh_lt_one X⟩
    have hu_deriv : HasDerivAt (fun y ↦ Real.tanh (m * y / 2)) ((1 - u ^ 2) * (m / 2)) x := by
      have hlin : HasDerivAt (fun y : ℝ ↦ m * y / 2) (m / 2) x := by
        simpa using ((hasDerivAt_id x).const_mul m).div_const 2
      change HasDerivAt (Real.tanh ∘ fun y : ℝ ↦ m * y / 2) _ x
      exact (hasDerivAt_tanh X).comp x hlin
    have hcomp := (hasDerivAt_zeroModeNormPrim heps hu).comp x hu_deriv
    refine (hcomp.const_mul (1 / m)).congr_deriv ?_
    have hc_pos : 0 < Real.cosh X := Real.cosh_pos X
    have h1u : 1 - u ^ 2 = (Real.cosh X ^ 2)⁻¹ := by
      dsimp only [u]; rw [Real.tanh_eq_sinh_div_cosh, div_pow]
      field_simp [hc_pos.ne']; exact Real.cosh_sq_sub_sinh_sq X
    have hsub_u : 1 + eps ^ 2 - u ^ 2 = (1 + eps ^ 2 * Real.cosh X ^ 2) / Real.cosh X ^ 2 := by
      rw [show u ^ 2 = 1 - (Real.cosh X ^ 2)⁻¹ by linarith [h1u]]
      field_simp [hc_pos.ne']; ring
    have haD : 1 + eps ^ 2 * Real.cosh X ^ 2 ≠ 0 := by positivity
    rw [zeroMode_apply, div_pow, mul_pow,
      show ((1 + eps ^ 2) ^ ((3 : ℝ) / 2)) ^ 2 = a ^ 3 by
        rw [rpow_three_halves (by positivity), mul_pow, Real.sq_sqrt (by positivity)]; ring,
      show ((1 + eps ^ 2 * Real.cosh X ^ 2) ^ ((3 : ℝ) / 2)) ^ 2 =
        (1 + eps ^ 2 * Real.cosh X ^ 2) ^ 3 by
        rw [rpow_three_halves (by positivity), mul_pow, Real.sq_sqrt (by positivity)]; ring,
      show vacuumMass lam v * x / 2 = X from rfl, h1u, hsub_u]
    dsimp only [a]
    field_simp [hm.ne', hc_pos.ne', haD]
  have hs_pos : 0 < s := zero_lt_one.trans hs1
  have h1s : 1 / s ∈ Ioo (-1) 1 :=
    ⟨by linarith [div_pos zero_lt_one hs_pos], (div_lt_one hs_pos).mpr hs1⟩
  have hn1s : (-1) / s ∈ Ioo (-1) 1 := ⟨by rw [neg_div, neg_lt_neg_iff]; exact h1s.2,
    by rw [neg_div]; linarith [div_pos zero_lt_one hs_pos]⟩
  have h1_ne : 1 + eps ^ 2 - (1 : ℝ) ^ 2 ≠ 0 := by
    rw [one_pow]; linarith [sq_pos_of_ne_zero heps]
  have hn1_ne : 1 + eps ^ 2 - (-1 : ℝ) ^ 2 ≠ 0 := by
    rw [neg_sq, one_pow]; linarith [sq_pos_of_ne_zero heps]
  have hG_cont_top : ContinuousAt (zeroModeNormPrim eps) 1 :=
    continuousAt_zeroModeNormPrim h1s h1_ne
  have hG_cont_bot : ContinuousAt (zeroModeNormPrim eps) (-1) :=
    continuousAt_zeroModeNormPrim hn1s hn1_ne
  have hF_top : Tendsto F atTop (𝓝 (1 / m * zeroModeNormPrim eps 1)) :=
    (hG_cont_top.tendsto.comp (tendsto_tanh_atTop.comp
      ((tendsto_id.const_mul_atTop (half_pos hm)).congr fun _ ↦ by dsimp; ring))).const_mul
        (1 / m)
  have hF_bot : Tendsto F atBot (𝓝 (1 / m * zeroModeNormPrim eps (-1))) :=
    (hG_cont_bot.tendsto.comp (tendsto_tanh_atBot.comp
      ((tendsto_id.const_mul_atBot (half_pos hm)).congr fun _ ↦ by dsimp; ring))).const_mul
        (1 / m)
  have hint := integral_of_hasDerivAt_of_tendsto hF_deriv
    (integrable_zeroMode_sq hlam hv heps) hF_bot hF_top
  rw [zeroModeNormSq_def, hint]
  have hG_neg : zeroModeNormPrim eps (-1) = -zeroModeNormPrim eps 1 := by
    dsimp only [zeroModeNormPrim]
    rw [neg_sq, neg_div, artanh_neg_of_mem_Ioo h1s]
    ring
  rw [hG_neg]
  dsimp only [zeroModeNormPrim]
  rw [one_pow, show 1 + eps ^ 2 - (1 : ℝ) = eps ^ 2 by ring]
  dsimp only [a, s]
  field_simp [hm.ne', heps]; ring

/-- Strict positivity `0 < zeroModeNormSq lam v eps` (`0 < lam, v`, `eps ≠ 0`). -/
theorem zeroModeNormSq_pos {lam v eps : ℝ} (hlam : 0 < lam) (hv : 0 < v) (heps : eps ≠ 0) :
    0 < zeroModeNormSq lam v eps := by
  rw [zeroModeNormSq_def]
  have hint := integrable_zeroMode_sq hlam hv heps
  have h0 : (0 : ℝ) < ∫ x in (-1 : ℝ)..1, zeroMode lam v eps x ^ 2 :=
    intervalIntegral.integral_pos (by norm_num)
      ((contDiff_zeroMode lam v eps).continuous.pow 2).continuousOn
      (fun _ _ ↦ sq_nonneg _) ⟨0, by norm_num, by rw [zeroMode_zero]; norm_num⟩
  have hle :
      ∫ x in (-1 : ℝ)..1, zeroMode lam v eps x ^ 2 ≤ ∫ x : ℝ, zeroMode lam v eps x ^ 2 := by
    have huniv : ∫ x : ℝ, zeroMode lam v eps x ^ 2 = ∫ x in univ, zeroMode lam v eps x ^ 2 :=
      setIntegral_univ.symm
    rw [intervalIntegral.integral_of_le (by norm_num), huniv]
    exact setIntegral_mono_set hint.integrableOn (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Filter.Eventually.of_forall fun _ _ ↦ mem_univ _)
  linarith

/-! ### 4. SUSY Factorization, Picone Positivity, and Linear Stability -/

/-- Lowering supersymmetric operator `A g(x) = g'(x) - (g₀'(x) / g₀(x)) g(x)`. -/
noncomputable def susyA (lam v eps : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv g x - (deriv (zeroMode lam v eps) x / zeroMode lam v eps x) * g x

/-- Function-level unfolding of `susyA`. -/
theorem susyA_def (lam v eps : ℝ) (g : ℝ → ℝ) : susyA lam v eps g =
    fun x ↦ deriv g x - (deriv (zeroMode lam v eps) x / zeroMode lam v eps x) * g x := by rfl

/-- Pointwise evaluation of `susyA`. -/
theorem susyA_apply (lam v eps : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    susyA lam v eps g x =
      deriv g x - (deriv (zeroMode lam v eps) x / zeroMode lam v eps x) * g x := by rfl

/-- Formal adjoint raising operator `A† h(x) = -h'(x) - (g₀'(x) / g₀(x)) h(x)`. -/
noncomputable def susyAdag (lam v eps : ℝ) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  -deriv h x - (deriv (zeroMode lam v eps) x / zeroMode lam v eps x) * h x

/-- Function-level unfolding of `susyAdag`. -/
theorem susyAdag_def (lam v eps : ℝ) (h : ℝ → ℝ) : susyAdag lam v eps h =
    fun x ↦ -deriv h x - (deriv (zeroMode lam v eps) x / zeroMode lam v eps x) * h x := by rfl

/-- Pointwise evaluation of `susyAdag`. -/
theorem susyAdag_apply (lam v eps : ℝ) (h : ℝ → ℝ) (x : ℝ) : susyAdag lam v eps h x =
    -deriv h x - (deriv (zeroMode lam v eps) x / zeroMode lam v eps x) * h x := by rfl

/-- Identification of `susyA` with the single-step Darboux transform `ODE.darbouxTransform g₀`. -/
theorem susyA_eq_darbouxTransform (lam v eps : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    susyA lam v eps g x = ODE.darbouxTransform (zeroMode lam v eps) g x :=
  (ODE.darbouxTransform_eq_sub (zeroMode_ne_zero lam v eps x)).symm

/-- The translational zero mode is annihilated by `susyA`: `A g₀ = 0`. -/
theorem susyA_zeroMode (lam v eps x : ℝ) :
    susyA lam v eps (zeroMode lam v eps) x = 0 := by
  rw [susyA_apply, div_mul_cancel₀ _ (zeroMode_ne_zero lam v eps x), sub_self]

private lemma hasDerivAt_susyA {lam v : ℝ} (hlam : 0 ≤ lam) (hv : v ≠ 0) (eps x : ℝ)
    {g : ℝ → ℝ} (hg : ContDiffAt ℝ 2 g x) :
    HasDerivAt (susyA lam v eps g)
      (deriv (deriv g) x -
        ((iteratedDeriv 2 (shiftedPotential lam v eps) (shiftedKink lam v eps x) -
          (deriv (zeroMode lam v eps) x / zeroMode lam v eps x) ^ 2) * g x +
          deriv (zeroMode lam v eps) x / zeroMode lam v eps x * deriv g x)) x := by
  set g₀ := zeroMode lam v eps
  have hg₀_cd : ContDiffAt ℝ 2 g₀ x := ((contDiff_zeroMode lam v eps).of_le (by simp)).contDiffAt
  have hg₀_ne : g₀ x ≠ 0 := zeroMode_ne_zero lam v eps x
  have hg1 : HasDerivAt g (deriv g x) x := (hg.differentiableAt (by norm_num)).hasDerivAt
  have hg2 : HasDerivAt (deriv g) (deriv (deriv g) x) x :=
    ((hg.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have hg₀1 : HasDerivAt g₀ (deriv g₀ x) x := (hg₀_cd.differentiableAt (by norm_num)).hasDerivAt
  have hg₀2 : HasDerivAt (deriv g₀) (deriv (deriv g₀) x) x :=
    ((hg₀_cd.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have heom := fluctOp_zeroMode_eq_zero hlam hv eps x
  rw [fluctOp_apply] at heom
  have hd2 : deriv (deriv g₀) x =
      iteratedDeriv 2 (shiftedPotential lam v eps) (shiftedKink lam v eps x) * g₀ x := by
    linarith
  have hL : HasDerivAt (fun t ↦ deriv g₀ t / g₀ t)
      (iteratedDeriv 2 (shiftedPotential lam v eps) (shiftedKink lam v eps x) -
        (deriv g₀ x / g₀ x) ^ 2) x := by
    refine (hg₀2.fun_div hg₀1 hg₀_ne).congr_deriv ?_
    rw [hd2]; field_simp [hg₀_ne]
  have hfun : susyA lam v eps g = fun t ↦ deriv g t - (deriv g₀ t / g₀ t) * g t := by
    ext t; exact susyA_apply lam v eps g t
  rw [hfun]
  exact hg2.fun_sub (hL.fun_mul hg1)

/-- Exact supersymmetric factorization `(A† (A g))(x) = 𝓚̂_ε g(x)` for `C^2` functions at `x`
(`0 ≤ lam`, `v ≠ 0`). -/
theorem susyAdag_comp_susyA_eq_fluctOp {lam v : ℝ} (hlam : 0 ≤ lam) (hv : v ≠ 0) (eps x : ℝ)
    {g : ℝ → ℝ} (hg : ContDiffAt ℝ 2 g x) :
    susyAdag lam v eps (susyA lam v eps g) x = fluctOp lam v eps g x := by
  rw [susyAdag_apply, (hasDerivAt_susyA hlam hv eps x hg).deriv, susyA_apply, fluctOp_apply]
  ring

/-- Exact identity `g(x) (A g)(x) = ODE.piconeQuotient g g' g₀ g₀' x`. -/
theorem mul_susyA_eq_piconeQuotient (lam v eps : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    g x * susyA lam v eps g x =
      ODE.piconeQuotient g (deriv g) (zeroMode lam v eps) (deriv (zeroMode lam v eps)) x := by
  rw [susyA_apply, ODE.piconeQuotient_apply]; ring

/-- Pointwise SUSY / Picone identity:
`g(x) 𝓚̂_ε g(x) = (A g(x))² - (g · A g)'(x)` (`0 ≤ lam`, `v ≠ 0`). -/
theorem mul_fluctOp_eq_susyA_sq_sub_deriv {lam v : ℝ} (hlam : 0 ≤ lam) (hv : v ≠ 0) (eps x : ℝ)
    {g : ℝ → ℝ} (hg : ContDiffAt ℝ 2 g x) :
    g x * fluctOp lam v eps g x =
      susyA lam v eps g x ^ 2 - deriv (fun t ↦ g t * susyA lam v eps g t) x := by
  have hg1 : HasDerivAt g (deriv g x) x := (hg.differentiableAt (by norm_num)).hasDerivAt
  have hprod := (hg1.fun_mul (hasDerivAt_susyA hlam hv eps x hg)).deriv
  rw [hprod, susyA_apply, fluctOp_apply]
  ring

/-- Energy-shifted pointwise SUSY / Picone identity:
`g(x) (𝓚̂_ε g(x) - E g(x)) = (A g(x))² - E g(x)² - (g · A g)'(x)` (`0 ≤ lam`, `v ≠ 0`). -/
theorem mul_fluctOp_sub_eq {lam v : ℝ} (hlam : 0 ≤ lam) (hv : v ≠ 0) (eps E x : ℝ)
    {g : ℝ → ℝ} (hg : ContDiffAt ℝ 2 g x) :
    g x * (fluctOp lam v eps g x - E * g x) =
      susyA lam v eps g x ^ 2 - E * g x ^ 2 - deriv (fun t ↦ g t * susyA lam v eps g t) x := by
  have h := mul_fluctOp_eq_susyA_sq_sub_deriv hlam hv eps x hg
  linarith

/-- Bridge from `fluctOp lam v eps g = E * g` to `ODE.IsSturmLiouvilleSolOn`. -/
theorem isSturmLiouvilleSolOn_fluctOp (lam v eps E : ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    {S : Set ℝ} (hsol : ∀ t ∈ S, fluctOp lam v eps g t = E * g t) :
    ODE.IsSturmLiouvilleSolOn (fun _ ↦ 1)
      (fun t ↦ E - iteratedDeriv 2 (shiftedPotential lam v eps) (shiftedKink lam v eps t))
      g (deriv g) S := by
  rw [ODE.isSturmLiouvilleSolOn_iff]
  intro t ht
  refine ⟨zero_lt_one, ?_, ?_⟩
  · simpa only [div_one] using ((hg.differentiable (by norm_num)) t).hasDerivAt.hasDerivWithinAt
  · have hd2 := (hg.differentiable_deriv_two t).hasDerivAt.hasDerivWithinAt (s := S)
    have hfl := hsol t ht
    rw [fluctOp_apply] at hfl
    exact hd2.congr_deriv (by linarith)

/-- The canonical zero mode solves `ODE.IsSturmLiouvilleSolOn` at energy `E = 0` (`0 ≤ lam`,
`v ≠ 0`). -/
theorem isSturmLiouvilleSolOn_zeroMode {lam v : ℝ} (hlam : 0 ≤ lam) (hv : v ≠ 0) (eps : ℝ)
    (S : Set ℝ) : ODE.IsSturmLiouvilleSolOn (fun _ ↦ 1)
      (fun t ↦ -iteratedDeriv 2 (shiftedPotential lam v eps) (shiftedKink lam v eps t))
      (zeroMode lam v eps) (deriv (zeroMode lam v eps)) S := by
  simpa using isSturmLiouvilleSolOn_fluctOp lam v eps 0
    ((contDiff_zeroMode lam v eps).of_le (by simp))
    fun t _ ↦ by rw [fluctOp_zeroMode_eq_zero hlam hv eps t, zero_mul]

/-- Sturm–Picone comparison against the nodeless zero mode: no `C^2` solution of `𝓚̂_ε g = E g`
with `E ≤ 0` can satisfy nontrivial Dirichlet boundary conditions `g a = 0`, `g b = 0` on any
compact interval `[a, b]` (`a < b`). -/
theorem eq_zero_on_Icc_of_fluctOp_le_zero {lam v : ℝ} (hlam : 0 ≤ lam) (hv : v ≠ 0) (eps : ℝ)
    {a b E : ℝ} (hab : a < b) (hE : E ≤ 0) {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (hsol : ∀ t ∈ Icc a b, fluctOp lam v eps g t = E * g t) (ha : g a = 0) (hb : g b = 0) :
    ∀ t ∈ Icc a b, g t = 0 := by
  by_contra hne
  push Not at hne
  have hW_cont : Continuous (fun t ↦
      iteratedDeriv 2 (shiftedPotential lam v eps) (shiftedKink lam v eps t)) :=
    ((contDiff_shiftedPotential lam v eps).continuous_iteratedDeriv 2 (by simp)).comp
      (contDiff_shiftedKink lam v eps).continuous
  have hcmp := ODE.exists_mem_Ioo_eq_zero_of_ne_zero_endpoint hab
    continuousOn_const (continuous_const.sub hW_cont).continuousOn
    continuousOn_const hW_cont.neg.continuousOn
    (fun _ _ ↦ le_rfl) (fun t _ ↦ by change E - _ ≤ -_; linarith)
    (isSturmLiouvilleSolOn_fluctOp lam v eps E hg hsol)
    (isSturmLiouvilleSolOn_zeroMode hlam hv eps (Icc a b))
    ha hb hne (Or.inl (zeroMode_ne_zero lam v eps a))
  obtain ⟨t, _, ht0⟩ := hcmp
  exact zeroMode_ne_zero lam v eps t ht0

/-- Global Dirichlet nonexistence for `E ≤ 0`: any global `C^2` solution of `𝓚̂_ε g = E g`
(`E ≤ 0`) vanishing at two distinct points `a < b` is identically zero on `ℝ`. -/
theorem eq_zero_of_dirichlet_fluctOp_le_zero {lam v : ℝ} (hlam : 0 ≤ lam) (hv : v ≠ 0)
    (eps : ℝ) {a b E : ℝ} (hab : a < b) (hE : E ≤ 0) {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (hsol : ∀ t, fluctOp lam v eps g t = E * g t) (ha : g a = 0) (hb : g b = 0) :
    ∀ x : ℝ, g x = 0 := by
  have hIcc := eq_zero_on_Icc_of_fluctOp_le_zero hlam hv eps hab hE hg
    (fun t _ ↦ hsol t) ha hb
  have ha0 : g a = 0 := hIcc a (left_mem_Icc.mpr hab.le)
  have hda0 : deriv g a = 0 := by
    have hev : g =ᶠ[𝓝[Icc a b] a] 0 :=
      eventually_nhdsWithin_of_forall fun t ht ↦ hIcc t ht
    have h0 := (hasDerivWithinAt_const a (Icc a b) (0 : ℝ)).congr_of_eventuallyEq hev ha0
    exact (uniqueDiffOn_Icc hab a (left_mem_Icc.mpr hab.le)).eq_deriv _
      (((hg.differentiable (by norm_num)) a).hasDerivAt.hasDerivWithinAt) h0
  intro x
  set A := min a x
  set B := max b x
  have hW_cont : Continuous (fun t ↦
      E - iteratedDeriv 2 (shiftedPotential lam v eps) (shiftedKink lam v eps t)) :=
    continuous_const.sub (((contDiff_shiftedPotential lam v eps).continuous_iteratedDeriv 2
      (by simp)).comp (contDiff_shiftedKink lam v eps).continuous)
  have haAB : a ∈ Icc A B := ⟨min_le_left _ _, hab.le.trans (le_max_left _ _)⟩
  have hxAB : x ∈ Icc A B := ⟨min_le_right _ _, le_max_right _ _⟩
  exact (ODE.eq_zero_on_Icc_of_isSturmLiouvilleSolOn continuousOn_const hW_cont.continuousOn
    (isSturmLiouvilleSolOn_fluctOp lam v eps E hg fun t _ ↦ hsol t) haAB ha0 hda0 x hxAB).1

/-- Integrability `U_ε ∈ L¹([0, ∞))` of the dimensional fluctuation well
(`0 < lam, v`, `eps ≠ 0`). -/
theorem integrableOn_Ici_dimLocalizedWell {lam v eps : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    (heps : eps ≠ 0) : IntegrableOn (dimLocalizedWell lam v eps) (Ici 0) := by
  set m := vacuumMass lam v
  have hm : 0 < m := vacuumMass_pos hlam hv
  have hu_abs : localizedWell eps = localizedWell |eps| := by
    ext X
    simp only [localizedWell_def, dimlessKink_sq, sq_abs]
  set C := m ^ 2 * (6 * (3 + |eps| ^ 2) / |eps| ^ 2)
  have hexp : IntegrableOn (fun x : ℝ ↦ C * Real.exp (-m * x)) (Ici 0) :=
    ((integrableOn_exp_mul_Ioi (by linarith : -m < 0) 0).congr_set_ae
      Ioi_ae_eq_Ici.symm).const_mul C
  refine hexp.mono' ((contDiff_dimLocalizedWell lam v eps).continuous.aestronglyMeasurable
    |>.mono_measure Measure.restrict_le_self) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with x (hx : 0 ≤ x)
  rw [dimLocalizedWell_def, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (sq_nonneg _) (localizedWell_nonneg _ _)), hu_abs]
  have hle := localizedWell_le_exp (abs_pos.mpr heps) (m * x)
  rw [abs_of_nonneg (mul_nonneg hm.le hx), show -(m * x) = -m * x by ring] at hle
  exact (mul_le_mul_of_nonneg_left hle (sq_nonneg m)).trans_eq (by dsimp only [C]; ring)

/-- Vanishing of the growing Jost coefficient for the zero mode at `κ₀ = m` (`0 < lam, v`,
`eps ≠ 0`). -/
theorem jostGrowCoeff_zeroMode_eq_zero {lam v eps : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    (heps : eps ≠ 0) : ODE.jostGrowCoeff (vacuumMass lam v) (zeroMode lam v eps) = 0 := by
  set m := vacuumMass lam v
  have hm : 0 < m := vacuumMass_pos hlam hv
  have hq_cont : Continuous (dimLocalizedWell lam v eps) :=
    (contDiff_dimLocalizedWell lam v eps).continuous
  have hq_int := integrableOn_Ici_dimLocalizedWell hlam hv heps
  have hg_cd : ContDiff ℝ 2 (zeroMode lam v eps) :=
    (contDiff_zeroMode lam v eps).of_le (by simp)
  have hode : ∀ x, deriv (deriv (zeroMode lam v eps)) x =
      (m ^ 2 - dimLocalizedWell lam v eps x) * zeroMode lam v eps x := fun x ↦ by
    have h := fluctOp_zeroMode_eq_zero hlam.le hv.ne' eps x
    rw [fluctOp_apply, iteratedDeriv_two_shiftedPotential_shiftedKink hlam.le hv.ne'] at h
    linarith
  exact (ODE.memLp_two_iff_jostGrowCoeff_eq_zero hm hq_cont hq_int hg_cd hode).mp
    ((memLp_two_zeroMode hlam hv heps).mono_measure Measure.restrict_le_self)

private lemma decay_right_of_fluctOp_memLp {lam v eps E : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    (heps : eps ≠ 0) (hE : E < vacuumMass lam v ^ 2) {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (hmem : MemLp g 2 (volume.restrict (Ici 0)))
    (hsol : ∀ x, fluctOp lam v eps g x = E * g x) :
    Tendsto g atTop (𝓝 0) ∧ Tendsto (deriv g) atTop (𝓝 0) := by
  set m := vacuumMass lam v
  set κ := Real.sqrt (m ^ 2 - E)
  have hκ : 0 < κ := Real.sqrt_pos.mpr (sub_pos.mpr hE)
  have hq_cont : Continuous (dimLocalizedWell lam v eps) :=
    (contDiff_dimLocalizedWell lam v eps).continuous
  have hq_int := integrableOn_Ici_dimLocalizedWell hlam hv heps
  have hode : ∀ x, deriv (deriv g) x = (κ ^ 2 - dimLocalizedWell lam v eps x) * g x := fun x ↦ by
    have h := hsol x
    rw [fluctOp_apply, iteratedDeriv_two_shiftedPotential_shiftedKink hlam.le hv.ne'] at h
    rw [Real.sq_sqrt (sub_pos.mpr hE).le]
    linarith
  have hjc := (ODE.memLp_two_iff_jostGrowCoeff_eq_zero hκ hq_cont hq_int hg hode).mp hmem
  obtain ⟨⟨A, B⟩, hcomb, _⟩ := ODE.existsUnique_jost_comb hκ hq_cont hq_int hg hode
  dsimp only at hcomb
  have hW := ODE.jostGrowCoeff_eq_wronskian hκ hq_cont hq_int hg hode 0
  rw [hjc] at hW
  have hcp := ODE.contDiff_jostGrow hκ hq_cont hq_int
  have hcm := ODE.contDiff_jostDecay hκ hq_cont hq_int
  have hg'0 : deriv g 0 =
      A * deriv (ODE.jostGrow κ (dimLocalizedWell lam v eps)) 0 +
      B * deriv (ODE.jostDecay κ (dimLocalizedWell lam v eps)) 0 := by
    rw [funext hcomb]
    exact (((hcp.differentiable (by norm_num) 0).hasDerivAt.const_mul A).add
      ((hcm.differentiable (by norm_num) 0).hasDerivAt.const_mul B)).deriv
  have hWr0 := ODE.wronskian_jostGrow_jostDecay hκ hq_cont hq_int 0
  rw [TauCeti.scalarWronskian_apply] at hW hWr0
  rw [hcomb 0, hg'0] at hW
  have hA0 : A = 0 := by
    have hnum : -(A * ODE.jostGrow κ (dimLocalizedWell lam v eps) 0 *
        deriv (ODE.jostDecay κ (dimLocalizedWell lam v eps)) 0 -
        A * deriv (ODE.jostGrow κ (dimLocalizedWell lam v eps)) 0 *
          ODE.jostDecay κ (dimLocalizedWell lam v eps) 0) / (2 * κ) = A := by
      have h1 : A * ODE.jostGrow κ (dimLocalizedWell lam v eps) 0 *
          deriv (ODE.jostDecay κ (dimLocalizedWell lam v eps)) 0 -
          A * deriv (ODE.jostGrow κ (dimLocalizedWell lam v eps)) 0 *
            ODE.jostDecay κ (dimLocalizedWell lam v eps) 0 = A * (-2 * κ) := by
        linear_combination A * hWr0
      rw [h1]; field_simp [hκ.ne']
    linarith [show -(
        (A * ODE.jostGrow κ (dimLocalizedWell lam v eps) 0 +
          B * ODE.jostDecay κ (dimLocalizedWell lam v eps) 0) *
          deriv (ODE.jostDecay κ (dimLocalizedWell lam v eps)) 0 -
        (A * deriv (ODE.jostGrow κ (dimLocalizedWell lam v eps)) 0 +
          B * deriv (ODE.jostDecay κ (dimLocalizedWell lam v eps)) 0) *
          ODE.jostDecay κ (dimLocalizedWell lam v eps) 0) / (2 * κ) =
        -(A * ODE.jostGrow κ (dimLocalizedWell lam v eps) 0 *
          deriv (ODE.jostDecay κ (dimLocalizedWell lam v eps)) 0 -
          A * deriv (ODE.jostGrow κ (dimLocalizedWell lam v eps)) 0 *
            ODE.jostDecay κ (dimLocalizedWell lam v eps) 0) / (2 * κ) by ring]
  have hg_eq : g = fun x ↦ B * ODE.jostDecay κ (dimLocalizedWell lam v eps) x := by
    ext x; rw [hcomb x, hA0, zero_mul, zero_add]
  have hexp_lim : Tendsto (fun x : ℝ ↦ Real.exp (-κ * x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp
      (tendsto_id.const_mul_atTop hκ)).congr fun _ ↦ by dsimp; ring)
  have hf_lim : Tendsto (ODE.jostDecay κ (dimLocalizedWell lam v eps)) atTop (𝓝 0) := by
    have h := (hexp_lim.mul (ODE.tendsto_exp_mul_jostDecay hκ hq_cont hq_int))
    rw [zero_mul] at h
    refine h.congr fun x ↦ by
      rw [← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]
  have hf'_lim : Tendsto (deriv (ODE.jostDecay κ (dimLocalizedWell lam v eps))) atTop (𝓝 0) := by
    have h := (hexp_lim.mul (ODE.tendsto_exp_mul_deriv_jostDecay hκ hq_cont hq_int))
    rw [zero_mul] at h
    refine h.congr fun x ↦ by
      rw [← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]
  refine ⟨?_, ?_⟩
  · rw [hg_eq]; simpa only [mul_zero] using hf_lim.const_mul B
  · have hg' : deriv g = fun x ↦ B * deriv (ODE.jostDecay κ (dimLocalizedWell lam v eps)) x := by
      rw [hg_eq]; ext x; exact deriv_const_mul_field B
    rw [hg']; simpa only [mul_zero] using hf'_lim.const_mul B

private lemma tendsto_mul_susyA_atTop_and_neg {lam v eps E : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    (heps : eps ≠ 0) (hE : E < vacuumMass lam v ^ 2) {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (hmem : MemLp g 2 volume) (hsol : ∀ x, fluctOp lam v eps g x = E * g x) :
    Tendsto (fun L ↦ g L * susyA lam v eps g L) atTop (𝓝 0) ∧
      Tendsto (fun L ↦ g (-L) * susyA lam v eps g (-L)) atTop (𝓝 0) := by
  have hR := decay_right_of_fluctOp_memLp hlam hv heps hE hg
    (hmem.mono_measure Measure.restrict_le_self) hsol
  let gr : ℝ → ℝ := fun x ↦ g (-x)
  have hgr_cd : ContDiff ℝ 2 gr := hg.comp contDiff_neg
  have hgr_int_sq : IntegrableOn (fun x ↦ gr x ^ 2) (Ici 0) := by
    have hg_int : Integrable (fun x ↦ g x ^ 2) :=
      (memLp_two_iff_integrable_sq hg.continuous.aestronglyMeasurable).mp hmem
    have hIic : IntegrableOn (fun x ↦ g x ^ 2) (Iic 0) := hg_int.integrableOn
    have hneg := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding).mpr hIic
    simpa only [neg_preimage, neg_Iic, neg_zero, Function.comp_def, gr] using hneg
  have hgr_mem : MemLp gr 2 (volume.restrict (Ici 0)) := by
    rw [memLp_two_iff_integrable_sq
      (hgr_cd.continuous.aestronglyMeasurable.mono_measure Measure.restrict_le_self)]
    exact hgr_int_sq
  have hgr_sol : ∀ x, fluctOp lam v eps gr x = E * gr x := fun x ↦ by
    have hd1 : deriv gr = fun y ↦ -deriv g (-y) := by
      ext y; simpa using deriv_comp_neg g y
    have hd2 : deriv (deriv gr) x = deriv (deriv g) (-x) := by
      have hcomp : HasDerivAt (fun y ↦ -deriv g (-y)) (-(deriv (deriv g) (-x) * (-1))) x :=
        ((hg.differentiable_deriv_two (-x)).hasDerivAt.comp x (hasDerivAt_neg x)).fun_neg
      rw [hd1, hcomp.deriv]; ring
    have h := hsol (-x)
    rw [fluctOp_apply, iteratedDeriv_two_shiftedPotential_shiftedKink hlam.le hv.ne',
      dimLocalizedWell_neg] at h
    rw [fluctOp_apply, iteratedDeriv_two_shiftedPotential_shiftedKink hlam.le hv.ne', hd2]
    exact h
  have hL := decay_right_of_fluctOp_memLp hlam hv heps hE hgr_cd hgr_mem hgr_sol
  have h_prod_tendsto : ∀ {u u' : ℝ → ℝ}, Tendsto u atTop (𝓝 0) → Tendsto u' atTop (𝓝 0) →
      Tendsto (fun t ↦ deriv (zeroMode lam v eps) t / zeroMode lam v eps t * u t) atTop
        (𝓝 0) := by
    intro u _ hu _
    have hlim : Tendsto (fun t ↦ |vacuumMass lam v| * |u t|) atTop (𝓝 0) := by
      simpa only [abs_zero, mul_zero] using hu.abs.const_mul |vacuumMass lam v|
    refine squeeze_zero_norm (fun t ↦ ?_) hlim
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (zeroMode_logDeriv_bounded lam v eps t) (abs_nonneg _)
  have hA_top : Tendsto (susyA lam v eps g) atTop (𝓝 0) := by
    have hsub := hR.2.sub (h_prod_tendsto hR.1 hR.2)
    rw [sub_zero] at hsub
    exact hsub.congr fun t ↦ (susyA_apply lam v eps g t).symm
  have hA_bot : Tendsto (fun L ↦ susyA lam v eps g (-L)) atTop (𝓝 0) := by
    have hg'_neg : Tendsto (fun L ↦ -deriv g (-L)) atTop (𝓝 0) := by
      refine hL.2.congr fun L ↦ ?_
      dsimp only [gr]; simpa using deriv_comp_neg g L
    have hg'_bot : Tendsto (fun L ↦ deriv g (-L)) atTop (𝓝 0) := by
      simpa only [neg_zero] using hg'_neg.neg.congr fun L ↦ neg_neg _
    have hlog_bot : Tendsto (fun L ↦
        deriv (zeroMode lam v eps) (-L) / zeroMode lam v eps (-L) * g (-L)) atTop (𝓝 0) := by
      have hL1 : Tendsto (fun L ↦ g (-L)) atTop (𝓝 0) := hL.1
      have hlim : Tendsto (fun L ↦ |vacuumMass lam v| * |g (-L)|) atTop (𝓝 0) := by
        simpa only [abs_zero, mul_zero] using hL1.abs.const_mul |vacuumMass lam v|
      refine squeeze_zero_norm (fun L ↦ ?_) hlim
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (zeroMode_logDeriv_bounded lam v eps (-L)) (abs_nonneg _)
    have hsub := hg'_bot.sub hlog_bot
    rw [sub_zero] at hsub
    exact hsub.congr fun L ↦ (susyA_apply lam v eps g (-L)).symm
  exact ⟨by simpa only [mul_zero] using hR.1.mul hA_top,
    by simpa only [mul_zero] using hL.1.mul hA_bot⟩

private lemma hasDerivAt_mul_susyA_of_eig {lam v : ℝ} (hlam : 0 ≤ lam) (hv : v ≠ 0)
    (eps E : ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (hsol : ∀ x, fluctOp lam v eps g x = E * g x) (x : ℝ) :
    HasDerivAt (fun t ↦ g t * susyA lam v eps g t)
      (susyA lam v eps g x ^ 2 - E * g x ^ 2) x := by
  have hp := ((hg.differentiable (by norm_num)) x).hasDerivAt.fun_mul
    (hasDerivAt_susyA hlam hv eps x hg.contDiffAt)
  have hm1 := mul_fluctOp_eq_susyA_sq_sub_deriv hlam hv eps x hg.contDiffAt
  rw [hsol x] at hm1
  exact hp.congr_deriv (by linarith [hp.deriv])

/-- **Linear stability of the Christ–Lee kink (`0 ≤ E`)**: every nontrivial `C^2`
square-integrable eigenfunction of `𝓚̂_ε` has nonnegative eigenvalue (`0 < lam, v`, `eps ≠ 0`). -/
theorem no_negative_eigenvalue_of_memLp {lam v eps E : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    (heps : eps ≠ 0) {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (hnontriv : ∃ x₀, g x₀ ≠ 0)
    (hmem : MemLp g 2 volume) (hsol : ∀ x, fluctOp lam v eps g x = E * g x) :
    0 ≤ E := by
  by_contra hlt
  push Not at hlt
  have hm := vacuumMass_pos hlam hv
  have hE_lt : E < vacuumMass lam v ^ 2 := lt_trans hlt (sq_pos_of_pos hm)
  obtain ⟨hlim_top, hlim_bot⟩ :=
    tendsto_mul_susyA_atTop_and_neg hlam hv heps hE_lt hg hmem hsol
  obtain ⟨x₀, hx₀⟩ := hnontriv
  set L₀ := |x₀| + 1
  have hL₀_pos : 0 < L₀ := by positivity
  have hI0_pos : 0 < ∫ x in (-L₀)..L₀, g x ^ 2 :=
    intervalIntegral.integral_pos (by linarith) (hg.continuous.pow 2).continuousOn
      (fun _ _ ↦ sq_nonneg _)
      ⟨x₀, ⟨by linarith [neg_abs_le x₀], by linarith [le_abs_self x₀]⟩, sq_pos_of_ne_zero hx₀⟩
  have hA_cont : Continuous (susyA lam v eps g) :=
    Differentiable.continuous fun x ↦
      (hasDerivAt_susyA hlam.le hv.ne' eps x hg.contDiffAt).differentiableAt
  have h_deriv : ∀ x : ℝ, HasDerivAt (fun t ↦ g t * susyA lam v eps g t)
      (susyA lam v eps g x ^ 2 - E * g x ^ 2) x :=
    hasDerivAt_mul_susyA_of_eig hlam.le hv.ne' eps E hg hsol
  have hi_g2 : ∀ a b : ℝ, IntervalIntegrable (fun x ↦ g x ^ 2) volume a b :=
    fun a b ↦ (by fun_prop : Continuous fun x ↦ g x ^ 2).intervalIntegrable a b
  have hbound : ∀ L ≥ L₀, (-E) * (∫ x in (-L₀)..L₀, g x ^ 2) ≤
      g L * susyA lam v eps g L - g (-L) * susyA lam v eps g (-L) := fun L hL ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -L) (b := L)
      (fun x _ ↦ h_deriv x)
      ((by fun_prop : Continuous fun x ↦ susyA lam v eps g x ^ 2 - E * g x ^ 2).intervalIntegrable
        (-L) L)
    have hsplit : ∫ x in (-L)..L, (susyA lam v eps g x ^ 2 - E * g x ^ 2) =
        (∫ x in (-L)..L, susyA lam v eps g x ^ 2) +
        (-E) * (∫ x in (-L)..L, g x ^ 2) := by
      rw [show (fun x ↦ susyA lam v eps g x ^ 2 - E * g x ^ 2) =
          fun x ↦ susyA lam v eps g x ^ 2 + (-E) * g x ^ 2 by ext x; ring,
        intervalIntegral.integral_add
          ((by fun_prop : Continuous fun x ↦ susyA lam v eps g x ^ 2).intervalIntegrable
            (μ := volume) _ _)
          ((by fun_prop : Continuous fun x ↦ (-E) * g x ^ 2).intervalIntegrable
            (μ := volume) _ _),
        intervalIntegral.integral_const_mul]
    have hA_nn : 0 ≤ ∫ x in (-L)..L, susyA lam v eps g x ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _
    have h12 : ∫ x in (-L₀)..L₀, g x ^ 2 ≤ ∫ x in (-L)..L, g x ^ 2 := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hi_g2 (-L) L₀) (hi_g2 L₀ L),
        ← intervalIntegral.integral_add_adjacent_intervals (hi_g2 (-L) (-L₀)) (hi_g2 (-L₀) L₀)]
      have hn1 : 0 ≤ ∫ x in (-L)..(-L₀), g x ^ 2 :=
        intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _
      have hn2 : 0 ≤ ∫ x in L₀..L, g x ^ 2 :=
        intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _
      linarith
    have hE_mul := mul_le_mul_of_nonneg_left h12 (by linarith : 0 ≤ -E)
    rw [hsplit] at hftc
    linarith
  have hlim_diff : Tendsto (fun L ↦ g L * susyA lam v eps g L - g (-L) * susyA lam v eps g (-L))
      atTop (𝓝 0) := by simpa only [sub_zero] using hlim_top.sub hlim_bot
  have hle0 : (-E) * (∫ x in (-L₀)..L₀, g x ^ 2) ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hlim_diff (eventually_ge_atTop L₀ |>.mono hbound)
  have hpos : 0 < (-E) * (∫ x in (-L₀)..L₀, g x ^ 2) := mul_pos (by linarith) hI0_pos
  linarith

/-- **Simplicity of the zero mode**: any `C^2` square-integrable solution of `𝓚̂_ε g = 0` is a
scalar multiple of `zeroMode lam v eps` (`0 < lam, v`, `eps ≠ 0`). -/
theorem simplicity_of_zeroMode {lam v eps : ℝ} (hlam : 0 < lam) (hv : 0 < v) (heps : eps ≠ 0)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (hmem : MemLp g 2 volume)
    (hsol : ∀ x, fluctOp lam v eps g x = 0) :
    ∀ x : ℝ, g x = g 0 * zeroMode lam v eps x := by
  have hm := vacuumMass_pos hlam hv
  have hE_lt : (0 : ℝ) < vacuumMass lam v ^ 2 := sq_pos_of_pos hm
  have hsol0 : ∀ x, fluctOp lam v eps g x = 0 * g x := fun x ↦ by rw [hsol x, zero_mul]
  obtain ⟨hlim_top, hlim_bot⟩ :=
    tendsto_mul_susyA_atTop_and_neg hlam hv heps hE_lt hg hmem hsol0
  have hA_cont : Continuous (susyA lam v eps g) :=
    Differentiable.continuous fun x ↦
      (hasDerivAt_susyA hlam.le hv.ne' eps x hg.contDiffAt).differentiableAt
  have h_deriv : ∀ x : ℝ, HasDerivAt (fun t ↦ g t * susyA lam v eps g t)
      (susyA lam v eps g x ^ 2) x := fun x ↦ by
    simpa only [zero_mul, sub_zero] using
      hasDerivAt_mul_susyA_of_eig hlam.le hv.ne' eps 0 hg hsol0 x
  have hi_A2 : ∀ a b : ℝ, IntervalIntegrable (fun t ↦ susyA lam v eps g t ^ 2) volume a b :=
    fun a b ↦ (by fun_prop : Continuous fun t ↦ susyA lam v eps g t ^ 2).intervalIntegrable a b
  have hA_zero : ∀ x : ℝ, susyA lam v eps g x = 0 := fun x ↦ by
    by_contra hAx
    have hI_pos : 0 < ∫ t in (x - 1)..(x + 1), susyA lam v eps g t ^ 2 :=
      intervalIntegral.integral_pos (by linarith) (hA_cont.pow 2).continuousOn
        (fun _ _ ↦ sq_nonneg _) ⟨x, ⟨by linarith, by linarith⟩, sq_pos_of_ne_zero hAx⟩
    set L₀ := |x| + 1
    have hbound : ∀ L ≥ L₀, ∫ t in (x - 1)..(x + 1), susyA lam v eps g t ^ 2 ≤
        g L * susyA lam v eps g L - g (-L) * susyA lam v eps g (-L) := fun L hL ↦ by
      have hx_le : -L ≤ x - 1 ∧ x + 1 ≤ L :=
        ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -L) (b := L)
        (fun t _ ↦ h_deriv t) (hi_A2 (-L) L)
      rw [← intervalIntegral.integral_add_adjacent_intervals (hi_A2 (-L) (x + 1))
          (hi_A2 (x + 1) L),
        ← intervalIntegral.integral_add_adjacent_intervals (hi_A2 (-L) (x - 1))
          (hi_A2 (x - 1) (x + 1))] at hftc
      have hn1 : 0 ≤ ∫ t in (-L)..(x - 1), susyA lam v eps g t ^ 2 :=
        intervalIntegral.integral_nonneg hx_le.1 fun _ _ ↦ sq_nonneg _
      have hn2 : 0 ≤ ∫ t in (x + 1)..L, susyA lam v eps g t ^ 2 :=
        intervalIntegral.integral_nonneg hx_le.2 fun _ _ ↦ sq_nonneg _
      linarith
    have hlim_diff : Tendsto (fun L ↦ g L * susyA lam v eps g L - g (-L) * susyA lam v eps g (-L))
        atTop (𝓝 0) := by simpa only [sub_zero] using hlim_top.sub hlim_bot
    have hle0 := le_of_tendsto_of_tendsto tendsto_const_nhds hlim_diff
      (eventually_ge_atTop L₀ |>.mono hbound)
    linarith
  have hquot_diff : Differentiable ℝ (fun t ↦ g t / zeroMode lam v eps t) :=
    (hg.differentiable (by norm_num)).div
      ((contDiff_zeroMode lam v eps).differentiable (by simp)) (zeroMode_ne_zero lam v eps)
  have hquot_deriv : ∀ t, deriv (fun s ↦ g s / zeroMode lam v eps s) t = 0 := fun t ↦ by
    have hd := ((hg.differentiable (by norm_num) t).hasDerivAt.fun_div
      ((contDiff_zeroMode lam v eps).differentiable (by simp) t).hasDerivAt
      (zeroMode_ne_zero lam v eps t)).deriv
    have hAt := hA_zero t
    rw [susyA_apply] at hAt
    have hne := zeroMode_ne_zero lam v eps t
    rw [hd]
    field_simp [hne] at hAt ⊢
    linarith
  intro x
  have hconst := is_const_of_deriv_eq_zero hquot_diff hquot_deriv x 0
  rw [zeroMode_zero, div_one, div_eq_iff (zeroMode_ne_zero lam v eps x)] at hconst
  exact hconst

end Papers.arxiv_2609_27178
