module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingchen Xia, Kewei Zhang, "A
   counterexample to the bounded mass property", arXiv:2608.21053,
   https://arxiv.org/abs/2608.21053. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_21053.FiberEstimates
public import Papers.arxiv_2608_21053.FiberPotential
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Transport Potential Setup and Pointwise `Q`-Estimates for `arXiv:2608.21053`

Transport parameters `κ`, `ε_η`, `q₀`, `a_η`, `b_η`, `x_η^*`, smooth cutoffs `χ`, `θ`, the
transport coordinate `q(x)` and heat time `t(x)`, the un-corrected potential
`W_η(x, w) = θ(q(x)) F_η(t(x), w)`, the exact algebraic identity `\eqref{eq:direct-Q-identity}`,
pointwise estimates on `[Q[W_η]]_-`, and the uniform negative-slope bound
`\eqref{eq:direct-negative-slope}` from §4 (Steps 1–2) of Mingchen Xia and Kewei Zhang,
*"A counterexample to the bounded mass property"* (`arXiv:2608.21053`).

## Main declarations

- `chiCutoff`, `thetaCutoff`, `kappaTransport`, `heatTransConstOut`, `epsParam`, `qZeroParam`,
  `aParam`, `bParam`, `xStarParam`, `qTransport`, `tTransport`, `WTransport`: transport setup.
- `contMDiff_WTransport`, `WTransport_eq_of_nonpos`, `WTransport_eq_zero_of_ge_xStar`,
  `one_sub_lt_one_add_fiberLaplacian_WTransport`: smoothness, ends, and fiber positivity.
- `QOp_WTransport_eq_on_Icc`: exact algebraic identity `\eqref{eq:direct-Q-identity}` on
  `[0, b_η]`.
- Pointwise bounds on `max (-(QOp (WTransport η) x w)) 0` across all intervals and
  `exists_negPart_deriv_WTransport_le` (`\eqref{eq:direct-negative-slope}`).

## Source correspondence

- Compiled source `main.tex` (`arXiv:2608.21053`), §4 Steps 1–2:
  `\eqref{eq:direct-fiber-positive}`, `\eqref{eq:direct-Q-identity}`,
  `\eqref{eq:direct-negative-slope}`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2608_21053

/-! ### 1. Smooth Cutoffs `χ`, `θ` and Transport Parameters -/

/-- Smooth cutoff `χ = Real.smoothTransition : ℝ → ℝ` (zero on `(-∞, 0]`, one on `[1, ∞)`,
nondecreasing, with `∫_0^1 χ = 1/2`). -/
def chiCutoff : ℝ → ℝ := Real.smoothTransition

/-- Smooth cutoff `θ = Real.smoothTransition : ℝ → ℝ` (zero on `(-∞, 0]`, one on `[1, ∞)`). -/
def thetaCutoff : ℝ → ℝ := Real.smoothTransition

@[simp, grind =] theorem chiCutoff_def : chiCutoff = Real.smoothTransition := by
  rw [chiCutoff]

@[simp, grind =] theorem thetaCutoff_def : thetaCutoff = Real.smoothTransition := by
  rw [thetaCutoff]

theorem contDiff_chiCutoff : ContDiff ℝ ∞ chiCutoff :=
  Real.smoothTransition.contDiff

theorem contDiff_thetaCutoff : ContDiff ℝ ∞ thetaCutoff :=
  Real.smoothTransition.contDiff

theorem chiCutoff_nonneg (s : ℝ) : 0 ≤ chiCutoff s :=
  Real.smoothTransition.nonneg s

theorem chiCutoff_le_one (s : ℝ) : chiCutoff s ≤ 1 :=
  Real.smoothTransition.le_one s

theorem chiCutoff_eq_zero_of_nonpos {s : ℝ} (hs : s ≤ 0) : chiCutoff s = 0 :=
  Real.smoothTransition.zero_of_nonpos hs

theorem chiCutoff_eq_one_of_one_le {s : ℝ} (hs : 1 ≤ s) : chiCutoff s = 1 :=
  Real.smoothTransition.one_of_one_le hs

theorem monotone_chiCutoff : Monotone chiCutoff :=
  Real.smoothTransition.monotone

theorem thetaCutoff_nonneg (s : ℝ) : 0 ≤ thetaCutoff s :=
  Real.smoothTransition.nonneg s

theorem thetaCutoff_le_one (s : ℝ) : thetaCutoff s ≤ 1 :=
  Real.smoothTransition.le_one s

theorem thetaCutoff_eq_zero_of_nonpos {s : ℝ} (hs : s ≤ 0) : thetaCutoff s = 0 :=
  Real.smoothTransition.zero_of_nonpos hs

theorem thetaCutoff_eq_one_of_one_le {s : ℝ} (hs : 1 ≤ s) : thetaCutoff s = 1 :=
  Real.smoothTransition.one_of_one_le hs

theorem chiCutoff_add_one_sub (s : ℝ) : chiCutoff s + chiCutoff (1 - s) = 1 := by
  have h1 : expNegInvGlue (1 - (1 - s)) = expNegInvGlue s := by
    rw [show 1 - (1 - s) = s by ring]
  have hpos := Real.smoothTransition.pos_denom s
  have hd : expNegInvGlue (1 - s) + expNegInvGlue (1 - (1 - s)) =
      expNegInvGlue s + expNegInvGlue (1 - s) := by rw [h1, add_comm]
  change expNegInvGlue s / (expNegInvGlue s + expNegInvGlue (1 - s)) +
      expNegInvGlue (1 - s) /
        (expNegInvGlue (1 - s) + expNegInvGlue (1 - (1 - s))) = 1
  rw [hd, ← add_div, div_self hpos.ne']

theorem intervalIntegral_chiCutoff : ∫ s in (0 : ℝ)..1, chiCutoff s = 1 / 2 := by
  have hsym := intervalIntegral.integral_comp_sub_left (fun s ↦ chiCutoff s) 1 (a := 0) (b := 1)
  simp only [sub_zero, sub_self] at hsym
  have hi : IntervalIntegrable chiCutoff volume 0 1 :=
    Real.smoothTransition.continuous.intervalIntegrable 0 1
  have his : IntervalIntegrable (fun s ↦ chiCutoff (1 - s)) volume 0 1 :=
    (Real.smoothTransition.continuous.comp (continuous_const.sub continuous_id)).intervalIntegrable
      0 1
  have hadd := intervalIntegral.integral_add hi his
  simp_rw [chiCutoff_add_one_sub, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
    one_mul] at hadd
  linarith [hsym, hadd]

theorem deriv_chiCutoff_eq_zero_of_eq_zero {s : ℝ} (hs : chiCutoff s = 0) :
    deriv chiCutoff s = 0 := by
  have hmin : IsLocalMin chiCutoff s :=
    Filter.Eventually.of_forall fun y ↦ hs.symm ▸ chiCutoff_nonneg y
  exact hmin.deriv_eq_zero

theorem deriv_chiCutoff_eq_zero_of_eq_one {s : ℝ} (hs : chiCutoff s = 1) :
    deriv chiCutoff s = 0 := by
  have hmax : IsLocalMax chiCutoff s :=
    Filter.Eventually.of_forall fun y ↦ hs ▸ chiCutoff_le_one y
  exact hmax.deriv_eq_zero

theorem exists_bound_deriv_chiCutoff :
    ∃ M > 0, ∀ s : ℝ, |deriv chiCutoff s| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (contDiff_chiCutoff.continuous_deriv (by simp)).continuousOn
  refine ⟨max M 1, by positivity, fun s ↦ ?_⟩
  by_cases hs : s ∈ Set.Icc (0 : ℝ) 1
  · exact le_trans (by simpa only [Real.norm_eq_abs] using hM s hs) (le_max_left M 1)
  · by_cases hs0 : s < 0
    · have hev : chiCutoff =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) :=
        Eventually.mono (isOpen_Iio.mem_nhds hs0) fun _ hy ↦ chiCutoff_eq_zero_of_nonpos hy.le
      rw [hev.deriv_eq, deriv_const, abs_zero]; positivity
    · have hs1 : 1 < s := lt_of_not_ge fun hle ↦ hs ⟨not_lt.mp hs0, hle⟩
      have hev : chiCutoff =ᶠ[𝓝 s] fun _ ↦ (1 : ℝ) :=
        Eventually.mono (isOpen_Ioi.mem_nhds hs1) fun _ hy ↦ chiCutoff_eq_one_of_one_le hy.le
      rw [hev.deriv_eq, deriv_const, abs_zero]; positivity

/-- Universal constant `C > 0` from `\cref{lem:heat-transition}`. -/
def heatTransConstOut : ℝ := Classical.choose heatTransition_le

theorem heatTransConstOut_pos : 0 < heatTransConstOut :=
  (Classical.choose_spec heatTransition_le).1

/-- Transport speed parameter `κ = 1 / (400 C₀)` satisfying `0 < κ < 1 / (200 C₀)`. -/
def kappaTransport : ℝ := 1 / (400 * heatLocConst)

theorem kappaTransport_def : kappaTransport = 1 / (400 * heatLocConst) := by rw [kappaTransport]

theorem kappaTransport_pos : 0 < kappaTransport := by
  rw [kappaTransport]; positivity [heatLocConst_pos]

theorem kappaTransport_lt : kappaTransport < 1 / (200 * heatLocConst) := by
  rw [kappaTransport]
  exact one_div_lt_one_div_of_lt (by positivity [heatLocConst_pos])
    (by linarith [heatLocConst_pos])

theorem heatTransition_le_with_const :
    ∀ κ η t μ σ : ℝ,
      0 < κ → κ < 1 / (200 * heatLocConst) →
      0 < η → η < 1 / 10 →
      0 < t → t ≤ 1 →
      1 / 2 ≤ μ → μ ≤ 1 →
      σ = Real.sqrt (2 * κ / η * Real.log (1 / (η * t))) →
      ∀ w : EllipticFiber,
        let h := η * heatKernel t w
        let ζ := (σ / μ : ℂ) * ((t : ℂ) * fiberDelBar (fun u ↦ Real.log (heatKernel t u)) w)
        κ * t * heatKernel t w -
            (μ ^ 2 * (1 - η) * h / (1 - η + h)) * ‖ζ - ((1 - η : ℂ)⁻¹)‖ ^ 2 ≤
          heatTransConstOut * κ * Real.exp (-1 / (heatTransConstOut * σ ^ 2 * t)) :=
  (Classical.choose_spec heatTransition_le).2

/-- Initial heat time `ε_η = η ^ (η⁻²)`. -/
def epsParam (η : ℝ) : ℝ := η ^ (η ^ 2)⁻¹

theorem epsParam_def (η : ℝ) : epsParam η = η ^ (η ^ 2)⁻¹ := by rw [epsParam]

/-- Initial transport coordinate `q₀ = √(log(1 / (η ε_η)))`. -/
def qZeroParam (η : ℝ) : ℝ := Real.sqrt (Real.log (1 / (η * epsParam η)))

theorem qZeroParam_def (η : ℝ) :
    qZeroParam η = Real.sqrt (Real.log (1 / (η * epsParam η))) := by rw [qZeroParam]

/-- Transport slope `a_η = √(κ / (2 η))`. -/
def aParam (η : ℝ) : ℝ := Real.sqrt (kappaTransport / (2 * η))

theorem aParam_def (η : ℝ) : aParam η = Real.sqrt (kappaTransport / (2 * η)) := by rw [aParam]

/-- Switching coordinate `b_η = (q₀ - 1/2) / a_η` (`q(b_η) = 1`). -/
def bParam (η : ℝ) : ℝ := (qZeroParam η - 1 / 2) / aParam η

theorem bParam_def (η : ℝ) : bParam η = (qZeroParam η - 1 / 2) / aParam η := by rw [bParam]

/-- Cutoff endpoint `x_η^* = (q₀ + 1/2) / a_η` (`q(x_η^*) = 0`). -/
def xStarParam (η : ℝ) : ℝ := (qZeroParam η + 1 / 2) / aParam η

theorem xStarParam_def (η : ℝ) :
    xStarParam η = (qZeroParam η + 1 / 2) / aParam η := by rw [xStarParam]

theorem epsParam_pos {η : ℝ} (hη : 0 < η) : 0 < epsParam η :=
  Real.rpow_pos_of_pos hη _

theorem epsParam_eq_exp {η : ℝ} (hη : 0 < η) :
    epsParam η = Real.exp (-((η ^ 2)⁻¹ * Real.log (1 / η))) := by
  rw [epsParam, Real.rpow_def_of_pos hη, one_div, Real.log_inv]
  congr 1; ring

theorem epsParam_lt_one {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) : epsParam η < 1 := by
  rw [epsParam_eq_exp hη0, Real.exp_lt_one_iff, neg_lt_zero]
  exact mul_pos (inv_pos.mpr (sq_pos_of_pos hη0)) (Real.log_pos ((one_lt_div hη0).mpr hη1))

theorem log_inv_gt_two {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 10) : 2 < Real.log (1 / η) := by
  have h10 : (10 : ℝ) < 1 / η := (lt_div_iff₀ hη0).mpr (by linarith)
  have h2 : (2 : ℝ) < Real.log 10 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num), show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_lt_three, Real.exp_pos 1]
  exact h2.trans (Real.log_lt_log (by norm_num) h10)

theorem log_inv_mul_epsParam_eq {η : ℝ} (hη : 0 < η) :
    Real.log (1 / (η * epsParam η)) = (1 + (η ^ 2)⁻¹) * Real.log (1 / η) := by
  have heps : epsParam η ≠ 0 := (epsParam_pos hη).ne'
  rw [one_div, Real.log_inv, Real.log_mul hη.ne' heps, epsParam_eq_exp hη, Real.log_exp]
  rw [one_div, Real.log_inv]; ring

theorem sq_qZeroParam {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 10) :
    qZeroParam η ^ 2 = Real.log (1 / (η * epsParam η)) := by
  rw [qZeroParam, Real.sq_sqrt]
  rw [log_inv_mul_epsParam_eq hη0]
  have hlog := log_inv_gt_two hη0 hη1
  positivity

theorem ten_lt_qZeroParam {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 10) : 10 < qZeroParam η := by
  have hsq : 100 < qZeroParam η ^ 2 := by
    rw [sq_qZeroParam hη0 hη1, log_inv_mul_epsParam_eq hη0]
    have hinv : (100 : ℝ) < (η ^ 2)⁻¹ := by
      rw [inv_eq_one_div, lt_div_iff₀ (sq_pos_of_pos hη0)]; nlinarith
    nlinarith [log_inv_gt_two hη0 hη1]
  have hnn : 0 ≤ qZeroParam η := Real.sqrt_nonneg _
  by_contra h
  push Not at h
  nlinarith

theorem aParam_pos {η : ℝ} (hη : 0 < η) : 0 < aParam η :=
  Real.sqrt_pos.mpr (div_pos kappaTransport_pos (mul_pos two_pos hη))

theorem sq_aParam {η : ℝ} (hη : 0 < η) : aParam η ^ 2 = kappaTransport / (2 * η) :=
  Real.sq_sqrt (div_pos kappaTransport_pos (mul_pos two_pos hη)).le

theorem inv_aParam_lt_bParam {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 10) :
    (aParam η)⁻¹ < bParam η := by
  have ha := aParam_pos hη0
  have hq := ten_lt_qZeroParam hη0 hη1
  rw [bParam, lt_div_iff₀ ha, inv_mul_cancel₀ ha.ne']
  linarith

theorem bParam_lt_xStarParam {η : ℝ} (hη0 : 0 < η) : bParam η < xStarParam η := by
  have ha := aParam_pos hη0
  rw [bParam, xStarParam, div_lt_div_iff_of_pos_right ha]
  linarith

/-! ### 2. Transport Coordinate `q(x)`, Heat Time `t(x)`, and Potential `W_η` -/

/-- Monotone decreasing transport coordinate
`q(x) = q₀ - ∫_0^{a_η x} χ(s) ds`. -/
def qTransport (η x : ℝ) : ℝ :=
  qZeroParam η - ∫ s in (0 : ℝ)..(aParam η * x), chiCutoff s

/-- Transport heat time `t(x) = η⁻¹ exp(-q(x)²)`. -/
def tTransport (η x : ℝ) : ℝ :=
  η⁻¹ * Real.exp (-(qTransport η x) ^ 2)

/-- Un-corrected transport potential `W_η(x, w) = θ(q(x)) F_η(t(x), w)` (`§4, Step 1`). -/
def WTransport (η x : ℝ) (w : EllipticFiber) : ℝ :=
  thetaCutoff (qTransport η x) * fiberPotential η (tTransport η x) w

@[simp, grind =] theorem qTransport_def (η x : ℝ) :
    qTransport η x = qZeroParam η - ∫ s in (0 : ℝ)..(aParam η * x), chiCutoff s := by
  rw [qTransport]

@[simp, grind =] theorem tTransport_def (η x : ℝ) :
    tTransport η x = η⁻¹ * Real.exp (-(qTransport η x) ^ 2) := by
  rw [tTransport]

@[simp, grind =] theorem WTransport_def (η x : ℝ) (w : EllipticFiber) :
    WTransport η x w = thetaCutoff (qTransport η x) * fiberPotential η (tTransport η x) w := by
  rw [WTransport]

private lemma contDiff_integral_chiCutoff :
    ContDiff ℝ ∞ (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, chiCutoff s) := by
  refine contDiff_all_iff_nat.2 (fun n ↦ ?_) (⊤ : ℕ∞)
  induction n with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact intervalIntegral.continuous_primitive
      (fun a b ↦ Real.smoothTransition.continuous.intervalIntegrable a b) 0
  | succ n _ =>
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    have hd (x : ℝ) :
        HasDerivAt (fun v : ℝ ↦ ∫ s in (0 : ℝ)..v, chiCutoff s) (chiCutoff x) x :=
      intervalIntegral.integral_hasDerivAt_right
        (Real.smoothTransition.continuous.intervalIntegrable 0 x)
        (Real.smoothTransition.continuous.stronglyMeasurableAtFilter volume (𝓝 x))
        Real.smoothTransition.continuous.continuousAt
    refine ⟨fun x ↦ (hd x).differentiableAt, by simp, ?_⟩
    rw [show deriv (fun v : ℝ ↦ ∫ s in (0 : ℝ)..v, chiCutoff s) = chiCutoff from
      funext fun x ↦ (hd x).deriv]
    exact contDiff_chiCutoff.of_le (by simp)

theorem contDiff_qTransport (η : ℝ) : ContDiff ℝ ∞ (qTransport η) :=
  contDiff_const.sub (contDiff_integral_chiCutoff.comp (contDiff_const.mul contDiff_id))

theorem hasDerivAt_qTransport (η x : ℝ) :
    HasDerivAt (qTransport η) (-aParam η * chiCutoff (aParam η * x)) x := by
  have hi : HasDerivAt (fun v : ℝ ↦ ∫ s in (0 : ℝ)..v, chiCutoff s)
      (chiCutoff (aParam η * x)) (aParam η * x) :=
    intervalIntegral.integral_hasDerivAt_right
      (Real.smoothTransition.continuous.intervalIntegrable 0 (aParam η * x))
      (Real.smoothTransition.continuous.stronglyMeasurableAtFilter volume (𝓝 _))
      Real.smoothTransition.continuous.continuousAt
  have hlin : HasDerivAt (fun r : ℝ ↦ aParam η * r) (aParam η) x := by
    simpa using (hasDerivAt_id x).const_mul (aParam η)
  exact ((hasDerivAt_const x (qZeroParam η)).sub (hi.comp x hlin)).congr_deriv (by ring)

theorem deriv_qTransport (η x : ℝ) :
    deriv (qTransport η) x = -aParam η * chiCutoff (aParam η * x) :=
  (hasDerivAt_qTransport η x).deriv

theorem antitone_qTransport {η : ℝ} (hη : 0 < η) : Antitone (qTransport η) := by
  apply antitone_of_deriv_nonpos ((contDiff_qTransport η).differentiable (by simp))
  intro x
  rw [deriv_qTransport]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (aParam_pos hη).le) (chiCutoff_nonneg _)

theorem contDiff_tTransport (η : ℝ) : ContDiff ℝ ∞ (tTransport η) :=
  contDiff_const.mul (((contDiff_qTransport η).pow 2).neg.exp)

theorem tTransport_pos {η : ℝ} (hη : 0 < η) (x : ℝ) : 0 < tTransport η x :=
  mul_pos (inv_pos.mpr hη) (Real.exp_pos _)

theorem qTransport_eq_of_nonpos {η x : ℝ} (hη : 0 < η) (hx : x ≤ 0) :
    qTransport η x = qZeroParam η := by
  have hax : aParam η * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (aParam_pos hη).le hx
  have hint : ∫ s in (0 : ℝ)..(aParam η * x), chiCutoff s = 0 := by
    rw [intervalIntegral.integral_congr fun s hs ↦ chiCutoff_eq_zero_of_nonpos
      ((Set.uIcc_of_ge hax).subset hs).2, intervalIntegral.integral_zero]
  rw [qTransport_def, hint, sub_zero]

theorem tTransport_eq_epsParam_of_nonpos {η x : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 10)
    (hx : x ≤ 0) : tTransport η x = epsParam η := by
  have hpos : 0 < η * epsParam η := mul_pos hη0 (epsParam_pos hη0)
  rw [tTransport_def, qTransport_eq_of_nonpos hη0 hx, sq_qZeroParam hη0 hη1, one_div,
    Real.exp_neg, Real.exp_log (inv_pos.mpr hpos), inv_inv]
  field_simp

theorem qTransport_eq_of_ge_inv {η x : ℝ} (hη : 0 < η) (hx : (aParam η)⁻¹ ≤ x) :
    qTransport η x = qZeroParam η + 1 / 2 - aParam η * x := by
  have ha := aParam_pos hη
  have hax : 1 ≤ aParam η * x := (inv_le_iff_one_le_mul₀' ha).mp hx
  have hi01 : IntervalIntegrable chiCutoff volume 0 1 :=
    Real.smoothTransition.continuous.intervalIntegrable 0 1
  have hi1ax : IntervalIntegrable chiCutoff volume 1 (aParam η * x) :=
    Real.smoothTransition.continuous.intervalIntegrable 1 (aParam η * x)
  have h1ax : ∫ s in (1 : ℝ)..(aParam η * x), chiCutoff s = aParam η * x - 1 := by
    rw [intervalIntegral.integral_congr fun s hs ↦ chiCutoff_eq_one_of_one_le
      ((Set.uIcc_of_le hax).subset hs).1]
    simp
  rw [qTransport_def, ← intervalIntegral.integral_add_adjacent_intervals hi01 hi1ax,
    intervalIntegral_chiCutoff, h1ax]
  ring

theorem qTransport_bParam {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 10) :
    qTransport η (bParam η) = 1 := by
  rw [qTransport_eq_of_ge_inv hη0 (inv_aParam_lt_bParam hη0 hη1).le, bParam,
    mul_div_cancel₀ _ (aParam_pos hη0).ne']
  ring

theorem qTransport_xStarParam {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 10) :
    qTransport η (xStarParam η) = 0 := by
  have hlt : (aParam η)⁻¹ ≤ xStarParam η :=
    ((inv_aParam_lt_bParam hη0 hη1).trans (bParam_lt_xStarParam hη0)).le
  rw [qTransport_eq_of_ge_inv hη0 hlt, xStarParam, mul_div_cancel₀ _ (aParam_pos hη0).ne']
  ring

theorem contMDiff_WTransport {η : ℝ} (hη : 0 < η) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (WTransport η)) := by
  have hθ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × EllipticFiber ↦ thetaCutoff (qTransport η p.1)) :=
    (contDiff_thetaCutoff.comp (contDiff_qTransport η)).contMDiff.comp contMDiff_fst
  have hF : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × EllipticFiber ↦ fiberPotential η (tTransport η p.1) p.2) := by
    intro p
    refine ((contMDiffOn_fiberPotential η).contMDiffAt
      ((isOpen_Ioi.prod isOpen_univ).mem_nhds
        ⟨Set.mem_Ioi.mpr (tTransport_pos hη p.1), trivial⟩)).comp
        p (((contDiff_tTransport η).contMDiff.comp contMDiff_fst p).prodMk contMDiffAt_snd)
  exact hθ.mul hF

theorem WTransport_eq_fiberPotential_of_le_bParam {η x : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 10)
    (hx : x ≤ bParam η) (w : EllipticFiber) :
    WTransport η x w = fiberPotential η (tTransport η x) w := by
  have hq : 1 ≤ qTransport η x := by
    rw [← qTransport_bParam hη0 hη1]
    exact antitone_qTransport hη0 hx
  rw [WTransport_def, thetaCutoff_eq_one_of_one_le hq, one_mul]

theorem WTransport_eq_of_nonpos {η x : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 10)
    (hx : x ≤ 0) (w : EllipticFiber) :
    WTransport η x w = fiberPotential η (epsParam η) w := by
  rw [WTransport_eq_fiberPotential_of_le_bParam hη0 hη1
    (hx.trans ((inv_pos.mpr (aParam_pos hη0)).le.trans (inv_aParam_lt_bParam hη0 hη1).le)) w,
    tTransport_eq_epsParam_of_nonpos hη0 hη1 hx]

theorem WTransport_eq_zero_of_ge_xStar {η x : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 10)
    (hx : xStarParam η ≤ x) (w : EllipticFiber) : WTransport η x w = 0 := by
  have hq : qTransport η x ≤ 0 := by
    rw [← qTransport_xStarParam hη0 hη1]
    exact antitone_qTransport hη0 hx
  rw [WTransport_def, thetaCutoff_eq_zero_of_nonpos hq, zero_mul]

theorem one_sub_lt_one_add_fiberLaplacian_WTransport {η : ℝ} (hη : 0 < η) (x : ℝ)
    (w : EllipticFiber) :
    1 - η < 1 + fiberLaplacian (WTransport η x) w := by
  have hlin : fiberLaplacian (WTransport η x) w =
      thetaCutoff (qTransport η x) * fiberLaplacian (fiberPotential η (tTransport η x)) w := by
    induction w using Quotient.inductionOn with | h z =>
    have hc : ContDiff ℝ ∞ (fun u : ℂ ↦ fiberPotential η (tTransport η x) (ellipticProj u)) := by
      have hcd := (contMDiff_fiberPotential η (tTransport_pos hη x)).comp
        (isLocalDiffeomorph_ellipticProj.restrictScalars ℝ).contMDiff
      exact contMDiff_iff_contDiff.mp hcd
    have hdiff (u : ℂ) := (hc.differentiable (by simp) u)
    have h1 : (fun u : ℂ ↦ fderiv ℝ (fun v : ℂ ↦ WTransport η x (ellipticProj v)) u 1) =
        fun u ↦ thetaCutoff (qTransport η x) *
          fderiv ℝ (fun v : ℂ ↦ fiberPotential η (tTransport η x) (ellipticProj v)) u 1 := by
      ext u
      have hf : (fun v : ℂ ↦ WTransport η x (ellipticProj v)) =
          fun v ↦ thetaCutoff (qTransport η x) *
            fiberPotential η (tTransport η x) (ellipticProj v) := funext fun v ↦ rfl
      rw [hf, ((hdiff u).hasFDerivAt.const_mul _).fderiv]; simp [smul_eq_mul]
    have hI : (fun u : ℂ ↦ fderiv ℝ (fun v : ℂ ↦ WTransport η x (ellipticProj v)) u Complex.I) =
        fun u ↦ thetaCutoff (qTransport η x) *
          fderiv ℝ (fun v : ℂ ↦ fiberPotential η (tTransport η x) (ellipticProj v)) u
            Complex.I := by
      ext u
      have hf : (fun v : ℂ ↦ WTransport η x (ellipticProj v)) =
          fun v ↦ thetaCutoff (qTransport η x) *
            fiberPotential η (tTransport η x) (ellipticProj v) := funext fun v ↦ rfl
      rw [hf, ((hdiff u).hasFDerivAt.const_mul _).fderiv]; simp [smul_eq_mul]
    have hd1 : DifferentiableAt ℝ (fun u : ℂ ↦
        fderiv ℝ (fun v : ℂ ↦ fiberPotential η (tTransport η x) (ellipticProj v)) u 1) z :=
      ((hc.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z).clm_apply
        (differentiableAt_const 1)
    have hdI : DifferentiableAt ℝ (fun u : ℂ ↦
        fderiv ℝ (fun v : ℂ ↦ fiberPotential η (tTransport η x) (ellipticProj v)) u Complex.I) z :=
      ((hc.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z).clm_apply
        (differentiableAt_const Complex.I)
    rw [fiberLaplacian_ellipticProj, fiberLaplacian_ellipticProj, h1, hI,
      (hd1.hasFDerivAt.const_mul _).fderiv, (hdI.hasFDerivAt.const_mul _).fderiv]
    simp only [smul_apply, smul_eq_mul]; ring
  rw [hlin, fiberLaplacian_fiberPotential η (tTransport_pos hη x) w]
  have hθ0 := thetaCutoff_nonneg (qTransport η x)
  have hθ1 := thetaCutoff_le_one (qTransport η x)
  have hk := heatKernel_pos (tTransport_pos hη x) w
  rcases eq_or_lt_of_le hθ0 with h0 | hpos
  · rw [← h0]; linarith
  · have h1 : thetaCutoff (qTransport η x) * η ≤ η := mul_le_of_le_one_left hη.le hθ1
    have h2 : 0 < thetaCutoff (qTransport η x) * (η * heatKernel (tTransport η x) w) := by
      positivity
    linarith

/-! ### 3. Derivative Identities, `Q[W_η]` Algebra, and Pointwise Bounds -/

private lemma deriv_eqOn_Iic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {a x : ℝ} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (heq : Set.EqOn f g (Set.Iic a)) (hx : x ∈ Set.Iic a) : deriv f x = deriv g x := by
  have hd1 : HasDerivWithinAt f (deriv f x) (Set.Iic a) x := hf.hasDerivAt.hasDerivWithinAt
  have hd2 : HasDerivWithinAt g (deriv g x) (Set.Iic a) x := hg.hasDerivAt.hasDerivWithinAt
  rw [← hd1.derivWithin (uniqueDiffOn_Iic a x hx),
    ← hd2.derivWithin (uniqueDiffOn_Iic a x hx)]
  exact derivWithin_congr heq (heq hx)

private lemma deriv_eqOn_Ici {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {a x : ℝ} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (heq : Set.EqOn f g (Set.Ici a)) (hx : x ∈ Set.Ici a) : deriv f x = deriv g x := by
  have hd1 : HasDerivWithinAt f (deriv f x) (Set.Ici a) x := hf.hasDerivAt.hasDerivWithinAt
  have hd2 : HasDerivWithinAt g (deriv g x) (Set.Ici a) x := hg.hasDerivAt.hasDerivWithinAt
  rw [← hd1.derivWithin (uniqueDiffOn_Ici a x hx),
    ← hd2.derivWithin (uniqueDiffOn_Ici a x hx)]
  exact derivWithin_congr heq (heq hx)

private lemma contDiff_deriv_of_contDiff_top {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (deriv f) := by
  refine contDiff_all_iff_nat.2 (fun n ↦ ?_) (⊤ : ℕ∞)
  exact ((contDiff_succ_iff_deriv (n := n)).mp (hf.of_le (by simp))).2.2

private lemma exists_bound_deriv_thetaCutoff :
    ∃ M > 0, ∀ s : ℝ, |deriv thetaCutoff s| ≤ M :=
  exists_bound_deriv_chiCutoff

private lemma exists_bound_deriv_deriv_thetaCutoff :
    ∃ M > 0, ∀ s : ℝ, |deriv (deriv thetaCutoff) s| ≤ M := by
  have hd2 : Continuous (deriv (deriv thetaCutoff)) :=
    (contDiff_deriv_of_contDiff_top contDiff_thetaCutoff).continuous_deriv (by simp)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hd2.continuousOn
  refine ⟨max M 1, by positivity, fun s ↦ ?_⟩
  by_cases hs : s ∈ Set.Icc (0 : ℝ) 1
  · exact le_trans (by simpa only [Real.norm_eq_abs] using hM s hs) (le_max_left M 1)
  · by_cases hs0 : s < 0
    · have hev : deriv thetaCutoff =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) :=
        Eventually.mono (isOpen_Iio.mem_nhds hs0) fun y hy ↦
          deriv_chiCutoff_eq_zero_of_eq_zero (thetaCutoff_eq_zero_of_nonpos hy.le)
      rw [hev.deriv_eq, deriv_const, abs_zero]; positivity
    · have hs1 : 1 < s := lt_of_not_ge fun hle ↦ hs ⟨not_lt.mp hs0, hle⟩
      have hev : deriv thetaCutoff =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) :=
        Eventually.mono (isOpen_Ioi.mem_nhds hs1) fun y hy ↦
          deriv_chiCutoff_eq_zero_of_eq_one (thetaCutoff_eq_one_of_one_le hy.le)
      rw [hev.deriv_eq, deriv_const, abs_zero]; positivity

private lemma fiberDelBar_heatKernel_eq_mul_log {t : ℝ} (ht : 0 < t) (w : EllipticFiber) :
    fiberDelBar (heatKernel t) w =
      (heatKernel t w : ℂ) * fiberDelBar (fun u ↦ Real.log (heatKernel t u)) w := by
  induction w using Quotient.inductionOn with | h z =>
  have hc : ContDiff ℝ ∞ (fun u : ℂ ↦ heatKernel t (ellipticProj u)) := by
    have hcd := (contMDiffOn_heatKernel.contMDiffAt
      ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨Set.mem_Ioi.mpr ht, trivial⟩)).comp z
      (contMDiffAt_const.prodMk (isLocalDiffeomorph_ellipticProj.restrictScalars ℝ z).contMDiffAt)
    have hcd_all : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (fun u : ℂ ↦ heatKernel t (ellipticProj u)) :=
      fun u ↦ (contMDiffOn_heatKernel.contMDiffAt
        ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨Set.mem_Ioi.mpr ht, trivial⟩)).comp u
        (contMDiffAt_const.prodMk
          (isLocalDiffeomorph_ellipticProj.restrictScalars ℝ u).contMDiffAt)
    exact contMDiff_iff_contDiff.mp hcd_all
  have hdiff := (hc.differentiable (by simp) z).hasFDerivAt
  have hlog := hdiff.log (heatKernel_pos ht (ellipticProj z)).ne'
  have heq (v : ℂ) : fderiv ℝ (fun u : ℂ ↦ heatKernel t (ellipticProj u)) z v =
      heatKernel t (ellipticProj z) *
        fderiv ℝ (fun u : ℂ ↦ Real.log (heatKernel t (ellipticProj u))) z v := by
    have hv := congrArg (fun L ↦ L v) hlog.fderiv
    simp only [smul_apply, smul_eq_mul] at hv
    have hpos := (heatKernel_pos ht (ellipticProj z)).ne'
    rw [← hdiff.fderiv, hv]; field_simp
  rw [fiberDelBar_def, fiberDerivRe_ellipticProj, fiberDerivIm_ellipticProj,
    fiberDelBar_def, fiberDerivRe_ellipticProj, fiberDerivIm_ellipticProj, heq 1, heq Complex.I]
  push_cast; ring

private lemma fiberLaplacian_heatKernel_eq_mul_log {t : ℝ} (ht : 0 < t) (w : EllipticFiber) :
    fiberLaplacian (heatKernel t) w =
      heatKernel t w * (fiberLaplacian (fun u ↦ Real.log (heatKernel t u)) w +
        ‖fiberDelBar (fun u ↦ Real.log (heatKernel t u)) w‖ ^ 2) := by
  induction w using Quotient.inductionOn with | h z =>
  have hc : ContDiff ℝ ∞ (fun u : ℂ ↦ heatKernel t (ellipticProj u)) := by
    exact contMDiff_iff_contDiff.mp fun u ↦ (contMDiffOn_heatKernel.contMDiffAt
      ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨Set.mem_Ioi.mpr ht, trivial⟩)).comp u
      (contMDiffAt_const.prodMk
        (isLocalDiffeomorph_ellipticProj.restrictScalars ℝ u).contMDiffAt)
  have hlog_cd : ContDiff ℝ ∞ (fun u : ℂ ↦ Real.log (heatKernel t (ellipticProj u))) :=
    hc.log fun u ↦ (heatKernel_pos ht (ellipticProj u)).ne'
  have h1_eq (u : ℂ) (v₀ : ℂ) : fderiv ℝ (fun v ↦ heatKernel t (ellipticProj v)) u v₀ =
      heatKernel t (ellipticProj u) *
        fderiv ℝ (fun v ↦ Real.log (heatKernel t (ellipticProj v))) u v₀ := by
    have hd := (hc.differentiable (by simp) u).hasFDerivAt
    have hl := congrArg (fun L ↦ L v₀) (hd.log (heatKernel_pos ht (ellipticProj u)).ne').fderiv
    simp only [smul_apply, smul_eq_mul] at hl
    have hpos := (heatKernel_pos ht (ellipticProj u)).ne'
    rw [← hd.fderiv, hl]; field_simp
  have h2_eq (v₀ : ℂ) :
      fderiv ℝ (fun u : ℂ ↦ fderiv ℝ (fun v ↦ heatKernel t (ellipticProj v)) u v₀) z v₀ =
      heatKernel t (ellipticProj z) *
        (fderiv ℝ (fun v ↦ Real.log (heatKernel t (ellipticProj v))) z v₀ ^ 2 +
          fderiv ℝ (fun u : ℂ ↦
            fderiv ℝ (fun v ↦ Real.log (heatKernel t (ellipticProj v))) u v₀) z v₀) := by
    have hd1 : DifferentiableAt ℝ (fun u : ℂ ↦ heatKernel t (ellipticProj u)) z :=
      hc.differentiable (by simp) z
    have hd2 : DifferentiableAt ℝ
        (fun u : ℂ ↦ fderiv ℝ (fun v ↦ Real.log (heatKernel t (ellipticProj v))) u v₀) z :=
      ((hlog_cd.fderiv_right (m := ∞) le_rfl).differentiable (by simp) z).clm_apply
        (differentiableAt_const v₀)
    have hmul := (hd1.hasFDerivAt.mul hd2.hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ h1_eq u v₀)
    rw [hmul.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    rw [h1_eq z v₀]; ring
  have hnorm_db : ‖fiberDelBar (fun u ↦ Real.log (heatKernel t u)) (ellipticProj z)‖ ^ 2 =
      (4⁻¹ : ℝ) * (fderiv ℝ (fun v ↦ Real.log (heatKernel t (ellipticProj v))) z 1 ^ 2 +
        fderiv ℝ (fun v ↦ Real.log (heatKernel t (ellipticProj v))) z Complex.I ^ 2) := by
    rw [fiberDelBar_def, fiberDerivRe_ellipticProj, fiberDerivIm_ellipticProj,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.mul_re, Complex.mul_im, Complex.inv_re, Complex.inv_im, Complex.re_ofNat,
      Complex.im_ofNat, Complex.normSq_ofNat, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [fiberLaplacian_ellipticProj, fiberLaplacian_ellipticProj, h2_eq 1, h2_eq Complex.I, hnorm_db]
  ring

private lemma hasDerivAt_heatKernel_time {t : ℝ} (ht : 0 < t) (w : EllipticFiber) :
    HasDerivAt (fun r ↦ heatKernel r w) (fiberLaplacian (heatKernel t) w) t := by
  rw [← heat_equation_heatKernel ht w]
  have hmem : (t, w) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.univ := ⟨Set.mem_Ioi.mpr ht, trivial⟩
  exact ((contMDiffAt_iff_contDiffAt.mp ((contMDiffOn_heatKernel.contMDiffAt
    ((isOpen_Ioi.prod isOpen_univ).mem_nhds hmem)).comp t
    (contMDiffAt_id.prodMk contMDiffAt_const))).differentiableAt (by simp)).hasDerivAt

/-- Logarithmic time derivative `σ(x) = (log t)_x = 2 a_η q(x) χ(a_η x)`. -/
def sigmaTransport (η x : ℝ) : ℝ :=
  2 * aParam η * qTransport η x * chiCutoff (aParam η * x)

@[simp, grind =] theorem sigmaTransport_def (η x : ℝ) :
    sigmaTransport η x = 2 * aParam η * qTransport η x * chiCutoff (aParam η * x) := by
  rw [sigmaTransport]

theorem contDiff_sigmaTransport (η : ℝ) : ContDiff ℝ ∞ (sigmaTransport η) := by
  have hfun : sigmaTransport η =
      fun x ↦ (2 * aParam η * qTransport η x) * chiCutoff (aParam η * x) :=
    funext fun x ↦ sigmaTransport_def η x
  rw [hfun]
  exact (contDiff_const.mul (contDiff_qTransport η)).mul
    (contDiff_chiCutoff.comp (contDiff_const.mul contDiff_id))

theorem hasDerivAt_tTransport (η x : ℝ) :
    HasDerivAt (tTransport η) (sigmaTransport η x * tTransport η x) x := by
  have hq := hasDerivAt_qTransport η x
  have hexp := ((hq.pow 2).neg.exp.const_mul η⁻¹).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ (tTransport_def η s).symm)
  refine hexp.congr_deriv ?_
  rw [sigmaTransport_def, tTransport_def]
  simp only [Pi.neg_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

theorem hasDerivAt_sigmaTransport {η : ℝ} (hη : 0 < η) (x : ℝ) :
    HasDerivAt (sigmaTransport η)
      (-(kappaTransport / η) * chiCutoff (aParam η * x) ^ 2 +
        (kappaTransport / η) * qTransport η x * deriv chiCutoff (aParam η * x)) x := by
  have hq := hasDerivAt_qTransport η x
  have hchi_d : DifferentiableAt ℝ chiCutoff (aParam η * x) :=
    (contDiff_chiCutoff.differentiable (by simp)) _
  have hchi := hchi_d.hasDerivAt.comp x (by simpa using (hasDerivAt_id x).const_mul (aParam η))
  have hmul := ((hq.const_mul (2 * aParam η)).mul hchi).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ (sigmaTransport_def η s).symm)
  refine hmul.congr_deriv ?_
  dsimp only [Function.comp_apply]
  have h2a : 2 * aParam η ^ 2 = kappaTransport / η := by rw [sq_aParam hη]; field_simp
  calc 2 * aParam η * (-aParam η * chiCutoff (aParam η * x)) * chiCutoff (aParam η * x) +
        2 * aParam η * qTransport η x * (deriv chiCutoff (aParam η * x) * aParam η)
      = -(2 * aParam η ^ 2) * chiCutoff (aParam η * x) ^ 2 +
          (2 * aParam η ^ 2) * qTransport η x * deriv chiCutoff (aParam η * x) := by ring
    _ = _ := by rw [h2a]

theorem fiberLaplacian_WTransport {η : ℝ} (hη : 0 < η) (x : ℝ) (w : EllipticFiber) :
    fiberLaplacian (WTransport η x) w =
      thetaCutoff (qTransport η x) * fiberLaplacian (fiberPotential η (tTransport η x)) w := by
  induction w using Quotient.inductionOn with | h z =>
  have hc : ContDiff ℝ ∞ (fun u : ℂ ↦ fiberPotential η (tTransport η x) (ellipticProj u)) :=
    contMDiff_iff_contDiff.mp ((contMDiff_fiberPotential η (tTransport_pos hη x)).comp
      (isLocalDiffeomorph_ellipticProj.restrictScalars ℝ).contMDiff)
  have hdiff (u : ℂ) := hc.differentiable (by simp) u
  have h1 : (fun u : ℂ ↦ fderiv ℝ (fun v : ℂ ↦ WTransport η x (ellipticProj v)) u 1) =
      fun u ↦ thetaCutoff (qTransport η x) *
        fderiv ℝ (fun v : ℂ ↦ fiberPotential η (tTransport η x) (ellipticProj v)) u 1 := by
    ext u
    have hf : (fun v : ℂ ↦ WTransport η x (ellipticProj v)) = fun v ↦
        thetaCutoff (qTransport η x) * fiberPotential η (tTransport η x) (ellipticProj v) :=
      funext fun v ↦ WTransport_def η x (ellipticProj v)
    rw [hf, ((hdiff u).hasFDerivAt.const_mul _).fderiv]; simp [smul_eq_mul]
  have hI : (fun u : ℂ ↦ fderiv ℝ (fun v : ℂ ↦ WTransport η x (ellipticProj v)) u Complex.I) =
      fun u ↦ thetaCutoff (qTransport η x) *
        fderiv ℝ (fun v : ℂ ↦ fiberPotential η (tTransport η x) (ellipticProj v)) u
          Complex.I := by
    ext u
    have hf : (fun v : ℂ ↦ WTransport η x (ellipticProj v)) = fun v ↦
        thetaCutoff (qTransport η x) * fiberPotential η (tTransport η x) (ellipticProj v) :=
      funext fun v ↦ WTransport_def η x (ellipticProj v)
    rw [hf, ((hdiff u).hasFDerivAt.const_mul _).fderiv]; simp [smul_eq_mul]
  have hd1 : DifferentiableAt ℝ (fun u : ℂ ↦
      fderiv ℝ (fun v : ℂ ↦ fiberPotential η (tTransport η x) (ellipticProj v)) u 1) z :=
    ((hc.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z).clm_apply
      (differentiableAt_const 1)
  have hdI : DifferentiableAt ℝ (fun u : ℂ ↦
      fderiv ℝ (fun v : ℂ ↦ fiberPotential η (tTransport η x) (ellipticProj v)) u Complex.I) z :=
    ((hc.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z).clm_apply
      (differentiableAt_const Complex.I)
  rw [fiberLaplacian_ellipticProj, fiberLaplacian_ellipticProj, h1, hI,
    (hd1.hasFDerivAt.const_mul _).fderiv, (hdI.hasFDerivAt.const_mul _).fderiv]
  simp only [smul_apply, smul_eq_mul]; ring

theorem fiberDelBar_WTransport {η : ℝ} (hη : 0 < η) (x : ℝ) (w : EllipticFiber) :
    fiberDelBar (WTransport η x) w =
      (thetaCutoff (qTransport η x) : ℂ) * fiberDelBar (fiberPotential η (tTransport η x)) w := by
  induction w using Quotient.inductionOn with | h z =>
  have hc : ContDiff ℝ ∞ (fun u : ℂ ↦ fiberPotential η (tTransport η x) (ellipticProj u)) :=
    contMDiff_iff_contDiff.mp ((contMDiff_fiberPotential η (tTransport_pos hη x)).comp
      (isLocalDiffeomorph_ellipticProj.restrictScalars ℝ).contMDiff)
  have hdiff := hc.differentiable (by simp) z
  have hf : (fun v : ℂ ↦ WTransport η x (ellipticProj v)) = fun v ↦
      thetaCutoff (qTransport η x) * fiberPotential η (tTransport η x) (ellipticProj v) :=
    funext fun v ↦ WTransport_def η x (ellipticProj v)
  rw [fiberDelBar_def, fiberDerivRe_ellipticProj, fiberDerivIm_ellipticProj,
    fiberDelBar_def, fiberDerivRe_ellipticProj, fiberDerivIm_ellipticProj,
    hf, (hdiff.hasFDerivAt.const_mul _).fderiv]
  simp only [smul_apply, smul_eq_mul, Complex.ofReal_mul]; ring

private lemma hasDerivAt_WTransport {η : ℝ} (hη : 0 < η) (x : ℝ) (w : EllipticFiber) :
    HasDerivAt (fun s ↦ WTransport η s w)
      (deriv thetaCutoff (qTransport η x) * (-aParam η * chiCutoff (aParam η * x)) *
          fiberPotential η (tTransport η x) w +
        thetaCutoff (qTransport η x) *
          (sigmaTransport η x * η * tTransport η x * (heatKernel (tTransport η x) w - 1))) x := by
  have hq := hasDerivAt_qTransport η x
  have hθ_d : DifferentiableAt ℝ thetaCutoff (qTransport η x) :=
    (contDiff_thetaCutoff.differentiable (by simp)) _
  have hθ := hθ_d.hasDerivAt.comp x hq
  have ht := hasDerivAt_tTransport η x
  have hF := (hasDerivAt_fiberPotential η (tTransport_pos hη x) w).comp x ht
  exact ((hθ.mul hF).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ (WTransport_def η s w).symm)).congr_deriv
    (by dsimp only [Function.comp_apply]; ring)

private lemma hasDerivAt_fiberDelBar_WTransport {η : ℝ} (hη : 0 < η) (x : ℝ)
    (w : EllipticFiber) :
    HasDerivAt (fun s ↦ fiberDelBar (WTransport η s) w)
      (((deriv thetaCutoff (qTransport η x) * (-aParam η * chiCutoff (aParam η * x)) : ℝ) : ℂ) *
          fiberDelBar (fiberPotential η (tTransport η x)) w +
        (thetaCutoff (qTransport η x) : ℂ) *
          ((sigmaTransport η x * η * tTransport η x : ℝ) : ℂ) *
            fiberDelBar (heatKernel (tTransport η x)) w) x := by
  have hq := hasDerivAt_qTransport η x
  have hθ_d : DifferentiableAt ℝ thetaCutoff (qTransport η x) :=
    (contDiff_thetaCutoff.differentiable (by simp)) _
  have hθ := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hθ_d.hasDerivAt.comp x hq)
  have ht := hasDerivAt_tTransport η x
  have hF := (hasDerivAt_fiberDelBar_fiberPotential η (tTransport_pos hη x) w).scomp x ht
  refine ((hθ.mul hF).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ fiberDelBar_WTransport hη s w)).congr_deriv ?_
  dsimp only [Function.comp_apply]
  simp only [Complex.ofRealCLM_apply, Complex.real_smul, Complex.ofReal_mul]
  ring

private lemma differentiableAt_deriv_WTransport {η : ℝ} (hη : 0 < η) (x : ℝ) (w : EllipticFiber) :
    DifferentiableAt ℝ (fun s ↦ deriv (fun r ↦ WTransport η r w) s) x := by
  have hfun : (fun s ↦ deriv (fun r ↦ WTransport η r w) s) = fun s ↦
      deriv thetaCutoff (qTransport η s) * (-aParam η * chiCutoff (aParam η * s)) *
          fiberPotential η (tTransport η s) w +
        thetaCutoff (qTransport η s) *
          (sigmaTransport η s * η * tTransport η s * (heatKernel (tTransport η s) w - 1)) :=
    funext fun s ↦ (hasDerivAt_WTransport hη s w).deriv
  rw [hfun]
  have hdθ : DifferentiableAt ℝ (fun s ↦ deriv thetaCutoff (qTransport η s)) x :=
    ((contDiff_deriv_of_contDiff_top contDiff_thetaCutoff).differentiable (by simp) _).comp x
      ((contDiff_qTransport η).differentiable (by simp) x)
  have hax : Differentiable ℝ (fun s : ℝ ↦ aParam η * s) :=
    (differentiable_const (aParam η)).mul differentiable_id
  have hdchi : DifferentiableAt ℝ (fun s ↦ -aParam η * chiCutoff (aParam η * s)) x :=
    (((contDiff_chiCutoff.differentiable (by simp)).comp hax) x).const_mul (-aParam η)
  have hdF : DifferentiableAt ℝ (fun s ↦ fiberPotential η (tTransport η s) w) x :=
    ((hasDerivAt_fiberPotential η (tTransport_pos hη x) w).comp x
      (hasDerivAt_tTransport η x)).differentiableAt
  have hdθ0 : DifferentiableAt ℝ (fun s ↦ thetaCutoff (qTransport η s)) x :=
    (contDiff_thetaCutoff.differentiable (by simp) _).comp x
      ((contDiff_qTransport η).differentiable (by simp) x)
  have hdk : DifferentiableAt ℝ (fun s ↦ heatKernel (tTransport η s) w - 1) x :=
    ((hasDerivAt_heatKernel_time (tTransport_pos hη x) w).comp x
      (hasDerivAt_tTransport η x)).differentiableAt.sub_const 1
  exact ((hdθ.mul hdchi).mul hdF).add
    (hdθ0.mul ((((contDiff_sigmaTransport η).differentiable (by simp) x).const_mul _ |>.mul
      ((contDiff_tTransport η).differentiable (by simp) x)).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by simp only [Pi.mul_apply]; ring) |>.mul hdk))

theorem deriv_WTransport_eq_zero_of_nonpos {η x : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 10)
    (hx : x ≤ 0) (w : EllipticFiber) :
    deriv (fun s ↦ WTransport η s w) x = 0 := by
  have heq : Set.EqOn (fun s ↦ WTransport η s w) (fun _ ↦ fiberPotential η (epsParam η) w)
      (Set.Iic 0) :=
    fun s hs ↦ WTransport_eq_of_nonpos hη0 hη1 hs w
  rw [deriv_eqOn_Iic (hasDerivAt_WTransport hη0 x w).differentiableAt
    (differentiableAt_const _) heq hx, deriv_const]

theorem deriv_deriv_WTransport_eq_zero_of_nonpos {η x : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 10)
    (hx : x ≤ 0) (w : EllipticFiber) :
    deriv (fun s ↦ deriv (fun r ↦ WTransport η r w) s) x = 0 := by
  have heq : Set.EqOn (fun s ↦ deriv (fun r ↦ WTransport η r w) s) (fun _ ↦ (0 : ℝ))
      (Set.Iic 0) :=
    fun s hs ↦ deriv_WTransport_eq_zero_of_nonpos hη0 hη1 hs w
  rw [deriv_eqOn_Iic (differentiableAt_deriv_WTransport hη0 x w)
    (differentiableAt_const _) heq hx, deriv_const]

theorem deriv_fiberDelBar_WTransport_eq_zero_of_nonpos {η x : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 10)
    (hx : x ≤ 0) (w : EllipticFiber) :
    deriv (fun s ↦ fiberDelBar (WTransport η s) w) x = 0 := by
  have heq : Set.EqOn (fun s ↦ fiberDelBar (WTransport η s) w)
      (fun _ ↦ fiberDelBar (fiberPotential η (epsParam η)) w) (Set.Iic 0) := fun s hs ↦ by
    dsimp only
    rw [show WTransport η s = fun u ↦ fiberPotential η (epsParam η) u from
      funext fun u ↦ WTransport_eq_of_nonpos hη0 hη1 hs u]
  rw [deriv_eqOn_Iic (hasDerivAt_fiberDelBar_WTransport hη0 x w).differentiableAt
    (differentiableAt_const _) heq hx, deriv_const]

theorem QOp_WTransport_eq_of_nonpos {η x : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 10)
    (hx : x ≤ 0) (w : EllipticFiber) :
    QOp (WTransport η) x w =
      muCoord x - muCoord x ^ 2 / (1 + fiberLaplacian (WTransport η x) w) := by
  rw [QOp_def, deriv_deriv_WTransport_eq_zero_of_nonpos hη0 hη1 hx w,
    deriv_fiberDelBar_WTransport_eq_zero_of_nonpos hη0 hη1 hx w, zero_add, add_zero,
    Complex.norm_real, Real.norm_of_nonneg (muCoord_pos x).le]

theorem QOp_WTransport_pos_of_nonpos {η x : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 10)
    (hx : x ≤ 0) (w : EllipticFiber) : 0 < QOp (WTransport η) x w := by
  rw [QOp_WTransport_eq_of_nonpos hη0 hη1 hx w]
  have hμ0 := muCoord_pos x
  have hμ1 : muCoord x ≤ 1 / 2 := by
    rw [muCoord_def, div_le_iff₀ (by positivity)]
    linarith [Real.exp_le_one_iff.mpr hx]
  have hden := one_sub_lt_one_add_fiberLaplacian_WTransport hη0 x w
  have hdiv : muCoord x / (1 + fiberLaplacian (WTransport η x) w) < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  nlinarith [show muCoord x - muCoord x ^ 2 / (1 + fiberLaplacian (WTransport η x) w) =
    muCoord x * (1 - muCoord x / (1 + fiberLaplacian (WTransport η x) w)) by
      have : 1 + fiberLaplacian (WTransport η x) w ≠ 0 := by linarith
      field_simp]

theorem two_div_27_le_QOp_WTransport {η x : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 10)
    (hx : x ∈ Set.Icc (-2 : ℝ) (-1)) (w : EllipticFiber) :
    (2 / 27 : ℝ) ≤ QOp (WTransport η) x w := by
  rw [QOp_WTransport_eq_of_nonpos hη0 hη1 (hx.2.trans (by norm_num)) w]
  have hexp_m2 : (1 / 8 : ℝ) < Real.exp (-2) := by
    have he2 : Real.exp 2 < 8 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
    rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.exp_neg]
    exact one_div_lt_one_div_of_lt (Real.exp_pos 2) he2 |>.trans_eq (by ring)
  have hexp_m1 : Real.exp (-1) < 10 / 27 := by
    rw [Real.exp_neg, ← one_div, div_lt_div_iff₀ (Real.exp_pos 1) (by norm_num)]
    linarith [Real.exp_one_gt_d9]
  have hexp_x_lo : (1 / 8 : ℝ) < Real.exp x := hexp_m2.trans_le (Real.exp_le_exp.mpr hx.1)
  have hexp_x_hi : Real.exp x < 10 / 27 := (Real.exp_le_exp.mpr hx.2).trans_lt hexp_m1
  have hμ_lo : (1 / 9 : ℝ) < muCoord x := by
    rw [muCoord_def, lt_div_iff₀ (by positivity)]; linarith
  have hμ_hi : muCoord x < 3 / 10 := by
    rw [muCoord_def, div_lt_iff₀ (by positivity)]; linarith
  have hden : (9 / 10 : ℝ) < 1 + fiberLaplacian (WTransport η x) w :=
    lt_of_le_of_lt (by linarith) (one_sub_lt_one_add_fiberLaplacian_WTransport hη0 x w)
  have hdiv : muCoord x / (1 + fiberLaplacian (WTransport η x) w) < 1 / 3 := by
    rw [div_lt_iff₀ (by linarith)]; linarith
  have hfac : muCoord x - muCoord x ^ 2 / (1 + fiberLaplacian (WTransport η x) w) =
      muCoord x * (1 - muCoord x / (1 + fiberLaplacian (WTransport η x) w)) := by
    have : 1 + fiberLaplacian (WTransport η x) w ≠ 0 := by linarith
    field_simp
  rw [hfac]; nlinarith

theorem deriv_WTransport_eq_zero_of_ge_xStar {η x : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 10)
    (hx : xStarParam η ≤ x) (w : EllipticFiber) :
    deriv (fun s ↦ WTransport η s w) x = 0 := by
  have heq : Set.EqOn (fun s ↦ WTransport η s w) (fun _ ↦ (0 : ℝ)) (Set.Ici (xStarParam η)) :=
    fun s hs ↦ WTransport_eq_zero_of_ge_xStar hη0 hη1 hs w
  rw [deriv_eqOn_Ici (hasDerivAt_WTransport hη0 x w).differentiableAt
    (differentiableAt_const _) heq hx, deriv_const]

theorem deriv_deriv_WTransport_eq_zero_of_ge_xStar {η x : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 10)
    (hx : xStarParam η ≤ x) (w : EllipticFiber) :
    deriv (fun s ↦ deriv (fun r ↦ WTransport η r w) s) x = 0 := by
  have heq : Set.EqOn (fun s ↦ deriv (fun r ↦ WTransport η r w) s) (fun _ ↦ (0 : ℝ))
      (Set.Ici (xStarParam η)) :=
    fun s hs ↦ deriv_WTransport_eq_zero_of_ge_xStar hη0 hη1 hs w
  rw [deriv_eqOn_Ici (differentiableAt_deriv_WTransport hη0 x w)
    (differentiableAt_const _) heq hx, deriv_const]

theorem deriv_fiberDelBar_WTransport_eq_zero_of_ge_xStar {η x : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 10)
    (hx : xStarParam η ≤ x) (w : EllipticFiber) :
    deriv (fun s ↦ fiberDelBar (WTransport η s) w) x = 0 := by
  have heq : Set.EqOn (fun s ↦ fiberDelBar (WTransport η s) w) (fun _ ↦ (0 : ℂ))
      (Set.Ici (xStarParam η)) := fun s hs ↦ by
    have h0 : (fun z : ℂ ↦ WTransport η s (ellipticProj z)) = fun _ ↦ (0 : ℝ) :=
      funext fun u ↦ WTransport_eq_zero_of_ge_xStar hη0 hη1 hs (ellipticProj u)
    induction w using Quotient.inductionOn with | h z =>
    dsimp only
    rw [fiberDelBar_def, fiberDerivRe_ellipticProj, fiberDerivIm_ellipticProj, h0]
    simp
  rw [deriv_eqOn_Ici (hasDerivAt_fiberDelBar_WTransport hη0 x w).differentiableAt
    (differentiableAt_const _) heq hx, deriv_const]

theorem QOp_WTransport_pos_of_ge_xStar {η x : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 10)
    (hx : xStarParam η ≤ x) (w : EllipticFiber) : 0 < QOp (WTransport η) x w := by
  have hθ0 : thetaCutoff (qTransport η x) = 0 := thetaCutoff_eq_zero_of_nonpos
    (by rw [← qTransport_xStarParam hη0 hη1]; exact antitone_qTransport hη0 hx)
  rw [QOp_def, deriv_deriv_WTransport_eq_zero_of_ge_xStar hη0 hη1 hx w,
    deriv_fiberDelBar_WTransport_eq_zero_of_ge_xStar hη0 hη1 hx w,
    fiberLaplacian_WTransport hη0 x w, hθ0, zero_mul, add_zero, add_zero, div_one,
    zero_add, Complex.norm_real, Real.norm_of_nonneg (muCoord_pos x).le]
  have h1 := muCoord_pos x
  have h2 := sub_pos.mpr (muCoord_lt_one x)
  nlinarith

/-- First derivative formula for `WTransport` on `x ≤ bParam η`. -/
theorem deriv_WTransport_eq_of_le_bParam {η x : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 10)
    (hx : x ≤ bParam η) (w : EllipticFiber) :
    deriv (fun s ↦ WTransport η s w) x =
      sigmaTransport η x * η * tTransport η x * (heatKernel (tTransport η x) w - 1) := by
  have hq : 1 ≤ qTransport η x := by
    rw [← qTransport_bParam hη0 hη1]; exact antitone_qTransport hη0 hx
  have hθ : thetaCutoff (qTransport η x) = 1 := thetaCutoff_eq_one_of_one_le hq
  have hdθ : deriv thetaCutoff (qTransport η x) = 0 := deriv_chiCutoff_eq_zero_of_eq_one hθ
  rw [(hasDerivAt_WTransport hη0 x w).deriv, hdθ, hθ]; ring

private lemma deriv_fiberDelBar_WTransport_eq_of_le_bParam {η x : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1 / 10) (hx : x ≤ bParam η) (w : EllipticFiber) :
    deriv (fun s ↦ fiberDelBar (WTransport η s) w) x =
      ((sigmaTransport η x * η * tTransport η x : ℝ) : ℂ) *
        fiberDelBar (heatKernel (tTransport η x)) w := by
  have hq : 1 ≤ qTransport η x := by
    rw [← qTransport_bParam hη0 hη1]; exact antitone_qTransport hη0 hx
  have hθ : thetaCutoff (qTransport η x) = 1 := thetaCutoff_eq_one_of_one_le hq
  have hdθ : deriv thetaCutoff (qTransport η x) = 0 := deriv_chiCutoff_eq_zero_of_eq_one hθ
  rw [(hasDerivAt_fiberDelBar_WTransport hη0 x w).deriv, hdθ, hθ]; simp

private lemma deriv_deriv_WTransport_eq_of_le_bParam {η x : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 10)
    (hx : x ≤ bParam η) (w : EllipticFiber) :
    deriv (fun s ↦ deriv (fun r ↦ WTransport η r w) s) x =
      (deriv (sigmaTransport η) x + sigmaTransport η x ^ 2) *
          (η * tTransport η x * (heatKernel (tTransport η x) w - 1)) +
        sigmaTransport η x ^ 2 * tTransport η x ^ 2 *
          (η * fiberLaplacian (heatKernel (tTransport η x)) w) := by
  let g : ℝ → ℝ := fun s ↦
    sigmaTransport η s * (η * tTransport η s * (heatKernel (tTransport η s) w - 1))
  have hg : HasDerivAt g
      ((deriv (sigmaTransport η) x + sigmaTransport η x ^ 2) *
          (η * tTransport η x * (heatKernel (tTransport η x) w - 1)) +
        sigmaTransport η x ^ 2 * tTransport η x ^ 2 *
          (η * fiberLaplacian (heatKernel (tTransport η x)) w)) x := by
    have hσ := ((contDiff_sigmaTransport η).differentiable (by simp) x).hasDerivAt
    have ht := hasDerivAt_tTransport η x
    have hk := ((hasDerivAt_heatKernel_time (tTransport_pos hη0 x) w).comp x ht).sub_const 1
    have hfac := ((ht.const_mul η).mul hk)
    exact (hσ.mul hfac).congr_deriv (by dsimp only [Pi.mul_apply, Function.comp_apply]; ring)
  have heq : Set.EqOn (fun s ↦ deriv (fun r ↦ WTransport η r w) s) g (Set.Iic (bParam η)) :=
    fun s hs ↦ by
      dsimp only
      rw [deriv_WTransport_eq_of_le_bParam hη0 hη1 hs w]; dsimp only [g]; ring
  rw [deriv_eqOn_Iic (differentiableAt_deriv_WTransport hη0 x w) hg.differentiableAt heq hx,
    hg.deriv]

/-- Exact algebraic identity `\eqref{eq:direct-Q-identity}` on `x ≤ bParam η`. -/
theorem QOp_WTransport_eq_on_Iic {η x : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 10)
    (hx : x ≤ bParam η) (w : EllipticFiber) :
    let t := tTransport η x
    let h := η * heatKernel t w
    let σ := sigmaTransport η x
    let μ := muCoord x
    let ζ := (σ / μ : ℂ) * ((t : ℂ) * fiberDelBar (fun u ↦ Real.log (heatKernel t u)) w)
    QOp (WTransport η) x w =
      σ ^ 2 * t * (h * (1 + t * fiberLaplacian (fun u ↦ Real.log (heatKernel t u)) w) - η) +
        deriv (sigmaTransport η) x * t * (h - η) + μ * (1 - μ) - μ ^ 2 * η / (1 - η) +
        (μ ^ 2 * (1 - η) * h / (1 - η + h)) * ‖ζ - ((1 - η : ℂ)⁻¹)‖ ^ 2 := by
  dsimp only
  set t := tTransport η x
  set h := η * heatKernel t w
  set σ := sigmaTransport η x
  set μ := muCoord x
  set g : ℂ := fiberDelBar (fun u ↦ Real.log (heatKernel t u)) w
  set L : ℝ := fiberLaplacian (fun u ↦ Real.log (heatKernel t u)) w
  set ζ : ℂ := (σ / μ : ℂ) * ((t : ℂ) * g)
  have ht : 0 < t := tTransport_pos hη0 x
  have h1m : 0 < 1 - η := by linarith
  have hk_pos : 0 < heatKernel t w := heatKernel_pos ht w
  have hh_nn : 0 ≤ h := by positivity
  have h1mh : 0 < 1 - η + h := by linarith
  have hμ : 0 < μ := muCoord_pos x
  have hq : 1 ≤ qTransport η x := by
    rw [← qTransport_bParam hη0 hη1]; exact antitone_qTransport hη0 hx
  have hθ : thetaCutoff (qTransport η x) = 1 := thetaCutoff_eq_one_of_one_le hq
  have hW_ww : 1 + fiberLaplacian (WTransport η x) w = 1 - η + h := by
    rw [fiberLaplacian_WTransport hη0 x w, hθ, one_mul, fiberLaplacian_fiberPotential η ht w]
    dsimp only [h]; ring
  have hW_xw : deriv (fun s ↦ fiberDelBar (WTransport η s) w) x =
      ((σ * t * h : ℝ) : ℂ) * g := by
    rw [deriv_fiberDelBar_WTransport_eq_of_le_bParam hη0 hη1 hx w,
      fiberDelBar_heatKernel_eq_mul_log ht w]
    dsimp only [σ, t, h, g]; push_cast; ring
  have hW_xx : deriv (fun s ↦ deriv (fun r ↦ WTransport η r w) s) x =
      (deriv (sigmaTransport η) x + σ ^ 2) * t * (h - η) +
        σ ^ 2 * t ^ 2 * h * (L + ‖g‖ ^ 2) := by
    rw [deriv_deriv_WTransport_eq_of_le_bParam hη0 hη1 hx w,
      fiberLaplacian_heatKernel_eq_mul_log ht w]
    dsimp only [σ, t, h, L, g]; ring
  have hmu_ζ : (μ : ℂ) + ((σ * t * h : ℝ) : ℂ) * g = (μ : ℂ) * (1 + (h : ℂ) * ζ) := by
    have hμ0 : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ.ne'
    dsimp only [ζ]; push_cast; field_simp
  have hnorm_alg :
      σ ^ 2 * t ^ 2 * h * ‖g‖ ^ 2 - μ ^ 2 * ‖1 + (h : ℂ) * ζ‖ ^ 2 / (1 - η + h) =
        -(μ ^ 2 / (1 - η)) +
          (μ ^ 2 * (1 - η) * h / (1 - η + h)) * ‖ζ - ((1 - η : ℂ)⁻¹)‖ ^ 2 := by
    have hζ_norm : σ ^ 2 * t ^ 2 * ‖g‖ ^ 2 = μ ^ 2 * ‖ζ‖ ^ 2 := by
      have : ((σ * t : ℝ) : ℂ) * g = (μ : ℂ) * ζ := by
        have hμ0 : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ.ne'
        dsimp only [ζ]; push_cast; field_simp
      have hn := congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) this
      simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hμ.le, mul_pow] at hn
      rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at hn
      exact hn
    rw [show σ ^ 2 * t ^ 2 * h * ‖g‖ ^ 2 = (σ ^ 2 * t ^ 2 * ‖g‖ ^ 2) * h by ring, hζ_norm]
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.one_re, Complex.one_im, Complex.inv_re, Complex.inv_im]
    have h1m0 : 1 - η ≠ 0 := h1m.ne'
    have h1mh0 : 1 - η + h ≠ 0 := h1mh.ne'
    field_simp
    ring
  rw [QOp_def, hW_xx, hW_xw, hW_ww, hmu_ζ, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hμ.le, mul_pow]
  have h1m0 : 1 - η ≠ 0 := h1m.ne'
  have h1mh0 : 1 - η + h ≠ 0 := h1mh.ne'
  change (deriv (sigmaTransport η) x + σ ^ 2) * t * (h - η) +
      σ ^ 2 * t ^ 2 * h * (L + ‖g‖ ^ 2) + μ -
      μ ^ 2 * ‖1 + (h : ℂ) * ζ‖ ^ 2 / (1 - η + h) =
    σ ^ 2 * t * (h * (1 + t * L) - η) + deriv (sigmaTransport η) x * t * (h - η) +
      μ * (1 - μ) - μ ^ 2 * η / (1 - η) +
      μ ^ 2 * (1 - η) * h / (1 - η + h) * ‖ζ - ((1 - η : ℂ)⁻¹)‖ ^ 2
  have heq : (deriv (sigmaTransport η) x + σ ^ 2) * t * (h - η) + σ ^ 2 * t ^ 2 * h * L + μ +
      (σ ^ 2 * t ^ 2 * h * ‖g‖ ^ 2 - μ ^ 2 * ‖1 + (h : ℂ) * ζ‖ ^ 2 / (1 - η + h)) =
    σ ^ 2 * t * (h * (1 + t * L) - η) + deriv (sigmaTransport η) x * t * (h - η) +
      μ * (1 - μ) - μ ^ 2 * η / (1 - η) +
      μ ^ 2 * (1 - η) * h / (1 - η + h) * ‖ζ - ((1 - η : ℂ)⁻¹)‖ ^ 2 := by
    rw [hnorm_alg]; field_simp; ring
  linear_combination heq

private lemma deriv_chiCutoff_nonneg (s : ℝ) : 0 ≤ deriv chiCutoff s := by
  by_contra hlt
  push Not at hlt
  have hε : 0 < (-deriv chiCutoff s) / 2 := by linarith
  have ho := ((contDiff_chiCutoff.differentiable (by simp) s).hasDerivAt.isLittleO).bound hε
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp ho
  let y : ℝ := s + δ / 2
  have hy_dist : dist y s < δ := by
    rw [Real.dist_eq, show y - s = δ / 2 by ring, abs_of_pos (half_pos hδ)]
    linarith
  have hbd := hball hy_dist
  have hmono : 0 ≤ chiCutoff y - chiCutoff s :=
    sub_nonneg.mpr (monotone_chiCutoff (by dsimp [y]; linarith))
  have hy_sub : y - s = δ / 2 := by dsimp [y]; ring
  rw [hy_sub, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (half_pos hδ)] at hbd
  have hnonneg : 0 ≤ chiCutoff y - chiCutoff s - δ / 2 * deriv chiCutoff s := by
    nlinarith
  rw [abs_of_nonneg hnonneg] at hbd
  nlinarith

private lemma sigmaTransport_sq_mul_tTransport_le {η x : ℝ} (hη0 : 0 < η) (hη100 : η < 1 / 100)
    (hx : x ∈ Set.Icc 0 (aParam η)⁻¹) (ht_poly : tTransport η x ≤ 256 * η ^ 8) :
    sigmaTransport η x ^ 2 * tTransport η x ≤ η ^ 2 := by
  have hη1 : η < 1 / 10 := by linarith
  have hq_hi : qTransport η x ≤ qZeroParam η := by
    rw [← qTransport_eq_of_nonpos hη0 le_rfl]; exact antitone_qTransport hη0 hx.1
  have hq0_sq_lt : qZeroParam η ^ 2 < 2 * (η ^ 2)⁻¹ * Real.log (1 / η) := by
    rw [sq_qZeroParam hη0 hη1, log_inv_mul_epsParam_eq hη0]
    have hinv1 : (1 : ℝ) < (η ^ 2)⁻¹ := by
      rw [one_lt_inv₀ (sq_pos_of_pos hη0)]; nlinarith
    nlinarith [log_inv_gt_two hη0 hη1]
  have hlog_bd : Real.log (1 / η) ≤ 1 / η := by
    have h := Real.log_le_sub_one_of_pos (one_div_pos.mpr hη0)
    linarith
  have hq_inv : qTransport η (aParam η)⁻¹ = qZeroParam η - 1 / 2 := by
    rw [qTransport_eq_of_ge_inv hη0 le_rfl, mul_inv_cancel₀ (aParam_pos hη0).ne']; ring
  have hq_lo : qZeroParam η - 1 / 2 ≤ qTransport η x := by
    rw [← hq_inv]; exact antitone_qTransport hη0 hx.2
  have hq0 := ten_lt_qZeroParam hη0 hη1
  have hq_nn : 0 ≤ qTransport η x := by linarith
  have hchi1 : chiCutoff (aParam η * x) ≤ 1 := chiCutoff_le_one _
  have hchi0 : 0 ≤ chiCutoff (aParam η * x) := chiCutoff_nonneg _
  have h1 : sigmaTransport η x ≤ 2 * aParam η * qZeroParam η := by
    rw [sigmaTransport_def]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hq_hi (by positivity [aParam_pos hη0]))
      hchi1 hchi0 (by positivity [aParam_pos hη0])).trans_eq (mul_one _)
  have hσ_nn : 0 ≤ sigmaTransport η x := by
    rw [sigmaTransport_def]; positivity [aParam_pos hη0]
  have hσ_abs : sigmaTransport η x ^ 2 ≤ 4 * kappaTransport * η⁻¹ * (η ^ 2)⁻¹ * η⁻¹ := by
    calc sigmaTransport η x ^ 2
        ≤ (2 * aParam η * qZeroParam η) ^ 2 := pow_le_pow_left₀ hσ_nn h1 2
      _ = 2 * kappaTransport * η⁻¹ * qZeroParam η ^ 2 := by
          rw [mul_pow, mul_pow, sq_aParam hη0]; field_simp
      _ ≤ 2 * kappaTransport * η⁻¹ * (2 * (η ^ 2)⁻¹ * Real.log (1 / η)) :=
          mul_le_mul_of_nonneg_left hq0_sq_lt.le (by positivity [kappaTransport_pos])
      _ ≤ 2 * kappaTransport * η⁻¹ * (2 * (η ^ 2)⁻¹ * (1 / η)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_bd (by positivity))
            (by positivity [kappaTransport_pos])
      _ = 4 * kappaTransport * η⁻¹ * (η ^ 2)⁻¹ * η⁻¹ := by rw [one_div]; ring
  have hκ1 : kappaTransport ≤ 1 / 400 := by
    rw [kappaTransport]; exact div_le_div_of_nonneg_left zero_le_one (by norm_num)
      (by linarith [one_le_heatLocConst])
  have hη2_100 : η ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ hη0.le hη100.le 2
  have ht_pos : 0 < tTransport η x := tTransport_pos hη0 x
  calc sigmaTransport η x ^ 2 * tTransport η x
      ≤ (4 * kappaTransport * η⁻¹ * (η ^ 2)⁻¹ * η⁻¹) * (256 * η ^ 8) :=
        mul_le_mul hσ_abs ht_poly ht_pos.le (by positivity [kappaTransport_pos])
    _ = (1024 * kappaTransport * η ^ 2) * η ^ 2 := by field_simp; ring
    _ ≤ (1024 * (1 / 400) * (1 / 100) ^ 2) * η ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg η)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hκ1 (by norm_num)) hη2_100 (sq_nonneg η)
          (by norm_num)
    _ ≤ η ^ 2 := mul_le_of_le_one_left (sq_nonneg η) (by norm_num)

private lemma qZeroParam_tTransport_bounds {η x : ℝ} (hη0 : 0 < η) (hη100 : η < 1 / 100)
    (hx : x ∈ Set.Icc 0 (aParam η)⁻¹) :
    qZeroParam η < (η ^ 2)⁻¹ ∧ qZeroParam η ≤ 2 * η ^ (-2 : ℤ) ∧
      tTransport η x ≤ 256 * η ^ 8 ∧ tTransport η x < 1 := by
  have hη1 : η < 1 / 10 := by linarith
  have hlog_inv : 2 < Real.log (1 / η) := log_inv_gt_two hη0 hη1
  have hq0 := ten_lt_qZeroParam hη0 hη1
  have hq_hi : qTransport η x ≤ qZeroParam η := by
    rw [← qTransport_eq_of_nonpos hη0 le_rfl]; exact antitone_qTransport hη0 hx.1
  have hq_inv : qTransport η (aParam η)⁻¹ = qZeroParam η - 1 / 2 := by
    rw [qTransport_eq_of_ge_inv hη0 le_rfl, mul_inv_cancel₀ (aParam_pos hη0).ne']; ring
  have hq_lo : qZeroParam η - 1 / 2 ≤ qTransport η x := by
    rw [← hq_inv]; exact antitone_qTransport hη0 hx.2
  have hq0_sq_lt : qZeroParam η ^ 2 < 2 * (η ^ 2)⁻¹ * Real.log (1 / η) := by
    rw [sq_qZeroParam hη0 hη1, log_inv_mul_epsParam_eq hη0]
    have hinv1 : (1 : ℝ) < (η ^ 2)⁻¹ := by
      rw [one_lt_inv₀ (sq_pos_of_pos hη0)]; nlinarith
    exact mul_lt_mul_of_pos_right (by linarith) (by linarith [hlog_inv])
  have hlog_bd : Real.log (1 / η) ≤ 1 / η := by
    have h := Real.log_le_sub_one_of_pos (one_div_pos.mpr hη0)
    linarith
  have hq0_lt_inv2 : qZeroParam η < (η ^ 2)⁻¹ := by
    have hsq : qZeroParam η ^ 2 < ((η ^ 2)⁻¹) ^ 2 := by
      have h2inv : 2 * (1 / η) < (η ^ 2)⁻¹ := by
        rw [one_div, inv_eq_one_div, inv_eq_one_div, mul_one_div,
          div_lt_div_iff₀ hη0 (sq_pos_of_pos hη0)]
        nlinarith
      calc qZeroParam η ^ 2
          < 2 * (η ^ 2)⁻¹ * Real.log (1 / η) := hq0_sq_lt
        _ ≤ 2 * (η ^ 2)⁻¹ * (1 / η) :=
            mul_le_mul_of_nonneg_left hlog_bd (by positivity)
        _ = (η ^ 2)⁻¹ * (2 * (1 / η)) := by ring
        _ < (η ^ 2)⁻¹ * (η ^ 2)⁻¹ :=
            mul_lt_mul_of_pos_left h2inv (inv_pos.mpr (sq_pos_of_pos hη0))
        _ = ((η ^ 2)⁻¹) ^ 2 := (sq _).symm
    have hq_nn : 0 ≤ qZeroParam η := Real.sqrt_nonneg _
    by_contra h; push Not at h
    exact not_lt_of_ge (pow_le_pow_left₀ (inv_nonneg.mpr (sq_nonneg η)) h 2) hsq
  have ht_exp : tTransport η x ≤ Real.exp (-(η ^ 2)⁻¹) := by
    have hq_sq : qZeroParam η ^ 2 - qZeroParam η ≤ qTransport η x ^ 2 := by nlinarith
    have hexp_arg : Real.log η⁻¹ + -(qTransport η x ^ 2) ≤ -(η ^ 2)⁻¹ := by
      have hlog_eq : Real.log η⁻¹ - qZeroParam η ^ 2 = -(η ^ 2)⁻¹ * Real.log η⁻¹ := by
        rw [← one_div, sq_qZeroParam hη0 hη1, log_inv_mul_epsParam_eq hη0]; ring
      have hlog_ge2 : 2 < Real.log η⁻¹ := by rwa [← one_div]
      have h1 : 2 * (η ^ 2)⁻¹ ≤ (η ^ 2)⁻¹ * Real.log η⁻¹ := by
        rw [mul_comm (η ^ 2)⁻¹]
        exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr (sq_nonneg η))
      linarith
    rw [tTransport_def, ← Real.exp_log (inv_pos.mpr hη0), ← Real.exp_add]
    exact Real.exp_le_exp.mpr hexp_arg
  have ht_poly : tTransport η x ≤ 256 * η ^ 8 := by
    have hexp_bd : Real.exp (-(η ^ 2)⁻¹) ≤ 256 * η ^ 8 := by
      have hy : (0 : ℝ) ≤ (η ^ 2)⁻¹ / 4 := by positivity
      have hadd := Real.add_one_le_exp ((η ^ 2)⁻¹ / 4)
      have h1 := pow_le_pow_left₀ hy (by linarith : (η ^ 2)⁻¹ / 4 ≤ Real.exp ((η ^ 2)⁻¹ / 4)) 4
      have hexp_mul : Real.exp ((η ^ 2)⁻¹ / 4) ^ 4 = Real.exp (η ^ 2)⁻¹ := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rw [hexp_mul] at h1
      rw [Real.exp_neg]
      have hpos_pow : 0 < ((η ^ 2)⁻¹ / 4) ^ 4 := by positivity
      exact (inv_anti₀ hpos_pow h1).trans_eq (by field_simp; ring)
    exact ht_exp.trans hexp_bd
  have ht1 : tTransport η x < 1 := by
    have hη8 : η ^ 8 ≤ (1 / 100 : ℝ) ^ 8 := pow_le_pow_left₀ hη0.le hη100.le 8
    have hc : (256 : ℝ) * (1 / 100 : ℝ) ^ 8 < 1 := by norm_num
    linarith
  have hq0_le_2 : qZeroParam η ≤ 2 * η ^ (-2 : ℤ) := by
    have hinv_le : η⁻¹ ≤ (η ^ 2)⁻¹ := by
      rw [inv_le_inv₀ hη0 (sq_pos_of_pos hη0)]
      nlinarith
    have hsq : qZeroParam η ^ 2 ≤ (2 * η ^ (-2 : ℤ)) ^ 2 := by
      calc qZeroParam η ^ 2
          ≤ 2 * (η ^ 2)⁻¹ * (1 / η) :=
              (mul_le_mul_of_nonneg_left hlog_bd (by positivity)).trans' hq0_sq_lt.le
        _ = 2 * η⁻¹ * (η ^ 2)⁻¹ := by rw [one_div]; ring
        _ ≤ 2 * (η ^ 2)⁻¹ * (η ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_le zero_le_two)
              (inv_nonneg.mpr (sq_nonneg η))
        _ = 2 * ((η ^ 2)⁻¹ * (η ^ 2)⁻¹) := mul_assoc _ _ _
        _ ≤ 4 * ((η ^ 2)⁻¹ * (η ^ 2)⁻¹) :=
            mul_le_mul_of_nonneg_right (by norm_num)
              (mul_nonneg (inv_nonneg.mpr (sq_nonneg η)) (inv_nonneg.mpr (sq_nonneg η)))
        _ = (2 * η ^ (-2 : ℤ)) ^ 2 := by rw [zpow_neg, zpow_ofNat]; ring
    have hq_nn : 0 ≤ qZeroParam η := Real.sqrt_nonneg _
    by_contra h; push Not at h
    exact not_lt_of_ge hsq (pow_lt_pow_left₀ h (by positivity) two_ne_zero)
  exact ⟨hq0_lt_inv2, hq0_le_2, ht_poly, ht1⟩

private lemma negPart_QOp_WTransport_le_of_chi_eq_zero {η x : ℝ} (hη0 : 0 < η)
    (hη100 : η < 1 / 100) (hηk : η < kappaTransport / 8) (hx : x ∈ Set.Icc 0 (aParam η)⁻¹)
    (hxb : x ≤ bParam η) (hchi : chiCutoff (aParam η * x) = 0) (w : EllipticFiber) :
    max (-(QOp (WTransport η) x w)) 0 ≤ 5 * η := by
  have hη1 : η < 1 / 10 := by linarith
  have ht_pos : 0 < tTransport η x := tTransport_pos hη0 x
  have hσ0 : sigmaTransport η x = 0 := by rw [sigmaTransport_def, hchi, mul_zero]
  have hdchi0 : deriv chiCutoff (aParam η * x) = 0 := deriv_chiCutoff_eq_zero_of_eq_zero hchi
  have hdσ0 : deriv (sigmaTransport η) x = 0 := by
    rw [(hasDerivAt_sigmaTransport hη0 x).deriv, hchi, hdchi0]; simp
  have hax_le : x ≤ 1 / 2 := by
    have ha2 : 2 ≤ aParam η := by
      rw [aParam, Real.le_sqrt (by norm_num) (by positivity [kappaTransport_pos])]
      rw [le_div_iff₀ (by positivity)]; linarith
    calc x ≤ (aParam η)⁻¹ := hx.2
      _ ≤ (2 : ℝ)⁻¹ := inv_anti₀ zero_lt_two ha2
      _ = 1 / 2 := by norm_num
  have hexp_lt : Real.exp x < 2 := by
    have h12 : Real.exp (1 / 2 : ℝ) < 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num
        exact Real.exp_one_lt_three.trans (by norm_num)
      by_contra h; push Not at h
      exact not_lt_of_ge (pow_le_pow_left₀ zero_le_two h 2) hsq
    exact (Real.exp_le_exp.mpr hax_le).trans_lt h12
  have hμ_lt : muCoord x < 1 - η := by
    have : muCoord x < 2 / 3 := by
      rw [muCoord_def, div_lt_iff₀ (by positivity)]; linarith
    linarith
  have hQ : QOp (WTransport η) x w =
      muCoord x * (1 - muCoord x / (1 - η + η * heatKernel (tTransport η x) w)) := by
    rw [QOp_WTransport_eq_on_Iic hη0 hη1 hxb w, hσ0, hdσ0]
    have h1m0 : 1 - η ≠ 0 := by linarith
    have hk := heatKernel_pos ht_pos w
    have h1mh0 : 1 - η + η * heatKernel (tTransport η x) w ≠ 0 :=
      ne_of_gt (by nlinarith [mul_pos hη0 hk])
    have hnorm : ‖(((0 : ℝ) : ℂ) / (muCoord x : ℂ)) * ((tTransport η x : ℂ) *
          fiberDelBar (fun u ↦ Real.log (heatKernel (tTransport η x) u)) w) -
        ((1 - η : ℂ)⁻¹)‖ ^ 2 = (1 - η)⁻¹ ^ 2 := by
      rw [Complex.ofReal_zero, zero_div, zero_mul, zero_sub, norm_neg, norm_inv,
        show (1 - (η : ℂ)) = ((1 - η : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ 1 - η)]
    rw [hnorm]
    simp only [zero_pow two_ne_zero, zero_mul, zero_add]
    field_simp; ring
  have hQpos : 0 < QOp (WTransport η) x w := by
    rw [hQ]
    have hh0 : 0 < η * heatKernel (tTransport η x) w := mul_pos hη0 (heatKernel_pos ht_pos w)
    have hdiv : muCoord x / (1 - η + η * heatKernel (tTransport η x) w) < 1 := by
      rw [div_lt_one (by linarith)]; linarith
    exact mul_pos (muCoord_pos x) (sub_pos.mpr hdiv)
  rw [max_eq_right (neg_nonpos.mpr hQpos.le)]
  positivity

private lemma negPart_QOp_WTransport_chi_term_le {M_chi : ℝ} (hM_pos : 0 < M_chi)
    (hM_bd : ∀ s : ℝ, |deriv chiCutoff s| ≤ M_chi) {η x : ℝ} (hη0 : 0 < η) (hη100 : η < 1 / 100)
    (hηM : η < 1 / (512 * M_chi * kappaTransport + 10)) (hx : x ∈ Set.Icc 0 (aParam η)⁻¹)
    (ht_poly : tTransport η x ≤ 256 * η ^ 8) (hq0_le_2 : qZeroParam η ≤ 2 * η ^ (-2 : ℤ))
    (w : EllipticFiber) :
    -η ≤ (kappaTransport / η * qTransport η x * deriv chiCutoff (aParam η * x)) *
      tTransport η x * (η * heatKernel (tTransport η x) w - η) := by
  have hη1 : η < 1 / 10 := by linarith
  have hκ := kappaTransport_pos
  have ht_pos : 0 < tTransport η x := tTransport_pos hη0 x
  have hq_hi : qTransport η x ≤ qZeroParam η := by
    rw [← qTransport_eq_of_nonpos hη0 le_rfl]; exact antitone_qTransport hη0 hx.1
  have hq_inv : qTransport η (aParam η)⁻¹ = qZeroParam η - 1 / 2 := by
    rw [qTransport_eq_of_ge_inv hη0 le_rfl, mul_inv_cancel₀ (aParam_pos hη0).ne']; ring
  have hq_lo : qZeroParam η - 1 / 2 ≤ qTransport η x := by
    rw [← hq_inv]; exact antitone_qTransport hη0 hx.2
  have hq0_nn : 0 ≤ qZeroParam η := by linarith [ten_lt_qZeroParam hη0 hη1]
  have hq_nn : 0 ≤ qTransport η x := by linarith [ten_lt_qZeroParam hη0 hη1]
  have hdchi_nn : 0 ≤ deriv chiCutoff (aParam η * x) := deriv_chiCutoff_nonneg _
  have hdchi_le : deriv chiCutoff (aParam η * x) ≤ M_chi :=
    (abs_le.mp (hM_bd (aParam η * x))).2
  have hcoef_nn : 0 ≤ kappaTransport * qTransport η x * deriv chiCutoff (aParam η * x) *
      tTransport η x := by positivity
  have hk_ge : -(kappaTransport * qTransport η x * deriv chiCutoff (aParam η * x) *
      tTransport η x) ≤
      (kappaTransport / η * qTransport η x * deriv chiCutoff (aParam η * x)) *
        tTransport η x * (η * heatKernel (tTransport η x) w - η) := by
    rw [show (kappaTransport / η * qTransport η x * deriv chiCutoff (aParam η * x)) *
        tTransport η x * (η * heatKernel (tTransport η x) w - η) =
        (kappaTransport * qTransport η x * deriv chiCutoff (aParam η * x) *
          tTransport η x) * (heatKernel (tTransport η x) w - 1) by field_simp]
    linarith [mul_le_mul_of_nonneg_left
      (by linarith [heatKernel_pos ht_pos w] : -1 ≤ heatKernel (tTransport η x) w - 1) hcoef_nn]
  have hbd_η : kappaTransport * qTransport η x * deriv chiCutoff (aParam η * x) *
      tTransport η x ≤ η := by
    have hM_mul : 512 * M_chi * kappaTransport * η ≤ 1 := by
      linarith [(lt_div_iff₀ (by positivity : 0 < 512 * M_chi * kappaTransport + 10)).mp hηM]
    have hη6_le : η ^ 6 ≤ η ^ 2 :=
      (mul_le_of_le_one_left (sq_nonneg η)
        (pow_le_one₀ hη0.le (by linarith : η ≤ 1) : η ^ 4 ≤ 1)).trans_eq' (by ring)
    calc kappaTransport * qTransport η x * deriv chiCutoff (aParam η * x) * tTransport η x
        ≤ kappaTransport * qZeroParam η * M_chi * (256 * η ^ 8) :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hq_hi hκ.le) hdchi_le
            hdchi_nn (by positivity)) ht_poly ht_pos.le (by positivity)
      _ ≤ kappaTransport * (2 * η ^ (-2 : ℤ)) * M_chi * (256 * η ^ 8) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hq0_le_2 hκ.le) hM_pos.le) (by positivity)
      _ = 512 * M_chi * kappaTransport * η ^ 6 := by rw [zpow_neg, zpow_ofNat]; field_simp; ring
      _ ≤ 512 * M_chi * kappaTransport * η ^ 2 := mul_le_mul_of_nonneg_left hη6_le (by positivity)
      _ = (512 * M_chi * kappaTransport * η) * η := by ring
      _ ≤ 1 * η := mul_le_mul_of_nonneg_right hM_mul hη0.le
      _ = η := one_mul η
  linarith

/-- Region `[0, a_η⁻¹]` bound on `[Q[W_η]]_-`. -/
theorem exists_negPart_QOp_WTransport_le_on_Icc_zero_inv_a :
    ∃ C₀ > 0, ∃ η₀ ∈ Set.Ioo (0 : ℝ) (1 / 10),
      ∀ η ∈ Set.Ioo 0 η₀, ∀ x ∈ Set.Icc 0 (aParam η)⁻¹, ∀ w : EllipticFiber,
        max (-(QOp (WTransport η) x w)) 0 ≤ C₀ * η := by
  obtain ⟨M_chi, hM_pos, hM_bd⟩ := exists_bound_deriv_chiCutoff
  set C_tr := heatTransConstOut
  have hC_tr : 0 < C_tr := heatTransConstOut_pos
  refine ⟨5, by norm_num,
    min (kappaTransport / 8)
      (min (1 / 100) (min (1 / (512 * M_chi * kappaTransport + 10))
        (1 / (C_tr ^ 2 * kappaTransport + 10)))),
    ⟨by positivity [kappaTransport_pos],
      lt_of_le_of_lt (min_le_right _ _) (lt_of_le_of_lt (min_le_left _ _) (by norm_num))⟩,
    fun η ⟨hη0, hη_ub⟩ x ⟨hx0, hx_ub⟩ w ↦ ?_⟩
  have hη1 : η < 1 / 10 := lt_trans hη_ub (lt_of_le_of_lt (min_le_right _ _)
    (lt_of_le_of_lt (min_le_left _ _) (by norm_num)))
  have hη100 : η < 1 / 100 :=
    lt_of_lt_of_le hη_ub (le_trans (min_le_right _ _) (min_le_left _ _))
  have hηk : η < kappaTransport / 8 := lt_of_lt_of_le hη_ub (min_le_left _ _)
  have hηM : η < 1 / (512 * M_chi * kappaTransport + 10) :=
    lt_of_lt_of_le hη_ub
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hηC : η < 1 / (C_tr ^ 2 * kappaTransport + 10) :=
    lt_of_lt_of_le hη_ub
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hb_lt := inv_aParam_lt_bParam hη0 hη1
  have hxb : x ≤ bParam η := hx_ub.trans hb_lt.le
  have ht_pos : 0 < tTransport η x := tTransport_pos hη0 x
  have hq_hi : qTransport η x ≤ qZeroParam η := by
    rw [← qTransport_eq_of_nonpos hη0 le_rfl]; exact antitone_qTransport hη0 hx0
  have hq_lo : qZeroParam η - 1 / 2 ≤ qTransport η x := by
    have hq_inv : qTransport η (aParam η)⁻¹ = qZeroParam η - 1 / 2 := by
      rw [qTransport_eq_of_ge_inv hη0 le_rfl, mul_inv_cancel₀ (aParam_pos hη0).ne']; ring
    rw [← hq_inv]; exact antitone_qTransport hη0 hx_ub
  have hq0 := ten_lt_qZeroParam hη0 hη1
  obtain ⟨hq0_lt_inv2, hq0_le_2, ht_poly, ht1⟩ :=
    qZeroParam_tTransport_bounds hη0 hη100 ⟨hx0, hx_ub⟩
  have hσ_sq_t : sigmaTransport η x ^ 2 * tTransport η x ≤ η ^ 2 :=
    sigmaTransport_sq_mul_tTransport_le hη0 hη100 ⟨hx0, hx_ub⟩ ht_poly
  have hμ_ge : 1 / 2 ≤ muCoord x := by
    rw [muCoord_def, le_div_iff₀ (by positivity)]
    linarith [Real.one_le_exp hx0]
  have hμ_le : muCoord x ≤ 1 := (muCoord_lt_one x).le
  by_cases hchi : chiCutoff (aParam η * x) = 0
  · exact negPart_QOp_WTransport_le_of_chi_eq_zero hη0 hη100 hηk ⟨hx0, hx_ub⟩ hxb hchi w
  · have hchi_pos : 0 < chiCutoff (aParam η * x) :=
      lt_of_le_of_ne (chiCutoff_nonneg _) (Ne.symm hchi)
    have hchi1 : chiCutoff (aParam η * x) ≤ 1 := chiCutoff_le_one _
    set κ' := kappaTransport * chiCutoff (aParam η * x) ^ 2
    have hκ'_pos : 0 < κ' := mul_pos kappaTransport_pos (sq_pos_of_pos hchi_pos)
    have hκ'_le : κ' ≤ kappaTransport := by
      have hc2 : chiCutoff (aParam η * x) ^ 2 ≤ 1 := by nlinarith
      exact mul_le_of_le_one_right kappaTransport_pos.le hc2
    have hκ'_ub : κ' < 1 / (200 * heatLocConst) := hκ'_le.trans_lt kappaTransport_lt
    have hq_sq_log : qTransport η x ^ 2 = Real.log (1 / (η * tTransport η x)) := by
      rw [tTransport_def]
      have hinv :
          (η * (η⁻¹ * Real.exp (-(qTransport η x) ^ 2)))⁻¹ = Real.exp (qTransport η x ^ 2) :=
        by rw [← mul_assoc, mul_inv_cancel₀ hη0.ne', one_mul, ← Real.exp_neg, neg_neg]
      rw [one_div, hinv, Real.log_exp]
    have hσ_eq : sigmaTransport η x =
        Real.sqrt (2 * κ' / η * Real.log (1 / (η * tTransport η x))) := by
      have hq_nn : 0 ≤ qTransport η x := by linarith
      have hσ_nn : 0 ≤ sigmaTransport η x := by
        rw [sigmaTransport_def]; positivity [aParam_pos hη0]
      rw [← hq_sq_log]
      symm
      rw [Real.sqrt_eq_iff_eq_sq (by positivity [hκ'_pos]) hσ_nn]
      have hsq : sigmaTransport η x ^ 2 = 2 * κ' / η * qTransport η x ^ 2 := by
        rw [sigmaTransport_def, mul_pow, mul_pow, mul_pow, sq_aParam hη0]
        dsimp only [κ']; field_simp
      exact hsq.symm
    have hσ_pos : 0 < sigmaTransport η x := by
      rw [sigmaTransport_def]
      exact mul_pos (mul_pos (mul_pos two_pos (aParam_pos hη0)) (by linarith)) hchi_pos
    have htrans := heatTransition_le_with_const κ' η (tTransport η x) (muCoord x)
      (sigmaTransport η x) hκ'_pos hκ'_ub hη0 hη1 ht_pos ht1.le hμ_ge hμ_le hσ_eq w
    have htrans_eta : C_tr * κ' * Real.exp (-1 / (C_tr * sigmaTransport η x ^ 2 * tTransport η x)) ≤
        η := by
      have hy : 0 < (C_tr * sigmaTransport η x ^ 2 * tTransport η x)⁻¹ :=
        inv_pos.mpr (mul_pos (mul_pos hC_tr (sq_pos_of_pos hσ_pos)) ht_pos)
      have hexp_add :=
        Real.add_one_le_exp (C_tr * sigmaTransport η x ^ 2 * tTransport η x)⁻¹
      have hexp : Real.exp (-1 / (C_tr * sigmaTransport η x ^ 2 * tTransport η x)) ≤
          C_tr * sigmaTransport η x ^ 2 * tTransport η x := by
        rw [show -1 / (C_tr * sigmaTransport η x ^ 2 * tTransport η x) =
            -(C_tr * sigmaTransport η x ^ 2 * tTransport η x)⁻¹ by ring, Real.exp_neg]
        exact (inv_anti₀ hy (by linarith)).trans_eq (inv_inv _)
      have hC_mul : C_tr ^ 2 * kappaTransport * η ≤ 1 := by
        have := hηC
        rw [lt_div_iff₀ (by positivity [hC_tr, kappaTransport_pos])] at this
        linarith
      calc C_tr * κ' * Real.exp (-1 / (C_tr * sigmaTransport η x ^ 2 * tTransport η x))
          ≤ C_tr * κ' * (C_tr * sigmaTransport η x ^ 2 * tTransport η x) :=
              mul_le_mul_of_nonneg_left hexp (mul_nonneg hC_tr.le hκ'_pos.le)
        _ = (C_tr * κ') * (C_tr * (sigmaTransport η x ^ 2 * tTransport η x)) := by ring
        _ ≤ (C_tr * kappaTransport) * (C_tr * η ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hκ'_le hC_tr.le)
              (mul_le_mul_of_nonneg_left hσ_sq_t hC_tr.le)
              (mul_nonneg hC_tr.le (mul_nonneg (sq_nonneg _) ht_pos.le))
              (mul_nonneg hC_tr.le kappaTransport_pos.le)
        _ = (C_tr ^ 2 * kappaTransport * η) * η := by ring
        _ ≤ 1 * η := mul_le_mul_of_nonneg_right hC_mul hη0.le
        _ = η := one_mul η
    have hlog_k := neg_inv_le_fiberLaplacian_log_heatKernel ht_pos w
    have h1tL : 0 ≤ 1 + tTransport η x *
        fiberLaplacian (fun u ↦ Real.log (heatKernel (tTransport η x) u)) w := by
      have : -1 ≤ tTransport η x *
          fiberLaplacian (fun u ↦ Real.log (heatKernel (tTransport η x) u)) w := by
        calc -1 = tTransport η x * (-(1 / tTransport η x)) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left hlog_k ht_pos.le
      linarith
    have hterm1 : -η ≤
        sigmaTransport η x ^ 2 * tTransport η x *
          (η * heatKernel (tTransport η x) w *
            (1 + tTransport η x *
              fiberLaplacian (fun u ↦ Real.log (heatKernel (tTransport η x) u)) w) - η) := by
      have hh0 : 0 ≤ η * heatKernel (tTransport η x) w *
          (1 + tTransport η x *
            fiberLaplacian (fun u ↦ Real.log (heatKernel (tTransport η x) u)) w) :=
        mul_nonneg (mul_nonneg hη0.le (heatKernel_pos ht_pos w).le) h1tL
      have hdiff : -η ≤ η * heatKernel (tTransport η x) w *
          (1 + tTransport η x *
            fiberLaplacian (fun u ↦ Real.log (heatKernel (tTransport η x) u)) w) - η := by
        linarith
      have h1 : -(sigmaTransport η x ^ 2 * tTransport η x * η) ≤
          sigmaTransport η x ^ 2 * tTransport η x *
            (η * heatKernel (tTransport η x) w *
              (1 + tTransport η x *
                fiberLaplacian (fun u ↦ Real.log (heatKernel (tTransport η x) u)) w) - η) :=
        (mul_le_mul_of_nonneg_left hdiff (mul_nonneg (sq_nonneg _) ht_pos.le)).trans_eq'
          (by ring)
      have hη_le1 : η ≤ 1 := by linarith
      have hη2_le : η ^ 2 ≤ 1 := by nlinarith
      have h2 : sigmaTransport η x ^ 2 * tTransport η x * η ≤ η :=
        (mul_le_mul_of_nonneg_right hσ_sq_t hη0.le).trans (mul_le_of_le_one_left hη0.le hη2_le)
      linarith
    have hterm_μ : -(2 * η) ≤ muCoord x * (1 - muCoord x) - muCoord x ^ 2 * η / (1 - η) := by
      have h1 : 0 ≤ muCoord x * (1 - muCoord x) :=
        mul_nonneg (muCoord_pos x).le (sub_nonneg.mpr hμ_le)
      have hμ2 : muCoord x ^ 2 ≤ 1 := by nlinarith [muCoord_pos x]
      have h2 : muCoord x ^ 2 * η / (1 - η) ≤ 2 * η := by
        rw [div_le_iff₀ (by linarith)]
        have h1m : 1 / 2 ≤ 1 - η := by linarith
        calc muCoord x ^ 2 * η ≤ 1 * η := mul_le_mul_of_nonneg_right hμ2 hη0.le
          _ = 2 * η * (1 / 2) := by ring
          _ ≤ 2 * η * (1 - η) := mul_le_mul_of_nonneg_left h1m (by positivity)
      linarith
    have hderiv_σ_split : deriv (sigmaTransport η) x * tTransport η x *
        (η * heatKernel (tTransport η x) w - η) =
        -(κ' * tTransport η x * heatKernel (tTransport η x) w) + κ' * tTransport η x +
          (kappaTransport / η * qTransport η x * deriv chiCutoff (aParam η * x)) *
            tTransport η x * (η * heatKernel (tTransport η x) w - η) := by
      rw [(hasDerivAt_sigmaTransport hη0 x).deriv]
      dsimp only [κ']; field_simp; ring
    have hchi_term := negPart_QOp_WTransport_chi_term_le hM_pos hM_bd hη0 hη100 hηM
      ⟨hx0, hx_ub⟩ ht_poly hq0_le_2 w
    have hQ_ge : -(5 * η) ≤ QOp (WTransport η) x w := by
      rw [QOp_WTransport_eq_on_Iic hη0 hη1 hxb w, hderiv_σ_split]
      have hκt_nn : 0 ≤ κ' * tTransport η x := by positivity [hκ'_pos]
      linarith [htrans, htrans_eta, hterm1, hterm_μ, hchi_term, hκt_nn]
    exact max_le (by linarith) (by positivity)

end Papers.arxiv_2608_21053

end
