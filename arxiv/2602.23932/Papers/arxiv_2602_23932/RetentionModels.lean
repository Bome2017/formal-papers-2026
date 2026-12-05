module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriella Bretti, Maurizio Ceseri,
   Elia Onofri, and Matteo Paoluzzi, "Structural Identifiability and Comparative Calibration of
   Water Retention Curves for Imbibition in Porous Media", arXiv:2602.23932 (v1, manuscript.tex),
   https://arxiv.org/abs/2602.23932. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Water Retention Curve Models and Constitutive Diffusivity Identifiability

This module formalizes the four parametric water retention curve (WRC) families for variably
saturated porous media—Brooks–Corey (BC), van Genuchten–Mualem (vG), Natalini–Nitsch (NN), and
Bretti–Ceseri–Paoluzzi (BkP)—together with their closed-form Mualem hydraulic conductivity
integrals, Darcy nonlinear diffusivity reconstructions, asymptotic power-law reductions,
multiplicative transport-scaling factorizations $D(\Theta) = (K_s \psi_b) \widehat{D}(\Theta)$,
and infinite-family constitutive $(K, \psi)$ non-uniqueness at fixed diffusivity.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2602.23932».PorousMedium`:

- Brooks–Corey (BC) model:
  `brooksCoreySaturation`, `brooksCoreyWRC`, `brooksCoreyPressure`, `brooksCoreyConductivity`,
  `mualemDiffScale`, `brooksCoreyDiffusivity`, `brooksCoreyShape`, `bijOn_brooksCoreySaturation`,
  `integral_inv_brooksCoreyPressure`, `brooksCoreyConductivity_eq_mualem`,
  `brooksCoreyDiffusivity_eq_darcy`, `brooksCoreyDiffusivity_eq_mul_shape`.
- van Genuchten–Mualem (vG) model:
  `vanGenuchtenN`, `vanGenuchtenM`, `vanGenuchtenSaturation`, `vanGenuchtenPressure`,
  `vanGenuchtenOmega`, `vanGenuchtenConductivity`, `vanGenuchtenConductivityPrinted`,
  `vanGenuchtenDiffusivity`, `vanGenuchtenShape`, `bijOn_vanGenuchtenSaturation`,
  `integral_inv_vanGenuchtenPressure`, `vanGenuchtenConductivity_eq_mualem`,
  `vanGenuchtenDiffusivity_eq_darcy`, `vanGenuchtenDiffusivity_eq_omega`,
  `vanGenuchtenConductivityPrinted_counterexample`,
  `tendsto_vanGenuchtenSaturation_div_brooksCoreySaturation_atBot`.
- Natalini–Nitsch (NN) model:
  `nnDiffScale`, `nataliniNitschDiffusivity`, `nataliniNitschConductivity`,
  `nataliniNitschPressure`, `nataliniNitschShape`, `nataliniNitschDiffusivity_eq_darcy`,
  `nataliniNitschDiffusivity_symm`, `nataliniNitschDiffusivity_eq_quarter_iff`.
- BkP model, NN reduction, and constitutive non-uniqueness:
  `bkpConductivity`, `bkpPressure`, `bkpDiffScale`, `bkpDiffusivity`, `bkpShape`,
  `bkpDiffusivity_eq_darcy`, `bkpConductivity_four`, `bkpDiffScale_two`, `bkpPressure_half_two`,
  `bkpDiffusivity_half_two_four`, `bkpDiffusivity_two_four`, `bkpDiffusivity_two_four_ne`,
  `nnIsoDiffusivePressure`, `nnIsoDiffusive_darcy_eq_nataliniNitschDiffusivity`,
  `bkpConductivity_ne_of_ne`, `nnIsoDiffusivePressure_ne_of_ne`.

## Source correspondence

- `manuscript.tex` (`arXiv:2602.23932v1`):
  - Mualem conductivity integral and Darcy saturation diffusivity: `\label{eq:mualem}`,
    `\label{eq:diffusion_sat_new}`.
  - Brooks–Corey retention, conductivity, and diffusivity: `\label{BC}`, `\label{BC_diff}`,
    `\label{D0}`.
  - van Genuchten–Mualem retention, conductivity, diffusivity, and low-saturation asymptotics:
    `\label{MvG}`, `\label{MvG_diff}`.
  - Natalini–Nitsch parabolic diffusivity and constitutive pair: `\label{NN_diff}`, `\label{NN}`.
  - BkP power-law conductivity, capillary pressure, and diffusivity family: `\label{K_BCP}`,
    `\label{BCP}`, `\label{BkP_diff}`.
  - Multiplicative transport scaling $c = K_s \psi_b$ and constitutive $(K, \psi)$
    non-uniqueness: `\label{eq:c}`, `\label{eq:effective_D}`, Section 5.4.

## Formalization notes

- In `manuscript.tex` (`arXiv:2602.23932v1`, line 280), the
  displayed formula for the van Genuchten–Mualem hydraulic conductivity is printed as
  $K(\Theta) = K_s \Theta^{1/2}[1 - (1 - \Theta^{1/m})^m]$, omitting the outer exponent $2$ on
  $[1 - (1 - \Theta^{1/m})^m]^2$ induced by Mualem's squared integral ratio (`\label{eq:mualem}`)
  and used in the subsequent diffusivity formula (`\label{MvG_diff}`). Both
  `vanGenuchtenConductivity` (with the outer square) and `vanGenuchtenConductivityPrinted`
  (literal display) are formalized alongside the exact Mualem integral derivation, Darcy
  diffusivity derivation, and concrete counterexample
  `vanGenuchtenConductivityPrinted_counterexample`.
- In `manuscript.tex` (`arXiv:2602.23932v1`, line 348), the
  reduction note from `\label{BkP_diff}` at $\alpha = 2, \gamma = 4$ to `\label{NN_diff}` reflects
  a factor-of-$2$ bubbling-pressure scaling difference between `\label{NN}`
  ($\psi(\Theta) = (\psi_b / 2)(1 - \Theta)^2 / \Theta^2$) and `\label{BCP}` at $\alpha = 2$
  ($\psi(\Theta) = \psi_b (1 - \Theta)^2 / \Theta^2$). At identical $D_0$ (or identical $\psi_b$),
  `bkpDiffusivity` equals twice `nataliniNitschDiffusivity` (`bkpDiffusivity_two_four`,
  `bkpDiffusivity_two_four_ne`), whereas under the matched bubbling pressure
  $\psi_{b,\mathrm{BkP}} = \psi_{b,\mathrm{NN}} / 2$ (equivalently
  $D_{0,\mathrm{BkP}} = D_{0,\mathrm{NN}} / 2$) both capillary pressure and diffusivity coincide
  (`bkpPressure_half_two`, `bkpDiffusivity_half_two_four`).
-/

@[expose] public section

namespace Papers.arxiv_2602_23932.PorousMedium

open Filter MeasureTheory Real Set
open scoped Topology

/-! ### 1. Brooks–Corey (BC) Water Retention Model -/

/-- Unclamped Brooks–Corey power-law effective saturation $(\psi / \psi_b)^{-\lambda}$ in the
unsaturated regime $\psi \le \psi_b < 0$. -/
noncomputable def brooksCoreySaturation (ψb lam ψ : ℝ) : ℝ := (ψ / ψb) ^ (-lam)

theorem brooksCoreySaturation_def (ψb lam ψ : ℝ) :
    brooksCoreySaturation ψb lam ψ = (ψ / ψb) ^ (-lam) := rfl

@[simp, grind =]
theorem brooksCoreySaturation_self {ψb : ℝ} (hψb : ψb ≠ 0) (lam : ℝ) :
    brooksCoreySaturation ψb lam ψb = 1 := by
  simp [brooksCoreySaturation, div_self hψb]

/-- Piecewise Brooks–Corey water retention curve equal to $(\psi / \psi_b)^{-\lambda}$ below the
air-entry pressure $\psi_b$ and clamped to $1$ above $\psi_b$. -/
noncomputable def brooksCoreyWRC (ψb lam ψ : ℝ) : ℝ :=
  if ψ ≤ ψb then (ψ / ψb) ^ (-lam) else 1

theorem brooksCoreyWRC_def (ψb lam ψ : ℝ) :
    brooksCoreyWRC ψb lam ψ = if ψ ≤ ψb then (ψ / ψb) ^ (-lam) else 1 := rfl

theorem brooksCoreyWRC_of_le {ψb lam ψ : ℝ} (hψ : ψ ≤ ψb) :
    brooksCoreyWRC ψb lam ψ = brooksCoreySaturation ψb lam ψ := by
  simp [brooksCoreyWRC, brooksCoreySaturation, hψ]

theorem brooksCoreyWRC_of_gt {ψb lam ψ : ℝ} (hψ : ψb < ψ) :
    brooksCoreyWRC ψb lam ψ = 1 := by
  simp [brooksCoreyWRC, hψ.not_ge]

@[simp, grind =]
theorem brooksCoreyWRC_self {ψb : ℝ} (hψb : ψb ≠ 0) (lam : ℝ) :
    brooksCoreyWRC ψb lam ψb = 1 := by
  simp [brooksCoreyWRC, div_self hψb]

/-- Inverse Brooks–Corey capillary pressure head $\psi(\Theta) = \psi_b \Theta^{-1/\lambda}$. -/
noncomputable def brooksCoreyPressure (ψb lam Θ : ℝ) : ℝ := ψb * Θ ^ (-(1 / lam))

theorem brooksCoreyPressure_def (ψb lam Θ : ℝ) :
    brooksCoreyPressure ψb lam Θ = ψb * Θ ^ (-(1 / lam)) := rfl

@[simp, grind =]
theorem brooksCoreyPressure_one (ψb lam : ℝ) : brooksCoreyPressure ψb lam 1 = ψb := by
  simp [brooksCoreyPressure]

@[simp, grind =]
theorem brooksCoreyPressure_zero (ψb : ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    brooksCoreyPressure ψb lam 0 = 0 := by
  rw [brooksCoreyPressure, Real.zero_rpow (neg_ne_zero.mpr (one_div_ne_zero hlam)), mul_zero]

/-- Brooks–Corey–Mualem unsaturated hydraulic conductivity
$K(\Theta) = K_s \Theta^{2/\lambda + 5/2}$. -/
noncomputable def brooksCoreyConductivity (Ks lam Θ : ℝ) : ℝ := Ks * Θ ^ (2 / lam + 5 / 2)

theorem brooksCoreyConductivity_def (Ks lam Θ : ℝ) :
    brooksCoreyConductivity Ks lam Θ = Ks * Θ ^ (2 / lam + 5 / 2) := rfl

@[simp, grind =]
theorem brooksCoreyConductivity_one (Ks lam : ℝ) : brooksCoreyConductivity Ks lam 1 = Ks := by
  simp [brooksCoreyConductivity]

@[simp, grind =]
theorem brooksCoreyConductivity_zero (Ks : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    brooksCoreyConductivity Ks lam 0 = 0 := by
  rw [brooksCoreyConductivity, Real.zero_rpow (by positivity), mul_zero]

/-- Characteristic Mualem diffusivity scale
$D_0 = -\frac{K_s \psi_b}{\mu (\theta_s - \theta_r)} \frac{1}{\lambda}$ shared by the
Brooks–Corey and van Genuchten–Mualem models. -/
noncomputable def mualemDiffScale (Ks ψb μ θr θs lam : ℝ) : ℝ :=
  -(Ks * ψb) / (μ * (θs - θr)) * (1 / lam)

theorem mualemDiffScale_def (Ks ψb μ θr θs lam : ℝ) :
    mualemDiffScale Ks ψb μ θr θs lam = -(Ks * ψb) / (μ * (θs - θr)) * (1 / lam) := rfl

/-- Brooks–Corey nonlinear saturation diffusivity
$D(\Theta) = D_0 \Theta^{1/\lambda + 3/2}$. -/
noncomputable def brooksCoreyDiffusivity (D₀ lam Θ : ℝ) : ℝ := D₀ * Θ ^ (1 / lam + 3 / 2)

theorem brooksCoreyDiffusivity_def (D₀ lam Θ : ℝ) :
    brooksCoreyDiffusivity D₀ lam Θ = D₀ * Θ ^ (1 / lam + 3 / 2) := rfl

@[simp, grind =]
theorem brooksCoreyDiffusivity_one (D₀ lam : ℝ) : brooksCoreyDiffusivity D₀ lam 1 = D₀ := by
  simp [brooksCoreyDiffusivity]

@[simp, grind =]
theorem brooksCoreyDiffusivity_zero (D₀ : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    brooksCoreyDiffusivity D₀ lam 0 = 0 := by
  rw [brooksCoreyDiffusivity, Real.zero_rpow (by positivity), mul_zero]

/-- Transport-normalized Brooks–Corey diffusivity factor $\widehat{D}(\Theta)$ satisfying
$D(\Theta) = (K_s \psi_b) \widehat{D}(\Theta)$. -/
noncomputable def brooksCoreyShape (μ θr θs lam Θ : ℝ) : ℝ :=
  -(1 / (μ * (θs - θr) * lam)) * Θ ^ (1 / lam + 3 / 2)

theorem brooksCoreyShape_def (μ θr θs lam Θ : ℝ) :
    brooksCoreyShape μ θr θs lam Θ = -(1 / (μ * (θs - θr) * lam)) * Θ ^ (1 / lam + 3 / 2) := rfl

/-- Below the bubbling pressure $\psi_b < 0$, the Brooks–Corey saturation lies in $(0, 1]$. -/
theorem brooksCoreySaturation_mem_Ioc {ψb lam ψ : ℝ} (hψb : ψb < 0) (hlam : 0 < lam)
    (hψ : ψ ≤ ψb) : brooksCoreySaturation ψb lam ψ ∈ Ioc 0 1 := by
  have hdiv_ge : 1 ≤ ψ / ψb := (le_div_iff_of_neg hψb).mpr (by linarith)
  have hdiv_pos : 0 < ψ / ψb := zero_lt_one.trans_le hdiv_ge
  refine ⟨Real.rpow_pos_of_pos hdiv_pos _, ?_⟩
  rw [brooksCoreySaturation, Real.rpow_neg hdiv_pos.le]
  exact inv_le_one_of_one_le₀ (Real.one_le_rpow hdiv_ge hlam.le)

/-- The clamped Brooks–Corey water retention curve maps every real pressure head into $(0, 1]$. -/
theorem brooksCoreyWRC_mem_Ioc {ψb lam : ℝ} (hψb : ψb < 0) (hlam : 0 < lam) (ψ : ℝ) :
    brooksCoreyWRC ψb lam ψ ∈ Ioc 0 1 := by
  by_cases hψ : ψ ≤ ψb
  · rw [brooksCoreyWRC_of_le hψ]
    exact brooksCoreySaturation_mem_Ioc hψb hlam hψ
  · rw [brooksCoreyWRC_of_gt (lt_of_not_ge hψ)]
    exact ⟨zero_lt_one, le_rfl⟩

/-- On the effective saturation interval $(0, 1]$, the Brooks–Corey capillary pressure does not
exceed the bubbling pressure $\psi_b < 0$. -/
theorem brooksCoreyPressure_le {ψb lam Θ : ℝ} (hψb : ψb < 0) (hlam : 0 < lam)
    (hΘ : Θ ∈ Ioc 0 1) : brooksCoreyPressure ψb lam Θ ≤ ψb := by
  have hpow_pos : 0 < Θ ^ (1 / lam) := Real.rpow_pos_of_pos hΘ.1 _
  have hpow_le : Θ ^ (1 / lam) ≤ 1 := Real.rpow_le_one hΘ.1.le hΘ.2 (by positivity)
  have hinv_ge : 1 ≤ Θ ^ (-(1 / lam)) := by
    rw [Real.rpow_neg hΘ.1.le]
    exact (one_le_inv₀ hpow_pos).mpr hpow_le
  simpa [brooksCoreyPressure] using mul_le_mul_of_nonpos_left hinv_ge hψb.le

/-- Evaluating `brooksCoreyPressure` on `brooksCoreySaturation` recovers any negative pressure head
$\psi < 0$. -/
theorem brooksCoreyPressure_saturation {ψb lam ψ : ℝ} (hψb : ψb < 0) (hlam : 0 < lam)
    (hψ : ψ < 0) : brooksCoreyPressure ψb lam (brooksCoreySaturation ψb lam ψ) = ψ := by
  have hdiv : 0 < ψ / ψb := div_pos_of_neg_of_neg hψ hψb
  have hexp : (-lam) * -(1 / lam) = 1 := by
    have : lam ≠ 0 := hlam.ne'
    field_simp
  rw [brooksCoreyPressure, brooksCoreySaturation, ← Real.rpow_mul hdiv.le, hexp, Real.rpow_one,
    mul_div_cancel₀ _ hψb.ne]

/-- Evaluating `brooksCoreySaturation` on `brooksCoreyPressure` recovers any positive effective
saturation $\Theta > 0$. -/
theorem brooksCoreySaturation_pressure {ψb lam Θ : ℝ} (hψb : ψb < 0) (hlam : 0 < lam)
    (hΘ : 0 < Θ) : brooksCoreySaturation ψb lam (brooksCoreyPressure ψb lam Θ) = Θ := by
  have hexp : -(1 / lam) * (-lam) = 1 := by
    have : lam ≠ 0 := hlam.ne'
    field_simp
  rw [brooksCoreySaturation, brooksCoreyPressure, mul_div_cancel_left₀ _ hψb.ne,
    ← Real.rpow_mul hΘ.le, hexp, Real.rpow_one]

/-- Evaluating `brooksCoreyPressure` on the clamped curve `brooksCoreyWRC` recovers $\psi$ on the
unsaturated regime $(-\infty, \psi_b]$. -/
theorem brooksCoreyPressure_wrc {ψb lam ψ : ℝ} (hψb : ψb < 0) (hlam : 0 < lam) (hψ : ψ ≤ ψb) :
    brooksCoreyPressure ψb lam (brooksCoreyWRC ψb lam ψ) = ψ := by
  rw [brooksCoreyWRC_of_le hψ]
  exact brooksCoreyPressure_saturation hψb hlam (hψ.trans_lt hψb)

/-- Evaluating the clamped curve `brooksCoreyWRC` on `brooksCoreyPressure` recovers $\Theta$ on
$(0, 1]$. -/
theorem brooksCoreyWRC_pressure {ψb lam Θ : ℝ} (hψb : ψb < 0) (hlam : 0 < lam)
    (hΘ : Θ ∈ Ioc 0 1) : brooksCoreyWRC ψb lam (brooksCoreyPressure ψb lam Θ) = Θ := by
  rw [brooksCoreyWRC_of_le (brooksCoreyPressure_le hψb hlam hΘ)]
  exact brooksCoreySaturation_pressure hψb hlam hΘ.1

/-- `brooksCoreySaturation` restricts to a bijection from $(-\infty, \psi_b]$ onto $(0, 1]$. -/
theorem bijOn_brooksCoreySaturation {ψb lam : ℝ} (hψb : ψb < 0) (hlam : 0 < lam) :
    BijOn (brooksCoreySaturation ψb lam) (Iic ψb) (Ioc 0 1) := by
  refine ⟨fun ψ hψ ↦ brooksCoreySaturation_mem_Ioc hψb hlam hψ, ?_, ?_⟩
  · intro ψ₁ hψ₁ ψ₂ hψ₂ heq
    have h₁ := brooksCoreyPressure_saturation hψb hlam ((mem_Iic.mp hψ₁).trans_lt hψb)
    have h₂ := brooksCoreyPressure_saturation hψb hlam ((mem_Iic.mp hψ₂).trans_lt hψb)
    rw [← h₁, ← h₂, heq]
  · intro Θ hΘ
    exact ⟨brooksCoreyPressure ψb lam Θ, brooksCoreyPressure_le hψb hlam hΘ,
      brooksCoreySaturation_pressure hψb hlam hΘ.1⟩

/-- The clamped curve `brooksCoreyWRC` restricts to a bijection from $(-\infty, \psi_b]$ onto
$(0, 1]$. -/
theorem bijOn_brooksCoreyWRC {ψb lam : ℝ} (hψb : ψb < 0) (hlam : 0 < lam) :
    BijOn (brooksCoreyWRC ψb lam) (Iic ψb) (Ioc 0 1) :=
  (bijOn_brooksCoreySaturation hψb hlam).congr fun _ hψ ↦ (brooksCoreyWRC_of_le hψ).symm

/-- `brooksCoreySaturation` is strictly increasing on $(-\infty, \psi_b]$. -/
theorem strictMonoOn_brooksCoreySaturation {ψb lam : ℝ} (hψb : ψb < 0) (hlam : 0 < lam) :
    StrictMonoOn (brooksCoreySaturation ψb lam) (Iic ψb) := by
  intro ψ₁ hψ₁ ψ₂ hψ₂ hlt
  have h1neg : ψ₁ < 0 := (mem_Iic.mp hψ₁).trans_lt hψb
  have h2neg : ψ₂ < 0 := (mem_Iic.mp hψ₂).trans_lt hψb
  have hdiv2 : 0 < ψ₂ / ψb := div_pos_of_neg_of_neg h2neg hψb
  have hdiv1 : 0 < ψ₁ / ψb := div_pos_of_neg_of_neg h1neg hψb
  have hdiv_lt : ψ₂ / ψb < ψ₁ / ψb := by
    simpa only [div_eq_mul_inv] using mul_lt_mul_of_neg_right hlt (inv_lt_zero.mpr hψb)
  rw [brooksCoreySaturation, brooksCoreySaturation, Real.rpow_neg hdiv1.le, Real.rpow_neg hdiv2.le]
  exact inv_strictAnti₀ (Real.rpow_pos_of_pos hdiv2 _) (Real.rpow_lt_rpow hdiv2.le hdiv_lt hlam)

/-- The clamped Brooks–Corey water retention curve is monotone nondecreasing on $\mathbb{R}$. -/
theorem monotone_brooksCoreyWRC {ψb lam : ℝ} (hψb : ψb < 0) (hlam : 0 < lam) :
    Monotone (brooksCoreyWRC ψb lam) := by
  intro ψ₁ ψ₂ hle
  rcases le_or_gt ψ₂ ψb with h₂ | h₂
  · have h₁ : ψ₁ ≤ ψb := hle.trans h₂
    rw [brooksCoreyWRC_of_le h₁, brooksCoreyWRC_of_le h₂]
    exact (strictMonoOn_brooksCoreySaturation hψb hlam).monotoneOn h₁ h₂ hle
  · rw [brooksCoreyWRC_of_gt h₂]
    exact (brooksCoreyWRC_mem_Ioc hψb hlam ψ₁).2

/-- `brooksCoreyPressure` is strictly increasing on $(0, 1]$. -/
theorem strictMonoOn_brooksCoreyPressure {ψb lam : ℝ} (hψb : ψb < 0) (hlam : 0 < lam) :
    StrictMonoOn (brooksCoreyPressure ψb lam) (Ioc 0 1) := by
  intro Θ₁ hΘ₁ Θ₂ hΘ₂ hlt
  have hpow : Θ₁ ^ (1 / lam) < Θ₂ ^ (1 / lam) :=
    Real.rpow_lt_rpow hΘ₁.1.le hlt (one_div_pos.mpr hlam)
  have hinv : Θ₂ ^ (-(1 / lam)) < Θ₁ ^ (-(1 / lam)) := by
    rw [Real.rpow_neg hΘ₁.1.le, Real.rpow_neg hΘ₂.1.le]
    exact inv_strictAnti₀ (Real.rpow_pos_of_pos hΘ₁.1 _) hpow
  exact mul_lt_mul_of_neg_left hinv hψb

/-- Exact evaluation of Mualem's reciprocal-pressure integral for the Brooks–Corey curve on
$[0, \Theta]$ for $\lambda > 0$ and $\Theta \ge 0$. -/
theorem integral_inv_brooksCoreyPressure (ψb : ℝ) {lam Θ : ℝ} (hlam : 0 < lam) (hΘ : 0 ≤ Θ) :
    (∫ s in (0 : ℝ)..Θ, (brooksCoreyPressure ψb lam s)⁻¹) =
      ψb⁻¹ * Θ ^ (1 / lam + 1) / (1 / lam + 1) := by
  have hcongr : EqOn (fun s ↦ (brooksCoreyPressure ψb lam s)⁻¹)
      (fun s ↦ ψb⁻¹ * s ^ (1 / lam)) (uIcc 0 Θ) := by
    rw [uIcc_of_le hΘ]
    intro s hs
    dsimp only
    rw [brooksCoreyPressure, mul_inv, Real.rpow_neg hs.1, inv_inv]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith [one_div_pos.mpr hlam] : -1 < 1 / lam)),
    Real.zero_rpow (by positivity : (1 / lam + 1 : ℝ) ≠ 0), sub_zero, mul_div_assoc]

/-- Derivation of `brooksCoreyConductivity` from Mualem's integral formula for $\psi_b \ne 0$,
$\lambda > 0$, and $\Theta \ge 0$. -/
theorem brooksCoreyConductivity_eq_mualem (Ks : ℝ) {ψb lam Θ : ℝ} (hψb : ψb ≠ 0) (hlam : 0 < lam)
    (hΘ : 0 ≤ Θ) :
    Ks * Θ ^ ((1 : ℝ) / 2) *
        ((∫ s in (0 : ℝ)..Θ, (brooksCoreyPressure ψb lam s)⁻¹) /
          (∫ s in (0 : ℝ)..1, (brooksCoreyPressure ψb lam s)⁻¹)) ^ 2 =
      brooksCoreyConductivity Ks lam Θ := by
  rw [integral_inv_brooksCoreyPressure ψb hlam hΘ,
    integral_inv_brooksCoreyPressure ψb hlam zero_le_one, Real.one_rpow, mul_one]
  have hden1 : (1 / lam + 1 : ℝ) ≠ 0 := by positivity
  have hψbinv : ψb⁻¹ ≠ 0 := inv_ne_zero hψb
  have hratio :
      ψb⁻¹ * Θ ^ (1 / lam + 1) / (1 / lam + 1) / (ψb⁻¹ / (1 / lam + 1)) = Θ ^ (1 / lam + 1) := by
    field_simp
  rw [hratio]
  rcases hΘ.eq_or_lt with rfl | hΘ_pos
  · rw [Real.zero_rpow (by norm_num : ((1 : ℝ) / 2) ≠ 0), mul_zero, zero_mul,
      brooksCoreyConductivity_zero Ks hlam]
  · rw [← Real.rpow_natCast (Θ ^ (1 / lam + 1)) 2, ← Real.rpow_mul hΘ_pos.le, mul_assoc,
      ← Real.rpow_add hΘ_pos, brooksCoreyConductivity]
    push_cast
    ring_nf

/-- Derivative of `brooksCoreyPressure` at any positive saturation $\Theta > 0$. -/
theorem hasDerivAt_brooksCoreyPressure (ψb lam : ℝ) {Θ : ℝ} (hΘ : 0 < Θ) :
    HasDerivAt (brooksCoreyPressure ψb lam) (-ψb / lam * Θ ^ (-(1 / lam) - 1)) Θ := by
  unfold brooksCoreyPressure
  refine ((Real.hasDerivAt_rpow_const (p := -(1 / lam)) (Or.inl hΘ.ne')).const_mul ψb).congr_deriv
    ?_
  ring

/-- Pointwise `deriv` formula for `brooksCoreyPressure` at any positive saturation $\Theta > 0$. -/
theorem deriv_brooksCoreyPressure (ψb lam : ℝ) {Θ : ℝ} (hΘ : 0 < Θ) :
    deriv (brooksCoreyPressure ψb lam) Θ = -ψb / lam * Θ ^ (-(1 / lam) - 1) :=
  (hasDerivAt_brooksCoreyPressure ψb lam hΘ).deriv

/-- Darcy saturation diffusivity reconstruction for the Brooks–Corey model at any $\Theta > 0$. -/
theorem brooksCoreyDiffusivity_eq_darcy (Ks ψb μ θr θs lam : ℝ) {Θ : ℝ} (hΘ : 0 < Θ) :
    brooksCoreyConductivity Ks lam Θ / (μ * (θs - θr)) * deriv (brooksCoreyPressure ψb lam) Θ =
      brooksCoreyDiffusivity (mualemDiffScale Ks ψb μ θr θs lam) lam Θ := by
  rw [deriv_brooksCoreyPressure ψb lam hΘ, brooksCoreyConductivity, brooksCoreyDiffusivity,
    mualemDiffScale]
  have hpow : Θ ^ (2 / lam + 5 / 2) * Θ ^ (-(1 / lam) - 1) = Θ ^ (1 / lam + 3 / 2) := by
    rw [← Real.rpow_add hΘ]
    ring_nf
  calc
    Ks * Θ ^ (2 / lam + 5 / 2) / (μ * (θs - θr)) * (-ψb / lam * Θ ^ (-(1 / lam) - 1)) =
        (-(Ks * ψb) / (μ * (θs - θr)) * (1 / lam)) *
          (Θ ^ (2 / lam + 5 / 2) * Θ ^ (-(1 / lam) - 1)) := by
      simp only [div_eq_mul_inv]
      ring
    _ = -(Ks * ψb) / (μ * (θs - θr)) * (1 / lam) * Θ ^ (1 / lam + 3 / 2) := by rw [hpow]

/-- Multiplicative factorization $D(\Theta) = (K_s \psi_b) \widehat{D}(\Theta)$ for the
Brooks–Corey diffusivity. -/
theorem brooksCoreyDiffusivity_eq_mul_shape (Ks ψb μ θr θs lam Θ : ℝ) :
    brooksCoreyDiffusivity (mualemDiffScale Ks ψb μ θr θs lam) lam Θ =
      (Ks * ψb) * brooksCoreyShape μ θr θs lam Θ := by
  simp only [brooksCoreyDiffusivity, mualemDiffScale, brooksCoreyShape, div_eq_mul_inv, mul_inv]
  ring

/-- Strict positivity of the Brooks–Corey diffusivity for positive saturation $\Theta > 0$ under
physical parameter signs ($K_s > 0$, $\psi_b < 0$, $\mu > 0$, $\theta_r < \theta_s$,
$\lambda > 0$). -/
theorem brooksCoreyDiffusivity_pos {Ks ψb μ θr θs lam Θ : ℝ} (hKs : 0 < Ks) (hψb : ψb < 0)
    (hμ : 0 < μ) (hθ : θr < θs) (hlam : 0 < lam) (hΘ : 0 < Θ) :
    0 < brooksCoreyDiffusivity (mualemDiffScale Ks ψb μ θr θs lam) lam Θ := by
  have hnum : 0 < -(Ks * ψb) := neg_pos.mpr (mul_neg_of_pos_of_neg hKs hψb)
  have hden : 0 < μ * (θs - θr) := mul_pos hμ (sub_pos.mpr hθ)
  have hD₀ : 0 < mualemDiffScale Ks ψb μ θr θs lam :=
    mul_pos (div_pos hnum hden) (one_div_pos.mpr hlam)
  exact mul_pos hD₀ (Real.rpow_pos_of_pos hΘ _)

/-- Strict monotonicity of `brooksCoreyDiffusivity` on $[0, 1]$ for $D_0 > 0$ and $\lambda > 0$. -/
theorem strictMonoOn_brooksCoreyDiffusivity {D₀ lam : ℝ} (hD₀ : 0 < D₀) (hlam : 0 < lam) :
    StrictMonoOn (brooksCoreyDiffusivity D₀ lam) (Icc 0 1) := by
  intro Θ₁ hΘ₁ Θ₂ hΘ₂ hlt
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hΘ₁.1 hlt (by positivity)) hD₀

/-! ### 2. van Genuchten–Mualem (vG) Water Retention Model -/

/-- Mualem shape exponent $n = \lambda + 1$ in the constrained van Genuchten parametrization. -/
noncomputable def vanGenuchtenN (lam : ℝ) : ℝ := lam + 1

theorem vanGenuchtenN_def (lam : ℝ) : vanGenuchtenN lam = lam + 1 := rfl

/-- Mualem shape ratio $m = \lambda / (\lambda + 1)$ in the constrained van Genuchten
parametrization. -/
noncomputable def vanGenuchtenM (lam : ℝ) : ℝ := lam / (lam + 1)

theorem vanGenuchtenM_def (lam : ℝ) : vanGenuchtenM lam = lam / (lam + 1) := rfl

/-- Positivity of `vanGenuchtenN` for $\lambda > 0$. -/
theorem vanGenuchtenN_pos {lam : ℝ} (hlam : 0 < lam) : 0 < vanGenuchtenN lam := by
  rw [vanGenuchtenN]
  linarith

/-- Positivity of `vanGenuchtenM` for $\lambda > 0$. -/
theorem vanGenuchtenM_pos {lam : ℝ} (hlam : 0 < lam) : 0 < vanGenuchtenM lam := by
  rw [vanGenuchtenM]
  positivity

/-- Upper bound `vanGenuchtenM lam < 1` for $\lambda > 0$. -/
theorem vanGenuchtenM_lt_one {lam : ℝ} (hlam : 0 < lam) : vanGenuchtenM lam < 1 := by
  rw [vanGenuchtenM, div_lt_one (by linarith)]
  linarith

/-- Identity $m = \lambda / n$ under the Mualem constraint $n = \lambda + 1$. -/
theorem vanGenuchtenM_eq_div_vanGenuchtenN (lam : ℝ) :
    vanGenuchtenM lam = lam / vanGenuchtenN lam := rfl

/-- Identity $1 - m = 1 / (\lambda + 1)$ for $\lambda > 0$. -/
theorem one_sub_vanGenuchtenM {lam : ℝ} (hlam : 0 < lam) :
    1 - vanGenuchtenM lam = 1 / (lam + 1) := by
  have h1 : lam + 1 ≠ 0 := by linarith
  rw [vanGenuchtenM]
  field_simp
  ring

/-- Identity $1 / m - 1 = 1 / \lambda$ for $\lambda > 0$. -/
theorem one_div_vanGenuchtenM_sub_one {lam : ℝ} (hlam : 0 < lam) :
    1 / vanGenuchtenM lam - 1 = 1 / lam := by
  have h0 : lam ≠ 0 := hlam.ne'
  have h1 : lam + 1 ≠ 0 := by linarith
  rw [vanGenuchtenM]
  field_simp
  ring

/-- van Genuchten effective saturation $\Theta(\psi) = [1 + (\psi / \psi_b)^n]^{-\lambda / n}$
for $\psi \le 0$. -/
noncomputable def vanGenuchtenSaturation (ψb lam n ψ : ℝ) : ℝ :=
  (1 + (ψ / ψb) ^ n) ^ (-(lam / n))

theorem vanGenuchtenSaturation_def (ψb lam n ψ : ℝ) :
    vanGenuchtenSaturation ψb lam n ψ = (1 + (ψ / ψb) ^ n) ^ (-(lam / n)) := rfl

@[simp, grind =]
theorem vanGenuchtenSaturation_zero (ψb lam : ℝ) {n : ℝ} (hn : n ≠ 0) :
    vanGenuchtenSaturation ψb lam n 0 = 1 := by
  rw [vanGenuchtenSaturation, zero_div, Real.zero_rpow hn, add_zero, Real.one_rpow]

/-- Inverse van Genuchten capillary pressure head
$\psi(\Theta) = \psi_b (\Theta^{-n / \lambda} - 1)^{1 / n}$ on $(0, 1]$. -/
noncomputable def vanGenuchtenPressure (ψb lam n Θ : ℝ) : ℝ :=
  ψb * (Θ ^ (-(n / lam)) - 1) ^ (1 / n)

theorem vanGenuchtenPressure_def (ψb lam n Θ : ℝ) :
    vanGenuchtenPressure ψb lam n Θ = ψb * (Θ ^ (-(n / lam)) - 1) ^ (1 / n) := rfl

@[simp, grind =]
theorem vanGenuchtenPressure_one (ψb lam : ℝ) {n : ℝ} (hn : n ≠ 0) :
    vanGenuchtenPressure ψb lam n 1 = 0 := by
  rw [vanGenuchtenPressure, Real.one_rpow, sub_self, Real.zero_rpow (one_div_ne_zero hn), mul_zero]

/-- Auxiliary saturation variable $\omega(\Theta) = (1 - \Theta^{1/m})^m$ in the
van Genuchten–Mualem model. -/
noncomputable def vanGenuchtenOmega (m Θ : ℝ) : ℝ := (1 - Θ ^ (1 / m)) ^ m

theorem vanGenuchtenOmega_def (m Θ : ℝ) : vanGenuchtenOmega m Θ = (1 - Θ ^ (1 / m)) ^ m := rfl

@[simp, grind =]
theorem vanGenuchtenOmega_zero {m : ℝ} (hm : m ≠ 0) : vanGenuchtenOmega m 0 = 1 := by
  rw [vanGenuchtenOmega, Real.zero_rpow (one_div_ne_zero hm), sub_zero, Real.one_rpow]

@[simp, grind =]
theorem vanGenuchtenOmega_one {m : ℝ} (hm : m ≠ 0) : vanGenuchtenOmega m 1 = 0 := by
  rw [vanGenuchtenOmega, Real.one_rpow, sub_self, Real.zero_rpow hm]

/-- Exact van Genuchten–Mualem hydraulic conductivity
$K(\Theta) = K_s \Theta^{1/2} [1 - (1 - \Theta^{1/m})^m]^2$. -/
noncomputable def vanGenuchtenConductivity (Ks m Θ : ℝ) : ℝ :=
  Ks * Θ ^ ((1 : ℝ) / 2) * (1 - (1 - Θ ^ (1 / m)) ^ m) ^ 2

theorem vanGenuchtenConductivity_def (Ks m Θ : ℝ) :
    vanGenuchtenConductivity Ks m Θ =
      Ks * Θ ^ ((1 : ℝ) / 2) * (1 - (1 - Θ ^ (1 / m)) ^ m) ^ 2 := rfl

@[simp, grind =]
theorem vanGenuchtenConductivity_zero (Ks m : ℝ) : vanGenuchtenConductivity Ks m 0 = 0 := by
  rw [vanGenuchtenConductivity, Real.zero_rpow (by norm_num : ((1 : ℝ) / 2) ≠ 0), mul_zero,
    zero_mul]

@[simp, grind =]
theorem vanGenuchtenConductivity_one (Ks : ℝ) {m : ℝ} (hm : m ≠ 0) :
    vanGenuchtenConductivity Ks m 1 = Ks := by
  rw [vanGenuchtenConductivity, Real.one_rpow, Real.one_rpow, sub_self, Real.zero_rpow hm,
    sub_zero, one_pow, mul_one, mul_one]

/-- Literal un-squared formula $K_s \Theta^{1/2}[1 - (1 - \Theta^{1/m})^m]$ omitting the outer
exponent $2$ on the Mualem integral factor. -/
noncomputable def vanGenuchtenConductivityPrinted (Ks m Θ : ℝ) : ℝ :=
  Ks * Θ ^ ((1 : ℝ) / 2) * (1 - (1 - Θ ^ (1 / m)) ^ m)

theorem vanGenuchtenConductivityPrinted_def (Ks m Θ : ℝ) :
    vanGenuchtenConductivityPrinted Ks m Θ =
      Ks * Θ ^ ((1 : ℝ) / 2) * (1 - (1 - Θ ^ (1 / m)) ^ m) := rfl

/-- van Genuchten–Mualem nonlinear saturation diffusivity
$D(\Theta) = D_0 [1 - (1 - \Theta^{1/m})^m]^2 (1 - \Theta^{1/m})^{-m} / \Theta^{1/\lambda + 1/2}$.
-/
noncomputable def vanGenuchtenDiffusivity (D₀ lam m Θ : ℝ) : ℝ :=
  D₀ * ((1 - (1 - Θ ^ (1 / m)) ^ m) ^ 2 * (1 - Θ ^ (1 / m)) ^ (-m)) / Θ ^ (1 / lam + 1 / 2)

theorem vanGenuchtenDiffusivity_def (D₀ lam m Θ : ℝ) :
    vanGenuchtenDiffusivity D₀ lam m Θ =
      D₀ * ((1 - (1 - Θ ^ (1 / m)) ^ m) ^ 2 * (1 - Θ ^ (1 / m)) ^ (-m)) /
        Θ ^ (1 / lam + 1 / 2) := rfl

/-- Transport-normalized van Genuchten–Mualem diffusivity factor $\widehat{D}(\Theta)$ satisfying
$D(\Theta) = (K_s \psi_b) \widehat{D}(\Theta)$. -/
noncomputable def vanGenuchtenShape (μ θr θs lam Θ : ℝ) : ℝ :=
  -(1 / (μ * (θs - θr) * lam)) *
    ((1 - (1 - Θ ^ (1 / vanGenuchtenM lam)) ^ vanGenuchtenM lam) ^ 2 *
      (1 - Θ ^ (1 / vanGenuchtenM lam)) ^ (-vanGenuchtenM lam)) /
    Θ ^ (1 / lam + 1 / 2)

theorem vanGenuchtenShape_def (μ θr θs lam Θ : ℝ) :
    vanGenuchtenShape μ θr θs lam Θ =
      -(1 / (μ * (θs - θr) * lam)) *
        ((1 - (1 - Θ ^ (1 / vanGenuchtenM lam)) ^ vanGenuchtenM lam) ^ 2 *
          (1 - Θ ^ (1 / vanGenuchtenM lam)) ^ (-vanGenuchtenM lam)) /
        Θ ^ (1 / lam + 1 / 2) := rfl

/-- On the unsaturated pressure half-line $(-\infty, 0]$, `vanGenuchtenSaturation` takes values in
$(0, 1]$. -/
theorem vanGenuchtenSaturation_mem_Ioc {ψb lam n ψ : ℝ} (hψb : ψb < 0) (hlam : 0 < lam)
    (hn : 0 < n) (hψ : ψ ≤ 0) : vanGenuchtenSaturation ψb lam n ψ ∈ Ioc 0 1 := by
  have hdiv : 0 ≤ ψ / ψb := div_nonneg_of_nonpos hψ hψb.le
  have hbase_ge : 1 ≤ 1 + (ψ / ψb) ^ n := le_add_of_nonneg_right (Real.rpow_nonneg hdiv n)
  have hbase_pos : 0 < 1 + (ψ / ψb) ^ n := zero_lt_one.trans_le hbase_ge
  refine ⟨Real.rpow_pos_of_pos hbase_pos _, ?_⟩
  rw [vanGenuchtenSaturation, Real.rpow_neg hbase_pos.le]
  exact inv_le_one_of_one_le₀ (Real.one_le_rpow hbase_ge (div_pos hlam hn).le)

/-- On $(0, 1]$, `vanGenuchtenPressure` is nonpositive when $\psi_b < 0$, $\lambda > 0$, and
$n > 0$. -/
theorem vanGenuchtenPressure_nonpos {ψb lam n Θ : ℝ} (hψb : ψb < 0) (hlam : 0 < lam)
    (hn : 0 < n) (hΘ : Θ ∈ Ioc 0 1) : vanGenuchtenPressure ψb lam n Θ ≤ 0 := by
  have hpow_pos : 0 < Θ ^ (n / lam) := Real.rpow_pos_of_pos hΘ.1 _
  have hpow_le : Θ ^ (n / lam) ≤ 1 := Real.rpow_le_one hΘ.1.le hΘ.2 (div_pos hn hlam).le
  have hinv_ge : 1 ≤ Θ ^ (-(n / lam)) := by
    rw [Real.rpow_neg hΘ.1.le]
    exact (one_le_inv₀ hpow_pos).mpr hpow_le
  have hsub : 0 ≤ Θ ^ (-(n / lam)) - 1 := sub_nonneg.mpr hinv_ge
  exact mul_nonpos_of_nonpos_of_nonneg hψb.le (Real.rpow_nonneg hsub _)

/-- Evaluating `vanGenuchtenPressure` on `vanGenuchtenSaturation` recovers any nonpositive
pressure head $\psi \le 0$. -/
theorem vanGenuchtenPressure_saturation {ψb lam n ψ : ℝ} (hψb : ψb < 0) (hlam : 0 < lam)
    (hn : 0 < n) (hψ : ψ ≤ 0) :
    vanGenuchtenPressure ψb lam n (vanGenuchtenSaturation ψb lam n ψ) = ψ := by
  have hdiv : 0 ≤ ψ / ψb := div_nonneg_of_nonpos hψ hψb.le
  have hbase : 0 ≤ 1 + (ψ / ψb) ^ n := by positivity
  have hexp₁ : -(lam / n) * -(n / lam) = 1 := by
    have : lam ≠ 0 := hlam.ne'
    have : n ≠ 0 := hn.ne'
    field_simp
  have hexp₂ : n * (1 / n) = 1 := mul_one_div_cancel hn.ne'
  rw [vanGenuchtenPressure, vanGenuchtenSaturation, ← Real.rpow_mul hbase, hexp₁, Real.rpow_one,
    add_sub_cancel_left, ← Real.rpow_mul hdiv, hexp₂, Real.rpow_one, mul_div_cancel₀ _ hψb.ne]

/-- Evaluating `vanGenuchtenSaturation` on `vanGenuchtenPressure` recovers any effective saturation
$\Theta \in (0, 1]$. -/
theorem vanGenuchtenSaturation_pressure {ψb lam n Θ : ℝ} (hψb : ψb < 0) (hlam : 0 < lam)
    (hn : 0 < n) (hΘ : Θ ∈ Ioc 0 1) :
    vanGenuchtenSaturation ψb lam n (vanGenuchtenPressure ψb lam n Θ) = Θ := by
  have hpow_le : Θ ^ (n / lam) ≤ 1 := Real.rpow_le_one hΘ.1.le hΘ.2 (div_pos hn hlam).le
  have hinv_ge : 1 ≤ Θ ^ (-(n / lam)) := by
    rw [Real.rpow_neg hΘ.1.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos hΘ.1 _)).mpr hpow_le
  have hsub : 0 ≤ Θ ^ (-(n / lam)) - 1 := sub_nonneg.mpr hinv_ge
  have hexp₁ : 1 / n * n = 1 := one_div_mul_cancel hn.ne'
  have hexp₂ : -(n / lam) * -(lam / n) = 1 := by
    have : lam ≠ 0 := hlam.ne'
    have : n ≠ 0 := hn.ne'
    field_simp
  rw [vanGenuchtenSaturation, vanGenuchtenPressure, mul_div_cancel_left₀ _ hψb.ne,
    ← Real.rpow_mul hsub, hexp₁, Real.rpow_one, add_sub_cancel, ← Real.rpow_mul hΘ.1.le, hexp₂,
    Real.rpow_one]

/-- `vanGenuchtenSaturation` restricts to a bijection from $(-\infty, 0]$ onto $(0, 1]$. -/
theorem bijOn_vanGenuchtenSaturation {ψb lam n : ℝ} (hψb : ψb < 0) (hlam : 0 < lam)
    (hn : 0 < n) : BijOn (vanGenuchtenSaturation ψb lam n) (Iic 0) (Ioc 0 1) := by
  refine ⟨fun ψ hψ ↦ vanGenuchtenSaturation_mem_Ioc hψb hlam hn hψ, ?_, ?_⟩
  · intro ψ₁ hψ₁ ψ₂ hψ₂ heq
    rw [← vanGenuchtenPressure_saturation hψb hlam hn hψ₁,
      ← vanGenuchtenPressure_saturation hψb hlam hn hψ₂, heq]
  · intro Θ hΘ
    exact ⟨vanGenuchtenPressure ψb lam n Θ, vanGenuchtenPressure_nonpos hψb hlam hn hΘ,
      vanGenuchtenSaturation_pressure hψb hlam hn hΘ⟩

/-- `vanGenuchtenSaturation` is strictly increasing on $(-\infty, 0]$. -/
theorem strictMonoOn_vanGenuchtenSaturation {ψb lam n : ℝ} (hψb : ψb < 0) (hlam : 0 < lam)
    (hn : 0 < n) : StrictMonoOn (vanGenuchtenSaturation ψb lam n) (Iic 0) := by
  intro ψ₁ hψ₁ ψ₂ hψ₂ hlt
  have hdiv₂ : 0 ≤ ψ₂ / ψb := div_nonneg_of_nonpos hψ₂ hψb.le
  have hdiv₁ : 0 ≤ ψ₁ / ψb := div_nonneg_of_nonpos hψ₁ hψb.le
  have hdiv_lt : ψ₂ / ψb < ψ₁ / ψb := by
    simpa only [div_eq_mul_inv] using mul_lt_mul_of_neg_right hlt (inv_lt_zero.mpr hψb)
  have hpow_lt : (ψ₂ / ψb) ^ n < (ψ₁ / ψb) ^ n := Real.rpow_lt_rpow hdiv₂ hdiv_lt hn
  have hb₂ : 0 < 1 + (ψ₂ / ψb) ^ n := by positivity
  have hb₁ : 0 < 1 + (ψ₁ / ψb) ^ n := by positivity
  have hb_lt : 1 + (ψ₂ / ψb) ^ n < 1 + (ψ₁ / ψb) ^ n := by linarith
  rw [vanGenuchtenSaturation, vanGenuchtenSaturation, Real.rpow_neg hb₁.le, Real.rpow_neg hb₂.le]
  exact inv_strictAnti₀ (Real.rpow_pos_of_pos hb₂ _)
    (Real.rpow_lt_rpow hb₂.le hb_lt (div_pos hlam hn))

/-- `vanGenuchtenPressure` is strictly increasing on $(0, 1]$. -/
theorem strictMonoOn_vanGenuchtenPressure {ψb lam n : ℝ} (hψb : ψb < 0) (hlam : 0 < lam)
    (hn : 0 < n) : StrictMonoOn (vanGenuchtenPressure ψb lam n) (Ioc 0 1) := by
  intro Θ₁ hΘ₁ Θ₂ hΘ₂ hlt
  have hpow : Θ₁ ^ (n / lam) < Θ₂ ^ (n / lam) :=
    Real.rpow_lt_rpow hΘ₁.1.le hlt (div_pos hn hlam)
  have hinv : Θ₂ ^ (-(n / lam)) < Θ₁ ^ (-(n / lam)) := by
    rw [Real.rpow_neg hΘ₁.1.le, Real.rpow_neg hΘ₂.1.le]
    exact inv_strictAnti₀ (Real.rpow_pos_of_pos hΘ₁.1 _) hpow
  have hpow₂_le : Θ₂ ^ (n / lam) ≤ 1 := Real.rpow_le_one hΘ₂.1.le hΘ₂.2 (div_pos hn hlam).le
  have hsub₂_nonneg : 0 ≤ Θ₂ ^ (-(n / lam)) - 1 := by
    rw [sub_nonneg, Real.rpow_neg hΘ₂.1.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos hΘ₂.1 _)).mpr hpow₂_le
  have hrpow : (Θ₂ ^ (-(n / lam)) - 1) ^ (1 / n) < (Θ₁ ^ (-(n / lam)) - 1) ^ (1 / n) :=
    Real.rpow_lt_rpow hsub₂_nonneg (sub_lt_sub_right hinv 1) (one_div_pos.mpr hn)
  exact mul_lt_mul_of_neg_left hrpow hψb

/-- Algebraic simplification of $(s^{-(1/m)} - 1)$ on $s \in (0, 1)$. -/
private lemma rpow_neg_one_div_sub_one_eq (m : ℝ) {s : ℝ} (hs : s ∈ Ioo 0 1) :
    s ^ (-(1 / m)) - 1 = (1 - s ^ (1 / m)) * s ^ (-(1 / m)) := by
  have hs_pow_ne : s ^ (1 / m) ≠ 0 := (Real.rpow_pos_of_pos hs.1 _).ne'
  rw [Real.rpow_neg hs.1.le]
  field_simp

/-- Pointwise identity matching the derivative of $1 - (1 - s^{1/m})^m$ to the reciprocal Mualem
integrand $((s^{-(\lambda+1)/\lambda} - 1)^{1/(\lambda+1)})^{-1}$ on $(0, 1)$. -/
private lemma vanGenuchten_mualem_integrand_eq {lam s : ℝ} (hlam : 0 < lam) (hs : s ∈ Ioo 0 1) :
    ((s ^ (-((lam + 1) / lam)) - 1) ^ (1 / (lam + 1)))⁻¹ =
      s ^ (1 / vanGenuchtenM lam - 1) *
        (1 - s ^ (1 / vanGenuchtenM lam)) ^ (vanGenuchtenM lam - 1) := by
  set m := vanGenuchtenM lam
  have hm : 0 < m := vanGenuchtenM_pos hlam
  have hm_ne : m ≠ 0 := hm.ne'
  have h1m : 1 / m = (lam + 1) / lam := by
    dsimp only [m, vanGenuchtenM]
    have : lam ≠ 0 := hlam.ne'
    have : lam + 1 ≠ 0 := by linarith
    field_simp
  have h1sub : 1 - m = 1 / (lam + 1) := one_sub_vanGenuchtenM hlam
  have h1s_pos : 0 < 1 - s ^ (1 / m) :=
    sub_pos.mpr (Real.rpow_lt_one hs.1.le hs.2 (one_div_pos.mpr hm))
  have hs_neg_nonneg : 0 ≤ s ^ (-(1 / m)) := Real.rpow_nonneg hs.1.le _
  rw [← h1m, ← h1sub, rpow_neg_one_div_sub_one_eq m hs,
    Real.mul_rpow h1s_pos.le hs_neg_nonneg, ← Real.rpow_mul hs.1.le, mul_inv,
    ← Real.rpow_neg h1s_pos.le, ← Real.rpow_neg hs.1.le]
  have hexp₁ : -(1 - m) = m - 1 := by ring
  have hexp₂ : -(-(1 / m) * (1 - m)) = 1 / m - 1 := by field_simp
  rw [hexp₁, hexp₂, mul_comm]

/-- Closed-form evaluation of Mualem's reciprocal-pressure integral for the constrained
van Genuchten curve ($n = \lambda + 1$) across the entire saturation interval $\Theta \in [0, 1]$,
including the improper upper endpoint $\Theta = 1$. -/
theorem integral_inv_vanGenuchtenPressure (ψb : ℝ) {lam Θ : ℝ} (hlam : 0 < lam)
    (hΘ : Θ ∈ Icc 0 1) :
    (∫ s in (0 : ℝ)..Θ, (vanGenuchtenPressure ψb lam (lam + 1) s)⁻¹) =
      ψb⁻¹ * (1 - (1 - Θ ^ (1 / vanGenuchtenM lam)) ^ vanGenuchtenM lam) := by
  set m := vanGenuchtenM lam
  have hm : 0 < m := vanGenuchtenM_pos hlam
  let g : ℝ → ℝ := fun s ↦ 1 - (1 - s ^ (1 / m)) ^ m
  let g' : ℝ → ℝ := fun s ↦ ((s ^ (-((lam + 1) / lam)) - 1) ^ (1 / (lam + 1)))⁻¹
  have hfactor : ∀ s, (vanGenuchtenPressure ψb lam (lam + 1) s)⁻¹ = ψb⁻¹ * g' s := fun s ↦ by
    rw [vanGenuchtenPressure, mul_inv]
  simp_rw [hfactor, intervalIntegral.integral_const_mul]
  congr 1
  have hcont : ContinuousOn g (Icc 0 Θ) :=
    (continuous_const.sub ((continuous_const.sub
      (continuous_id.rpow_const fun _ ↦ Or.inr (one_div_nonneg.mpr hm.le))).rpow_const
      fun _ ↦ Or.inr hm.le)).continuousOn
  have hderiv : ∀ s ∈ Ioo 0 Θ, HasDerivAt g (g' s) s := by
    intro s hs
    have hs01 : s ∈ Ioo 0 1 := ⟨hs.1, hs.2.trans_le hΘ.2⟩
    have h1s_pos : 0 < 1 - s ^ (1 / m) :=
      sub_pos.mpr (Real.rpow_lt_one hs01.1.le hs01.2 (one_div_pos.mpr hm))
    have hd1 : HasDerivAt (fun x : ℝ ↦ x ^ (1 / m)) (1 * (1 / m) * s ^ (1 / m - 1)) s :=
      (hasDerivAt_id s).rpow_const (Or.inl hs01.1.ne')
    have hd2 : HasDerivAt (fun x : ℝ ↦ 1 - x ^ (1 / m)) (-(1 * (1 / m) * s ^ (1 / m - 1))) s :=
      hd1.const_sub 1
    have hd3 : HasDerivAt (fun x : ℝ ↦ (1 - x ^ (1 / m)) ^ m)
        (-(1 * (1 / m) * s ^ (1 / m - 1)) * m * (1 - s ^ (1 / m)) ^ (m - 1)) s :=
      hd2.rpow_const (Or.inl h1s_pos.ne')
    have hd4 : HasDerivAt g
        (-(-(1 * (1 / m) * s ^ (1 / m - 1)) * m * (1 - s ^ (1 / m)) ^ (m - 1))) s :=
      hd3.const_sub 1
    refine hd4.congr_deriv ?_
    rw [show g' s = s ^ (1 / m - 1) * (1 - s ^ (1 / m)) ^ (m - 1) from
      vanGenuchten_mualem_integrand_eq hlam hs01]
    have hm_ne : m ≠ 0 := hm.ne'
    field_simp
  have hnonneg : ∀ s ∈ Ioo 0 Θ, 0 ≤ g' s := by
    intro s hs
    have hs01 : s ∈ Ioo 0 1 := ⟨hs.1, hs.2.trans_le hΘ.2⟩
    have h1s_pos : 0 < 1 - s ^ (1 / m) :=
      sub_pos.mpr (Real.rpow_lt_one hs01.1.le hs01.2 (one_div_pos.mpr hm))
    rw [show g' s = s ^ (1 / m - 1) * (1 - s ^ (1 / m)) ^ (m - 1) from
      vanGenuchten_mualem_integrand_eq hlam hs01]
    exact mul_nonneg (Real.rpow_nonneg hs01.1.le _) (Real.rpow_nonneg h1s_pos.le _)
  have hint : IntervalIntegrable g' volume 0 Θ :=
    intervalIntegral.intervalIntegrable_deriv_of_nonneg (g := g)
      (by rwa [uIcc_of_le hΘ.1])
      (by rwa [min_eq_left hΘ.1, max_eq_right hΘ.1])
      (by rwa [min_eq_left hΘ.1, max_eq_right hΘ.1])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hΘ.1 hcont hderiv hint]
  dsimp only [g]
  rw [Real.zero_rpow (one_div_ne_zero hm.ne'), sub_zero, Real.one_rpow, sub_self, sub_zero]

/-- Total improper Mualem integral on $[0, 1]$ for the constrained van Genuchten curve equals
$\psi_b^{-1}$. -/
theorem integral_inv_vanGenuchtenPressure_one (ψb : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    (∫ s in (0 : ℝ)..1, (vanGenuchtenPressure ψb lam (lam + 1) s)⁻¹) = ψb⁻¹ := by
  rw [integral_inv_vanGenuchtenPressure ψb hlam ⟨zero_le_one, le_rfl⟩, Real.one_rpow, sub_self,
    Real.zero_rpow (vanGenuchtenM_pos hlam).ne', sub_zero, mul_one]

/-- Exact derivation of `vanGenuchtenConductivity` (with the outer exponent $2$) from Mualem's
integral formula across $[0, 1]$ for $\psi_b \ne 0$ and $\lambda > 0$. -/
theorem vanGenuchtenConductivity_eq_mualem (Ks : ℝ) {ψb lam Θ : ℝ} (hψb : ψb ≠ 0) (hlam : 0 < lam)
    (hΘ : Θ ∈ Icc 0 1) :
    Ks * Θ ^ ((1 : ℝ) / 2) *
        ((∫ s in (0 : ℝ)..Θ, (vanGenuchtenPressure ψb lam (lam + 1) s)⁻¹) /
          (∫ s in (0 : ℝ)..1, (vanGenuchtenPressure ψb lam (lam + 1) s)⁻¹)) ^ 2 =
      vanGenuchtenConductivity Ks (vanGenuchtenM lam) Θ := by
  rw [integral_inv_vanGenuchtenPressure ψb hlam hΘ,
    integral_inv_vanGenuchtenPressure_one ψb hlam,
    mul_div_cancel_left₀ _ (inv_ne_zero hψb), vanGenuchtenConductivity]

/-- Derivative of `vanGenuchtenPressure` at $\Theta \in (0, 1)$ for general $\lambda > 0$ and
$n > 0$. -/
theorem hasDerivAt_vanGenuchtenPressure (ψb : ℝ) {lam n Θ : ℝ} (hlam : 0 < lam) (hn : 0 < n)
    (hΘ : Θ ∈ Ioo 0 1) :
    HasDerivAt (vanGenuchtenPressure ψb lam n)
      ((-ψb / lam) * Θ ^ (-(n / lam) - 1) * (Θ ^ (-(n / lam)) - 1) ^ (1 / n - 1)) Θ := by
  have hpow_lt : Θ ^ (n / lam) < 1 := Real.rpow_lt_one hΘ.1.le hΘ.2 (div_pos hn hlam)
  have hsub_pos : 0 < Θ ^ (-(n / lam)) - 1 := by
    rw [sub_pos, Real.rpow_neg hΘ.1.le]
    exact (one_lt_inv₀ (Real.rpow_pos_of_pos hΘ.1 _)).mpr hpow_lt
  have hd1 : HasDerivAt (fun x : ℝ ↦ x ^ (-(n / lam)) - 1)
      (-(n / lam) * Θ ^ (-(n / lam) - 1)) Θ :=
    (Real.hasDerivAt_rpow_const (Or.inl hΘ.1.ne')).sub_const 1
  have hd2 := (hd1.rpow_const (p := 1 / n) (Or.inl hsub_pos.ne')).const_mul ψb
  refine hd2.congr_deriv ?_
  have hn_ne : n ≠ 0 := hn.ne'
  field_simp

/-- Simplified derivative of `vanGenuchtenPressure` under the Mualem constraint $n = \lambda + 1$
on $\Theta \in (0, 1)$. -/
theorem hasDerivAt_vanGenuchtenPressure_mualem (ψb : ℝ) {lam Θ : ℝ} (hlam : 0 < lam)
    (hΘ : Θ ∈ Ioo 0 1) :
    HasDerivAt (vanGenuchtenPressure ψb lam (lam + 1))
      ((-ψb / lam) * (1 - Θ ^ (1 / vanGenuchtenM lam)) ^ (-vanGenuchtenM lam) *
        Θ ^ (-(1 / lam + 1))) Θ := by
  have hn : 0 < lam + 1 := by linarith
  refine (hasDerivAt_vanGenuchtenPressure ψb hlam hn hΘ).congr_deriv ?_
  set m := vanGenuchtenM lam
  have hm : 0 < m := vanGenuchtenM_pos hlam
  have h1m : (lam + 1) / lam = 1 / m := by
    dsimp only [m, vanGenuchtenM]
    have : lam ≠ 0 := hlam.ne'
    have : lam + 1 ≠ 0 := by linarith
    field_simp
  have h1n : 1 / (lam + 1) - 1 = -m := by
    have : 1 / (lam + 1) = 1 - m := (one_sub_vanGenuchtenM hlam).symm
    linarith
  have h1s_pos : 0 < 1 - Θ ^ (1 / m) :=
    sub_pos.mpr (Real.rpow_lt_one hΘ.1.le hΘ.2 (one_div_pos.mpr hm))
  rw [h1m, h1n, rpow_neg_one_div_sub_one_eq m hΘ,
    Real.mul_rpow h1s_pos.le (Real.rpow_nonneg hΘ.1.le _), ← Real.rpow_mul hΘ.1.le]
  have hexp₁ : -(1 / m) * -m = 1 := by
    have : m ≠ 0 := hm.ne'
    field_simp
  rw [hexp₁, Real.rpow_one]
  have hmul : Θ ^ (-(1 / m) - 1) * ((1 - Θ ^ (1 / m)) ^ (-m) * Θ) =
      (1 - Θ ^ (1 / m)) ^ (-m) * (Θ ^ (-(1 / m) - 1) * Θ ^ (1 : ℝ)) := by
    rw [Real.rpow_one]
    ring
  rw [mul_assoc (-ψb / lam), hmul, ← Real.rpow_add hΘ.1]
  have hexp₂ : -(1 / m) - 1 + 1 = -(1 / lam + 1) := by
    have := one_div_vanGenuchtenM_sub_one hlam
    linarith
  rw [hexp₂, mul_assoc]

/-- Pointwise `deriv` formula for `vanGenuchtenPressure` under $n = \lambda + 1$ on $(0, 1)$. -/
theorem deriv_vanGenuchtenPressure_mualem (ψb : ℝ) {lam Θ : ℝ} (hlam : 0 < lam)
    (hΘ : Θ ∈ Ioo 0 1) :
    deriv (vanGenuchtenPressure ψb lam (lam + 1)) Θ =
      (-ψb / lam) * (1 - Θ ^ (1 / vanGenuchtenM lam)) ^ (-vanGenuchtenM lam) *
        Θ ^ (-(1 / lam + 1)) :=
  (hasDerivAt_vanGenuchtenPressure_mualem ψb hlam hΘ).deriv

/-- Exact Darcy reconstruction of `vanGenuchtenDiffusivity` from `vanGenuchtenConductivity` and
`vanGenuchtenPressure` on $\Theta \in (0, 1)$ for $\lambda > 0$. -/
theorem vanGenuchtenDiffusivity_eq_darcy (Ks ψb μ θr θs : ℝ) {lam Θ : ℝ} (hlam : 0 < lam)
    (hΘ : Θ ∈ Ioo 0 1) :
    vanGenuchtenConductivity Ks (vanGenuchtenM lam) Θ / (μ * (θs - θr)) *
        deriv (vanGenuchtenPressure ψb lam (lam + 1)) Θ =
      vanGenuchtenDiffusivity (mualemDiffScale Ks ψb μ θr θs lam) lam (vanGenuchtenM lam) Θ := by
  rw [deriv_vanGenuchtenPressure_mualem ψb hlam hΘ, vanGenuchtenConductivity,
    vanGenuchtenDiffusivity, mualemDiffScale]
  have hpow : Θ ^ ((1 : ℝ) / 2) * Θ ^ (-(1 / lam + 1)) = (Θ ^ (1 / lam + 1 / 2))⁻¹ := by
    rw [← Real.rpow_add hΘ.1, ← Real.rpow_neg hΘ.1.le]
    ring_nf
  set A := (1 - (1 - Θ ^ (1 / vanGenuchtenM lam)) ^ vanGenuchtenM lam) ^ 2
  set B := (1 - Θ ^ (1 / vanGenuchtenM lam)) ^ (-vanGenuchtenM lam)
  calc
    Ks * Θ ^ ((1 : ℝ) / 2) * A / (μ * (θs - θr)) * ((-ψb / lam) * B * Θ ^ (-(1 / lam + 1))) =
        (-(Ks * ψb) / (μ * (θs - θr)) * (1 / lam)) * (A * B) *
          (Θ ^ ((1 : ℝ) / 2) * Θ ^ (-(1 / lam + 1))) := by
      simp only [div_eq_mul_inv]
      ring
    _ = -(Ks * ψb) / (μ * (θs - θr)) * (1 / lam) * (A * B) / Θ ^ (1 / lam + 1 / 2) := by
      rw [hpow]
      simp only [div_eq_mul_inv]

/-- Equivalent $\omega$-formulation
$D(\Theta) = D_0 \frac{(1 - \omega)^2}{\omega} \Theta^{1/2 - 1/m}$ of `vanGenuchtenDiffusivity`
on $\Theta \in (0, 1)$ for $\lambda > 0$. -/
theorem vanGenuchtenDiffusivity_eq_omega (D₀ : ℝ) {lam Θ : ℝ} (hlam : 0 < lam)
    (hΘ : Θ ∈ Ioo 0 1) :
    vanGenuchtenDiffusivity D₀ lam (vanGenuchtenM lam) Θ =
      D₀ * ((1 - vanGenuchtenOmega (vanGenuchtenM lam) Θ) ^ 2 /
          vanGenuchtenOmega (vanGenuchtenM lam) Θ) *
        Θ ^ ((1 : ℝ) / 2 - 1 / vanGenuchtenM lam) := by
  set m := vanGenuchtenM lam
  have hm : 0 < m := vanGenuchtenM_pos hlam
  have h1s : 0 ≤ 1 - Θ ^ (1 / m) :=
    sub_nonneg.mpr (Real.rpow_le_one hΘ.1.le hΘ.2.le (one_div_nonneg.mpr hm.le))
  have hexp : (1 : ℝ) / 2 - 1 / m = -(1 / lam + 1 / 2) := by
    have := one_div_vanGenuchtenM_sub_one hlam
    linarith
  rw [vanGenuchtenDiffusivity, vanGenuchtenOmega, Real.rpow_neg h1s, hexp, Real.rpow_neg hΘ.1.le]
  simp only [div_eq_mul_inv]

/-- Multiplicative factorization $D(\Theta) = (K_s \psi_b) \widehat{D}(\Theta)$ for the
van Genuchten–Mualem diffusivity. -/
theorem vanGenuchtenDiffusivity_eq_mul_shape (Ks ψb μ θr θs lam Θ : ℝ) :
    vanGenuchtenDiffusivity (mualemDiffScale Ks ψb μ θr θs lam) lam (vanGenuchtenM lam) Θ =
      (Ks * ψb) * vanGenuchtenShape μ θr θs lam Θ := by
  simp only [vanGenuchtenDiffusivity, mualemDiffScale, vanGenuchtenShape, div_eq_mul_inv, mul_inv]
  ring

/-- Strict positivity of `vanGenuchtenDiffusivity` on $\Theta \in (0, 1)$ under physical parameter
signs ($K_s > 0$, $\psi_b < 0$, $\mu > 0$, $\theta_r < \theta_s$, $\lambda > 0$). -/
theorem vanGenuchtenDiffusivity_pos {Ks ψb μ θr θs lam Θ : ℝ} (hKs : 0 < Ks) (hψb : ψb < 0)
    (hμ : 0 < μ) (hθ : θr < θs) (hlam : 0 < lam) (hΘ : Θ ∈ Ioo 0 1) :
    0 < vanGenuchtenDiffusivity (mualemDiffScale Ks ψb μ θr θs lam) lam (vanGenuchtenM lam) Θ := by
  set m := vanGenuchtenM lam
  have hm : 0 < m := vanGenuchtenM_pos hlam
  have hD₀ : 0 < mualemDiffScale Ks ψb μ θr θs lam :=
    mul_pos (div_pos (neg_pos.mpr (mul_neg_of_pos_of_neg hKs hψb))
      (mul_pos hμ (sub_pos.mpr hθ))) (one_div_pos.mpr hlam)
  have h1s_pos : 0 < 1 - Θ ^ (1 / m) :=
    sub_pos.mpr (Real.rpow_lt_one hΘ.1.le hΘ.2 (one_div_pos.mpr hm))
  have h1s_lt : 1 - Θ ^ (1 / m) < 1 := sub_lt_self 1 (Real.rpow_pos_of_pos hΘ.1 _)
  have homega_lt : (1 - Θ ^ (1 / m)) ^ m < 1 := Real.rpow_lt_one h1s_pos.le h1s_lt hm
  have hsq_pos : 0 < (1 - (1 - Θ ^ (1 / m)) ^ m) ^ 2 := sq_pos_of_pos (sub_pos.mpr homega_lt)
  have hneg_pos : 0 < (1 - Θ ^ (1 / m)) ^ (-m) := Real.rpow_pos_of_pos h1s_pos _
  have hden_pos : 0 < Θ ^ (1 / lam + 1 / 2) := Real.rpow_pos_of_pos hΘ.1 _
  rw [vanGenuchtenDiffusivity]
  positivity

/-- Evaluation of $(1 - (3/5)^{1/m})^m = 4/5$ at $m = \mathrm{vanGenuchtenM}(1) = 1/2$. -/
private lemma vanGenuchtenOmega_one_three_fifths :
    (1 - (3 / 5 : ℝ) ^ (1 / vanGenuchtenM 1)) ^ vanGenuchtenM 1 = 4 / 5 := by
  have hm : vanGenuchtenM 1 = 1 / 2 := by rw [vanGenuchtenM_def]; norm_num
  have h1m : 1 / vanGenuchtenM 1 = (2 : ℕ) := by rw [hm]; norm_num
  rw [h1m, Real.rpow_natCast, hm]
  have hsq : (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5 : ℝ) ^ (2 : ℕ) := by norm_num
  rw [hsq, ← Real.rpow_natCast (4 / 5 : ℝ) 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4 / 5)]
  norm_num

/-- Distinctness of `vanGenuchtenConductivityPrinted` and `vanGenuchtenConductivity` at $K_s = 1$,
$\lambda = 1$, $\Theta = 3/5$. -/
private lemma vanGenuchtenConductivityPrinted_ne_exact_three_fifths :
    vanGenuchtenConductivityPrinted 1 (vanGenuchtenM 1) (3 / 5) ≠
      vanGenuchtenConductivity 1 (vanGenuchtenM 1) (3 / 5) := by
  rw [vanGenuchtenConductivityPrinted, vanGenuchtenConductivity,
    vanGenuchtenOmega_one_three_fifths]
  have hpos : (0 : ℝ) < (3 / 5 : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
  intro heq
  linarith

/-- Concrete counterexample at physical parameters ($K_s = 1$, $\psi_b = -1$, $\mu = 1$,
$\theta_r = 0$, $\theta_s = 1$, $\lambda = 1$, $n = 2$, $m = 1/2$, $\Theta = 3/5 \in (0, 1)$)
showing that the un-squared formula `vanGenuchtenConductivityPrinted` matches neither Mualem's
conductivity integral nor, via Darcy's relation, `vanGenuchtenDiffusivity`. -/
theorem vanGenuchtenConductivityPrinted_counterexample :
    vanGenuchtenConductivityPrinted 1 (vanGenuchtenM 1) (3 / 5) ≠
        1 * (3 / 5 : ℝ) ^ ((1 : ℝ) / 2) *
          ((∫ s in (0 : ℝ)..(3 / 5), (vanGenuchtenPressure (-1) 1 2 s)⁻¹) /
            (∫ s in (0 : ℝ)..1, (vanGenuchtenPressure (-1) 1 2 s)⁻¹)) ^ 2 ∧
      vanGenuchtenConductivityPrinted 1 (vanGenuchtenM 1) (3 / 5) / (1 * (1 - 0)) *
          deriv (vanGenuchtenPressure (-1) 1 2) (3 / 5) ≠
        vanGenuchtenDiffusivity (mualemDiffScale 1 (-1) 1 0 1 1) 1 (vanGenuchtenM 1) (3 / 5) := by
  have hvp : vanGenuchtenPressure (-1) 1 2 = vanGenuchtenPressure (-1) 1 (1 + 1) :=
    congrArg (vanGenuchtenPressure (-1) 1) (by norm_num)
  have hlam : (0 : ℝ) < 1 := zero_lt_one
  have hΘ_Ioo : (3 / 5 : ℝ) ∈ Ioo 0 1 := by constructor <;> norm_num
  have hΘ_Icc : (3 / 5 : ℝ) ∈ Icc 0 1 := Ioo_subset_Icc_self hΘ_Ioo
  refine ⟨?_, ?_⟩
  · rw [hvp, vanGenuchtenConductivity_eq_mualem 1 (by norm_num : (-1 : ℝ) ≠ 0) hlam hΘ_Icc]
    exact vanGenuchtenConductivityPrinted_ne_exact_three_fifths
  · rw [hvp, ← vanGenuchtenDiffusivity_eq_darcy 1 (-1) 1 0 1 hlam hΘ_Ioo]
    have hderiv_pos : 0 < deriv (vanGenuchtenPressure (-1) 1 (1 + 1)) (3 / 5) := by
      rw [deriv_vanGenuchtenPressure_mualem (-1) hlam hΘ_Ioo]
      have h1s : 0 < 1 - (3 / 5 : ℝ) ^ (1 / vanGenuchtenM 1) :=
        sub_pos.mpr (Real.rpow_lt_one hΘ_Ioo.1.le hΘ_Ioo.2
          (one_div_pos.mpr (vanGenuchtenM_pos hlam)))
      have hA : 0 < (1 - (3 / 5 : ℝ) ^ (1 / vanGenuchtenM 1)) ^ (-vanGenuchtenM 1) :=
        Real.rpow_pos_of_pos h1s _
      have hB : 0 < (3 / 5 : ℝ) ^ (-(1 / (1 : ℝ) + 1)) := Real.rpow_pos_of_pos hΘ_Ioo.1 _
      positivity
    intro heq
    simp only [sub_zero, mul_one, div_one] at heq
    exact vanGenuchtenConductivityPrinted_ne_exact_three_fifths
      (mul_right_cancel₀ hderiv_pos.ne' heq)

/-- Low-saturation asymptotic reduction: as $\psi \to -\infty$, the ratio of
`vanGenuchtenSaturation` to `brooksCoreySaturation` converges to $1$ for $\psi_b < 0$ and
$n > 0$. -/
theorem tendsto_vanGenuchtenSaturation_div_brooksCoreySaturation_atBot {ψb : ℝ} (hψb : ψb < 0)
    (lam : ℝ) {n : ℝ} (hn : 0 < n) :
    Tendsto (fun ψ ↦ vanGenuchtenSaturation ψb lam n ψ / brooksCoreySaturation ψb lam ψ)
      atBot (𝓝 1) := by
  have hu_atTop : Tendsto (fun ψ : ℝ ↦ ψ / ψb) atBot atTop := by
    rw [tendsto_atTop]
    intro B
    filter_upwards [eventually_le_atBot (B * ψb)] with ψ hψ
    exact (le_div_iff_of_neg hψb).mpr hψ
  have hpow_zero : Tendsto (fun ψ : ℝ ↦ (ψ / ψb) ^ (-n)) atBot (𝓝 0) :=
    (tendsto_rpow_neg_atTop hn).comp hu_atTop
  have hlim : Tendsto (fun ψ : ℝ ↦ ((ψ / ψb) ^ (-n) + 1) ^ (-(lam / n))) atBot (𝓝 1) := by
    have h1 : Tendsto (fun ψ : ℝ ↦ (ψ / ψb) ^ (-n) + 1) atBot (𝓝 (0 + 1)) :=
      hpow_zero.add tendsto_const_nhds
    rw [zero_add] at h1
    simpa using h1.rpow_const (Or.inl one_ne_zero)
  refine hlim.congr' ?_
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with ψ hψ
  have hu_pos : 0 < ψ / ψb := div_pos_of_neg_of_neg hψ hψb
  have hun_pos : 0 < (ψ / ψb) ^ n := Real.rpow_pos_of_pos hu_pos n
  have hfactor : 1 + (ψ / ψb) ^ n = (ψ / ψb) ^ n * ((ψ / ψb) ^ (-n) + 1) := by
    rw [Real.rpow_neg hu_pos.le, mul_add, mul_inv_cancel₀ hun_pos.ne', mul_one, add_comm]
  have hexp : n * -(lam / n) = -lam := by
    have : n ≠ 0 := hn.ne'
    field_simp
  have hpos_lam : (ψ / ψb) ^ (-lam) ≠ 0 := (Real.rpow_pos_of_pos hu_pos _).ne'
  rw [vanGenuchtenSaturation, brooksCoreySaturation, hfactor,
    Real.mul_rpow hun_pos.le (by positivity), ← Real.rpow_mul hu_pos.le, hexp,
    mul_div_cancel_left₀ _ hpos_lam]

/-! ### 3. Natalini–Nitsch (NN) Water Retention Model -/

/-- Characteristic diffusivity scale $D_0 = -\frac{K_s \psi_b}{\mu (\theta_s - \theta_r)}$ in the
Natalini–Nitsch model. -/
noncomputable def nnDiffScale (Ks ψb μ θr θs : ℝ) : ℝ := -(Ks * ψb) / (μ * (θs - θr))

theorem nnDiffScale_def (Ks ψb μ θr θs : ℝ) :
    nnDiffScale Ks ψb μ θr θs = -(Ks * ψb) / (μ * (θs - θr)) := rfl

/-- Natalini–Nitsch parabolic saturation diffusivity $D(\Theta) = D_0 \Theta (1 - \Theta)$. -/
noncomputable def nataliniNitschDiffusivity (D₀ Θ : ℝ) : ℝ := D₀ * Θ * (1 - Θ)

theorem nataliniNitschDiffusivity_def (D₀ Θ : ℝ) :
    nataliniNitschDiffusivity D₀ Θ = D₀ * Θ * (1 - Θ) := rfl

@[simp, grind =]
theorem nataliniNitschDiffusivity_zero (D₀ : ℝ) : nataliniNitschDiffusivity D₀ 0 = 0 := by
  simp [nataliniNitschDiffusivity]

@[simp, grind =]
theorem nataliniNitschDiffusivity_one (D₀ : ℝ) : nataliniNitschDiffusivity D₀ 1 = 0 := by
  simp [nataliniNitschDiffusivity]

theorem nataliniNitschDiffusivity_half (D₀ : ℝ) :
    nataliniNitschDiffusivity D₀ (1 / 2) = D₀ / 4 := by
  rw [nataliniNitschDiffusivity]
  ring

/-- Natalini–Nitsch quartic hydraulic conductivity $K(\Theta) = K_s \Theta^4$. -/
noncomputable def nataliniNitschConductivity (Ks Θ : ℝ) : ℝ := Ks * Θ ^ 4

theorem nataliniNitschConductivity_def (Ks Θ : ℝ) :
    nataliniNitschConductivity Ks Θ = Ks * Θ ^ 4 := rfl

@[simp, grind =]
theorem nataliniNitschConductivity_zero (Ks : ℝ) : nataliniNitschConductivity Ks 0 = 0 := by
  simp [nataliniNitschConductivity]

@[simp, grind =]
theorem nataliniNitschConductivity_one (Ks : ℝ) : nataliniNitschConductivity Ks 1 = Ks := by
  simp [nataliniNitschConductivity]

/-- Natalini–Nitsch capillary pressure head
$\psi(\Theta) = \frac{\psi_b}{2} \frac{(1 - \Theta)^2}{\Theta^2}$. -/
noncomputable def nataliniNitschPressure (ψb Θ : ℝ) : ℝ := (ψb / 2) * (1 - Θ) ^ 2 / Θ ^ 2

theorem nataliniNitschPressure_def (ψb Θ : ℝ) :
    nataliniNitschPressure ψb Θ = (ψb / 2) * (1 - Θ) ^ 2 / Θ ^ 2 := rfl

@[simp, grind =]
theorem nataliniNitschPressure_one (ψb : ℝ) : nataliniNitschPressure ψb 1 = 0 := by
  simp [nataliniNitschPressure]

/-- Transport-normalized Natalini–Nitsch diffusivity factor $\widehat{D}(\Theta)$ satisfying
$D(\Theta) = (K_s \psi_b) \widehat{D}(\Theta)$. -/
noncomputable def nataliniNitschShape (μ θr θs Θ : ℝ) : ℝ := -(1 / (μ * (θs - θr))) * Θ * (1 - Θ)

theorem nataliniNitschShape_def (μ θr θs Θ : ℝ) :
    nataliniNitschShape μ θr θs Θ = -(1 / (μ * (θs - θr))) * Θ * (1 - Θ) := rfl

private lemma hasDerivAt_one_sub_sq (Θ : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (1 - x) ^ 2) (-2 * (1 - Θ)) Θ := by
  have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) Θ := by
    simpa using (hasDerivAt_id Θ).const_sub 1
  exact ((hsub.mul hsub).congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ sq (1 - x))).congr_deriv (by ring)

/-- Derivative of `nataliniNitschPressure` at any nonzero saturation $\Theta \ne 0$. -/
theorem hasDerivAt_nataliniNitschPressure (ψb : ℝ) {Θ : ℝ} (hΘ : Θ ≠ 0) :
    HasDerivAt (nataliniNitschPressure ψb) (-ψb * (1 - Θ) / Θ ^ 3) Θ := by
  have hd_num : HasDerivAt (fun x : ℝ ↦ (ψb / 2) * (1 - x) ^ 2)
      ((ψb / 2) * (-2 * (1 - Θ))) Θ := (hasDerivAt_one_sub_sq Θ).const_mul (ψb / 2)
  have hd_den : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * Θ ^ 1) Θ := hasDerivAt_pow 2 Θ
  unfold nataliniNitschPressure
  refine (hd_num.div hd_den (pow_ne_zero 2 hΘ)).congr_deriv ?_
  field_simp
  ring

/-- Pointwise `deriv` formula for `nataliniNitschPressure` at any $\Theta \ne 0$. -/
theorem deriv_nataliniNitschPressure (ψb : ℝ) {Θ : ℝ} (hΘ : Θ ≠ 0) :
    deriv (nataliniNitschPressure ψb) Θ = -ψb * (1 - Θ) / Θ ^ 3 :=
  (hasDerivAt_nataliniNitschPressure ψb hΘ).deriv

/-- Darcy saturation diffusivity reconstruction for the Natalini–Nitsch model at any
$\Theta \ne 0$. -/
theorem nataliniNitschDiffusivity_eq_darcy (Ks ψb μ θr θs : ℝ) {Θ : ℝ} (hΘ : Θ ≠ 0) :
    nataliniNitschConductivity Ks Θ / (μ * (θs - θr)) * deriv (nataliniNitschPressure ψb) Θ =
      nataliniNitschDiffusivity (nnDiffScale Ks ψb μ θr θs) Θ := by
  rw [deriv_nataliniNitschPressure ψb hΘ, nataliniNitschConductivity, nataliniNitschDiffusivity,
    nnDiffScale]
  have hpow : Θ ^ 4 / Θ ^ 3 = Θ := by field_simp
  calc
    Ks * Θ ^ 4 / (μ * (θs - θr)) * (-ψb * (1 - Θ) / Θ ^ 3) =
        (-(Ks * ψb) / (μ * (θs - θr))) * (Θ ^ 4 / Θ ^ 3) * (1 - Θ) := by
      simp only [div_eq_mul_inv]
      ring
    _ = -(Ks * ψb) / (μ * (θs - θr)) * Θ * (1 - Θ) := by rw [hpow]

/-- Parabolic reflection symmetry $D(1 - \Theta) = D(\Theta)$ of `nataliniNitschDiffusivity`. -/
theorem nataliniNitschDiffusivity_symm (D₀ Θ : ℝ) :
    nataliniNitschDiffusivity D₀ (1 - Θ) = nataliniNitschDiffusivity D₀ Θ := by
  rw [nataliniNitschDiffusivity, nataliniNitschDiffusivity]
  ring

/-- Global upper bound $D(\Theta) \le D_0 / 4$ for `nataliniNitschDiffusivity` when $D_0 \ge 0$. -/
theorem nataliniNitschDiffusivity_le_quarter {D₀ : ℝ} (hD₀ : 0 ≤ D₀) (Θ : ℝ) :
    nataliniNitschDiffusivity D₀ Θ ≤ D₀ / 4 := by
  have hsq : 0 ≤ D₀ * (Θ - 1 / 2) ^ 2 := mul_nonneg hD₀ (sq_nonneg _)
  rw [nataliniNitschDiffusivity]
  linarith [show D₀ / 4 - D₀ * Θ * (1 - Θ) = D₀ * (Θ - 1 / 2) ^ 2 by ring]

/-- Strict parabolic maximum: for $D_0 > 0$ and $\Theta \ne 1/2$,
`nataliniNitschDiffusivity D₀ Θ < D₀ / 4`. -/
theorem nataliniNitschDiffusivity_lt_quarter_of_ne {D₀ Θ : ℝ} (hD₀ : 0 < D₀) (hΘ : Θ ≠ 1 / 2) :
    nataliniNitschDiffusivity D₀ Θ < D₀ / 4 := by
  have hsq : 0 < D₀ * (Θ - 1 / 2) ^ 2 := mul_pos hD₀ (sq_pos_of_ne_zero (sub_ne_zero.mpr hΘ))
  rw [nataliniNitschDiffusivity]
  linarith [show D₀ / 4 - D₀ * Θ * (1 - Θ) = D₀ * (Θ - 1 / 2) ^ 2 by ring]

/-- For $D_0 > 0$, `nataliniNitschDiffusivity D₀` attains its maximum value $D_0 / 4$ uniquely at
$\Theta = 1/2$. -/
theorem nataliniNitschDiffusivity_eq_quarter_iff {D₀ : ℝ} (hD₀ : 0 < D₀) (Θ : ℝ) :
    nataliniNitschDiffusivity D₀ Θ = D₀ / 4 ↔ Θ = 1 / 2 := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ nataliniNitschDiffusivity_half D₀⟩
  by_contra hne
  exact (nataliniNitschDiffusivity_lt_quarter_of_ne hD₀ hne).ne heq

/-- Multiplicative factorization $D(\Theta) = (K_s \psi_b) \widehat{D}(\Theta)$ for the
Natalini–Nitsch diffusivity. -/
theorem nataliniNitschDiffusivity_eq_mul_shape (Ks ψb μ θr θs Θ : ℝ) :
    nataliniNitschDiffusivity (nnDiffScale Ks ψb μ θr θs) Θ =
      (Ks * ψb) * nataliniNitschShape μ θr θs Θ := by
  simp only [nataliniNitschDiffusivity, nnDiffScale, nataliniNitschShape, div_eq_mul_inv]
  ring

/-- Strict positivity of `nataliniNitschDiffusivity` on $\Theta \in (0, 1)$ under physical
parameter signs ($K_s > 0$, $\psi_b < 0$, $\mu > 0$, $\theta_r < \theta_s$). -/
theorem nataliniNitschDiffusivity_pos {Ks ψb μ θr θs Θ : ℝ} (hKs : 0 < Ks) (hψb : ψb < 0)
    (hμ : 0 < μ) (hθ : θr < θs) (hΘ : Θ ∈ Ioo 0 1) :
    0 < nataliniNitschDiffusivity (nnDiffScale Ks ψb μ θr θs) Θ := by
  have hD₀ : 0 < nnDiffScale Ks ψb μ θr θs :=
    div_pos (neg_pos.mpr (mul_neg_of_pos_of_neg hKs hψb)) (mul_pos hμ (sub_pos.mpr hθ))
  exact mul_pos (mul_pos hD₀ hΘ.1) (sub_pos.mpr hΘ.2)

/-! ### 4. Bretti–Ceseri–Paoluzzi (BkP) Model, NN Reduction, and Constitutive Non-Uniqueness -/

/-- BkP power-law hydraulic conductivity $K(\Theta) = K_s \Theta^\gamma$. -/
noncomputable def bkpConductivity (Ks γ Θ : ℝ) : ℝ := Ks * Θ ^ γ

theorem bkpConductivity_def (Ks γ Θ : ℝ) : bkpConductivity Ks γ Θ = Ks * Θ ^ γ := rfl

@[simp, grind =]
theorem bkpConductivity_one (Ks γ : ℝ) : bkpConductivity Ks γ 1 = Ks := by
  simp [bkpConductivity]

@[simp, grind =]
theorem bkpConductivity_zero (Ks : ℝ) {γ : ℝ} (hγ : γ ≠ 0) : bkpConductivity Ks γ 0 = 0 := by
  rw [bkpConductivity, Real.zero_rpow hγ, mul_zero]

/-- BkP capillary pressure head
$\psi(\Theta) = \psi_b (\theta_s - \theta_r)^{2 - \alpha} \frac{(1 - \Theta)^2}{\Theta^\alpha}$. -/
noncomputable def bkpPressure (ψb θr θs α Θ : ℝ) : ℝ :=
  ψb * (θs - θr) ^ (2 - α) * ((1 - Θ) ^ 2 / Θ ^ α)

theorem bkpPressure_def (ψb θr θs α Θ : ℝ) :
    bkpPressure ψb θr θs α Θ = ψb * (θs - θr) ^ (2 - α) * ((1 - Θ) ^ 2 / Θ ^ α) := rfl

@[simp, grind =]
theorem bkpPressure_one (ψb θr θs α : ℝ) : bkpPressure ψb θr θs α 1 = 0 := by
  simp [bkpPressure]

/-- Characteristic diffusivity scale
$D_0 = -\frac{K_s \psi_b}{\mu} (\theta_s - \theta_r)^{1 - \alpha}$ in the BkP model. -/
noncomputable def bkpDiffScale (Ks ψb μ θr θs α : ℝ) : ℝ :=
  -(Ks * ψb / μ) * (θs - θr) ^ (1 - α)

theorem bkpDiffScale_def (Ks ψb μ θr θs α : ℝ) :
    bkpDiffScale Ks ψb μ θr θs α = -(Ks * ψb / μ) * (θs - θr) ^ (1 - α) := rfl

/-- BkP two-parameter saturation diffusivity family
$D(\Theta) = D_0 (1 - \Theta) \Theta^{\gamma - \alpha} (2 + \alpha (1 - \Theta) / \Theta)$. -/
noncomputable def bkpDiffusivity (D₀ α γ Θ : ℝ) : ℝ :=
  D₀ * (1 - Θ) * Θ ^ (γ - α) * (2 + α * ((1 - Θ) / Θ))

theorem bkpDiffusivity_def (D₀ α γ Θ : ℝ) :
    bkpDiffusivity D₀ α γ Θ = D₀ * (1 - Θ) * Θ ^ (γ - α) * (2 + α * ((1 - Θ) / Θ)) := rfl

@[simp, grind =]
theorem bkpDiffusivity_one (D₀ α γ : ℝ) : bkpDiffusivity D₀ α γ 1 = 0 := by
  simp [bkpDiffusivity]

/-- Transport-normalized BkP diffusivity factor $\widehat{D}(\Theta)$ satisfying
$D(\Theta) = (K_s \psi_b) \widehat{D}(\Theta)$. -/
noncomputable def bkpShape (μ θr θs α γ Θ : ℝ) : ℝ :=
  -(1 / μ) * (θs - θr) ^ (1 - α) * (1 - Θ) * Θ ^ (γ - α) * (2 + α * ((1 - Θ) / Θ))

theorem bkpShape_def (μ θr θs α γ Θ : ℝ) :
    bkpShape μ θr θs α γ Θ =
      -(1 / μ) * (θs - θr) ^ (1 - α) * (1 - Θ) * Θ ^ (γ - α) * (2 + α * ((1 - Θ) / Θ)) := rfl

/-- Derivative of `bkpPressure` at any positive saturation $\Theta > 0$. -/
theorem hasDerivAt_bkpPressure (ψb θr θs α : ℝ) {Θ : ℝ} (hΘ : 0 < Θ) :
    HasDerivAt (bkpPressure ψb θr θs α)
      (-ψb * (θs - θr) ^ (2 - α) * (1 - Θ) * Θ ^ (-α) * (2 + α * ((1 - Θ) / Θ))) Θ := by
  let g : ℝ → ℝ := fun x ↦ ψb * (θs - θr) ^ (2 - α) * ((1 - x) ^ 2 * x ^ (-α))
  have hev : g =ᶠ[𝓝 Θ] bkpPressure ψb θr θs α := by
    filter_upwards [Ioi_mem_nhds hΘ] with x hx
    dsimp only [g]
    rw [bkpPressure, Real.rpow_neg hx.le, div_eq_mul_inv]
  have hd1 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ 2) (-2 * (1 - Θ)) Θ := hasDerivAt_one_sub_sq Θ
  have hd2 : HasDerivAt (fun x : ℝ ↦ x ^ (-α)) (-α * Θ ^ (-α - 1)) Θ :=
    Real.hasDerivAt_rpow_const (Or.inl hΘ.ne')
  have hdg : HasDerivAt g
      (ψb * (θs - θr) ^ (2 - α) *
        (-2 * (1 - Θ) * Θ ^ (-α) + (1 - Θ) ^ 2 * (-α * Θ ^ (-α - 1)))) Θ :=
    (hd1.mul hd2).const_mul (ψb * (θs - θr) ^ (2 - α))
  refine (hdg.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  have hpow : Θ ^ (-α - 1) = Θ ^ (-α) / Θ := by rw [Real.rpow_sub hΘ, Real.rpow_one]
  rw [hpow]
  ring

/-- Pointwise `deriv` formula for `bkpPressure` at any positive saturation $\Theta > 0$. -/
theorem deriv_bkpPressure (ψb θr θs α : ℝ) {Θ : ℝ} (hΘ : 0 < Θ) :
    deriv (bkpPressure ψb θr θs α) Θ =
      -ψb * (θs - θr) ^ (2 - α) * (1 - Θ) * Θ ^ (-α) * (2 + α * ((1 - Θ) / Θ)) :=
  (hasDerivAt_bkpPressure ψb θr θs α hΘ).deriv

/-- Darcy saturation diffusivity reconstruction for the BkP model when $\theta_r < \theta_s$ and
$\Theta > 0$. -/
theorem bkpDiffusivity_eq_darcy (Ks ψb μ : ℝ) {θr θs : ℝ} (α γ : ℝ) {Θ : ℝ} (hθ : θr < θs)
    (hΘ : 0 < Θ) :
    bkpConductivity Ks γ Θ / (μ * (θs - θr)) * deriv (bkpPressure ψb θr θs α) Θ =
      bkpDiffusivity (bkpDiffScale Ks ψb μ θr θs α) α γ Θ := by
  rw [deriv_bkpPressure ψb θr θs α hΘ, bkpConductivity, bkpDiffusivity, bkpDiffScale]
  have hd_pos : 0 < θs - θr := sub_pos.mpr hθ
  have hθ_pow : (θs - θr) ^ (1 - α) = (θs - θr) ^ (2 - α) * (θs - θr)⁻¹ := by
    have hexp : (1 - α : ℝ) = (2 - α) - 1 := by ring
    rw [hexp, Real.rpow_sub hd_pos, Real.rpow_one, div_eq_mul_inv]
  have hΘ_pow : Θ ^ γ * Θ ^ (-α) = Θ ^ (γ - α) := by
    rw [← Real.rpow_add hΘ, sub_eq_add_neg]
  rw [hθ_pow, ← hΘ_pow]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- Multiplicative factorization $D(\Theta) = (K_s \psi_b) \widehat{D}(\Theta)$ for the BkP
diffusivity. -/
theorem bkpDiffusivity_eq_mul_shape (Ks ψb μ θr θs α γ Θ : ℝ) :
    bkpDiffusivity (bkpDiffScale Ks ψb μ θr θs α) α γ Θ =
      (Ks * ψb) * bkpShape μ θr θs α γ Θ := by
  simp only [bkpDiffusivity, bkpDiffScale, bkpShape, div_eq_mul_inv]
  ring

/-- Strict positivity of `bkpDiffusivity` on $\Theta \in (0, 1)$ under physical parameter signs
($K_s > 0$, $\psi_b < 0$, $\mu > 0$, $\theta_r < \theta_s$, $\alpha \ge 0$). -/
theorem bkpDiffusivity_pos {Ks ψb μ θr θs α γ Θ : ℝ} (hKs : 0 < Ks) (hψb : ψb < 0)
    (hμ : 0 < μ) (hθ : θr < θs) (hα : 0 ≤ α) (hΘ : Θ ∈ Ioo 0 1) :
    0 < bkpDiffusivity (bkpDiffScale Ks ψb μ θr θs α) α γ Θ := by
  have hD₀ : 0 < bkpDiffScale Ks ψb μ θr θs α := by
    rw [bkpDiffScale]
    exact mul_pos (neg_pos.mpr (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hKs hψb) hμ))
      (Real.rpow_pos_of_pos (sub_pos.mpr hθ) _)
  have h1Θ : 0 < 1 - Θ := sub_pos.mpr hΘ.2
  have hpow : 0 < Θ ^ (γ - α) := Real.rpow_pos_of_pos hΘ.1 _
  have hbracket : 0 < 2 + α * ((1 - Θ) / Θ) := by
    have : 0 ≤ α * ((1 - Θ) / Θ) := mul_nonneg hα (div_nonneg h1Θ.le hΘ.1.le)
    linarith
  rw [bkpDiffusivity]
  positivity

/-- At $\gamma = 4$, `bkpConductivity` coincides with `nataliniNitschConductivity`. -/
@[simp, grind =]
theorem bkpConductivity_four (Ks Θ : ℝ) :
    bkpConductivity Ks 4 Θ = nataliniNitschConductivity Ks Θ := by
  rw [bkpConductivity, nataliniNitschConductivity, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast]

/-- At $\alpha = 2$, `bkpDiffScale` coincides with `nnDiffScale`. -/
@[simp, grind =]
theorem bkpDiffScale_two (Ks ψb μ θr θs : ℝ) :
    bkpDiffScale Ks ψb μ θr θs 2 = nnDiffScale Ks ψb μ θr θs := by
  rw [bkpDiffScale, nnDiffScale, show (1 - (2 : ℝ)) = -1 by norm_num, Real.rpow_neg_one]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- Under the halved bubbling-pressure scaling $\psi_{b,\mathrm{BkP}} = \psi_b / 2$ at
$\alpha = 2$, `bkpPressure` coincides identically with `nataliniNitschPressure`. -/
theorem bkpPressure_half_two (ψb θr θs Θ : ℝ) :
    bkpPressure (ψb / 2) θr θs 2 Θ = nataliniNitschPressure ψb Θ := by
  rw [bkpPressure, nataliniNitschPressure, sub_self, Real.rpow_zero, mul_one,
    show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_div_assoc]

/-- At identical $\psi_b$ and $\alpha = 2$, `bkpPressure` equals twice `nataliniNitschPressure`. -/
theorem bkpPressure_two (ψb θr θs Θ : ℝ) :
    bkpPressure ψb θr θs 2 Θ = 2 * nataliniNitschPressure ψb Θ := by
  rw [bkpPressure, nataliniNitschPressure, sub_self, Real.rpow_zero, mul_one,
    show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  ring

/-- At $\alpha = 2$ and $\gamma = 4$, `bkpDiffusivity` at identical $D_0$ equals twice
`nataliniNitschDiffusivity`. -/
theorem bkpDiffusivity_two_four (D₀ Θ : ℝ) :
    bkpDiffusivity D₀ 2 4 Θ = 2 * nataliniNitschDiffusivity D₀ Θ := by
  rw [bkpDiffusivity, nataliniNitschDiffusivity,
    show (4 : ℝ) - 2 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rcases eq_or_ne Θ 0 with rfl | hΘ
  · norm_num
  · field_simp
    ring

/-- Under the matched scale $D_{0,\mathrm{BkP}} = D_0 / 2$ (corresponding to
$\psi_{b,\mathrm{BkP}} = \psi_{b,\mathrm{NN}} / 2$) at $\alpha = 2, \gamma = 4$, `bkpDiffusivity`
coincides with `nataliniNitschDiffusivity`. -/
theorem bkpDiffusivity_half_two_four (D₀ Θ : ℝ) :
    bkpDiffusivity (D₀ / 2) 2 4 Θ = nataliniNitschDiffusivity D₀ Θ := by
  rw [bkpDiffusivity_two_four, nataliniNitschDiffusivity, nataliniNitschDiffusivity]
  ring

/-- Concrete witness at $D_0 = 1 > 0$ and $\Theta = 1/2 \in (0, 1)$ showing that without the
factor-of-$2$ bubbling-pressure rescaling, `bkpDiffusivity 1 2 4 (1 / 2)` ($= 1/2$) differs from
`nataliniNitschDiffusivity 1 (1 / 2)` ($= 1/4$), and likewise at physical parameters
$K_s = 1$, $\psi_b = -1$, $\mu = 1$, $\theta_r = 0$, $\theta_s = 1$. -/
theorem bkpDiffusivity_two_four_ne :
    bkpDiffusivity 1 2 4 (1 / 2) ≠ nataliniNitschDiffusivity 1 (1 / 2) ∧
      bkpDiffusivity (bkpDiffScale 1 (-1) 1 0 1 2) 2 4 (1 / 2) ≠
        nataliniNitschDiffusivity (nnDiffScale 1 (-1) 1 0 1) (1 / 2) := by
  refine ⟨?_, ?_⟩
  · rw [bkpDiffusivity_two_four, nataliniNitschDiffusivity_half]
    norm_num
  · rw [bkpDiffScale_two, bkpDiffusivity_two_four, nataliniNitschDiffusivity_half, nnDiffScale]
    norm_num

/-- One-parameter family of capillary pressure curves
$\psi_\gamma(\Theta) = \psi_b \left(\frac{\Theta^{2 - \gamma}}{\gamma - 2} -
\frac{\Theta^{3 - \gamma}}{\gamma - 3} + \frac{1}{(\gamma - 2)(\gamma - 3)}\right)$ for
$\gamma > 3$ that pair with $K_\gamma(\Theta) = K_s \Theta^\gamma$ to generate the exact
Natalini–Nitsch parabolic diffusivity. -/
noncomputable def nnIsoDiffusivePressure (ψb γ Θ : ℝ) : ℝ :=
  ψb * (Θ ^ (2 - γ) / (γ - 2) - Θ ^ (3 - γ) / (γ - 3) + 1 / ((γ - 2) * (γ - 3)))

theorem nnIsoDiffusivePressure_def (ψb γ Θ : ℝ) :
    nnIsoDiffusivePressure ψb γ Θ =
      ψb * (Θ ^ (2 - γ) / (γ - 2) - Θ ^ (3 - γ) / (γ - 3) + 1 / ((γ - 2) * (γ - 3))) := rfl

/-- Every pressure curve in the iso-diffusive family vanishes at full saturation $\Theta = 1$ for
$\gamma > 3$. -/
theorem nnIsoDiffusivePressure_one (ψb : ℝ) {γ : ℝ} (hγ : 3 < γ) :
    nnIsoDiffusivePressure ψb γ 1 = 0 := by
  have h2 : γ - 2 ≠ 0 := by linarith
  have h3 : γ - 3 ≠ 0 := by linarith
  rw [nnIsoDiffusivePressure, Real.one_rpow, Real.one_rpow]
  have hzero : 1 / (γ - 2) - 1 / (γ - 3) + 1 / ((γ - 2) * (γ - 3)) = 0 := by
    field_simp
    ring
  rw [hzero, mul_zero]

/-- At $\gamma = 4$, `nnIsoDiffusivePressure` recovers `nataliniNitschPressure` for every
$\Theta \ne 0$. -/
theorem nnIsoDiffusivePressure_four (ψb : ℝ) {Θ : ℝ} (hΘ : Θ ≠ 0) :
    nnIsoDiffusivePressure ψb 4 Θ = nataliniNitschPressure ψb Θ := by
  rw [nnIsoDiffusivePressure, nataliniNitschPressure,
    show (2 : ℝ) - 4 = ((-2 : ℤ) : ℝ) by norm_num,
    show (3 : ℝ) - 4 = ((-1 : ℤ) : ℝ) by norm_num,
    Real.rpow_intCast, Real.rpow_intCast, zpow_neg, zpow_ofNat, zpow_neg, zpow_one]
  field_simp
  ring

/-- Derivative of `nnIsoDiffusivePressure` for $\gamma > 3$ and $\Theta > 0$. -/
theorem hasDerivAt_nnIsoDiffusivePressure (ψb : ℝ) {γ Θ : ℝ} (hγ : 3 < γ) (hΘ : 0 < Θ) :
    HasDerivAt (nnIsoDiffusivePressure ψb γ) (-ψb * Θ ^ (1 - γ) * (1 - Θ)) Θ := by
  have h2 : γ - 2 ≠ 0 := by linarith
  have h3 : γ - 3 ≠ 0 := by linarith
  have hd1 : HasDerivAt (fun x : ℝ ↦ x ^ (2 - γ) / (γ - 2))
      ((2 - γ) * Θ ^ (2 - γ - 1) / (γ - 2)) Θ :=
    (Real.hasDerivAt_rpow_const (Or.inl hΘ.ne')).div_const (γ - 2)
  have hd2 : HasDerivAt (fun x : ℝ ↦ x ^ (3 - γ) / (γ - 3))
      ((3 - γ) * Θ ^ (3 - γ - 1) / (γ - 3)) Θ :=
    (Real.hasDerivAt_rpow_const (Or.inl hΘ.ne')).div_const (γ - 3)
  have hd3 := ((hd1.sub hd2).add_const (1 / ((γ - 2) * (γ - 3)))).const_mul ψb
  refine hd3.congr_deriv ?_
  have hexp₁ : (2 : ℝ) - γ - 1 = 1 - γ := by ring
  have hexp₂ : (3 : ℝ) - γ - 1 = 1 - γ + 1 := by ring
  rw [hexp₁, hexp₂, Real.rpow_add hΘ, Real.rpow_one]
  field_simp
  ring

/-- Pointwise `deriv` formula for `nnIsoDiffusivePressure` when $\gamma > 3$ and $\Theta > 0$. -/
theorem deriv_nnIsoDiffusivePressure (ψb : ℝ) {γ Θ : ℝ} (hγ : 3 < γ) (hΘ : 0 < Θ) :
    deriv (nnIsoDiffusivePressure ψb γ) Θ = -ψb * Θ ^ (1 - γ) * (1 - Θ) :=
  (hasDerivAt_nnIsoDiffusivePressure ψb hγ hΘ).deriv

/-- Strict monotonicity of `nnIsoDiffusivePressure` on $(0, 1]$ for $\psi_b < 0$ and
$\gamma > 3$. -/
theorem strictMonoOn_nnIsoDiffusivePressure {ψb γ : ℝ} (hψb : ψb < 0) (hγ : 3 < γ) :
    StrictMonoOn (nnIsoDiffusivePressure ψb γ) (Ioc 0 1) := by
  have hcont : ContinuousOn (nnIsoDiffusivePressure ψb γ) (Ioc 0 1) := by
    intro x hx
    refine ContinuousAt.continuousWithinAt ?_
    unfold nnIsoDiffusivePressure
    refine continuousAt_const.mul (ContinuousAt.add (ContinuousAt.sub ?_ ?_) continuousAt_const)
    · exact (Real.continuousAt_rpow_const x (2 - γ) (Or.inl hx.1.ne')).div_const _
    · exact (Real.continuousAt_rpow_const x (3 - γ) (Or.inl hx.1.ne')).div_const _
  refine strictMonoOn_of_deriv_pos (convex_Ioc 0 1) hcont ?_
  rw [interior_Ioc]
  intro Θ hΘ
  rw [deriv_nnIsoDiffusivePressure ψb hγ hΘ.1]
  have h1 : 0 < -ψb := neg_pos.mpr hψb
  have h2 : 0 < Θ ^ (1 - γ) := Real.rpow_pos_of_pos hΘ.1 _
  have h3 : 0 < 1 - Θ := sub_pos.mpr hΘ.2
  positivity

/-- Every pressure curve in `nnIsoDiffusivePressure` is strictly negative on $(0, 1)$ when
$\psi_b < 0$ and $\gamma > 3$. -/
theorem nnIsoDiffusivePressure_neg {ψb γ Θ : ℝ} (hψb : ψb < 0) (hγ : 3 < γ) (hΘ : Θ ∈ Ioo 0 1) :
    nnIsoDiffusivePressure ψb γ Θ < 0 := by
  rw [← nnIsoDiffusivePressure_one ψb hγ]
  exact strictMonoOn_nnIsoDiffusivePressure hψb hγ ⟨hΘ.1, hΘ.2.le⟩ ⟨zero_lt_one, le_rfl⟩ hΘ.2

/-- Constitutive $(K, \psi)$ non-uniqueness: for every $\gamma > 3$ and $\Theta > 0$, the pair
`(bkpConductivity Ks γ, nnIsoDiffusivePressure ψb γ)` reconstructs the exact same
`nataliniNitschDiffusivity` via Darcy's relation. -/
theorem nnIsoDiffusive_darcy_eq_nataliniNitschDiffusivity (Ks ψb μ θr θs : ℝ) {γ Θ : ℝ}
    (hγ : 3 < γ) (hΘ : 0 < Θ) :
    bkpConductivity Ks γ Θ / (μ * (θs - θr)) * deriv (nnIsoDiffusivePressure ψb γ) Θ =
      nataliniNitschDiffusivity (nnDiffScale Ks ψb μ θr θs) Θ := by
  rw [deriv_nnIsoDiffusivePressure ψb hγ hΘ, bkpConductivity, nataliniNitschDiffusivity,
    nnDiffScale]
  have hpow : Θ ^ γ * Θ ^ (1 - γ) = Θ := by
    rw [← Real.rpow_add hΘ]
    ring_nf
    exact Real.rpow_one Θ
  calc
    Ks * Θ ^ γ / (μ * (θs - θr)) * (-ψb * Θ ^ (1 - γ) * (1 - Θ)) =
        (-(Ks * ψb) / (μ * (θs - θr))) * (Θ ^ γ * Θ ^ (1 - γ)) * (1 - Θ) := by
      simp only [div_eq_mul_inv]
      ring
    _ = -(Ks * ψb) / (μ * (θs - θr)) * Θ * (1 - Θ) := by rw [hpow]

/-- Distinct exponents $\gamma_1 \ne \gamma_2$ yield distinct hydraulic conductivity curves on
$(0, 1)$ whenever $K_s \ne 0$. -/
theorem bkpConductivity_ne_of_ne {Ks γ₁ γ₂ : ℝ} (hKs : Ks ≠ 0) (hγ : γ₁ ≠ γ₂) :
    ¬EqOn (bkpConductivity Ks γ₁) (bkpConductivity Ks γ₂) (Ioo 0 1) := by
  intro heq
  have hmem : (1 / 2 : ℝ) ∈ Ioo 0 1 := by constructor <;> norm_num
  have hval := heq hmem
  simp only [bkpConductivity] at hval
  have hrpow := mul_left_cancel₀ hKs hval
  exact hγ ((Real.rpow_right_inj (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≠ 1)).mp hrpow)

/-- Distinct exponents $\gamma_1, \gamma_2 > 3$ yield distinct iso-diffusive capillary pressure
curves on $(0, 1)$ whenever $\psi_b \ne 0$. -/
theorem nnIsoDiffusivePressure_ne_of_ne {ψb γ₁ γ₂ : ℝ} (hψb : ψb ≠ 0) (hγ₁ : 3 < γ₁)
    (hγ₂ : 3 < γ₂) (hγ : γ₁ ≠ γ₂) :
    ¬EqOn (nnIsoDiffusivePressure ψb γ₁) (nnIsoDiffusivePressure ψb γ₂) (Ioo 0 1) := by
  intro heq
  have hmem : (1 / 2 : ℝ) ∈ Ioo 0 1 := by constructor <;> norm_num
  have hev : nnIsoDiffusivePressure ψb γ₁ =ᶠ[𝓝 (1 / 2 : ℝ)] nnIsoDiffusivePressure ψb γ₂ :=
    eventuallyEq_iff_exists_mem.mpr ⟨Ioo 0 1, Ioo_mem_nhds hmem.1 hmem.2, heq⟩
  have hderiv_eq :
      deriv (nnIsoDiffusivePressure ψb γ₁) (1 / 2) =
        deriv (nnIsoDiffusivePressure ψb γ₂) (1 / 2) := hev.deriv_eq
  rw [deriv_nnIsoDiffusivePressure ψb hγ₁ hmem.1,
    deriv_nnIsoDiffusivePressure ψb hγ₂ hmem.1] at hderiv_eq
  have h1 : (1 - (1 / 2 : ℝ)) ≠ 0 := by norm_num
  have h2 : -ψb ≠ 0 := neg_ne_zero.mpr hψb
  have hrpow : (1 / 2 : ℝ) ^ (1 - γ₁) = (1 / 2 : ℝ) ^ (1 - γ₂) :=
    mul_left_cancel₀ h2 (mul_right_cancel₀ h1 hderiv_eq)
  have hexp : 1 - γ₁ = 1 - γ₂ :=
    (Real.rpow_right_inj (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≠ 1)).mp hrpow
  exact hγ (by linarith)

end PorousMedium

end arxiv_2602_23932

end Papers
