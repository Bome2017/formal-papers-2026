module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Zigelman, Gilad Israel, Yizhar Or,
   Yuli Starosvetsky, "Passive Vibration-Driven Locomotion", arXiv:2602.16277 (v1),
   https://arxiv.org/abs/2602.16277v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.PhaseReduction.PeriodicAverage
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Piecewise-Linear Asymmetric Damping Fourier Analysis and Drift Dynamics

Formalization of the piecewise-linear asymmetric damping Fourier expansion, stationary drift
equations, sign and amplitude monotonicity properties, and global exponential stability from
Anna Zigelman, Gilad Israel, Yizhar Or, and Yuli Starosvetsky,
*Passive Vibration-Driven Locomotion* (`arXiv:2602.16277v1`, `2026-02-18`,
`manuscript.tex`) under standard Lean axioms.

## Main declarations

All declarations live in `namespace Papers.arxiv_2602_16277`: `asymDampSignal`,
`asymDampSignal_def`, `periodic_asymDampSignal`, `asymDampSignal_neg`, `continuous_asymDampSignal`,
`switchingAngle1`, `switchingAngle2`, `switchingAngle3`, `switchingAngle1_le_switchingAngle2`,
`switchingAngle2_le_switchingAngle3`, `switchingAngle3_sub_switchingAngle1`,
`sub_mul_cos_neg_of_mem_Ioo`, `sub_mul_cos_pos_of_mem_Ioo`,
`asymDampSignal_eq_of_mem_Icc_angle1_angle2`, `asymDampSignal_eq_of_mem_Icc_angle2_angle3`,
`driftFourierD0`, `driftFourierD2`, `driftFourierD2Paper`,
`phaseAverage_asymDampSignal_eq_driftFourierD0`, `fourierSinCoeff_asymDampSignal_eq_zero`,
`fourierCosCoeff_asymDampSignal_eq_driftFourierD2`,
`driftFourierD2Paper_ne_fourierCosCoeff_witness`, `rotatoryDriftRHS`,
`rotatoryDriftRHS_eq_neg_mul_driftFourierD0`, `periodAverage_rotatoryDamping_eq_rotatoryDriftRHS`,
`driftFourierD0Ext`, `phaseAverage_asymDampSignal_eq_driftFourierD0Ext`,
`hasDerivAt_driftFourierD0`, `deriv_driftFourierD0_ge_min`, `strictMonoOn_driftFourierD0`,
`existsUnique_driftFourierD0_eq_zero`, `driftFourierD0_zero`, `driftFourierD0_self`,
`driftFourierD0_neg_self`, `unitDriftRatio`, `unitDriftRatio_spec`, `unitDriftRatio_mem_Ioo`,
`driftFourierD0_unitDriftRatio_eq_zero`, `unitDriftRatio_eq_of_driftFourierD0_eq_zero`,
`steadyDriftVelocity`, `driftFourierD0_steadyDriftVelocity_eq_zero`,
`rotatoryDriftRHS_steadyDriftVelocity_eq_zero`, `steadyDriftVelocity_eq_of_driftFourierD0_eq_zero`,
`steadyDriftVelocity_eq_of_driftFourierD0Ext_eq_zero`, `steadyDriftVelocity_pos_iff`,
`steadyDriftVelocity_eq_zero_iff`, `steadyDriftVelocity_neg_iff`,
`steadyDriftVelocity_strictMono_amplitude`, `driftEq33PaperLHS`, `eq33_missing_square_mismatch`,
`min_mul_sub_le_driftFourierD0Ext_sub`, `abs_sub_steadyDriftVelocity_le_exp_of_driftODE`,
`tendsto_steadyDriftVelocity_of_driftODE`, `abs_sub_steadyDriftVelocity_le_exp_of_rotatoryDriftODE`,
`tendsto_steadyDriftVelocity_of_rotatoryDriftODE`, `unitDriftRatio_one_two_mem_Ioo`.

## Source correspondence

Anchored to `manuscript.tex` (`arXiv:2602.16277v1`):
- Appendix A (`\label{E:66}`,
  lines 836–882): `asymDampSignal`, `switchingAngle1`–`switchingAngle3`, `driftFourierD0`,
  `driftFourierD2`, `phaseAverage_asymDampSignal_eq_driftFourierD0`,
  `fourierSinCoeff_asymDampSignal_eq_zero`, `fourierCosCoeff_asymDampSignal_eq_driftFourierD2`.
- Subsections 5.1–5.2 (`\label{E:51}`–`\label{E:56}`, lines 670–711, 740–745):
  `rotatoryDriftRHS`, `rotatoryDriftRHS_eq_neg_mul_driftFourierD0`,
  `periodAverage_rotatoryDamping_eq_rotatoryDriftRHS`,
  `rotatoryDriftRHS_steadyDriftVelocity_eq_zero`.
- Subsection 4.2 (`\label{E:31B}`, lines 427–458) & Section 6:
  `existsUnique_driftFourierD0_eq_zero`, `unitDriftRatio`, `steadyDriftVelocity`,
  `steadyDriftVelocity_pos_iff`, `steadyDriftVelocity_strictMono_amplitude`,
  `abs_sub_steadyDriftVelocity_le_exp_of_driftODE`, `tendsto_steadyDriftVelocity_of_driftODE`.

## Formalization Notes

Two statement discrepancies in `manuscript.tex`
(`arXiv:2602.16277v1`):
- **Eq. (A.4) (`\label{E:68}`, lines 869–870)**: prints $(2\mu_1 - \mu_2)\arccos(D/|\varphi|) -
  2\pi|\varphi|^2\mu_1$ for $d_2$, whereas the exact cosine integral gives
  $(\mu_1 - \mu_2)\arccos(D/|\varphi|) - \pi|\varphi|^2\mu_1$
  (`driftFourierD2Paper_ne_fourierCosCoeff_witness`: $-3/2 \ne -2$ at $\mu_1=1, \mu_2=2, r=1,
  D=0$).
- **Eq. (33) (`\label{E:33}`, lines 453–454)**: prints $\sqrt{|\phi_{1,2}|^2 - D_{1,2}}$ instead of
  $\sqrt{|\phi_{1,2}|^2 - D_{1,2}^2}$, failing to vanish at `unitDriftRatio 1 2`
  (`eq33_missing_square_mismatch`).
-/

public section

open MeasureTheory

namespace Papers.arxiv_2602_16277

open Dynamics

/-! ### Piecewise-linear asymmetric damping signal and switching angles -/

/-- Piecewise-linear asymmetric viscous damping force $\mu(s_0(\psi)) s_0(\psi)$ evaluated along
the harmonic oscillation $s_0(\psi) = D - r\cos\psi$, using damping coefficient $\mu_1$ for
$s_0(\psi) > 0$ and $\mu_2$ for $s_0(\psi) \le 0$. -/
noncomputable def asymDampSignal (μ₁ μ₂ r D ψ : ℝ) : ℝ :=
  (if 0 < D - r * Real.cos ψ then μ₁ else μ₂) * (D - r * Real.cos ψ)

theorem asymDampSignal_def (μ₁ μ₂ r D ψ : ℝ) :
    asymDampSignal μ₁ μ₂ r D ψ =
      (if 0 < D - r * Real.cos ψ then μ₁ else μ₂) * (D - r * Real.cos ψ) := by rfl

private lemma asymDampSignal_eq_max_min (μ₁ μ₂ r D ψ : ℝ) :
    asymDampSignal μ₁ μ₂ r D ψ =
      μ₁ * max (D - r * Real.cos ψ) 0 + μ₂ * min (D - r * Real.cos ψ) 0 := by
  rw [asymDampSignal_def]
  split_ifs with hs
  · rw [max_eq_left hs.le, min_eq_right hs.le]; ring
  · rw [max_eq_right (not_lt.mp hs), min_eq_left (not_lt.mp hs)]; ring

/-- The piecewise-linear asymmetric damping signal is $2\pi$-periodic in the phase $\psi$. -/
theorem periodic_asymDampSignal (μ₁ μ₂ r D : ℝ) :
    Function.Periodic (asymDampSignal μ₁ μ₂ r D) (2 * Real.pi) := fun ψ ↦ by
  simp only [asymDampSignal_def, Real.cos_add_two_pi]

/-- The piecewise-linear asymmetric damping signal is an even function of the phase $\psi$. -/
@[simp, grind =]
theorem asymDampSignal_neg (μ₁ μ₂ r D ψ : ℝ) :
    asymDampSignal μ₁ μ₂ r D (-ψ) = asymDampSignal μ₁ μ₂ r D ψ := by
  simp only [asymDampSignal_def, Real.cos_neg]

/-- The piecewise-linear asymmetric damping signal is continuous in $\psi$. -/
@[continuity, fun_prop]
theorem continuous_asymDampSignal (μ₁ μ₂ r D : ℝ) :
    Continuous (asymDampSignal μ₁ μ₂ r D) := by
  rw [show asymDampSignal μ₁ μ₂ r D =
      fun ψ ↦ μ₁ * max (D - r * Real.cos ψ) 0 + μ₂ * min (D - r * Real.cos ψ) 0 from
    funext (asymDampSignal_eq_max_min μ₁ μ₂ r D)]
  have hs : Continuous (fun ψ ↦ D - r * Real.cos ψ) :=
    continuous_const.sub (continuous_const.mul Real.continuous_cos)
  exact (continuous_const.mul (hs.max continuous_const)).add
    (continuous_const.mul (hs.min continuous_const))

/-- First switching angle $\psi_1 = -\arccos(D / r)$ in a $2\pi$-period. -/
noncomputable def switchingAngle1 (r D : ℝ) : ℝ := -Real.arccos (D / r)

/-- Second switching angle $\psi_2 = \arccos(D / r)$ in a $2\pi$-period. -/
noncomputable def switchingAngle2 (r D : ℝ) : ℝ := Real.arccos (D / r)

/-- Third switching angle $\psi_3 = 2\pi - \arccos(D / r)$ in a $2\pi$-period. -/
noncomputable def switchingAngle3 (r D : ℝ) : ℝ := 2 * Real.pi - Real.arccos (D / r)

theorem switchingAngle1_def (r D : ℝ) : switchingAngle1 r D = -Real.arccos (D / r) := by rfl
theorem switchingAngle2_def (r D : ℝ) : switchingAngle2 r D = Real.arccos (D / r) := by rfl
theorem switchingAngle3_def (r D : ℝ) :
    switchingAngle3 r D = 2 * Real.pi - Real.arccos (D / r) := by rfl

/-- The first switching angle precedes the second: $\psi_1 \le \psi_2$. -/
theorem switchingAngle1_le_switchingAngle2 (r D : ℝ) :
    switchingAngle1 r D ≤ switchingAngle2 r D := by
  rw [switchingAngle1_def, switchingAngle2_def]; linarith [Real.arccos_nonneg (D / r)]

/-- The second switching angle precedes the third: $\psi_2 \le \psi_3$. -/
theorem switchingAngle2_le_switchingAngle3 (r D : ℝ) :
    switchingAngle2 r D ≤ switchingAngle3 r D := by
  rw [switchingAngle2_def, switchingAngle3_def]; linarith [Real.arccos_le_pi (D / r)]

/-- The interval $[\psi_1, \psi_3]$ spans exactly one full $2\pi$ period. -/
theorem switchingAngle3_sub_switchingAngle1 (r D : ℝ) :
    switchingAngle3 r D - switchingAngle1 r D = 2 * Real.pi := by
  rw [switchingAngle3_def, switchingAngle1_def]; ring

private lemma cos_arccos_div {r D : ℝ} (hr : 0 < r) (hD : |D| ≤ r) :
    Real.cos (Real.arccos (D / r)) = D / r := by
  have hb := abs_le.mp hD
  exact Real.cos_arccos ((le_div_iff₀ hr).mpr (by linarith [hb.1]))
    ((div_le_iff₀ hr).mpr (by linarith [hb.2]))

private lemma sqrt_one_sub_div_sq {r D : ℝ} (hr : 0 < r) :
    Real.sqrt (1 - (D / r) ^ 2) = Real.sqrt (r ^ 2 - D ^ 2) / r := by
  have hdiv : 1 - (D / r) ^ 2 = (r ^ 2 - D ^ 2) / r ^ 2 := by field_simp [hr.ne']
  rw [hdiv, Real.sqrt_div' _ (sq_nonneg r), Real.sqrt_sq hr.le]

private lemma sin_arccos_div {r D : ℝ} (hr : 0 < r) :
    r * Real.sin (Real.arccos (D / r)) = Real.sqrt (r ^ 2 - D ^ 2) := by
  rw [Real.sin_arccos, sqrt_one_sub_div_sq hr, mul_div_cancel₀ _ hr.ne']

/-- On $(\psi_1, \psi_2)$ we have $D - r\cos\psi < 0$ whenever $r > 0$ and $|D| \le r$. -/
theorem sub_mul_cos_neg_of_mem_Ioo {r D ψ : ℝ} (hr : 0 < r) (hD : |D| ≤ r)
    (hψ : ψ ∈ Set.Ioo (switchingAngle1 r D) (switchingAngle2 r D)) :
    D - r * Real.cos ψ < 0 := by
  rw [switchingAngle1_def, switchingAngle2_def, Set.mem_Ioo] at hψ
  set α := Real.arccos (D / r)
  have hα_lt : |ψ| < α := abs_lt.mpr hψ
  have hcos_lt : Real.cos α < Real.cos |ψ| :=
    Real.strictAntiOn_cos ⟨abs_nonneg ψ, hα_lt.le.trans (Real.arccos_le_pi _)⟩
      ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩ hα_lt
  rw [Real.cos_abs, cos_arccos_div hr hD] at hcos_lt
  have hmul := mul_lt_mul_of_pos_left hcos_lt hr; rw [mul_div_cancel₀ D hr.ne'] at hmul; linarith

/-- On $(\psi_2, \psi_3)$ we have $D - r\cos\psi > 0$ whenever $r > 0$ and $|D| \le r$. -/
theorem sub_mul_cos_pos_of_mem_Ioo {r D ψ : ℝ} (hr : 0 < r) (hD : |D| ≤ r)
    (hψ : ψ ∈ Set.Ioo (switchingAngle2 r D) (switchingAngle3 r D)) :
    0 < D - r * Real.cos ψ := by
  rw [switchingAngle2_def, switchingAngle3_def, Set.mem_Ioo] at hψ
  set α := Real.arccos (D / r)
  have hcos_lt : Real.cos ψ < Real.cos α := by
    by_cases hpi : ψ ≤ Real.pi
    · exact Real.strictAntiOn_cos ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
        ⟨(Real.arccos_nonneg _).trans hψ.1.le, hpi⟩ hψ.1
    · have hψ' : α < 2 * Real.pi - ψ := by linarith [hψ.2]
      have hlt := Real.strictAntiOn_cos ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
        ⟨(Real.arccos_nonneg _).trans hψ'.le, by linarith [not_le.mp hpi]⟩ hψ'
      rwa [Real.cos_two_pi_sub] at hlt
  rw [cos_arccos_div hr hD] at hcos_lt
  have hmul := mul_lt_mul_of_pos_left hcos_lt hr; rw [mul_div_cancel₀ D hr.ne'] at hmul; linarith

private lemma asymDampSignal_of_cos_eq (μ₁ μ₂ r D c μ : ℝ) (hr : 0 < r)
    (hc : Real.cos c = D / r) :
    asymDampSignal μ₁ μ₂ r D c = μ * (D - r * Real.cos c) := by
  have h0 : D - r * Real.cos c = 0 := by rw [hc, mul_div_cancel₀ D hr.ne', sub_self]
  simp [asymDampSignal_def, h0]

/-- On $[\psi_1, \psi_2]$, the asymmetric damping signal equals $\mu_2 (D - r\cos\psi)$. -/
theorem asymDampSignal_eq_of_mem_Icc_angle1_angle2 (μ₁ μ₂ : ℝ) {r D ψ : ℝ} (hr : 0 < r)
    (hD : |D| ≤ r) (hψ : ψ ∈ Set.Icc (switchingAngle1 r D) (switchingAngle2 r D)) :
    asymDampSignal μ₁ μ₂ r D ψ = μ₂ * (D - r * Real.cos ψ) := by
  rw [Set.mem_Icc] at hψ
  rcases eq_or_lt_of_le hψ.1 with rfl | h1
  · exact asymDampSignal_of_cos_eq μ₁ μ₂ r D _ μ₂ hr
      (by rw [switchingAngle1_def, Real.cos_neg, cos_arccos_div hr hD])
  · rcases eq_or_lt_of_le hψ.2 with rfl | h2
    · exact asymDampSignal_of_cos_eq μ₁ μ₂ r D _ μ₂ hr
        (by rw [switchingAngle2_def, cos_arccos_div hr hD])
    · have hneg := sub_mul_cos_neg_of_mem_Ioo hr hD ⟨h1, h2⟩
      simp [asymDampSignal_def, not_lt.mpr hneg.le]

/-- On $[\psi_2, \psi_3]$, the asymmetric damping signal equals $\mu_1 (D - r\cos\psi)$. -/
theorem asymDampSignal_eq_of_mem_Icc_angle2_angle3 (μ₁ μ₂ : ℝ) {r D ψ : ℝ} (hr : 0 < r)
    (hD : |D| ≤ r) (hψ : ψ ∈ Set.Icc (switchingAngle2 r D) (switchingAngle3 r D)) :
    asymDampSignal μ₁ μ₂ r D ψ = μ₁ * (D - r * Real.cos ψ) := by
  rw [Set.mem_Icc] at hψ
  rcases eq_or_lt_of_le hψ.1 with rfl | h1
  · exact asymDampSignal_of_cos_eq μ₁ μ₂ r D _ μ₁ hr
      (by rw [switchingAngle2_def, cos_arccos_div hr hD])
  · rcases eq_or_lt_of_le hψ.2 with rfl | h2
    · exact asymDampSignal_of_cos_eq μ₁ μ₂ r D _ μ₁ hr
        (by rw [switchingAngle3_def, Real.cos_two_pi_sub, cos_arccos_div hr hD])
    · have hpos := sub_mul_cos_pos_of_mem_Ioo hr hD ⟨h1, h2⟩
      simp [asymDampSignal_def, hpos]

/-! ### Closed-form Fourier coefficients and rotatory averaging equivalence -/

/-- Closed-form zeroth Fourier coefficient (DC phase average) $d_0$ of $\mu(s_0) s_0$ on
$|D| \le r$. -/
noncomputable def driftFourierD0 (μ₁ μ₂ r D : ℝ) : ℝ :=
  (1 / Real.pi) * ((μ₁ - μ₂) * Real.sqrt (r ^ 2 - D ^ 2) +
    D * ((μ₂ - μ₁) * Real.arccos (D / r) + Real.pi * μ₁))

/-- Exact closed-form first cosine Fourier coefficient $d_2$ of $\mu(s_0) s_0$ on $|D| \le r$. -/
noncomputable def driftFourierD2 (μ₁ μ₂ r D : ℝ) : ℝ :=
  (1 / (r * Real.pi)) * (D * (μ₂ - μ₁) * Real.sqrt (r ^ 2 - D ^ 2) +
    r ^ 2 * (μ₁ - μ₂) * Real.arccos (D / r) - Real.pi * r ^ 2 * μ₁)

/-- Variant first cosine Fourier coefficient expression with $(2\mu_1 - \mu_2)$ and
$2\pi r^2\mu_1$ in place of $(\mu_1 - \mu_2)$ and $\pi r^2\mu_1$, retained to witness its
discrepancy with `driftFourierD2`. -/
noncomputable def driftFourierD2Paper (μ₁ μ₂ r D : ℝ) : ℝ :=
  (1 / (r * Real.pi)) * (D * (μ₂ - μ₁) * Real.sqrt (r ^ 2 - D ^ 2) +
    r ^ 2 * (2 * μ₁ - μ₂) * Real.arccos (D / r) - 2 * Real.pi * r ^ 2 * μ₁)

theorem driftFourierD0_def (μ₁ μ₂ r D : ℝ) :
    driftFourierD0 μ₁ μ₂ r D = (1 / Real.pi) * ((μ₁ - μ₂) * Real.sqrt (r ^ 2 - D ^ 2) +
      D * ((μ₂ - μ₁) * Real.arccos (D / r) + Real.pi * μ₁)) := by rfl

theorem driftFourierD2_def (μ₁ μ₂ r D : ℝ) :
    driftFourierD2 μ₁ μ₂ r D = (1 / (r * Real.pi)) * (D * (μ₂ - μ₁) * Real.sqrt (r ^ 2 - D ^ 2) +
      r ^ 2 * (μ₁ - μ₂) * Real.arccos (D / r) - Real.pi * r ^ 2 * μ₁) := by rfl

theorem driftFourierD2Paper_def (μ₁ μ₂ r D : ℝ) :
    driftFourierD2Paper μ₁ μ₂ r D = (1 / (r * Real.pi)) *
      (D * (μ₂ - μ₁) * Real.sqrt (r ^ 2 - D ^ 2) +
        r ^ 2 * (2 * μ₁ - μ₂) * Real.arccos (D / r) - 2 * Real.pi * r ^ 2 * μ₁) := by rfl

private lemma integral_two_pi_eq_split {g g₁ g₂ : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_per : Function.Periodic g (2 * Real.pi))
    {r D : ℝ} (h12 : switchingAngle1 r D ≤ switchingAngle2 r D)
    (h23 : switchingAngle2 r D ≤ switchingAngle3 r D)
    (h_left : Set.EqOn g g₂ (Set.Icc (switchingAngle1 r D) (switchingAngle2 r D)))
    (h_right : Set.EqOn g g₁ (Set.Icc (switchingAngle2 r D) (switchingAngle3 r D))) :
    (∫ ψ in (0 : ℝ)..(2 * Real.pi), g ψ) =
      (∫ ψ in switchingAngle1 r D..switchingAngle2 r D, g₂ ψ) +
        (∫ ψ in switchingAngle2 r D..switchingAngle3 r D, g₁ ψ) := by
  have hper : (∫ ψ in (0 : ℝ)..(2 * Real.pi), g ψ) =
      ∫ ψ in switchingAngle1 r D..switchingAngle3 r D, g ψ := by
    have hshift := hg_per.intervalIntegral_add_eq 0 (switchingAngle1 r D)
    have h3 : switchingAngle1 r D + 2 * Real.pi = switchingAngle3 r D := by
      linarith [switchingAngle3_sub_switchingAngle1 r D]
    rwa [zero_add, h3] at hshift
  have hadj : (∫ ψ in switchingAngle1 r D..switchingAngle2 r D, g ψ) +
      (∫ ψ in switchingAngle2 r D..switchingAngle3 r D, g ψ) =
      ∫ ψ in switchingAngle1 r D..switchingAngle3 r D, g ψ :=
    intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)
  have hl : (∫ ψ in switchingAngle1 r D..switchingAngle2 r D, g ψ) =
      ∫ ψ in switchingAngle1 r D..switchingAngle2 r D, g₂ ψ :=
    intervalIntegral.integral_congr (by rw [Set.uIcc_of_le h12]; exact h_left)
  have hr : (∫ ψ in switchingAngle2 r D..switchingAngle3 r D, g ψ) =
      ∫ ψ in switchingAngle2 r D..switchingAngle3 r D, g₁ ψ :=
    intervalIntegral.integral_congr (by rw [Set.uIcc_of_le h23]; exact h_right)
  rw [hper, ← hadj, hl, hr]

private lemma integral_sub_mul_cos (a b r D : ℝ) :
    (∫ ψ in a..b, (D - r * Real.cos ψ)) = (b - a) * D - r * (Real.sin b - Real.sin a) := by
  have h1 : IntervalIntegrable (fun _ : ℝ ↦ D) volume a b := intervalIntegrable_const
  have h2 : IntervalIntegrable (fun ψ ↦ r * Real.cos ψ) volume a b :=
    (continuous_const.mul Real.continuous_cos).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_const_mul, integral_cos]

/-- On $|D| \le r$ with $r > 0$, the phase average of `asymDampSignal` equals `driftFourierD0`. -/
theorem phaseAverage_asymDampSignal_eq_driftFourierD0 (μ₁ μ₂ : ℝ) {r D : ℝ} (hr : 0 < r)
    (hD : |D| ≤ r) :
    Dynamics.phaseAverage (asymDampSignal μ₁ μ₂ r D) = driftFourierD0 μ₁ μ₂ r D := by
  rw [Dynamics.phaseAverage_def, driftFourierD0_def,
    integral_two_pi_eq_split (continuous_asymDampSignal μ₁ μ₂ r D)
      (periodic_asymDampSignal μ₁ μ₂ r D) (switchingAngle1_le_switchingAngle2 r D)
      (switchingAngle2_le_switchingAngle3 r D)
      (fun _ hψ ↦ asymDampSignal_eq_of_mem_Icc_angle1_angle2 μ₁ μ₂ hr hD hψ)
      (fun _ hψ ↦ asymDampSignal_eq_of_mem_Icc_angle2_angle3 μ₁ μ₂ hr hD hψ)]
  simp only [intervalIntegral.integral_const_mul, integral_sub_mul_cos, switchingAngle1_def,
    switchingAngle2_def, switchingAngle3_def, Real.sin_neg, Real.sin_two_pi_sub]
  set α := Real.arccos (D / r)
  have hcomb :
      μ₂ * ((α - -α) * D - r * (Real.sin α - -Real.sin α)) +
        μ₁ * ((2 * Real.pi - α - α) * D - r * (-Real.sin α - Real.sin α)) =
      2 * ((μ₁ - μ₂) * (r * Real.sin α) + D * ((μ₂ - μ₁) * α + Real.pi * μ₁)) := by ring
  rw [hcomb, sin_arccos_div hr]
  field_simp [Real.pi_ne_zero]

/-- The first sine Fourier coefficient $d_1$ of `asymDampSignal` vanishes identically. -/
theorem fourierSinCoeff_asymDampSignal_eq_zero (μ₁ μ₂ r D : ℝ) :
    Real.pi⁻¹ * ∫ ψ in (0 : ℝ)..(2 * Real.pi), asymDampSignal μ₁ μ₂ r D ψ * Real.sin ψ = 0 := by
  let h : ℝ → ℝ := fun ψ ↦ asymDampSignal μ₁ μ₂ r D ψ * Real.sin ψ
  have hper : Function.Periodic h (2 * Real.pi) := fun ψ ↦ by
    change asymDampSignal μ₁ μ₂ r D (ψ + 2 * Real.pi) * Real.sin (ψ + 2 * Real.pi) = h ψ
    rw [periodic_asymDampSignal μ₁ μ₂ r D ψ, Real.sin_add_two_pi]
  have hshift : (∫ ψ in (0 : ℝ)..(2 * Real.pi), h ψ) = ∫ ψ in (-Real.pi)..Real.pi, h ψ := by
    have hs := hper.intervalIntegral_add_eq 0 (-Real.pi)
    have hpi : -Real.pi + 2 * Real.pi = Real.pi := by ring
    rwa [zero_add, hpi] at hs
  have hint_neg : (∫ ψ in (-Real.pi)..Real.pi, h ψ) = -∫ ψ in (-Real.pi)..Real.pi, h ψ := by
    calc (∫ ψ in (-Real.pi)..Real.pi, h ψ)
        = ∫ ψ in (-Real.pi)..Real.pi, h (-ψ) := by
            rw [intervalIntegral.integral_comp_neg h, neg_neg]
      _ = ∫ ψ in (-Real.pi)..Real.pi, (-h ψ) := intervalIntegral.integral_congr fun ψ _ ↦ by
            simp only [h, asymDampSignal_neg, Real.sin_neg, mul_neg]
      _ = -∫ ψ in (-Real.pi)..Real.pi, h ψ := intervalIntegral.integral_neg
  have hint_zero : (∫ ψ in (0 : ℝ)..(2 * Real.pi), h ψ) = 0 := by rw [hshift]; linarith
  change Real.pi⁻¹ * (∫ ψ in (0 : ℝ)..(2 * Real.pi), h ψ) = 0; rw [hint_zero, mul_zero]

private lemma integral_sub_mul_cos_mul_cos (a b r D : ℝ) :
    (∫ ψ in a..b, (D - r * Real.cos ψ) * Real.cos ψ) = D * (Real.sin b - Real.sin a) -
      r * ((Real.cos b * Real.sin b - Real.cos a * Real.sin a + b - a) / 2) := by
  have hfun : (fun ψ ↦ (D - r * Real.cos ψ) * Real.cos ψ) =
      fun ψ ↦ D * Real.cos ψ - r * Real.cos ψ ^ 2 := funext fun ψ ↦ by ring
  have h1 : IntervalIntegrable (fun ψ ↦ D * Real.cos ψ) volume a b :=
    (continuous_const.mul Real.continuous_cos).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun ψ ↦ r * Real.cos ψ ^ 2) volume a b :=
    (continuous_const.mul (Real.continuous_cos.pow 2)).intervalIntegrable _ _
  rw [hfun, intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_cos, integral_cos_sq]

/-- On $|D| \le r$ with $r > 0$, the exact first cosine Fourier coefficient of `asymDampSignal`
equals `driftFourierD2`. -/
theorem fourierCosCoeff_asymDampSignal_eq_driftFourierD2 (μ₁ μ₂ : ℝ) {r D : ℝ} (hr : 0 < r)
    (hD : |D| ≤ r) :
    Real.pi⁻¹ * ∫ ψ in (0 : ℝ)..(2 * Real.pi), asymDampSignal μ₁ μ₂ r D ψ * Real.cos ψ =
      driftFourierD2 μ₁ μ₂ r D := by
  let g : ℝ → ℝ := fun ψ ↦ asymDampSignal μ₁ μ₂ r D ψ * Real.cos ψ
  have hg_cont : Continuous g := (continuous_asymDampSignal μ₁ μ₂ r D).mul Real.continuous_cos
  have hg_per : Function.Periodic g (2 * Real.pi) := fun ψ ↦ by
    change asymDampSignal μ₁ μ₂ r D (ψ + 2 * Real.pi) * Real.cos (ψ + 2 * Real.pi) = g ψ
    rw [periodic_asymDampSignal μ₁ μ₂ r D ψ, Real.cos_add_two_pi]
  have hsplit := integral_two_pi_eq_split hg_cont hg_per
    (switchingAngle1_le_switchingAngle2 r D) (switchingAngle2_le_switchingAngle3 r D)
    (g₁ := fun ψ ↦ μ₁ * ((D - r * Real.cos ψ) * Real.cos ψ))
    (g₂ := fun ψ ↦ μ₂ * ((D - r * Real.cos ψ) * Real.cos ψ))
    (fun ψ hψ ↦ by
      simp only [g, asymDampSignal_eq_of_mem_Icc_angle1_angle2 μ₁ μ₂ hr hD hψ, mul_assoc])
    (fun ψ hψ ↦ by
      simp only [g, asymDampSignal_eq_of_mem_Icc_angle2_angle3 μ₁ μ₂ hr hD hψ, mul_assoc])
  change Real.pi⁻¹ * (∫ ψ in (0 : ℝ)..(2 * Real.pi), g ψ) = driftFourierD2 μ₁ μ₂ r D
  rw [hsplit, driftFourierD2_def]
  simp only [intervalIntegral.integral_const_mul, integral_sub_mul_cos_mul_cos, switchingAngle1_def,
    switchingAngle2_def, switchingAngle3_def, Real.sin_neg, Real.cos_neg, Real.sin_two_pi_sub,
    Real.cos_two_pi_sub]
  set α := Real.arccos (D / r)
  have hrcos : r * Real.cos α = D := by rw [cos_arccos_div hr hD, mul_div_cancel₀ D hr.ne']
  have hcomb :
      μ₂ * (D * (Real.sin α - -Real.sin α) -
          r * ((Real.cos α * Real.sin α - Real.cos α * -Real.sin α + α - -α) / 2)) +
        μ₁ * (D * (-Real.sin α - Real.sin α) -
          r * ((Real.cos α * -Real.sin α - Real.cos α * Real.sin α +
            (2 * Real.pi - α) - α) / 2)) =
      D * (μ₂ - μ₁) * Real.sin α + (μ₁ - μ₂) * r * α - Real.pi * r * μ₁ +
        (μ₁ - μ₂) * (r * Real.cos α - D) * Real.sin α := by ring
  rw [hcomb, hrcos, sub_self, mul_zero, zero_mul, add_zero]
  have hcomb2 : D * (μ₂ - μ₁) * Real.sin α + (μ₁ - μ₂) * r * α - Real.pi * r * μ₁ =
      (D * (μ₂ - μ₁) * (r * Real.sin α) + r ^ 2 * (μ₁ - μ₂) * α - Real.pi * r ^ 2 * μ₁) / r := by
    field_simp [hr.ne']
  rw [hcomb2, sin_arccos_div hr]; field_simp [hr.ne', Real.pi_ne_zero]

/-- Explicit witness at $\mu_1 = 1, \mu_2 = 2, r = 1, D = 0$: the exact first cosine Fourier
coefficient equals $-3/2$, whereas `driftFourierD2Paper` evaluates to $-2$. -/
theorem driftFourierD2Paper_ne_fourierCosCoeff_witness :
    driftFourierD2 1 2 1 0 = -3 / 2 ∧ driftFourierD2Paper 1 2 1 0 = -2 ∧
      Real.pi⁻¹ * ∫ ψ in (0 : ℝ)..(2 * Real.pi), asymDampSignal 1 2 1 0 ψ * Real.cos ψ ≠
        driftFourierD2Paper 1 2 1 0 := by
  have hd2 : driftFourierD2 1 2 1 0 = -3 / 2 := by
    rw [driftFourierD2_def]; simp only [zero_div, Real.arccos_zero, one_pow, mul_one, zero_mul]
    field_simp [Real.pi_ne_zero]; ring
  have hpap : driftFourierD2Paper 1 2 1 0 = -2 := by
    rw [driftFourierD2Paper_def]; simp only [zero_div, Real.arccos_zero, one_pow, mul_one, zero_mul]
    field_simp [Real.pi_ne_zero]; ring
  have hint := fourierCosCoeff_asymDampSignal_eq_driftFourierD2 1 2 zero_lt_one
    (by norm_num : |(0 : ℝ)| ≤ 1)
  refine ⟨hd2, hpap, ?_⟩; rw [hint, hd2, hpap]; norm_num

/-- Right-hand side of the averaged rotatory drift ODE expressed via `Real.arcsin`. -/
noncomputable def rotatoryDriftRHS (ε μ₁ μ₂ B D : ℝ) : ℝ := -(ε / Real.pi) *
  ((μ₁ - μ₂) * (D * Real.arcsin (D / (ε * B)) + Real.sqrt ((ε * B) ^ 2 - D ^ 2)) +
    (Real.pi * (μ₁ + μ₂) / 2) * D)

theorem rotatoryDriftRHS_def (ε μ₁ μ₂ B D : ℝ) : rotatoryDriftRHS ε μ₁ μ₂ B D =
    -(ε / Real.pi) * ((μ₁ - μ₂) * (D * Real.arcsin (D / (ε * B)) +
      Real.sqrt ((ε * B) ^ 2 - D ^ 2)) + (Real.pi * (μ₁ + μ₂) / 2) * D) := by rfl

/-- Exact algebraic equivalence between the `Real.arcsin` rotatory drift right-hand side and
$-\varepsilon d_0(\mu_1, \mu_2, \varepsilon B, D)$ in the `Real.arccos` representation. -/
theorem rotatoryDriftRHS_eq_neg_mul_driftFourierD0 (ε μ₁ μ₂ B D : ℝ) :
    rotatoryDriftRHS ε μ₁ μ₂ B D = -ε * driftFourierD0 μ₁ μ₂ (ε * B) D := by
  rw [rotatoryDriftRHS_def, driftFourierD0_def, Real.arccos_eq_pi_div_two_sub_arcsin]
  field_simp [Real.pi_ne_zero]; ring

/-- Derivation of the rotatory averaged drift right-hand side directly from the time-period
average of the asymmetrically damped harmonic oscillation via `Dynamics.periodAverage`. -/
theorem periodAverage_rotatoryDamping_eq_rotatoryDriftRHS {ω ε B D : ℝ} (μ₁ μ₂ : ℝ)
    (hω : 0 < ω) (hε : 0 < ε) (hB : 0 < B) (hD : |D| ≤ ε * B) (φₐ : ℝ) :
    -ε * Dynamics.periodAverage (2 * Real.pi / ω)
        (fun t ↦ asymDampSignal μ₁ μ₂ (ε * B) D (ω * t + φₐ)) =
      rotatoryDriftRHS ε μ₁ μ₂ B D := by
  rw [(periodic_asymDampSignal μ₁ μ₂ (ε * B) D).periodAverage_comp_mul_add_eq_phaseAverage
      hω rfl φₐ,
    phaseAverage_asymDampSignal_eq_driftFourierD0 μ₁ μ₂ (mul_pos hε hB) hD,
    rotatoryDriftRHS_eq_neg_mul_driftFourierD0]

/-- Extension of the DC damping coefficient $d_0(r, D)$ to all $D \in \mathbb{R}$, matching the
saturated linear regimes $\mu_1 D$ for $D \ge r$ and $\mu_2 D$ for $D \le -r$. -/
noncomputable def driftFourierD0Ext (μ₁ μ₂ r D : ℝ) : ℝ :=
  if r ≤ D then μ₁ * D else if D ≤ -r then μ₂ * D else driftFourierD0 μ₁ μ₂ r D

theorem driftFourierD0Ext_def (μ₁ μ₂ r D : ℝ) :
    driftFourierD0Ext μ₁ μ₂ r D =
      if r ≤ D then μ₁ * D else if D ≤ -r then μ₂ * D else driftFourierD0 μ₁ μ₂ r D := by rfl

@[simp, grind =]
theorem driftFourierD0Ext_of_le (μ₁ μ₂ : ℝ) {r D : ℝ} (hD : r ≤ D) :
    driftFourierD0Ext μ₁ μ₂ r D = μ₁ * D := by
  simp [driftFourierD0Ext_def, hD]

@[simp, grind =]
theorem driftFourierD0Ext_of_le_neg (μ₁ μ₂ : ℝ) {r D : ℝ} (hr : 0 < r) (hD : D ≤ -r) :
    driftFourierD0Ext μ₁ μ₂ r D = μ₂ * D := by
  have hnot : ¬ r ≤ D := by linarith
  simp [driftFourierD0Ext_def, hnot, hD]

/-- Value of `driftFourierD0` at the upper endpoint $D = r > 0$: $d_0(\mu_1, \mu_2, r, r) =
\mu_1 r$. -/
theorem driftFourierD0_self (μ₁ μ₂ : ℝ) {r : ℝ} (hr : 0 < r) :
    driftFourierD0 μ₁ μ₂ r r = μ₁ * r := by
  rw [driftFourierD0_def, div_self hr.ne', Real.arccos_one, sub_self, Real.sqrt_zero]
  field_simp [Real.pi_ne_zero]; ring

/-- Value of `driftFourierD0` at the lower endpoint $D = -r < 0$: $d_0(\mu_1, \mu_2, r, -r) =
-\mu_2 r$. -/
theorem driftFourierD0_neg_self (μ₁ μ₂ : ℝ) {r : ℝ} (hr : 0 < r) :
    driftFourierD0 μ₁ μ₂ r (-r) = -μ₂ * r := by
  have hsq : r ^ 2 - (-r) ^ 2 = 0 := by ring
  rw [driftFourierD0_def, neg_div, div_self hr.ne', Real.arccos_neg_one, hsq, Real.sqrt_zero]
  field_simp [Real.pi_ne_zero]; ring

/-- On $|D| \le r$ with $r > 0$, `driftFourierD0Ext` agrees with `driftFourierD0`. -/
@[simp, grind =]
theorem driftFourierD0Ext_of_abs_le (μ₁ μ₂ : ℝ) {r D : ℝ} (hr : 0 < r) (hD : |D| ≤ r) :
    driftFourierD0Ext μ₁ μ₂ r D = driftFourierD0 μ₁ μ₂ r D := by
  have hb := abs_le.mp hD; rw [driftFourierD0Ext_def]
  split_ifs with h1 h2
  · rw [le_antisymm hb.2 h1, driftFourierD0_self μ₁ μ₂ hr]
  · rw [le_antisymm h2 hb.1, driftFourierD0_neg_self μ₁ μ₂ hr]; ring
  · rfl

private lemma phaseAverage_mul_sub_cos (μ r D : ℝ) :
    Dynamics.phaseAverage (fun ψ ↦ μ * (D - r * Real.cos ψ)) = μ * D := by
  have hc1 : IntervalIntegrable (fun _ : ℝ ↦ D) volume 0 (2 * Real.pi) := intervalIntegrable_const
  have hc2 : IntervalIntegrable (fun ψ ↦ r * Real.cos ψ) volume 0 (2 * Real.pi) :=
    (continuous_const.mul Real.continuous_cos).intervalIntegrable _ _
  rw [Dynamics.phaseAverage_smul, Dynamics.phaseAverage_sub hc1 hc2, Dynamics.phaseAverage_const,
    Dynamics.phaseAverage_smul, Dynamics.phaseAverage_cos, mul_zero, sub_zero]

/-- For every oscillation amplitude $r > 0$ and every drift velocity $D \in \mathbb{R}$, the
phase average of `asymDampSignal` equals `driftFourierD0Ext`. -/
theorem phaseAverage_asymDampSignal_eq_driftFourierD0Ext (μ₁ μ₂ : ℝ) {r : ℝ} (hr : 0 < r)
    (D : ℝ) :
    Dynamics.phaseAverage (asymDampSignal μ₁ μ₂ r D) = driftFourierD0Ext μ₁ μ₂ r D := by
  by_cases h1 : r ≤ D
  · rw [driftFourierD0Ext_of_le μ₁ μ₂ h1]
    have hfun : asymDampSignal μ₁ μ₂ r D = fun ψ ↦ μ₁ * (D - r * Real.cos ψ) := funext fun ψ ↦ by
      have hge : 0 ≤ D - r * Real.cos ψ := by
        linarith [mul_le_of_le_one_right hr.le (Real.cos_le_one ψ)]
      rw [asymDampSignal_def]
      split_ifs with hpos
      · rfl
      · simp [le_antisymm (not_lt.mp hpos) hge]
    rw [hfun, phaseAverage_mul_sub_cos]
  · by_cases h2 : D ≤ -r
    · rw [driftFourierD0Ext_of_le_neg μ₁ μ₂ hr h2]
      have hfun : asymDampSignal μ₁ μ₂ r D = fun ψ ↦ μ₂ * (D - r * Real.cos ψ) := funext fun ψ ↦ by
        have hle : D - r * Real.cos ψ ≤ 0 := by
          linarith [mul_le_mul_of_nonneg_left (Real.neg_one_le_cos ψ) hr.le]
        simp [asymDampSignal_def, not_lt.mpr hle]
      rw [hfun, phaseAverage_mul_sub_cos]
    · have hD : |D| ≤ r := abs_le.mpr ⟨by linarith, by linarith⟩
      rw [driftFourierD0Ext_of_abs_le μ₁ μ₂ hr hD]
      exact phaseAverage_asymDampSignal_eq_driftFourierD0 μ₁ μ₂ hr hD

/-! ### Analysis of the transcendental stationary drift equation -/

/-- Exact derivative of $D \mapsto d_0(\mu_1, \mu_2, r, D)$ on $(-r, r)$. -/
theorem hasDerivAt_driftFourierD0 (μ₁ μ₂ : ℝ) {r D : ℝ} (hr : 0 < r) (hD : |D| < r) :
    HasDerivAt (driftFourierD0 μ₁ μ₂ r)
      ((1 / Real.pi) * ((μ₂ - μ₁) * Real.arccos (D / r) + Real.pi * μ₁)) D := by
  have hb := abs_lt.mp hD
  have hsq_pos : 0 < r ^ 2 - D ^ 2 := by nlinarith
  have hdiv_lt : D / r < 1 := (div_lt_one hr).mpr hb.2
  have hneg_lt_div : -1 < D / r := (lt_div_iff₀ hr).mpr (by linarith [hb.1])
  have hinner : HasDerivAt (fun x ↦ r ^ 2 - x ^ 2) (-(2 * D)) D := by
    simpa [one_mul, pow_one] using ((hasDerivAt_id D).fun_pow 2).const_sub (r ^ 2)
  have hsqrt_deriv := hinner.sqrt hsq_pos.ne'
  have hdiv_deriv : HasDerivAt (fun x ↦ x / r) (1 / r) D := by
    simpa [one_div] using (hasDerivAt_id D).div_const r
  have harccos_deriv := (Real.hasDerivAt_arccos hneg_lt_div.ne' hdiv_lt.ne).comp D hdiv_deriv
  have hbracket :
      HasDerivAt (fun x ↦ (μ₁ - μ₂) * Real.sqrt (r ^ 2 - x ^ 2) +
          x * ((μ₂ - μ₁) * Real.arccos (x / r) + Real.pi * μ₁))
        ((μ₁ - μ₂) * (-(2 * D) / (2 * Real.sqrt (r ^ 2 - D ^ 2))) +
          (1 * ((μ₂ - μ₁) * Real.arccos (D / r) + Real.pi * μ₁) +
            D * ((μ₂ - μ₁) * (-(1 / Real.sqrt (1 - (D / r) ^ 2)) * (1 / r))))) D :=
    (hsqrt_deriv.const_mul (μ₁ - μ₂)).fun_add
      ((hasDerivAt_id D).fun_mul ((harccos_deriv.const_mul (μ₂ - μ₁)).add_const (Real.pi * μ₁)))
  have hs_ne : Real.sqrt (r ^ 2 - D ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hsq_pos).ne'
  have harccos_eq : -(1 / Real.sqrt (1 - (D / r) ^ 2)) * (1 / r) =
      -(1 / Real.sqrt (r ^ 2 - D ^ 2)) := by
    rw [sqrt_one_sub_div_sq hr]; field_simp [hr.ne', hs_ne]
  have hderiv_eq :
      (1 / Real.pi) * ((μ₁ - μ₂) * (-(2 * D) / (2 * Real.sqrt (r ^ 2 - D ^ 2))) +
          (1 * ((μ₂ - μ₁) * Real.arccos (D / r) + Real.pi * μ₁) +
            D * ((μ₂ - μ₁) * (-(1 / Real.sqrt (1 - (D / r) ^ 2)) * (1 / r))))) =
      (1 / Real.pi) * ((μ₂ - μ₁) * Real.arccos (D / r) + Real.pi * μ₁) := by
    rw [harccos_eq]; field_simp [Real.pi_ne_zero, hs_ne]; ring
  rw [show driftFourierD0 μ₁ μ₂ r = fun x ↦ (1 / Real.pi) *
      ((μ₁ - μ₂) * Real.sqrt (r ^ 2 - x ^ 2) +
        x * ((μ₂ - μ₁) * Real.arccos (x / r) + Real.pi * μ₁)) from
    funext (driftFourierD0_def μ₁ μ₂ r), ← hderiv_eq]
  exact hbracket.const_mul (1 / Real.pi)

/-- The derivative expression of `driftFourierD0` is bounded below by $\min(\mu_1, \mu_2)$. -/
theorem deriv_driftFourierD0_ge_min (μ₁ μ₂ r D : ℝ) :
    min μ₁ μ₂ ≤ (1 / Real.pi) * ((μ₂ - μ₁) * Real.arccos (D / r) + Real.pi * μ₁) := by
  set t := Real.arccos (D / r) / Real.pi
  have ht0 : 0 ≤ t := div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le
  have ht1 : t ≤ 1 := (div_le_one Real.pi_pos).mpr (Real.arccos_le_pi _)
  have hconv :
      (1 / Real.pi) * ((μ₂ - μ₁) * Real.arccos (D / r) + Real.pi * μ₁) =
        (1 - t) * μ₁ + t * μ₂ := by dsimp [t]; field_simp [Real.pi_ne_zero]; ring
  rw [hconv]
  have h1 : (1 - t) * min μ₁ μ₂ ≤ (1 - t) * μ₁ :=
    mul_le_mul_of_nonneg_left (min_le_left μ₁ μ₂) (sub_nonneg.mpr ht1)
  have h2 : t * min μ₁ μ₂ ≤ t * μ₂ := mul_le_mul_of_nonneg_left (min_le_right μ₁ μ₂) ht0
  linarith

/-- The function $D \mapsto d_0(\mu_1, \mu_2, r, D)$ is continuous on $\mathbb{R}$. -/
@[continuity, fun_prop]
theorem continuous_driftFourierD0 (μ₁ μ₂ r : ℝ) : Continuous (driftFourierD0 μ₁ μ₂ r) := by
  rw [show driftFourierD0 μ₁ μ₂ r = fun D ↦ (1 / Real.pi) *
      ((μ₁ - μ₂) * Real.sqrt (r ^ 2 - D ^ 2) +
        D * ((μ₂ - μ₁) * Real.arccos (D / r) + Real.pi * μ₁)) from
    funext (driftFourierD0_def μ₁ μ₂ r)]
  have hsqrt : Continuous (fun D : ℝ ↦ Real.sqrt (r ^ 2 - D ^ 2)) :=
    (continuous_const.sub (continuous_id.pow 2)).sqrt
  have harccos : Continuous (fun D : ℝ ↦ Real.arccos (D / r)) :=
    Real.continuous_arccos.comp (continuous_id.div_const r)
  exact continuous_const.mul ((continuous_const.mul hsqrt).add
    (continuous_id.mul ((continuous_const.mul harccos).add continuous_const)))

/-- For positive damping coefficients $\mu_1, \mu_2 > 0$ and $r > 0$, $D \mapsto d_0(r, D)$ is
strictly increasing on $[-r, r]$. -/
theorem strictMonoOn_driftFourierD0 {μ₁ μ₂ r : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hr : 0 < r) :
    StrictMonoOn (driftFourierD0 μ₁ μ₂ r) (Set.Icc (-r) r) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc (-r) r)
    (continuous_driftFourierD0 μ₁ μ₂ r).continuousOn (f' := fun D ↦
      (1 / Real.pi) * ((μ₂ - μ₁) * Real.arccos (D / r) + Real.pi * μ₁)) ?_ ?_
  · intro D hD; rw [interior_Icc] at hD
    exact (hasDerivAt_driftFourierD0 μ₁ μ₂ hr (abs_lt.mpr hD)).hasDerivWithinAt
  · intro D _; exact lt_of_lt_of_le (lt_min hμ₁ hμ₂) (deriv_driftFourierD0_ge_min μ₁ μ₂ r D)

/-- Value of `driftFourierD0` at zero drift ($D = 0$, $r \ge 0$): $((\mu_1 - \mu_2)/\pi) r$. -/
theorem driftFourierD0_zero (μ₁ μ₂ : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    driftFourierD0 μ₁ μ₂ r 0 = ((μ₁ - μ₂) / Real.pi) * r := by
  rw [driftFourierD0_def, zero_pow two_ne_zero, sub_zero, Real.sqrt_sq hr, zero_mul, add_zero]; ring

private lemma driftFourierD0_scale (μ₁ μ₂ : ℝ) {r : ℝ} (hr : 0 ≤ r) (u : ℝ) :
    driftFourierD0 μ₁ μ₂ r (r * u) = r * driftFourierD0 μ₁ μ₂ 1 u := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp [driftFourierD0_def]
  · rw [driftFourierD0_def, driftFourierD0_def, one_pow, div_one]
    have hsq : r ^ 2 - (r * u) ^ 2 = r ^ 2 * (1 - u ^ 2) := by ring
    rw [hsq, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr_pos.le,
      mul_div_cancel_left₀ u hr_pos.ne']; ring

/-- For positive damping coefficients $\mu_1, \mu_2 > 0$ and oscillation amplitude $r > 0$, the
stationary drift equation $d_0(\mu_1, \mu_2, r, D) = 0$ has a unique solution $D \in [-r, r]$. -/
theorem existsUnique_driftFourierD0_eq_zero {μ₁ μ₂ r : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hr : 0 < r) :
    ∃! D ∈ Set.Icc (-r) r, driftFourierD0 μ₁ μ₂ r D = 0 := by
  have hneg_r : driftFourierD0 μ₁ μ₂ r (-r) < 0 := by
    rw [driftFourierD0_neg_self μ₁ μ₂ hr]; nlinarith
  have hpos_r : 0 < driftFourierD0 μ₁ μ₂ r r := by
    rw [driftFourierD0_self μ₁ μ₂ hr]; exact mul_pos hμ₁ hr
  obtain ⟨D, hD_mem, hD_eq⟩ := intermediate_value_Icc (by linarith : -r ≤ r)
    (continuous_driftFourierD0 μ₁ μ₂ r).continuousOn ⟨hneg_r.le, hpos_r.le⟩
  refine ⟨D, ⟨hD_mem, hD_eq⟩, fun D' ⟨hD'_mem, hD'_eq⟩ ↦ ?_⟩
  exact (strictMonoOn_driftFourierD0 hμ₁ hμ₂ hr).injOn hD'_mem hD_mem (hD'_eq.trans hD_eq.symm)

/-- Normalized steady-state drift ratio $D^* / r \in (-1, 1)$ solving $d_0(\mu_1, \mu_2, 1, u) = 0$
for $\mu_1, \mu_2 > 0$, defaulting to $0$ outside the positive damping quadrant. -/
noncomputable def unitDriftRatio (μ₁ μ₂ : ℝ) : ℝ :=
  if h : 0 < μ₁ ∧ 0 < μ₂ then
    Classical.choose (existsUnique_driftFourierD0_eq_zero h.1 h.2 zero_lt_one).exists
  else 0

theorem unitDriftRatio_def (μ₁ μ₂ : ℝ) : unitDriftRatio μ₁ μ₂ = if h : 0 < μ₁ ∧ 0 < μ₂ then
    Classical.choose (existsUnique_driftFourierD0_eq_zero h.1 h.2 zero_lt_one).exists else 0 :=
  by rfl

/-- Specification of `unitDriftRatio`: for $\mu_1, \mu_2 > 0$, it belongs to $[-1, 1]$ and
annihilates $d_0(\mu_1, \mu_2, 1, \cdot)$. -/
theorem unitDriftRatio_spec {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) :
    unitDriftRatio μ₁ μ₂ ∈ Set.Icc (-1 : ℝ) 1 ∧
      driftFourierD0 μ₁ μ₂ 1 (unitDriftRatio μ₁ μ₂) = 0 := by
  have hspec := Classical.choose_spec
    (existsUnique_driftFourierD0_eq_zero hμ₁ hμ₂ zero_lt_one).exists
  have hval : unitDriftRatio μ₁ μ₂ =
      Classical.choose (existsUnique_driftFourierD0_eq_zero hμ₁ hμ₂ zero_lt_one).exists := by
    rw [unitDriftRatio_def]
    split_ifs with hc
    · rfl
    · exact absurd ⟨hμ₁, hμ₂⟩ hc
  rwa [← hval] at hspec

/-- For $\mu_1, \mu_2 > 0$, `unitDriftRatio` lies strictly inside $(-1, 1)$. -/
theorem unitDriftRatio_mem_Ioo {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) :
    unitDriftRatio μ₁ μ₂ ∈ Set.Ioo (-1 : ℝ) 1 := by
  obtain ⟨hmem, hzero⟩ := unitDriftRatio_spec hμ₁ hμ₂
  have hne_neg : unitDriftRatio μ₁ μ₂ ≠ -1 := fun h ↦ by
    rw [h, driftFourierD0_neg_self μ₁ μ₂ zero_lt_one] at hzero; linarith
  have hne_pos : unitDriftRatio μ₁ μ₂ ≠ 1 := fun h ↦ by
    rw [h, driftFourierD0_self μ₁ μ₂ zero_lt_one] at hzero; linarith
  exact ⟨lt_of_le_of_ne hmem.1 hne_neg.symm, lt_of_le_of_ne hmem.2 hne_pos⟩

/-- For $\mu_1, \mu_2 > 0$, `unitDriftRatio` solves $d_0(\mu_1, \mu_2, 1, u) = 0$. -/
@[simp, grind =]
theorem driftFourierD0_unitDriftRatio_eq_zero {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) :
    driftFourierD0 μ₁ μ₂ 1 (unitDriftRatio μ₁ μ₂) = 0 := (unitDriftRatio_spec hμ₁ hμ₂).2

/-- Any solution $u \in [-1, 1]$ to $d_0(\mu_1, \mu_2, 1, u) = 0$ equals `unitDriftRatio`. -/
theorem unitDriftRatio_eq_of_driftFourierD0_eq_zero {μ₁ μ₂ u : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hu_mem : u ∈ Set.Icc (-1 : ℝ) 1) (hu_eq : driftFourierD0 μ₁ μ₂ 1 u = 0) :
    u = unitDriftRatio μ₁ μ₂ :=
  (strictMonoOn_driftFourierD0 hμ₁ hμ₂ zero_lt_one).injOn hu_mem (unitDriftRatio_spec hμ₁ hμ₂).1
    (hu_eq.trans (driftFourierD0_unitDriftRatio_eq_zero hμ₁ hμ₂).symm)

/-- Steady-state averaged capsule drift velocity $D^*(r) = r \cdot u^*(\mu_1, \mu_2)$ at
oscillation amplitude $r$. -/
noncomputable def steadyDriftVelocity (μ₁ μ₂ r : ℝ) : ℝ := r * unitDriftRatio μ₁ μ₂

theorem steadyDriftVelocity_def (μ₁ μ₂ r : ℝ) :
    steadyDriftVelocity μ₁ μ₂ r = r * unitDriftRatio μ₁ μ₂ := by rfl

/-- For $\mu_1, \mu_2 > 0$ and $r > 0$, `steadyDriftVelocity` lies strictly inside $(-r, r)$. -/
theorem steadyDriftVelocity_mem_Ioo {μ₁ μ₂ r : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hr : 0 < r) :
    steadyDriftVelocity μ₁ μ₂ r ∈ Set.Ioo (-r) r := by
  obtain ⟨h1, h2⟩ := unitDriftRatio_mem_Ioo hμ₁ hμ₂
  rw [steadyDriftVelocity_def]
  exact ⟨by nlinarith, by nlinarith⟩

/-- For $\mu_1, \mu_2 > 0$ and $r > 0$, `steadyDriftVelocity` solves
$d_0(\mu_1, \mu_2, r, D) = 0$. -/
@[simp, grind =]
theorem driftFourierD0_steadyDriftVelocity_eq_zero {μ₁ μ₂ r : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hr : 0 < r) :
    driftFourierD0 μ₁ μ₂ r (steadyDriftVelocity μ₁ μ₂ r) = 0 := by
  rw [steadyDriftVelocity_def, driftFourierD0_scale μ₁ μ₂ hr.le,
    driftFourierD0_unitDriftRatio_eq_zero hμ₁ hμ₂, mul_zero]

/-- For $\mu_1, \mu_2 > 0$ and $r > 0$, `steadyDriftVelocity` solves $d_{0,\mathrm{ext}} = 0$. -/
@[simp, grind =]
theorem driftFourierD0Ext_steadyDriftVelocity_eq_zero {μ₁ μ₂ r : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hr : 0 < r) :
    driftFourierD0Ext μ₁ μ₂ r (steadyDriftVelocity μ₁ μ₂ r) = 0 := by
  have hmem := steadyDriftVelocity_mem_Ioo hμ₁ hμ₂ hr
  rw [driftFourierD0Ext_of_abs_le μ₁ μ₂ hr (abs_le.mpr ⟨hmem.1.le, hmem.2.le⟩),
    driftFourierD0_steadyDriftVelocity_eq_zero hμ₁ hμ₂ hr]

/-- For $\mu_1, \mu_2, \varepsilon, B > 0$, `steadyDriftVelocity μ₁ μ₂ (ε * B)` is an
equilibrium of the rotatory averaged drift right-hand side `rotatoryDriftRHS`. -/
@[simp, grind =]
theorem rotatoryDriftRHS_steadyDriftVelocity_eq_zero {μ₁ μ₂ ε B : ℝ} (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 < μ₂) (hε : 0 < ε) (hB : 0 < B) :
    rotatoryDriftRHS ε μ₁ μ₂ B (steadyDriftVelocity μ₁ μ₂ (ε * B)) = 0 := by
  rw [rotatoryDriftRHS_eq_neg_mul_driftFourierD0,
    driftFourierD0_steadyDriftVelocity_eq_zero hμ₁ hμ₂ (mul_pos hε hB), mul_zero]

/-- Any solution $D \in [-r, r]$ to $d_0(\mu_1, \mu_2, r, D) = 0$ equals `steadyDriftVelocity`. -/
theorem steadyDriftVelocity_eq_of_driftFourierD0_eq_zero {μ₁ μ₂ r D : ℝ} (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 < μ₂) (hr : 0 < r) (hD_mem : D ∈ Set.Icc (-r) r)
    (hD_eq : driftFourierD0 μ₁ μ₂ r D = 0) :
    D = steadyDriftVelocity μ₁ μ₂ r := by
  have hstar := steadyDriftVelocity_mem_Ioo hμ₁ hμ₂ hr
  exact (strictMonoOn_driftFourierD0 hμ₁ hμ₂ hr).injOn hD_mem ⟨hstar.1.le, hstar.2.le⟩
    (hD_eq.trans (driftFourierD0_steadyDriftVelocity_eq_zero hμ₁ hμ₂ hr).symm)

private lemma steadyDriftVelocity_cmp_iff_unit {μ₁ μ₂ r : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hr : 0 < r) :
    (0 < steadyDriftVelocity μ₁ μ₂ r ↔ μ₁ < μ₂) ∧
      (steadyDriftVelocity μ₁ μ₂ r = 0 ↔ μ₁ = μ₂) ∧
      (steadyDriftVelocity μ₁ μ₂ r < 0 ↔ μ₂ < μ₁) := by
  have hmem := unitDriftRatio_mem_Ioo hμ₁ hμ₂
  have hmono := strictMonoOn_driftFourierD0 hμ₁ hμ₂ zero_lt_one
  have hd0_zero : driftFourierD0 μ₁ μ₂ 1 0 = (μ₁ - μ₂) / Real.pi := by
    rw [driftFourierD0_zero μ₁ μ₂ zero_le_one, mul_one]
  have hd0_star : driftFourierD0 μ₁ μ₂ 1 (unitDriftRatio μ₁ μ₂) = 0 :=
    driftFourierD0_unitDriftRatio_eq_zero hμ₁ hμ₂
  have hpos_u : 0 < unitDriftRatio μ₁ μ₂ ↔ μ₁ < μ₂ := by
    rw [← hmono.lt_iff_lt (by norm_num : (0 : ℝ) ∈ Set.Icc (-1) 1) ⟨hmem.1.le, hmem.2.le⟩,
      hd0_zero, hd0_star, div_neg_iff]
    exact ⟨by rintro (⟨_, h2⟩ | ⟨h1, _⟩); exacts [absurd h2 Real.pi_pos.not_gt, by linarith],
      fun hlt ↦ Or.inr ⟨by linarith, Real.pi_pos⟩⟩
  have hneg_u : unitDriftRatio μ₁ μ₂ < 0 ↔ μ₂ < μ₁ := by
    rw [← hmono.lt_iff_lt ⟨hmem.1.le, hmem.2.le⟩ (by norm_num : (0 : ℝ) ∈ Set.Icc (-1) 1),
      hd0_zero, hd0_star, div_pos_iff]
    exact ⟨by rintro (⟨h1, _⟩ | ⟨_, h2⟩); exacts [by linarith, absurd h2 Real.pi_pos.not_gt],
      fun hlt ↦ Or.inl ⟨by linarith, Real.pi_pos⟩⟩
  have heq_u : unitDriftRatio μ₁ μ₂ = 0 ↔ μ₁ = μ₂ := by
    refine ⟨fun h ↦ by_contra fun hne ↦ ?_, fun h ↦ by_contra fun hne ↦ ?_⟩
    · rcases lt_or_gt_of_ne hne with hlt | hgt
      exacts [(hpos_u.mpr hlt).ne' h, (hneg_u.mpr hgt).ne h]
    · rcases lt_or_gt_of_ne hne with hlt | hgt
      exacts [(hneg_u.mp hlt).ne' h, (hpos_u.mp hgt).ne h]
  rw [steadyDriftVelocity_def]
  exact ⟨by rw [mul_pos_iff_of_pos_left hr, hpos_u],
    by rw [mul_eq_zero, or_iff_right hr.ne', heq_u],
    by rw [← neg_pos, ← mul_neg, mul_pos_iff_of_pos_left hr, neg_pos, hneg_u]⟩

/-- For $\mu_1, \mu_2 > 0$ and $r > 0$, forward steady locomotion ($D^* > 0$) occurs iff
$\mu_1 < \mu_2$. -/
theorem steadyDriftVelocity_pos_iff {μ₁ μ₂ r : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hr : 0 < r) :
    0 < steadyDriftVelocity μ₁ μ₂ r ↔ μ₁ < μ₂ :=
  (steadyDriftVelocity_cmp_iff_unit hμ₁ hμ₂ hr).1

/-- For $\mu_1, \mu_2 > 0$ and $r > 0$, steady drift vanishes ($D^* = 0$) iff $\mu_1 = \mu_2$. -/
theorem steadyDriftVelocity_eq_zero_iff {μ₁ μ₂ r : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hr : 0 < r) :
    steadyDriftVelocity μ₁ μ₂ r = 0 ↔ μ₁ = μ₂ :=
  (steadyDriftVelocity_cmp_iff_unit hμ₁ hμ₂ hr).2.1

/-- For $\mu_1, \mu_2 > 0$ and $r > 0$, backward steady locomotion ($D^* < 0$) occurs iff
$\mu_2 < \mu_1$. -/
theorem steadyDriftVelocity_neg_iff {μ₁ μ₂ r : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hr : 0 < r) :
    steadyDriftVelocity μ₁ μ₂ r < 0 ↔ μ₂ < μ₁ :=
  (steadyDriftVelocity_cmp_iff_unit hμ₁ hμ₂ hr).2.2

/-- When forward damping is smaller than backward damping ($0 < \mu_1 < \mu_2$), the steady-state
forward velocity grows strictly monotonically with the oscillation amplitude $r \ge 0$. -/
theorem steadyDriftVelocity_strictMono_amplitude {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ : μ₁ < μ₂) :
    StrictMonoOn (steadyDriftVelocity μ₁ μ₂) (Set.Ici 0) := by
  have hu : 0 < unitDriftRatio μ₁ μ₂ := by
    simpa [steadyDriftVelocity_def] using
      (steadyDriftVelocity_pos_iff hμ₁ (hμ₁.trans hμ) zero_lt_one).mpr hμ
  intro r₁ _ r₂ _ hr
  rw [steadyDriftVelocity_def, steadyDriftVelocity_def]
  exact mul_lt_mul_of_pos_right hr hu

/-- Variant stationary drift left-hand side with $\sqrt{r^2 - D}$ in place of $\sqrt{r^2 - D^2}$,
retained to witness that it fails to vanish at the true equilibrium. -/
noncomputable def driftEq33PaperLHS (μ₁ μ₂ r D : ℝ) : ℝ :=
  (μ₁ - μ₂) * Real.sqrt (r ^ 2 - D) + D * ((μ₂ - μ₁) * Real.arccos (D / r) + Real.pi * μ₁)

theorem driftEq33PaperLHS_def (μ₁ μ₂ r D : ℝ) : driftEq33PaperLHS μ₁ μ₂ r D =
    (μ₁ - μ₂) * Real.sqrt (r ^ 2 - D) +
      D * ((μ₂ - μ₁) * Real.arccos (D / r) + Real.pi * μ₁) := by rfl

/-- Concrete witness at $\mu_1 = 1, \mu_2 = 2$: the unique normalized equilibrium
`unitDriftRatio 1 2` lies in $(1/10, 1) \subset (0, 1)$. -/
theorem unitDriftRatio_one_two_mem_Ioo :
    0 < unitDriftRatio 1 2 ∧ unitDriftRatio 1 2 < 1 ∧ (1 / 10 : ℝ) < unitDriftRatio 1 2 := by
  have hmem := unitDriftRatio_mem_Ioo (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 2)
  have h_eval_neg : driftFourierD0 1 2 1 (1 / 10) < 0 := by
    rw [driftFourierD0_def]
    have hsqrt : (9 / 10 : ℝ) ≤ Real.sqrt (1 ^ 2 - (1 / 10 : ℝ) ^ 2) :=
      Real.le_sqrt_of_sq_le (by norm_num)
    have harccos : Real.arccos ((1 / 10 : ℝ) / 1) < Real.pi / 2 := by
      rw [div_one, Real.arccos_lt_pi_div_two]; norm_num
    have hpi : Real.pi < 4 := Real.pi_lt_four
    exact mul_neg_of_pos_of_neg (one_div_pos.mpr Real.pi_pos) (by linarith)
  have h_lt : (1 / 10 : ℝ) < unitDriftRatio 1 2 := by
    have hmono := strictMonoOn_driftFourierD0 (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (0 : ℝ) < 2) zero_lt_one
    rw [← hmono.lt_iff_lt (by norm_num : (1 / 10 : ℝ) ∈ Set.Icc (-1) 1) ⟨hmem.1.le, hmem.2.le⟩,
      driftFourierD0_unitDriftRatio_eq_zero (by norm_num) (by norm_num)]
    exact h_eval_neg
  exact ⟨by linarith, hmem.2, h_lt⟩

/-- Witness of the missing square in `driftEq33PaperLHS` at $\mu_1 = 1, \mu_2 = 2, r = 1$: at the
true equilibrium $D^* = \mathrm{unitDriftRatio}\,1\,2 \in (0, 1)$, we have $(D^*)^2 < D^*$, so
$\sqrt{1 - D^*} < \sqrt{1 - (D^*)^2}$ and `driftEq33PaperLHS 1 2 1 D* ≠ 0`. -/
theorem eq33_missing_square_mismatch :
    unitDriftRatio 1 2 ∈ Set.Ioo (0 : ℝ) 1 ∧
      unitDriftRatio 1 2 ^ 2 < unitDriftRatio 1 2 ∧
      Real.sqrt (1 ^ 2 - unitDriftRatio 1 2) < Real.sqrt (1 ^ 2 - unitDriftRatio 1 2 ^ 2) ∧
      driftEq33PaperLHS 1 2 1 (unitDriftRatio 1 2) ≠ 0 := by
  obtain ⟨h0, h1, _⟩ := unitDriftRatio_one_two_mem_Ioo
  set D := unitDriftRatio 1 2
  have hsq_lt : D ^ 2 < D := by nlinarith
  have hsqrt_lt : Real.sqrt (1 ^ 2 - D) < Real.sqrt (1 ^ 2 - D ^ 2) :=
    Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have hd0 := driftFourierD0_unitDriftRatio_eq_zero (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 2)
  have hsub : driftEq33PaperLHS 1 2 1 D - Real.pi * driftFourierD0 1 2 1 D =
      Real.sqrt (1 ^ 2 - D ^ 2) - Real.sqrt (1 ^ 2 - D) := by
    rw [driftEq33PaperLHS_def, driftFourierD0_def]; field_simp [Real.pi_ne_zero]; ring
  have hpaper_pos : 0 < driftEq33PaperLHS 1 2 1 D := by
    rw [hd0, mul_zero, sub_zero] at hsub; linarith
  exact ⟨⟨h0, h1⟩, hsq_lt, hsqrt_lt, hpaper_pos.ne'⟩

/-! ### Global exponential stability of the slow-flow and rotatory drift ODEs -/

/-- Global coercivity of the extended DC damping function $d_{0,\mathrm{ext}}(\mu_1, \mu_2, r, D)$
with slope at least $\min(\mu_1, \mu_2)$ across all of $\mathbb{R}$. -/
theorem min_mul_sub_le_driftFourierD0Ext_sub (μ₁ μ₂ : ℝ) {r D₁ D₂ : ℝ} (hr : 0 < r)
    (hD : D₁ ≤ D₂) :
    min μ₁ μ₂ * (D₂ - D₁) ≤ driftFourierD0Ext μ₁ μ₂ r D₂ - driftFourierD0Ext μ₁ μ₂ r D₁ := by
  let c := min μ₁ μ₂
  let g : ℝ → ℝ := fun D ↦ driftFourierD0Ext μ₁ μ₂ r D - c * D
  suffices hmono : g D₁ ≤ g D₂ by dsimp [g, c] at hmono; linarith
  have hleft : MonotoneOn g (Set.Iic (-r)) := fun x hx y hy hxy ↦ by
    dsimp [g]; rw [driftFourierD0Ext_of_le_neg μ₁ μ₂ hr hx, driftFourierD0Ext_of_le_neg μ₁ μ₂ hr hy]
    have hc : 0 ≤ μ₂ - c := sub_nonneg.mpr (min_le_right μ₁ μ₂); nlinarith
  have hright : MonotoneOn g (Set.Ici r) := fun x hx y hy hxy ↦ by
    dsimp [g]; rw [driftFourierD0Ext_of_le μ₁ μ₂ hx, driftFourierD0Ext_of_le μ₁ μ₂ hy]
    have hc : 0 ≤ μ₁ - c := sub_nonneg.mpr (min_le_left μ₁ μ₂); nlinarith
  have hmid : MonotoneOn g (Set.Icc (-r) r) := by
    let g0 : ℝ → ℝ := fun D ↦ driftFourierD0 μ₁ μ₂ r D - c * D
    have heq : Set.EqOn g g0 (Set.Icc (-r) r) := fun x hx ↦ by
      dsimp [g, g0]; rw [driftFourierD0Ext_of_abs_le μ₁ μ₂ hr (abs_le.mpr hx)]
    have hg0_mono : MonotoneOn g0 (Set.Icc (-r) r) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (-r) r)
        ((continuous_driftFourierD0 μ₁ μ₂ r).sub (continuous_const.mul continuous_id)).continuousOn
        (f' := fun D ↦ (1 / Real.pi) * ((μ₂ - μ₁) * Real.arccos (D / r) + Real.pi * μ₁) - c)
        (fun D hD' ↦ ?_) (fun D _ ↦ sub_nonneg.mpr (deriv_driftFourierD0_ge_min μ₁ μ₂ r D))
      rw [interior_Icc] at hD'
      have hc : HasDerivAt (fun x : ℝ ↦ c * x) c D := by simpa using (hasDerivAt_id D).const_mul c
      exact ((hasDerivAt_driftFourierD0 μ₁ μ₂ hr (abs_lt.mpr hD')).fun_sub hc).hasDerivWithinAt
    intro x hx y hy hxy; rw [heq hx, heq hy]; exact hg0_mono hx hy hxy
  have hle_neg_r : ∀ x ≤ -r, ∀ y ∈ Set.Icc (-r) r, g x ≤ g y := fun x hx y hy ↦
    (hleft hx (Set.mem_Iic.mpr le_rfl) hx).trans (hmid ⟨le_rfl, by linarith⟩ hy hy.1)
  have hmid_le_r : ∀ x ∈ Set.Icc (-r) r, ∀ y ≥ r, g x ≤ g y := fun x hx y hy ↦
    (hmid hx ⟨by linarith, le_rfl⟩ hx.2).trans (hright (Set.mem_Ici.mpr le_rfl) hy hy)
  rcases le_or_gt D₁ (-r) with hx1 | hx1
  · rcases le_or_gt D₂ (-r) with hy1 | hy1
    · exact hleft hx1 hy1 hD
    · rcases le_or_gt D₂ r with hy2 | hy2
      · exact hle_neg_r D₁ hx1 D₂ ⟨hy1.le, hy2⟩
      · exact (hle_neg_r D₁ hx1 r ⟨by linarith, le_rfl⟩).trans
          (hright (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy2.le) hy2.le)
  · rcases le_or_gt D₁ r with hx2 | hx2
    · rcases le_or_gt D₂ r with hy2 | hy2
      · exact hmid ⟨hx1.le, hx2⟩ ⟨by linarith, hy2⟩ hD
      · exact hmid_le_r D₁ ⟨hx1.le, hx2⟩ D₂ (Set.mem_Ici.mpr hy2.le)
    · exact hright (Set.mem_Ici.mpr hx2.le) (Set.mem_Ici.mpr (hx2.le.trans hD)) hD

/-- Global strict monotonicity of `driftFourierD0Ext` for $\mu_1, \mu_2 > 0$ and $r > 0$. -/
theorem strictMono_driftFourierD0Ext {μ₁ μ₂ r : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hr : 0 < r) :
    StrictMono (driftFourierD0Ext μ₁ μ₂ r) := fun D₁ D₂ hlt ↦ by
  have hcoerc := min_mul_sub_le_driftFourierD0Ext_sub μ₁ μ₂ hr hlt.le
  have hpos : 0 < min μ₁ μ₂ * (D₂ - D₁) := mul_pos (lt_min hμ₁ hμ₂) (sub_pos.mpr hlt)
  linarith

/-- Any global solution to $d_{0,\mathrm{ext}}(\mu_1, \mu_2, r, D) = 0$ equals
`steadyDriftVelocity`. -/
theorem steadyDriftVelocity_eq_of_driftFourierD0Ext_eq_zero {μ₁ μ₂ r D : ℝ} (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 < μ₂) (hr : 0 < r) (hD_eq : driftFourierD0Ext μ₁ μ₂ r D = 0) :
    D = steadyDriftVelocity μ₁ μ₂ r :=
  (strictMono_driftFourierD0Ext hμ₁ hμ₂ hr).injective
    (hD_eq.trans (driftFourierD0Ext_steadyDriftVelocity_eq_zero hμ₁ hμ₂ hr).symm)

private lemma abs_sub_le_exp_of_coercive_ode {f : ℝ → ℝ} {Dstar κ : ℝ}
    (hf0 : f Dstar = 0) (hcoerc : ∀ x y : ℝ, x ≤ y → κ * (y - x) ≤ f y - f x)
    {D : ℝ → ℝ} (hD : ∀ t ≥ 0, HasDerivAt D (-f (D t)) t) {t : ℝ} (ht : 0 ≤ t) :
    |D t - Dstar| ≤ |D 0 - Dstar| * Real.exp (-κ * t) := by
  let E : ℝ → ℝ := fun s ↦ (D s - Dstar) ^ 2
  let E' : ℝ → ℝ := fun s ↦ 2 * (D s - Dstar) * (-f (D s))
  have hE_cont : ContinuousOn E (Set.Icc 0 t) := fun s hs ↦
    (((hD s hs.1).continuousAt.sub continuousAt_const).pow 2).continuousWithinAt
  have hE_deriv : ∀ s ∈ Set.Ioo 0 t, HasDerivAt E (E' s) s := fun s hs ↦ by
    simpa [E, E', pow_one] using ((hD s hs.1.le).sub_const Dstar).fun_pow 2
  have hineq : ∀ s ∈ Set.Ioo 0 t, E' s ≤ (-(2 * κ)) * E s := fun s _ ↦ by
    have hprod : κ * (D s - Dstar) ^ 2 ≤ (D s - Dstar) * f (D s) := by
      rcases le_total Dstar (D s) with hle | hle
      · have h := hcoerc Dstar (D s) hle; rw [hf0, sub_zero] at h; nlinarith
      · have h := hcoerc (D s) Dstar hle; rw [hf0, zero_sub] at h; nlinarith
    dsimp [E, E']; linarith
  have hcomp := TauCeti.le_mul_exp_integral_of_deriv_le_mul ht hE_cont continuousOn_const
    intervalIntegrable_const hE_deriv hineq
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hcomp
  have hsq : (D t - Dstar) ^ 2 ≤ (|D 0 - Dstar| * Real.exp (-κ * t)) ^ 2 := by
    have hrhs : (|D 0 - Dstar| * Real.exp (-κ * t)) ^ 2 =
        (D 0 - Dstar) ^ 2 * Real.exp (t * -(2 * κ)) := by
      rw [mul_pow, sq_abs, ← Real.exp_nat_mul]; congr 2; ring
    rwa [hrhs]
  simpa [Real.sqrt_sq_eq_abs, Real.sqrt_sq
    (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)] using Real.sqrt_le_sqrt hsq

private lemma tendsto_of_abs_sub_le_exp {D : ℝ → ℝ} {Dstar κ : ℝ} (hκ : 0 < κ)
    (hbound : ∀ t ≥ 0, |D t - Dstar| ≤ |D 0 - Dstar| * Real.exp (-κ * t)) :
    Filter.Tendsto D Filter.atTop (nhds Dstar) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Filter.Tendsto (fun t ↦ |D 0 - Dstar| * Real.exp (-κ * t)) Filter.atTop (nhds 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (Filter.tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hκ))).const_mul |D 0 - Dstar|
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
  simpa [Real.norm_eq_abs] using hbound t ht

/-- Global exponential convergence for $D' = -d_{0,\mathrm{ext}}(\mu_1, \mu_2, r, D)$ with rate
$\min(\mu_1, \mu_2)$. -/
theorem abs_sub_steadyDriftVelocity_le_exp_of_driftODE {μ₁ μ₂ r : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hr : 0 < r) {D : ℝ → ℝ} (hD : ∀ t ≥ 0, HasDerivAt D (-driftFourierD0Ext μ₁ μ₂ r (D t)) t)
    {t : ℝ} (ht : 0 ≤ t) :
    |D t - steadyDriftVelocity μ₁ μ₂ r| ≤
      |D 0 - steadyDriftVelocity μ₁ μ₂ r| * Real.exp (-min μ₁ μ₂ * t) :=
  abs_sub_le_exp_of_coercive_ode (driftFourierD0Ext_steadyDriftVelocity_eq_zero hμ₁ hμ₂ hr)
    (fun _ _ hxy ↦ min_mul_sub_le_driftFourierD0Ext_sub μ₁ μ₂ hr hxy) hD ht

/-- Asymptotic convergence $D(t) \to D^*(r)$ for $D' = -d_{0,\mathrm{ext}}(\mu_1, \mu_2, r, D)$. -/
theorem tendsto_steadyDriftVelocity_of_driftODE {μ₁ μ₂ r : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hr : 0 < r) {D : ℝ → ℝ}
    (hD : ∀ t ≥ 0, HasDerivAt D (-driftFourierD0Ext μ₁ μ₂ r (D t)) t) :
    Filter.Tendsto D Filter.atTop (nhds (steadyDriftVelocity μ₁ μ₂ r)) :=
  tendsto_of_abs_sub_le_exp (lt_min hμ₁ hμ₂)
    (fun _ ht ↦ abs_sub_steadyDriftVelocity_le_exp_of_driftODE hμ₁ hμ₂ hr hD ht)

/-- Global exponential convergence for $D_a' = -\varepsilon d_{0,\mathrm{ext}}(\mu_1, \mu_2,
\varepsilon B, D_a)$ with rate $\varepsilon \min(\mu_1, \mu_2)$. -/
theorem abs_sub_steadyDriftVelocity_le_exp_of_rotatoryDriftODE {μ₁ μ₂ ε B : ℝ} (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 < μ₂) (hε : 0 < ε) (hB : 0 < B) {D : ℝ → ℝ}
    (hD : ∀ t ≥ 0, HasDerivAt D (-ε * driftFourierD0Ext μ₁ μ₂ (ε * B) (D t)) t) {t : ℝ}
    (ht : 0 ≤ t) :
    |D t - steadyDriftVelocity μ₁ μ₂ (ε * B)| ≤
      |D 0 - steadyDriftVelocity μ₁ μ₂ (ε * B)| * Real.exp (-(ε * min μ₁ μ₂) * t) := by
  have hD' : ∀ s ≥ 0, HasDerivAt D (-(ε * driftFourierD0Ext μ₁ μ₂ (ε * B) (D s))) s := fun s hs ↦
    by simpa [neg_mul] using hD s hs
  refine abs_sub_le_exp_of_coercive_ode (f := fun x ↦ ε * driftFourierD0Ext μ₁ μ₂ (ε * B) x)
    ?_ ?_ hD' ht
  · rw [driftFourierD0Ext_steadyDriftVelocity_eq_zero hμ₁ hμ₂ (mul_pos hε hB), mul_zero]
  · intro x y hxy
    have hmul := mul_le_mul_of_nonneg_left
      (min_mul_sub_le_driftFourierD0Ext_sub μ₁ μ₂ (mul_pos hε hB) hxy) hε.le; linarith

/-- Asymptotic convergence $D_a(t) \to D^*(\varepsilon B)$ for the rotatory averaged drift
ODE. -/
theorem tendsto_steadyDriftVelocity_of_rotatoryDriftODE {μ₁ μ₂ ε B : ℝ} (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 < μ₂) (hε : 0 < ε) (hB : 0 < B) {D : ℝ → ℝ}
    (hD : ∀ t ≥ 0, HasDerivAt D (-ε * driftFourierD0Ext μ₁ μ₂ (ε * B) (D t)) t) :
    Filter.Tendsto D Filter.atTop (nhds (steadyDriftVelocity μ₁ μ₂ (ε * B))) :=
  tendsto_of_abs_sub_le_exp (mul_pos hε (lt_min hμ₁ hμ₂))
    (fun _ ht ↦ abs_sub_steadyDriftVelocity_le_exp_of_rotatoryDriftODE hμ₁ hμ₂ hε hB hD ht)

end Papers.arxiv_2602_16277

end
