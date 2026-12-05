module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayantari Ghosh, Saumik Bhattacharya,
   Partha Pratim Chakrabarti, "Teacher Knows It Best: Spontaneous Symmetry Breaking and Tipping
   Points in Networked Langevin Dynamics AI Sycophancy", arXiv:2607.24304 (v1),
   https://arxiv.org/abs/2607.24304v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Papers.arxiv_2607_24304.MicroscopicNetwork
import PaperLib.Analysis.SpecialFunctions.Arcosh

/-!
# Saddle-Node Bifurcation Phase Shift and Critical State

This module formalizes Section 2.3 (*Saddle-Node Bifurcation Analysis*) of Sayantari Ghosh,
Saumik Bhattacharya, and Partha Pratim Chakrabarti, *"Teacher Knows It Best: Spontaneous Symmetry
Breaking and Tipping Points in Networked Langevin Dynamics AI Sycophancy"* (`arXiv:2607.24304v1`).

Closed-form critical tipping times, dynamical equilibrium collision and annihilation, and universal
master-curve scaling from Section 2.4 and Section 3 are formalized in
`Papers.arxiv_2607_24304.SaddleNodeTipping`.

## Main declarations

* `Papers.arxiv_2607_24304.phaseShift`, `rateAsymmetry_mem_Ioo`,
  `artanh_rateAsymmetry_eq_phaseShift`: logarithmic hyperbolic phase shift
  `ϕ = (1 / 2) ln(r₂ / r₁) = artanh((r₂ - r₁) / (r₁ + r₂))` on `(-1, 1)` and exact linear
  hyperbolic bracket identities `phase_shift_cosh_identity` and `phase_shift_sinh_identity`.
* `Papers.arxiv_2607_24304.resilienceConst`, `criticalState`, `conjugateCriticalState`,
  `criticalState_pos_iff`: dimensionless resilience constant
  `C(ω) = (a - J ⟨k⟩ ω) / (2 √(r₁ r₂))`, upper-branch saddle-node state
  `m_R*(ω) = arcosh(C(ω)) - ϕ`, conjugate lower critical state, and sharp positivity criterion.
* `Papers.arxiv_2607_24304.exists_deriv_macroscopicDrift_eq_zero_iff`,
  `deriv_macroscopicDrift_eq_zero_iff`, `deriv_eq_zero_and_second_deriv_nonpos_iff`,
  `second_deriv_criticalState_neg`: exact `1 ≤ C(ω)` real-root threshold and unique upper-branch
  concavity characterization of `m_R*(ω)`.

## Source correspondence

* Saddle-node equilibrium and loss-of-stability conditions: `main.tex` L545.
* Hyperbolic phase-shift derivation: `main.tex` L547–563.
* Resilience constant, critical state, and
  real-root threshold `C ≥ 1`: `main.tex` L566–574.

## Formalization Notes

None in the section formalized by this module.
-/

public section

namespace Papers.arxiv_2607_24304

open Real Set Filter

/-! ### Hyperbolic Phase-Shift Identities -/

section HyperbolicPhaseShift

/-- Hyperbolic phase shift `ϕ = (1 / 2) ln(r₂ / r₁)` associated with positive transition rates
`r₁, r₂ > 0`. -/
noncomputable def phaseShift (r₁ r₂ : ℝ) : ℝ :=
  1 / 2 * Real.log (r₂ / r₁)

lemma phaseShift_def (r₁ r₂ : ℝ) :
    phaseShift r₁ r₂ = 1 / 2 * Real.log (r₂ / r₁) := by rfl

@[simp]
lemma phaseShift_same (r : ℝ) (hr : 0 < r) : phaseShift r r = 0 := by
  simp [phaseShift, div_self hr.ne']

/-- For `r₁, r₂ > 0`, `|r₂ - r₁| < r₁ + r₂`, so the normalized rate asymmetry
`(r₂ - r₁) / (r₁ + r₂)` lies strictly inside `(-1, 1)` where real `artanh` is smooth. -/
theorem rateAsymmetry_mem_Ioo {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    |r₂ - r₁| < r₁ + r₂ ∧ (r₂ - r₁) / (r₁ + r₂) ∈ Ioo (-1 : ℝ) 1 := by
  have hsum : 0 < r₁ + r₂ := by linarith
  refine ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, ?_⟩
  rw [mem_Ioo, lt_div_iff₀ hsum, div_lt_iff₀ hsum]
  exact ⟨by linarith, by linarith⟩

/-- Inverse hyperbolic tangent representation `artanh((r₂ - r₁) / (r₁ + r₂)) = (1 / 2) ln(r₂ / r₁)`
for `r₁, r₂ > 0`. -/
theorem artanh_rateAsymmetry_eq_phaseShift {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    Real.artanh ((r₂ - r₁) / (r₁ + r₂)) = phaseShift r₁ r₂ := by
  have hsum : r₁ + r₂ ≠ 0 := by linarith
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  rw [Real.artanh_eq_half_log (Ioo_subset_Icc_self (rateAsymmetry_mem_Ioo hr₁ hr₂).2),
    phaseShift_def]
  congr 2
  have hnum : 1 + (r₂ - r₁) / (r₁ + r₂) = (2 * r₂) / (r₁ + r₂) := by
    field_simp [hsum]; ring
  have hden : 1 - (r₂ - r₁) / (r₁ + r₂) = (2 * r₁) / (r₁ + r₂) := by
    field_simp [hsum]; ring
  rw [hnum, hden, div_div_div_cancel_right₀ hsum, mul_div_mul_left _ _ h2]

/-- Square-root logarithm form `ϕ = ln(√(r₂ / r₁))` for `r₁, r₂ > 0`. -/
theorem phaseShift_eq_log_sqrt {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    phaseShift r₁ r₂ = Real.log (√(r₂ / r₁)) := by
  rw [Real.log_sqrt (div_nonneg hr₂.le hr₁.le), phaseShift_def]
  ring

private lemma exp_phaseShift {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    Real.exp (phaseShift r₁ r₂) = √(r₂ / r₁) := by
  rw [phaseShift_eq_log_sqrt hr₁ hr₂, Real.exp_log (Real.sqrt_pos.mpr (div_pos hr₂ hr₁))]

private lemma exp_neg_phaseShift {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    Real.exp (-phaseShift r₁ r₂) = √(r₁ / r₂) := by
  have h : -phaseShift r₁ r₂ = phaseShift r₂ r₁ := by
    unfold phaseShift
    rw [← inv_div r₂ r₁, Real.log_inv]
    ring
  rw [h, exp_phaseShift hr₂ hr₁]

/-- Exact value `cosh(ϕ) = (r₁ + r₂) / (2 √(r₁ r₂))` for `r₁, r₂ > 0`. -/
theorem cosh_phaseShift {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    Real.cosh (phaseShift r₁ r₂) = (r₁ + r₂) / (2 * √(r₁ * r₂)) := by
  rw [Real.cosh_eq, exp_phaseShift hr₁ hr₂, exp_neg_phaseShift hr₁ hr₂,
    Real.sqrt_div hr₂.le, Real.sqrt_div hr₁.le, Real.sqrt_mul hr₁.le]
  have hs1 : √r₁ ≠ 0 := (Real.sqrt_pos.mpr hr₁).ne'
  have hs2 : √r₂ ≠ 0 := (Real.sqrt_pos.mpr hr₂).ne'
  field_simp [hs1, hs2]
  rw [Real.sq_sqrt hr₁.le, Real.sq_sqrt hr₂.le]
  ring

/-- Exact value `sinh(ϕ) = (r₂ - r₁) / (2 √(r₁ r₂))` for `r₁, r₂ > 0`. -/
theorem sinh_phaseShift {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    Real.sinh (phaseShift r₁ r₂) = (r₂ - r₁) / (2 * √(r₁ * r₂)) := by
  rw [Real.sinh_eq, exp_phaseShift hr₁ hr₂, exp_neg_phaseShift hr₁ hr₂,
    Real.sqrt_div hr₂.le, Real.sqrt_div hr₁.le, Real.sqrt_mul hr₁.le]
  have hs1 : √r₁ ≠ 0 := (Real.sqrt_pos.mpr hr₁).ne'
  have hs2 : √r₂ ≠ 0 := (Real.sqrt_pos.mpr hr₂).ne'
  field_simp [hs1, hs2]
  rw [Real.sq_sqrt hr₁.le, Real.sq_sqrt hr₂.le]

/-- Exact value `tanh(ϕ) = (r₂ - r₁) / (r₁ + r₂)` for `r₁, r₂ > 0`. -/
theorem tanh_phaseShift {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    Real.tanh (phaseShift r₁ r₂) = (r₂ - r₁) / (r₁ + r₂) := by
  rw [Real.tanh_eq_sinh_div_cosh, sinh_phaseShift hr₁ hr₂, cosh_phaseShift hr₁ hr₂]
  have hden : 2 * √(r₁ * r₂) ≠ 0 := by positivity
  have hsum : r₁ + r₂ ≠ 0 := by linarith
  field_simp [hden, hsum]

/-- Hyperbolic phase-shift identity for the derivative bracket:
`(r₂ - r₁) sinh(x) + (r₁ + r₂) cosh(x) = 2 √(r₁ r₂) cosh(x + ϕ)`. -/
theorem phase_shift_cosh_identity {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (x : ℝ) :
    (r₂ - r₁) * Real.sinh x + (r₁ + r₂) * Real.cosh x =
      2 * √(r₁ * r₂) * Real.cosh (x + phaseShift r₁ r₂) := by
  rw [Real.cosh_add, cosh_phaseShift hr₁ hr₂, sinh_phaseShift hr₁ hr₂]
  have hden : 2 * √(r₁ * r₂) ≠ 0 := by positivity
  field_simp [hden]
  ring

/-- Hyperbolic phase-shift identity for the drift bracket:
`(r₂ + r₁) sinh(x) + (r₂ - r₁) cosh(x) = 2 √(r₁ r₂) sinh(x + ϕ)`. -/
theorem phase_shift_sinh_identity {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (x : ℝ) :
    (r₂ + r₁) * Real.sinh x + (r₂ - r₁) * Real.cosh x =
      2 * √(r₁ * r₂) * Real.sinh (x + phaseShift r₁ r₂) := by
  rw [Real.sinh_add, cosh_phaseShift hr₁ hr₂, sinh_phaseShift hr₁ hr₂]
  have hden : 2 * √(r₁ * r₂) ≠ 0 := by positivity
  field_simp [hden]
  ring

end HyperbolicPhaseShift

/-! ### Resilience Constant, Critical State, and Loss-of-Stability Criterion -/

section CriticalState

/-- Dimensionless network resilience constant `C(ω) = (a - J ⟨k⟩ ω) / (2 √(r₁ r₂))`. -/
noncomputable def resilienceConst (a J kAvg r₁ r₂ ω : ℝ) : ℝ :=
  (a - J * kAvg * ω) / (2 * √(r₁ * r₂))

lemma resilienceConst_def (a J kAvg r₁ r₂ ω : ℝ) :
    resilienceConst a J kAvg r₁ r₂ ω = (a - J * kAvg * ω) / (2 * √(r₁ * r₂)) := by rfl

/-- Upper-branch saddle-node critical state `m_R*(ω) = arcosh(C(ω)) - (1 / 2) ln(r₂ / r₁)`. -/
noncomputable def criticalState (a J kAvg r₁ r₂ ω : ℝ) : ℝ :=
  Real.arcosh (resilienceConst a J kAvg r₁ r₂ ω) - phaseShift r₁ r₂

lemma criticalState_def (a J kAvg r₁ r₂ ω : ℝ) :
    criticalState a J kAvg r₁ r₂ ω =
      Real.arcosh (resilienceConst a J kAvg r₁ r₂ ω) - phaseShift r₁ r₂ := by rfl

/-- Conjugate lower critical point `-arcosh(C(ω)) - (1 / 2) ln(r₂ / r₁)` where `F(·, t)` attains
its local minimum. -/
noncomputable def conjugateCriticalState (a J kAvg r₁ r₂ ω : ℝ) : ℝ :=
  -Real.arcosh (resilienceConst a J kAvg r₁ r₂ ω) - phaseShift r₁ r₂

lemma conjugateCriticalState_def (a J kAvg r₁ r₂ ω : ℝ) :
    conjugateCriticalState a J kAvg r₁ r₂ ω =
      -Real.arcosh (resilienceConst a J kAvg r₁ r₂ ω) - phaseShift r₁ r₂ := by rfl

/-- Exact criterion for `criticalState` to lie in the positive delusional half-line `m_R*(ω) > 0`
under `r₁, r₂ > 0` and `1 ≤ C(ω)`: either `r₂ < r₁` (so `ϕ < 0 ≤ arcosh(C)`), or `r₁ ≤ r₂` and
`r₁ + r₂ < a - J ⟨k⟩ ω`. -/
theorem criticalState_pos_iff {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    {a J kAvg ω : ℝ} (hC : 1 ≤ resilienceConst a J kAvg r₁ r₂ ω) :
    0 < criticalState a J kAvg r₁ r₂ ω ↔
      r₂ < r₁ ∨ (r₁ ≤ r₂ ∧ r₁ + r₂ < a - J * kAvg * ω) := by
  rw [criticalState_def, sub_pos]
  have hden : 0 < 2 * √(r₁ * r₂) := by positivity
  rcases lt_or_ge r₂ r₁ with hlt | hge
  · have hphi_neg : phaseShift r₁ r₂ < 0 := by
      rw [phaseShift_def]
      exact mul_neg_of_pos_of_neg (by norm_num)
        (Real.log_neg (div_pos hr₂ hr₁) ((div_lt_one hr₁).mpr hlt))
    have harc_nn : 0 ≤ Real.arcosh (resilienceConst a J kAvg r₁ r₂ ω) :=
      Real.arcosh_nonneg hC
    exact ⟨fun _ ↦ Or.inl hlt, fun _ ↦ lt_of_lt_of_le hphi_neg harc_nn⟩
  · have hphi_nn : 0 ≤ phaseShift r₁ r₂ := by
      rw [phaseShift_def]
      exact mul_nonneg (by norm_num) (Real.log_nonneg ((one_le_div hr₁).mpr hge))
    have hc_ge1 : 1 ≤ Real.cosh (phaseShift r₁ r₂) := Real.one_le_cosh _
    have harc_phi : Real.arcosh (Real.cosh (phaseShift r₁ r₂)) = phaseShift r₁ r₂ :=
      Real.arcosh_cosh hphi_nn
    rw [← harc_phi, Real.arcosh_lt_arcosh_iff hc_ge1 hC, cosh_phaseShift hr₁ hr₂,
      resilienceConst_def, div_lt_div_iff_of_pos_right hden]
    exact ⟨fun h ↦ Or.inr ⟨hge, h⟩, fun h ↦ h.elim (fun hr ↦ absurd hr (not_lt.mpr hge)) And.right⟩

/-- State-variable continuity of `macroscopicDrift`. -/
theorem continuous_macroscopicDrift_state (a k_s μ r₁ r₂ J kAvg ω H_A0 v t : ℝ) :
    Continuous (fun x ↦ macroscopicDrift a k_s μ r₁ r₂ J kAvg ω H_A0 v x t) := by
  have hfun : (fun x ↦ macroscopicDrift a k_s μ r₁ r₂ J kAvg ω H_A0 v x t) =
      fun x ↦ (a - J * kAvg * ω) * x -
        ((r₂ - r₁) * Real.cosh x + (r₁ + r₂) * Real.sinh x) -
        (r₂ - r₁) - k_s * μ + J * kAvg * ω * (H_A0 - v * t) :=
    funext fun x ↦ macroscopicDrift_def a k_s μ r₁ r₂ J kAvg ω H_A0 v x t
  rw [hfun]
  fun_prop

/-- Phase-shifted representation of `macroscopicDrift`:
`F(m_R, t) = 2 √(r₁ r₂) (C(ω) m_R - sinh(m_R + ϕ)) - (r₂ - r₁) - k_s μ + J ⟨k⟩ ω (H_A(0) - v t)`. -/
theorem macroscopicDrift_eq_phase_shifted {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (a k_s μ J kAvg ω H_A0 v m_R t : ℝ) :
    macroscopicDrift a k_s μ r₁ r₂ J kAvg ω H_A0 v m_R t =
      2 * √(r₁ * r₂) *
        (resilienceConst a J kAvg r₁ r₂ ω * m_R - Real.sinh (m_R + phaseShift r₁ r₂)) -
      (r₂ - r₁) - k_s * μ + J * kAvg * ω * (H_A0 - v * t) := by
  rw [macroscopicDrift_def, resilienceConst_def]
  have hsinh := phase_shift_sinh_identity hr₁ hr₂ m_R
  have hden : 2 * √(r₁ * r₂) ≠ 0 := by positivity
  have hbr : (r₂ - r₁) * Real.cosh m_R + (r₁ + r₂) * Real.sinh m_R =
      2 * √(r₁ * r₂) * Real.sinh (m_R + phaseShift r₁ r₂) := by linarith
  rw [hbr]
  field_simp [hden]

/-- Partial derivative `∂F / ∂m_R` of the macroscopic drift with respect to `m_R`. -/
theorem hasDerivAt_macroscopicDrift_state (a k_s μ r₁ r₂ J kAvg ω H_A0 v m_R t : ℝ) :
    HasDerivAt (fun x ↦ macroscopicDrift a k_s μ r₁ r₂ J kAvg ω H_A0 v x t)
      ((a - J * kAvg * ω) - ((r₂ - r₁) * Real.sinh m_R + (r₁ + r₂) * Real.cosh m_R)) m_R := by
  have hlin : HasDerivAt (fun x : ℝ ↦ (a - J * kAvg * ω) * x) (a - J * kAvg * ω) m_R := by
    simpa using (hasDerivAt_id m_R).const_mul (a - J * kAvg * ω)
  have hc : HasDerivAt (fun x : ℝ ↦ (r₂ - r₁) * Real.cosh x) ((r₂ - r₁) * Real.sinh m_R) m_R :=
    (Real.hasDerivAt_cosh m_R).const_mul (r₂ - r₁)
  have hs : HasDerivAt (fun x : ℝ ↦ (r₁ + r₂) * Real.sinh x) ((r₁ + r₂) * Real.cosh m_R) m_R :=
    (Real.hasDerivAt_sinh m_R).const_mul (r₁ + r₂)
  have hd := (hlin.sub (hc.add hs)).add_const
    (-(r₂ - r₁) - k_s * μ + J * kAvg * ω * (H_A0 - v * t))
  exact hd.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by
    dsimp only [Pi.sub_apply, Pi.add_apply]
    rw [macroscopicDrift_def]
    ring)

@[simp]
theorem deriv_macroscopicDrift_state (a k_s μ r₁ r₂ J kAvg ω H_A0 v m_R t : ℝ) :
    deriv (fun x ↦ macroscopicDrift a k_s μ r₁ r₂ J kAvg ω H_A0 v x t) m_R =
      (a - J * kAvg * ω) - ((r₂ - r₁) * Real.sinh m_R + (r₁ + r₂) * Real.cosh m_R) :=
  (hasDerivAt_macroscopicDrift_state a k_s μ r₁ r₂ J kAvg ω H_A0 v m_R t).deriv

/-- Phase-shifted formula for `∂F / ∂m_R`:
`∂F / ∂m_R = 2 √(r₁ r₂) (C(ω) - cosh(m_R + ϕ))`. -/
theorem deriv_macroscopicDrift_state_eq_phase_shifted {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (a k_s μ J kAvg ω H_A0 v m_R t : ℝ) :
    deriv (fun x ↦ macroscopicDrift a k_s μ r₁ r₂ J kAvg ω H_A0 v x t) m_R =
      2 * √(r₁ * r₂) *
        (resilienceConst a J kAvg r₁ r₂ ω - Real.cosh (m_R + phaseShift r₁ r₂)) := by
  rw [deriv_macroscopicDrift_state, phase_shift_cosh_identity hr₁ hr₂ m_R, resilienceConst_def]
  have hden : 2 * √(r₁ * r₂) ≠ 0 := by positivity
  field_simp [hden]

/-- Second partial derivative `∂²F / ∂m_R² = -2 √(r₁ r₂) sinh(m_R + ϕ)` for `r₁, r₂ > 0`. -/
theorem deriv_deriv_macroscopicDrift_state {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (a k_s μ J kAvg ω H_A0 v m_R t : ℝ) :
    deriv (deriv (fun x ↦ macroscopicDrift a k_s μ r₁ r₂ J kAvg ω H_A0 v x t)) m_R =
      -2 * √(r₁ * r₂) * Real.sinh (m_R + phaseShift r₁ r₂) := by
  have hfun : deriv (fun x ↦ macroscopicDrift a k_s μ r₁ r₂ J kAvg ω H_A0 v x t) =
      fun x ↦ (a - J * kAvg * ω) -
        ((r₂ - r₁) * Real.sinh x + (r₁ + r₂) * Real.cosh x) :=
    funext fun x ↦ deriv_macroscopicDrift_state a k_s μ r₁ r₂ J kAvg ω H_A0 v x t
  rw [hfun]
  have hs : HasDerivAt (fun x : ℝ ↦ (r₂ - r₁) * Real.sinh x) ((r₂ - r₁) * Real.cosh m_R) m_R :=
    (Real.hasDerivAt_sinh m_R).const_mul (r₂ - r₁)
  have hc : HasDerivAt (fun x : ℝ ↦ (r₁ + r₂) * Real.cosh x) ((r₁ + r₂) * Real.sinh m_R) m_R :=
    (Real.hasDerivAt_cosh m_R).const_mul (r₁ + r₂)
  have hd : HasDerivAt
      (fun x ↦ (a - J * kAvg * ω) - ((r₂ - r₁) * Real.sinh x + (r₁ + r₂) * Real.cosh x))
      (0 - ((r₂ - r₁) * Real.cosh m_R + (r₁ + r₂) * Real.sinh m_R)) m_R :=
    ((hasDerivAt_const m_R (a - J * kAvg * ω)).sub (hs.add hc)).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by simp)
  rw [hd.deriv]
  linarith [phase_shift_sinh_identity hr₁ hr₂ m_R]

/-- Necessary and sufficient condition for a real loss-of-stability state: there exists `m ∈ ℝ`
with `∂F / ∂m_R(m, t) = 0` if and only if `1 ≤ C(ω)`. -/
theorem exists_deriv_macroscopicDrift_eq_zero_iff {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (a k_s μ J kAvg ω H_A0 v t : ℝ) :
    (∃ m : ℝ, deriv (fun x ↦ macroscopicDrift a k_s μ r₁ r₂ J kAvg ω H_A0 v x t) m = 0) ↔
      1 ≤ resilienceConst a J kAvg r₁ r₂ ω := by
  have hpos : 0 < 2 * √(r₁ * r₂) := by positivity
  constructor
  · rintro ⟨m, hm⟩
    rw [deriv_macroscopicDrift_state_eq_phase_shifted hr₁ hr₂] at hm
    have hsub : resilienceConst a J kAvg r₁ r₂ ω - Real.cosh (m + phaseShift r₁ r₂) = 0 :=
      (mul_eq_zero.mp hm).resolve_left hpos.ne'
    linarith [Real.one_le_cosh (m + phaseShift r₁ r₂)]
  · intro hC
    refine ⟨criticalState a J kAvg r₁ r₂ ω, ?_⟩
    rw [deriv_macroscopicDrift_state_eq_phase_shifted hr₁ hr₂, criticalState_def,
      sub_add_cancel, Real.cosh_arcosh hC, sub_self, mul_zero]

/-- For `1 ≤ C(ω)`, the critical points `∂F / ∂m_R(m, t) = 0` are precisely `criticalState` and
`conjugateCriticalState`. -/
theorem deriv_macroscopicDrift_eq_zero_iff {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    {a J kAvg ω : ℝ} (hC : 1 ≤ resilienceConst a J kAvg r₁ r₂ ω)
    (k_s μ H_A0 v m t : ℝ) :
    deriv (fun x ↦ macroscopicDrift a k_s μ r₁ r₂ J kAvg ω H_A0 v x t) m = 0 ↔
      m = criticalState a J kAvg r₁ r₂ ω ∨ m = conjugateCriticalState a J kAvg r₁ r₂ ω := by
  have hpos : 0 < 2 * √(r₁ * r₂) := by positivity
  rw [deriv_macroscopicDrift_state_eq_phase_shifted hr₁ hr₂, mul_eq_zero,
    or_iff_right hpos.ne', sub_eq_zero, eq_comm]
  constructor
  · intro hcosh
    have habs : |m + phaseShift r₁ r₂| = Real.arcosh (resilienceConst a J kAvg r₁ r₂ ω) := by
      rw [← Real.arcosh_cosh_eq_abs, hcosh]
    rcases abs_cases (m + phaseShift r₁ r₂) with ⟨hval, _⟩ | ⟨hval, _⟩
    · left
      rw [criticalState_def]
      linarith
    · right
      rw [conjugateCriticalState_def]
      linarith
  · rintro (rfl | rfl)
    · rw [criticalState_def, sub_add_cancel, Real.cosh_arcosh hC]
    · rw [conjugateCriticalState_def, sub_add_cancel, Real.cosh_neg, Real.cosh_arcosh hC]

/-- Unique upper-branch characterization of `criticalState`: for `1 ≤ C(ω)`, `m_R*(ω)` is the
unique real state satisfying `∂F / ∂m_R = 0` and `∂²F / ∂m_R² ≤ 0`. -/
theorem deriv_eq_zero_and_second_deriv_nonpos_iff {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    {a J kAvg ω : ℝ} (hC : 1 ≤ resilienceConst a J kAvg r₁ r₂ ω)
    (k_s μ H_A0 v m t : ℝ) :
    deriv (fun x ↦ macroscopicDrift a k_s μ r₁ r₂ J kAvg ω H_A0 v x t) m = 0 ∧
      deriv (deriv (fun x ↦ macroscopicDrift a k_s μ r₁ r₂ J kAvg ω H_A0 v x t)) m ≤ 0 ↔
      m = criticalState a J kAvg r₁ r₂ ω := by
  have hpos : 0 < 2 * √(r₁ * r₂) := by positivity
  rw [deriv_macroscopicDrift_eq_zero_iff hr₁ hr₂ hC]
  constructor
  · rintro ⟨rfl | rfl, hsec⟩
    · rfl
    · rw [deriv_deriv_macroscopicDrift_state hr₁ hr₂, conjugateCriticalState_def,
        sub_add_cancel, Real.sinh_neg, Real.sinh_arcosh hC] at hsec
      have hsqrt_zero : √(resilienceConst a J kAvg r₁ r₂ ω ^ 2 - 1) ≤ 0 := by
        nlinarith
      have hsq : √(resilienceConst a J kAvg r₁ r₂ ω ^ 2 - 1) = 0 :=
        le_antisymm hsqrt_zero (Real.sqrt_nonneg _)
      have hC_eq : resilienceConst a J kAvg r₁ r₂ ω = 1 := by
        have hle : resilienceConst a J kAvg r₁ r₂ ω ^ 2 - 1 ≤ 0 :=
          Real.sqrt_eq_zero'.mp hsq
        nlinarith
      simp [criticalState_def, conjugateCriticalState_def, hC_eq, Real.arcosh_zero]
  · rintro rfl
    refine ⟨Or.inl rfl, ?_⟩
    rw [deriv_deriv_macroscopicDrift_state hr₁ hr₂, criticalState_def, sub_add_cancel,
      Real.sinh_arcosh hC]
    have hnn : 0 ≤ √(resilienceConst a J kAvg r₁ r₂ ω ^ 2 - 1) := Real.sqrt_nonneg _
    nlinarith

/-- For `1 < C(ω)`, the second partial derivative at `criticalState` is strictly negative:
`∂²F / ∂m_R²(m_R*, t) = -2 √(r₁ r₂) √(C(ω)² - 1) < 0`. -/
theorem second_deriv_criticalState_neg {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    {a J kAvg ω : ℝ} (hC : 1 < resilienceConst a J kAvg r₁ r₂ ω)
    (k_s μ H_A0 v t : ℝ) :
    deriv (deriv (fun x ↦ macroscopicDrift a k_s μ r₁ r₂ J kAvg ω H_A0 v x t))
      (criticalState a J kAvg r₁ r₂ ω) < 0 := by
  rw [deriv_deriv_macroscopicDrift_state hr₁ hr₂, criticalState_def, sub_add_cancel,
    Real.sinh_arcosh hC.le]
  have hpos1 : 0 < 2 * √(r₁ * r₂) := by positivity
  have hpos2 : 0 < √(resilienceConst a J kAvg r₁ r₂ ω ^ 2 - 1) :=
    Real.sqrt_pos.mpr (by nlinarith)
  nlinarith

end CriticalState

end Papers.arxiv_2607_24304
