module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sylvie Bronsard, Charles S. Peskin, "A
   Model of a Buoyancy-Driven Heat Exchanger, with Implications for Optimal Design",
   arXiv:2605.15409, https://arxiv.org/abs/2605.15409. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2605_15409.Defs
public import Papers.arxiv_2605_15409.Formulation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Appendix: Necessity of Outflow Dissipation and Exact Insulating Solutions

Formalization of Section 7 (Appendix) and the insulating ($\sigma = 0$) boundary-value problem
from `main.tex` (`arXiv:2605.15409`), building on
`Papers.arxiv-2605.15409.Defs` and `Papers.arxiv-2605.15409.Formulation`.

## Main declarations

- **Adiabatic invariants and overdetermination**:
  `adiabaticTotalHead1`, `adiabaticTotalHead2`, `adiabaticTotalHead_const_of_zero_sigma`,
  `adiabaticEntropy_const_of_zero_sigma`, `no_dissipation_overdetermined`,
  `no_dissipation_overdetermined_zeroHeat`, `no_dissipation_overdetermined_of_inflowBC`,
  `zeroHeatSpecificPower_realisticPhysicalParams_pos`, `no_conservative_flow_realistic`,
  `appendixExParams_overdetermination`, `appendixExParams_tempDiff_bounds`.
- **Outflow energy dissipation and exit head balance**:
  `outflowKineticDissipationPower`, `outflowKineticDissipationPower_pos`,
  `outflowDissipationPower`, `outflowTotalHeadExcess1_eq_of_continuousOn`,
  `outflowTotalHeadExcess1_eq_zeroHeat_of_zero_sigma`,
  `outflowTotalHeadExcess2_eq_neg_zeroHeat_of_zero_sigma`,
  `outflowDissipationPower_zero_of_zero_sigma`.
- **Constructive existence for the insulating ($\sigma' = 0$) problem**:
  `exists_zeroSigmaState_of_bc`, `exists_isDimlessSolution_zeroSigma`,
  `exists_isDimlessSolution_realistic_zeroSigma`, `exists_isDimlessSolution_stressTest_zeroSigma`,
  `realisticPhysicalParams_zeroSigma_isAdmissible`, `exists_isPhysicalSolution_realistic_zeroSigma`,
  `exists_isPhysicalSolution_realistic_zeroSigma_dissipative`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2605.15409`, Section 2.1 and
Section 7 Appendix):
- Line 292 and Section 7 (`\eqref{conservedquantity}`): `adiabaticTotalHead1`,
  `adiabaticTotalHead2`, `adiabaticTotalHead_const_of_zero_sigma`,
  `adiabaticEntropy_const_of_zero_sigma`.
- `\eqref{superspecialcase}` and the $H = 10\,\mathrm{m}$ example:
  `no_dissipation_overdetermined`, `no_conservative_flow_realistic`,
  `appendixExParams_overdetermination`, `appendixExParams_tempDiff_bounds`.
- Outflow kinetic energy dissipation under `\eqref{outbc1}`–`\eqref{outbc2}`:
  `outflowKineticDissipationPower`, `outflowTotalHeadExcess1_eq_zeroHeat_of_zero_sigma`,
  `exists_isDimlessSolution_zeroSigma`, and physical lifting to `realisticPhysicalParams`
  with $\sigma = 0$.

## Formalization Notes

None in the Appendix material formalized here.
-/

@[expose] public section

namespace Papers.arxiv_2605_15409

open Set Filter
open scoped Topology

/-! ### 1. Adiabatic Invariants, Overdetermination, and Outflow Dissipation -/

section AppendixDissipation

/-- Helper: a real function with vanishing derivative within `[a, b]` (`a < b`) is constant on
`[a, b]`. -/
private lemma const_on_Icc_of_hasDerivWithinAt_zero_app {a b : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (hf : ∀ x ∈ Icc a b, HasDerivWithinAt f 0 (Icc a b) x) :
    ∀ x y, x ∈ Icc a b → y ∈ Icc a b → f x = f y := by
  have huniq : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hdiff : DifferentiableOn ℝ f (Icc a b) := fun x hx ↦ (hf x hx).differentiableWithinAt
  have hfderiv : ∀ x ∈ Icc a b, fderivWithin ℝ f (Icc a b) x = 0 := by
    intro x hx
    have hfd := (hf x hx).hasFDerivWithinAt
    rw [hfd.fderivWithin (huniq x hx)]
    ext
    simp
  intro x y hx hy
  exact (convex_Icc a b).is_const_of_fderivWithin_eq_zero hdiff hfderiv hx hy

/-- Specific adiabatic total head $\frac{7}{2}\frac{R T_1(z)}{m} + \frac{1}{2} u_1(z)^2 + g z$
in rising tube 1. -/
noncomputable def adiabaticTotalHead1 (P : ExchangerParams) (S : ExchangerState) (z : ℝ) : ℝ :=
  (7 / 2 : ℝ) * (P.R * S.T₁ z / P.m) + (1 / 2 : ℝ) * S.u₁ z ^ 2 + P.g * z

/-- Unfolding formula for `adiabaticTotalHead1`. -/
lemma adiabaticTotalHead1_def (P : ExchangerParams) (S : ExchangerState) (z : ℝ) :
    adiabaticTotalHead1 P S z =
      (7 / 2 : ℝ) * (P.R * S.T₁ z / P.m) + (1 / 2 : ℝ) * S.u₁ z ^ 2 + P.g * z := rfl

/-- Evaluation formula for `adiabaticTotalHead1`. -/
@[simp, grind =]
lemma adiabaticTotalHead1_apply (P : ExchangerParams) (S : ExchangerState) (z : ℝ) :
    adiabaticTotalHead1 P S z =
      (7 / 2 : ℝ) * (P.R * S.T₁ z / P.m) + (1 / 2 : ℝ) * S.u₁ z ^ 2 + P.g * z := rfl

/-- Specific adiabatic total head $\frac{7}{2}\frac{R T_2(z)}{m} + \frac{1}{2} u_2(z)^2 + g z$
in descending tube 2. -/
noncomputable def adiabaticTotalHead2 (P : ExchangerParams) (S : ExchangerState) (z : ℝ) : ℝ :=
  (7 / 2 : ℝ) * (P.R * S.T₂ z / P.m) + (1 / 2 : ℝ) * S.u₂ z ^ 2 + P.g * z

/-- Unfolding formula for `adiabaticTotalHead2`. -/
lemma adiabaticTotalHead2_def (P : ExchangerParams) (S : ExchangerState) (z : ℝ) :
    adiabaticTotalHead2 P S z =
      (7 / 2 : ℝ) * (P.R * S.T₂ z / P.m) + (1 / 2 : ℝ) * S.u₂ z ^ 2 + P.g * z := rfl

/-- Evaluation formula for `adiabaticTotalHead2`. -/
@[simp, grind =]
lemma adiabaticTotalHead2_apply (P : ExchangerParams) (S : ExchangerState) (z : ℝ) :
    adiabaticTotalHead2 P S z =
      (7 / 2 : ℝ) * (P.R * S.T₂ z / P.m) + (1 / 2 : ℝ) * S.u₂ z ^ 2 + P.g * z := rfl

/-- Outflow kinetic dissipation power
$A \Phi \left(\frac{1}{2} u_1(H)^2 + \frac{1}{2} u_2(0)^2\right)$ lost when the exiting jets collide
with stagnant reservoir air. -/
noncomputable def outflowKineticDissipationPower (P : ExchangerParams) (S : ExchangerState) : ℝ :=
  P.A * S.Φ * ((1 / 2 : ℝ) * S.u₁ P.H ^ 2 + (1 / 2 : ℝ) * S.u₂ 0 ^ 2)

/-- Unfolding formula for `outflowKineticDissipationPower`. -/
lemma outflowKineticDissipationPower_def (P : ExchangerParams) (S : ExchangerState) :
    outflowKineticDissipationPower P S =
      P.A * S.Φ * ((1 / 2 : ℝ) * S.u₁ P.H ^ 2 + (1 / 2 : ℝ) * S.u₂ 0 ^ 2) := rfl

/-- Evaluation formula for `outflowKineticDissipationPower`. -/
@[simp, grind =]
lemma outflowKineticDissipationPower_apply (P : ExchangerParams) (S : ExchangerState) :
    outflowKineticDissipationPower P S =
      P.A * S.Φ * ((1 / 2 : ℝ) * S.u₁ P.H ^ 2 + (1 / 2 : ℝ) * S.u₂ 0 ^ 2) := rfl

/-- Signed net exit total-head power excess comparing the tube 1 and tube 2 exit total heads
against the downstream reservoir stagnation total heads. -/
noncomputable def outflowDissipationPower (P : ExchangerParams) (S : ExchangerState) : ℝ :=
  P.A * S.Φ *
    ((adiabaticTotalHead1 P S P.H - ((7 / 2 : ℝ) * (P.R * P.TExt / P.m) + P.g * P.H)) +
      (adiabaticTotalHead2 P S 0 - (7 / 2 : ℝ) * (P.R * P.TInt / P.m)))

/-- Unfolding formula for `outflowDissipationPower`. -/
lemma outflowDissipationPower_def (P : ExchangerParams) (S : ExchangerState) :
    outflowDissipationPower P S =
      P.A * S.Φ *
        ((adiabaticTotalHead1 P S P.H - ((7 / 2 : ℝ) * (P.R * P.TExt / P.m) + P.g * P.H)) +
          (adiabaticTotalHead2 P S 0 - (7 / 2 : ℝ) * (P.R * P.TInt / P.m))) := rfl

/-- Evaluation formula for `outflowDissipationPower`. -/
@[simp, grind =]
lemma outflowDissipationPower_apply (P : ExchangerParams) (S : ExchangerState) :
    outflowDissipationPower P S =
      P.A * S.Φ *
        ((adiabaticTotalHead1 P S P.H - ((7 / 2 : ℝ) * (P.R * P.TExt / P.m) + P.g * P.H)) +
          (adiabaticTotalHead2 P S 0 - (7 / 2 : ℝ) * (P.R * P.TInt / P.m))) := rfl

/-- Helper: constancy of adiabatic total head along one tube when $\sigma = 0$. -/
private lemma adiabaticTotalHead_const_aux {R m g H Φs Φmag : ℝ} {T ρ u : ℝ → ℝ}
    (hH : 0 < H) (hρ : ∀ x ∈ Icc 0 H, 0 < ρ x)
    (hflux : ∀ x ∈ Icc 0 H, ρ x * u x = Φs)
    (hen : ∀ z ∈ Icc 0 H,
      HasDerivWithinAt (fun x ↦ idealGasEnthalpy R m (T x) + (1 / 2 : ℝ) * (Φmag / ρ x) ^ 2)
        (-g) (Icc 0 H) z)
    (hsq : Φmag ^ 2 = Φs ^ 2)
    {z₁ z₂ : ℝ} (hz₁ : z₁ ∈ Icc 0 H) (hz₂ : z₂ ∈ Icc 0 H) :
    (7 / 2 : ℝ) * (R * T z₁ / m) + (1 / 2 : ℝ) * u z₁ ^ 2 + g * z₁ =
      (7 / 2 : ℝ) * (R * T z₂ / m) + (1 / 2 : ℝ) * u z₂ ^ 2 + g * z₂ := by
  let head : ℝ → ℝ := fun x ↦ (7 / 2 : ℝ) * (R * T x / m) + (1 / 2 : ℝ) * u x ^ 2 + g * x
  refine const_on_Icc_of_hasDerivWithinAt_zero_app hH (f := head) (fun z hz ↦ ?_) z₁ z₂ hz₁ hz₂
  have hg_lin : HasDerivWithinAt (fun x ↦ g * x) g (Icc 0 H) z := by
    simpa using (hasDerivWithinAt_id z (Icc 0 H)).const_mul g
  have hsum := (hen z hz).fun_add hg_lin
  have hzero : -g + g = 0 := neg_add_cancel g
  rw [hzero] at hsum
  refine hsum.congr (fun x hx ↦ ?_) ?_
  · have hrx : ρ x ≠ 0 := (hρ x hx).ne'
    have hux : u x = Φs / ρ x := by rw [← hflux x hx, mul_div_cancel_left₀ _ hrx]
    dsimp [head]
    rw [hux, div_pow, div_pow, hsq]
  · have hrz : ρ z ≠ 0 := (hρ z hz).ne'
    have huz : u z = Φs / ρ z := by rw [← hflux z hz, mul_div_cancel_left₀ _ hrz]
    dsimp [head]
    rw [huz, div_pow, div_pow, hsq]

/-- When partition heat conductivity vanishes ($\sigma = 0$), both adiabatic total heads
`adiabaticTotalHead1` and `adiabaticTotalHead2` are constant across $[0, H]$. -/
theorem adiabaticTotalHead_const_of_zero_sigma {P : ExchangerParams} {S : ExchangerState}
    (hP : P.IsAdmissible) (hS : S.IsRegular P) (hσ : P.σ = 0)
    (hred : IsReducedFluxSolution P S)
    {z₁ z₂ : ℝ} (hz₁ : z₁ ∈ Icc 0 P.H) (hz₂ : z₂ ∈ Icc 0 P.H) :
    adiabaticTotalHead1 P S z₁ = adiabaticTotalHead1 P S z₂ ∧
      adiabaticTotalHead2 P S z₁ = adiabaticTotalHead2 P S z₂ := by
  obtain ⟨_, _, _, hH, _⟩ := (ExchangerParams.isAdmissible_iff).mp hP
  obtain ⟨_, _, hreg⟩ := (ExchangerState.isRegular_iff).mp hS
  rw [isReducedFluxSolution_def] at hred
  have hρ1 : ∀ x ∈ Icc 0 P.H, 0 < S.ρ₁ x := fun x hx ↦ (hreg x hx).2.2.1
  have hρ2 : ∀ x ∈ Icc 0 P.H, 0 < S.ρ₂ x := fun x hx ↦ (hreg x hx).2.2.2.1
  have hf1 : ∀ x ∈ Icc 0 P.H, S.ρ₁ x * S.u₁ x = S.Φ := fun x hx ↦ (hred x hx).2.2.1
  have hf2 : ∀ x ∈ Icc 0 P.H, S.ρ₂ x * S.u₂ x = -S.Φ := fun x hx ↦ (hred x hx).2.2.2.1
  have he1 : ∀ z ∈ Icc 0 P.H,
      HasDerivWithinAt
        (fun x ↦ idealGasEnthalpy P.R P.m (S.T₁ x) + (1 / 2 : ℝ) * (S.Φ / S.ρ₁ x) ^ 2)
        (-P.g) (Icc 0 P.H) z := fun z hz ↦ by
    have h := (hred z hz).2.2.2.2.2.2.1
    simpa [hσ] using h
  have he2 : ∀ z ∈ Icc 0 P.H,
      HasDerivWithinAt
        (fun x ↦ idealGasEnthalpy P.R P.m (S.T₂ x) + (1 / 2 : ℝ) * (S.Φ / S.ρ₂ x) ^ 2)
        (-P.g) (Icc 0 P.H) z := fun z hz ↦ by
    have h := (hred z hz).2.2.2.2.2.2.2
    simpa [hσ] using h
  refine ⟨?_, ?_⟩
  · simpa [adiabaticTotalHead1_apply] using
      adiabaticTotalHead_const_aux hH hρ1 hf1 he1 rfl hz₁ hz₂
  · simpa [adiabaticTotalHead2_apply] using
      adiabaticTotalHead_const_aux hH hρ2 hf2 he2 (by ring) hz₁ hz₂

/-- Helper: when $\sigma = 0$, the adiabatic entropy invariant $p / \rho^\gamma$ has vanishing
derivative within $[0, H]$ along a tube. -/
private lemma adiabaticEntropy_hasDerivWithinAt_zero {R m g H Φ : ℝ} {p T ρ : ℝ → ℝ}
    (hH : 0 < H) (hρ : ∀ x ∈ Icc 0 H, 0 < ρ x)
    (hp_eos : ∀ x ∈ Icc 0 H, p x = idealGasPressure R m (ρ x) (T x))
    (hmom : ∀ z ∈ Icc 0 H, HasDerivWithinAt (fun x ↦ p x + Φ ^ 2 / ρ x) (-ρ z * g) (Icc 0 H) z)
    (hen : ∀ z ∈ Icc 0 H,
      HasDerivWithinAt (fun x ↦ idealGasEnthalpy R m (T x) + (1 / 2 : ℝ) * (Φ / ρ x) ^ 2)
        (-g) (Icc 0 H) z)
    (hρ_diff : DifferentiableOn ℝ ρ (Icc 0 H)) :
    ∀ z ∈ Icc 0 H, HasDerivWithinAt (fun x ↦ p x / ρ x ^ diatomicGamma) 0 (Icc 0 H) z := by
  intro z hz
  have hrz_pos : 0 < ρ z := hρ z hz
  have hrz_ne : ρ z ≠ 0 := hrz_pos.ne'
  have hdρ : HasDerivWithinAt ρ (derivWithin ρ (Icc 0 H) z) (Icc 0 H) z :=
    (hρ_diff z hz).hasDerivWithinAt
  set dρ : ℝ := derivWithin ρ (Icc 0 H) z
  have hinv_ρ : HasDerivWithinAt (fun x ↦ Φ ^ 2 / ρ x)
      (Φ ^ 2 * (-dρ / ρ z ^ 2)) (Icc 0 H) z := by
    simpa [div_eq_mul_inv] using (hdρ.inv hrz_ne).const_mul (Φ ^ 2)
  have hp_deriv : HasDerivWithinAt p (-ρ z * g - Φ ^ 2 * (-dρ / ρ z ^ 2)) (Icc 0 H) z := by
    simpa using (hmom z hz).fun_sub hinv_ρ
  set dp : ℝ := -ρ z * g - Φ ^ 2 * (-dρ / ρ z ^ 2)
  have hinv_sq : HasDerivWithinAt (fun x ↦ (1 / 2 : ℝ) * (Φ / ρ x) ^ 2)
      ((1 / 2 : ℝ) * Φ ^ 2 * (-(2 * ρ z * dρ) / (ρ z ^ 2) ^ 2)) (Icc 0 H) z := by
    have hsq := ((hdρ.fun_mul hdρ).inv (mul_ne_zero hrz_ne hrz_ne)).const_mul ((1 / 2 : ℝ) * Φ ^ 2)
    have hcon := hsq.congr (f₁ := fun x ↦ (1 / 2 : ℝ) * (Φ / ρ x) ^ 2)
      (fun x _ ↦ by dsimp; ring) (by dsimp; ring)
    simpa [show dρ * ρ z + ρ z * dρ = 2 * ρ z * dρ by ring,
      show ρ z * ρ z = ρ z ^ 2 by ring] using hcon
  have hen_pr : HasDerivWithinAt (fun x ↦ (7 / 2 : ℝ) * (p x / ρ x) + (1 / 2 : ℝ) * (Φ / ρ x) ^ 2)
      (-g) (Icc 0 H) z := by
    refine (hen z hz).congr (fun x hx ↦ ?_) ?_
    · rw [hp_eos x hx, idealGasPressure_apply, idealGasEnthalpy_apply]
      field_simp [(hρ x hx).ne']
    · rw [hp_eos z hz, idealGasPressure_apply, idealGasEnthalpy_apply]
      field_simp [hrz_ne]
  have hpr72 : HasDerivWithinAt (fun x ↦ (7 / 2 : ℝ) * (p x / ρ x))
      (-g - (1 / 2 : ℝ) * Φ ^ 2 * (-(2 * ρ z * dρ) / (ρ z ^ 2) ^ 2)) (Icc 0 H) z := by
    simpa using hen_pr.fun_sub hinv_sq
  have hpr1 : HasDerivWithinAt (fun x ↦ p x / ρ x)
      ((2 / 7 : ℝ) * (-g - (1 / 2 : ℝ) * Φ ^ 2 * (-(2 * ρ z * dρ) / (ρ z ^ 2) ^ 2)))
      (Icc 0 H) z := by
    simpa [← mul_assoc] using hpr72.const_mul (2 / 7 : ℝ)
  have hpr2 : HasDerivWithinAt (fun x ↦ p x / ρ x)
      ((dp * ρ z - p z * dρ) / ρ z ^ 2) (Icc 0 H) z :=
    hp_deriv.div hdρ hrz_ne
  have huniq := (uniqueDiffOn_Icc hH z hz).eq_deriv _ hpr1 hpr2
  have hrel : dp * ρ z = (7 / 5 : ℝ) * p z * dρ := by
    have hdp : dp = -ρ z * g + Φ ^ 2 * dρ / ρ z ^ 2 := by dsimp [dp]; ring
    rw [hdp] at huniq ⊢
    field_simp [hrz_ne] at huniq ⊢
    linarith
  have hpow : HasDerivWithinAt (fun x ↦ ρ x ^ diatomicGamma)
      (dρ * diatomicGamma * ρ z ^ (diatomicGamma - 1)) (Icc 0 H) z :=
    hdρ.rpow_const (Or.inl hrz_ne)
  have hquot := hp_deriv.div hpow (Real.rpow_pos_of_pos hrz_pos diatomicGamma).ne'
  have hzero : (dp * ρ z ^ diatomicGamma - p z * (dρ * diatomicGamma * ρ z ^ (diatomicGamma - 1))) /
      (ρ z ^ diatomicGamma) ^ 2 = 0 := by
    have hsplit : ρ z ^ diatomicGamma = ρ z ^ (diatomicGamma - 1) * ρ z := by
      rw [← Real.rpow_add_one hrz_ne]
      congr 1; rw [diatomicGamma_eq]; ring
    rw [hsplit, diatomicGamma_eq]
    have hnum : dp * (ρ z ^ ((7 / 5 : ℝ) - 1) * ρ z) -
        p z * (dρ * (7 / 5 : ℝ) * ρ z ^ ((7 / 5 : ℝ) - 1)) =
        ρ z ^ ((7 / 5 : ℝ) - 1) * (dp * ρ z - (7 / 5 : ℝ) * p z * dρ) := by ring
    rw [hnum, hrel, sub_self, mul_zero, zero_div]
  rwa [hzero] at hquot

/-- When $\sigma = 0$ and the densities are differentiable on $[0, H]$, the adiabatic entropy
ratios $p_1 / \rho_1^\gamma$ and $p_2 / \rho_2^\gamma$ ($\gamma = 7/5$) are constant across
$[0, H]$. -/
theorem adiabaticEntropy_const_of_zero_sigma {P : ExchangerParams} {S : ExchangerState}
    (hP : P.IsAdmissible) (hS : S.IsRegular P) (hσ : P.σ = 0)
    (hred : IsReducedFluxSolution P S)
    (hρ₁ : DifferentiableOn ℝ S.ρ₁ (Icc 0 P.H))
    (hρ₂ : DifferentiableOn ℝ S.ρ₂ (Icc 0 P.H))
    {z₁ z₂ : ℝ} (hz₁ : z₁ ∈ Icc 0 P.H) (hz₂ : z₂ ∈ Icc 0 P.H) :
    S.p₁ z₁ / S.ρ₁ z₁ ^ diatomicGamma = S.p₁ z₂ / S.ρ₁ z₂ ^ diatomicGamma ∧
      S.p₂ z₁ / S.ρ₂ z₁ ^ diatomicGamma = S.p₂ z₂ / S.ρ₂ z₂ ^ diatomicGamma := by
  obtain ⟨_, _, _, hH, _⟩ := (ExchangerParams.isAdmissible_iff).mp hP
  obtain ⟨_, _, hreg⟩ := (ExchangerState.isRegular_iff).mp hS
  rw [isReducedFluxSolution_def] at hred
  refine ⟨?_, ?_⟩
  · refine const_on_Icc_of_hasDerivWithinAt_zero_app hH
      (adiabaticEntropy_hasDerivWithinAt_zero hH (fun x hx ↦ (hreg x hx).2.2.1)
        (fun x hx ↦ (hred x hx).1) (fun x hx ↦ (hred x hx).2.2.2.2.1)
        (fun x hx ↦ by simpa [hσ] using (hred x hx).2.2.2.2.2.2.1) hρ₁)
      z₁ z₂ hz₁ hz₂
  · refine const_on_Icc_of_hasDerivWithinAt_zero_app hH
      (adiabaticEntropy_hasDerivWithinAt_zero hH (fun x hx ↦ (hreg x hx).2.2.2.1)
        (fun x hx ↦ (hred x hx).2.1) (fun x hx ↦ (hred x hx).2.2.2.2.2.1)
        (fun x hx ↦ by simpa [hσ] using (hred x hx).2.2.2.2.2.2.2) hρ₂)
      z₁ z₂ hz₁ hz₂

/-- Appendix overdetermination theorem: if $\sigma = 0$ and total energy head were conserved all
the way from the interior reservoir ($z = 0$) to the stagnant exterior reservoir ($z = H$), then
necessarily $\frac{7}{2}\frac{R}{m}(T_{\mathrm{ext}} - T_{\mathrm{int}}) + g H = 0$. -/
theorem no_dissipation_overdetermined {P : ExchangerParams} {S : ExchangerState}
    (hP : P.IsAdmissible) (hS : S.IsRegular P) (hσ : P.σ = 0)
    (hred : IsReducedFluxSolution P S)
    (hhead0 : adiabaticTotalHead1 P S 0 = (7 / 2 : ℝ) * (P.R * P.TInt / P.m))
    (hheadH : adiabaticTotalHead1 P S P.H = (7 / 2 : ℝ) * (P.R * P.TExt / P.m) + P.g * P.H) :
    (7 / 2 : ℝ) * (P.R / P.m) * (P.TExt - P.TInt) + P.g * P.H = 0 := by
  have hH : 0 < P.H := hP.2.2.2.1
  have hconst := (adiabaticTotalHead_const_of_zero_sigma hP hS hσ hred
    ⟨le_rfl, hH.le⟩ ⟨hH.le, le_rfl⟩).1
  rw [hhead0, hheadH] at hconst
  have hm : P.m ≠ 0 := hP.2.1.ne'
  field_simp [hm] at hconst ⊢
  linarith

/-- Zero-heat specific power formulation of `no_dissipation_overdetermined`. -/
theorem no_dissipation_overdetermined_zeroHeat {P : ExchangerParams} {S : ExchangerState}
    (hP : P.IsAdmissible) (hS : S.IsRegular P) (hσ : P.σ = 0)
    (hred : IsReducedFluxSolution P S)
    (hhead0 : adiabaticTotalHead1 P S 0 = (7 / 2 : ℝ) * (P.R * P.TInt / P.m))
    (hheadH : adiabaticTotalHead1 P S P.H = (7 / 2 : ℝ) * (P.R * P.TExt / P.m) + P.g * P.H) :
    zeroHeatSpecificPower P = 0 := by
  have h := no_dissipation_overdetermined hP hS hσ hred hhead0 hheadH
  rw [zeroHeatSpecificPower_apply]
  linarith

/-- Corollary of `no_dissipation_overdetermined` deriving the inlet total head directly from
`HasInflowBernoulliBC`. -/
theorem no_dissipation_overdetermined_of_inflowBC {P : ExchangerParams} {S : ExchangerState}
    (hP : P.IsAdmissible) (hS : S.IsRegular P) (hσ : P.σ = 0)
    (hred : IsReducedFluxSolution P S) (hbc : HasInflowBernoulliBC P S)
    (hheadH : adiabaticTotalHead1 P S P.H = (7 / 2 : ℝ) * (P.R * P.TExt / P.m) + P.g * P.H) :
    (7 / 2 : ℝ) * (P.R / P.m) * (P.TExt - P.TInt) + P.g * P.H = 0 ∧
      zeroHeatSpecificPower P = 0 := by
  have hhead0 : adiabaticTotalHead1 P S 0 = (7 / 2 : ℝ) * (P.R * P.TInt / P.m) := by
    rw [adiabaticTotalHead1_apply, mul_zero, add_zero]
    have h1 := hbc.1
    simp only [idealGasEnthalpy_apply] at h1
    linarith
  exact ⟨no_dissipation_overdetermined hP hS hσ hred hhead0 hheadH,
    no_dissipation_overdetermined_zeroHeat hP hS hσ hred hhead0 hheadH⟩

/-- The realistic dry-air parameter set has strictly positive zero-heat specific power cost. -/
theorem zeroHeatSpecificPower_realisticPhysicalParams_pos :
    0 < zeroHeatSpecificPower realisticPhysicalParams := by
  rw [zeroHeatSpecificPower_apply]
  have hR : realisticPhysicalParams.R = 8.314462618 := rfl
  have hm : realisticPhysicalParams.m = 0.0289647 := rfl
  have hg : realisticPhysicalParams.g = 9.80665 := rfl
  have hH : realisticPhysicalParams.H = 1 := rfl
  have hTInt : realisticPhysicalParams.TInt = 293.15 := rfl
  have hTExt : realisticPhysicalParams.TExt = 273.15 := rfl
  rw [hR, hm, hg, hH, hTInt, hTExt]
  norm_num

/-- Non-conservative steady flow connecting both stagnant reservoirs cannot exist for realistic
dry air with $\sigma = 0$. -/
theorem no_conservative_flow_realistic (S : ExchangerState) :
    let P : ExchangerParams := { realisticPhysicalParams with σ := 0 }
    ¬ (S.IsRegular P ∧ IsReducedFluxSolution P S ∧
      adiabaticTotalHead1 P S 0 = (7 / 2 : ℝ) * (P.R * P.TInt / P.m) ∧
      adiabaticTotalHead1 P S P.H = (7 / 2 : ℝ) * (P.R * P.TExt / P.m) + P.g * P.H) := by
  intro P ⟨hS, hred, hhead0, hheadH⟩
  have hP : P.IsAdmissible := by
    have hadm := realisticPhysicalParams_isAdmissible
    rw [ExchangerParams.isAdmissible_iff] at hadm ⊢
    rcases hadm with ⟨h1, h2, h3, h4, h5, h6, _, h8, h9, h10, h11, h12, h13⟩
    exact ⟨h1, h2, h3, h4, h5, h6, le_rfl, h8, h9, h10, h11, h12, h13⟩
  have hz := no_dissipation_overdetermined_zeroHeat hP hS rfl hred hhead0 hheadH
  have hpos : 0 < zeroHeatSpecificPower P := by
    simpa [zeroHeatSpecificPower_apply, P] using zeroHeatSpecificPower_realisticPhysicalParams_pos
  linarith

/-- The Appendix equilibrium benchmark `appendixExParams` satisfies the overdetermination
relation $\frac{7}{2}\frac{R}{m}(T_{\mathrm{ext}} - T_{\mathrm{int}}) + g H = 0$. -/
theorem appendixExParams_overdetermination :
    zeroHeatSpecificPower appendixExParams = 0 ∧
      (7 / 2 : ℝ) * (appendixExParams.R / appendixExParams.m) *
        (appendixExParams.TExt - appendixExParams.TInt) +
        appendixExParams.g * appendixExParams.H = 0 := by
  rw [zeroHeatSpecificPower_apply]
  have hR : appendixExParams.R = 8.314462618 := rfl
  have hm : appendixExParams.m = 0.0289647 := rfl
  have hg : appendixExParams.g = 9.80665 := rfl
  have hH : appendixExParams.H = 10 := rfl
  have hTInt : appendixExParams.TInt =
      273.15 + (2 / 7 : ℝ) * (9.80665 * 10) / (8.314462618 / 0.0289647) := rfl
  have hTExt : appendixExParams.TExt = 273.15 := rfl
  rw [hR, hm, hg, hH, hTInt, hTExt]
  constructor <;> norm_num

/-- Numerical temperature-difference bounds for `appendixExParams` ($H = 10\,\mathrm{m}$):
$0.097 < T_{\mathrm{int}} - T_{\mathrm{ext}} < 0.098$. -/
theorem appendixExParams_tempDiff_bounds :
    0.097 < appendixExParams.TInt - appendixExParams.TExt ∧
      appendixExParams.TInt - appendixExParams.TExt < 0.098 := by
  have hTInt : appendixExParams.TInt =
      273.15 + (2 / 7 : ℝ) * (9.80665 * 10) / (8.314462618 / 0.0289647) := rfl
  have hTExt : appendixExParams.TExt = 273.15 := rfl
  rw [hTInt, hTExt]
  constructor <;> norm_num

/-- Every regular exchanger state dissipates strictly positive kinetic energy at the two tube
outflows. -/
theorem outflowKineticDissipationPower_pos {P : ExchangerParams} {S : ExchangerState}
    (hP : P.IsAdmissible) (hS : S.IsRegular P) :
    0 < outflowKineticDissipationPower P S := by
  obtain ⟨_, _, _, hH, _, hA, _⟩ := (ExchangerParams.isAdmissible_iff).mp hP
  obtain ⟨hΦ, _, hreg⟩ := (ExchangerState.isRegular_iff).mp hS
  have hu1 : 0 < S.u₁ P.H := (hreg P.H ⟨hH.le, le_rfl⟩).2.2.2.2.2.2.1
  have hu2 : S.u₂ 0 < 0 := (hreg 0 ⟨le_rfl, hH.le⟩).2.2.2.2.2.2.2
  rw [outflowKineticDissipationPower_apply]
  have hsq1 : 0 < S.u₁ P.H ^ 2 := sq_pos_of_pos hu1
  have hsq2 : 0 < S.u₂ 0 ^ 2 := sq_pos_of_neg hu2
  positivity

/-- General exit total-head excess identity for tube 1:
$H_1(H) - \left(\frac{7}{2}\frac{R T_{\mathrm{ext}}}{m} + g H\right) =
\left(\frac{7}{2}\frac{R}{m}(T_{\mathrm{int}} - T_{\mathrm{ext}}) - g H\right) - \frac{Q}{\Phi}$. -/
theorem outflowTotalHeadExcess1_eq_of_continuousOn {P : ExchangerParams} {S : ExchangerState}
    (hP : P.IsAdmissible) (hS : S.IsRegular P)
    (hred : IsReducedFluxSolution P S) (hbc : HasInflowBernoulliBC P S)
    (hT₁ : ContinuousOn S.T₁ (Icc 0 P.H)) (hT₂ : ContinuousOn S.T₂ (Icc 0 P.H)) :
    adiabaticTotalHead1 P S P.H - ((7 / 2 : ℝ) * (P.R * P.TExt / P.m) + P.g * P.H) =
      zeroHeatSpecificPower P - heatExchangeRate P S / S.Φ := by
  have hH : 0 < P.H := hP.2.2.2.1
  have hH_mem : P.H ∈ Icc 0 P.H := ⟨hH.le, le_rfl⟩
  have hfull := (isFullConservationSolution_iff_isReducedFluxSolution hP hS).mpr hred
  have hpwr := powerAt_eq_formula_of_continuousOn hP hS hred hbc hT₁ hT₂ hH_mem
  have henth := powerAt_eq_enthalpy (hfull P.H hH_mem).1 (hfull P.H hH_mem).2.1
    (hfull P.H hH_mem).2.2.1 (hfull P.H hH_mem).2.2.2.1
  have hAF : P.A * S.Φ ≠ 0 := mul_ne_zero hP.2.2.2.2.2.1.ne' hS.1.ne'
  rw [hpwr] at henth
  have hspec := mul_left_cancel₀ hAF henth
  have hbc2 : (7 / 2 : ℝ) * (P.R * S.T₂ P.H / P.m) + (1 / 2 : ℝ) * S.u₂ P.H ^ 2 =
      (7 / 2 : ℝ) * (P.R * P.TExt / P.m) := by
    have h2 := hbc.2.1
    simp only [idealGasEnthalpy_apply] at h2
    linarith
  rw [adiabaticTotalHead1_apply, zeroHeatSpecificPower_apply]
  have hm : P.m ≠ 0 := hP.2.1.ne'
  field_simp [hm] at hspec hbc2 ⊢
  linarith

/-- In the insulating regime ($\sigma = 0$), the tube 1 exit total head excess over the stagnant
exterior reservoir equals `zeroHeatSpecificPower P`, while tube 2's exit total head excess over the
stagnant interior reservoir equals `-zeroHeatSpecificPower P`. -/
theorem outflowTotalHeadExcess1_eq_zeroHeat_of_zero_sigma {P : ExchangerParams}
    {S : ExchangerState} (hP : P.IsAdmissible) (hS : S.IsRegular P) (hσ : P.σ = 0)
    (hred : IsReducedFluxSolution P S) (hbc : HasInflowBernoulliBC P S) :
    adiabaticTotalHead1 P S P.H - ((7 / 2 : ℝ) * (P.R * P.TExt / P.m) + P.g * P.H) =
      zeroHeatSpecificPower P := by
  have hH : 0 < P.H := hP.2.2.2.1
  have hconst := (adiabaticTotalHead_const_of_zero_sigma hP hS hσ hred
    ⟨hH.le, le_rfl⟩ ⟨le_rfl, hH.le⟩).1
  have hhead0 : adiabaticTotalHead1 P S 0 = (7 / 2 : ℝ) * (P.R * P.TInt / P.m) := by
    rw [adiabaticTotalHead1_apply, mul_zero, add_zero]
    have h1 := hbc.1
    simp only [idealGasEnthalpy_apply] at h1
    linarith
  rw [hconst, hhead0, zeroHeatSpecificPower_apply]
  ring

/-- Tube 2 counterpart of `outflowTotalHeadExcess1_eq_zeroHeat_of_zero_sigma` when $\sigma = 0$. -/
theorem outflowTotalHeadExcess2_eq_neg_zeroHeat_of_zero_sigma {P : ExchangerParams}
    {S : ExchangerState} (hP : P.IsAdmissible) (hS : S.IsRegular P) (hσ : P.σ = 0)
    (hred : IsReducedFluxSolution P S) (hbc : HasInflowBernoulliBC P S) :
    adiabaticTotalHead2 P S 0 - (7 / 2 : ℝ) * (P.R * P.TInt / P.m) =
      -zeroHeatSpecificPower P := by
  have hH : 0 < P.H := hP.2.2.2.1
  have hconst := (adiabaticTotalHead_const_of_zero_sigma hP hS hσ hred
    ⟨le_rfl, hH.le⟩ ⟨hH.le, le_rfl⟩).2
  have hheadH : adiabaticTotalHead2 P S P.H = (7 / 2 : ℝ) * (P.R * P.TExt / P.m) + P.g * P.H := by
    rw [adiabaticTotalHead2_apply]
    have h2 := hbc.2.1
    simp only [idealGasEnthalpy_apply] at h2
    linarith
  rw [hconst, hheadH, zeroHeatSpecificPower_apply]
  ring

/-- When $\sigma = 0$, the signed sum `outflowDissipationPower P S` cancels to zero because tube 1
discharges warmer air into the cold exterior while tube 2 discharges cooler air into the warm
interior, whereas `outflowKineticDissipationPower P S` captures the strictly positive kinetic
energy dissipated at each tube exit. -/
theorem outflowDissipationPower_zero_of_zero_sigma {P : ExchangerParams} {S : ExchangerState}
    (hP : P.IsAdmissible) (hS : S.IsRegular P) (hσ : P.σ = 0)
    (hred : IsReducedFluxSolution P S) (hbc : HasInflowBernoulliBC P S) :
    outflowDissipationPower P S = 0 := by
  rw [outflowDissipationPower_apply,
    outflowTotalHeadExcess1_eq_zeroHeat_of_zero_sigma hP hS hσ hred hbc,
    outflowTotalHeadExcess2_eq_neg_zeroHeat_of_zero_sigma hP hS hσ hred hbc]
  ring

end AppendixDissipation

/-! ### 2. Exact Constructive Insulating ($\sigma' = 0$) Solution -/

section InsulatingExactSolution

/-- Algebraic squared-flux formula $\Phi^2(p_{\mathrm{int}})$ obtained from the tube 2 adiabatic
relation $C_2 = 1$ and $E_2(0) = \frac{7}{2} + g'$. -/
private noncomputable def phiSqFn (g' p : ℝ) : ℝ :=
  p ^ (10 / 7 : ℝ) * (7 + 2 * g' - 7 * p ^ (2 / 7 : ℝ))

/-- Algebraic boundary-condition mismatch for $p_{\mathrm{int}}$ in the insulating ($\sigma' = 0$)
problem. -/
private noncomputable def bcMismatch (TInt' g' p : ℝ) : ℝ :=
  (7 / 2 : ℝ) * TInt' * p ^ (-(2 / 7 : ℝ)) +
    (1 / 2 : ℝ) * phiSqFn g' p * p ^ (-(4 / 7 : ℝ)) * TInt' ^ 2 -
    ((7 / 2 : ℝ) * TInt' - g')

/-- Helper: solution to the 2x2 insulating algebraic boundary system for $(p_{\mathrm{int}}, \Phi)$
and sharp subsonic bounds on $\Phi^2$. -/
private lemma solve_zeroSigma_bc {TInt' g' : ℝ} (hT : 1 < TInt') (hg : 0 < g')
    (hpow : g' < (7 / 2 : ℝ) * (TInt' - 1))
    (hsub : (10 / 7 : ℝ) * g' * (1 + (2 / 7 : ℝ) * g') ^ 5 * TInt' < 1) :
    ∃ pInt Φ : ℝ,
      1 < pInt ∧ pInt < (1 + (2 / 7 : ℝ) * g') ^ (7 / 2 : ℝ) ∧ 0 < Φ ∧
      Φ ^ 2 = phiSqFn g' pInt ∧
      bcMismatch TInt' g' pInt = 0 ∧
      Φ ^ 2 < 2 * g' * (1 + (2 / 7 : ℝ) * g') ^ 5 ∧
      Φ ^ 2 < (7 / 5 : ℝ) * (4 / 27 : ℝ) := by
  let hi : ℝ := (1 + (2 / 7 : ℝ) * g') ^ (7 / 2 : ℝ)
  have hbase_gt : 1 < 1 + (2 / 7 : ℝ) * g' := by linarith
  have hbase_pos : 0 < 1 + (2 / 7 : ℝ) * g' := by positivity
  have hhi_gt : 1 < hi := Real.one_lt_rpow hbase_gt (by norm_num)
  have hcont_phi : ContinuousOn (phiSqFn g') (Icc 1 hi) := by
    refine ContinuousOn.mul ?_ ?_
    · exact ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (by linarith [hx.1])
    · refine continuousOn_const.sub (continuousOn_const.mul ?_)
      exact ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (by linarith [hx.1])
  have hcont_bc : ContinuousOn (bcMismatch TInt' g') (Icc 1 hi) := by
    refine ContinuousOn.sub ?_ continuousOn_const
    refine ContinuousOn.add ?_ ?_
    · refine continuousOn_const.mul ?_
      exact ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (by linarith [hx.1])
    · refine ((continuousOn_const.mul hcont_phi).mul ?_).mul continuousOn_const
      exact ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (by linarith [hx.1])
  have hbc1 : bcMismatch TInt' g' 1 = g' * (TInt' ^ 2 + 1) := by
    simp only [bcMismatch, phiSqFn, Real.one_rpow]
    ring
  have hbc1_pos : 0 < bcMismatch TInt' g' 1 := by
    rw [hbc1]
    positivity
  have hhi_27 : hi ^ (2 / 7 : ℝ) = 1 + (2 / 7 : ℝ) * g' := by
    dsimp [hi]
    rw [← Real.rpow_mul hbase_pos.le]
    norm_num
  have hphi_hi : phiSqFn g' hi = 0 := by
    simp only [phiSqFn, hhi_27]
    ring
  have hhi_m27 : hi ^ (-(2 / 7 : ℝ)) = (1 + (2 / 7 : ℝ) * g')⁻¹ := by
    rw [Real.rpow_neg (by linarith), hhi_27]
  have hbchi_neg : bcMismatch TInt' g' hi < 0 := by
    rw [bcMismatch, hphi_hi, hhi_m27]
    have hcalc : (7 / 2 : ℝ) * TInt' * (1 + (2 / 7 : ℝ) * g')⁻¹ +
        (1 / 2 : ℝ) * 0 * hi ^ (-(4 / 7 : ℝ)) * TInt' ^ 2 - ((7 / 2 : ℝ) * TInt' - g') =
        g' * (1 + (2 / 7 : ℝ) * g' - TInt') / (1 + (2 / 7 : ℝ) * g') := by
      field_simp [hbase_pos.ne']
      ring
    rw [hcalc]
    have hnum : 1 + (2 / 7 : ℝ) * g' - TInt' < 0 := by linarith
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hg hnum) hbase_pos
  have hzero_mem : (0 : ℝ) ∈ Icc (bcMismatch TInt' g' hi) (bcMismatch TInt' g' 1) :=
    ⟨hbchi_neg.le, hbc1_pos.le⟩
  obtain ⟨pInt, hp_mem, hp_root⟩ := intermediate_value_Icc' hhi_gt.le hcont_bc hzero_mem
  have hp_ne1 : pInt ≠ 1 := fun h ↦ by rw [h] at hp_root; linarith
  have hp_nehi : pInt ≠ hi := fun h ↦ by rw [h] at hp_root; linarith
  have hp_gt1 : 1 < pInt := lt_of_le_of_ne hp_mem.1 hp_ne1.symm
  have hp_lthi : pInt < hi := lt_of_le_of_ne hp_mem.2 hp_nehi
  have hp_pos : 0 < pInt := by linarith
  have hp27_gt1 : 1 < pInt ^ (2 / 7 : ℝ) := Real.one_lt_rpow hp_gt1 (by norm_num)
  have hp27_lt : pInt ^ (2 / 7 : ℝ) < 1 + (2 / 7 : ℝ) * g' := by
    rw [← hhi_27]
    exact Real.rpow_lt_rpow hp_pos.le hp_lthi (by norm_num)
  have hphiSq_pos : 0 < phiSqFn g' pInt := by
    rw [phiSqFn]
    have hfac1 : 0 < pInt ^ (10 / 7 : ℝ) := Real.rpow_pos_of_pos hp_pos _
    have hfac2 : 0 < 7 + 2 * g' - 7 * pInt ^ (2 / 7 : ℝ) := by linarith
    exact mul_pos hfac1 hfac2
  let Φ : ℝ := Real.sqrt (phiSqFn g' pInt)
  have hΦ_pos : 0 < Φ := Real.sqrt_pos.mpr hphiSq_pos
  have hΦ_sq : Φ ^ 2 = phiSqFn g' pInt := Real.sq_sqrt hphiSq_pos.le
  have hp107_eq : pInt ^ (10 / 7 : ℝ) = (pInt ^ (2 / 7 : ℝ)) ^ 5 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
    norm_num
  have hp107_lt : pInt ^ (10 / 7 : ℝ) < (1 + (2 / 7 : ℝ) * g') ^ 5 := by
    rw [hp107_eq]
    exact pow_lt_pow_left₀ hp27_lt (by positivity) (by norm_num)
  have hΦ_bnd1 : Φ ^ 2 < 2 * g' * (1 + (2 / 7 : ℝ) * g') ^ 5 := by
    rw [hΦ_sq, phiSqFn]
    have hfac2 : 7 + 2 * g' - 7 * pInt ^ (2 / 7 : ℝ) < 2 * g' := by linarith
    have hfac2_pos : 0 < 7 + 2 * g' - 7 * pInt ^ (2 / 7 : ℝ) := by linarith
    have hp107_pos : 0 < pInt ^ (10 / 7 : ℝ) := Real.rpow_pos_of_pos hp_pos _
    calc
      pInt ^ (10 / 7 : ℝ) * (7 + 2 * g' - 7 * pInt ^ (2 / 7 : ℝ))
          < pInt ^ (10 / 7 : ℝ) * (2 * g') := mul_lt_mul_of_pos_left hfac2 hp107_pos
      _ < (1 + (2 / 7 : ℝ) * g') ^ 5 * (2 * g') := by
          exact mul_lt_mul_of_pos_right hp107_lt (by positivity)
      _ = 2 * g' * (1 + (2 / 7 : ℝ) * g') ^ 5 := by ring
  let x : ℝ := pInt ^ (2 / 7 : ℝ) - 1
  have hx_pos : 0 < x := by dsimp [x]; linarith
  have hx_lt : x < (2 / 7 : ℝ) * g' := by dsimp [x]; linarith
  have h1px_gt1 : 1 < 1 + x := by linarith
  have h1px_pos : 0 < 1 + x := by linarith
  have hp27_x : pInt ^ (2 / 7 : ℝ) = 1 + x := by dsimp [x]; ring
  have hp_m27 : pInt ^ (-(2 / 7 : ℝ)) = (1 + x)⁻¹ := by
    rw [Real.rpow_neg hp_pos.le, hp27_x]
  have hp_m47 : pInt ^ (-(4 / 7 : ℝ)) = ((1 + x) ^ 2)⁻¹ := by
    rw [Real.rpow_neg hp_pos.le, show (4 / 7 : ℝ) = (2 / 7 : ℝ) * (2 : ℕ) by norm_num,
      Real.rpow_mul hp_pos.le, Real.rpow_natCast, hp27_x]
  have hΦ_sq_x : Φ ^ 2 = (1 + x) ^ 5 * (2 * g' - 7 * x) := by
    rw [hΦ_sq, phiSqFn, hp107_eq, hp27_x]
    ring
  have hroot_x : (1 / 2 : ℝ) * (1 + x) ^ 3 * (2 * g' - 7 * x) * TInt' ^ 2 =
      (7 / 2 : ℝ) * TInt' * (x / (1 + x)) - g' := by
    have hr := hp_root
    rw [bcMismatch, ← hΦ_sq, hΦ_sq_x, hp_m27, hp_m47] at hr
    have hr' : (1 / 2 : ℝ) * ((1 + x) ^ 5 * (2 * g' - 7 * x)) * ((1 + x) ^ 2)⁻¹ *
        TInt' ^ 2 = (7 / 2 : ℝ) * TInt' - g' - (7 / 2 : ℝ) * TInt' * (1 + x)⁻¹ := by
      linarith
    have hpow3 : ((1 + x) ^ 5 * (2 * g' - 7 * x)) * ((1 + x) ^ 2)⁻¹ =
        (1 + x) ^ 3 * (2 * g' - 7 * x) := by
      field_simp [h1px_pos.ne']
    have hrhs : (7 / 2 : ℝ) * TInt' - g' - (7 / 2 : ℝ) * TInt' * (1 + x)⁻¹ =
        (7 / 2 : ℝ) * TInt' * (x / (1 + x)) - g' := by
      field_simp [h1px_pos.ne']
      ring
    rw [mul_assoc (1 / 2 : ℝ), hpow3, hrhs] at hr'
    simpa [mul_assoc] using hr'
  have hx_div_lt : x / (1 + x) < (2 / 7 : ℝ) * g' := by
    calc
      x / (1 + x) < x := div_lt_self hx_pos h1px_gt1
      _ < (2 / 7 : ℝ) * g' := hx_lt
  have hT_pos : 0 < TInt' := by linarith
  have hΦ3_lt : (1 / 2 : ℝ) * (1 + x) ^ 3 * (2 * g' - 7 * x) * TInt' ^ 2 < g' * (TInt' - 1) := by
    have hmul : (7 / 2 : ℝ) * TInt' * (x / (1 + x)) < (7 / 2 : ℝ) * TInt' * ((2 / 7 : ℝ) * g') :=
      mul_lt_mul_of_pos_left hx_div_lt (by positivity)
    linarith
  have h1px_lt : 1 + x < 1 + (2 / 7 : ℝ) * g' := by linarith
  have h1px2_lt : (1 + x) ^ 2 < (1 + (2 / 7 : ℝ) * g') ^ 5 := by
    have h2_le_5 : (1 + (2 / 7 : ℝ) * g') ^ 2 ≤ (1 + (2 / 7 : ℝ) * g') ^ 5 :=
      pow_le_pow_right₀ hbase_gt.le (by norm_num)
    have hsq : (1 + x) ^ 2 < (1 + (2 / 7 : ℝ) * g') ^ 2 :=
      pow_lt_pow_left₀ h1px_lt h1px_pos.le (by norm_num)
    exact lt_of_lt_of_le hsq h2_le_5
  have h2g7x_pos : 0 < 2 * g' - 7 * x := by
    have hpos : 0 < Φ ^ 2 := pow_pos hΦ_pos 2
    rw [hΦ_sq_x] at hpos
    exact (mul_pos_iff_of_pos_left (pow_pos h1px_pos 5)).mp hpos
  have hΦ_bnd2 : Φ ^ 2 < 2 * g' * (1 + (2 / 7 : ℝ) * g') ^ 5 * ((TInt' - 1) / TInt' ^ 2) := by
    have h1 : (1 + x) ^ 3 * (2 * g' - 7 * x) < 2 * g' * (TInt' - 1) / TInt' ^ 2 := by
      have hdiv : (1 + x) ^ 3 * (2 * g' - 7 * x) =
          (2 * ((1 / 2 : ℝ) * (1 + x) ^ 3 * (2 * g' - 7 * x) * TInt' ^ 2)) / TInt' ^ 2 := by
        field_simp [hT_pos.ne']
      rw [hdiv]
      exact div_lt_div_of_pos_right (by linarith) (pow_pos hT_pos 2)
    have h2 : Φ ^ 2 < (1 + x) ^ 2 * (2 * g' * (TInt' - 1) / TInt' ^ 2) := by
      rw [hΦ_sq_x, show (1 + x) ^ 5 * (2 * g' - 7 * x) =
        (1 + x) ^ 2 * ((1 + x) ^ 3 * (2 * g' - 7 * x)) by ring]
      exact mul_lt_mul_of_pos_left h1 (pow_pos h1px_pos 2)
    have h3 : (1 + x) ^ 2 * (2 * g' * (TInt' - 1) / TInt' ^ 2) <
        (1 + (2 / 7 : ℝ) * g') ^ 5 * (2 * g' * (TInt' - 1) / TInt' ^ 2) := by
      have hrhs_pos : 0 < 2 * g' * (TInt' - 1) / TInt' ^ 2 := by
        have hTm1 : 0 < TInt' - 1 := sub_pos.mpr hT
        positivity
      exact mul_lt_mul_of_pos_right h1px2_lt hrhs_pos
    calc
      Φ ^ 2 < (1 + (2 / 7 : ℝ) * g') ^ 5 * (2 * g' * (TInt' - 1) / TInt' ^ 2) := h2.trans h3
      _ = 2 * g' * (1 + (2 / 7 : ℝ) * g') ^ 5 * ((TInt' - 1) / TInt' ^ 2) := by ring
  have hcubic : (TInt' - 1) / TInt' ^ 3 ≤ 4 / 27 := by
    have hnonneg : 0 ≤ (TInt' + 3) * (2 * TInt' - 3) ^ 2 := by positivity
    rw [div_le_div_iff₀ (pow_pos hT_pos 3) (by norm_num)]
    linarith [show 4 * TInt' ^ 3 - (TInt' - 1) * 27 = (TInt' + 3) * (2 * TInt' - 3) ^ 2 by ring]
  have hΦ_bnd3 : Φ ^ 2 < (7 / 5 : ℝ) * (4 / 27 : ℝ) := by
    have hTm1 : 0 < TInt' - 1 := sub_pos.mpr hT
    have hrew : 2 * g' * (1 + (2 / 7 : ℝ) * g') ^ 5 * ((TInt' - 1) / TInt' ^ 2) =
        (7 / 5 : ℝ) * ((10 / 7 : ℝ) * g' * (1 + (2 / 7 : ℝ) * g') ^ 5 * TInt') *
          ((TInt' - 1) / TInt' ^ 3) := by
      field_simp [hT_pos.ne']
      ring
    rw [hrew] at hΦ_bnd2
    have h1 : (7 / 5 : ℝ) * ((10 / 7 : ℝ) * g' * (1 + (2 / 7 : ℝ) * g') ^ 5 * TInt') *
          ((TInt' - 1) / TInt' ^ 3) <
        (7 / 5 : ℝ) * 1 * ((TInt' - 1) / TInt' ^ 3) := by
      have hfac_pos : 0 < (TInt' - 1) / TInt' ^ 3 := by positivity
      have hleft : (7 / 5 : ℝ) * ((10 / 7 : ℝ) * g' * (1 + (2 / 7 : ℝ) * g') ^ 5 * TInt') <
          (7 / 5 : ℝ) * 1 := mul_lt_mul_of_pos_left hsub (by norm_num)
      exact mul_lt_mul_of_pos_right hleft hfac_pos
    have h2 : (7 / 5 : ℝ) * 1 * ((TInt' - 1) / TInt' ^ 3) ≤ (7 / 5 : ℝ) * (4 / 27 : ℝ) := by
      rw [mul_one]
      exact mul_le_mul_of_nonneg_left hcubic (by norm_num)
    exact lt_of_lt_of_le (hΦ_bnd2.trans h1) h2
  exact ⟨pInt, Φ, hp_gt1, hp_lthi, hΦ_pos, hΦ_sq, hp_root, hΦ_bnd1, hΦ_bnd3⟩

/-- Isentropic specific total energy $\frac{7}{2} C \rho^{2/5} + \frac{1}{2} \Phi^2 / \rho^2$
along an adiabatic tube with $p = C \rho^{7/5}$. -/
private noncomputable def isoEnergy (C Φ ρ : ℝ) : ℝ :=
  (7 / 2 : ℝ) * C * ρ ^ (2 / 5 : ℝ) + (1 / 2 : ℝ) * Φ ^ 2 / ρ ^ 2

/-- Derivative of `isoEnergy C Φ` with respect to $\rho > 0$. -/
private noncomputable def isoEnergyDeriv (C Φ ρ : ℝ) : ℝ :=
  (7 / 5 : ℝ) * C * ρ ^ (-(3 / 5 : ℝ)) - Φ ^ 2 / ρ ^ 3

/-- Critical sonic density $\rho_{\mathrm{crit}} = \left(\frac{5}{7} \frac{\Phi^2}{C}\right)^{5/12}$
where `isoEnergyDeriv C Φ` vanishes. -/
private noncomputable def isoCritDensity (C Φ : ℝ) : ℝ :=
  ((5 / 7 : ℝ) * Φ ^ 2 / C) ^ (5 / 12 : ℝ)

private lemma isoCritDensity_pos {C Φ : ℝ} (hC : 0 < C) (hΦ : 0 < Φ) :
    0 < isoCritDensity C Φ :=
  Real.rpow_pos_of_pos (by positivity) _

private lemma hasDerivAt_isoEnergy {C Φ ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (isoEnergy C Φ) (isoEnergyDeriv C Φ ρ) ρ := by
  have h1 : HasDerivAt (fun r : ℝ ↦ (7 / 2 : ℝ) * C * r ^ (2 / 5 : ℝ))
      ((7 / 5 : ℝ) * C * ρ ^ (-(3 / 5 : ℝ))) ρ := by
    have hd := (Real.hasDerivAt_rpow_const (Or.inl hρ.ne') (p := (2 / 5 : ℝ))).const_mul
      ((7 / 2 : ℝ) * C)
    have hcoeff : (7 / 2 : ℝ) * C * ((2 / 5 : ℝ) * ρ ^ ((2 / 5 : ℝ) - 1)) =
        (7 / 5 : ℝ) * C * ρ ^ (-(3 / 5 : ℝ)) := by
      have hexp : (2 / 5 : ℝ) - 1 = -(3 / 5 : ℝ) := by norm_num
      rw [hexp]; ring
    rwa [hcoeff] at hd
  have h2 : HasDerivAt (fun r : ℝ ↦ (1 / 2 : ℝ) * Φ ^ 2 / r ^ 2) (-(Φ ^ 2 / ρ ^ 3)) ρ := by
    have hsq := ((hasDerivAt_id ρ).fun_mul (hasDerivAt_id ρ)).inv (mul_ne_zero hρ.ne' hρ.ne')
    have hd := hsq.const_mul ((1 / 2 : ℝ) * Φ ^ 2)
    refine hd.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_) |>.congr_deriv ?_
    · dsimp; ring
    · dsimp; field_simp [hρ.ne']; ring
  have hsum : HasDerivAt (isoEnergy C Φ)
      ((7 / 5 : ℝ) * C * ρ ^ (-(3 / 5 : ℝ)) + -(Φ ^ 2 / ρ ^ 3)) ρ := by
    convert h1.fun_add h2
    rfl
  simpa only [isoEnergyDeriv, sub_eq_add_neg] using hsum

private lemma isoEnergyDeriv_pos {C Φ ρ : ℝ} (hC : 0 < C) (hΦ : 0 < Φ)
    (hρ : isoCritDensity C Φ < ρ) : 0 < isoEnergyDeriv C Φ ρ := by
  have hcrit_pos : 0 < isoCritDensity C Φ := isoCritDensity_pos hC hΦ
  have hρ_pos : 0 < ρ := hcrit_pos.trans hρ
  have hpow : (isoCritDensity C Φ) ^ (12 / 5 : ℝ) < ρ ^ (12 / 5 : ℝ) :=
    Real.rpow_lt_rpow hcrit_pos.le hρ (by norm_num)
  have hcrit_pow : (isoCritDensity C Φ) ^ (12 / 5 : ℝ) = (5 / 7 : ℝ) * Φ ^ 2 / C := by
    rw [isoCritDensity, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [hcrit_pow] at hpow
  have hΦ2 : Φ ^ 2 < (7 / 5 : ℝ) * C * ρ ^ (12 / 5 : ℝ) := by
    have hmul := mul_lt_mul_of_pos_left hpow (show 0 < (7 / 5 : ℝ) * C by positivity)
    have hlhs : (7 / 5 : ℝ) * C * ((5 / 7 : ℝ) * Φ ^ 2 / C) = Φ ^ 2 := by
      field_simp [hC.ne']
    rwa [hlhs] at hmul
  have hdiv : Φ ^ 2 / ρ ^ 3 < (7 / 5 : ℝ) * C * ρ ^ (-(3 / 5 : ℝ)) := by
    have h1 := div_lt_div_of_pos_right hΦ2 (pow_pos hρ_pos 3)
    have hrew : (7 / 5 : ℝ) * C * ρ ^ (12 / 5 : ℝ) / ρ ^ 3 =
        (7 / 5 : ℝ) * C * ρ ^ (-(3 / 5 : ℝ)) := by
      rw [mul_div_assoc, ← Real.rpow_natCast ρ 3, ← Real.rpow_sub hρ_pos]
      norm_num
    rwa [hrew] at h1
  rw [isoEnergyDeriv]
  linarith

private lemma continuousOn_isoEnergy {C Φ : ℝ} (hC : 0 < C) (hΦ : 0 < Φ) :
    ContinuousOn (isoEnergy C Φ) (Ici (isoCritDensity C Φ)) := by
  have hpos : ∀ r ∈ Ici (isoCritDensity C Φ), 0 < r := fun r hr ↦
    lt_of_lt_of_le (isoCritDensity_pos hC hΦ) hr
  refine ContinuousOn.add ?_ ?_
  · refine continuousOn_const.mul ?_
    exact ContinuousOn.rpow_const continuousOn_id fun r hr ↦ Or.inl (hpos r hr).ne'
  · refine continuousOn_const.div (continuousOn_id.pow 2) fun r hr ↦
      pow_ne_zero 2 (hpos r hr).ne'

private lemma strictMonoOn_isoEnergy {C Φ : ℝ} (hC : 0 < C) (hΦ : 0 < Φ) :
    StrictMonoOn (isoEnergy C Φ) (Ici (isoCritDensity C Φ)) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (f' := isoEnergyDeriv C Φ) (convex_Ici _)
    (continuousOn_isoEnergy hC hΦ) (fun r hr ↦ ?_) (fun r hr ↦ ?_)
  · rw [interior_Ici] at hr
    exact (hasDerivAt_isoEnergy ((isoCritDensity_pos hC hΦ).trans hr)).hasDerivWithinAt
  · rw [interior_Ici] at hr
    exact isoEnergyDeriv_pos hC hΦ hr

private lemma exists_isoEnergy_eq {C Φ y : ℝ} (hC : 0 < C) (hΦ : 0 < Φ)
    (hy : isoEnergy C Φ (isoCritDensity C Φ) < y) :
    ∃ r ∈ Ioi (isoCritDensity C Φ), isoEnergy C Φ r = y := by
  let r₀ : ℝ := isoCritDensity C Φ
  have hr₀_pos : 0 < r₀ := isoCritDensity_pos hC hΦ
  have hy_pos : 0 < y := lt_trans (by
    rw [isoEnergy]
    have h1 : 0 < (7 / 2 : ℝ) * C * r₀ ^ (2 / 5 : ℝ) :=
      mul_pos (by positivity) (Real.rpow_pos_of_pos hr₀_pos _)
    have h2 : 0 < (1 / 2 : ℝ) * Φ ^ 2 / r₀ ^ 2 := by positivity
    positivity) hy
  let R : ℝ := max (r₀ + 1) ((y / ((7 / 2 : ℝ) * C) + 1) ^ (5 / 2 : ℝ))
  have hr₀_lt_R : r₀ < R := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hR_pos : 0 < R := hr₀_pos.trans hr₀_lt_R
  have hR_ge : (y / ((7 / 2 : ℝ) * C) + 1) ^ (5 / 2 : ℝ) ≤ R := le_max_right _ _
  have hR25_ge : y / ((7 / 2 : ℝ) * C) + 1 ≤ R ^ (2 / 5 : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) hR_ge (show (0 : ℝ) ≤ 2 / 5 by norm_num)
    rw [← Real.rpow_mul (by positivity)] at h
    simpa [show (5 / 2 : ℝ) * (2 / 5 : ℝ) = 1 by norm_num] using h
  have hy_lt_R : y < isoEnergy C Φ R := by
    have h1 : y + (7 / 2 : ℝ) * C ≤ (7 / 2 : ℝ) * C * R ^ (2 / 5 : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hR25_ge (show (0 : ℝ) ≤ (7 / 2 : ℝ) * C by positivity)
      have hlhs : (7 / 2 : ℝ) * C * (y / ((7 / 2 : ℝ) * C) + 1) = y + (7 / 2 : ℝ) * C := by
        field_simp [hC.ne']
      rwa [hlhs] at h
    have h2 : 0 < (1 / 2 : ℝ) * Φ ^ 2 / R ^ 2 := by positivity
    rw [isoEnergy]
    linarith
  have hcont : ContinuousOn (isoEnergy C Φ) (Icc r₀ R) :=
    (continuousOn_isoEnergy hC hΦ).mono fun r hr ↦ hr.1
  obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Ioo hr₀_lt_R.le hcont ⟨hy, hy_lt_R⟩
  exact ⟨r, hr_mem.1, hr_eq⟩

private lemma exists_isoEnergy_preimage_all {C Φ : ℝ} (hC : 0 < C) (hΦ : 0 < Φ) (y : ℝ) :
    ∃ r : ℝ, isoEnergy C Φ (isoCritDensity C Φ) < y →
      r ∈ Ioi (isoCritDensity C Φ) ∧ isoEnergy C Φ r = y := by
  classical
  by_cases hy : isoEnergy C Φ (isoCritDensity C Φ) < y
  · obtain ⟨r, hr, hEq⟩ := exists_isoEnergy_eq hC hΦ hy
    exact ⟨r, fun _ ↦ ⟨hr, hEq⟩⟩
  · exact ⟨0, fun h ↦ absurd h hy⟩

/-- Inverse of `isoEnergy C Φ` on $(r_{\mathrm{crit}}, \infty)$ for energies above
`isoEnergy C Φ r_crit`. -/
private noncomputable def isoDensityInv {C Φ : ℝ} (hC : 0 < C) (hΦ : 0 < Φ) (y : ℝ) : ℝ :=
  (exists_isoEnergy_preimage_all hC hΦ y).choose

private lemma isoDensityInv_gt {C Φ y : ℝ} (hC : 0 < C) (hΦ : 0 < Φ)
    (hy : isoEnergy C Φ (isoCritDensity C Φ) < y) :
    isoCritDensity C Φ < isoDensityInv hC hΦ y :=
  ((exists_isoEnergy_preimage_all hC hΦ y).choose_spec hy).1

private lemma isoEnergy_isoDensityInv {C Φ y : ℝ} (hC : 0 < C) (hΦ : 0 < Φ)
    (hy : isoEnergy C Φ (isoCritDensity C Φ) < y) :
    isoEnergy C Φ (isoDensityInv hC hΦ y) = y :=
  ((exists_isoEnergy_preimage_all hC hΦ y).choose_spec hy).2

private lemma isoDensityInv_isoEnergy {C Φ r : ℝ} (hC : 0 < C) (hΦ : 0 < Φ)
    (hr : isoCritDensity C Φ < r) :
    isoDensityInv hC hΦ (isoEnergy C Φ r) = r := by
  have hy : isoEnergy C Φ (isoCritDensity C Φ) < isoEnergy C Φ r :=
    strictMonoOn_isoEnergy hC hΦ self_mem_Ici hr.le hr
  have hgt := isoDensityInv_gt hC hΦ hy
  have heq := isoEnergy_isoDensityInv hC hΦ hy
  exact (strictMonoOn_isoEnergy hC hΦ).injOn hgt.le hr.le heq

private lemma strictMonoOn_isoDensityInv {C Φ : ℝ} (hC : 0 < C) (hΦ : 0 < Φ) :
    StrictMonoOn (isoDensityInv hC hΦ) (Ioi (isoEnergy C Φ (isoCritDensity C Φ))) := by
  intro y₁ hy₁ y₂ hy₂ hy12
  by_contra hle
  have hge : isoDensityInv hC hΦ y₂ ≤ isoDensityInv hC hΦ y₁ := le_of_not_gt hle
  have h1 := isoDensityInv_gt hC hΦ hy₁
  have h2 := isoDensityInv_gt hC hΦ hy₂
  have hmono := (strictMonoOn_isoEnergy hC hΦ).monotoneOn h2.le h1.le hge
  rw [isoEnergy_isoDensityInv hC hΦ hy₁, isoEnergy_isoDensityInv hC hΦ hy₂] at hmono
  linarith

private lemma continuousAt_isoDensityInv {C Φ y : ℝ} (hC : 0 < C) (hΦ : 0 < Φ)
    (hy : isoEnergy C Φ (isoCritDensity C Φ) < y) :
    ContinuousAt (isoDensityInv hC hΦ) y := by
  refine (strictMonoOn_isoDensityInv hC hΦ).continuousAt_of_image_mem_nhds
    (isOpen_Ioi.mem_nhds hy) ?_
  have himg : isoDensityInv hC hΦ '' Ioi (isoEnergy C Φ (isoCritDensity C Φ)) =
      Ioi (isoCritDensity C Φ) := by
    ext r
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact isoDensityInv_gt hC hΦ hw
    · intro hr
      refine ⟨isoEnergy C Φ r, ?_, isoDensityInv_isoEnergy hC hΦ hr⟩
      exact strictMonoOn_isoEnergy hC hΦ self_mem_Ici hr.le hr
  rw [himg]
  exact isOpen_Ioi.mem_nhds (isoDensityInv_gt hC hΦ hy)

private lemma hasDerivAt_isoDensityInv {C Φ y : ℝ} (hC : 0 < C) (hΦ : 0 < Φ)
    (hy : isoEnergy C Φ (isoCritDensity C Φ) < y) :
    HasDerivAt (isoDensityInv hC hΦ)
      (isoEnergyDeriv C Φ (isoDensityInv hC hΦ y))⁻¹ y := by
  have hgt := isoDensityInv_gt hC hΦ hy
  have hpos_r : 0 < isoDensityInv hC hΦ y := (isoCritDensity_pos hC hΦ).trans hgt
  have hderiv_pos : 0 < isoEnergyDeriv C Φ (isoDensityInv hC hΦ y) :=
    isoEnergyDeriv_pos hC hΦ hgt
  have hfg : ∀ᶠ w in 𝓝 y, isoEnergy C Φ (isoDensityInv hC hΦ w) = w := by
    filter_upwards [isOpen_Ioi.mem_nhds hy] with w hw
    exact isoEnergy_isoDensityInv hC hΦ hw
  exact (hasDerivAt_isoEnergy hpos_r).of_local_left_inverse
    (continuousAt_isoDensityInv hC hΦ hy) hderiv_pos.ne' hfg

/-- Helper: momentum and energy ODEs and ideal gas law for an affine isentropic profile
$\rho(z) = \mathrm{isoDensityInv}(E_0 - g' z)$, $p(z) = C \rho(z)^{7/5}$, $T(z) = C \rho(z)^{2/5}$.
-/
private lemma hasDerivAt_isoProfile {C Φ E₀ g' z : ℝ} (hC : 0 < C) (hΦ : 0 < Φ)
    (hE : isoEnergy C Φ (isoCritDensity C Φ) < E₀ - g' * z) :
    let ρ : ℝ → ℝ := fun x ↦ isoDensityInv hC hΦ (E₀ - g' * x)
    let p : ℝ → ℝ := fun x ↦ C * (ρ x) ^ (7 / 5 : ℝ)
    let T : ℝ → ℝ := fun x ↦ C * (ρ x) ^ (2 / 5 : ℝ)
    0 < ρ z ∧ 0 < p z ∧ 0 < T z ∧ p z = T z * ρ z ∧
      HasDerivAt (fun x ↦ p x + Φ ^ 2 / ρ x) (-ρ z * g') z ∧
      HasDerivAt (fun x ↦ (7 / 2 : ℝ) * T x + (1 / 2 : ℝ) * (Φ / ρ x) ^ 2) (-g') z := by
  intro ρ p T
  have hgt : isoCritDensity C Φ < ρ z := isoDensityInv_gt hC hΦ hE
  have hρz_pos : 0 < ρ z := (isoCritDensity_pos hC hΦ).trans hgt
  have hpz_pos : 0 < p z := mul_pos hC (Real.rpow_pos_of_pos hρz_pos _)
  have hTz_pos : 0 < T z := mul_pos hC (Real.rpow_pos_of_pos hρz_pos _)
  have heos : p z = T z * ρ z := by
    dsimp [p, T]
    rw [mul_assoc, ← Real.rpow_add_one hρz_pos.ne']
    congr 2; norm_num
  have hlin : HasDerivAt (fun x ↦ E₀ - g' * x) (-g') z := by
    simpa using (hasDerivAt_const z E₀).fun_sub ((hasDerivAt_id z).const_mul g')
  have hρ_deriv : HasDerivAt ρ ((isoEnergyDeriv C Φ (ρ z))⁻¹ * (-g')) z := by
    have hcomp := (hasDerivAt_isoDensityInv hC hΦ hE).comp z hlin
    convert hcomp
    rfl
  set dρ : ℝ := (isoEnergyDeriv C Φ (ρ z))⁻¹ * (-g')
  have hp_deriv : HasDerivAt p (C * (dρ * (7 / 5 : ℝ) * ρ z ^ ((7 / 5 : ℝ) - 1))) z :=
    (hρ_deriv.rpow_const (Or.inl hρz_pos.ne')).const_mul C
  have hinv_deriv : HasDerivAt (fun x ↦ Φ ^ 2 / ρ x) (Φ ^ 2 * (-dρ / ρ z ^ 2)) z := by
    simpa [div_eq_mul_inv] using (hρ_deriv.inv hρz_pos.ne').const_mul (Φ ^ 2)
  have hmom : HasDerivAt (fun x ↦ p x + Φ ^ 2 / ρ x) (-ρ z * g') z := by
    have hsum := hp_deriv.fun_add hinv_deriv
    have hderiv_pos : 0 < isoEnergyDeriv C Φ (ρ z) := isoEnergyDeriv_pos hC hΦ hgt
    have hexp1 : (7 / 5 : ℝ) - 1 = 2 / 5 := by norm_num
    have hpow_rel : ρ z ^ (2 / 5 : ℝ) = ρ z * ρ z ^ (-(3 / 5 : ℝ)) := by
      nth_rw 2 [← Real.rpow_one (ρ z)]
      rw [← Real.rpow_add hρz_pos]
      congr 1; norm_num
    have hcoeff : C * (dρ * (7 / 5 : ℝ) * ρ z ^ ((7 / 5 : ℝ) - 1)) +
        Φ ^ 2 * (-dρ / ρ z ^ 2) = -ρ z * g' := by
      rw [hexp1, hpow_rel]
      have hfactor : C * (dρ * (7 / 5 : ℝ) * (ρ z * ρ z ^ (-(3 / 5 : ℝ)))) +
          Φ ^ 2 * (-dρ / ρ z ^ 2) =
          ρ z * isoEnergyDeriv C Φ (ρ z) * dρ := by
        rw [isoEnergyDeriv]
        field_simp [hρz_pos.ne']
        ring
      rw [hfactor]
      dsimp [dρ]
      field_simp [hderiv_pos.ne']
    rwa [hcoeff] at hsum
  have hen : HasDerivAt (fun x ↦ (7 / 2 : ℝ) * T x + (1 / 2 : ℝ) * (Φ / ρ x) ^ 2) (-g') z := by
    have hnhds : ∀ᶠ x in 𝓝 z, isoEnergy C Φ (isoCritDensity C Φ) < E₀ - g' * x :=
      hlin.continuousAt.eventually (isOpen_Ioi.mem_nhds hE)
    have heq : (fun x ↦ (7 / 2 : ℝ) * T x + (1 / 2 : ℝ) * (Φ / ρ x) ^ 2) =ᶠ[𝓝 z]
        fun x ↦ E₀ - g' * x := by
      filter_upwards [hnhds] with x hx
      have hinv := isoEnergy_isoDensityInv hC hΦ hx
      calc
        (7 / 2 : ℝ) * T x + (1 / 2 : ℝ) * (Φ / ρ x) ^ 2
            = isoEnergy C Φ (ρ x) := by dsimp [T, ρ, isoEnergy]; ring
        _ = E₀ - g' * x := hinv
    exact hlin.congr_of_eventuallyEq heq
  exact ⟨hρz_pos, hpz_pos, hTz_pos, heos, hmom, hen⟩

/-- Helper: critical minimum energy bound for tube 1 at $z = 1$. -/
private lemma isoEnergy_crit_lt_tube1 {TInt' g' pInt Φ : ℝ} (hT : 1 < TInt')
    (hp_gt1 : 1 < pInt)
    (hbc : bcMismatch TInt' g' pInt = 0)
    (hΦ_sq : Φ ^ 2 = phiSqFn g' pInt)
    (hΦ_bnd1 : Φ ^ 2 < 2 * g' * (1 + (2 / 7 : ℝ) * g') ^ 5)
    (hsub : (10 / 7 : ℝ) * g' * (1 + (2 / 7 : ℝ) * g') ^ 5 * TInt' < 1) :
    let C₁ : ℝ := pInt ^ (-(2 / 5 : ℝ)) * TInt' ^ (7 / 5 : ℝ)
    let ρ₁End : ℝ := pInt ^ (2 / 7 : ℝ) / TInt'
    0 < C₁ ∧ isoCritDensity C₁ Φ < ρ₁End ∧
      isoEnergy C₁ Φ ρ₁End = (7 / 2 : ℝ) * TInt' - g' := by
  intro C₁ ρ₁End
  have hp_pos : 0 < pInt := by positivity
  have hT_pos : 0 < TInt' := by positivity
  have hC₁_pos : 0 < C₁ := by dsimp [C₁]; positivity
  have hρ₁_pos : 0 < ρ₁End := by dsimp [ρ₁End]; positivity
  have hCρ125 : C₁ * ρ₁End ^ (12 / 5 : ℝ) = pInt ^ (2 / 7 : ℝ) / TInt' := by
    dsimp [C₁, ρ₁End]
    rw [Real.div_rpow (Real.rpow_pos_of_pos hp_pos _).le hT_pos.le,
      ← Real.rpow_mul hp_pos.le]
    have hpow_p : pInt ^ (-(2 / 5 : ℝ)) * pInt ^ ((2 / 7 : ℝ) * (12 / 5 : ℝ)) =
        pInt ^ (2 / 7 : ℝ) := by
      rw [← Real.rpow_add hp_pos]
      congr 1; norm_num
    have hpow_T : TInt' ^ (7 / 5 : ℝ) / TInt' ^ (12 / 5 : ℝ) = TInt'⁻¹ := by
      rw [← Real.rpow_sub hT_pos, show (7 / 5 : ℝ) - (12 / 5 : ℝ) = -1 by norm_num,
        Real.rpow_neg_one]
    calc
      pInt ^ (-(2 / 5 : ℝ)) * TInt' ^ (7 / 5 : ℝ) *
          (pInt ^ ((2 / 7 : ℝ) * (12 / 5 : ℝ)) / TInt' ^ (12 / 5 : ℝ))
          = (pInt ^ (-(2 / 5 : ℝ)) * pInt ^ ((2 / 7 : ℝ) * (12 / 5 : ℝ))) *
              (TInt' ^ (7 / 5 : ℝ) / TInt' ^ (12 / 5 : ℝ)) := by ring
      _ = pInt ^ (2 / 7 : ℝ) * TInt'⁻¹ := by rw [hpow_p, hpow_T]
      _ = pInt ^ (2 / 7 : ℝ) / TInt' := div_eq_mul_inv _ _
  have hp27_gt1 : 1 < pInt ^ (2 / 7 : ℝ) := Real.one_lt_rpow hp_gt1 (by norm_num)
  have hΦ2_lt : Φ ^ 2 < (7 / 5 : ℝ) * C₁ * ρ₁End ^ (12 / 5 : ℝ) := by
    have h1 : 2 * g' * (1 + (2 / 7 : ℝ) * g') ^ 5 * TInt' < 7 / 5 := by linarith
    have h2 : 2 * g' * (1 + (2 / 7 : ℝ) * g') ^ 5 < (7 / 5 : ℝ) / TInt' :=
      (lt_div_iff₀ hT_pos).mpr h1
    have h3 : (7 / 5 : ℝ) / TInt' < (7 / 5 : ℝ) * pInt ^ (2 / 7 : ℝ) / TInt' := by
      refine div_lt_div_of_pos_right ?_ hT_pos
      linarith
    rw [mul_assoc, hCρ125, ← mul_div_assoc]
    exact hΦ_bnd1.trans (h2.trans h3)
  have hcrit_lt : isoCritDensity C₁ Φ < ρ₁End := by
    have hdiv : (5 / 7 : ℝ) * Φ ^ 2 / C₁ < ρ₁End ^ (12 / 5 : ℝ) := by
      rw [div_lt_iff₀ hC₁_pos]
      linarith [show (7 / 5 : ℝ) * C₁ * ρ₁End ^ (12 / 5 : ℝ) =
        (7 / 5 : ℝ) * (ρ₁End ^ (12 / 5 : ℝ) * C₁) by ring]
    have hrhs : (ρ₁End ^ (12 / 5 : ℝ)) ^ (5 / 12 : ℝ) = ρ₁End := by
      rw [← Real.rpow_mul hρ₁_pos.le]
      norm_num
    rw [isoCritDensity, ← hrhs]
    exact Real.rpow_lt_rpow (by positivity) hdiv (by norm_num)
  have hE_eq : isoEnergy C₁ Φ ρ₁End = (7 / 2 : ℝ) * TInt' - g' := by
    have hCρ25 : C₁ * ρ₁End ^ (2 / 5 : ℝ) = TInt' * pInt ^ (-(2 / 7 : ℝ)) := by
      dsimp [C₁, ρ₁End]
      rw [Real.div_rpow (Real.rpow_pos_of_pos hp_pos _).le hT_pos.le,
        ← Real.rpow_mul hp_pos.le]
      have hpow_p : pInt ^ (-(2 / 5 : ℝ)) * pInt ^ ((2 / 7 : ℝ) * (2 / 5 : ℝ)) =
          pInt ^ (-(2 / 7 : ℝ)) := by
        rw [← Real.rpow_add hp_pos]
        congr 1; norm_num
      have hpow_T : TInt' ^ (7 / 5 : ℝ) / TInt' ^ (2 / 5 : ℝ) = TInt' := by
        rw [← Real.rpow_sub hT_pos, show (7 / 5 : ℝ) - (2 / 5 : ℝ) = 1 by norm_num, Real.rpow_one]
      calc
        pInt ^ (-(2 / 5 : ℝ)) * TInt' ^ (7 / 5 : ℝ) *
            (pInt ^ ((2 / 7 : ℝ) * (2 / 5 : ℝ)) / TInt' ^ (2 / 5 : ℝ))
            = (TInt' ^ (7 / 5 : ℝ) / TInt' ^ (2 / 5 : ℝ)) *
                (pInt ^ (-(2 / 5 : ℝ)) * pInt ^ ((2 / 7 : ℝ) * (2 / 5 : ℝ))) := by ring
        _ = TInt' * pInt ^ (-(2 / 7 : ℝ)) := by rw [hpow_p, hpow_T]
    have hρ1_sq : (ρ₁End ^ 2)⁻¹ = pInt ^ (-(4 / 7 : ℝ)) * TInt' ^ 2 := by
      dsimp [ρ₁End]
      rw [div_pow, inv_div, Real.rpow_neg hp_pos.le,
        show (4 / 7 : ℝ) = (2 / 7 : ℝ) * (2 : ℕ) by norm_num,
        Real.rpow_mul hp_pos.le, Real.rpow_natCast]
      ring
    rw [isoEnergy, mul_assoc, hCρ25, div_eq_mul_inv ((1 / 2 : ℝ) * Φ ^ 2), hρ1_sq]
    have hbc' := hbc
    rw [bcMismatch, ← hΦ_sq] at hbc'
    linarith [show (1 / 2 : ℝ) * Φ ^ 2 * (pInt ^ (-(4 / 7 : ℝ)) * TInt' ^ 2) =
      (1 / 2 : ℝ) * Φ ^ 2 * pInt ^ (-(4 / 7 : ℝ)) * TInt' ^ 2 by ring]
  exact ⟨hC₁_pos, hcrit_lt, hE_eq⟩

/-- Helper: critical minimum energy bound for tube 2 across $z \in [0, 1]$. -/
private lemma isoEnergy_crit_lt_tube2 {g' pInt Φ : ℝ} (hp_gt1 : 1 < pInt)
    (hΦ_pos : 0 < Φ) (hΦ_sq : Φ ^ 2 = phiSqFn g' pInt)
    (hΦ_bnd3 : Φ ^ 2 < (7 / 5 : ℝ) * (4 / 27 : ℝ)) :
    let ρ₂End : ℝ := pInt ^ (5 / 7 : ℝ)
    isoCritDensity 1 Φ < ρ₂End ∧
      isoEnergy 1 Φ (isoCritDensity 1 Φ) < (7 / 2 : ℝ) ∧
      isoEnergy 1 Φ ρ₂End = (7 / 2 : ℝ) + g' := by
  intro ρ₂End
  have hp_pos : 0 < pInt := by positivity
  have hρ₂_pos : 0 < ρ₂End := Real.rpow_pos_of_pos hp_pos _
  have hcrit_lt : isoCritDensity 1 Φ < ρ₂End := by
    have hp127_gt1 : 1 < pInt ^ (12 / 7 : ℝ) := Real.one_lt_rpow hp_gt1 (by norm_num)
    have hdiv : (5 / 7 : ℝ) * Φ ^ 2 / 1 < ρ₂End ^ (12 / 5 : ℝ) := by
      have hpow : ρ₂End ^ (12 / 5 : ℝ) = pInt ^ (12 / 7 : ℝ) := by
        dsimp [ρ₂End]
        rw [← Real.rpow_mul hp_pos.le]
        norm_num
      rw [hpow, div_one]
      have h1 : (5 / 7 : ℝ) * Φ ^ 2 < 4 / 27 := by linarith
      linarith
    have hrhs : (ρ₂End ^ (12 / 5 : ℝ)) ^ (5 / 12 : ℝ) = ρ₂End := by
      rw [← Real.rpow_mul hρ₂_pos.le]
      norm_num
    rw [isoCritDensity, ← hrhs]
    exact Real.rpow_lt_rpow (by positivity) hdiv (by norm_num)
  have hcrit_energy : isoEnergy 1 Φ (isoCritDensity 1 Φ) < 7 / 2 := by
    let u : ℝ := (5 / 7 : ℝ) * Φ ^ 2
    have hu_pos : 0 < u := by positivity
    have hcrit_eq : isoCritDensity 1 Φ = u ^ (5 / 12 : ℝ) := by
      rw [isoCritDensity, div_one]
    have h25 : (isoCritDensity 1 Φ) ^ (2 / 5 : ℝ) = u ^ (1 / 6 : ℝ) := by
      rw [hcrit_eq, ← Real.rpow_mul hu_pos.le]
      norm_num
    have hm2 : (isoCritDensity 1 Φ) ^ 2 = u ^ (5 / 6 : ℝ) := by
      rw [hcrit_eq, ← Real.rpow_natCast, ← Real.rpow_mul hu_pos.le]
      norm_num
    have hkin : (1 / 2 : ℝ) * Φ ^ 2 / u ^ (5 / 6 : ℝ) = (7 / 10 : ℝ) * u ^ (1 / 6 : ℝ) := by
      have hΦ2 : Φ ^ 2 = (7 / 5 : ℝ) * u := by dsimp [u]; ring
      have hu1 : u ^ (1 : ℝ) = u ^ (1 / 6 : ℝ) * u ^ (5 / 6 : ℝ) := by
        rw [← Real.rpow_add hu_pos]
        norm_num
      rw [Real.rpow_one] at hu1
      have h56_ne : u ^ (5 / 6 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hu_pos _).ne'
      rw [hΦ2]
      calc
        (1 / 2 : ℝ) * ((7 / 5 : ℝ) * u) / u ^ (5 / 6 : ℝ)
            = (7 / 10 : ℝ) * (u ^ (1 / 6 : ℝ) * u ^ (5 / 6 : ℝ)) / u ^ (5 / 6 : ℝ) := by
              rw [← hu1]; ring
        _ = (7 / 10 : ℝ) * u ^ (1 / 6 : ℝ) := by field_simp [h56_ne]
    have hE_eq : isoEnergy 1 Φ (isoCritDensity 1 Φ) = (21 / 5 : ℝ) * u ^ (1 / 6 : ℝ) := by
      rw [isoEnergy, mul_one, h25, hm2, hkin]
      ring
    have hu_lt : u < (5 / 6 : ℝ) ^ 6 := by
      have h1 : u < 4 / 27 := by dsimp [u]; linarith
      linarith
    have hu16_lt : u ^ (1 / 6 : ℝ) < 5 / 6 := by
      have hpow := Real.rpow_lt_rpow hu_pos.le hu_lt (show (0 : ℝ) < 1 / 6 by norm_num)
      have hrhs : ((5 / 6 : ℝ) ^ 6) ^ (1 / 6 : ℝ) = 5 / 6 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      rwa [hrhs] at hpow
    rw [hE_eq]
    linarith
  have hE_end : isoEnergy 1 Φ ρ₂End = 7 / 2 + g' := by
    have hp25 : ρ₂End ^ (2 / 5 : ℝ) = pInt ^ (2 / 7 : ℝ) := by
      dsimp [ρ₂End]
      rw [← Real.rpow_mul hp_pos.le]
      norm_num
    have hp2 : ρ₂End ^ 2 = pInt ^ (10 / 7 : ℝ) := by
      dsimp [ρ₂End]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
      norm_num
    rw [isoEnergy, mul_one, hp25, hp2, hΦ_sq, phiSqFn]
    have hp107_ne : pInt ^ (10 / 7 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hp_pos _).ne'
    field_simp [hp107_ne]
    ring
  exact ⟨hcrit_lt, hcrit_energy, hE_end⟩

private lemma isoDensityInv_mem_Icc {C Φ rMin rMax E : ℝ} (hC : 0 < C) (hΦ : 0 < Φ)
    (hrMin : 0 < rMin) (hrLt : rMin < rMax)
    (hcrit : (5 / 7 : ℝ) * Φ ^ 2 / C < rMin ^ (12 / 5 : ℝ))
    (hE_crit : isoEnergy C Φ (isoCritDensity C Φ) < E)
    (hlo : isoEnergy C Φ rMin < E) (hhi : E ≤ isoEnergy C Φ rMax) :
    rMin ≤ isoDensityInv hC hΦ E ∧ isoDensityInv hC hΦ E ≤ rMax := by
  have hcrit_min : isoCritDensity C Φ < rMin := by
    have hp := Real.rpow_lt_rpow (by positivity) hcrit (by norm_num : (0 : ℝ) < 5 / 12)
    rwa [← Real.rpow_mul hrMin.le, show (12 / 5 : ℝ) * (5 / 12 : ℝ) = 1 by norm_num,
      Real.rpow_one] at hp
  have hcrit_max : isoCritDensity C Φ < rMax := hcrit_min.trans hrLt
  have hE_min : isoEnergy C Φ (isoCritDensity C Φ) < isoEnergy C Φ rMin :=
    strictMonoOn_isoEnergy hC hΦ self_mem_Ici hcrit_min.le hcrit_min
  have hE_max : isoEnergy C Φ (isoCritDensity C Φ) < isoEnergy C Φ rMax :=
    strictMonoOn_isoEnergy hC hΦ self_mem_Ici hcrit_max.le hcrit_max
  refine ⟨?_, ?_⟩
  · rw [← isoDensityInv_isoEnergy hC hΦ hcrit_min]
    exact (strictMonoOn_isoDensityInv hC hΦ).monotoneOn hE_min hE_crit hlo.le
  · rw [← isoDensityInv_isoEnergy hC hΦ hcrit_max]
    exact (strictMonoOn_isoDensityInv hC hΦ).monotoneOn hE_crit hE_max hhi

/-- Given algebraic boundary roots `(pInt, Φ)` satisfying the subsonic insulating ($\sigma' = 0$)
relations, constructs an exact `DimlessState` solution of `IsDimlessSolution` together with
pointwise continuity, energy/isentropic equations, and parametric density-enclosure implications. -/
theorem exists_zeroSigmaState_of_bc {TInt' g' pInt Φ : ℝ}
    (hT : 1 < TInt') (hg : 0 < g') (hp_gt1 : 1 < pInt) (hΦ_pos : 0 < Φ)
    (hΦ_sq : Φ ^ 2 = pInt ^ (10 / 7 : ℝ) * (7 + 2 * g' - 7 * pInt ^ (2 / 7 : ℝ)))
    (hbc : (7 / 2 : ℝ) * TInt' * pInt ^ (-(2 / 7 : ℝ)) +
      (1 / 2 : ℝ) * Φ ^ 2 * pInt ^ (-(4 / 7 : ℝ)) * TInt' ^ 2 -
      ((7 / 2 : ℝ) * TInt' - g') = 0)
    (hΦ_bnd1 : Φ ^ 2 < 2 * g' * (1 + (2 / 7 : ℝ) * g') ^ 5)
    (hΦ_bnd3 : Φ ^ 2 < (7 / 5 : ℝ) * (4 / 27 : ℝ))
    (hsub : (10 / 7 : ℝ) * g' * (1 + (2 / 7 : ℝ) * g') ^ 5 * TInt' < 1) :
    let C₁ : ℝ := pInt ^ (-(2 / 5 : ℝ)) * TInt' ^ (7 / 5 : ℝ)
    ∃ S : DimlessState,
      S.Φ = Φ ∧ S.pInt = pInt ∧
      IsDimlessSolution { TInt' := TInt', g' := g', σ' := 0 } S ∧
      ContinuousOn S.T₁ (Icc 0 1) ∧ ContinuousOn S.T₂ (Icc 0 1) ∧
      ContinuousOn S.ρ₁ (Icc 0 1) ∧ ContinuousOn S.ρ₂ (Icc 0 1) ∧
      ContinuousOn S.p₁ (Icc 0 1) ∧ ContinuousOn S.p₂ (Icc 0 1) ∧
      (∀ z ∈ Icc 0 1,
        S.T₁ z = C₁ * S.ρ₁ z ^ (2 / 5 : ℝ) ∧ S.p₁ z = C₁ * S.ρ₁ z ^ (7 / 5 : ℝ) ∧
        (7 / 2 : ℝ) * S.T₁ z + (1 / 2 : ℝ) * (Φ / S.ρ₁ z) ^ 2 = (7 / 2 : ℝ) * TInt' - g' * z ∧
        S.T₂ z = S.ρ₂ z ^ (2 / 5 : ℝ) ∧ S.p₂ z = S.ρ₂ z ^ (7 / 5 : ℝ) ∧
        (7 / 2 : ℝ) * S.T₂ z + (1 / 2 : ℝ) * (Φ / S.ρ₂ z) ^ 2 = (7 / 2 : ℝ) + g' - g' * z) ∧
      (∀ {rMin rMax : ℝ}, 0 < rMin → rMin < rMax →
        (5 / 7 : ℝ) * Φ ^ 2 / C₁ < rMin ^ (12 / 5 : ℝ) →
        (7 / 2 : ℝ) * C₁ * rMin ^ (2 / 5 : ℝ) + (1 / 2 : ℝ) * Φ ^ 2 / rMin ^ 2 <
          (7 / 2 : ℝ) * TInt' - g' →
        (7 / 2 : ℝ) * TInt' <
          (7 / 2 : ℝ) * C₁ * rMax ^ (2 / 5 : ℝ) + (1 / 2 : ℝ) * Φ ^ 2 / rMax ^ 2 →
        ∀ z ∈ Icc 0 1, rMin ≤ S.ρ₁ z ∧ S.ρ₁ z ≤ rMax) ∧
      (∀ {rMin rMax : ℝ}, 0 < rMin → rMin < rMax →
        (5 / 7 : ℝ) * Φ ^ 2 < rMin ^ (12 / 5 : ℝ) →
        (7 / 2 : ℝ) * rMin ^ (2 / 5 : ℝ) + (1 / 2 : ℝ) * Φ ^ 2 / rMin ^ 2 < (7 / 2 : ℝ) →
        (7 / 2 : ℝ) + g' <
          (7 / 2 : ℝ) * rMax ^ (2 / 5 : ℝ) + (1 / 2 : ℝ) * Φ ^ 2 / rMax ^ 2 →
        ∀ z ∈ Icc 0 1, rMin ≤ S.ρ₂ z ∧ S.ρ₂ z ≤ rMax) := by
  have hp_pos : 0 < pInt := by positivity
  have hT_pos : 0 < TInt' := by positivity
  have hΦ_sq' : Φ ^ 2 = phiSqFn g' pInt := hΦ_sq
  have hbc' : bcMismatch TInt' g' pInt = 0 := by rw [bcMismatch, ← hΦ_sq']; exact hbc
  let C₁ : ℝ := pInt ^ (-(2 / 5 : ℝ)) * TInt' ^ (7 / 5 : ℝ)
  let ρ₁End : ℝ := pInt ^ (2 / 7 : ℝ) / TInt'
  obtain ⟨hC₁_pos, hcrit1_lt, hE1_end⟩ :=
    isoEnergy_crit_lt_tube1 hT hp_gt1 hbc' hΦ_sq' hΦ_bnd1 hsub
  let ρ₂End : ℝ := pInt ^ (5 / 7 : ℝ)
  obtain ⟨hcrit2_lt, hE2_crit, hE2_end⟩ :=
    isoEnergy_crit_lt_tube2 hp_gt1 hΦ_pos hΦ_sq' hΦ_bnd3
  have hC₂_pos : (0 : ℝ) < 1 := one_pos
  let ρ₁ : ℝ → ℝ := fun z ↦ isoDensityInv hC₁_pos hΦ_pos ((7 / 2 : ℝ) * TInt' - g' * z)
  let ρ₂ : ℝ → ℝ := fun z ↦ isoDensityInv hC₂_pos hΦ_pos ((7 / 2 : ℝ) + g' - g' * z)
  let S : DimlessState :=
    { T₁ := fun z ↦ C₁ * (ρ₁ z) ^ (2 / 5 : ℝ)
      T₂ := fun z ↦ 1 * (ρ₂ z) ^ (2 / 5 : ℝ)
      ρ₁ := ρ₁
      ρ₂ := ρ₂
      p₁ := fun z ↦ C₁ * (ρ₁ z) ^ (7 / 5 : ℝ)
      p₂ := fun z ↦ 1 * (ρ₂ z) ^ (7 / 5 : ℝ)
      Φ := Φ
      pInt := pInt }
  have hE1_crit : isoEnergy C₁ Φ (isoCritDensity C₁ Φ) < (7 / 2 : ℝ) * TInt' - g' := by
    rw [← hE1_end]
    exact strictMonoOn_isoEnergy hC₁_pos hΦ_pos self_mem_Ici hcrit1_lt.le hcrit1_lt
  have hE1_gt : ∀ z ∈ Icc (0 : ℝ) 1,
      isoEnergy C₁ Φ (isoCritDensity C₁ Φ) < (7 / 2 : ℝ) * TInt' - g' * z := fun z hz ↦ by
    have hle : (7 / 2 : ℝ) * TInt' - g' ≤ (7 / 2 : ℝ) * TInt' - g' * z := by nlinarith [hz.2]
    exact lt_of_lt_of_le hE1_crit hle
  have hE2_gt : ∀ z ∈ Icc (0 : ℝ) 1,
      isoEnergy 1 Φ (isoCritDensity 1 Φ) < (7 / 2 : ℝ) + g' - g' * z := fun z hz ↦ by
    have hle : (7 / 2 : ℝ) ≤ (7 / 2 : ℝ) + g' - g' * z := by nlinarith [hz.2]
    exact lt_of_lt_of_le hE2_crit hle
  have hprof1 : ∀ z ∈ Icc (0 : ℝ) 1,
      0 < S.ρ₁ z ∧ 0 < S.p₁ z ∧ 0 < S.T₁ z ∧ S.p₁ z = S.T₁ z * S.ρ₁ z ∧
        HasDerivAt (fun x ↦ S.p₁ x + S.Φ ^ 2 / S.ρ₁ x) (-S.ρ₁ z * g') z ∧
        HasDerivAt (fun x ↦ (7 / 2 : ℝ) * S.T₁ x + (1 / 2 : ℝ) * (S.Φ / S.ρ₁ x) ^ 2)
          (-g') z := fun z hz ↦ hasDerivAt_isoProfile hC₁_pos hΦ_pos (hE1_gt z hz)
  have hprof2 : ∀ z ∈ Icc (0 : ℝ) 1,
      0 < S.ρ₂ z ∧ 0 < S.p₂ z ∧ 0 < S.T₂ z ∧ S.p₂ z = S.T₂ z * S.ρ₂ z ∧
        HasDerivAt (fun x ↦ S.p₂ x + S.Φ ^ 2 / S.ρ₂ x) (-S.ρ₂ z * g') z ∧
        HasDerivAt (fun x ↦ (7 / 2 : ℝ) * S.T₂ x + (1 / 2 : ℝ) * (S.Φ / S.ρ₂ x) ^ 2)
          (-g') z := fun z hz ↦ hasDerivAt_isoProfile hC₂_pos hΦ_pos (hE2_gt z hz)
  have hreg : S.IsRegular := by
    rw [DimlessState.isRegular_iff]
    refine ⟨hΦ_pos, hp_pos, fun z hz ↦ ?_⟩
    obtain ⟨hρ1, hp1, hT1, _⟩ := hprof1 z hz
    obtain ⟨hρ2, hp2, hT2, _⟩ := hprof2 z hz
    exact ⟨hT1, hT2, hρ1, hρ2, hp1, hp2⟩
  have hode : IsDimlessODE { TInt' := TInt', g' := g', σ' := 0 } S := by
    rw [isDimlessODE_def]
    intro z hz
    obtain ⟨_, _, _, heos1, hmom1, hen1⟩ := hprof1 z hz
    obtain ⟨_, _, _, heos2, hmom2, hen2⟩ := hprof2 z hz
    refine ⟨heos1, heos2, hmom1.hasDerivWithinAt, hmom2.hasDerivWithinAt, ?_, ?_⟩
    · simpa using hen1.hasDerivWithinAt
    · simpa using hen2.hasDerivWithinAt
  have hbc_sol : HasDimlessBC { TInt' := TInt', g' := g', σ' := 0 } S := by
    rw [hasDimlessBC_def]
    have hρ1_0 : ρ₁ 0 = isoDensityInv hC₁_pos hΦ_pos ((7 / 2 : ℝ) * TInt') := by
      dsimp [ρ₁]; ring_nf
    have hρ1_1 : ρ₁ 1 = ρ₁End := by
      have heq : ρ₁ 1 = isoDensityInv hC₁_pos hΦ_pos (isoEnergy C₁ Φ ρ₁End) := by
        dsimp [ρ₁]; rw [mul_one, hE1_end]
      rw [heq]
      exact isoDensityInv_isoEnergy hC₁_pos hΦ_pos hcrit1_lt
    have hρ2_0 : ρ₂ 0 = ρ₂End := by
      have heq : ρ₂ 0 = isoDensityInv hC₂_pos hΦ_pos (isoEnergy 1 Φ ρ₂End) := by
        dsimp [ρ₂]; rw [mul_zero, sub_zero, hE2_end]
      rw [heq]
      exact isoDensityInv_isoEnergy hC₂_pos hΦ_pos hcrit2_lt
    have hρ2_1 : ρ₂ 1 = isoDensityInv hC₂_pos hΦ_pos (7 / 2 : ℝ) := by
      dsimp [ρ₂]; ring_nf
    have hρ1_0_pos : 0 < S.ρ₁ 0 := (hprof1 0 ⟨le_rfl, zero_le_one⟩).1
    have hρ2_1_pos : 0 < S.ρ₂ 1 := (hprof2 1 ⟨zero_le_one, le_rfl⟩).1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hE0 : isoEnergy C₁ Φ (S.ρ₁ 0) = (7 / 2 : ℝ) * TInt' := by
        change isoEnergy C₁ Φ (ρ₁ 0) = _
        rw [hρ1_0]
        exact isoEnergy_isoDensityInv hC₁_pos hΦ_pos (by simpa using hE1_gt 0 ⟨le_rfl, zero_le_one⟩)
      calc
        (7 / 2 : ℝ) * S.T₁ 0 + (1 / 2 : ℝ) * (S.Φ / S.ρ₁ 0) ^ 2
            = isoEnergy C₁ Φ (S.ρ₁ 0) := by dsimp only [S]; rw [isoEnergy]; ring
        _ = (7 / 2 : ℝ) * TInt' := hE0
    · dsimp only [S]
      rw [diatomicGamma_eq]
      have hpow1 : (ρ₁ 0 ^ (7 / 5 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hρ1_0_pos _).ne'
      rw [mul_div_cancel_right₀ _ hpow1, Real.div_rpow hp_pos.le hT_pos.le]
      have hrhs : pInt / (pInt ^ (7 / 5 : ℝ) / TInt' ^ (7 / 5 : ℝ)) =
          (pInt ^ (1 : ℝ) / pInt ^ (7 / 5 : ℝ)) * TInt' ^ (7 / 5 : ℝ) := by
        rw [Real.rpow_one]
        field_simp [(Real.rpow_pos_of_pos hT_pos _).ne',
          (Real.rpow_pos_of_pos hp_pos _).ne']
      rw [hrhs, ← Real.rpow_sub hp_pos, show (1 : ℝ) - (7 / 5 : ℝ) = -(2 / 5 : ℝ) by norm_num]
    · have hE1 : isoEnergy 1 Φ (S.ρ₂ 1) = 7 / 2 := by
        change isoEnergy 1 Φ (ρ₂ 1) = _
        rw [hρ2_1]
        exact isoEnergy_isoDensityInv hC₂_pos hΦ_pos (by simpa using hE2_gt 1 ⟨zero_le_one, le_rfl⟩)
      calc
        (7 / 2 : ℝ) * S.T₂ 1 + (1 / 2 : ℝ) * (S.Φ / S.ρ₂ 1) ^ 2
            = isoEnergy 1 Φ (S.ρ₂ 1) := by dsimp only [S]; rw [isoEnergy]; ring
        _ = 7 / 2 := hE1
    · dsimp only [S]
      rw [diatomicGamma_eq, one_mul]
      exact div_self (Real.rpow_pos_of_pos hρ2_1_pos _).ne'
    · dsimp only [S]
      rw [hρ1_1]
      dsimp [C₁, ρ₁End]
      rw [Real.div_rpow (Real.rpow_pos_of_pos hp_pos _).le hT_pos.le,
        ← Real.rpow_mul hp_pos.le]
      have hexp : (2 / 7 : ℝ) * (7 / 5 : ℝ) = 2 / 5 := by norm_num
      rw [hexp]
      have hp_pow : pInt ^ (-(2 / 5 : ℝ)) * pInt ^ (2 / 5 : ℝ) = 1 := by
        rw [← Real.rpow_add hp_pos, neg_add_cancel, Real.rpow_zero]
      have hT_pow_ne : TInt' ^ (7 / 5 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hT_pos _).ne'
      calc
        pInt ^ (-(2 / 5 : ℝ)) * TInt' ^ (7 / 5 : ℝ) * (pInt ^ (2 / 5 : ℝ) / TInt' ^ (7 / 5 : ℝ))
            = (pInt ^ (-(2 / 5 : ℝ)) * pInt ^ (2 / 5 : ℝ)) *
                (TInt' ^ (7 / 5 : ℝ) / TInt' ^ (7 / 5 : ℝ)) := by ring
        _ = 1 := by rw [hp_pow, div_self hT_pow_ne, mul_one]
    · dsimp only [S]
      rw [hρ2_0, one_mul]
      dsimp [ρ₂End]
      rw [← Real.rpow_mul hp_pos.le, show (5 / 7 : ℝ) * (7 / 5 : ℝ) = 1 by norm_num, Real.rpow_one]
  have hcont_ρ₁ : ContinuousOn S.ρ₁ (Icc 0 1) := fun z hz ↦ by
    have hlin : ContinuousWithinAt (fun x : ℝ ↦ (7 / 2 : ℝ) * TInt' - g' * x) (Icc 0 1) z :=
      (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).continuousWithinAt
    exact (continuousAt_isoDensityInv hC₁_pos hΦ_pos (hE1_gt z hz)).tendsto.comp hlin
  have hcont_ρ₂ : ContinuousOn S.ρ₂ (Icc 0 1) := fun z hz ↦ by
    have hlin : ContinuousWithinAt (fun x : ℝ ↦ (7 / 2 : ℝ) + g' - g' * x) (Icc 0 1) z :=
      (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).continuousWithinAt
    exact (continuousAt_isoDensityInv hC₂_pos hΦ_pos (hE2_gt z hz)).tendsto.comp hlin
  have hcont_T₁ : ContinuousOn S.T₁ (Icc 0 1) :=
    continuousOn_const.mul (hcont_ρ₁.rpow_const fun z hz ↦ Or.inl (hprof1 z hz).1.ne')
  have hcont_T₂ : ContinuousOn S.T₂ (Icc 0 1) :=
    continuousOn_const.mul (hcont_ρ₂.rpow_const fun z hz ↦ Or.inl (hprof2 z hz).1.ne')
  have hcont_p₁ : ContinuousOn S.p₁ (Icc 0 1) :=
    continuousOn_const.mul (hcont_ρ₁.rpow_const fun z hz ↦ Or.inl (hprof1 z hz).1.ne')
  have hcont_p₂ : ContinuousOn S.p₂ (Icc 0 1) :=
    continuousOn_const.mul (hcont_ρ₂.rpow_const fun z hz ↦ Or.inl (hprof2 z hz).1.ne')
  refine ⟨S, rfl, rfl, (isDimlessSolution_iff).mpr ⟨hreg, hode, hbc_sol⟩,
    hcont_T₁, hcont_T₂, hcont_ρ₁, hcont_ρ₂, hcont_p₁, hcont_p₂, fun z hz ↦ ?_,
    fun hrMin hrLt hc1 hlo1 hhi1 z hz ↦ ?_, fun hrMin hrLt hc2 hlo2 hhi2 z hz ↦ ?_⟩
  · have hE1_eq : isoEnergy C₁ Φ (S.ρ₁ z) = (7 / 2 : ℝ) * TInt' - g' * z :=
      isoEnergy_isoDensityInv hC₁_pos hΦ_pos (hE1_gt z hz)
    have hE2_eq : isoEnergy 1 Φ (S.ρ₂ z) = (7 / 2 : ℝ) + g' - g' * z :=
      isoEnergy_isoDensityInv hC₂_pos hΦ_pos (hE2_gt z hz)
    refine ⟨rfl, rfl, ?_, one_mul _, one_mul _, ?_⟩
    · rw [← hE1_eq, isoEnergy]; dsimp [S]; ring
    · rw [← hE2_eq, isoEnergy]; dsimp [S]; ring
  · exact isoDensityInv_mem_Icc hC₁_pos hΦ_pos hrMin hrLt hc1 (hE1_gt z hz)
      (by rw [isoEnergy]; linarith [mul_le_of_le_one_right hg.le hz.2])
      (by rw [isoEnergy]; linarith [mul_nonneg hg.le hz.1])
  · exact isoDensityInv_mem_Icc hC₂_pos hΦ_pos hrMin hrLt (by simpa [div_one] using hc2)
      (hE2_gt z hz)
      (by rw [isoEnergy, mul_one]; linarith [mul_le_of_le_one_right hg.le hz.2])
      (by rw [isoEnergy, mul_one]; linarith [mul_nonneg hg.le hz.1])

/-- Constructive existence of an exact, regular solution to the dimensionless boundary-value
problem `IsDimlessSolution` in the insulating regime $\sigma' = 0$ whenever
$1 < T_{\mathrm{int}}'$, $0 < g' < \frac{7}{2}(T_{\mathrm{int}}' - 1)$, and the subsonic margin
$\frac{10}{7} g' (1 + \frac{2}{7} g')^5 T_{\mathrm{int}}' < 1$ holds. -/
theorem exists_isDimlessSolution_zeroSigma {TInt' g' : ℝ}
    (hT : 1 < TInt') (hg : 0 < g') (hpow : g' < (7 / 2 : ℝ) * (TInt' - 1))
    (hsub : (10 / 7 : ℝ) * g' * (1 + (2 / 7 : ℝ) * g') ^ 5 * TInt' < 1) :
    ∃ S : DimlessState, IsDimlessSolution { TInt' := TInt', g' := g', σ' := 0 } S := by
  obtain ⟨pInt, Φ, hp_gt1, _, hΦ_pos, hΦ_sq, hbc, hΦ_bnd1, hΦ_bnd3⟩ :=
    solve_zeroSigma_bc hT hg hpow hsub
  have hΦ_sq' : Φ ^ 2 = pInt ^ (10 / 7 : ℝ) * (7 + 2 * g' - 7 * pInt ^ (2 / 7 : ℝ)) := hΦ_sq
  have hbc' : (7 / 2 : ℝ) * TInt' * pInt ^ (-(2 / 7 : ℝ)) +
      (1 / 2 : ℝ) * Φ ^ 2 * pInt ^ (-(4 / 7 : ℝ)) * TInt' ^ 2 -
      ((7 / 2 : ℝ) * TInt' - g') = 0 := by
    rw [bcMismatch, ← hΦ_sq] at hbc
    exact hbc
  obtain ⟨S, -, -, hsol, -⟩ :=
    exists_zeroSigmaState_of_bc hT hg hp_gt1 hΦ_pos hΦ_sq' hbc' hΦ_bnd1 hΦ_bnd3 hsub
  exact ⟨S, hsol⟩

/-- Existence of an exact dimensionless insulating ($\sigma' = 0$) solution at the realistic
parameters $(T_{\mathrm{int}}', g')$ of `realisticDimlessParams`. -/
theorem exists_isDimlessSolution_realistic_zeroSigma :
    ∃ S : DimlessState,
      IsDimlessSolution
        { TInt' := realisticDimlessParams.TInt'
          g' := realisticDimlessParams.g'
          σ' := 0 } S := by
  have hT : realisticDimlessParams.TInt' = 1.0732 := rfl
  have hg : realisticDimlessParams.g' = 1.2471e-4 := rfl
  rw [hT, hg]
  exact exists_isDimlessSolution_zeroSigma (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Existence of an exact dimensionless insulating ($\sigma' = 0$) solution at the high
stress-test parameters $(T_{\mathrm{int}}', g')$ of `stressTestDimlessParams`. -/
theorem exists_isDimlessSolution_stressTest_zeroSigma :
    ∃ S : DimlessState,
      IsDimlessSolution
        { TInt' := stressTestDimlessParams.TInt'
          g' := stressTestDimlessParams.g'
          σ' := 0 } S := by
  have hT : stressTestDimlessParams.TInt' = 4 := rfl
  have hg : stressTestDimlessParams.g' = 0.0125 := rfl
  rw [hT, hg]
  exact exists_isDimlessSolution_zeroSigma (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The insulating variant `{ realisticPhysicalParams with σ := 0 }` satisfies
`ExchangerParams.IsAdmissible`. -/
theorem realisticPhysicalParams_zeroSigma_isAdmissible :
    ({ realisticPhysicalParams with σ := 0 } : ExchangerParams).IsAdmissible := by
  have hadm := realisticPhysicalParams_isAdmissible
  rw [ExchangerParams.isAdmissible_iff] at hadm ⊢
  rcases hadm with ⟨h1, h2, h3, h4, h5, h6, _, h8, h9, h10, h11, h12, h13⟩
  exact ⟨h1, h2, h3, h4, h5, h6, le_rfl, h8, h9, h10, h11, h12, h13⟩

/-- Full joint non-vacuity of the physical boundary-value problem: for realistic dry-air
parameters with $\sigma = 0$, there exists a regular `ExchangerState` satisfying
`IsFullConservationSolution`, `HasInflowBernoulliBC`, and `HasOutflowPressureBC`. -/
theorem exists_isPhysicalSolution_realistic_zeroSigma :
    let P : ExchangerParams := { realisticPhysicalParams with σ := 0 }
    ∃ S : ExchangerState,
      S.IsRegular P ∧ IsFullConservationSolution P S ∧
        HasInflowBernoulliBC P S ∧ HasOutflowPressureBC P S := by
  intro P
  have hP : P.IsAdmissible := realisticPhysicalParams_zeroSigma_isAdmissible
  have hp0 : P.p0 = P.pExt := rfl
  have hT_eq : P.toDimensionless.TInt' = 293.15 / 273.15 := rfl
  have hg_eq : P.toDimensionless.g' =
      9.80665 * 1 / (8.314462618 * 273.15 / 0.0289647) := rfl
  have hσ_eq : P.toDimensionless.σ' = 0 := by simp [P]
  have hdim_eq : P.toDimensionless =
      { TInt' := P.toDimensionless.TInt', g' := P.toDimensionless.g', σ' := 0 } := by
    ext <;> first | rfl | exact hσ_eq
  have hT : 1 < P.toDimensionless.TInt' := by
    rw [hT_eq]; norm_num
  have hg : 0 < P.toDimensionless.g' := by
    rw [hg_eq]; norm_num
  have hpow : P.toDimensionless.g' < (7 / 2 : ℝ) * (P.toDimensionless.TInt' - 1) := by
    rw [hT_eq, hg_eq]; norm_num
  have hsub : (10 / 7 : ℝ) * P.toDimensionless.g' *
      (1 + (2 / 7 : ℝ) * P.toDimensionless.g') ^ 5 * P.toDimensionless.TInt' < 1 := by
    rw [hT_eq, hg_eq]; norm_num
  obtain ⟨S', hS'⟩ := exists_isDimlessSolution_zeroSigma hT hg hpow hsub
  rw [← hdim_eq] at hS'
  exact ⟨S'.toPhysical P, (isPhysicalSolution_toPhysical_iff hP hp0).mp hS'⟩

/-- Strengthened physical existence witness combining
`exists_isPhysicalSolution_realistic_zeroSigma` with the Appendix dissipation conclusions: the
constructed realistic insulating solution has strictly positive `outflowKineticDissipationPower`
and tube 1 exit total-head excess equal to `zeroHeatSpecificPower P > 0`. -/
theorem exists_isPhysicalSolution_realistic_zeroSigma_dissipative :
    let P : ExchangerParams := { realisticPhysicalParams with σ := 0 }
    ∃ S : ExchangerState,
      S.IsRegular P ∧ IsFullConservationSolution P S ∧
        HasInflowBernoulliBC P S ∧ HasOutflowPressureBC P S ∧
        0 < outflowKineticDissipationPower P S ∧
        adiabaticTotalHead1 P S P.H - ((7 / 2 : ℝ) * (P.R * P.TExt / P.m) + P.g * P.H) =
          zeroHeatSpecificPower P ∧
        0 < zeroHeatSpecificPower P := by
  intro P
  obtain ⟨S, hreg, hfull, hbc1, hbc2⟩ := exists_isPhysicalSolution_realistic_zeroSigma
  have hP : P.IsAdmissible := realisticPhysicalParams_zeroSigma_isAdmissible
  have hred : IsReducedFluxSolution P S :=
    (isFullConservationSolution_iff_isReducedFluxSolution hP hreg).mp hfull
  have hkin : 0 < outflowKineticDissipationPower P S := outflowKineticDissipationPower_pos hP hreg
  have hex : adiabaticTotalHead1 P S P.H - ((7 / 2 : ℝ) * (P.R * P.TExt / P.m) + P.g * P.H) =
      zeroHeatSpecificPower P :=
    outflowTotalHeadExcess1_eq_zeroHeat_of_zero_sigma hP hreg rfl hred hbc1
  have hzpos : 0 < zeroHeatSpecificPower P := by
    simpa [zeroHeatSpecificPower_apply, P] using zeroHeatSpecificPower_realisticPhysicalParams_pos
  exact ⟨S, hreg, hfull, hbc1, hbc2, hkin, hex, hzpos⟩

end InsulatingExactSolution

end Papers.arxiv_2605_15409
