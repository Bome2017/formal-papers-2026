module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lidia Gargyants, Anna Konovalova, Olga
   Rozanova, "Internal free boundary problem for cold plasma equations", arXiv:2602.03463 (v1),
   https://arxiv.org/abs/2602.03463. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_03463.ColdPlasmaCharacteristics

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Construction of Rarefaction Waves for Cold Plasma Equations

This module formalizes the centered affine rarefaction wave construction and interior switching
analysis of Lidia Gargyants, Anna Konovalova, and Olga Rozanova, *Internal free boundary problem
for cold plasma equations* (`arXiv:2602.03463v1`), under standard Lean axioms.

## Main declarations

* **Centered affine rarefaction coefficients**: `rarefactionParamB`, `rarefactionDenom`,
  `rarefactionA`, `rarefactionC`, `rarefactionB`, `rarefactionD`, together with the half-angle
  tangent identity `rarefactionParamB_eq_tan_half`, endpoint denominator vanishing
  `rarefactionDenom_zero_left` and `rarefactionDenom_zero_right`, the Riccati/linear ODE system
  `rarefactionA_hasDerivAt`, `rarefactionC_hasDerivAt`, `rarefactionB_hasDerivAt`,
  `rarefactionD_hasDerivAt`, characteristic boundary matching `rarefactionB_eq_sub` and
  `rarefactionD_eq_sub`, and classical PDE verification `affineRarefaction_pde` and
  `isReducedColdPlasmaSol_affineRarefaction`.
* **Two-sided rarefaction Rankine–Hugoniot system**: `IsTwoSidedRarefactionAdmissible`,
  `IsPrintedTwoSidedRarefactionAdmissible`, `twoSidedRarefactionMassRHS`,
  `twoSidedRarefactionEnergyRHS`, `printedTwoSidedRarefactionEnergyRHS`,
  `twoSidedRarefaction_rh_mass`, `twoSidedRarefaction_electricJump_hasDerivAt`,
  `twoSidedRarefaction_rh_energy_corrected`, `printed_phiR_sign_discrepancy`, and
  `printed_cmcp_background_jump_discrepancy`.
* **One-sided rarefaction Rankine–Hugoniot systems**: `IsRightUnperturbedAdmissible`,
  `IsLeftUnperturbedAdmissible`, `rightUnperturbedRarefaction_rh`, and
  `leftUnperturbedRarefaction_rh`.
* **Switching curves and concurrence**: `switchingCurvePsi1`, `switchingCurvePsi2Plus`,
  `switchingCurvePsi2Minus`, `switchingCurve_concurrence_right`, and
  `switchingCurve_concurrence_left`.

## Source correspondence

* `Riemann_Lida31_12.tex` (`arXiv:2602.03463v1`):
  * Centered affine rarefaction wave ansatz and coefficient ODEs (Section 4, lines 392–425):
    `rarefactionParamB`, `rarefactionParamB_eq_tan_half`, `rarefactionDenom`, `rarefactionA`,
    `rarefactionC`, `rarefactionB`, `rarefactionD`, `rarefactionA_hasDerivAt`,
    `rarefactionC_hasDerivAt`, `rarefactionB_eq_sub`, `rarefactionD_eq_sub`,
    `rarefactionB_hasDerivAt`, `rarefactionD_hasDerivAt`, `rarefactionVel`, `rarefactionElec`,
    `affineRarefaction_pde`, `isReducedColdPlasmaSol_affineRarefaction`.
  * Two-sided rarefaction admissibility `\eqref{cmcp}` and Rankine–Hugoniot system `\eqref{eR}`,
    `\eqref{PhiR}`, `\eqref{bc1}` (Section 4, lines 426–449): `IsTwoSidedRarefactionAdmissible`,
    `IsPrintedTwoSidedRarefactionAdmissible`, `twoSidedRarefactionMassRHS`,
    `twoSidedRarefactionEnergyRHS`, `printedTwoSidedRarefactionEnergyRHS`,
    `twoSidedRarefaction_rh_mass_algebraic`, `twoSidedRarefaction_rh_mass`,
    `twoSidedRarefaction_electricJump_hasDerivAt`, `twoSidedRarefaction_rh_energy_corrected`.
  * One-sided rarefaction admissibility `\eqref{cmcp1}`, `\eqref{cmcp2}` and Rankine–Hugoniot
    systems `\eqref{PhiR1}`, `\eqref{PhiR2}` (Section 4, lines 452–507):
    `IsRightUnperturbedAdmissible`, `IsLeftUnperturbedAdmissible`,
    `rightUnperturbedRarefactionMassRHS`, `rightUnperturbedRarefactionEnergyRHS`,
    `rightUnperturbedRarefaction_rh`, `leftUnperturbedRarefactionMassRHS`,
    `leftUnperturbedRarefactionEnergyRHS`, `leftUnperturbedRarefaction_rh`.
  * Switching curves `\Psi_1`, `\Psi_2^+`, `\Psi_2^-` and triple intersection at switching points
    (Section 4.1, lines 508–518): `switchingCurvePsi1`, `switchingCurvePsi2Plus`,
    `switchingCurvePsi2Minus`, `switchingCurve_concurrence_right`,
    `switchingCurve_concurrence_left`.

## Formalization Notes

1. In `\eqref{PhiR}` (Section 4, line 435 of `arXiv:2602.03463v1`), expanding
   `-[\hat{\rho}(a\Phi + b)^3]` yields four negative signs
   `-[(n-c)a^3]\Phi^3 - 3[(n-c)a^2 b]\Phi^2 - 3[(n-c)a b^2]\Phi - [(n-c)b^3]`, whereas the
   printed formula carries `+` signs in front of `3[(n-c)a^2 b]\Phi^2` and `[(n-c)b^3]`. Both the
   repaired identity (`twoSidedRarefaction_rh_energy_corrected`) and a blow-up-free rarefaction
   counterexample (`printed_phiR_sign_discrepancy`, with `n_- = 9`, `n_+ = 1`, `V_-^0 = 0`,
   `E_-^0 = 9`, `V_+^0 = 1`, `E_+^0 = 2`, minimal intersection time `T_* = \pi / 2`, smooth
   conjugation trajectory `\Phi(s) = (3/4) x_-(s) + (1/4) x_+(s)`, and `t = \arccos(4/5)` where
   both `IsTwoSidedRarefactionAdmissible` and `IsPrintedTwoSidedRarefactionAdmissible` hold) are
   formalized below.
2. In `\eqref{cmcp}` (Section 4, line 428 of `arXiv:2602.03463v1`), non-negativity of the singular
   mass amplitude solving `\eqref{eR}` from `\Phi(0) = \Phi_0` with `e(0) = -[E]^0` is written as
   `c_-(t)\Phi(t) + d_-(t) \ge c_+(t)\Phi(t) + d_+(t)` without the background-density jump term
   `(n_+ - n_-)(\Phi(t) - \Phi_0)` from `\eqref{ee}`. Both the exact mass integral
   (`twoSidedRarefaction_rh_mass`), the electric-jump derivative comparison
   (`twoSidedRarefaction_electricJump_hasDerivAt`), and a blow-up-free rarefaction counterexample
   on the same `(0, \pi / 2)` system evaluated at `t = \arccos(3/5)` where `e(t) > 0` while
   `\eqref{cmcp}` fails (`printed_cmcp_background_jump_discrepancy`) are formalized below.
-/

@[expose] public section

namespace Papers.arxiv_2602_03463

open Filter Set Topology

noncomputable section

/-! ### Centered Affine Rarefaction Wave Coefficients -/

/-- The blow-up parameter `B_±` for a centered affine rarefaction wave on `(0, T_*)`, defined by
`(1 - \cos(\sqrt{n} T_*)) / \sin(\sqrt{n} T_*)` when `\sin(\sqrt{n} T_*) \ne 0` and `0` in the
limiting case `\sin(\sqrt{n} T_*) = 0`. -/
def rarefactionParamB (n T_star : ℝ) : ℝ :=
  if Real.sin (Real.sqrt n * T_star) = 0 then 0
  else (1 - Real.cos (Real.sqrt n * T_star)) / Real.sin (Real.sqrt n * T_star)

theorem rarefactionParamB_def (n T_star : ℝ) :
    rarefactionParamB n T_star =
      if Real.sin (Real.sqrt n * T_star) = 0 then 0
      else (1 - Real.cos (Real.sqrt n * T_star)) / Real.sin (Real.sqrt n * T_star) :=
  rfl

/-- Half-angle tangent identity `B_± = \tan(\sqrt{n} T_* / 2)` whenever
`\cos(\sqrt{n} T_* / 2) \ne 0`. -/
theorem rarefactionParamB_eq_tan_half {n T_star : ℝ}
    (hcos : Real.cos (Real.sqrt n * T_star / 2) ≠ 0) :
    rarefactionParamB n T_star = Real.tan (Real.sqrt n * T_star / 2) := by
  set θ := Real.sqrt n * T_star / 2
  have h2θ : Real.sqrt n * T_star = 2 * θ := by ring
  rw [rarefactionParamB_def, h2θ, Real.sin_two_mul, Real.cos_two_mul', Real.tan_eq_sin_div_cos]
  by_cases hsin : Real.sin θ = 0
  · simp [hsin]
  · have hsin2 : 2 * Real.sin θ * Real.cos θ ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero hsin) hcos
    rw [ite_eq_right_iff.mpr (fun h => absurd h hsin2)]
    field_simp [hsin, hcos]
    linarith [Real.sin_sq_add_cos_sq θ]

/-- Common denominator `B \sin(\sqrt{n} t) + \cos(\sqrt{n} t) - 1` of the centered affine
rarefaction wave coefficients `a_±(t), b_±(t), c_±(t), d_±(t)`. -/
def rarefactionDenom (n B t : ℝ) : ℝ :=
  B * Real.sin (Real.sqrt n * t) + Real.cos (Real.sqrt n * t) - 1

/-- Spatial velocity slope `a_±(t)` of the centered affine rarefaction wave. -/
def rarefactionA (n B t : ℝ) : ℝ :=
  Real.sqrt n * (B * Real.cos (Real.sqrt n * t) - Real.sin (Real.sqrt n * t)) /
    rarefactionDenom n B t

/-- Spatial electric-field slope `c_±(t)` of the centered affine rarefaction wave. -/
def rarefactionC (n B t : ℝ) : ℝ :=
  n * (B * Real.sin (Real.sqrt n * t) + Real.cos (Real.sqrt n * t)) /
    rarefactionDenom n B t

/-- Velocity intercept `b_±(t)` of the centered affine rarefaction wave. -/
def rarefactionB (n B V₀ E₀ t : ℝ) : ℝ :=
  (B * E₀ - Real.sqrt n * V₀) * (Real.cos (Real.sqrt n * t) - 1) /
    (Real.sqrt n * rarefactionDenom n B t)

/-- Electric-field intercept `d_±(t)` of the centered affine rarefaction wave. -/
def rarefactionD (n B V₀ E₀ t : ℝ) : ℝ :=
  (B * E₀ - Real.sqrt n * V₀) * Real.sin (Real.sqrt n * t) /
    rarefactionDenom n B t

theorem rarefactionDenom_def (n B t : ℝ) :
    rarefactionDenom n B t =
      B * Real.sin (Real.sqrt n * t) + Real.cos (Real.sqrt n * t) - 1 :=
  rfl

theorem rarefactionA_def (n B t : ℝ) :
    rarefactionA n B t =
      Real.sqrt n * (B * Real.cos (Real.sqrt n * t) - Real.sin (Real.sqrt n * t)) /
        rarefactionDenom n B t :=
  rfl

theorem rarefactionC_def (n B t : ℝ) :
    rarefactionC n B t =
      n * (B * Real.sin (Real.sqrt n * t) + Real.cos (Real.sqrt n * t)) /
        rarefactionDenom n B t :=
  rfl

theorem rarefactionB_def (n B V₀ E₀ t : ℝ) :
    rarefactionB n B V₀ E₀ t =
      (B * E₀ - Real.sqrt n * V₀) * (Real.cos (Real.sqrt n * t) - 1) /
        (Real.sqrt n * rarefactionDenom n B t) :=
  rfl

theorem rarefactionD_def (n B V₀ E₀ t : ℝ) :
    rarefactionD n B V₀ E₀ t =
      (B * E₀ - Real.sqrt n * V₀) * Real.sin (Real.sqrt n * t) /
        rarefactionDenom n B t :=
  rfl

/-- Continuity of `rarefactionDenom n B` as a function of time. -/
@[fun_prop]
theorem continuous_rarefactionDenom (n B : ℝ) : Continuous (rarefactionDenom n B) := by
  unfold rarefactionDenom
  fun_prop

/-- The rarefaction denominator vanishes at the initial time `t = 0`. -/
theorem rarefactionDenom_zero_left (n B : ℝ) : rarefactionDenom n B 0 = 0 := by
  simp [rarefactionDenom]

/-- When `B = rarefactionParamB n T_*` and either `\sin(\sqrt{n} T_*) \ne 0` or
`\cos(\sqrt{n} T_*) = 1`, the rarefaction denominator vanishes at `t = T_*`, causing
`a_±(t), c_±(t)` to blow up as `t \to T_*`. -/
theorem rarefactionDenom_zero_right {n B T_star : ℝ} (hB : B = rarefactionParamB n T_star)
    (h : Real.sin (Real.sqrt n * T_star) ≠ 0 ∨ Real.cos (Real.sqrt n * T_star) = 1) :
    rarefactionDenom n B T_star = 0 := by
  rw [hB, rarefactionDenom_def, rarefactionParamB_def]
  rcases h with hsin | hcos
  · rw [ite_eq_right_iff.mpr (fun h0 => absurd h0 hsin)]
    field_simp [hsin]
    ring
  · by_cases hsin : Real.sin (Real.sqrt n * T_star) = 0
    · simp [hsin, hcos]
    · rw [ite_eq_right_iff.mpr (fun h0 => absurd h0 hsin)]
      field_simp [hsin]
      ring

/-- Derivative of the common denominator `rarefactionDenom n B`. -/
theorem rarefactionDenom_hasDerivAt (n B t : ℝ) :
    HasDerivAt (rarefactionDenom n B)
      (Real.sqrt n * (B * Real.cos (Real.sqrt n * t) - Real.sin (Real.sqrt n * t))) t := by
  have harg : HasDerivAt (fun s => Real.sqrt n * s) (Real.sqrt n) t := by
    simpa using (hasDerivAt_id t).const_mul (Real.sqrt n)
  have hsin := (Real.hasDerivAt_sin (Real.sqrt n * t)).comp t harg
  have hcos := (Real.hasDerivAt_cos (Real.sqrt n * t)).comp t harg
  have h := ((hsin.const_mul B).add hcos).sub_const 1
  refine h.congr_deriv ?_
  ring

/-- The coefficient `a_±(t)` solves the Riccati equation `\dot{a}_± = -a_±^2 - c_±`. -/
theorem rarefactionA_hasDerivAt {n B t : ℝ} (hn : 0 < n) (hD : rarefactionDenom n B t ≠ 0) :
    HasDerivAt (rarefactionA n B) (-rarefactionA n B t ^ 2 - rarefactionC n B t) t := by
  have hsq : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn.le
  have harg : HasDerivAt (fun s => Real.sqrt n * s) (Real.sqrt n) t := by
    simpa using (hasDerivAt_id t).const_mul (Real.sqrt n)
  have hsin := (Real.hasDerivAt_sin (Real.sqrt n * t)).comp t harg
  have hcos := (Real.hasDerivAt_cos (Real.sqrt n * t)).comp t harg
  have hnum : HasDerivAt
      (fun s => Real.sqrt n * (B * Real.cos (Real.sqrt n * s) - Real.sin (Real.sqrt n * s)))
      (Real.sqrt n * (B * (-Real.sin (Real.sqrt n * t) * Real.sqrt n) -
        Real.cos (Real.sqrt n * t) * Real.sqrt n)) t :=
    ((hcos.const_mul B).sub hsin).const_mul (Real.sqrt n)
  have hquot := hnum.div (rarefactionDenom_hasDerivAt n B t) hD
  refine hquot.congr_deriv ?_
  simp only [rarefactionA, rarefactionC, rarefactionDenom] at hD ⊢
  field_simp [hD]
  set ω := Real.sqrt n
  have hn_eq : n = ω ^ 2 := hsq.symm
  rw [hn_eq]
  ring

/-- The coefficient `c_±(t)` solves `\dot{c}_± = a_± (n_± - c_±)` wherever
`rarefactionDenom n B t ≠ 0` (which in particular forces `0 < n`). -/
theorem rarefactionC_hasDerivAt {n B t : ℝ} (hD : rarefactionDenom n B t ≠ 0) :
    HasDerivAt (rarefactionC n B) (rarefactionA n B t * (n - rarefactionC n B t)) t := by
  have harg : HasDerivAt (fun s => Real.sqrt n * s) (Real.sqrt n) t := by
    simpa using (hasDerivAt_id t).const_mul (Real.sqrt n)
  have hsin := (Real.hasDerivAt_sin (Real.sqrt n * t)).comp t harg
  have hcos := (Real.hasDerivAt_cos (Real.sqrt n * t)).comp t harg
  have hnum : HasDerivAt
      (fun s => n * (B * Real.sin (Real.sqrt n * s) + Real.cos (Real.sqrt n * s)))
      (n * (B * (Real.cos (Real.sqrt n * t) * Real.sqrt n) +
        -Real.sin (Real.sqrt n * t) * Real.sqrt n)) t :=
    ((hsin.const_mul B).add hcos).const_mul n
  have hquot := hnum.div (rarefactionDenom_hasDerivAt n B t) hD
  refine hquot.congr_deriv ?_
  simp only [rarefactionA, rarefactionC, rarefactionDenom] at hD ⊢
  field_simp [hD]
  ring

private theorem poly_rarefactionB_sub (ω B V₀ E₀ s c : ℝ) (hsc : s ^ 2 + c ^ 2 = 1) :
    (B * E₀ - ω * V₀) * (c - 1) * ω =
      (B * s + c - 1) * (-(E₀ * ω * s) + ω ^ 2 * V₀ * c) -
        ω * (B * c - s) * (V₀ * ω * s + E₀ * (c - 1)) := by
  have h1 : B * E₀ * ω * (s ^ 2 + c ^ 2) = B * E₀ * ω * 1 := by rw [hsc]
  have h2 : ω ^ 2 * V₀ * (s ^ 2 + c ^ 2) = ω ^ 2 * V₀ * 1 := by rw [hsc]
  linear_combination h1 - h2

/-- Continuity matching along the boundary characteristic `x = x_±(t)` expresses `b_±(t)` as
`V_±(t) - a_±(t) x_±(t)`. -/
theorem rarefactionB_eq_sub {n B V₀ E₀ t : ℝ} (hn : 0 < n) (hD : rarefactionDenom n B t ≠ 0) :
    rarefactionB n B V₀ E₀ t =
      charVelocity n V₀ E₀ t - rarefactionA n B t * charPosition n V₀ E₀ 0 t := by
  have hω : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn).ne'
  have hn0 : n ≠ 0 := hn.ne'
  have hsq : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn.le
  have hsc : Real.sin (Real.sqrt n * t) ^ 2 + Real.cos (Real.sqrt n * t) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq (Real.sqrt n * t)
  rw [rarefactionB_def, rarefactionA_def, charVelocity_def, charPosition_def, rarefactionDenom_def]
  rw [rarefactionDenom_def] at hD
  simp only [add_zero]
  field_simp [hω, hn0, hD]
  set ω := Real.sqrt n
  have hn_eq : n = ω ^ 2 := hsq.symm
  rw [hn_eq]
  linear_combination ω * poly_rarefactionB_sub ω B V₀ E₀ (Real.sin (ω * t)) (Real.cos (ω * t)) hsc

/-- Continuity matching along the boundary characteristic `x = x_±(t)` expresses `d_±(t)` as
`E_±(t) - c_±(t) x_±(t)`. -/
theorem rarefactionD_eq_sub {n B V₀ E₀ t : ℝ} (hn : 0 < n) (hD : rarefactionDenom n B t ≠ 0) :
    rarefactionD n B V₀ E₀ t =
      charField n V₀ E₀ t - rarefactionC n B t * charPosition n V₀ E₀ 0 t := by
  have hω : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn).ne'
  have hn0 : n ≠ 0 := hn.ne'
  have hsq : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn.le
  rw [rarefactionD_def, rarefactionC_def, charField_def, charPosition_def, rarefactionDenom_def]
  rw [rarefactionDenom_def] at hD
  simp only [add_zero]
  field_simp [hω, hn0, hD]
  set ω := Real.sqrt n
  have hn_eq : n = ω ^ 2 := hsq.symm
  rw [hn_eq]
  ring

/-- The intercept `b_±(t)` satisfies `\dot{b}_± = -a_± b_± - d_±`. -/
theorem rarefactionB_hasDerivAt {n B V₀ E₀ t : ℝ} (hn : 0 < n)
    (hD : rarefactionDenom n B t ≠ 0) :
    HasDerivAt (rarefactionB n B V₀ E₀)
      (-rarefactionA n B t * rarefactionB n B V₀ E₀ t - rarefactionD n B V₀ E₀ t) t := by
  have hopen : IsOpen {s | rarefactionDenom n B s ≠ 0} :=
    isOpen_ne_fun (continuous_rarefactionDenom n B) continuous_const
  have hev : ∀ᶠ s in nhds t,
      rarefactionB n B V₀ E₀ s =
        charVelocity n V₀ E₀ s - rarefactionA n B s * charPosition n V₀ E₀ 0 s := by
    filter_upwards [hopen.mem_nhds hD] with s hs
    exact rarefactionB_eq_sub hn hs
  obtain ⟨hV, _, hx⟩ := isCharacteristicCurve_char hn V₀ E₀ 0 t
  have hsub := hV.sub ((rarefactionA_hasDerivAt hn hD).mul hx)
  refine (hsub.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [rarefactionB_eq_sub hn hD, rarefactionD_eq_sub hn hD]
  ring

/-- The intercept `d_±(t)` satisfies `\dot{d}_± = b_± (n_± - c_±)`. -/
theorem rarefactionD_hasDerivAt {n B V₀ E₀ t : ℝ} (hn : 0 < n)
    (hD : rarefactionDenom n B t ≠ 0) :
    HasDerivAt (rarefactionD n B V₀ E₀)
      (rarefactionB n B V₀ E₀ t * (n - rarefactionC n B t)) t := by
  have hopen : IsOpen {s | rarefactionDenom n B s ≠ 0} :=
    isOpen_ne_fun (continuous_rarefactionDenom n B) continuous_const
  have hev : ∀ᶠ s in nhds t,
      rarefactionD n B V₀ E₀ s =
        charField n V₀ E₀ s - rarefactionC n B s * charPosition n V₀ E₀ 0 s := by
    filter_upwards [hopen.mem_nhds hD] with s hs
    exact rarefactionD_eq_sub hn hs
  obtain ⟨_, hE, hx⟩ := isCharacteristicCurve_char hn V₀ E₀ 0 t
  have hsub := hE.sub ((rarefactionC_hasDerivAt hD).mul hx)
  refine (hsub.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [rarefactionB_eq_sub hn hD]
  ring

/-! ### Affine Rarefaction Wave Fields and Cold Plasma PDE Verification -/

/-- Centered affine rarefaction velocity field `V^r(t, x) = a_±(t) x + b_±(t)`. -/
def rarefactionVel (n B V₀ E₀ t x : ℝ) : ℝ :=
  rarefactionA n B t * x + rarefactionB n B V₀ E₀ t

/-- Centered affine rarefaction electric field `E^r(t, x) = c_±(t) x + d_±(t)`. -/
def rarefactionElec (n B V₀ E₀ t x : ℝ) : ℝ :=
  rarefactionC n B t * x + rarefactionD n B V₀ E₀ t

theorem rarefactionVel_def (n B V₀ E₀ t x : ℝ) :
    rarefactionVel n B V₀ E₀ t x = rarefactionA n B t * x + rarefactionB n B V₀ E₀ t :=
  rfl

theorem rarefactionElec_def (n B V₀ E₀ t x : ℝ) :
    rarefactionElec n B V₀ E₀ t x = rarefactionC n B t * x + rarefactionD n B V₀ E₀ t :=
  rfl

/-- Time partial derivative of `V^r(t, x)`. -/
theorem rarefactionVel_hasDerivAt_time {n B V₀ E₀ t x : ℝ} (hn : 0 < n)
    (hD : rarefactionDenom n B t ≠ 0) :
    HasDerivAt (fun s => rarefactionVel n B V₀ E₀ s x)
      ((-rarefactionA n B t ^ 2 - rarefactionC n B t) * x +
        (-rarefactionA n B t * rarefactionB n B V₀ E₀ t - rarefactionD n B V₀ E₀ t)) t :=
  ((rarefactionA_hasDerivAt hn hD).mul_const x).add (rarefactionB_hasDerivAt hn hD)

/-- Space partial derivative of `V^r(t, x)`. -/
theorem rarefactionVel_hasDerivAt_space (n B V₀ E₀ t x : ℝ) :
    HasDerivAt (fun y => rarefactionVel n B V₀ E₀ t y) (rarefactionA n B t) x := by
  simpa [rarefactionVel] using ((hasDerivAt_id x).const_mul (rarefactionA n B t)).add_const
    (rarefactionB n B V₀ E₀ t)

/-- Time partial derivative of `E^r(t, x)`. -/
theorem rarefactionElec_hasDerivAt_time {n B V₀ E₀ t x : ℝ} (hn : 0 < n)
    (hD : rarefactionDenom n B t ≠ 0) :
    HasDerivAt (fun s => rarefactionElec n B V₀ E₀ s x)
      (rarefactionA n B t * (n - rarefactionC n B t) * x +
        rarefactionB n B V₀ E₀ t * (n - rarefactionC n B t)) t :=
  ((rarefactionC_hasDerivAt hD).mul_const x).add (rarefactionD_hasDerivAt hn hD)

/-- Space partial derivative of `E^r(t, x)`. -/
theorem rarefactionElec_hasDerivAt_space (n B V₀ E₀ t x : ℝ) :
    HasDerivAt (fun y => rarefactionElec n B V₀ E₀ t y) (rarefactionC n B t) x := by
  simpa [rarefactionElec] using ((hasDerivAt_id x).const_mul (rarefactionC n B t)).add_const
    (rarefactionD n B V₀ E₀ t)

/-- The centered affine rarefaction fields `(V^r, E^r)` solve the cold plasma system
`\partial_t E^r + V^r \partial_x E^r = n V^r`, `\partial_t V^r + V^r \partial_x V^r = -E^r`
classically wherever `rarefactionDenom n B t \ne 0`, and match `(V_±(t), E_±(t))` continuously
along the boundary characteristic `x = x_±(t)`. -/
theorem affineRarefaction_pde {n B V₀ E₀ t x : ℝ} (hn : 0 < n)
    (hD : rarefactionDenom n B t ≠ 0) :
    (deriv (fun s => rarefactionElec n B V₀ E₀ s x) t +
        rarefactionVel n B V₀ E₀ t x * deriv (fun y => rarefactionElec n B V₀ E₀ t y) x =
      n * rarefactionVel n B V₀ E₀ t x) ∧
    (deriv (fun s => rarefactionVel n B V₀ E₀ s x) t +
        rarefactionVel n B V₀ E₀ t x * deriv (fun y => rarefactionVel n B V₀ E₀ t y) x =
      -rarefactionElec n B V₀ E₀ t x) ∧
    rarefactionVel n B V₀ E₀ t (charPosition n V₀ E₀ 0 t) = charVelocity n V₀ E₀ t ∧
    rarefactionElec n B V₀ E₀ t (charPosition n V₀ E₀ 0 t) = charField n V₀ E₀ t := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [(rarefactionElec_hasDerivAt_time hn hD).deriv,
      (rarefactionElec_hasDerivAt_space n B V₀ E₀ t x).deriv]
    simp only [rarefactionVel]
    ring
  · rw [(rarefactionVel_hasDerivAt_time hn hD).deriv,
      (rarefactionVel_hasDerivAt_space n B V₀ E₀ t x).deriv]
    simp only [rarefactionVel, rarefactionElec]
    ring
  · simp only [rarefactionVel]
    rw [rarefactionB_eq_sub hn hD]
    ring
  · simp only [rarefactionElec]
    rw [rarefactionD_eq_sub hn hD]
    ring

/-- On the spacetime domain `{p : ℝ × ℝ | rarefactionDenom n B p.1 ≠ 0}`, `(rarefactionVel,
rarefactionElec)` forms a classical solution `IsReducedColdPlasmaSol` to the reduced cold plasma
system `E_t + V E_x = n V`, `V_t + V V_x = -E` with constant background density `n`. -/
theorem isReducedColdPlasmaSol_affineRarefaction {n B V₀ E₀ : ℝ} (hn : 0 < n) :
    IsReducedColdPlasmaSol (fun _ ↦ n)
      (rarefactionVel n B V₀ E₀) (rarefactionElec n B V₀ E₀)
      {p : ℝ × ℝ | rarefactionDenom n B p.1 ≠ 0} := by
  intro t x hD
  obtain ⟨hE, hV, _, _⟩ := affineRarefaction_pde (V₀ := V₀) (E₀ := E₀) (x := x) hn hD
  exact ⟨(rarefactionElec_hasDerivAt_time hn hD).differentiableAt,
    (rarefactionElec_hasDerivAt_space n B V₀ E₀ t x).differentiableAt,
    (rarefactionVel_hasDerivAt_time hn hD).differentiableAt,
    (rarefactionVel_hasDerivAt_space n B V₀ E₀ t x).differentiableAt, hE, hV⟩

/-! ### Two-Sided Rarefaction Rankine-Hugoniot System -/

/-- Repaired non-negativity condition
`0 ≤ (c_m * Φ + d_m) - (c_p * Φ + d_p) + (n_p - n_m) * (Φ - Φ₀)` for the integrated singular mass
amplitude across an interface separating two centered affine rarefaction waves. -/
def IsTwoSidedRarefactionAdmissible (n_m n_p c_m d_m c_p d_p Φ₀ Φ : ℝ) : Prop :=
  0 ≤ (c_m * Φ + d_m) - (c_p * Φ + d_p) + (n_p - n_m) * (Φ - Φ₀)

theorem isTwoSidedRarefactionAdmissible_def (n_m n_p c_m d_m c_p d_p Φ₀ Φ : ℝ) :
    IsTwoSidedRarefactionAdmissible n_m n_p c_m d_m c_p d_p Φ₀ Φ ↔
      0 ≤ (c_m * Φ + d_m) - (c_p * Φ + d_p) + (n_p - n_m) * (Φ - Φ₀) :=
  Iff.rfl

@[simp, grind =]
theorem isTwoSidedRarefactionAdmissible_iff (n_m n_p c_m d_m c_p d_p Φ₀ Φ : ℝ) :
    IsTwoSidedRarefactionAdmissible n_m n_p c_m d_m c_p d_p Φ₀ Φ ↔
      0 ≤ (c_m * Φ + d_m) - (c_p * Φ + d_p) + (n_p - n_m) * (Φ - Φ₀) :=
  Iff.rfl

/-- Electric-field jump inequality `c_m * Φ + d_m ≥ c_p * Φ + d_p` omitting the
background-density jump term `(n_p - n_m) * (Φ - Φ₀)` across an interface separating two centered
affine rarefaction waves. -/
def IsPrintedTwoSidedRarefactionAdmissible (c_m d_m c_p d_p Φ : ℝ) : Prop :=
  c_m * Φ + d_m ≥ c_p * Φ + d_p

theorem isPrintedTwoSidedRarefactionAdmissible_def (c_m d_m c_p d_p Φ : ℝ) :
    IsPrintedTwoSidedRarefactionAdmissible c_m d_m c_p d_p Φ ↔
      c_m * Φ + d_m ≥ c_p * Φ + d_p :=
  Iff.rfl

@[simp, grind =]
theorem isPrintedTwoSidedRarefactionAdmissible_iff (c_m d_m c_p d_p Φ : ℝ) :
    IsPrintedTwoSidedRarefactionAdmissible c_m d_m c_p d_p Φ ↔
      c_p * Φ + d_p ≤ c_m * Φ + d_m :=
  Iff.rfl

/-- Right-hand side `[n - c]\Phi' - [(n - c)a]\Phi - [(n - c)b]` of the two-sided rarefaction
Rankine–Hugoniot mass equation. -/
def twoSidedRarefactionMassRHS (n_m a_m b_m c_m n_p a_p b_p c_p Φ dΦ : ℝ) : ℝ :=
  ((n_p - c_p) - (n_m - c_m)) * dΦ -
    ((n_p - c_p) * a_p - (n_m - c_m) * a_m) * Φ -
    ((n_p - c_p) * b_p - (n_m - c_m) * b_m)

theorem twoSidedRarefactionMassRHS_def (n_m a_m b_m c_m n_p a_p b_p c_p Φ dΦ : ℝ) :
    twoSidedRarefactionMassRHS n_m a_m b_m c_m n_p a_p b_p c_p Φ dΦ =
      ((n_p - c_p) - (n_m - c_m)) * dΦ -
        ((n_p - c_p) * a_p - (n_m - c_m) * a_m) * Φ -
        ((n_p - c_p) * b_p - (n_m - c_m) * b_m) :=
  rfl

/-- Repaired right-hand side `2(-[\hat{\rho}V^3 / 2] + [(\hat{\rho}V^2 + E^2)/2]\Phi')` of the
two-sided rarefaction Rankine–Hugoniot energy equation. -/
def twoSidedRarefactionEnergyRHS (n_m a_m b_m c_m d_m n_p a_p b_p c_p d_p Φ dΦ : ℝ) : ℝ :=
  -((n_p - c_p) * a_p ^ 3 - (n_m - c_m) * a_m ^ 3) * Φ ^ 3 -
    3 * ((n_p - c_p) * a_p ^ 2 * b_p - (n_m - c_m) * a_m ^ 2 * b_m) * Φ ^ 2 -
    3 * ((n_p - c_p) * a_p * b_p ^ 2 - (n_m - c_m) * a_m * b_m ^ 2) * Φ -
    ((n_p - c_p) * b_p ^ 3 - (n_m - c_m) * b_m ^ 3) +
    (((n_p - c_p) * a_p ^ 2 + c_p ^ 2 - ((n_m - c_m) * a_m ^ 2 + c_m ^ 2)) * Φ ^ 2 +
      2 * ((n_p - c_p) * a_p * b_p + c_p * d_p - ((n_m - c_m) * a_m * b_m + c_m * d_m)) * Φ +
      ((n_p - c_p) * b_p ^ 2 + d_p ^ 2 - ((n_m - c_m) * b_m ^ 2 + d_m ^ 2))) * dΦ

theorem twoSidedRarefactionEnergyRHS_def
    (n_m a_m b_m c_m d_m n_p a_p b_p c_p d_p Φ dΦ : ℝ) :
    twoSidedRarefactionEnergyRHS n_m a_m b_m c_m d_m n_p a_p b_p c_p d_p Φ dΦ =
      -((n_p - c_p) * a_p ^ 3 - (n_m - c_m) * a_m ^ 3) * Φ ^ 3 -
        3 * ((n_p - c_p) * a_p ^ 2 * b_p - (n_m - c_m) * a_m ^ 2 * b_m) * Φ ^ 2 -
        3 * ((n_p - c_p) * a_p * b_p ^ 2 - (n_m - c_m) * a_m * b_m ^ 2) * Φ -
        ((n_p - c_p) * b_p ^ 3 - (n_m - c_m) * b_m ^ 3) +
        (((n_p - c_p) * a_p ^ 2 + c_p ^ 2 - ((n_m - c_m) * a_m ^ 2 + c_m ^ 2)) * Φ ^ 2 +
          2 * ((n_p - c_p) * a_p * b_p + c_p * d_p -
            ((n_m - c_m) * a_m * b_m + c_m * d_m)) * Φ +
          ((n_p - c_p) * b_p ^ 2 + d_p ^ 2 - ((n_m - c_m) * b_m ^ 2 + d_m ^ 2))) * dΦ :=
  rfl

/-- Printed cubic-quadratic polynomial for the doubled two-sided rarefaction Rankine–Hugoniot
energy right-hand side carrying `+` signs on the `3[(n - c) a^2 b] \Phi^2` and `[(n - c) b^3]`
terms. -/
def printedTwoSidedRarefactionEnergyRHS
    (n_m a_m b_m c_m d_m n_p a_p b_p c_p d_p Φ dΦ : ℝ) : ℝ :=
  -((n_p - c_p) * a_p ^ 3 - (n_m - c_m) * a_m ^ 3) * Φ ^ 3 +
    3 * ((n_p - c_p) * a_p ^ 2 * b_p - (n_m - c_m) * a_m ^ 2 * b_m) * Φ ^ 2 -
    3 * ((n_p - c_p) * a_p * b_p ^ 2 - (n_m - c_m) * a_m * b_m ^ 2) * Φ +
    ((n_p - c_p) * b_p ^ 3 - (n_m - c_m) * b_m ^ 3) +
    (((n_p - c_p) * a_p ^ 2 + c_p ^ 2 - ((n_m - c_m) * a_m ^ 2 + c_m ^ 2)) * Φ ^ 2 +
      2 * ((n_p - c_p) * a_p * b_p + c_p * d_p - ((n_m - c_m) * a_m * b_m + c_m * d_m)) * Φ +
      ((n_p - c_p) * b_p ^ 2 + d_p ^ 2 - ((n_m - c_m) * b_m ^ 2 + d_m ^ 2))) * dΦ

theorem printedTwoSidedRarefactionEnergyRHS_def
    (n_m a_m b_m c_m d_m n_p a_p b_p c_p d_p Φ dΦ : ℝ) :
    printedTwoSidedRarefactionEnergyRHS n_m a_m b_m c_m d_m n_p a_p b_p c_p d_p Φ dΦ =
      -((n_p - c_p) * a_p ^ 3 - (n_m - c_m) * a_m ^ 3) * Φ ^ 3 +
        3 * ((n_p - c_p) * a_p ^ 2 * b_p - (n_m - c_m) * a_m ^ 2 * b_m) * Φ ^ 2 -
        3 * ((n_p - c_p) * a_p * b_p ^ 2 - (n_m - c_m) * a_m * b_m ^ 2) * Φ +
        ((n_p - c_p) * b_p ^ 3 - (n_m - c_m) * b_m ^ 3) +
        (((n_p - c_p) * a_p ^ 2 + c_p ^ 2 - ((n_m - c_m) * a_m ^ 2 + c_m ^ 2)) * Φ ^ 2 +
          2 * ((n_p - c_p) * a_p * b_p + c_p * d_p -
            ((n_m - c_m) * a_m * b_m + c_m * d_m)) * Φ +
          ((n_p - c_p) * b_p ^ 2 + d_p ^ 2 - ((n_m - c_m) * b_m ^ 2 + d_m ^ 2))) * dΦ :=
  rfl

/-- Algebraic expansion of the Rankine–Hugoniot mass flux jump `-[\hat{\rho}V] + [\hat{\rho}]\Phi'`
for affine rarefaction states `\hat{\rho}_± = n_± - c_±` and `V_± = a_± \Phi + b_±`. -/
theorem twoSidedRarefaction_rh_mass_algebraic (n_m a_m b_m c_m n_p a_p b_p c_p Φ dΦ : ℝ) :
    -((n_p - c_p) * (a_p * Φ + b_p) - (n_m - c_m) * (a_m * Φ + b_m)) +
      ((n_p - c_p) - (n_m - c_m)) * dΦ =
    twoSidedRarefactionMassRHS n_m a_m b_m c_m n_p a_p b_p c_p Φ dΦ := by
  simp only [twoSidedRarefactionMassRHS]
  ring

/-- When `c_±, d_±` satisfy `\dot{c}_± = a_± (n_± - c_±)` and `\dot{d}_± = b_± (n_± - c_±)`,
the singular mass amplitude `e(t) = (c_-(t)\Phi(t) + d_-(t)) - (c_+(t)\Phi(t) + d_+(t)) +
(n_+ - n_-)(\Phi(t) - \Phi_0)` has derivative `twoSidedRarefactionMassRHS`. -/
theorem twoSidedRarefaction_rh_mass {n_m n_p Φ₀ t dΦ : ℝ}
    {a_m b_m c_m d_m a_p b_p c_p d_p Φ : ℝ → ℝ}
    (hc_m : HasDerivAt c_m (a_m t * (n_m - c_m t)) t)
    (hd_m : HasDerivAt d_m (b_m t * (n_m - c_m t)) t)
    (hc_p : HasDerivAt c_p (a_p t * (n_p - c_p t)) t)
    (hd_p : HasDerivAt d_p (b_p t * (n_p - c_p t)) t)
    (hΦ : HasDerivAt Φ dΦ t) :
    HasDerivAt
      (fun s => (c_m s * Φ s + d_m s) - (c_p s * Φ s + d_p s) + (n_p - n_m) * (Φ s - Φ₀))
      (twoSidedRarefactionMassRHS n_m (a_m t) (b_m t) (c_m t) n_p (a_p t) (b_p t) (c_p t)
        (Φ t) dΦ)
      t := by
  have h1 := ((hc_m.mul hΦ).add hd_m).sub ((hc_p.mul hΦ).add hd_p)
  have h2 := (hΦ.sub_const Φ₀).const_mul (n_p - n_m)
  refine (h1.add h2).congr_deriv ?_
  simp only [twoSidedRarefactionMassRHS]
  ring

/-- Without the `(n_+ - n_-)(\Phi(t) - \Phi_0)` term, the derivative of the electric jump
`e_{\mathrm{jump}}(t) = (c_-(t)\Phi(t) + d_-(t)) - (c_+(t)\Phi(t) + d_+(t))` differs from
`twoSidedRarefactionMassRHS` by `(n_+ - n_-) \Phi'(t)`. -/
theorem twoSidedRarefaction_electricJump_hasDerivAt {n_m n_p t dΦ : ℝ}
    {a_m b_m c_m d_m a_p b_p c_p d_p Φ : ℝ → ℝ}
    (hc_m : HasDerivAt c_m (a_m t * (n_m - c_m t)) t)
    (hd_m : HasDerivAt d_m (b_m t * (n_m - c_m t)) t)
    (hc_p : HasDerivAt c_p (a_p t * (n_p - c_p t)) t)
    (hd_p : HasDerivAt d_p (b_p t * (n_p - c_p t)) t)
    (hΦ : HasDerivAt Φ dΦ t) :
    HasDerivAt (fun s => (c_m s * Φ s + d_m s) - (c_p s * Φ s + d_p s))
      (twoSidedRarefactionMassRHS n_m (a_m t) (b_m t) (c_m t) n_p (a_p t) (b_p t) (c_p t)
        (Φ t) dΦ - (n_p - n_m) * dΦ) t := by
  have h := ((hc_m.mul hΦ).add hd_m).sub ((hc_p.mul hΦ).add hd_p)
  refine h.congr_deriv ?_
  simp only [twoSidedRarefactionMassRHS]
  ring

/-- Exact expansion of the doubled Rankine–Hugoniot energy right-hand side
`2(-[\hat{\rho}V^3 / 2] + [(\hat{\rho}V^2 + E^2)/2]\Phi')` for two-sided affine rarefaction
waves `\hat{\rho}_± = n_± - c_±`, `V_± = a_± \Phi + b_±`, `E_± = c_± \Phi + d_±`. -/
theorem twoSidedRarefaction_rh_energy_corrected
    (n_m a_m b_m c_m d_m n_p a_p b_p c_p d_p Φ dΦ : ℝ) :
    2 * (-(((n_p - c_p) * (a_p * Φ + b_p) ^ 3 / 2) -
        ((n_m - c_m) * (a_m * Φ + b_m) ^ 3 / 2)) +
      ((((n_p - c_p) * (a_p * Φ + b_p) ^ 2 + (c_p * Φ + d_p) ^ 2) / 2) -
        (((n_m - c_m) * (a_m * Φ + b_m) ^ 2 + (c_m * Φ + d_m) ^ 2) / 2)) * dΦ) =
    twoSidedRarefactionEnergyRHS n_m a_m b_m c_m d_m n_p a_p b_p c_p d_p Φ dΦ := by
  simp only [twoSidedRarefactionEnergyRHS]
  ring

private lemma sqrt_nine : Real.sqrt 9 = 3 := by
  rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma sin_three_mul (x : ℝ) :
    Real.sin (3 * x) = 3 * Real.sin x - 4 * Real.sin x ^ 3 := by
  have h : 3 * x = 2 * x + x := by ring
  rw [h, Real.sin_add, Real.sin_two_mul, Real.cos_two_mul']
  linear_combination 3 * Real.sin x * Real.sin_sq_add_cos_sq x

private lemma cos_three_mul (x : ℝ) :
    Real.cos (3 * x) = 4 * Real.cos x ^ 3 - 3 * Real.cos x := by
  have h : 3 * x = 2 * x + x := by ring
  rw [h, Real.cos_add, Real.sin_two_mul, Real.cos_two_mul']
  linear_combination -3 * Real.cos x * Real.sin_sq_add_cos_sq x

private lemma sin_three_mul_pi_div_two : Real.sin (3 * (Real.pi / 2)) = -1 := by
  rw [show 3 * (Real.pi / 2) = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
    Real.sin_pi_div_two]

private lemma cos_three_mul_pi_div_two : Real.cos (3 * (Real.pi / 2)) = 0 := by
  rw [show 3 * (Real.pi / 2) = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
    Real.cos_pi_div_two, neg_zero]

private lemma witness_paramB_left : rarefactionParamB 9 (Real.pi / 2) = -1 := by
  rw [rarefactionParamB_def, sqrt_nine, sin_three_mul_pi_div_two, cos_three_mul_pi_div_two]
  norm_num

private lemma witness_paramB_right : rarefactionParamB 1 (Real.pi / 2) = 1 := by
  rw [rarefactionParamB_def, Real.sqrt_one, one_mul, Real.sin_pi_div_two, Real.cos_pi_div_two]
  norm_num

private lemma witness_tan_half_spec {s : ℝ} (hs : s ∈ Set.Ioo 0 (Real.pi / 2)) :
    0 < Real.tan (s / 2) ∧ Real.tan (s / 2) < 1 ∧
      Real.sin s = 2 * Real.tan (s / 2) / (1 + Real.tan (s / 2) ^ 2) ∧
      Real.cos s = (1 - Real.tan (s / 2) ^ 2) / (1 + Real.tan (s / 2) ^ 2) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hs2_pos : 0 < s / 2 := by linarith [hs.1]
  have hcos2 : 0 < Real.cos (s / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hsin2 : 0 < Real.sin (s / 2) :=
    Real.sin_pos_of_pos_of_lt_pi hs2_pos (by linarith [hs.2])
  have hcos_s : 0 < Real.cos s :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1], hs.2⟩
  have h2 : s = 2 * (s / 2) := by ring
  rw [h2, Real.cos_two_mul'] at hcos_s
  have hlt : Real.sin (s / 2) < Real.cos (s / 2) := by nlinarith
  have hs2_sq : Real.sin (s / 2) ^ 2 = 1 - Real.cos (s / 2) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (s / 2)]
  have hc0 : Real.cos (s / 2) ≠ 0 := hcos2.ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Real.tan_eq_sin_div_cos]
    exact div_pos hsin2 hcos2
  · rw [Real.tan_eq_sin_div_cos, div_lt_one hcos2]
    exact hlt
  · rw [h2, Real.sin_two_mul, Real.tan_eq_sin_div_cos]
    field_simp [hc0]
    rw [hs2_sq]
    ring
  · rw [h2, Real.cos_two_mul', Real.tan_eq_sin_div_cos]
    field_simp [hc0]
    rw [hs2_sq]
    ring

private lemma witness_denom_left_neg {s : ℝ} (hs : s ∈ Set.Ioo 0 (Real.pi / 2)) :
    rarefactionDenom 9 (rarefactionParamB 9 (Real.pi / 2)) s < 0 := by
  obtain ⟨hu0, hu1, hsin, hcos⟩ := witness_tan_half_spec hs
  set u := Real.tan (s / 2)
  have hu_sub : 0 < 1 - u := by linarith
  have hu_sq : 0 < 3 - u ^ 2 := by nlinarith
  have heq : rarefactionDenom 9 (rarefactionParamB 9 (Real.pi / 2)) s =
      -(2 * u * (1 - u) * (3 - u ^ 2) * (u ^ 2 + 4 * u + 1) / (u ^ 2 + 1) ^ 3) := by
    simp only [witness_paramB_left, rarefactionDenom_def, sqrt_nine, sin_three_mul, cos_three_mul,
      hsin, hcos]
    field_simp
    ring
  rw [heq]
  exact neg_neg_of_pos (by positivity)

private lemma witness_denom_right_pos {s : ℝ} (hs : s ∈ Set.Ioo 0 (Real.pi / 2)) :
    0 < rarefactionDenom 1 (rarefactionParamB 1 (Real.pi / 2)) s := by
  obtain ⟨hu0, hu1, hsin, hcos⟩ := witness_tan_half_spec hs
  set u := Real.tan (s / 2)
  have hu_sub : 0 < 1 - u := by linarith
  have heq : rarefactionDenom 1 (rarefactionParamB 1 (Real.pi / 2)) s =
      2 * u * (1 - u) / (u ^ 2 + 1) := by
    simp only [witness_paramB_right, rarefactionDenom_def, Real.sqrt_one, one_mul, hsin, hcos]
    field_simp
    ring
  rw [heq]
  positivity

private lemma witness_charPosition_lt {s : ℝ} (hs : s ∈ Set.Ioo 0 (Real.pi / 2)) :
    charPosition 9 0 9 0 s < charPosition 1 1 2 0 s := by
  obtain ⟨hu0, hu1, hsin, hcos⟩ := witness_tan_half_spec hs
  set u := Real.tan (s / 2)
  have hu_sub : 0 < 1 - u := by linarith
  have hdiff : charPosition 1 1 2 0 s - charPosition 9 0 9 0 s =
      2 * u * (1 - u) * (u ^ 4 + 10 * u ^ 2 + 8 * u + 1) / (u ^ 2 + 1) ^ 3 := by
    simp only [charPosition_def, sqrt_nine, Real.sqrt_one, one_mul,
      sin_three_mul, cos_three_mul, hsin, hcos]
    field_simp
    ring
  exact sub_pos.mp (by rw [hdiff]; positivity)

private def witnessPhi (s : ℝ) : ℝ :=
  (3 / 4) * charPosition 9 0 9 0 s + (1 / 4) * charPosition 1 1 2 0 s

private def witnessMassAmp (s : ℝ) : ℝ :=
  if s ∈ Set.Ioo 0 (Real.pi / 2) then
    (rarefactionC 9 (rarefactionParamB 9 (Real.pi / 2)) s * witnessPhi s +
        rarefactionD 9 (rarefactionParamB 9 (Real.pi / 2)) 0 9 s) -
      (rarefactionC 1 (rarefactionParamB 1 (Real.pi / 2)) s * witnessPhi s +
        rarefactionD 1 (rarefactionParamB 1 (Real.pi / 2)) 1 2 s) +
      (1 - 9) * witnessPhi s
  else -(2 - 9)

private def witnessMassRat (u : ℝ) : ℝ :=
  7 + 3 * u * (1 - u) * (u ^ 2 + 2 * u + 3) * (u ^ 4 + 10 * u ^ 2 + 8 * u + 1) /
    ((3 - u ^ 2) * (u ^ 2 + 1) ^ 2 * (u ^ 2 + 4 * u + 1))

private lemma witnessPhi_hasDerivAt (s : ℝ) :
    HasDerivAt witnessPhi
      ((3 / 4) * charVelocity 9 0 9 s + (1 / 4) * charVelocity 1 1 2 s) s := by
  unfold witnessPhi
  exact (((isCharacteristicCurve_char (by norm_num) 0 9 0 s).2.2.const_mul (3 / 4)).add
    ((isCharacteristicCurve_char (by norm_num) 1 2 0 s).2.2.const_mul (1 / 4)))

private lemma witnessPhi_contDiff : ContDiff ℝ 1 witnessPhi := by
  unfold witnessPhi
  exact (contDiff_const.mul (contDiff_charPosition 9 0 9 0)).add
    (contDiff_const.mul (contDiff_charPosition 1 1 2 0))

private lemma witnessMassAmp_eq_rat_of_mem_Ioo {s : ℝ} (hs : s ∈ Set.Ioo 0 (Real.pi / 2)) :
    witnessMassAmp s = witnessMassRat (Real.tan (s / 2)) := by
  obtain ⟨hu0, hu1, hsin, hcos⟩ := witness_tan_half_spec hs
  set u := Real.tan (s / 2)
  have hu_sub : 1 - u ≠ 0 := by linarith
  have hu_sq : 3 - u ^ 2 ≠ 0 := by nlinarith
  have hu_q4 : u ^ 2 + 4 * u + 1 ≠ 0 := by positivity
  simp only [witnessMassAmp, witnessMassRat, witnessPhi, hs, ↓reduceIte]
  have hDm_eq : rarefactionDenom 9 (rarefactionParamB 9 (Real.pi / 2)) s =
      -(2 * u * (1 - u) * (3 - u ^ 2) * (u ^ 2 + 4 * u + 1) / (u ^ 2 + 1) ^ 3) := by
    simp only [witness_paramB_left, rarefactionDenom_def, sqrt_nine, sin_three_mul, cos_three_mul,
      hsin, hcos]
    field_simp
    ring
  have hDp_eq : rarefactionDenom 1 (rarefactionParamB 1 (Real.pi / 2)) s =
      2 * u * (1 - u) / (u ^ 2 + 1) := by
    simp only [witness_paramB_right, rarefactionDenom_def, Real.sqrt_one, one_mul, hsin, hcos]
    field_simp
    ring
  rw [rarefactionC_def, rarefactionD_def, rarefactionC_def, rarefactionD_def, hDm_eq, hDp_eq]
  simp only [witness_paramB_left, witness_paramB_right, charPosition_def,
    sqrt_nine, Real.sqrt_one, one_mul, sin_three_mul, cos_three_mul, hsin, hcos]
  field_simp [hu0.ne', hu_sub, hu_sq, hu_q4]
  ring

private lemma witnessMassAmp_pos_of_mem_Ioo {s : ℝ} (hs : s ∈ Set.Ioo 0 (Real.pi / 2)) :
    0 < witnessMassAmp s := by
  rw [witnessMassAmp_eq_rat_of_mem_Ioo hs]
  obtain ⟨hu0, hu1, _, _⟩ := witness_tan_half_spec hs
  set u := Real.tan (s / 2)
  have : 0 < 1 - u := by linarith
  have : 0 < 3 - u ^ 2 := by nlinarith
  unfold witnessMassRat
  positivity

private lemma witnessMassAmp_tendsto_zero :
    Tendsto witnessMassAmp (𝓝[>] 0) (𝓝 (witnessMassAmp 0)) := by
  have h0 : witnessMassAmp 0 = witnessMassRat (Real.tan (0 / 2)) := by
    norm_num [witnessMassAmp, witnessMassRat]
  rw [h0]
  have htan : ContinuousAt (fun s : ℝ ↦ Real.tan (s / 2)) 0 := by
    simp_rw [Real.tan_eq_sin_div_cos]
    fun_prop (disch := simp)
  have hden0 : (3 - Real.tan ((0 : ℝ) / 2) ^ 2) * (Real.tan ((0 : ℝ) / 2) ^ 2 + 1) ^ 2 *
      (Real.tan ((0 : ℝ) / 2) ^ 2 + 4 * Real.tan ((0 : ℝ) / 2) + 1) ≠ 0 := by
    simp
  have hcont : ContinuousAt (fun s : ℝ ↦ witnessMassRat (Real.tan (s / 2))) 0 := by
    unfold witnessMassRat
    fun_prop (disch := assumption)
  have htend : Tendsto (fun s : ℝ ↦ witnessMassRat (Real.tan (s / 2))) (𝓝[>] 0)
      (𝓝 (witnessMassRat (Real.tan (0 / 2)))) :=
    hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine htend.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (half_pos Real.pi_pos)] with s hs
  exact (witnessMassAmp_eq_rat_of_mem_Ioo hs).symm

private lemma witnessMassAmp_hasDerivAt {s : ℝ} (hs : s ∈ Set.Ioo 0 (Real.pi / 2)) :
    HasDerivAt witnessMassAmp
      (twoSidedRarefactionMassRHS
        9 (rarefactionA 9 (rarefactionParamB 9 (Real.pi / 2)) s)
        (rarefactionB 9 (rarefactionParamB 9 (Real.pi / 2)) 0 9 s)
        (rarefactionC 9 (rarefactionParamB 9 (Real.pi / 2)) s)
        1 (rarefactionA 1 (rarefactionParamB 1 (Real.pi / 2)) s)
        (rarefactionB 1 (rarefactionParamB 1 (Real.pi / 2)) 1 2 s)
        (rarefactionC 1 (rarefactionParamB 1 (Real.pi / 2)) s)
        (witnessPhi s) (deriv witnessPhi s)) s := by
  set B_m := rarefactionParamB 9 (Real.pi / 2)
  set B_p := rarefactionParamB 1 (Real.pi / 2)
  have hDm : rarefactionDenom 9 B_m s ≠ 0 := (witness_denom_left_neg hs).ne
  have hDp : rarefactionDenom 1 B_p s ≠ 0 := (witness_denom_right_pos hs).ne'
  have hΦ : HasDerivAt witnessPhi (deriv witnessPhi s) s :=
    (witnessPhi_hasDerivAt s).deriv ▸ witnessPhi_hasDerivAt s
  have hmain := twoSidedRarefaction_rh_mass (Φ₀ := 0)
    (b_m := rarefactionB 9 B_m 0 9) (b_p := rarefactionB 1 B_p 1 2)
    (rarefactionC_hasDerivAt hDm)
    (rarefactionD_hasDerivAt (V₀ := 0) (E₀ := 9) (by norm_num) hDm)
    (rarefactionC_hasDerivAt hDp)
    (rarefactionD_hasDerivAt (V₀ := 1) (E₀ := 2) (by norm_num) hDp) hΦ
  refine hmain.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
  simp [witnessMassAmp, hr, B_m, B_p]

private lemma witness_global_spec :
    let B_m := rarefactionParamB 9 (Real.pi / 2)
    let B_p := rarefactionParamB 1 (Real.pi / 2)
    charPosition 9 0 9 0 (Real.pi / 2) = charPosition 1 1 2 0 (Real.pi / 2) ∧
      (∀ s ∈ Set.Ioo 0 (Real.pi / 2),
        charPosition 9 0 9 0 s < charPosition 1 1 2 0 s) ∧
      (∀ s ∈ Set.Ioo 0 (Real.pi / 2),
        rarefactionDenom 9 B_m s ≠ 0 ∧ rarefactionDenom 1 B_p s ≠ 0) ∧
      B_m ≠ 0 ∧ B_p / B_m < 0 ∧
      ContDiff ℝ 1 witnessPhi ∧ witnessPhi 0 = 0 ∧
      HasDerivAt witnessPhi
        (0 + (1 / (1 - (B_p / B_m) * (Real.sqrt 9 / Real.sqrt 1))) * (1 - 0)) 0 ∧
      witnessPhi (Real.pi / 2) = charPosition 9 0 9 0 (Real.pi / 2) ∧
      (∀ s ∈ Set.Ioo 0 (Real.pi / 2),
        charPosition 9 0 9 0 s < witnessPhi s ∧
          witnessPhi s < charPosition 1 1 2 0 s) ∧
      witnessMassAmp 0 = -(2 - 9) ∧ 0 < witnessMassAmp 0 ∧
      Tendsto witnessMassAmp (𝓝[>] 0) (𝓝 (witnessMassAmp 0)) ∧
      (∀ s ∈ Set.Ioo 0 (Real.pi / 2),
        witnessMassAmp s =
          (rarefactionC 9 B_m s * witnessPhi s + rarefactionD 9 B_m 0 9 s) -
            (rarefactionC 1 B_p s * witnessPhi s + rarefactionD 1 B_p 1 2 s) +
            (1 - 9) * (witnessPhi s - witnessPhi 0) ∧
        0 < witnessMassAmp s ∧
        HasDerivAt witnessMassAmp
          (twoSidedRarefactionMassRHS
            9 (rarefactionA 9 B_m s) (rarefactionB 9 B_m 0 9 s) (rarefactionC 9 B_m s)
            1 (rarefactionA 1 B_p s) (rarefactionB 1 B_p 1 2 s) (rarefactionC 1 B_p s)
            (witnessPhi s) (deriv witnessPhi s)) s) := by
  dsimp only
  have hchar_end : charPosition 9 0 9 0 (Real.pi / 2) = -1 ∧
      charPosition 1 1 2 0 (Real.pi / 2) = -1 := by
    simp only [charPosition_def, sqrt_nine, Real.sqrt_one, one_mul,
      sin_three_mul_pi_div_two, cos_three_mul_pi_div_two,
      Real.sin_pi_div_two, Real.cos_pi_div_two]
    norm_num
  have hΦ0 : witnessPhi 0 = 0 := by simp [witnessPhi]
  refine ⟨hchar_end.1.trans hchar_end.2.symm, fun s hs ↦ witness_charPosition_lt hs,
    fun s hs ↦ ⟨(witness_denom_left_neg hs).ne, (witness_denom_right_pos hs).ne'⟩,
    by rw [witness_paramB_left]; norm_num,
    by rw [witness_paramB_left, witness_paramB_right]; norm_num,
    witnessPhi_contDiff, hΦ0, ?_, ?_, ?_,
    by simp [witnessMassAmp], by norm_num [witnessMassAmp], witnessMassAmp_tendsto_zero, ?_⟩
  · refine (witnessPhi_hasDerivAt 0).congr_deriv ?_
    rw [witness_paramB_left, witness_paramB_right, sqrt_nine, Real.sqrt_one,
      charVelocity_zero, charVelocity_zero]
    norm_num
  · simp only [witnessPhi, hchar_end.1, hchar_end.2]
    ring
  · intro s hs
    have hlt := witness_charPosition_lt hs
    simp only [witnessPhi]
    constructor <;> linarith
  · intro s hs
    refine ⟨?_, witnessMassAmp_pos_of_mem_Ioo hs, witnessMassAmp_hasDerivAt hs⟩
    rw [hΦ0, sub_zero]
    simp [witnessMassAmp, hs]

/-- Blow-up-free two-sided rarefaction counterexample (`n_- = 9`, `n_+ = 1`, `V_-^0 = 0`,
`E_-^0 = 9`, `V_+^0 = 1`, `E_+^0 = 2`, minimal first characteristic intersection time
`T_* = \pi / 2`, `C^1` free-boundary trajectory `\Phi(s) = (3 / 4) x_-(s) + (1 / 4) x_+(s)`
matching the exact initial conjugation slope `1 / 4`, continuous positive singular mass amplitude
`e` solving the Rankine–Hugoniot mass ODE on `(0, T_*)`, and `t = \arccos(4 / 5) \in (0, T_*)`)
where both `IsTwoSidedRarefactionAdmissible` and `IsPrintedTwoSidedRarefactionAdmissible` hold
while `printedTwoSidedRarefactionEnergyRHS` disagrees with `twoSidedRarefactionEnergyRHS`. -/
theorem printed_phiR_sign_discrepancy :
    ∃ (n_m n_p V_m0 E_m0 V_p0 E_p0 T_star t : ℝ) (Φ e : ℝ → ℝ),
      let B_m := rarefactionParamB n_m T_star
      let B_p := rarefactionParamB n_p T_star
      let a_m := rarefactionA n_m B_m t
      let b_m := rarefactionB n_m B_m V_m0 E_m0 t
      let c_m := rarefactionC n_m B_m t
      let d_m := rarefactionD n_m B_m V_m0 E_m0 t
      let a_p := rarefactionA n_p B_p t
      let b_p := rarefactionB n_p B_p V_p0 E_p0 t
      let c_p := rarefactionC n_p B_p t
      let d_p := rarefactionD n_p B_p V_p0 E_p0 t
      0 < n_m ∧ 0 < n_p ∧ V_m0 < V_p0 ∧ E_p0 < E_m0 ∧ 0 < T_star ∧
      t ∈ Set.Ioo 0 T_star ∧
      charPosition n_m V_m0 E_m0 0 T_star = charPosition n_p V_p0 E_p0 0 T_star ∧
      (∀ s ∈ Set.Ioo 0 T_star,
        charPosition n_m V_m0 E_m0 0 s < charPosition n_p V_p0 E_p0 0 s) ∧
      (∀ s ∈ Set.Ioo 0 T_star,
        rarefactionDenom n_m B_m s ≠ 0 ∧ rarefactionDenom n_p B_p s ≠ 0) ∧
      B_m ≠ 0 ∧ B_p / B_m < 0 ∧
      ContDiff ℝ 1 Φ ∧ Φ 0 = 0 ∧
      HasDerivAt Φ
        (V_m0 + (1 / (1 - (B_p / B_m) * (Real.sqrt n_m / Real.sqrt n_p))) * (V_p0 - V_m0)) 0 ∧
      Φ T_star = charPosition n_m V_m0 E_m0 0 T_star ∧
      (∀ s ∈ Set.Ioo 0 T_star,
        charPosition n_m V_m0 E_m0 0 s < Φ s ∧ Φ s < charPosition n_p V_p0 E_p0 0 s) ∧
      e 0 = -(E_p0 - E_m0) ∧ 0 < e 0 ∧
      Tendsto e (𝓝[>] 0) (𝓝 (e 0)) ∧
      (∀ s ∈ Set.Ioo 0 T_star,
        e s = (rarefactionC n_m B_m s * Φ s + rarefactionD n_m B_m V_m0 E_m0 s) -
          (rarefactionC n_p B_p s * Φ s + rarefactionD n_p B_p V_p0 E_p0 s) +
          (n_p - n_m) * (Φ s - Φ 0) ∧
        0 < e s ∧
        HasDerivAt e
          (twoSidedRarefactionMassRHS n_m (rarefactionA n_m B_m s)
            (rarefactionB n_m B_m V_m0 E_m0 s) (rarefactionC n_m B_m s)
            n_p (rarefactionA n_p B_p s) (rarefactionB n_p B_p V_p0 E_p0 s)
            (rarefactionC n_p B_p s) (Φ s) (deriv Φ s)) s) ∧
      0 < e t ∧
      IsTwoSidedRarefactionAdmissible n_m n_p c_m d_m c_p d_p (Φ 0) (Φ t) ∧
      IsPrintedTwoSidedRarefactionAdmissible c_m d_m c_p d_p (Φ t) ∧
      twoSidedRarefactionEnergyRHS n_m a_m b_m c_m d_m n_p a_p b_p c_p d_p
        (Φ t) (deriv Φ t) ≠
        printedTwoSidedRarefactionEnergyRHS n_m a_m b_m c_m d_m n_p a_p b_p c_p d_p
          (Φ t) (deriv Φ t) := by
  set t := Real.arccos (4 / 5)
  have ht : t ∈ Set.Ioo 0 (Real.pi / 2) :=
    ⟨Real.arccos_pos.mpr (by norm_num), Real.arccos_lt_pi_div_two.mpr (by norm_num)⟩
  have hcost : Real.cos t = 4 / 5 := Real.cos_arccos (by norm_num) (by norm_num)
  have hsint : Real.sin t = 3 / 5 := by
    rw [Real.sin_arccos, show (1 : ℝ) - (4 / 5) ^ 2 = (3 / 5) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hcos3t : Real.cos (3 * t) = -44 / 125 := by rw [cos_three_mul, hcost]; norm_num
  have hsin3t : Real.sin (3 * t) = 117 / 125 := by rw [sin_three_mul, hsint]; norm_num
  obtain ⟨hchar_end, hchar_lt, hdenom, hBm0, hB_neg, hΦ_diff, hΦ0, hΦ_deriv0, hΦ_end, hΦ_in,
    he0, he0_pos, he_tend, he_ode⟩ := witness_global_spec
  refine ⟨9, 1, 0, 9, 1, 2, Real.pi / 2, t, witnessPhi, witnessMassAmp, ?_⟩
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, half_pos Real.pi_pos, ht,
    hchar_end, hchar_lt, hdenom, hBm0, hB_neg, hΦ_diff, hΦ0, hΦ_deriv0, hΦ_end, hΦ_in,
    he0, he0_pos, he_tend, he_ode, (he_ode t ht).2.1, ?_, ?_, ?_⟩
  · rw [isTwoSidedRarefactionAdmissible_def]
    exact ((he_ode t ht).1 ▸ (he_ode t ht).2.1).le
  · simp only [isPrintedTwoSidedRarefactionAdmissible_def, witness_paramB_left,
      witness_paramB_right, rarefactionC_def, rarefactionD_def, rarefactionDenom_def,
      witnessPhi, charPosition_def, sqrt_nine, Real.sqrt_one, one_mul, hsin3t, hcos3t,
      hsint, hcost]
    norm_num
  · simp only [(witnessPhi_hasDerivAt t).deriv, witnessPhi, charPosition_def, charVelocity_def,
      witness_paramB_left, witness_paramB_right, rarefactionA_def, rarefactionB_def,
      rarefactionC_def, rarefactionD_def, rarefactionDenom_def,
      twoSidedRarefactionEnergyRHS_def, printedTwoSidedRarefactionEnergyRHS_def,
      sqrt_nine, Real.sqrt_one, one_mul, hsin3t, hcos3t, hsint, hcost]
    norm_num

/-- Blow-up-free two-sided rarefaction counterexample (`n_- = 9`, `n_+ = 1`, `V_-^0 = 0`,
`E_-^0 = 9`, `V_+^0 = 1`, `E_+^0 = 2`, minimal first characteristic intersection time
`T_* = \pi / 2`, `C^1` free-boundary trajectory `\Phi(s) = (3 / 4) x_-(s) + (1 / 4) x_+(s)`
matching the exact initial conjugation slope `1 / 4`, continuous positive singular mass amplitude
`e` solving the Rankine–Hugoniot mass ODE on `(0, T_*)`, and `t = \arccos(3 / 5) \in (0, T_*)`)
where the integrated singular mass amplitude `e(t) = 2836 / 325` is strictly positive
(`IsTwoSidedRarefactionAdmissible`) while `IsPrintedTwoSidedRarefactionAdmissible` fails
strictly (`(c_- \Phi(t) + d_-) - (c_+ \Phi(t) + d_+) = -4696 / 1625 < 0`). -/
theorem printed_cmcp_background_jump_discrepancy :
    ∃ (n_m n_p V_m0 E_m0 V_p0 E_p0 T_star t : ℝ) (Φ e : ℝ → ℝ),
      let B_m := rarefactionParamB n_m T_star
      let B_p := rarefactionParamB n_p T_star
      let c_m := rarefactionC n_m B_m t
      let d_m := rarefactionD n_m B_m V_m0 E_m0 t
      let c_p := rarefactionC n_p B_p t
      let d_p := rarefactionD n_p B_p V_p0 E_p0 t
      0 < n_m ∧ 0 < n_p ∧ V_m0 < V_p0 ∧ E_p0 < E_m0 ∧ 0 < T_star ∧
      t ∈ Set.Ioo 0 T_star ∧
      charPosition n_m V_m0 E_m0 0 T_star = charPosition n_p V_p0 E_p0 0 T_star ∧
      (∀ s ∈ Set.Ioo 0 T_star,
        charPosition n_m V_m0 E_m0 0 s < charPosition n_p V_p0 E_p0 0 s) ∧
      (∀ s ∈ Set.Ioo 0 T_star,
        rarefactionDenom n_m B_m s ≠ 0 ∧ rarefactionDenom n_p B_p s ≠ 0) ∧
      B_m ≠ 0 ∧ B_p / B_m < 0 ∧
      ContDiff ℝ 1 Φ ∧ Φ 0 = 0 ∧
      HasDerivAt Φ
        (V_m0 + (1 / (1 - (B_p / B_m) * (Real.sqrt n_m / Real.sqrt n_p))) * (V_p0 - V_m0)) 0 ∧
      Φ T_star = charPosition n_m V_m0 E_m0 0 T_star ∧
      (∀ s ∈ Set.Ioo 0 T_star,
        charPosition n_m V_m0 E_m0 0 s < Φ s ∧ Φ s < charPosition n_p V_p0 E_p0 0 s) ∧
      e 0 = -(E_p0 - E_m0) ∧ 0 < e 0 ∧
      Tendsto e (𝓝[>] 0) (𝓝 (e 0)) ∧
      (∀ s ∈ Set.Ioo 0 T_star,
        e s = (rarefactionC n_m B_m s * Φ s + rarefactionD n_m B_m V_m0 E_m0 s) -
          (rarefactionC n_p B_p s * Φ s + rarefactionD n_p B_p V_p0 E_p0 s) +
          (n_p - n_m) * (Φ s - Φ 0) ∧
        0 < e s ∧
        HasDerivAt e
          (twoSidedRarefactionMassRHS n_m (rarefactionA n_m B_m s)
            (rarefactionB n_m B_m V_m0 E_m0 s) (rarefactionC n_m B_m s)
            n_p (rarefactionA n_p B_p s) (rarefactionB n_p B_p V_p0 E_p0 s)
            (rarefactionC n_p B_p s) (Φ s) (deriv Φ s)) s) ∧
      0 < e t ∧
      IsTwoSidedRarefactionAdmissible n_m n_p c_m d_m c_p d_p (Φ 0) (Φ t) ∧
      ¬ IsPrintedTwoSidedRarefactionAdmissible c_m d_m c_p d_p (Φ t) := by
  set t := Real.arccos (3 / 5)
  have ht : t ∈ Set.Ioo 0 (Real.pi / 2) :=
    ⟨Real.arccos_pos.mpr (by norm_num), Real.arccos_lt_pi_div_two.mpr (by norm_num)⟩
  have hcost : Real.cos t = 3 / 5 := Real.cos_arccos (by norm_num) (by norm_num)
  have hsint : Real.sin t = 4 / 5 := by
    rw [Real.sin_arccos, show (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hcos3t : Real.cos (3 * t) = -117 / 125 := by rw [cos_three_mul, hcost]; norm_num
  have hsin3t : Real.sin (3 * t) = 44 / 125 := by rw [sin_three_mul, hsint]; norm_num
  obtain ⟨hchar_end, hchar_lt, hdenom, hBm0, hB_neg, hΦ_diff, hΦ0, hΦ_deriv0, hΦ_end, hΦ_in,
    he0, he0_pos, he_tend, he_ode⟩ := witness_global_spec
  refine ⟨9, 1, 0, 9, 1, 2, Real.pi / 2, t, witnessPhi, witnessMassAmp, ?_⟩
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, half_pos Real.pi_pos, ht,
    hchar_end, hchar_lt, hdenom, hBm0, hB_neg, hΦ_diff, hΦ0, hΦ_deriv0, hΦ_end, hΦ_in,
    he0, he0_pos, he_tend, he_ode, (he_ode t ht).2.1, ?_, ?_⟩
  · rw [isTwoSidedRarefactionAdmissible_def]
    exact ((he_ode t ht).1 ▸ (he_ode t ht).2.1).le
  · simp only [isPrintedTwoSidedRarefactionAdmissible_def, witness_paramB_left,
      witness_paramB_right, rarefactionC_def, rarefactionD_def, rarefactionDenom_def,
      witnessPhi, charPosition_def, sqrt_nine, Real.sqrt_one, one_mul, hsin3t, hcos3t,
      hsint, hcost]
    norm_num

/-! ### One-Sided Rarefaction Rankine-Hugoniot Systems -/

/-- Admissibility condition `c_- \Phi + d_- \ge E_+` when the rarefaction wave lies only on the
left (`\Omega_-^2`) and the state on the right (`\Omega_+^1`) is independent of `x`. -/
def IsRightUnperturbedAdmissible (c_m d_m E_p Φ : ℝ) : Prop :=
  c_m * Φ + d_m ≥ E_p

theorem isRightUnperturbedAdmissible_def (c_m d_m E_p Φ : ℝ) :
    IsRightUnperturbedAdmissible c_m d_m E_p Φ ↔ c_m * Φ + d_m ≥ E_p :=
  Iff.rfl

theorem isRightUnperturbedAdmissible_iff (c_m d_m E_p Φ : ℝ) :
    IsRightUnperturbedAdmissible c_m d_m E_p Φ ↔ E_p ≤ c_m * Φ + d_m :=
  Iff.rfl

/-- Admissibility condition `c_+ \Phi + d_+ \le E_-` when the rarefaction wave lies only on the
right (`\Omega_+^2`) and the state on the left (`\Omega_-^1`) is independent of `x`. -/
def IsLeftUnperturbedAdmissible (c_p d_p E_m Φ : ℝ) : Prop :=
  c_p * Φ + d_p ≤ E_m

theorem isLeftUnperturbedAdmissible_def (c_p d_p E_m Φ : ℝ) :
    IsLeftUnperturbedAdmissible c_p d_p E_m Φ ↔ c_p * Φ + d_p ≤ E_m :=
  Iff.rfl

theorem isLeftUnperturbedAdmissible_iff (c_p d_p E_m Φ : ℝ) :
    IsLeftUnperturbedAdmissible c_p d_p E_m Φ ↔ c_p * Φ + d_p ≤ E_m :=
  Iff.rfl

/-- Right-hand side of the one-sided Rankine–Hugoniot mass equation when the right region is
unperturbed (`\hat{\rho}_+ = n_+`, `V_+`, `E_+`). -/
def rightUnperturbedRarefactionMassRHS (n_m a_m b_m c_m n_p V_p Φ dΦ : ℝ) : ℝ :=
  ((n_p - n_m) + c_m) * dΦ - (V_p * n_p - ((n_m - c_m) * a_m * Φ + (n_m - c_m) * b_m))

theorem rightUnperturbedRarefactionMassRHS_def (n_m a_m b_m c_m n_p V_p Φ dΦ : ℝ) :
    rightUnperturbedRarefactionMassRHS n_m a_m b_m c_m n_p V_p Φ dΦ =
      ((n_p - n_m) + c_m) * dΦ - (V_p * n_p - ((n_m - c_m) * a_m * Φ + (n_m - c_m) * b_m)) :=
  rfl

/-- Right-hand side of the doubled one-sided Rankine–Hugoniot energy equation when the right
region is unperturbed (`\hat{\rho}_+ = n_+`, `V_+`, `E_+`). -/
def rightUnperturbedRarefactionEnergyRHS (n_m a_m b_m c_m d_m n_p V_p E_p Φ dΦ : ℝ) : ℝ :=
  -n_p * V_p ^ 3 + (n_m - c_m) * (a_m * Φ + b_m) ^ 3 +
    (n_p * V_p ^ 2 + E_p ^ 2 - (n_m - c_m) * (a_m * Φ + b_m) ^ 2 - (c_m * Φ + d_m) ^ 2) * dΦ

theorem rightUnperturbedRarefactionEnergyRHS_def (n_m a_m b_m c_m d_m n_p V_p E_p Φ dΦ : ℝ) :
    rightUnperturbedRarefactionEnergyRHS n_m a_m b_m c_m d_m n_p V_p E_p Φ dΦ =
      -n_p * V_p ^ 3 + (n_m - c_m) * (a_m * Φ + b_m) ^ 3 +
        (n_p * V_p ^ 2 + E_p ^ 2 - (n_m - c_m) * (a_m * Φ + b_m) ^ 2 - (c_m * Φ + d_m) ^ 2) *
          dΦ :=
  rfl

/-- Mass and energy Rankine–Hugoniot right-hand side identities when the right side is unperturbed
(`V = V_+`, `E = E_+`, `\hat{\rho}_+ = n_+`) and the left side is an affine rarefaction wave. -/
theorem rightUnperturbedRarefaction_rh (n_m a_m b_m c_m d_m n_p V_p E_p Φ dΦ : ℝ) :
    (-((n_p * V_p) - ((n_m - c_m) * (a_m * Φ + b_m))) + (n_p - (n_m - c_m)) * dΦ =
      rightUnperturbedRarefactionMassRHS n_m a_m b_m c_m n_p V_p Φ dΦ) ∧
    (2 * (-((n_p * V_p ^ 3 / 2) - ((n_m - c_m) * (a_m * Φ + b_m) ^ 3 / 2)) +
      (((n_p * V_p ^ 2 + E_p ^ 2) / 2) -
        (((n_m - c_m) * (a_m * Φ + b_m) ^ 2 + (c_m * Φ + d_m) ^ 2) / 2)) * dΦ) =
      rightUnperturbedRarefactionEnergyRHS n_m a_m b_m c_m d_m n_p V_p E_p Φ dΦ) := by
  simp only [rightUnperturbedRarefactionMassRHS, rightUnperturbedRarefactionEnergyRHS]
  constructor <;> ring

/-- Right-hand side of the one-sided Rankine–Hugoniot mass equation when the left region is
unperturbed (`\hat{\rho}_- = n_-`, `V_-`, `E_-`). -/
def leftUnperturbedRarefactionMassRHS (n_m V_m n_p a_p b_p c_p Φ dΦ : ℝ) : ℝ :=
  ((n_p - n_m) - c_p) * dΦ + (V_m * n_m - ((n_p - c_p) * a_p * Φ + (n_p - c_p) * b_p))

theorem leftUnperturbedRarefactionMassRHS_def (n_m V_m n_p a_p b_p c_p Φ dΦ : ℝ) :
    leftUnperturbedRarefactionMassRHS n_m V_m n_p a_p b_p c_p Φ dΦ =
      ((n_p - n_m) - c_p) * dΦ + (V_m * n_m - ((n_p - c_p) * a_p * Φ + (n_p - c_p) * b_p)) :=
  rfl

/-- Right-hand side of the doubled one-sided Rankine–Hugoniot energy equation when the left region
is unperturbed (`\hat{\rho}_- = n_-`, `V_-`, `E_-`). -/
def leftUnperturbedRarefactionEnergyRHS (n_m V_m E_m n_p a_p b_p c_p d_p Φ dΦ : ℝ) : ℝ :=
  n_m * V_m ^ 3 - (n_p - c_p) * (a_p * Φ + b_p) ^ 3 -
    (n_m * V_m ^ 2 + E_m ^ 2 - (n_p - c_p) * (a_p * Φ + b_p) ^ 2 - (c_p * Φ + d_p) ^ 2) * dΦ

theorem leftUnperturbedRarefactionEnergyRHS_def (n_m V_m E_m n_p a_p b_p c_p d_p Φ dΦ : ℝ) :
    leftUnperturbedRarefactionEnergyRHS n_m V_m E_m n_p a_p b_p c_p d_p Φ dΦ =
      n_m * V_m ^ 3 - (n_p - c_p) * (a_p * Φ + b_p) ^ 3 -
        (n_m * V_m ^ 2 + E_m ^ 2 - (n_p - c_p) * (a_p * Φ + b_p) ^ 2 - (c_p * Φ + d_p) ^ 2) *
          dΦ :=
  rfl

/-- Mass and energy Rankine–Hugoniot right-hand side identities when the left side is unperturbed
(`V = V_-`, `E = E_-`, `\hat{\rho}_- = n_-`) and the right side is an affine rarefaction wave. -/
theorem leftUnperturbedRarefaction_rh (n_m V_m E_m n_p a_p b_p c_p d_p Φ dΦ : ℝ) :
    (-(((n_p - c_p) * (a_p * Φ + b_p)) - (n_m * V_m)) + ((n_p - c_p) - n_m) * dΦ =
      leftUnperturbedRarefactionMassRHS n_m V_m n_p a_p b_p c_p Φ dΦ) ∧
    (2 * (-(((n_p - c_p) * (a_p * Φ + b_p) ^ 3 / 2) - (n_m * V_m ^ 3 / 2)) +
      ((((n_p - c_p) * (a_p * Φ + b_p) ^ 2 + (c_p * Φ + d_p) ^ 2) / 2) -
        ((n_m * V_m ^ 2 + E_m ^ 2) / 2)) * dΦ) =
      leftUnperturbedRarefactionEnergyRHS n_m V_m E_m n_p a_p b_p c_p d_p Φ dΦ) := by
  simp only [leftUnperturbedRarefactionMassRHS, leftUnperturbedRarefactionEnergyRHS]
  constructor <;> ring

/-! ### Switching Curves and Concurrence -/

/-- Two-sided switching curve `\Psi_1(t) = -(d_+(t) - d_-(t)) / (c_+(t) - c_-(t))`, where the
affine rarefaction electric fields `c_-(t) x + d_-(t)` and `c_+(t) x + d_+(t)` coincide. -/
def switchingCurvePsi1 (c_m d_m c_p d_p : ℝ) : ℝ :=
  -(d_p - d_m) / (c_p - c_m)

/-- Right-unperturbed switching curve `\Psi_2^+(t) = (E_+(t) - d_-(t)) / c_-(t)`, where the left
affine rarefaction electric field `c_-(t) x + d_-(t)` equals the right unperturbed field
`E_+(t)`. -/
def switchingCurvePsi2Plus (c_m d_m E_p : ℝ) : ℝ :=
  (E_p - d_m) / c_m

/-- Left-unperturbed switching curve `\Psi_2^-(t) = (E_-(t) - d_+(t)) / c_+(t)`, where the right
affine rarefaction electric field `c_+(t) x + d_+(t)` equals the left unperturbed field
`E_-(t)`. -/
def switchingCurvePsi2Minus (c_p d_p E_m : ℝ) : ℝ :=
  (E_m - d_p) / c_p

theorem switchingCurvePsi1_def (c_m d_m c_p d_p : ℝ) :
    switchingCurvePsi1 c_m d_m c_p d_p = -(d_p - d_m) / (c_p - c_m) :=
  rfl

theorem switchingCurvePsi2Plus_def (c_m d_m E_p : ℝ) :
    switchingCurvePsi2Plus c_m d_m E_p = (E_p - d_m) / c_m :=
  rfl

theorem switchingCurvePsi2Minus_def (c_p d_p E_m : ℝ) :
    switchingCurvePsi2Minus c_p d_p E_m = (E_m - d_p) / c_p :=
  rfl

/-- Concurrence of `\Psi_1`, `\Psi_2^+`, and the right boundary characteristic `x_+`:
when `E_+ = c_+ x_+ + d_+`, `c_+ - c_- \ne 0`, and `c_- \ne 0`, the curves `\Psi_1` and
`\Psi_2^+` pass through `x_+` simultaneously, precisely when `c_- x_+ + d_- = E_+`. -/
theorem switchingCurve_concurrence_right {c_m d_m c_p d_p E_p x_p : ℝ}
    (hE : E_p = c_p * x_p + d_p) (hc : c_p - c_m ≠ 0) (hc_m : c_m ≠ 0) :
    (switchingCurvePsi1 c_m d_m c_p d_p = x_p ↔ switchingCurvePsi2Plus c_m d_m E_p = x_p) ∧
    (switchingCurvePsi1 c_m d_m c_p d_p = x_p ↔ c_m * x_p + d_m = E_p) := by
  have h1 : switchingCurvePsi1 c_m d_m c_p d_p = x_p ↔ c_m * x_p + d_m = E_p := by
    rw [switchingCurvePsi1_def, div_eq_iff hc, hE]
    constructor <;> intro h <;> linarith
  have h2 : switchingCurvePsi2Plus c_m d_m E_p = x_p ↔ c_m * x_p + d_m = E_p := by
    rw [switchingCurvePsi2Plus_def, div_eq_iff hc_m]
    constructor <;> intro h <;> linarith
  exact ⟨h1.trans h2.symm, h1⟩

/-- Concurrence of `\Psi_1`, `\Psi_2^-`, and the left boundary characteristic `x_-`:
when `E_- = c_- x_- + d_-`, `c_+ - c_- \ne 0`, and `c_+ \ne 0`, the curves `\Psi_1` and
`\Psi_2^-` pass through `x_-` simultaneously, precisely when `c_+ x_- + d_+ = E_-`. -/
theorem switchingCurve_concurrence_left {c_m d_m c_p d_p E_m x_m : ℝ}
    (hE : E_m = c_m * x_m + d_m) (hc : c_p - c_m ≠ 0) (hc_p : c_p ≠ 0) :
    (switchingCurvePsi1 c_m d_m c_p d_p = x_m ↔ switchingCurvePsi2Minus c_p d_p E_m = x_m) ∧
    (switchingCurvePsi1 c_m d_m c_p d_p = x_m ↔ c_p * x_m + d_p = E_m) := by
  have h1 : switchingCurvePsi1 c_m d_m c_p d_p = x_m ↔ c_p * x_m + d_p = E_m := by
    rw [switchingCurvePsi1_def, div_eq_iff hc, hE]
    constructor <;> intro h <;> linarith
  have h2 : switchingCurvePsi2Minus c_p d_p E_m = x_m ↔ c_p * x_m + d_p = E_m := by
    rw [switchingCurvePsi2Minus_def, div_eq_iff hc_p]
    constructor <;> intro h <;> linarith
  exact ⟨h1.trans h2.symm, h1⟩

end

end Papers.arxiv_2602_03463
