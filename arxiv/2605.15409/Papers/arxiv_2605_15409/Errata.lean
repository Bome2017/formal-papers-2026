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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Filter.Basic
public import Papers.arxiv_2605_15409.Defs
public import Papers.arxiv_2605_15409.Formulation
public import Papers.arxiv_2605_15409.Numerical

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# Source Discrepancies and Counterexamples for `arXiv:2605.15409`

Formal verification of three mathematical discrepancies in the compiled LaTeX source
`main.tex` (`arXiv:2605.15409`), pairing each exact printed
formula with (1) universal structural theorems showing incompatibility with the paper's own
intended model and (2) explicit regular counterexamples on the paper's benchmark parameter regimes
(`realisticPhysicalParams`, `realisticDimlessParams`) where the repaired formulation holds and the
printed equations strictly fail.

## Main declarations

- **Discrepancy 1 (inflow adiabatic exponent `5/7` vs. `7/5`)**:
  `printedInflowAdiabatic1`, `printedInflowAdiabatic2`, `HasPrintedInflow57BC`,
  `inflow57BC_inconsistent_with_bernoulli`, `inflow57_fails_along_streamline`,
  `erratum1WitnessState`, `erratum1WitnessState_isRegular`,
  `erratum1WitnessState_hasInflowBernoulliBC`, `erratum1WitnessState_printedInflow57_fails`.
- **Discrepancy 2 (discrete momentum gravity sign `- g' \rho` vs. `+ g' \rho`)**:
  `printedMom1Interior`, `printedMom1Near`, `printedMom2Interior`, `printedMom2Near`,
  `repairedMom1Interior_sub_printedMom1Interior`, `repairedMom1Near_sub_printedMom1Near`,
  `repairedMom2Interior_sub_printedMom2Interior`, `repairedMom2Near_sub_printedMom2Near`,
  `printedMom_lt_zero_of_repaired`, `dimlessODE_printedMom_lt_zero`,
  `printedMom_sampleGrid_bounded_away`, `printedMom_sampleGrid_not_tendsto_zero`,
  `printedMom_sampleGrid_not_consistent`, `erratum2Witness`, `erratum2Witness_isRegular`,
  `erratum2Witness_repairedMom_zero`, `erratum2Witness_printedMom_lt_zero`.
- **Discrepancy 3 (discrete tube-1 inflow adiabatic BC)**:
  `printedDiscBC2`, `repairedDiscBC2_sub_printedDiscBC2`, `reservoirAdiabaticRHS_eq`,
  `printedDiscBC2_eq_zero_iff_of_repaired`, `printedDiscBC2_pos_iff_of_repaired`,
  `printedDiscBC2_eq_of_repaired_pInt_one`, `printedDiscBC2_sampleGrid_of_isDimlessSolution`,
  `erratum3Witness`, `erratum3Witness_isRegular`, `erratum3Witness_repairedBCs_zero`,
  `erratum3Witness_printedDiscBC2_pos`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2605.15409`):
- Section 2.1, lines 281–284 (`5/7` vs. `\gamma = 7/5` at line 226 and line 231).
- Section 3, `\eqref{mo_1}`–`\eqref{mo_2a}`, lines 485–498 (`- g' \rho` vs. `+ g' \rho` in
  `\eqref{adimmom}`).
- Section 3, `\eqref{discbc2}`, line 519 (`p_{1,1} / \rho_{1,1}^{7/5} - 1 = 0` vs.
  `p_{\mathrm{int}}' / (\rho_{\mathrm{int}}')^{7/5}` in Section 2.3, line 449).

## Formalization Notes

All three items are documented directly by the definitions, universal theorems, and concrete
witnesses in this module.
-/

@[expose] public section

namespace Papers.arxiv_2605_15409

open Set Filter
open scoped Topology

/-! ### Shared Algebraic and Stencil Helpers -/

private lemma rpow_243_1024_seven_fifths :
    (243 / 1024 : ℝ) ^ (7 / 5 : ℝ) = (2187 / 16384 : ℝ) := by
  rw [show (243 / 1024 : ℝ) = ((3 / 4 : ℝ) ^ (5 : ℕ)) by norm_num,
    ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

/-! ### 1. Discrepancy 1: Inflow Adiabatic Exponent `5/7` vs. `7/5` -/

section Erratum1InflowExponent

/-- Printed tube-1 inflow adiabatic equation using exponent `5 / 7` instead of `7 / 5`. -/
def printedInflowAdiabatic1 (S : ExchangerState) (ρInt : ℝ) : Prop :=
  S.p₁ 0 / S.ρ₁ 0 ^ (5 / 7 : ℝ) = S.pInt / ρInt ^ (5 / 7 : ℝ)

/-- Unfolding formula for `printedInflowAdiabatic1`. -/
lemma printedInflowAdiabatic1_def (S : ExchangerState) (ρInt : ℝ) :
    printedInflowAdiabatic1 S ρInt =
      (S.p₁ 0 / S.ρ₁ 0 ^ (5 / 7 : ℝ) = S.pInt / ρInt ^ (5 / 7 : ℝ)) := rfl

/-- Characterization of `printedInflowAdiabatic1`. -/
@[simp, grind =]
lemma printedInflowAdiabatic1_iff {S : ExchangerState} {ρInt : ℝ} :
    printedInflowAdiabatic1 S ρInt ↔
      S.p₁ 0 / S.ρ₁ 0 ^ (5 / 7 : ℝ) = S.pInt / ρInt ^ (5 / 7 : ℝ) := Iff.rfl

/-- Printed tube-2 inflow adiabatic equation using exponent `5 / 7` instead of `7 / 5`. -/
def printedInflowAdiabatic2 (P : ExchangerParams) (S : ExchangerState) : Prop :=
  S.p₂ P.H / S.ρ₂ P.H ^ (5 / 7 : ℝ) = P.pExt / P.ρExt ^ (5 / 7 : ℝ)

/-- Unfolding formula for `printedInflowAdiabatic2`. -/
lemma printedInflowAdiabatic2_def (P : ExchangerParams) (S : ExchangerState) :
    printedInflowAdiabatic2 P S =
      (S.p₂ P.H / S.ρ₂ P.H ^ (5 / 7 : ℝ) = P.pExt / P.ρExt ^ (5 / 7 : ℝ)) := rfl

/-- Characterization of `printedInflowAdiabatic2`. -/
@[simp, grind =]
lemma printedInflowAdiabatic2_iff {P : ExchangerParams} {S : ExchangerState} :
    printedInflowAdiabatic2 P S ↔
      S.p₂ P.H / S.ρ₂ P.H ^ (5 / 7 : ℝ) = P.pExt / P.ρExt ^ (5 / 7 : ℝ) := Iff.rfl

/-- Printed dimensional inflow boundary condition predicate combining the compressible Bernoulli
equations with the `5 / 7` adiabatic relations. -/
def HasPrintedInflow57BC (P : ExchangerParams) (S : ExchangerState) : Prop :=
  (1 / 2 : ℝ) * S.u₁ 0 ^ 2 + idealGasEnthalpy P.R P.m (S.T₁ 0) =
      idealGasEnthalpy P.R P.m P.TInt ∧
    (1 / 2 : ℝ) * S.u₂ P.H ^ 2 + idealGasEnthalpy P.R P.m (S.T₂ P.H) =
      idealGasEnthalpy P.R P.m P.TExt ∧
    ∃ ρInt : ℝ, 0 < ρInt ∧ S.pInt = idealGasPressure P.R P.m ρInt P.TInt ∧
      printedInflowAdiabatic1 S ρInt ∧ printedInflowAdiabatic2 P S

/-- Unfolding formula for `HasPrintedInflow57BC`. -/
lemma hasPrintedInflow57BC_def (P : ExchangerParams) (S : ExchangerState) :
    HasPrintedInflow57BC P S =
      ((1 / 2 : ℝ) * S.u₁ 0 ^ 2 + idealGasEnthalpy P.R P.m (S.T₁ 0) =
          idealGasEnthalpy P.R P.m P.TInt ∧
        (1 / 2 : ℝ) * S.u₂ P.H ^ 2 + idealGasEnthalpy P.R P.m (S.T₂ P.H) =
          idealGasEnthalpy P.R P.m P.TExt ∧
        ∃ ρInt : ℝ, 0 < ρInt ∧ S.pInt = idealGasPressure P.R P.m ρInt P.TInt ∧
          printedInflowAdiabatic1 S ρInt ∧ printedInflowAdiabatic2 P S) := rfl

/-- Characterization of `HasPrintedInflow57BC`. -/
@[simp, grind =]
lemma hasPrintedInflow57BC_iff {P : ExchangerParams} {S : ExchangerState} :
    HasPrintedInflow57BC P S ↔
      (1 / 2 : ℝ) * S.u₁ 0 ^ 2 + idealGasEnthalpy P.R P.m (S.T₁ 0) =
          idealGasEnthalpy P.R P.m P.TInt ∧
        (1 / 2 : ℝ) * S.u₂ P.H ^ 2 + idealGasEnthalpy P.R P.m (S.T₂ P.H) =
          idealGasEnthalpy P.R P.m P.TExt ∧
        ∃ ρInt : ℝ, 0 < ρInt ∧ S.pInt = idealGasPressure P.R P.m ρInt P.TInt ∧
          printedInflowAdiabatic1 S ρInt ∧ printedInflowAdiabatic2 P S := Iff.rfl

private lemma pressure_div_rpow_of_idealGas {R m ρ T α : ℝ} (hρ : 0 < ρ) :
    idealGasPressure R m ρ T / ρ ^ α = (R / m) * T * ρ ^ (1 - α) := by
  rw [idealGasPressure_apply, Real.rpow_sub hρ, Real.rpow_one]
  have hpow : ρ ^ α ≠ 0 := (Real.rpow_pos_of_pos hρ α).ne'
  field_simp [hρ.ne', hpow]

/-- Core single-inlet incompatibility: compressible Bernoulli inflow with nonzero kinetic energy
and the physical `7/5` adiabatic law forces strict `<` in the `5/7` pressure-density quotient. -/
private lemma inlet_five_sevenths_lt_of_bernoulli
    {R m pIn ρIn TIn pRes ρRes TRes vSq : ℝ}
    (hR : 0 < R) (hm : 0 < m) (hρIn : 0 < ρIn) (hTIn : 0 < TIn)
    (hρRes : 0 < ρRes) (hTRes : 0 < TRes) (hvSq : 0 < vSq)
    (hpIn : pIn = idealGasPressure R m ρIn TIn)
    (hpRes : pRes = idealGasPressure R m ρRes TRes)
    (hbern : (1 / 2 : ℝ) * vSq + idealGasEnthalpy R m TIn = idealGasEnthalpy R m TRes)
    (had : pIn / ρIn ^ diatomicGamma = pRes / ρRes ^ diatomicGamma) :
    pIn / ρIn ^ (5 / 7 : ℝ) < pRes / ρRes ^ (5 / 7 : ℝ) := by
  have hT_lt : TIn < TRes := by
    have henth : idealGasEnthalpy R m TIn < idealGasEnthalpy R m TRes := by linarith
    rw [idealGasEnthalpy_apply, idealGasEnthalpy_apply,
      show (7 / 2 : ℝ) * (R * TIn / m) = ((7 / 2 : ℝ) * (R / m)) * TIn by ring,
      show (7 / 2 : ℝ) * (R * TRes / m) = ((7 / 2 : ℝ) * (R / m)) * TRes by ring] at henth
    have hcoeff : 0 < (7 / 2 : ℝ) * (R / m) := by positivity
    exact (mul_lt_mul_iff_right₀ hcoeff).mp henth
  have hρ_lt : ρIn < ρRes := by
    rw [hpIn, hpRes, diatomicGamma_eq, pressure_div_rpow_of_idealGas hρIn,
      pressure_div_rpow_of_idealGas hρRes] at had
    have hexp : (1 - (7 / 5 : ℝ)) = -(2 / 5 : ℝ) := by norm_num
    rw [hexp, Real.rpow_neg hρIn.le, Real.rpow_neg hρRes.le] at had
    have hRm : R / m ≠ 0 := by positivity
    have h25_in : 0 < ρIn ^ (2 / 5 : ℝ) := Real.rpow_pos_of_pos hρIn _
    have h25_res : 0 < ρRes ^ (2 / 5 : ℝ) := Real.rpow_pos_of_pos hρRes _
    have hratio : TIn * (ρIn ^ (2 / 5 : ℝ))⁻¹ = TRes * (ρRes ^ (2 / 5 : ℝ))⁻¹ := by
      refine mul_left_cancel₀ hRm ?_
      calc (R / m) * (TIn * (ρIn ^ (2 / 5 : ℝ))⁻¹)
          = (R / m) * TIn * (ρIn ^ (2 / 5 : ℝ))⁻¹ := by ring
        _ = (R / m) * TRes * (ρRes ^ (2 / 5 : ℝ))⁻¹ := had
        _ = (R / m) * (TRes * (ρRes ^ (2 / 5 : ℝ))⁻¹) := by ring
    have hpow_lt : ρIn ^ (2 / 5 : ℝ) < ρRes ^ (2 / 5 : ℝ) := by
      have hcross : TIn * ρRes ^ (2 / 5 : ℝ) = TRes * ρIn ^ (2 / 5 : ℝ) := by
        calc TIn * ρRes ^ (2 / 5 : ℝ)
            = (TIn * (ρIn ^ (2 / 5 : ℝ))⁻¹) * ρIn ^ (2 / 5 : ℝ) * ρRes ^ (2 / 5 : ℝ) := by
              field_simp [h25_in.ne']
          _ = (TRes * (ρRes ^ (2 / 5 : ℝ))⁻¹) * ρIn ^ (2 / 5 : ℝ) * ρRes ^ (2 / 5 : ℝ) := by
              rw [hratio]
          _ = TRes * ρIn ^ (2 / 5 : ℝ) := by field_simp [h25_res.ne']
      nlinarith
    exact (Real.rpow_lt_rpow_iff hρIn.le hρRes.le (by norm_num : (0 : ℝ) < 2 / 5)).mp hpow_lt
  rw [hpIn, hpRes, pressure_div_rpow_of_idealGas hρIn, pressure_div_rpow_of_idealGas hρRes,
    show (1 - (5 / 7 : ℝ)) = 2 / 7 by norm_num]
  have h27_lt : ρIn ^ (2 / 7 : ℝ) < ρRes ^ (2 / 7 : ℝ) :=
    Real.rpow_lt_rpow hρIn.le hρ_lt (by norm_num)
  have h27_pos : 0 < ρIn ^ (2 / 7 : ℝ) := Real.rpow_pos_of_pos hρIn _
  have hRm_pos : 0 < R / m := by positivity
  calc (R / m) * TIn * ρIn ^ (2 / 7 : ℝ)
      < (R / m) * TRes * ρIn ^ (2 / 7 : ℝ) := by gcongr
    _ < (R / m) * TRes * ρRes ^ (2 / 7 : ℝ) := by gcongr

/-- Universal incompatibility theorem: for any admissible parameters `P` and regular state `S`
satisfying the inlet ideal gas laws and `HasInflowBernoulliBC P S`, both printed `5/7` inflow
adiabatic relations strictly fail (`<`), so `HasPrintedInflow57BC P S` is contradictory. -/
theorem inflow57BC_inconsistent_with_bernoulli {P : ExchangerParams} {S : ExchangerState}
    (hP : P.IsAdmissible) (hS : S.IsRegular P)
    (hp₁ : S.p₁ 0 = idealGasPressure P.R P.m (S.ρ₁ 0) (S.T₁ 0))
    (hp₂ : S.p₂ P.H = idealGasPressure P.R P.m (S.ρ₂ P.H) (S.T₂ P.H))
    (hbc : HasInflowBernoulliBC P S) :
    (∀ ρInt : ℝ, 0 < ρInt → S.pInt = idealGasPressure P.R P.m ρInt P.TInt →
        S.p₁ 0 / S.ρ₁ 0 ^ (5 / 7 : ℝ) < S.pInt / ρInt ^ (5 / 7 : ℝ) ∧
          ¬ printedInflowAdiabatic1 S ρInt) ∧
      S.p₂ P.H / S.ρ₂ P.H ^ (5 / 7 : ℝ) < P.pExt / P.ρExt ^ (5 / 7 : ℝ) ∧
      ¬ printedInflowAdiabatic2 P S ∧
      ¬ HasPrintedInflow57BC P S := by
  rw [ExchangerParams.isAdmissible_iff] at hP
  rcases hP with ⟨hR, hm, _, hH, _, _, _, hTe, hTi, _, _, hρE, hpE⟩
  rw [ExchangerState.isRegular_iff] at hS
  rcases hS with ⟨_, _, hreg⟩
  rcases hreg 0 ⟨le_rfl, hH.le⟩ with ⟨hT10, _, hρ10, _, _, _, hu10, _⟩
  rcases hreg P.H ⟨hH.le, le_rfl⟩ with ⟨_, hT2H, _, hρ2H, _, _, _, hu2H⟩
  rw [hasInflowBernoulliBC_def] at hbc
  rcases hbc with ⟨hbern₁, hbern₂, ρInt₀, hρInt₀, hpInt₀, had₁, had₂⟩
  have hTInt : 0 < P.TInt := hTe.trans hTi
  have hlt₁ : ∀ ρInt : ℝ, 0 < ρInt → S.pInt = idealGasPressure P.R P.m ρInt P.TInt →
      S.p₁ 0 / S.ρ₁ 0 ^ (5 / 7 : ℝ) < S.pInt / ρInt ^ (5 / 7 : ℝ) ∧
        ¬ printedInflowAdiabatic1 S ρInt := by
    intro ρInt hρInt hpInt
    have hρ_eq : ρInt = ρInt₀ := by
      have heq : idealGasPressure P.R P.m ρInt P.TInt =
          idealGasPressure P.R P.m ρInt₀ P.TInt := hpInt.symm.trans hpInt₀
      rw [idealGasPressure_apply, idealGasPressure_apply] at heq
      have hfac : P.R * P.TInt / P.m ≠ 0 := by positivity
      exact mul_right_cancel₀ hfac heq
    subst hρ_eq
    have hlt := inlet_five_sevenths_lt_of_bernoulli hR hm hρ10 hT10 hρInt hTInt
      (sq_pos_of_pos hu10) hp₁ hpInt₀ hbern₁ had₁
    exact ⟨hlt, by rw [printedInflowAdiabatic1_iff]; exact hlt.ne⟩
  have hlt₂ : S.p₂ P.H / S.ρ₂ P.H ^ (5 / 7 : ℝ) < P.pExt / P.ρExt ^ (5 / 7 : ℝ) :=
    inlet_five_sevenths_lt_of_bernoulli hR hm hρ2H hT2H hρE hTe
      (sq_pos_of_neg hu2H) hp₂ hpE hbern₂ had₂
  refine ⟨hlt₁, hlt₂, ?_, ?_⟩
  · rw [printedInflowAdiabatic2_iff]; exact hlt₂.ne
  · rintro ⟨_, _, ρInt, hρInt, hpInt, h57_1, _⟩
    exact (hlt₁ ρInt hρInt hpInt).2 h57_1

/-- Streamline-level incompatibility directly linking the steady compressible Euler streamline
derivation to the failure of the `5 / 7` inflow equation at any non-stagnant inlet point. -/
theorem inflow57_fails_along_streamline {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {Ω : Set E} {R m TRes pRes ρRes TIn : ℝ}
    {u : E → E} {p ρ : E → ℝ} {γ : ℝ → E} {I : Set ℝ} {sRes sIn : ℝ}
    (hΩ : IsOpen Ω) (hI : Convex ℝ I) (hγΩ : ∀ s ∈ I, γ s ∈ Ω)
    (hρ : ∀ y ∈ Ω, 0 < ρ y) (heos : IsAdiabaticEOSOn Ω diatomicGamma pRes ρRes p ρ)
    (hudiff : DifferentiableOn ℝ u Ω) (hρdiff : DifferentiableOn ℝ ρ Ω)
    (heuler : ∀ y ∈ Ω, IsSteadyCompressibleEulerAt u p ρ y)
    (hstream : IsStreamline γ u I) (hsRes : sRes ∈ I) (hsIn : sIn ∈ I)
    (huRes : u (γ sRes) = 0) (hpRes : p (γ sRes) = pRes) (hρRes : ρ (γ sRes) = ρRes)
    (hR : 0 < R) (hm : 0 < m) (hρRes_pos : 0 < ρRes) (hTRes : 0 < TRes) (hTIn : 0 < TIn)
    (huIn : u (γ sIn) ≠ 0)
    (heos_res : pRes = idealGasPressure R m ρRes TRes)
    (heos_in : p (γ sIn) = idealGasPressure R m (ρ (γ sIn)) TIn) :
    p (γ sIn) / ρ (γ sIn) ^ (5 / 7 : ℝ) < pRes / ρRes ^ (5 / 7 : ℝ) := by
  obtain ⟨hbern, had⟩ := bernoulli_inflow_of_streamline hΩ hI hγΩ hρ heos hudiff hρdiff heuler
    hstream hsRes hsIn huRes hpRes hρRes hρRes_pos heos_res heos_in
  exact inlet_five_sevenths_lt_of_bernoulli hR hm (hρ (γ sIn) (hγΩ sIn hsIn)) hTIn
    hρRes_pos hTRes (sq_pos_of_pos (norm_pos_iff.mpr huIn)) heos_in heos_res hbern had

/-- Concrete regular `ExchangerState` witness on `realisticPhysicalParams` satisfying the
ideal gas law, equal counterflow mass flux, and `HasInflowBernoulliBC`. -/
noncomputable def erratum1WitnessState : ExchangerState where
  T₁ _ := realisticPhysicalParams.TInt * (9 / 16 : ℝ)
  T₂ _ := realisticPhysicalParams.TExt * (9 / 16 : ℝ)
  ρ₁ _ := (243 / 1024 : ℝ) *
    (realisticPhysicalParams.ρExt *
      Real.sqrt (realisticPhysicalParams.TExt / realisticPhysicalParams.TInt))
  ρ₂ _ := (243 / 1024 : ℝ) * realisticPhysicalParams.ρExt
  p₁ _ := idealGasPressure realisticPhysicalParams.R realisticPhysicalParams.m
    ((243 / 1024 : ℝ) * (realisticPhysicalParams.ρExt *
      Real.sqrt (realisticPhysicalParams.TExt / realisticPhysicalParams.TInt)))
    (realisticPhysicalParams.TInt * (9 / 16 : ℝ))
  p₂ _ := idealGasPressure realisticPhysicalParams.R realisticPhysicalParams.m
    ((243 / 1024 : ℝ) * realisticPhysicalParams.ρExt)
    (realisticPhysicalParams.TExt * (9 / 16 : ℝ))
  u₁ _ := (7 / 4 : ℝ) *
    Real.sqrt (realisticPhysicalParams.R * realisticPhysicalParams.TInt /
      realisticPhysicalParams.m)
  u₂ _ := -(7 / 4 : ℝ) *
    Real.sqrt (realisticPhysicalParams.R * realisticPhysicalParams.TExt /
      realisticPhysicalParams.m)
  Φ := (1701 / 4096 : ℝ) * realisticPhysicalParams.ρExt *
    Real.sqrt (realisticPhysicalParams.R * realisticPhysicalParams.TExt /
      realisticPhysicalParams.m)
  pInt := idealGasPressure realisticPhysicalParams.R realisticPhysicalParams.m
    (realisticPhysicalParams.ρExt *
      Real.sqrt (realisticPhysicalParams.TExt / realisticPhysicalParams.TInt))
    realisticPhysicalParams.TInt

@[simp, grind =] lemma erratum1WitnessState_T₁ (z : ℝ) :
    erratum1WitnessState.T₁ z = realisticPhysicalParams.TInt * (9 / 16 : ℝ) := rfl
@[simp, grind =] lemma erratum1WitnessState_T₂ (z : ℝ) :
    erratum1WitnessState.T₂ z = realisticPhysicalParams.TExt * (9 / 16 : ℝ) := rfl
@[simp, grind =] lemma erratum1WitnessState_ρ₁ (z : ℝ) : erratum1WitnessState.ρ₁ z =
    (243 / 1024 : ℝ) * (realisticPhysicalParams.ρExt *
      Real.sqrt (realisticPhysicalParams.TExt / realisticPhysicalParams.TInt)) := rfl
@[simp, grind =] lemma erratum1WitnessState_ρ₂ (z : ℝ) :
    erratum1WitnessState.ρ₂ z = (243 / 1024 : ℝ) * realisticPhysicalParams.ρExt := rfl
@[simp, grind =] lemma erratum1WitnessState_p₁ (z : ℝ) : erratum1WitnessState.p₁ z =
    idealGasPressure realisticPhysicalParams.R realisticPhysicalParams.m
      ((243 / 1024 : ℝ) * (realisticPhysicalParams.ρExt *
        Real.sqrt (realisticPhysicalParams.TExt / realisticPhysicalParams.TInt)))
      (realisticPhysicalParams.TInt * (9 / 16 : ℝ)) := rfl
@[simp, grind =] lemma erratum1WitnessState_p₂ (z : ℝ) : erratum1WitnessState.p₂ z =
    idealGasPressure realisticPhysicalParams.R realisticPhysicalParams.m
      ((243 / 1024 : ℝ) * realisticPhysicalParams.ρExt)
      (realisticPhysicalParams.TExt * (9 / 16 : ℝ)) := rfl
@[simp, grind =] lemma erratum1WitnessState_u₁ (z : ℝ) : erratum1WitnessState.u₁ z =
    (7 / 4 : ℝ) * Real.sqrt (realisticPhysicalParams.R * realisticPhysicalParams.TInt /
      realisticPhysicalParams.m) := rfl
@[simp, grind =] lemma erratum1WitnessState_u₂ (z : ℝ) : erratum1WitnessState.u₂ z =
    -(7 / 4 : ℝ) * Real.sqrt (realisticPhysicalParams.R * realisticPhysicalParams.TExt /
      realisticPhysicalParams.m) := rfl
@[simp, grind =] lemma erratum1WitnessState_Φ : erratum1WitnessState.Φ =
    (1701 / 4096 : ℝ) * realisticPhysicalParams.ρExt *
      Real.sqrt (realisticPhysicalParams.R * realisticPhysicalParams.TExt /
        realisticPhysicalParams.m) := rfl
@[simp, grind =] lemma erratum1WitnessState_pInt : erratum1WitnessState.pInt =
    idealGasPressure realisticPhysicalParams.R realisticPhysicalParams.m
      (realisticPhysicalParams.ρExt *
        Real.sqrt (realisticPhysicalParams.TExt / realisticPhysicalParams.TInt))
      realisticPhysicalParams.TInt := rfl

/-- Regularity of `erratum1WitnessState` on `realisticPhysicalParams`. -/
theorem erratum1WitnessState_isRegular :
    erratum1WitnessState.IsRegular realisticPhysicalParams := by
  have hadm := realisticPhysicalParams_isAdmissible
  rw [ExchangerParams.isAdmissible_iff] at hadm
  rcases hadm with ⟨hR, hm, _, _, _, _, _, hTe, hTi, _, _, hρE, _⟩
  have hTInt : 0 < realisticPhysicalParams.TInt := hTe.trans hTi
  have hsq₁ : 0 < Real.sqrt (realisticPhysicalParams.TExt / realisticPhysicalParams.TInt) :=
    Real.sqrt_pos.mpr (by positivity)
  have hsq₂ : 0 < Real.sqrt (realisticPhysicalParams.R * realisticPhysicalParams.TExt /
      realisticPhysicalParams.m) := Real.sqrt_pos.mpr (by positivity)
  have hsq₃ : 0 < Real.sqrt (realisticPhysicalParams.R * realisticPhysicalParams.TInt /
      realisticPhysicalParams.m) := Real.sqrt_pos.mpr (by positivity)
  rw [ExchangerState.isRegular_iff]
  refine ⟨by simp only [erratum1WitnessState_Φ]; positivity,
    by simp only [erratum1WitnessState_pInt, idealGasPressure_apply]; positivity, fun z _ ↦ ?_⟩
  simp only [erratum1WitnessState_T₁, erratum1WitnessState_T₂, erratum1WitnessState_ρ₁,
    erratum1WitnessState_ρ₂, erratum1WitnessState_p₁, erratum1WitnessState_p₂,
    erratum1WitnessState_u₁, erratum1WitnessState_u₂, idealGasPressure_apply]
  refine ⟨by positivity, by positivity, by positivity, by positivity, by positivity,
    by positivity, by positivity, ?_⟩
  linarith

/-- Ideal gas law holds pointwise for `erratum1WitnessState`. -/
theorem erratum1WitnessState_idealGas (z : ℝ) :
    erratum1WitnessState.p₁ z = idealGasPressure realisticPhysicalParams.R
      realisticPhysicalParams.m (erratum1WitnessState.ρ₁ z) (erratum1WitnessState.T₁ z) ∧
    erratum1WitnessState.p₂ z = idealGasPressure realisticPhysicalParams.R
      realisticPhysicalParams.m (erratum1WitnessState.ρ₂ z) (erratum1WitnessState.T₂ z) := by
  simp

/-- Counterflow mass-flux conservation holds pointwise for `erratum1WitnessState`. -/
theorem erratum1WitnessState_massFlux (z : ℝ) :
    erratum1WitnessState.ρ₁ z * erratum1WitnessState.u₁ z = erratum1WitnessState.Φ ∧
    erratum1WitnessState.ρ₂ z * erratum1WitnessState.u₂ z = -erratum1WitnessState.Φ := by
  have hadm := realisticPhysicalParams_isAdmissible
  rw [ExchangerParams.isAdmissible_iff] at hadm
  rcases hadm with ⟨hR, hm, _, _, _, _, _, hTe, hTi, _, _, _, _⟩
  have hTInt : 0 < realisticPhysicalParams.TInt := hTe.trans hTi
  simp only [erratum1WitnessState_ρ₁, erratum1WitnessState_u₁, erratum1WitnessState_ρ₂,
    erratum1WitnessState_u₂, erratum1WitnessState_Φ]
  constructor
  · have hprod : Real.sqrt (realisticPhysicalParams.TExt / realisticPhysicalParams.TInt) *
        Real.sqrt (realisticPhysicalParams.R * realisticPhysicalParams.TInt /
          realisticPhysicalParams.m) =
        Real.sqrt (realisticPhysicalParams.R * realisticPhysicalParams.TExt /
          realisticPhysicalParams.m) := by
      rw [← Real.sqrt_mul (by positivity)]
      congr 1; field_simp [hTInt.ne']
    calc (243 / 1024 : ℝ) * (realisticPhysicalParams.ρExt *
            Real.sqrt (realisticPhysicalParams.TExt / realisticPhysicalParams.TInt)) *
          ((7 / 4 : ℝ) * Real.sqrt (realisticPhysicalParams.R * realisticPhysicalParams.TInt /
            realisticPhysicalParams.m))
        = (1701 / 4096 : ℝ) * realisticPhysicalParams.ρExt *
            (Real.sqrt (realisticPhysicalParams.TExt / realisticPhysicalParams.TInt) *
              Real.sqrt (realisticPhysicalParams.R * realisticPhysicalParams.TInt /
                realisticPhysicalParams.m)) := by ring
      _ = (1701 / 4096 : ℝ) * realisticPhysicalParams.ρExt *
            Real.sqrt (realisticPhysicalParams.R * realisticPhysicalParams.TExt /
              realisticPhysicalParams.m) := by rw [hprod]
  · ring

/-- `erratum1WitnessState` satisfies `HasInflowBernoulliBC` on `realisticPhysicalParams`. -/
theorem erratum1WitnessState_hasInflowBernoulliBC :
    HasInflowBernoulliBC realisticPhysicalParams erratum1WitnessState := by
  have hadm := realisticPhysicalParams_isAdmissible
  rw [ExchangerParams.isAdmissible_iff] at hadm
  rcases hadm with ⟨hR, hm, _, _, _, _, _, hTe, hTi, _, _, hρE, hpE⟩
  have hTInt : 0 < realisticPhysicalParams.TInt := hTe.trans hTi
  let ρInt : ℝ := realisticPhysicalParams.ρExt *
    Real.sqrt (realisticPhysicalParams.TExt / realisticPhysicalParams.TInt)
  have hρInt : 0 < ρInt := mul_pos hρE (Real.sqrt_pos.mpr (by positivity))
  rw [hasInflowBernoulliBC_def]
  refine ⟨?_, ?_, ρInt, hρInt, rfl, ?_, ?_⟩
  · simp only [erratum1WitnessState_u₁, erratum1WitnessState_T₁, idealGasEnthalpy_apply]
    rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  · simp only [erratum1WitnessState_u₂, erratum1WitnessState_T₂, idealGasEnthalpy_apply]
    rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  · simp only [erratum1WitnessState_p₁, erratum1WitnessState_ρ₁, erratum1WitnessState_pInt,
      diatomicGamma_eq, idealGasPressure_apply]
    rw [Real.mul_rpow (by norm_num) hρInt.le, rpow_243_1024_seven_fifths]
    have hpow : ρInt ^ (7 / 5 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hρInt _).ne'
    change ((243 / 1024 : ℝ) * ρInt *
        (realisticPhysicalParams.R * (realisticPhysicalParams.TInt * (9 / 16 : ℝ)) /
          realisticPhysicalParams.m)) / ((2187 / 16384 : ℝ) * ρInt ^ (7 / 5 : ℝ)) =
      (ρInt * (realisticPhysicalParams.R * realisticPhysicalParams.TInt /
        realisticPhysicalParams.m)) / ρInt ^ (7 / 5 : ℝ)
    field_simp [hpow]; ring
  · simp only [erratum1WitnessState_p₂, erratum1WitnessState_ρ₂, diatomicGamma_eq,
      idealGasPressure_apply, hpE]
    rw [Real.mul_rpow (by norm_num) hρE.le, rpow_243_1024_seven_fifths]
    have hpow : realisticPhysicalParams.ρExt ^ (7 / 5 : ℝ) ≠ 0 :=
      (Real.rpow_pos_of_pos hρE _).ne'
    field_simp [hpow]; ring

/-- Both printed `5 / 7` inflow equations strictly fail on `erratum1WitnessState`. -/
theorem erratum1WitnessState_printedInflow57_fails :
    (∀ ρInt : ℝ, 0 < ρInt →
        erratum1WitnessState.pInt =
          idealGasPressure realisticPhysicalParams.R realisticPhysicalParams.m ρInt
            realisticPhysicalParams.TInt →
        erratum1WitnessState.p₁ 0 / erratum1WitnessState.ρ₁ 0 ^ (5 / 7 : ℝ) <
          erratum1WitnessState.pInt / ρInt ^ (5 / 7 : ℝ) ∧
          ¬ printedInflowAdiabatic1 erratum1WitnessState ρInt) ∧
      erratum1WitnessState.p₂ realisticPhysicalParams.H /
          erratum1WitnessState.ρ₂ realisticPhysicalParams.H ^ (5 / 7 : ℝ) <
        realisticPhysicalParams.pExt / realisticPhysicalParams.ρExt ^ (5 / 7 : ℝ) ∧
      ¬ printedInflowAdiabatic2 realisticPhysicalParams erratum1WitnessState ∧
      ¬ HasPrintedInflow57BC realisticPhysicalParams erratum1WitnessState :=
  inflow57BC_inconsistent_with_bernoulli realisticPhysicalParams_isAdmissible
    erratum1WitnessState_isRegular (erratum1WitnessState_idealGas 0).1
    (erratum1WitnessState_idealGas realisticPhysicalParams.H).2
    erratum1WitnessState_hasInflowBernoulliBC

end Erratum1InflowExponent

/-! ### 2. Discrepancy 2: Discrete Momentum Gravity Sign `- g' \rho` vs. `+ g' \rho` -/

section Erratum2MomentumSign

/-- Printed interior discrete momentum residual in tube 1 with `- g' * \rho_{1,j}`. -/
noncomputable def printedMom1Interior (D : DimensionlessParams) (n : ℕ) (S : DiscreteState n)
    (j : Fin n) (hj : 2 ≤ (j : ℕ)) : ℝ :=
  upwindDeriv2Back S.p₁ (gridStep n) j hj -
    (S.Φ ^ 2 / S.ρ₁ j ^ 2) * upwindDeriv2Back S.ρ₁ (gridStep n) j hj - D.g' * S.ρ₁ j

lemma printedMom1Interior_def (D : DimensionlessParams) (n : ℕ) (S : DiscreteState n)
    (j : Fin n) (hj : 2 ≤ (j : ℕ)) :
    printedMom1Interior D n S j hj =
      upwindDeriv2Back S.p₁ (gridStep n) j hj -
        (S.Φ ^ 2 / S.ρ₁ j ^ 2) * upwindDeriv2Back S.ρ₁ (gridStep n) j hj -
        D.g' * S.ρ₁ j := rfl

@[simp, grind =] lemma printedMom1Interior_apply (D : DimensionlessParams) (n : ℕ)
    (S : DiscreteState n) (j : Fin n) (hj : 2 ≤ (j : ℕ)) :
    printedMom1Interior D n S j hj =
      upwindDeriv2Back S.p₁ (gridStep n) j hj -
        (S.Φ ^ 2 / S.ρ₁ j ^ 2) * upwindDeriv2Back S.ρ₁ (gridStep n) j hj -
        D.g' * S.ρ₁ j := rfl

/-- Printed near-inflow first-order discrete momentum residual in tube 1 with
`- g' * \rho_{1,1}`. -/
noncomputable def printedMom1Near (D : DimensionlessParams) (n : ℕ) (hn : 2 ≤ n)
    (S : DiscreteState n) : ℝ :=
  let j1 : Fin n := ⟨1, by omega⟩
  upwindDeriv1Back S.p₁ (gridStep n) j1 (by simp [j1]) -
    (S.Φ ^ 2 / S.ρ₁ j1 ^ 2) * upwindDeriv1Back S.ρ₁ (gridStep n) j1 (by simp [j1]) -
    D.g' * S.ρ₁ j1

lemma printedMom1Near_def (D : DimensionlessParams) (n : ℕ) (hn : 2 ≤ n)
    (S : DiscreteState n) :
    printedMom1Near D n hn S =
      let j1 : Fin n := ⟨1, by omega⟩
      upwindDeriv1Back S.p₁ (gridStep n) j1 (by simp [j1]) -
        (S.Φ ^ 2 / S.ρ₁ j1 ^ 2) * upwindDeriv1Back S.ρ₁ (gridStep n) j1 (by simp [j1]) -
        D.g' * S.ρ₁ j1 := rfl

@[simp, grind =] lemma printedMom1Near_apply (D : DimensionlessParams) (n : ℕ) (hn : 2 ≤ n)
    (S : DiscreteState n) :
    printedMom1Near D n hn S =
      let j1 : Fin n := ⟨1, by omega⟩
      upwindDeriv1Back S.p₁ (gridStep n) j1 (by simp [j1]) -
        (S.Φ ^ 2 / S.ρ₁ j1 ^ 2) * upwindDeriv1Back S.ρ₁ (gridStep n) j1 (by simp [j1]) -
        D.g' * S.ρ₁ j1 := rfl

/-- Printed interior discrete momentum residual in tube 2 with `- g' * \rho_{2,j}`. -/
noncomputable def printedMom2Interior (D : DimensionlessParams) (n : ℕ) (S : DiscreteState n)
    (j : Fin n) (hj : (j : ℕ) + 2 < n) : ℝ :=
  upwindDeriv2Fwd S.p₂ (gridStep n) j hj -
    (S.Φ ^ 2 / S.ρ₂ j ^ 2) * upwindDeriv2Fwd S.ρ₂ (gridStep n) j hj - D.g' * S.ρ₂ j

lemma printedMom2Interior_def (D : DimensionlessParams) (n : ℕ) (S : DiscreteState n)
    (j : Fin n) (hj : (j : ℕ) + 2 < n) :
    printedMom2Interior D n S j hj =
      upwindDeriv2Fwd S.p₂ (gridStep n) j hj -
        (S.Φ ^ 2 / S.ρ₂ j ^ 2) * upwindDeriv2Fwd S.ρ₂ (gridStep n) j hj -
        D.g' * S.ρ₂ j := rfl

@[simp, grind =] lemma printedMom2Interior_apply (D : DimensionlessParams) (n : ℕ)
    (S : DiscreteState n) (j : Fin n) (hj : (j : ℕ) + 2 < n) :
    printedMom2Interior D n S j hj =
      upwindDeriv2Fwd S.p₂ (gridStep n) j hj -
        (S.Φ ^ 2 / S.ρ₂ j ^ 2) * upwindDeriv2Fwd S.ρ₂ (gridStep n) j hj -
        D.g' * S.ρ₂ j := rfl

/-- Printed near-inflow first-order discrete momentum residual in tube 2 with
`- g' * \rho_{2,n-2}`. -/
noncomputable def printedMom2Near (D : DimensionlessParams) (n : ℕ) (hn : 2 ≤ n)
    (S : DiscreteState n) : ℝ :=
  let jn2 : Fin n := ⟨n - 2, by omega⟩
  upwindDeriv1Fwd S.p₂ (gridStep n) jn2 (by dsimp [jn2]; omega) -
    (S.Φ ^ 2 / S.ρ₂ jn2 ^ 2) * upwindDeriv1Fwd S.ρ₂ (gridStep n) jn2 (by dsimp [jn2]; omega) -
    D.g' * S.ρ₂ jn2

lemma printedMom2Near_def (D : DimensionlessParams) (n : ℕ) (hn : 2 ≤ n)
    (S : DiscreteState n) :
    printedMom2Near D n hn S =
      let jn2 : Fin n := ⟨n - 2, by omega⟩
      upwindDeriv1Fwd S.p₂ (gridStep n) jn2 (by dsimp [jn2]; omega) -
        (S.Φ ^ 2 / S.ρ₂ jn2 ^ 2) * upwindDeriv1Fwd S.ρ₂ (gridStep n) jn2 (by dsimp [jn2]; omega) -
        D.g' * S.ρ₂ jn2 := rfl

@[simp, grind =] lemma printedMom2Near_apply (D : DimensionlessParams) (n : ℕ) (hn : 2 ≤ n)
    (S : DiscreteState n) :
    printedMom2Near D n hn S =
      let jn2 : Fin n := ⟨n - 2, by omega⟩
      upwindDeriv1Fwd S.p₂ (gridStep n) jn2 (by dsimp [jn2]; omega) -
        (S.Φ ^ 2 / S.ρ₂ jn2 ^ 2) * upwindDeriv1Fwd S.ρ₂ (gridStep n) jn2 (by dsimp [jn2]; omega) -
        D.g' * S.ρ₂ jn2 := rfl

private lemma repairedMom1Interior_eq (D : DimensionlessParams) (n : ℕ) (S : DiscreteState n)
    (j : Fin n) (hj : 2 ≤ (j : ℕ)) :
    repairedMom1Interior D n S j hj =
      upwindDeriv2Back S.p₁ (gridStep n) j hj -
        (S.Φ ^ 2 / S.ρ₁ j ^ 2) * upwindDeriv2Back S.ρ₁ (gridStep n) j hj +
        D.g' * S.ρ₁ j := rfl

private lemma repairedMom1Near_eq (D : DimensionlessParams) (n : ℕ) (hn : 2 ≤ n)
    (S : DiscreteState n) :
    repairedMom1Near D n hn S =
      let j1 : Fin n := ⟨1, by omega⟩
      upwindDeriv1Back S.p₁ (gridStep n) j1 (by simp [j1]) -
        (S.Φ ^ 2 / S.ρ₁ j1 ^ 2) * upwindDeriv1Back S.ρ₁ (gridStep n) j1 (by simp [j1]) +
        D.g' * S.ρ₁ j1 := rfl

private lemma repairedMom2Interior_eq (D : DimensionlessParams) (n : ℕ) (S : DiscreteState n)
    (j : Fin n) (hj : (j : ℕ) + 2 < n) :
    repairedMom2Interior D n S j hj =
      upwindDeriv2Fwd S.p₂ (gridStep n) j hj -
        (S.Φ ^ 2 / S.ρ₂ j ^ 2) * upwindDeriv2Fwd S.ρ₂ (gridStep n) j hj +
        D.g' * S.ρ₂ j := rfl

private lemma repairedMom2Near_eq (D : DimensionlessParams) (n : ℕ) (hn : 2 ≤ n)
    (S : DiscreteState n) :
    repairedMom2Near D n hn S =
      let jn2 : Fin n := ⟨n - 2, by omega⟩
      upwindDeriv1Fwd S.p₂ (gridStep n) jn2 (by dsimp [jn2]; omega) -
        (S.Φ ^ 2 / S.ρ₂ jn2 ^ 2) * upwindDeriv1Fwd S.ρ₂ (gridStep n) jn2 (by dsimp [jn2]; omega) +
        D.g' * S.ρ₂ jn2 := rfl

/-- Exact discrepancy identity for tube-1 interior momentum residuals. -/
theorem repairedMom1Interior_sub_printedMom1Interior (D : DimensionlessParams) (n : ℕ)
    (S : DiscreteState n) (j : Fin n) (hj : 2 ≤ (j : ℕ)) :
    repairedMom1Interior D n S j hj - printedMom1Interior D n S j hj =
      2 * D.g' * S.ρ₁ j := by
  rw [repairedMom1Interior_eq, printedMom1Interior_apply]; ring

/-- Exact discrepancy identity for the tube-1 near-inflow momentum residual. -/
theorem repairedMom1Near_sub_printedMom1Near (D : DimensionlessParams) (n : ℕ) (hn : 2 ≤ n)
    (S : DiscreteState n) :
    repairedMom1Near D n hn S - printedMom1Near D n hn S =
      2 * D.g' * S.ρ₁ ⟨1, by omega⟩ := by
  rw [repairedMom1Near_eq, printedMom1Near_apply]; dsimp only; ring

/-- Exact discrepancy identity for tube-2 interior momentum residuals. -/
theorem repairedMom2Interior_sub_printedMom2Interior (D : DimensionlessParams) (n : ℕ)
    (S : DiscreteState n) (j : Fin n) (hj : (j : ℕ) + 2 < n) :
    repairedMom2Interior D n S j hj - printedMom2Interior D n S j hj =
      2 * D.g' * S.ρ₂ j := by
  rw [repairedMom2Interior_eq, printedMom2Interior_apply]; ring

/-- Exact discrepancy identity for the tube-2 near-inflow momentum residual. -/
theorem repairedMom2Near_sub_printedMom2Near (D : DimensionlessParams) (n : ℕ) (hn : 2 ≤ n)
    (S : DiscreteState n) :
    repairedMom2Near D n hn S - printedMom2Near D n hn S =
      2 * D.g' * S.ρ₂ ⟨n - 2, by omega⟩ := by
  rw [repairedMom2Near_eq, printedMom2Near_apply]; dsimp only; ring

/-- Whenever `0 < D.g'` and `S` is regular, vanishing of each repaired discrete momentum equation
forces the corresponding printed equation to be strictly negative (hence nonzero). -/
theorem printedMom_lt_zero_of_repaired {D : DimensionlessParams} {n : ℕ} (hn : 3 ≤ n)
    {S : DiscreteState n} (hg : 0 < D.g') (hS : S.IsRegular) :
    (∀ (j : Fin n) (hj : 2 ≤ (j : ℕ)),
      repairedMom1Interior D n S j hj = 0 →
        printedMom1Interior D n S j hj = -(2 * D.g' * S.ρ₁ j) ∧
          printedMom1Interior D n S j hj < 0) ∧
    (repairedMom1Near D n (by omega) S = 0 →
      printedMom1Near D n (by omega) S = -(2 * D.g' * S.ρ₁ ⟨1, by omega⟩) ∧
        printedMom1Near D n (by omega) S < 0) ∧
    (∀ (j : Fin n) (hj : (j : ℕ) + 2 < n),
      repairedMom2Interior D n S j hj = 0 →
        printedMom2Interior D n S j hj = -(2 * D.g' * S.ρ₂ j) ∧
          printedMom2Interior D n S j hj < 0) ∧
    (repairedMom2Near D n (by omega) S = 0 →
      printedMom2Near D n (by omega) S = -(2 * D.g' * S.ρ₂ ⟨n - 2, by omega⟩) ∧
        printedMom2Near D n (by omega) S < 0) := by
  rw [DiscreteState.isRegular_iff] at hS
  rcases hS with ⟨_, _, hnodes⟩
  refine ⟨fun j hj h0 ↦ ?_, fun h0 ↦ ?_, fun j hj h0 ↦ ?_, fun h0 ↦ ?_⟩
  · have hsub := repairedMom1Interior_sub_printedMom1Interior D n S j hj
    have hρ : 0 < S.ρ₁ j := (hnodes j).1
    exact ⟨by linarith, by linarith [mul_pos (mul_pos zero_lt_two hg) hρ]⟩
  · have hsub := repairedMom1Near_sub_printedMom1Near D n (by omega) S
    have hρ : 0 < S.ρ₁ ⟨1, by omega⟩ := (hnodes ⟨1, by omega⟩).1
    exact ⟨by linarith, by linarith [mul_pos (mul_pos zero_lt_two hg) hρ]⟩
  · have hsub := repairedMom2Interior_sub_printedMom2Interior D n S j hj
    have hρ : 0 < S.ρ₂ j := (hnodes j).2.1
    exact ⟨by linarith, by linarith [mul_pos (mul_pos zero_lt_two hg) hρ]⟩
  · have hsub := repairedMom2Near_sub_printedMom2Near D n (by omega) S
    have hρ : 0 < S.ρ₂ ⟨n - 2, by omega⟩ := (hnodes ⟨n - 2, by omega⟩).2.1
    exact ⟨by linarith, by linarith [mul_pos (mul_pos zero_lt_two hg) hρ]⟩

private lemma continuum_mom_neg_sign_val {p ρ : ℝ → ℝ} {Φ g' z : ℝ} (hz : z ∈ Icc 0 1)
    (hρz : ρ z ≠ 0) (hp : DifferentiableOn ℝ p (Icc 0 1)) (hρ : DifferentiableOn ℝ ρ (Icc 0 1))
    (hode : HasDerivWithinAt (fun x ↦ p x + Φ ^ 2 / ρ x) (-ρ z * g') (Icc 0 1) z) :
    derivWithin p (Icc 0 1) z - (Φ ^ 2 / ρ z ^ 2) * derivWithin ρ (Icc 0 1) z - g' * ρ z =
      -(2 * g' * ρ z) := by
  have hd_p := (hp z hz).hasDerivWithinAt
  have hd_ρ := (hρ z hz).hasDerivWithinAt
  have hd_kin : HasDerivWithinAt (fun x ↦ Φ ^ 2 / ρ x)
      (-(Φ ^ 2 * derivWithin ρ (Icc 0 1) z) / ρ z ^ 2) (Icc 0 1) z := by
    convert (hd_ρ.inv hρz).const_mul (Φ ^ 2) using 1 <;> [rfl; ring]
  have hu := uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1) z hz
  have heq := ((hd_p.add hd_kin).derivWithin hu).symm.trans (hode.derivWithin hu)
  linarith [show -(Φ ^ 2 * derivWithin ρ (Icc 0 1) z) / ρ z ^ 2 =
    -(Φ ^ 2 / ρ z ^ 2) * derivWithin ρ (Icc 0 1) z by ring]

/-- Pointwise continuum momentum failure: for any regular `IsDimlessODE D S` solution with
`0 < D.g'`, replacing `+ g' * \rho_i` by `- g' * \rho_i` in the continuous ODE yields
`-(2 * D.g' * S.ρ_i z) < 0` at every `z ∈ [0, 1]`. -/
theorem dimlessODE_printedMom_lt_zero {D : DimensionlessParams} {S : DimlessState}
    (hg : 0 < D.g') (hreg : S.IsRegular) (hode : IsDimlessODE D S)
    (hρ₁ : DifferentiableOn ℝ S.ρ₁ (Icc 0 1)) (hρ₂ : DifferentiableOn ℝ S.ρ₂ (Icc 0 1))
    (hT₁ : DifferentiableOn ℝ S.T₁ (Icc 0 1)) (hT₂ : DifferentiableOn ℝ S.T₂ (Icc 0 1))
    {z : ℝ} (hz : z ∈ Icc 0 1) :
    (derivWithin S.p₁ (Icc 0 1) z - (S.Φ ^ 2 / S.ρ₁ z ^ 2) * derivWithin S.ρ₁ (Icc 0 1) z -
        D.g' * S.ρ₁ z = -(2 * D.g' * S.ρ₁ z) ∧
      derivWithin S.p₁ (Icc 0 1) z - (S.Φ ^ 2 / S.ρ₁ z ^ 2) * derivWithin S.ρ₁ (Icc 0 1) z -
        D.g' * S.ρ₁ z < 0) ∧
    (derivWithin S.p₂ (Icc 0 1) z - (S.Φ ^ 2 / S.ρ₂ z ^ 2) * derivWithin S.ρ₂ (Icc 0 1) z -
        D.g' * S.ρ₂ z = -(2 * D.g' * S.ρ₂ z) ∧
      derivWithin S.p₂ (Icc 0 1) z - (S.Φ ^ 2 / S.ρ₂ z ^ 2) * derivWithin S.ρ₂ (Icc 0 1) z -
        D.g' * S.ρ₂ z < 0) := by
  rw [DimlessState.isRegular_iff] at hreg
  rw [isDimlessODE_def] at hode
  have hp₁ : DifferentiableOn ℝ S.p₁ (Icc 0 1) := (hT₁.mul hρ₁).congr (fun x hx ↦ (hode x hx).1)
  have hp₂ : DifferentiableOn ℝ S.p₂ (Icc 0 1) :=
    (hT₂.mul hρ₂).congr (fun x hx ↦ (hode x hx).2.1)
  have h1ρ := (hreg.2.2 z hz).2.2.1
  have h2ρ := (hreg.2.2 z hz).2.2.2.1
  have hv₁ := continuum_mom_neg_sign_val hz h1ρ.ne' hp₁ hρ₁ (hode z hz).2.2.1
  have hv₂ := continuum_mom_neg_sign_val hz h2ρ.ne' hp₂ hρ₂ (hode z hz).2.2.2.1
  exact ⟨⟨hv₁, by linarith [mul_pos (mul_pos zero_lt_two hg) h1ρ]⟩,
    ⟨hv₂, by linarith [mul_pos (mul_pos zero_lt_two hg) h2ρ]⟩⟩

/-- Uniform failure of consistency for the printed momentum discretization: for any $C^3([0, 1])$
regular solution `S` of `IsDimlessSolution D S` with `0 < D.g'`, there exist `c > 0` and
`N₀ ≥ 3` such that for all `n ≥ N₀`, every printed discrete momentum residual evaluated on
`S.sampleGrid n` is bounded above by `-c < 0`. -/
theorem printedMom_sampleGrid_bounded_away {D : DimensionlessParams} {S : DimlessState}
    (hg : 0 < D.g') (hsol : IsDimlessSolution D S)
    (hρ₁ : ContDiffOn ℝ 3 S.ρ₁ (Icc 0 1)) (hρ₂ : ContDiffOn ℝ 3 S.ρ₂ (Icc 0 1))
    (hT₁ : ContDiffOn ℝ 3 S.T₁ (Icc 0 1)) (hT₂ : ContDiffOn ℝ 3 S.T₂ (Icc 0 1)) :
    ∃ c > 0, ∃ N₀ : ℕ, ∃ (_hN₀ : 3 ≤ N₀), ∀ (n : ℕ) (hn : N₀ ≤ n),
      let G := S.sampleGrid n
      printedMom1Near D n (by omega) G ≤ -c ∧
      printedMom2Near D n (by omega) G ≤ -c ∧
      (∀ (j : Fin n) (hj : 2 ≤ (j : ℕ)), printedMom1Interior D n G j hj ≤ -c) ∧
      (∀ (j : Fin n) (hj : (j : ℕ) + 2 < n), printedMom2Interior D n G j hj ≤ -c) := by
  obtain ⟨C₁, hC₁, C₂, hC₂, hcons⟩ :=
    discreteResidual_sampleGrid_consistency hsol hρ₁ hρ₂ hT₁ hT₂
  have hsol' := hsol; rw [isDimlessSolution_iff] at hsol'
  have hreg := hsol'.1; rw [DimlessState.isRegular_iff] at hreg
  have hne : (Icc (0 : ℝ) 1).Nonempty := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
  obtain ⟨y₁, hy₁, hmin₁⟩ := isCompact_Icc.exists_isMinOn hne hρ₁.continuousOn
  obtain ⟨y₂, hy₂, hmin₂⟩ := isCompact_Icc.exists_isMinOn hne hρ₂.continuousOn
  let ρMin : ℝ := min (S.ρ₁ y₁) (S.ρ₂ y₂)
  have hρMin : 0 < ρMin := lt_min (hreg.2.2 y₁ hy₁).2.2.1 (hreg.2.2 y₂ hy₂).2.2.2.1
  let c : ℝ := D.g' * ρMin
  have hc : 0 < c := mul_pos hg hρMin
  let N₀ : ℕ := max 3 (Nat.ceil (max C₁ C₂ / c) + 2)
  refine ⟨c, hc, N₀, le_max_left _ _, fun n hn ↦ ?_⟩
  have hn3 : 3 ≤ n := (le_max_left _ _).trans hn
  have hstep_pos : 0 < gridStep n := gridStep_pos (by omega)
  have hn3' : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hstep_le_one : gridStep n ≤ 1 := by
    rw [gridStep_apply]; refine div_le_one_of_le₀ ?_ (by linarith)
    linarith
  have hN_ge : (Nat.ceil (max C₁ C₂ / c) : ℝ) + 1 ≤ (n : ℝ) - 1 := by
    have hnat : Nat.ceil (max C₁ C₂ / c) + 2 ≤ n := (le_max_right _ _).trans hn
    have hcast : (Nat.ceil (max C₁ C₂ / c) : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hnat
    linarith
  have hratio_le : max C₁ C₂ / c ≤ (n : ℝ) - 1 := by
    have hceil : max C₁ C₂ / c ≤ (Nat.ceil (max C₁ C₂ / c) : ℝ) := Nat.le_ceil _
    linarith
  have hmax_step : max C₁ C₂ * gridStep n ≤ c := by
    rw [gridStep_apply, mul_one_div]
    refine (div_le_iff₀ (by linarith : (0 : ℝ) < (n : ℝ) - 1)).mpr ?_
    exact (div_le_iff₀ hc).mp hratio_le |>.trans_eq (mul_comm _ _)
  have hC₁_step : C₁ * gridStep n ≤ c :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hstep_pos.le).trans hmax_step
  have hC₂_step : C₂ * gridStep n ^ 2 ≤ c := by
    calc C₂ * gridStep n ^ 2
        = (C₂ * gridStep n) * gridStep n := by ring
      _ ≤ (max C₁ C₂ * gridStep n) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) hstep_pos.le)
            hstep_le_one hstep_pos.le (mul_nonneg (hC₁.trans (le_max_left _ _)) hstep_pos.le)
      _ = max C₁ C₂ * gridStep n := mul_one _
      _ ≤ c := hmax_step
  obtain ⟨_, _, _, _, _, _, hm1n, hm2n, _, _, hm1i, hm2i, _, _⟩ := hcons n hn3
  have hρ₁_node : ∀ j : Fin n, ρMin ≤ S.ρ₁ (gridNode n j) := fun j ↦
    (min_le_left _ _).trans (hmin₁ (gridNode_mem_Icc (by omega) j))
  have hρ₂_node : ∀ j : Fin n, ρMin ≤ S.ρ₂ (gridNode n j) := fun j ↦
    (min_le_right _ _).trans (hmin₂ (gridNode_mem_Icc (by omega) j))
  refine ⟨?_, ?_, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · have hsub := repairedMom1Near_sub_printedMom1Near D n (by omega) (S.sampleGrid n)
    rw [DimlessState.sampleGrid_ρ₁] at hsub
    have hrep := (abs_le.mp hm1n).2.trans hC₁_step
    have hρ :=
      mul_le_mul_of_nonneg_left (hρ₁_node ⟨1, by omega⟩) (by positivity : (0 : ℝ) ≤ 2 * D.g')
    linarith
  · have hsub := repairedMom2Near_sub_printedMom2Near D n (by omega) (S.sampleGrid n)
    rw [DimlessState.sampleGrid_ρ₂] at hsub
    have hrep := (abs_le.mp hm2n).2.trans hC₁_step
    have hρ :=
      mul_le_mul_of_nonneg_left (hρ₂_node ⟨n - 2, by omega⟩) (by positivity : (0 : ℝ) ≤ 2 * D.g')
    linarith
  · have hsub := repairedMom1Interior_sub_printedMom1Interior D n (S.sampleGrid n) j hj
    rw [DimlessState.sampleGrid_ρ₁] at hsub
    have hrep := (abs_le.mp (hm1i j hj)).2.trans hC₂_step
    have hρ := mul_le_mul_of_nonneg_left (hρ₁_node j) (by positivity : (0 : ℝ) ≤ 2 * D.g')
    linarith
  · have hsub := repairedMom2Interior_sub_printedMom2Interior D n (S.sampleGrid n) j hj
    rw [DimlessState.sampleGrid_ρ₂] at hsub
    have hrep := (abs_le.mp (hm2i j hj)).2.trans hC₂_step
    have hρ := mul_le_mul_of_nonneg_left (hρ₂_node j) (by positivity : (0 : ℝ) ≤ 2 * D.g')
    linarith

private lemma not_tendsto_zero_of_eventually_le_neg {f : ℕ → ℝ} {c : ℝ} {N₀ : ℕ}
    (hc : 0 < c) (hf : ∀ n ≥ N₀, f n ≤ -c) : ¬ Tendsto f atTop (𝓝 0) := by
  intro ht
  have hmem : Ioi (-c) ∈ 𝓝 (0 : ℝ) := isOpen_Ioi.mem_nhds (by rw [mem_Ioi]; linarith)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (ht.eventually hmem)
  have hge : -c < f (max N₀ N₁) := hN₁ (max N₀ N₁) (le_max_right _ _)
  have hle := hf (max N₀ N₁) (le_max_left _ _)
  exact absurd (lt_of_lt_of_le hge hle) (lt_irrefl _)

/-- Under mesh refinement `n → ∞`, none of the four printed discrete momentum residuals evaluated
on `S.sampleGrid n` converges to `0` for any $C^3([0, 1])$ regular `IsDimlessSolution` with
`0 < D.g'`. -/
theorem printedMom_sampleGrid_not_tendsto_zero {D : DimensionlessParams} {S : DimlessState}
    (hg : 0 < D.g') (hsol : IsDimlessSolution D S)
    (hρ₁ : ContDiffOn ℝ 3 S.ρ₁ (Icc 0 1)) (hρ₂ : ContDiffOn ℝ 3 S.ρ₂ (Icc 0 1))
    (hT₁ : ContDiffOn ℝ 3 S.T₁ (Icc 0 1)) (hT₂ : ContDiffOn ℝ 3 S.T₂ (Icc 0 1)) :
    ¬ Tendsto (fun n : ℕ ↦ printedMom1Near D (n + 3) (by omega) (S.sampleGrid (n + 3)))
        atTop (𝓝 0) ∧
      ¬ Tendsto (fun n : ℕ ↦ printedMom2Near D (n + 3) (by omega) (S.sampleGrid (n + 3)))
        atTop (𝓝 0) ∧
      ¬ Tendsto (fun n : ℕ ↦
          printedMom1Interior D (n + 3) (S.sampleGrid (n + 3)) ⟨2, by omega⟩ (by simp))
        atTop (𝓝 0) ∧
      ¬ Tendsto (fun n : ℕ ↦
          printedMom2Interior D (n + 3) (S.sampleGrid (n + 3)) ⟨0, by omega⟩ (by dsimp; omega))
        atTop (𝓝 0) := by
  obtain ⟨c, hc, N₀, _, hb⟩ := printedMom_sampleGrid_bounded_away hg hsol hρ₁ hρ₂ hT₁ hT₂
  refine ⟨not_tendsto_zero_of_eventually_le_neg (N₀ := N₀) hc (fun n hn ↦ ?_),
    not_tendsto_zero_of_eventually_le_neg (N₀ := N₀) hc (fun n hn ↦ ?_),
    not_tendsto_zero_of_eventually_le_neg (N₀ := N₀) hc (fun n hn ↦ ?_),
    not_tendsto_zero_of_eventually_le_neg (N₀ := N₀) hc (fun n hn ↦ ?_)⟩
  · exact (hb (n + 3) (by omega)).1
  · exact (hb (n + 3) (by omega)).2.1
  · exact (hb (n + 3) (by omega)).2.2.1 ⟨2, by omega⟩ (by simp)
  · exact (hb (n + 3) (by omega)).2.2.2 ⟨0, by omega⟩ (by dsimp; omega)

private lemma not_exists_bound_gridStep_of_le_neg {f : (n : ℕ) → 3 ≤ n → ℝ} {c : ℝ} {N₀ : ℕ}
    (hc : 0 < c) (hN₀ : 3 ≤ N₀) (hf : ∀ n (hn : N₀ ≤ n), f n (hN₀.trans hn) ≤ -c) :
    ¬ ∃ C : ℝ, ∀ n (hn : 3 ≤ n), |f n hn| ≤ C * gridStep n := by
  rintro ⟨C, hC⟩
  let n : ℕ := max N₀ (Nat.ceil (max C 0 / c) + 2)
  have hnN : N₀ ≤ n := le_max_left _ _
  have hn3 : 3 ≤ n := hN₀.trans hnN
  have hle := hf n hnN
  have hneg : c ≤ |f n hn3| := by rw [abs_of_neg (by linarith)]; linarith
  have hbd := hC n hn3
  have hstep_pos : 0 < gridStep n := gridStep_pos (by omega)
  have hn_cast : (Nat.ceil (max C 0 / c) : ℝ) + 2 ≤ n := by
    exact_mod_cast (le_max_right N₀ (Nat.ceil (max C 0 / c) + 2))
  have hceil : max C 0 / c ≤ (Nat.ceil (max C 0 / c) : ℝ) := Nat.le_ceil _
  have hden : max C 0 / c < (n : ℝ) - 1 := by linarith
  have hC_step : C * gridStep n < c := by
    calc C * gridStep n
        ≤ max C 0 * gridStep n := mul_le_mul_of_nonneg_right (le_max_left _ _) hstep_pos.le
      _ = max C 0 / ((n : ℝ) - 1) := by rw [gridStep_apply, mul_one_div]
      _ < c := (div_lt_iff₀ (by linarith : (0 : ℝ) < (n : ℝ) - 1)).mpr
          ((div_lt_iff₀ hc).mp hden |>.trans_eq (mul_comm _ _))
  linarith [hneg.trans hbd]

private lemma not_exists_bound_gridStep_sq_of_le_neg {f : (n : ℕ) → 3 ≤ n → ℝ} {c : ℝ} {N₀ : ℕ}
    (hc : 0 < c) (hN₀ : 3 ≤ N₀) (hf : ∀ n (hn : N₀ ≤ n), f n (hN₀.trans hn) ≤ -c) :
    ¬ ∃ C : ℝ, ∀ n (hn : 3 ≤ n), |f n hn| ≤ C * gridStep n ^ 2 := by
  rintro ⟨C, hC⟩
  refine not_exists_bound_gridStep_of_le_neg hc hN₀ hf ⟨C, fun n hn ↦ ?_⟩
  have hstep_pos : 0 < gridStep n := gridStep_pos (by omega)
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hstep_le_one : gridStep n ≤ 1 := by
    rw [gridStep_apply]; refine div_le_one_of_le₀ ?_ (by linarith); linarith
  have hCnn : 0 ≤ C :=
    nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hC n hn)) (pow_pos hstep_pos 2)
  calc |f n hn|
      ≤ C * gridStep n ^ 2 := hC n hn
    _ ≤ C * (gridStep n * 1) := by
        rw [sq]; exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hstep_le_one hstep_pos.le) hCnn
    _ = C * gridStep n := by rw [mul_one]

/-- None of the printed momentum residuals satisfies an `O(\Delta z)` (or `O(\Delta z^2)`)
consistency bound on `S.sampleGrid n` for any $C^3([0, 1])$ regular `IsDimlessSolution` with
`0 < D.g'`. -/
theorem printedMom_sampleGrid_not_consistent {D : DimensionlessParams} {S : DimlessState}
    (hg : 0 < D.g') (hsol : IsDimlessSolution D S)
    (hρ₁ : ContDiffOn ℝ 3 S.ρ₁ (Icc 0 1)) (hρ₂ : ContDiffOn ℝ 3 S.ρ₂ (Icc 0 1))
    (hT₁ : ContDiffOn ℝ 3 S.T₁ (Icc 0 1)) (hT₂ : ContDiffOn ℝ 3 S.T₂ (Icc 0 1)) :
    (¬ ∃ C : ℝ, ∀ (n : ℕ) (hn : 3 ≤ n),
      |printedMom1Near D n (by omega) (S.sampleGrid n)| ≤ C * gridStep n) ∧
    (¬ ∃ C : ℝ, ∀ (n : ℕ) (hn : 3 ≤ n),
      |printedMom2Near D n (by omega) (S.sampleGrid n)| ≤ C * gridStep n) ∧
    (¬ ∃ C : ℝ, ∀ (n : ℕ) (hn : 3 ≤ n) (j : Fin n) (hj : 2 ≤ (j : ℕ)),
      |printedMom1Interior D n (S.sampleGrid n) j hj| ≤ C * gridStep n ^ 2) ∧
    (¬ ∃ C : ℝ, ∀ (n : ℕ) (hn : 3 ≤ n) (j : Fin n) (hj : (j : ℕ) + 2 < n),
      |printedMom2Interior D n (S.sampleGrid n) j hj| ≤ C * gridStep n ^ 2) := by
  obtain ⟨c, hc, N₀, hN₀, hb⟩ := printedMom_sampleGrid_bounded_away hg hsol hρ₁ hρ₂ hT₁ hT₂
  refine ⟨not_exists_bound_gridStep_of_le_neg hc hN₀ (fun n hn ↦ (hb n hn).1),
    not_exists_bound_gridStep_of_le_neg hc hN₀ (fun n hn ↦ (hb n hn).2.1), ?_, ?_⟩
  · rintro ⟨C, hC⟩
    exact not_exists_bound_gridStep_sq_of_le_neg (f := fun n hn ↦
        printedMom1Interior D n (S.sampleGrid n) ⟨2, by omega⟩ (by simp)) hc hN₀
      (fun n hn ↦ (hb n hn).2.2.1 ⟨2, by omega⟩ (by simp))
      ⟨C, fun n hn ↦ hC n hn ⟨2, by omega⟩ (by simp)⟩
  · rintro ⟨C, hC⟩
    exact not_exists_bound_gridStep_sq_of_le_neg (f := fun n hn ↦
        printedMom2Interior D n (S.sampleGrid n) ⟨0, by omega⟩ (by dsimp; omega)) hc hN₀
      (fun n hn ↦ (hb n hn).2.2.2 ⟨0, by omega⟩ (by dsimp; omega))
      ⟨C, fun n hn ↦ hC n hn ⟨0, by omega⟩ (by dsimp; omega)⟩

/-- Concrete regular `DiscreteState n` witness on `realisticDimlessParams` with constant density
`1` and exact hydrostatic pressure `1 + g' (1 - z)` in both tubes. -/
noncomputable def erratum2Witness (n : ℕ) : DiscreteState n where
  ρ₁ _ := 1
  ρ₂ _ := 1
  T₁ j := 1 + realisticDimlessParams.g' * (1 - gridNode n j)
  T₂ j := 1 + realisticDimlessParams.g' * (1 - gridNode n j)
  Φ := 1 / 2
  pInt := 1 + realisticDimlessParams.g'

@[simp, grind =] lemma erratum2Witness_ρ₁ (n : ℕ) (j : Fin n) :
    (erratum2Witness n).ρ₁ j = 1 := rfl
@[simp, grind =] lemma erratum2Witness_ρ₂ (n : ℕ) (j : Fin n) :
    (erratum2Witness n).ρ₂ j = 1 := rfl
@[simp, grind =] lemma erratum2Witness_T₁ (n : ℕ) (j : Fin n) :
    (erratum2Witness n).T₁ j = 1 + realisticDimlessParams.g' * (1 - gridNode n j) := rfl
@[simp, grind =] lemma erratum2Witness_T₂ (n : ℕ) (j : Fin n) :
    (erratum2Witness n).T₂ j = 1 + realisticDimlessParams.g' * (1 - gridNode n j) := rfl
@[simp, grind =] lemma erratum2Witness_Φ (n : ℕ) : (erratum2Witness n).Φ = 1 / 2 := rfl
@[simp, grind =] lemma erratum2Witness_pInt (n : ℕ) :
    (erratum2Witness n).pInt = 1 + realisticDimlessParams.g' := rfl

/-- Regularity of `erratum2Witness n` for every grid size `n ≥ 2`. -/
theorem erratum2Witness_isRegular {n : ℕ} (hn : 2 ≤ n) : (erratum2Witness n).IsRegular := by
  have hg : 0 < realisticDimlessParams.g' := realisticDimlessParams_isStrictlyConductive.2.1
  rw [DiscreteState.isRegular_iff]
  refine ⟨by simp only [erratum2Witness_Φ]; norm_num,
    by simp only [erratum2Witness_pInt]; linarith, fun j ↦ ?_⟩
  have hmem := gridNode_mem_Icc hn j
  have hT : 0 < 1 + realisticDimlessParams.g' * (1 - gridNode n j) := by
    nlinarith [hmem.1, hmem.2]
  simp only [erratum2Witness_ρ₁, erratum2Witness_ρ₂, erratum2Witness_T₁, erratum2Witness_T₂]
  exact ⟨zero_lt_one, zero_lt_one, hT, hT⟩

private lemma erratum2Witness_p_eq (n : ℕ) :
    (erratum2Witness n).p₁ = (fun j ↦ (1 + realisticDimlessParams.g') -
        realisticDimlessParams.g' * gridNode n j) ∧
      (erratum2Witness n).p₂ = (fun j ↦ (1 + realisticDimlessParams.g') -
        realisticDimlessParams.g' * gridNode n j) := by
  constructor <;> funext j <;> simp [DiscreteState.p₁_apply, DiscreteState.p₂_apply] <;> ring

private lemma erratum2Witness_stencils {n : ℕ} (hn : 3 ≤ n) :
    let g := realisticDimlessParams.g'
    (∀ (j : Fin n) (hj : 2 ≤ (j : ℕ)),
      upwindDeriv2Back (erratum2Witness n).p₁ (gridStep n) j hj = -g ∧
      upwindDeriv2Back (erratum2Witness n).ρ₁ (gridStep n) j hj = 0) ∧
    (∀ (j : Fin n) (hj : 1 ≤ (j : ℕ)),
      upwindDeriv1Back (erratum2Witness n).p₁ (gridStep n) j hj = -g ∧
      upwindDeriv1Back (erratum2Witness n).ρ₁ (gridStep n) j hj = 0) ∧
    (∀ (j : Fin n) (hj : (j : ℕ) + 2 < n),
      upwindDeriv2Fwd (erratum2Witness n).p₂ (gridStep n) j hj = -g ∧
      upwindDeriv2Fwd (erratum2Witness n).ρ₂ (gridStep n) j hj = 0) ∧
    (∀ (j : Fin n) (hj : (j : ℕ) + 1 < n),
      upwindDeriv1Fwd (erratum2Witness n).p₂ (gridStep n) j hj = -g ∧
      upwindDeriv1Fwd (erratum2Witness n).ρ₂ (gridStep n) j hj = 0) := by
  have hstep : gridStep n ≠ 0 := (gridStep_pos (by omega : 2 ≤ n)).ne'
  obtain ⟨hp₁, hp₂⟩ := erratum2Witness_p_eq n
  let fP : ℝ → ℝ := fun x ↦
    (0 : ℝ) * x ^ 2 + (-realisticDimlessParams.g') * x + (1 + realisticDimlessParams.g')
  let fPa : ℝ → ℝ := fun x ↦ (-realisticDimlessParams.g') * x + (1 + realisticDimlessParams.g')
  let fR : ℝ → ℝ := fun x ↦ (0 : ℝ) * x ^ 2 + 0 * x + 1
  let fRa : ℝ → ℝ := fun x ↦ (0 : ℝ) * x + 1
  have hρ₁ : (erratum2Witness n).ρ₁ = fun k ↦ fR (gridNode n k) := by
    funext k; dsimp only [fR]; simp only [erratum2Witness_ρ₁, zero_mul, add_zero, zero_add]
  have hρ₂ : (erratum2Witness n).ρ₂ = fun k ↦ fR (gridNode n k) := by
    funext k; dsimp only [fR]; simp only [erratum2Witness_ρ₂, zero_mul, add_zero, zero_add]
  have hp₁' : (erratum2Witness n).p₁ = fun k ↦ fP (gridNode n k) := by
    rw [hp₁]; funext k; dsimp only [fP]; ring
  have hp₂' : (erratum2Witness n).p₂ = fun k ↦ fP (gridNode n k) := by
    rw [hp₂]; funext k; dsimp only [fP]; ring
  have hρ₁a : (erratum2Witness n).ρ₁ = fun k ↦ fRa (gridNode n k) := by
    funext k; dsimp only [fRa]; simp only [erratum2Witness_ρ₁, zero_mul, zero_add]
  have hρ₂a : (erratum2Witness n).ρ₂ = fun k ↦ fRa (gridNode n k) := by
    funext k; dsimp only [fRa]; simp only [erratum2Witness_ρ₂, zero_mul, zero_add]
  have hp₁a : (erratum2Witness n).p₁ = fun k ↦ fPa (gridNode n k) := by
    rw [hp₁]; funext k; dsimp only [fPa]; ring
  have hp₂a : (erratum2Witness n).p₂ = fun k ↦ fPa (gridNode n k) := by
    rw [hp₂]; funext k; dsimp only [fPa]; ring
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · rw [hp₁', hρ₁, upwindDeriv2Back_sample fP, upwindDeriv2Back_sample fR]
    dsimp only [fP, fR]
    rw [upwindStencil2Back_quadratic _ _ _ _ _ hstep, upwindStencil2Back_quadratic _ _ _ _ _ hstep]
    exact ⟨by ring, by ring⟩
  · rw [hp₁a, hρ₁a, upwindDeriv1Back_sample fPa, upwindDeriv1Back_sample fRa]
    dsimp only [fPa, fRa]
    rw [upwindStencil1Back_affine _ _ _ _ hstep, upwindStencil1Back_affine _ _ _ _ hstep]
    exact ⟨rfl, rfl⟩
  · rw [hp₂', hρ₂, upwindDeriv2Fwd_sample fP, upwindDeriv2Fwd_sample fR]
    dsimp only [fP, fR]
    rw [upwindStencil2Fwd_quadratic _ _ _ _ _ hstep, upwindStencil2Fwd_quadratic _ _ _ _ _ hstep]
    exact ⟨by ring, by ring⟩
  · rw [hp₂a, hρ₂a, upwindDeriv1Fwd_sample fPa, upwindDeriv1Fwd_sample fRa]
    dsimp only [fPa, fRa]
    rw [upwindStencil1Fwd_affine _ _ _ _ hstep, upwindStencil1Fwd_affine _ _ _ _ hstep]
    exact ⟨rfl, rfl⟩

/-- On `erratum2Witness n` (`n ≥ 3`), all four repaired discrete momentum equations vanish
identically (together with both exit pressure boundary conditions). -/
theorem erratum2Witness_repairedMom_zero {n : ℕ} (hn : 3 ≤ n) :
    (∀ (j : Fin n) (hj : 2 ≤ (j : ℕ)),
      repairedMom1Interior realisticDimlessParams n (erratum2Witness n) j hj = 0) ∧
    repairedMom1Near realisticDimlessParams n (by omega) (erratum2Witness n) = 0 ∧
    (∀ (j : Fin n) (hj : (j : ℕ) + 2 < n),
      repairedMom2Interior realisticDimlessParams n (erratum2Witness n) j hj = 0) ∧
    repairedMom2Near realisticDimlessParams n (by omega) (erratum2Witness n) = 0 ∧
    discBC5 n (by omega) (erratum2Witness n) = 0 ∧
    discBC6 n (by omega) (erratum2Witness n) = 0 := by
  obtain ⟨hs1i, hs1n, hs2i, hs2n⟩ := erratum2Witness_stencils hn
  refine ⟨fun j hj ↦ ?_, ?_, fun j hj ↦ ?_, ?_, ?_, ?_⟩
  · rw [repairedMom1Interior_eq, (hs1i j hj).1, (hs1i j hj).2, erratum2Witness_ρ₁]; ring
  · rw [repairedMom1Near_eq]; dsimp only
    rw [(hs1n ⟨1, by omega⟩ (by simp)).1, (hs1n ⟨1, by omega⟩ (by simp)).2, erratum2Witness_ρ₁]
    ring
  · rw [repairedMom2Interior_eq, (hs2i j hj).1, (hs2i j hj).2, erratum2Witness_ρ₂]; ring
  · rw [repairedMom2Near_eq]; dsimp only
    rw [(hs2n ⟨n - 2, by omega⟩ (by dsimp; omega)).1,
      (hs2n ⟨n - 2, by omega⟩ (by dsimp; omega)).2, erratum2Witness_ρ₂]
    ring
  · change (erratum2Witness n).p₁ ⟨n - 1, by omega⟩ - 1 = 0
    rw [DiscreteState.p₁_apply, erratum2Witness_T₁, erratum2Witness_ρ₁,
      gridNode_last (by omega : 2 ≤ n)]
    ring
  · change (erratum2Witness n).p₂ ⟨0, by omega⟩ - (erratum2Witness n).pInt = 0
    rw [DiscreteState.p₂_apply, erratum2Witness_T₂, erratum2Witness_ρ₂, erratum2Witness_pInt,
      gridNode_zero_mk (by omega : 1 ≤ n)]
    ring

/-- On `erratum2Witness n` (`n ≥ 3`), all four printed discrete momentum equations equal
`-2 * realisticDimlessParams.g' < 0` and thus strictly fail. -/
theorem erratum2Witness_printedMom_lt_zero {n : ℕ} (hn : 3 ≤ n) :
    (∀ (j : Fin n) (hj : 2 ≤ (j : ℕ)),
      printedMom1Interior realisticDimlessParams n (erratum2Witness n) j hj =
        -(2 * realisticDimlessParams.g') ∧
      printedMom1Interior realisticDimlessParams n (erratum2Witness n) j hj < 0) ∧
    (printedMom1Near realisticDimlessParams n (by omega) (erratum2Witness n) =
        -(2 * realisticDimlessParams.g') ∧
      printedMom1Near realisticDimlessParams n (by omega) (erratum2Witness n) < 0) ∧
    (∀ (j : Fin n) (hj : (j : ℕ) + 2 < n),
      printedMom2Interior realisticDimlessParams n (erratum2Witness n) j hj =
        -(2 * realisticDimlessParams.g') ∧
      printedMom2Interior realisticDimlessParams n (erratum2Witness n) j hj < 0) ∧
    (printedMom2Near realisticDimlessParams n (by omega) (erratum2Witness n) =
        -(2 * realisticDimlessParams.g') ∧
      printedMom2Near realisticDimlessParams n (by omega) (erratum2Witness n) < 0) := by
  have hg : 0 < realisticDimlessParams.g' := realisticDimlessParams_isStrictlyConductive.2.1
  obtain ⟨hm1i, hm1n, hm2i, hm2n⟩ :=
    printedMom_lt_zero_of_repaired hn hg (erratum2Witness_isRegular (by omega))
  obtain ⟨hr1i, hr1n, hr2i, hr2n, _, _⟩ := erratum2Witness_repairedMom_zero hn
  refine ⟨fun j hj ↦ ?_, ?_, fun j hj ↦ ?_, ?_⟩
  · simpa [erratum2Witness_ρ₁] using hm1i j hj (hr1i j hj)
  · simpa [erratum2Witness_ρ₁] using hm1n hr1n
  · simpa [erratum2Witness_ρ₂] using hm2i j hj (hr2i j hj)
  · simpa [erratum2Witness_ρ₂] using hm2n hr2n

end Erratum2MomentumSign

/-! ### 3. Discrepancy 3: Discrete Tube-1 Inflow Adiabatic Boundary Condition -/

section Erratum3DiscBC2

/-- Printed tube-1 inflow adiabatic boundary residual at node `0`, replacing the interior
reservoir term `p_{\mathrm{int}}' / (\rho_{\mathrm{int}}')^{7/5}` with `1`. -/
noncomputable def printedDiscBC2 (n : ℕ) (hn : 1 ≤ n) (S : DiscreteState n) : ℝ :=
  S.p₁ ⟨0, hn⟩ / S.ρ₁ ⟨0, hn⟩ ^ (7 / 5 : ℝ) - 1

lemma printedDiscBC2_def (n : ℕ) (hn : 1 ≤ n) (S : DiscreteState n) :
    printedDiscBC2 n hn S = S.p₁ ⟨0, hn⟩ / S.ρ₁ ⟨0, hn⟩ ^ (7 / 5 : ℝ) - 1 := rfl

@[simp, grind =] lemma printedDiscBC2_apply (n : ℕ) (hn : 1 ≤ n) (S : DiscreteState n) :
    printedDiscBC2 n hn S = S.p₁ ⟨0, hn⟩ / S.ρ₁ ⟨0, hn⟩ ^ (7 / 5 : ℝ) - 1 := rfl

private lemma repairedDiscBC2_eq (D : DimensionlessParams) (n : ℕ) (hn : 1 ≤ n)
    (S : DiscreteState n) :
    repairedDiscBC2 D n hn S =
      S.p₁ ⟨0, hn⟩ / S.ρ₁ ⟨0, hn⟩ ^ diatomicGamma -
        S.pInt / (S.pInt / D.TInt') ^ diatomicGamma := rfl

/-- Exact discrepancy identity between `repairedDiscBC2` and `printedDiscBC2`. -/
theorem repairedDiscBC2_sub_printedDiscBC2 (D : DimensionlessParams) (n : ℕ) (hn : 1 ≤ n)
    (S : DiscreteState n) :
    repairedDiscBC2 D n hn S - printedDiscBC2 n hn S =
      1 - S.pInt / (S.pInt / D.TInt') ^ diatomicGamma := by
  rw [repairedDiscBC2_eq, printedDiscBC2_apply, diatomicGamma_eq]; ring

/-- Closed-form simplification of the interior reservoir adiabatic invariant for positive
`pInt` and `TInt'`. -/
theorem reservoirAdiabaticRHS_eq {pInt TInt' : ℝ} (hp : 0 < pInt) (hT : 0 < TInt') :
    pInt / (pInt / TInt') ^ diatomicGamma = TInt' ^ (7 / 5 : ℝ) / pInt ^ (2 / 5 : ℝ) := by
  rw [diatomicGamma_eq, Real.div_rpow hp.le hT.le]
  have hp_split : pInt ^ (7 / 5 : ℝ) = pInt * pInt ^ (2 / 5 : ℝ) := by
    rw [show (7 / 5 : ℝ) = 1 + 2 / 5 by norm_num, Real.rpow_add hp, Real.rpow_one]
  rw [hp_split]
  have h1 : pInt ^ (2 / 5 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hp _).ne'
  have h2 : TInt' ^ (7 / 5 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hT _).ne'
  field_simp [hp.ne', h1, h2]

/-- Necessary and sufficient condition for `printedDiscBC2` to vanish when `repairedDiscBC2 = 0`:
agreement occurs exclusively at the isolated pressure `pInt = TInt' ^ (7 / 2)`. -/
theorem printedDiscBC2_eq_zero_iff_of_repaired {D : DimensionlessParams} {n : ℕ} {hn : 1 ≤ n}
    {S : DiscreteState n} (hp : 0 < S.pInt) (hT : 0 < D.TInt')
    (hrep : repairedDiscBC2 D n hn S = 0) :
    printedDiscBC2 n hn S = 0 ↔ S.pInt = D.TInt' ^ (7 / 2 : ℝ) := by
  have hval : printedDiscBC2 n hn S = D.TInt' ^ (7 / 5 : ℝ) / S.pInt ^ (2 / 5 : ℝ) - 1 := by
    have hsub := repairedDiscBC2_sub_printedDiscBC2 D n hn S
    rw [hrep, reservoirAdiabaticRHS_eq hp hT] at hsub; linarith
  rw [hval, sub_eq_zero]
  have hp25 : S.pInt ^ (2 / 5 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hp _).ne'
  rw [div_eq_one_iff_eq hp25, eq_comm]
  constructor
  · intro h
    have hpow := congrArg (fun x : ℝ ↦ x ^ (5 / 2 : ℝ)) h
    rw [← Real.rpow_mul hp.le, ← Real.rpow_mul hT.le] at hpow
    simpa [show (2 / 5 : ℝ) * (5 / 2 : ℝ) = 1 by norm_num,
      show (7 / 5 : ℝ) * (5 / 2 : ℝ) = 7 / 2 by norm_num] using hpow
  · intro h
    rw [h, ← Real.rpow_mul hT.le]
    norm_num

/-- Positivity characterization of `printedDiscBC2` under `repairedDiscBC2 = 0`:
`0 < printedDiscBC2 n hn S` iff `S.pInt < D.TInt' ^ (7 / 2)`. -/
theorem printedDiscBC2_pos_iff_of_repaired {D : DimensionlessParams} {n : ℕ} {hn : 1 ≤ n}
    {S : DiscreteState n} (hp : 0 < S.pInt) (hT : 0 < D.TInt')
    (hrep : repairedDiscBC2 D n hn S = 0) :
    0 < printedDiscBC2 n hn S ↔ S.pInt < D.TInt' ^ (7 / 2 : ℝ) := by
  have hval : printedDiscBC2 n hn S = D.TInt' ^ (7 / 5 : ℝ) / S.pInt ^ (2 / 5 : ℝ) - 1 := by
    have hsub := repairedDiscBC2_sub_printedDiscBC2 D n hn S
    rw [hrep, reservoirAdiabaticRHS_eq hp hT] at hsub; linarith
  rw [hval, sub_pos, one_lt_div (Real.rpow_pos_of_pos hp _),
    ← Real.rpow_lt_rpow_iff (Real.rpow_nonneg hp.le _) (Real.rpow_nonneg hT.le _)
      (by norm_num : (0 : ℝ) < 5 / 2), ← Real.rpow_mul hp.le, ← Real.rpow_mul hT.le]
  norm_num

/-- At `S.pInt = 1` with `1 < D.TInt'`, `repairedDiscBC2 = 0` implies `printedDiscBC2` strictly
exceeds zero by `D.TInt' ^ (7 / 5) - 1 > 0`. -/
theorem printedDiscBC2_eq_of_repaired_pInt_one {D : DimensionlessParams} {n : ℕ} {hn : 1 ≤ n}
    {S : DiscreteState n} (hT : 1 < D.TInt') (hp : S.pInt = 1)
    (hrep : repairedDiscBC2 D n hn S = 0) :
    printedDiscBC2 n hn S = D.TInt' ^ (7 / 5 : ℝ) - 1 ∧ 0 < printedDiscBC2 n hn S := by
  have hT_pos : 0 < D.TInt' := zero_lt_one.trans hT
  have hsub := repairedDiscBC2_sub_printedDiscBC2 D n hn S
  rw [hrep, reservoirAdiabaticRHS_eq (by linarith) hT_pos, hp, Real.one_rpow, div_one] at hsub
  have heq : printedDiscBC2 n hn S = D.TInt' ^ (7 / 5 : ℝ) - 1 := by linarith
  have hgt : 1 < D.TInt' ^ (7 / 5 : ℝ) := Real.one_lt_rpow hT (by norm_num)
  exact ⟨heq, by linarith⟩

/-- On `S.sampleGrid n` for any `IsDimlessSolution D S` with `D.IsAdmissible`, `repairedDiscBC2`
vanishes while `printedDiscBC2` equals `D.TInt' ^ (7 / 5) / S.pInt ^ (2 / 5) - 1`, which is
strictly positive whenever `S.pInt < D.TInt' ^ (7 / 2)` (e.g. `S.pInt ≤ D.TInt'`). -/
theorem printedDiscBC2_sampleGrid_of_isDimlessSolution {D : DimensionlessParams} {S : DimlessState}
    (hD : D.IsAdmissible) (hsol : IsDimlessSolution D S) {n : ℕ} (hn : 2 ≤ n) :
    repairedDiscBC2 D n (by omega) (S.sampleGrid n) = 0 ∧
      printedDiscBC2 n (by omega) (S.sampleGrid n) =
        D.TInt' ^ (7 / 5 : ℝ) / S.pInt ^ (2 / 5 : ℝ) - 1 ∧
      (printedDiscBC2 n (by omega) (S.sampleGrid n) = 0 ↔ S.pInt = D.TInt' ^ (7 / 2 : ℝ)) ∧
      (S.pInt ≤ D.TInt' → 0 < printedDiscBC2 n (by omega) (S.sampleGrid n)) := by
  rw [DimensionlessParams.isAdmissible_iff] at hD
  have hT_pos : 0 < D.TInt' := zero_lt_one.trans hD.1
  rw [isDimlessSolution_iff] at hsol; rcases hsol with ⟨hreg, hode, hbc⟩
  rw [DimlessState.isRegular_iff] at hreg; rw [isDimlessODE_def] at hode
  rw [hasDimlessBC_def] at hbc
  have h0 : gridNode n ⟨0, by omega⟩ = 0 := gridNode_zero_mk (by omega)
  have hp0 : (S.sampleGrid n).p₁ ⟨0, by omega⟩ = S.p₁ 0 := by
    rw [DimlessState.sampleGrid_p₁ hn hode, h0]
  have hrep : repairedDiscBC2 D n (by omega) (S.sampleGrid n) = 0 := by
    rw [repairedDiscBC2_eq, hp0, DimlessState.sampleGrid_ρ₁, DimlessState.sampleGrid_pInt, h0,
      sub_eq_zero]
    exact hbc.2.1
  have hsub := repairedDiscBC2_sub_printedDiscBC2 D n (by omega) (S.sampleGrid n)
  rw [hrep, DimlessState.sampleGrid_pInt, reservoirAdiabaticRHS_eq hreg.2.1 hT_pos] at hsub
  have hval : printedDiscBC2 n (by omega) (S.sampleGrid n) =
      D.TInt' ^ (7 / 5 : ℝ) / S.pInt ^ (2 / 5 : ℝ) - 1 := by linarith
  have hiff := printedDiscBC2_eq_zero_iff_of_repaired hreg.2.1 hT_pos hrep
  have hpos_iff := printedDiscBC2_pos_iff_of_repaired hreg.2.1 hT_pos hrep
  refine ⟨hrep, hval, hiff, fun hp_le ↦ ?_⟩
  have hlt : D.TInt' < D.TInt' ^ (7 / 2 : ℝ) := by
    conv_lhs => rw [← Real.rpow_one D.TInt']
    exact Real.rpow_lt_rpow_of_exponent_lt hD.1 (by norm_num)
  exact hpos_iff.mpr (lt_of_le_of_lt hp_le hlt)

/-- Concrete regular `DiscreteState n` witness on `realisticDimlessParams` satisfying all six
repaired boundary conditions while violating `printedDiscBC2`. -/
noncomputable def erratum3Witness (n : ℕ) : DiscreteState n where
  ρ₁ j := if (j : ℕ) = 0 then (243 / 1024 : ℝ) / Real.sqrt realisticDimlessParams.TInt' else 1
  ρ₂ j := if (j : ℕ) = 0 then Real.sqrt realisticDimlessParams.TInt'
    else if (j : ℕ) = n - 1 then (243 / 1024 : ℝ)
    else 1
  T₁ j := if (j : ℕ) = 0 then realisticDimlessParams.TInt' * (9 / 16 : ℝ) else 1
  T₂ j := if (j : ℕ) = n - 1 then (9 / 16 : ℝ) else 1
  Φ := (1701 / 4096 : ℝ)
  pInt := Real.sqrt realisticDimlessParams.TInt'

@[simp, grind =] lemma erratum3Witness_Φ (n : ℕ) :
    (erratum3Witness n).Φ = (1701 / 4096 : ℝ) := rfl
@[simp, grind =] lemma erratum3Witness_pInt (n : ℕ) :
    (erratum3Witness n).pInt = Real.sqrt realisticDimlessParams.TInt' := rfl

lemma erratum3Witness_zero {n : ℕ} (hn : 2 ≤ n) :
    let j0 : Fin n := ⟨0, by omega⟩
    (erratum3Witness n).ρ₁ j0 = (243 / 1024 : ℝ) / Real.sqrt realisticDimlessParams.TInt' ∧
      (erratum3Witness n).T₁ j0 = realisticDimlessParams.TInt' * (9 / 16 : ℝ) ∧
      (erratum3Witness n).ρ₂ j0 = Real.sqrt realisticDimlessParams.TInt' ∧
      (erratum3Witness n).T₂ j0 = 1 := by
  dsimp [erratum3Witness]
  refine ⟨rfl, rfl, rfl, ite_eq_right (by omega)⟩

lemma erratum3Witness_last {n : ℕ} (hn : 2 ≤ n) :
    let jn : Fin n := ⟨n - 1, by omega⟩
    (erratum3Witness n).ρ₁ jn = 1 ∧ (erratum3Witness n).T₁ jn = 1 ∧
      (erratum3Witness n).ρ₂ jn = (243 / 1024 : ℝ) ∧
      (erratum3Witness n).T₂ jn = (9 / 16 : ℝ) := by
  dsimp [erratum3Witness]
  refine ⟨ite_eq_right (by omega), ite_eq_right (by omega), ?_, ite_eq_left rfl⟩
  rw [ite_eq_right (by omega), ite_eq_left rfl]

/-- Regularity of `erratum3Witness n` for every `n : ℕ`. -/
theorem erratum3Witness_isRegular (n : ℕ) : (erratum3Witness n).IsRegular := by
  have hT : 1 < realisticDimlessParams.TInt' := realisticDimlessParams_isStrictlyConductive.1
  have hT_pos : 0 < realisticDimlessParams.TInt' := zero_lt_one.trans hT
  have hsq : 0 < Real.sqrt realisticDimlessParams.TInt' := Real.sqrt_pos.mpr hT_pos
  rw [DiscreteState.isRegular_iff]
  refine ⟨by norm_num [erratum3Witness_Φ], by simp only [erratum3Witness_pInt]; exact hsq,
    fun j ↦ ?_⟩
  dsimp [erratum3Witness]
  refine ⟨?_, ?_, ?_, ?_⟩
  · split_ifs <;> positivity
  · split_ifs <;> positivity
  · split_ifs <;> positivity
  · split_ifs <;> positivity

/-- On `erratum3Witness n` (`n ≥ 2`), all six repaired discrete boundary conditions hold. -/
theorem erratum3Witness_repairedBCs_zero {n : ℕ} (hn : 2 ≤ n) :
    discBC1 realisticDimlessParams n (by omega) (erratum3Witness n) = 0 ∧
      repairedDiscBC2 realisticDimlessParams n (by omega) (erratum3Witness n) = 0 ∧
      discBC3 n (by omega) (erratum3Witness n) = 0 ∧
      discBC4 n (by omega) (erratum3Witness n) = 0 ∧
      discBC5 n (by omega) (erratum3Witness n) = 0 ∧
      discBC6 n (by omega) (erratum3Witness n) = 0 := by
  have hT : 1 < realisticDimlessParams.TInt' := realisticDimlessParams_isStrictlyConductive.1
  have hT_pos : 0 < realisticDimlessParams.TInt' := zero_lt_one.trans hT
  have hsq : 0 < Real.sqrt realisticDimlessParams.TInt' := Real.sqrt_pos.mpr hT_pos
  obtain ⟨hρ10, hT10, hρ20, hT20⟩ := erratum3Witness_zero hn
  obtain ⟨hρ1n, hT1n, hρ2n, hT2n⟩ := erratum3Witness_last hn
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (7 / 2 : ℝ) * (erratum3Witness n).T₁ ⟨0, by omega⟩ +
        (1 / 2 : ℝ) * ((erratum3Witness n).Φ / (erratum3Witness n).ρ₁ ⟨0, by omega⟩) ^ 2 -
        (7 / 2 : ℝ) * realisticDimlessParams.TInt' = 0
    rw [hT10, hρ10, erratum3Witness_Φ]
    have hdiv : (1701 / 4096 : ℝ) / ((243 / 1024 : ℝ) / Real.sqrt realisticDimlessParams.TInt') =
        (7 / 4 : ℝ) * Real.sqrt realisticDimlessParams.TInt' := by
      field_simp [hsq.ne']; ring
    rw [hdiv, mul_pow, Real.sq_sqrt hT_pos.le]; ring
  · rw [repairedDiscBC2_eq, DiscreteState.p₁_apply, hT10, hρ10, erratum3Witness_pInt,
      diatomicGamma_eq]
    have hratio : Real.sqrt realisticDimlessParams.TInt' / realisticDimlessParams.TInt' =
        1 / Real.sqrt realisticDimlessParams.TInt' := by
      rw [div_eq_div_iff hT_pos.ne' hsq.ne', one_mul, Real.mul_self_sqrt hT_pos.le]
    have hρ_eq : (243 / 1024 : ℝ) / Real.sqrt realisticDimlessParams.TInt' =
        (243 / 1024 : ℝ) * (Real.sqrt realisticDimlessParams.TInt' /
          realisticDimlessParams.TInt') := by
      rw [hratio]; ring
    have hnum : realisticDimlessParams.TInt' * (9 / 16 : ℝ) *
        ((243 / 1024 : ℝ) / Real.sqrt realisticDimlessParams.TInt') =
        (2187 / 16384 : ℝ) * Real.sqrt realisticDimlessParams.TInt' := by
      calc realisticDimlessParams.TInt' * (9 / 16 : ℝ) *
            ((243 / 1024 : ℝ) / Real.sqrt realisticDimlessParams.TInt')
          = (2187 / 16384 : ℝ) * (realisticDimlessParams.TInt' /
              Real.sqrt realisticDimlessParams.TInt') := by ring
        _ = (2187 / 16384 : ℝ) * Real.sqrt realisticDimlessParams.TInt' := by
            congr 1
            rw [div_eq_iff hsq.ne', Real.mul_self_sqrt hT_pos.le]
    have hpow_ne : (Real.sqrt realisticDimlessParams.TInt' /
        realisticDimlessParams.TInt') ^ (7 / 5 : ℝ) ≠ 0 :=
      (Real.rpow_pos_of_pos (div_pos hsq hT_pos) _).ne'
    rw [hρ_eq, Real.mul_rpow (by norm_num) (div_pos hsq hT_pos).le, rpow_243_1024_seven_fifths,
      ← hρ_eq, hnum]
    field_simp [hpow_ne]; ring
  · change (7 / 2 : ℝ) * (erratum3Witness n).T₂ ⟨n - 1, by omega⟩ +
        (1 / 2 : ℝ) * ((erratum3Witness n).Φ / (erratum3Witness n).ρ₂ ⟨n - 1, by omega⟩) ^ 2 -
        7 / 2 = 0
    rw [hT2n, hρ2n, erratum3Witness_Φ]; norm_num
  · change (erratum3Witness n).p₂ ⟨n - 1, by omega⟩ /
        (erratum3Witness n).ρ₂ ⟨n - 1, by omega⟩ ^ diatomicGamma - 1 = 0
    rw [DiscreteState.p₂_apply, hT2n, hρ2n, diatomicGamma_eq, rpow_243_1024_seven_fifths]; norm_num
  · change (erratum3Witness n).p₁ ⟨n - 1, by omega⟩ - 1 = 0
    rw [DiscreteState.p₁_apply, hT1n, hρ1n]; norm_num
  · change (erratum3Witness n).p₂ ⟨0, by omega⟩ - (erratum3Witness n).pInt = 0
    rw [DiscreteState.p₂_apply, hT20, hρ20, erratum3Witness_pInt]; ring

/-- On `erratum3Witness n` (`n ≥ 2`), `printedDiscBC2` strictly fails with value
`realisticDimlessParams.TInt' ^ (6 / 5) - 1 > 0`. -/
theorem erratum3Witness_printedDiscBC2_pos {n : ℕ} (hn : 2 ≤ n) :
    printedDiscBC2 n (by omega) (erratum3Witness n) =
        realisticDimlessParams.TInt' ^ (6 / 5 : ℝ) - 1 ∧
      0 < printedDiscBC2 n (by omega) (erratum3Witness n) ∧
      printedDiscBC2 n (by omega) (erratum3Witness n) ≠ 0 := by
  have hT : 1 < realisticDimlessParams.TInt' := realisticDimlessParams_isStrictlyConductive.1
  have hT_pos : 0 < realisticDimlessParams.TInt' := zero_lt_one.trans hT
  have hsq : 0 < Real.sqrt realisticDimlessParams.TInt' := Real.sqrt_pos.mpr hT_pos
  have hrep := (erratum3Witness_repairedBCs_zero hn).2.1
  have hsub := repairedDiscBC2_sub_printedDiscBC2 realisticDimlessParams n (by omega)
    (erratum3Witness n)
  rw [hrep, erratum3Witness_pInt, reservoirAdiabaticRHS_eq hsq hT_pos] at hsub
  have hpow_simp : realisticDimlessParams.TInt' ^ (7 / 5 : ℝ) /
      (Real.sqrt realisticDimlessParams.TInt') ^ (2 / 5 : ℝ) =
      realisticDimlessParams.TInt' ^ (6 / 5 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT_pos.le,
      ← Real.rpow_sub hT_pos]
    norm_num
  rw [hpow_simp] at hsub
  have heq : printedDiscBC2 n (by omega) (erratum3Witness n) =
      realisticDimlessParams.TInt' ^ (6 / 5 : ℝ) - 1 := by linarith
  have hpos : 0 < printedDiscBC2 n (by omega) (erratum3Witness n) := by
    rw [heq]; linarith [Real.one_lt_rpow hT (by norm_num : (0 : ℝ) < 6 / 5)]
  exact ⟨heq, hpos, hpos.ne'⟩

end Erratum3DiscBC2

end Papers.arxiv_2605_15409
