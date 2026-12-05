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

public import PaperLib.Analysis.CompressibleEuler.RadialEquations
public import PaperLib.Analysis.ODE.PipeFlow.Enthalpy
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for the Buoyancy-Driven Heat Exchanger Model

Foundational thermodynamic laws, physical and dimensionless parameter records, steady-state
one-dimensional two-tube state structures, conservation-law and boundary-condition predicates,
nondimensionalization maps, and concrete physical and stress-test parameter instances.

## Main declarations

- `diatomicGamma`, `idealGasPressure`, `idealGasInternalEnergy`, `idealGasEnthalpy`,
  `idealGasPressure_eq_polytropicPressure`, `specificEnthalpy_idealGas`,
  `specificTotalEnthalpy_idealGas`: diatomic ideal-gas equation of state ($\gamma = 7/5$)
  and exact bridges to `CompressibleEuler.polytropicPressure`,
  `CompressibleEuler.specificTotalEnergy`, and `PipeFlow.specificEnthalpy`.
- `ExchangerParams`, `ExchangerParams.IsAdmissible`, `DimensionlessParams`,
  `DimensionlessParams.IsAdmissible`, `DimensionlessParams.IsStrictlyConductive`,
  `ExchangerParams.toDimensionless`: dimensional and dimensionless parameter spaces.
- `realisticPhysicalParams`, `realisticDimlessParams`, `stressTestDimlessParams`,
  `appendixExParams`: concrete intended-domain parameter witnesses.
- `ExchangerState`, `ExchangerState.IsRegular`, `IsFullConservationSolution`,
  `IsReducedFluxSolution`, `HasInflowBernoulliBC`, `HasOutflowPressureBC`,
  `DimlessState`, `DimlessState.IsRegular`, `IsDimlessODE`, `HasDimlessBC`,
  `IsDimlessSolution`, `ExchangerState.toDimless`: steady 1D two-tube state spaces and equations.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2605.15409`, Section 2):
- `\eqref{idealgaslaw}`–`\eqref{internalenergy}`: `diatomicGamma`, `idealGasPressure`,
  `idealGasInternalEnergy`, `idealGasEnthalpy`.
- `\eqref{masscons}`–`\eqref{encons}`: `IsFullConservationSolution`.
- `\eqref{momentumcons}`–`\eqref{energycons}`: `IsReducedFluxSolution`.
- `\eqref{bc1}`–`\eqref{outbc2}`: `HasInflowBernoulliBC`, `HasOutflowPressureBC`.
- Section 2.3 (`\eqref{idealgas}`, `\eqref{adimmom}`, `\eqref{a_dim_en}`, dimensionless BCs):
  `DimensionlessParams`, `DimlessState`, `ExchangerParams.toDimensionless`,
  `ExchangerState.toDimless`, `IsDimlessSolution`.
- Section 4:
  `realisticDimlessParams`, `stressTestDimlessParams`.

## Formalization Notes

None in the definitions recorded here (corrected adiabatic exponent `7/5` is used in
`HasInflowBernoulliBC`; see `Papers/arxiv_2605_15409/Errata.lean` for the source discrepancy).
-/

@[expose] public section

namespace Papers.arxiv_2605_15409

open Set

/-! ### Diatomic Ideal Gas Equation of State and Thermodynamic Bridges -/

section IdealGas

open PaperLib

/-- Adiabatic index $\gamma = 7/5$ for a diatomic ideal gas at ordinary temperatures. -/
noncomputable def diatomicGamma : ℝ := 7 / 5

/-- Unfolding formula for `diatomicGamma`. -/
lemma diatomicGamma_def : diatomicGamma = 7 / 5 := rfl

/-- Evaluation formula for `diatomicGamma`. -/
@[simp, grind =]
lemma diatomicGamma_eq : diatomicGamma = 7 / 5 := rfl

/-- Diatomic ideal gas pressure $p = \rho (R T / m)$. -/
noncomputable def idealGasPressure (R m ρ T : ℝ) : ℝ := ρ * (R * T / m)

/-- Unfolding formula for `idealGasPressure`. -/
lemma idealGasPressure_def (R m ρ T : ℝ) :
    idealGasPressure R m ρ T = ρ * (R * T / m) := rfl

/-- Evaluation formula for `idealGasPressure`. -/
@[simp, grind =]
lemma idealGasPressure_apply (R m ρ T : ℝ) :
    idealGasPressure R m ρ T = ρ * (R * T / m) := rfl

/-- Specific internal energy $e = \frac{5}{2} \frac{R T}{m}$ of a diatomic ideal gas. -/
noncomputable def idealGasInternalEnergy (R m T : ℝ) : ℝ := (5 / 2 : ℝ) * (R * T / m)

/-- Unfolding formula for `idealGasInternalEnergy`. -/
lemma idealGasInternalEnergy_def (R m T : ℝ) :
    idealGasInternalEnergy R m T = (5 / 2 : ℝ) * (R * T / m) := rfl

/-- Evaluation formula for `idealGasInternalEnergy`. -/
@[simp, grind =]
lemma idealGasInternalEnergy_apply (R m T : ℝ) :
    idealGasInternalEnergy R m T = (5 / 2 : ℝ) * (R * T / m) := rfl

/-- Specific enthalpy $h = \frac{7}{2} \frac{R T}{m}$ of a diatomic ideal gas. -/
noncomputable def idealGasEnthalpy (R m T : ℝ) : ℝ := (7 / 2 : ℝ) * (R * T / m)

/-- Unfolding formula for `idealGasEnthalpy`. -/
lemma idealGasEnthalpy_def (R m T : ℝ) :
    idealGasEnthalpy R m T = (7 / 2 : ℝ) * (R * T / m) := rfl

/-- Evaluation formula for `idealGasEnthalpy`. -/
@[simp, grind =]
lemma idealGasEnthalpy_apply (R m T : ℝ) :
    idealGasEnthalpy R m T = (7 / 2 : ℝ) * (R * T / m) := rfl

/-- Exact agreement between `idealGasPressure` and `CompressibleEuler.polytropicPressure`
at $\gamma = 7/5$. -/
theorem idealGasPressure_eq_polytropicPressure (R m ρ T : ℝ) :
    idealGasPressure R m ρ T =
      CompressibleEuler.polytropicPressure diatomicGamma ρ (idealGasInternalEnergy R m T) := by
  rw [idealGasPressure_apply, CompressibleEuler.polytropicPressure_def, diatomicGamma_eq,
    idealGasInternalEnergy_apply]
  ring

/-- For $\rho \neq 0$, `PipeFlow.specificEnthalpy` evaluated on the diatomic ideal gas equals
$\frac{7}{2} \frac{R T}{m}$. -/
theorem specificEnthalpy_idealGas {R m ρ T : ℝ} (hρ : ρ ≠ 0) :
    PipeFlow.specificEnthalpy (idealGasInternalEnergy R m T) (idealGasPressure R m ρ T) ρ =
      idealGasEnthalpy R m T := by
  rw [PipeFlow.specificEnthalpy_apply, idealGasInternalEnergy_apply, idealGasPressure_apply,
    idealGasEnthalpy_apply]
  field_simp [hρ]
  ring

/-- Specific total enthalpy $p/\rho + e + \frac{1}{2} u^2$ for a diatomic ideal gas equals
`CompressibleEuler.specificTotalEnergy (idealGasEnthalpy R m T) u`. -/
theorem specificTotalEnthalpy_idealGas {R m ρ T u : ℝ} (hρ : ρ ≠ 0) :
    PipeFlow.specificEnthalpy (idealGasInternalEnergy R m T) (idealGasPressure R m ρ T) ρ +
        u ^ 2 / 2 =
      CompressibleEuler.specificTotalEnergy (idealGasEnthalpy R m T) u := by
  rw [specificEnthalpy_idealGas hρ, CompressibleEuler.specificTotalEnergy_def]

end IdealGas

/-! ### Physical and Dimensionless Parameters -/

section Parameters

/-- Physical parameters of the buoyancy-driven two-tube heat exchanger. -/
@[ext]
structure ExchangerParams where
  /-- Molar gas constant $R$. -/
  R : ℝ
  /-- Mass per mole $m$. -/
  m : ℝ
  /-- Gravitational acceleration $g$. -/
  g : ℝ
  /-- Height $H$ of the heat exchanger. -/
  H : ℝ
  /-- Width $W$ of the separating partition. -/
  W : ℝ
  /-- Cross-sectional area $A$ of each tube. -/
  A : ℝ
  /-- Effective partition thermal conductivity $\sigma$ (conductivity divided by thickness). -/
  σ : ℝ
  /-- Interior air temperature $T_{\mathrm{int}}$. -/
  TInt : ℝ
  /-- Exterior air temperature $T_{\mathrm{ext}}$. -/
  TExt : ℝ
  /-- Reference exterior atmospheric pressure $p_0$. -/
  p0 : ℝ
  /-- Exterior reservoir pressure $p_{\mathrm{ext}}$. -/
  pExt : ℝ
  /-- Exterior reservoir density $\rho_{\mathrm{ext}}$. -/
  ρExt : ℝ

/-- Physical admissibility conditions for `ExchangerParams`: positive physical constants,
$0 < T_{\mathrm{ext}} < T_{\mathrm{int}}$, $\sigma \ge 0$, and exterior reservoir ideal-gas
equilibrium $p_{\mathrm{ext}} = \rho_{\mathrm{ext}} (R T_{\mathrm{ext}} / m)$. -/
def ExchangerParams.IsAdmissible (P : ExchangerParams) : Prop :=
  0 < P.R ∧ 0 < P.m ∧ 0 < P.g ∧ 0 < P.H ∧ 0 < P.W ∧ 0 < P.A ∧ 0 ≤ P.σ ∧
    0 < P.TExt ∧ P.TExt < P.TInt ∧ 0 < P.p0 ∧ 0 < P.pExt ∧ 0 < P.ρExt ∧
    P.pExt = idealGasPressure P.R P.m P.ρExt P.TExt

/-- Unfolding formula for `ExchangerParams.IsAdmissible`. -/
lemma ExchangerParams.isAdmissible_def (P : ExchangerParams) :
    P.IsAdmissible =
      (0 < P.R ∧ 0 < P.m ∧ 0 < P.g ∧ 0 < P.H ∧ 0 < P.W ∧ 0 < P.A ∧ 0 ≤ P.σ ∧
        0 < P.TExt ∧ P.TExt < P.TInt ∧ 0 < P.p0 ∧ 0 < P.pExt ∧ 0 < P.ρExt ∧
        P.pExt = idealGasPressure P.R P.m P.ρExt P.TExt) := rfl

/-- Characterization of `ExchangerParams.IsAdmissible`. -/
@[simp, grind =]
lemma ExchangerParams.isAdmissible_iff {P : ExchangerParams} :
    P.IsAdmissible ↔
      0 < P.R ∧ 0 < P.m ∧ 0 < P.g ∧ 0 < P.H ∧ 0 < P.W ∧ 0 < P.A ∧ 0 ≤ P.σ ∧
        0 < P.TExt ∧ P.TExt < P.TInt ∧ 0 < P.p0 ∧ 0 < P.pExt ∧ 0 < P.ρExt ∧
        P.pExt = idealGasPressure P.R P.m P.ρExt P.TExt := Iff.rfl

/-- Reduced dimensionless parameter triple $(T_{\mathrm{int}}', g', \sigma')$. -/
@[ext]
structure DimensionlessParams where
  /-- Dimensionless interior temperature ratio $T_{\mathrm{int}}' = T_{\mathrm{int}} /
  T_{\mathrm{ext}}$. -/
  TInt' : ℝ
  /-- Dimensionless gravity parameter $g' = g H / (R T_{\mathrm{ext}} / m)$. -/
  g' : ℝ
  /-- Dimensionless partition conductivity $\sigma''$ (denoted $\sigma'$ after Section 2.3). -/
  σ' : ℝ

/-- Admissibility of dimensionless parameters: $T_{\mathrm{int}}' > 1$, $g' > 0$,
$\sigma' \ge 0$. -/
def DimensionlessParams.IsAdmissible (D : DimensionlessParams) : Prop :=
  1 < D.TInt' ∧ 0 < D.g' ∧ 0 ≤ D.σ'

/-- Unfolding formula for `DimensionlessParams.IsAdmissible`. -/
lemma DimensionlessParams.isAdmissible_def (D : DimensionlessParams) :
    D.IsAdmissible = (1 < D.TInt' ∧ 0 < D.g' ∧ 0 ≤ D.σ') := rfl

/-- Characterization of `DimensionlessParams.IsAdmissible`. -/
@[simp, grind =]
lemma DimensionlessParams.isAdmissible_iff {D : DimensionlessParams} :
    D.IsAdmissible ↔ 1 < D.TInt' ∧ 0 < D.g' ∧ 0 ≤ D.σ' := Iff.rfl

/-- Strict conductivity regime for `DimensionlessParams`:
$T_{\mathrm{int}}' > 1$, $g' > 0$, $\sigma' > 0$. -/
def DimensionlessParams.IsStrictlyConductive (D : DimensionlessParams) : Prop :=
  1 < D.TInt' ∧ 0 < D.g' ∧ 0 < D.σ'

/-- Unfolding formula for `DimensionlessParams.IsStrictlyConductive`. -/
lemma DimensionlessParams.isStrictlyConductive_def (D : DimensionlessParams) :
    D.IsStrictlyConductive = (1 < D.TInt' ∧ 0 < D.g' ∧ 0 < D.σ') := rfl

/-- Characterization of `DimensionlessParams.IsStrictlyConductive`. -/
@[simp, grind =]
lemma DimensionlessParams.isStrictlyConductive_iff {D : DimensionlessParams} :
    D.IsStrictlyConductive ↔ 1 < D.TInt' ∧ 0 < D.g' ∧ 0 < D.σ' := Iff.rfl

/-- Strict conductivity implies admissibility. -/
lemma DimensionlessParams.IsStrictlyConductive.isAdmissible {D : DimensionlessParams}
    (h : D.IsStrictlyConductive) : D.IsAdmissible :=
  ⟨h.1, h.2.1, h.2.2.le⟩

/-- Dimensionless parameter reduction of `ExchangerParams`. -/
noncomputable def ExchangerParams.toDimensionless (P : ExchangerParams) : DimensionlessParams where
  TInt' := P.TInt / P.TExt
  g' := P.g * P.H / (P.R * P.TExt / P.m)
  σ' := (P.W * P.H / P.A) * (P.TExt / (P.pExt * Real.sqrt (P.R * P.TExt / P.m))) * P.σ

/-- Unfolding formula for `ExchangerParams.toDimensionless`. -/
lemma ExchangerParams.toDimensionless_def (P : ExchangerParams) :
    P.toDimensionless =
      { TInt' := P.TInt / P.TExt
        g' := P.g * P.H / (P.R * P.TExt / P.m)
        σ' := (P.W * P.H / P.A) *
          (P.TExt / (P.pExt * Real.sqrt (P.R * P.TExt / P.m))) * P.σ } := rfl

@[simp, grind =]
lemma ExchangerParams.toDimensionless_TInt' (P : ExchangerParams) :
    P.toDimensionless.TInt' = P.TInt / P.TExt := rfl

@[simp, grind =]
lemma ExchangerParams.toDimensionless_g' (P : ExchangerParams) :
    P.toDimensionless.g' = P.g * P.H / (P.R * P.TExt / P.m) := rfl

@[simp, grind =]
lemma ExchangerParams.toDimensionless_σ' (P : ExchangerParams) :
    P.toDimensionless.σ' =
      (P.W * P.H / P.A) * (P.TExt / (P.pExt * Real.sqrt (P.R * P.TExt / P.m))) * P.σ := rfl

/-- Nondimensionalizing an admissible physical parameter set produces admissible dimensionless
parameters. -/
theorem ExchangerParams.isAdmissible_toDimensionless {P : ExchangerParams}
    (hP : P.IsAdmissible) : P.toDimensionless.IsAdmissible := by
  obtain ⟨hR, hm, hg, hH, hW, hA, hσ, hTe, hTi, _, hpE, _, _⟩ := hP
  refine ⟨?_, ?_, ?_⟩
  · rw [toDimensionless_TInt', one_lt_div hTe]
    exact hTi
  · rw [toDimensionless_g']
    positivity
  · rw [toDimensionless_σ']
    positivity

/-- Nondimensionalizing an admissible physical parameter set with $\sigma > 0$ yields strictly
conductive dimensionless parameters. -/
theorem ExchangerParams.isStrictlyConductive_toDimensionless {P : ExchangerParams}
    (hP : P.IsAdmissible) (hσ : 0 < P.σ) : P.toDimensionless.IsStrictlyConductive := by
  have hadm := ExchangerParams.isAdmissible_toDimensionless hP
  obtain ⟨hR, hm, _, hH, hW, hA, _, hTe, _, _, hpE, _, _⟩ := hP
  refine ⟨hadm.1, hadm.2.1, ?_⟩
  rw [toDimensionless_σ']
  have hsqrt : 0 < Real.sqrt (P.R * P.TExt / P.m) := Real.sqrt_pos.mpr (by positivity)
  positivity

end Parameters

/-! ### Concrete Intended-Domain Parameter Witnesses -/

section ConcreteWitnesses

/-- Realistic dry-air physical exchanger parameters (freezing exterior $273.15\,\mathrm{K}$,
room interior $293.15\,\mathrm{K}$, $H = 1\,\mathrm{m}$). -/
noncomputable def realisticPhysicalParams : ExchangerParams where
  R := 8.314462618
  m := 0.0289647
  g := 9.80665
  H := 1
  W := 1
  A := 1
  σ := 1
  TInt := 293.15
  TExt := 273.15
  p0 := 101325
  pExt := 101325
  ρExt := 101325 / (8.314462618 * 273.15 / 0.0289647)

/-- The realistic physical parameter instance satisfies `ExchangerParams.IsAdmissible`. -/
theorem realisticPhysicalParams_isAdmissible : realisticPhysicalParams.IsAdmissible := by
  rw [ExchangerParams.isAdmissible_iff]
  dsimp [realisticPhysicalParams, idealGasPressure]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  norm_num

/-- Standard realistic dimensionless parameters from Section 2.3 and Section 4:
$T_{\mathrm{int}}' = 1.0732$, $g' = 1.2471 \times 10^{-4}$, $\sigma' = 0.0018$. -/
def realisticDimlessParams : DimensionlessParams where
  TInt' := 1.0732
  g' := 1.2471e-4
  σ' := 0.0018

/-- The standard realistic dimensionless parameter instance satisfies `IsStrictlyConductive`. -/
theorem realisticDimlessParams_isStrictlyConductive :
    realisticDimlessParams.IsStrictlyConductive := by
  rw [DimensionlessParams.isStrictlyConductive_iff]
  dsimp [realisticDimlessParams]
  norm_num

/-- High stress-test dimensionless parameters from Section 4:
$T_{\mathrm{int}}' = 4$, $g' = 0.0125$, $\sigma' = 0.1836$. -/
def stressTestDimlessParams : DimensionlessParams where
  TInt' := 4
  g' := 0.0125
  σ' := 0.1836

/-- The high stress-test dimensionless parameter instance satisfies `IsStrictlyConductive`. -/
theorem stressTestDimlessParams_isStrictlyConductive :
    stressTestDimlessParams.IsStrictlyConductive := by
  rw [DimensionlessParams.isStrictlyConductive_iff]
  dsimp [stressTestDimlessParams]
  norm_num

/-- Appendix insulating equilibrium parameters ($H = 10\,\mathrm{m}$, $\sigma = 0$) satisfying
the overdetermination relation $\frac{7}{2}\frac{R}{m}(T_{\mathrm{ext}} - T_{\mathrm{int}}) +
g H = 0$. -/
noncomputable def appendixExParams : ExchangerParams where
  R := 8.314462618
  m := 0.0289647
  g := 9.80665
  H := 10
  W := 1
  A := 1
  σ := 0
  TInt := 273.15 + (2 / 7 : ℝ) * (9.80665 * 10) / (8.314462618 / 0.0289647)
  TExt := 273.15
  p0 := 101325
  pExt := 101325
  ρExt := 101325 / (8.314462618 * 273.15 / 0.0289647)

/-- The appendix equilibrium parameter instance satisfies `ExchangerParams.IsAdmissible`. -/
theorem appendixExParams_isAdmissible : appendixExParams.IsAdmissible := by
  rw [ExchangerParams.isAdmissible_iff]
  dsimp [appendixExParams, idealGasPressure]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  norm_num

end ConcreteWitnesses

/-! ### Continuous 1D Two-Tube State Spaces and Predicates -/

section ContinuousStates

/-- Physical steady-state fields $(T_i, \rho_i, p_i, u_i)_{i=1,2}$ and global scalars
$(\Phi, p_{\mathrm{int}})$ on $[0, H]$. -/
@[ext]
structure ExchangerState where
  /-- Temperature $T_1(z)$ in rising tube 1. -/
  T₁ : ℝ → ℝ
  /-- Temperature $T_2(z)$ in descending tube 2. -/
  T₂ : ℝ → ℝ
  /-- Density $\rho_1(z)$ in tube 1. -/
  ρ₁ : ℝ → ℝ
  /-- Density $\rho_2(z)$ in tube 2. -/
  ρ₂ : ℝ → ℝ
  /-- Pressure $p_1(z)$ in tube 1. -/
  p₁ : ℝ → ℝ
  /-- Pressure $p_2(z)$ in tube 2. -/
  p₂ : ℝ → ℝ
  /-- Velocity $u_1(z)$ in tube 1. -/
  u₁ : ℝ → ℝ
  /-- Velocity $u_2(z)$ in tube 2. -/
  u₂ : ℝ → ℝ
  /-- Constant upward mass flux per unit area $\Phi = \rho_1 u_1 = -\rho_2 u_2 > 0$. -/
  Φ : ℝ
  /-- Unknown interior house pressure $p_{\mathrm{int}}$. -/
  pInt : ℝ

/-- Positivity and flow-direction regularity of an `ExchangerState` on $[0, H]$. -/
def ExchangerState.IsRegular (P : ExchangerParams) (S : ExchangerState) : Prop :=
  0 < S.Φ ∧ 0 < S.pInt ∧
    ∀ z ∈ Icc 0 P.H,
      0 < S.T₁ z ∧ 0 < S.T₂ z ∧ 0 < S.ρ₁ z ∧ 0 < S.ρ₂ z ∧
        0 < S.p₁ z ∧ 0 < S.p₂ z ∧ 0 < S.u₁ z ∧ S.u₂ z < 0

/-- Unfolding formula for `ExchangerState.IsRegular`. -/
lemma ExchangerState.isRegular_def (P : ExchangerParams) (S : ExchangerState) :
    S.IsRegular P =
      (0 < S.Φ ∧ 0 < S.pInt ∧
        ∀ z ∈ Icc 0 P.H,
          0 < S.T₁ z ∧ 0 < S.T₂ z ∧ 0 < S.ρ₁ z ∧ 0 < S.ρ₂ z ∧
            0 < S.p₁ z ∧ 0 < S.p₂ z ∧ 0 < S.u₁ z ∧ S.u₂ z < 0) := rfl

/-- Characterization of `ExchangerState.IsRegular`. -/
@[simp, grind =]
lemma ExchangerState.isRegular_iff {P : ExchangerParams} {S : ExchangerState} :
    S.IsRegular P ↔
      0 < S.Φ ∧ 0 < S.pInt ∧
        ∀ z ∈ Icc 0 P.H,
          0 < S.T₁ z ∧ 0 < S.T₂ z ∧ 0 < S.ρ₁ z ∧ 0 < S.ρ₂ z ∧
            0 < S.p₁ z ∧ 0 < S.p₂ z ∧ 0 < S.u₁ z ∧ S.u₂ z < 0 := Iff.rfl

/-- Full dimensional mass, momentum, and energy conservation laws on $[0, H]$ together with the
ideal gas law and equal-magnitude counterflow flux $\rho_1 u_1 = -\rho_2 u_2 = \Phi$. -/
def IsFullConservationSolution (P : ExchangerParams) (S : ExchangerState) : Prop :=
  ∀ z ∈ Icc 0 P.H,
    S.p₁ z = idealGasPressure P.R P.m (S.ρ₁ z) (S.T₁ z) ∧
    S.p₂ z = idealGasPressure P.R P.m (S.ρ₂ z) (S.T₂ z) ∧
    S.ρ₁ z * S.u₁ z = S.Φ ∧
    S.ρ₂ z * S.u₂ z = -S.Φ ∧
    HasDerivWithinAt (fun x ↦ S.ρ₁ x * S.u₁ x * P.A) 0 (Icc 0 P.H) z ∧
    HasDerivWithinAt (fun x ↦ S.ρ₂ x * S.u₂ x * P.A) 0 (Icc 0 P.H) z ∧
    HasDerivWithinAt (fun x ↦ S.p₁ x * P.A + S.u₁ x * P.A * S.ρ₁ x * S.u₁ x)
      (-S.ρ₁ z * P.g * P.A) (Icc 0 P.H) z ∧
    HasDerivWithinAt (fun x ↦ S.p₂ x * P.A + S.u₂ x * P.A * S.ρ₂ x * S.u₂ x)
      (-S.ρ₂ z * P.g * P.A) (Icc 0 P.H) z ∧
    HasDerivWithinAt
      (fun x ↦ S.p₁ x * P.A * S.u₁ x +
        (idealGasInternalEnergy P.R P.m (S.T₁ x) * S.ρ₁ x +
          (1 / 2 : ℝ) * S.ρ₁ x * (S.u₁ x) ^ 2) * P.A * S.u₁ x)
      (-P.σ * (S.T₁ z - S.T₂ z) * P.W - S.ρ₁ z * P.g * P.A * S.u₁ z) (Icc 0 P.H) z ∧
    HasDerivWithinAt
      (fun x ↦ S.p₂ x * P.A * S.u₂ x +
        (idealGasInternalEnergy P.R P.m (S.T₂ x) * S.ρ₂ x +
          (1 / 2 : ℝ) * S.ρ₂ x * (S.u₂ x) ^ 2) * P.A * S.u₂ x)
      (P.σ * (S.T₁ z - S.T₂ z) * P.W - S.ρ₂ z * P.g * P.A * S.u₂ z) (Icc 0 P.H) z

/-- Unfolding formula for `IsFullConservationSolution`. -/
lemma isFullConservationSolution_def (P : ExchangerParams) (S : ExchangerState) :
    IsFullConservationSolution P S =
      (∀ z ∈ Icc 0 P.H,
        S.p₁ z = idealGasPressure P.R P.m (S.ρ₁ z) (S.T₁ z) ∧
        S.p₂ z = idealGasPressure P.R P.m (S.ρ₂ z) (S.T₂ z) ∧
        S.ρ₁ z * S.u₁ z = S.Φ ∧
        S.ρ₂ z * S.u₂ z = -S.Φ ∧
        HasDerivWithinAt (fun x ↦ S.ρ₁ x * S.u₁ x * P.A) 0 (Icc 0 P.H) z ∧
        HasDerivWithinAt (fun x ↦ S.ρ₂ x * S.u₂ x * P.A) 0 (Icc 0 P.H) z ∧
        HasDerivWithinAt (fun x ↦ S.p₁ x * P.A + S.u₁ x * P.A * S.ρ₁ x * S.u₁ x)
          (-S.ρ₁ z * P.g * P.A) (Icc 0 P.H) z ∧
        HasDerivWithinAt (fun x ↦ S.p₂ x * P.A + S.u₂ x * P.A * S.ρ₂ x * S.u₂ x)
          (-S.ρ₂ z * P.g * P.A) (Icc 0 P.H) z ∧
        HasDerivWithinAt
          (fun x ↦ S.p₁ x * P.A * S.u₁ x +
            (idealGasInternalEnergy P.R P.m (S.T₁ x) * S.ρ₁ x +
              (1 / 2 : ℝ) * S.ρ₁ x * (S.u₁ x) ^ 2) * P.A * S.u₁ x)
          (-P.σ * (S.T₁ z - S.T₂ z) * P.W - S.ρ₁ z * P.g * P.A * S.u₁ z) (Icc 0 P.H) z ∧
        HasDerivWithinAt
          (fun x ↦ S.p₂ x * P.A * S.u₂ x +
            (idealGasInternalEnergy P.R P.m (S.T₂ x) * S.ρ₂ x +
              (1 / 2 : ℝ) * S.ρ₂ x * (S.u₂ x) ^ 2) * P.A * S.u₂ x)
          (P.σ * (S.T₁ z - S.T₂ z) * P.W - S.ρ₂ z * P.g * P.A * S.u₂ z) (Icc 0 P.H) z) := rfl

/-- Reduced flux-form momentum and energy equations on $[0, H]$. -/
def IsReducedFluxSolution (P : ExchangerParams) (S : ExchangerState) : Prop :=
  ∀ z ∈ Icc 0 P.H,
    S.p₁ z = idealGasPressure P.R P.m (S.ρ₁ z) (S.T₁ z) ∧
    S.p₂ z = idealGasPressure P.R P.m (S.ρ₂ z) (S.T₂ z) ∧
    S.ρ₁ z * S.u₁ z = S.Φ ∧
    S.ρ₂ z * S.u₂ z = -S.Φ ∧
    HasDerivWithinAt (fun x ↦ S.p₁ x + S.Φ ^ 2 / S.ρ₁ x) (-S.ρ₁ z * P.g) (Icc 0 P.H) z ∧
    HasDerivWithinAt (fun x ↦ S.p₂ x + S.Φ ^ 2 / S.ρ₂ x) (-S.ρ₂ z * P.g) (Icc 0 P.H) z ∧
    HasDerivWithinAt (fun x ↦ idealGasEnthalpy P.R P.m (S.T₁ x) + (1 / 2 : ℝ) * (S.Φ / S.ρ₁ x) ^ 2)
      (-(P.σ * (S.T₁ z - S.T₂ z)) / S.Φ * (P.W / P.A) - P.g) (Icc 0 P.H) z ∧
    HasDerivWithinAt (fun x ↦ idealGasEnthalpy P.R P.m (S.T₂ x) + (1 / 2 : ℝ) * (S.Φ / S.ρ₂ x) ^ 2)
      (-(P.σ * (S.T₁ z - S.T₂ z)) / S.Φ * (P.W / P.A) - P.g) (Icc 0 P.H) z

/-- Unfolding formula for `IsReducedFluxSolution`. -/
lemma isReducedFluxSolution_def (P : ExchangerParams) (S : ExchangerState) :
    IsReducedFluxSolution P S =
      (∀ z ∈ Icc 0 P.H,
        S.p₁ z = idealGasPressure P.R P.m (S.ρ₁ z) (S.T₁ z) ∧
        S.p₂ z = idealGasPressure P.R P.m (S.ρ₂ z) (S.T₂ z) ∧
        S.ρ₁ z * S.u₁ z = S.Φ ∧
        S.ρ₂ z * S.u₂ z = -S.Φ ∧
        HasDerivWithinAt (fun x ↦ S.p₁ x + S.Φ ^ 2 / S.ρ₁ x) (-S.ρ₁ z * P.g) (Icc 0 P.H) z ∧
        HasDerivWithinAt (fun x ↦ S.p₂ x + S.Φ ^ 2 / S.ρ₂ x) (-S.ρ₂ z * P.g) (Icc 0 P.H) z ∧
        HasDerivWithinAt
          (fun x ↦ idealGasEnthalpy P.R P.m (S.T₁ x) + (1 / 2 : ℝ) * (S.Φ / S.ρ₁ x) ^ 2)
          (-(P.σ * (S.T₁ z - S.T₂ z)) / S.Φ * (P.W / P.A) - P.g) (Icc 0 P.H) z ∧
        HasDerivWithinAt
          (fun x ↦ idealGasEnthalpy P.R P.m (S.T₂ x) + (1 / 2 : ℝ) * (S.Φ / S.ρ₂ x) ^ 2)
          (-(P.σ * (S.T₁ z - S.T₂ z)) / S.Φ * (P.W / P.A) - P.g) (Icc 0 P.H) z) := rfl

/-- Compressible Bernoulli and adiabatic ($\gamma = 7/5$) inflow boundary conditions at $z = 0$
(tube 1) and $z = H$ (tube 2), with interior reservoir density $\rho_{\mathrm{int}}$ satisfying
$p_{\mathrm{int}} = \rho_{\mathrm{int}} (R T_{\mathrm{int}} / m)$. -/
def HasInflowBernoulliBC (P : ExchangerParams) (S : ExchangerState) : Prop :=
  (1 / 2 : ℝ) * S.u₁ 0 ^ 2 + idealGasEnthalpy P.R P.m (S.T₁ 0) =
      idealGasEnthalpy P.R P.m P.TInt ∧
    (1 / 2 : ℝ) * S.u₂ P.H ^ 2 + idealGasEnthalpy P.R P.m (S.T₂ P.H) =
      idealGasEnthalpy P.R P.m P.TExt ∧
    ∃ ρInt : ℝ, 0 < ρInt ∧ S.pInt = idealGasPressure P.R P.m ρInt P.TInt ∧
      S.p₁ 0 / S.ρ₁ 0 ^ diatomicGamma = S.pInt / ρInt ^ diatomicGamma ∧
      S.p₂ P.H / S.ρ₂ P.H ^ diatomicGamma = P.pExt / P.ρExt ^ diatomicGamma

/-- Unfolding formula for `HasInflowBernoulliBC`. -/
lemma hasInflowBernoulliBC_def (P : ExchangerParams) (S : ExchangerState) :
    HasInflowBernoulliBC P S =
      ((1 / 2 : ℝ) * S.u₁ 0 ^ 2 + idealGasEnthalpy P.R P.m (S.T₁ 0) =
          idealGasEnthalpy P.R P.m P.TInt ∧
        (1 / 2 : ℝ) * S.u₂ P.H ^ 2 + idealGasEnthalpy P.R P.m (S.T₂ P.H) =
          idealGasEnthalpy P.R P.m P.TExt ∧
        ∃ ρInt : ℝ, 0 < ρInt ∧ S.pInt = idealGasPressure P.R P.m ρInt P.TInt ∧
          S.p₁ 0 / S.ρ₁ 0 ^ diatomicGamma = S.pInt / ρInt ^ diatomicGamma ∧
          S.p₂ P.H / S.ρ₂ P.H ^ diatomicGamma = P.pExt / P.ρExt ^ diatomicGamma) := rfl

/-- Outflow continuous-pressure boundary conditions $p_1(H) = p_0$ and
$p_2(0) = p_{\mathrm{int}}$. -/
def HasOutflowPressureBC (P : ExchangerParams) (S : ExchangerState) : Prop :=
  S.p₁ P.H = P.p0 ∧ S.p₂ 0 = S.pInt

/-- Unfolding formula for `HasOutflowPressureBC`. -/
lemma hasOutflowPressureBC_def (P : ExchangerParams) (S : ExchangerState) :
    HasOutflowPressureBC P S = (S.p₁ P.H = P.p0 ∧ S.p₂ 0 = S.pInt) := rfl

@[simp, grind =]
lemma hasOutflowPressureBC_iff {P : ExchangerParams} {S : ExchangerState} :
    HasOutflowPressureBC P S ↔ S.p₁ P.H = P.p0 ∧ S.p₂ 0 = S.pInt := Iff.rfl

/-- Dimensionless steady-state fields $(T_i', \rho_i', p_i')_{i=1,2}$ and scalars
$(\Phi', p_{\mathrm{int}}')$ on $[0, 1]$. -/
@[ext]
structure DimlessState where
  /-- Dimensionless temperature $T_1'(z')$ in tube 1. -/
  T₁ : ℝ → ℝ
  /-- Dimensionless temperature $T_2'(z')$ in tube 2. -/
  T₂ : ℝ → ℝ
  /-- Dimensionless density $\rho_1'(z')$ in tube 1. -/
  ρ₁ : ℝ → ℝ
  /-- Dimensionless density $\rho_2'(z')$ in tube 2. -/
  ρ₂ : ℝ → ℝ
  /-- Dimensionless pressure $p_1'(z')$ in tube 1. -/
  p₁ : ℝ → ℝ
  /-- Dimensionless pressure $p_2'(z')$ in tube 2. -/
  p₂ : ℝ → ℝ
  /-- Dimensionless upward mass flux $\Phi'$. -/
  Φ : ℝ
  /-- Dimensionless interior pressure $p_{\mathrm{int}}'$. -/
  pInt : ℝ

/-- Positivity regularity of a `DimlessState` on $[0, 1]$. -/
def DimlessState.IsRegular (S : DimlessState) : Prop :=
  0 < S.Φ ∧ 0 < S.pInt ∧
    ∀ z ∈ Icc 0 1,
      0 < S.T₁ z ∧ 0 < S.T₂ z ∧ 0 < S.ρ₁ z ∧ 0 < S.ρ₂ z ∧ 0 < S.p₁ z ∧ 0 < S.p₂ z

/-- Unfolding formula for `DimlessState.IsRegular`. -/
lemma DimlessState.isRegular_def (S : DimlessState) :
    S.IsRegular =
      (0 < S.Φ ∧ 0 < S.pInt ∧
        ∀ z ∈ Icc 0 1,
          0 < S.T₁ z ∧ 0 < S.T₂ z ∧ 0 < S.ρ₁ z ∧ 0 < S.ρ₂ z ∧ 0 < S.p₁ z ∧ 0 < S.p₂ z) := rfl

@[simp, grind =]
lemma DimlessState.isRegular_iff {S : DimlessState} :
    S.IsRegular ↔
      0 < S.Φ ∧ 0 < S.pInt ∧
        ∀ z ∈ Icc 0 1,
          0 < S.T₁ z ∧ 0 < S.T₂ z ∧ 0 < S.ρ₁ z ∧ 0 < S.ρ₂ z ∧ 0 < S.p₁ z ∧ 0 < S.p₂ z := Iff.rfl

/-- Dimensionless ODE system on $[0, 1]$: ideal gas law $p_i' = T_i' \rho_i'$, momentum
conservation, and energy conservation. -/
def IsDimlessODE (D : DimensionlessParams) (S : DimlessState) : Prop :=
  ∀ z ∈ Icc 0 1,
    S.p₁ z = S.T₁ z * S.ρ₁ z ∧
    S.p₂ z = S.T₂ z * S.ρ₂ z ∧
    HasDerivWithinAt (fun x ↦ S.p₁ x + S.Φ ^ 2 / S.ρ₁ x) (-S.ρ₁ z * D.g') (Icc 0 1) z ∧
    HasDerivWithinAt (fun x ↦ S.p₂ x + S.Φ ^ 2 / S.ρ₂ x) (-S.ρ₂ z * D.g') (Icc 0 1) z ∧
    HasDerivWithinAt (fun x ↦ (7 / 2 : ℝ) * S.T₁ x + (1 / 2 : ℝ) * (S.Φ / S.ρ₁ x) ^ 2)
      (-(D.σ' / S.Φ) * (S.T₁ z - S.T₂ z) - D.g') (Icc 0 1) z ∧
    HasDerivWithinAt (fun x ↦ (7 / 2 : ℝ) * S.T₂ x + (1 / 2 : ℝ) * (S.Φ / S.ρ₂ x) ^ 2)
      (-(D.σ' / S.Φ) * (S.T₁ z - S.T₂ z) - D.g') (Icc 0 1) z

/-- Unfolding formula for `IsDimlessODE`. -/
lemma isDimlessODE_def (D : DimensionlessParams) (S : DimlessState) :
    IsDimlessODE D S =
      (∀ z ∈ Icc 0 1,
        S.p₁ z = S.T₁ z * S.ρ₁ z ∧
        S.p₂ z = S.T₂ z * S.ρ₂ z ∧
        HasDerivWithinAt (fun x ↦ S.p₁ x + S.Φ ^ 2 / S.ρ₁ x) (-S.ρ₁ z * D.g') (Icc 0 1) z ∧
        HasDerivWithinAt (fun x ↦ S.p₂ x + S.Φ ^ 2 / S.ρ₂ x) (-S.ρ₂ z * D.g') (Icc 0 1) z ∧
        HasDerivWithinAt (fun x ↦ (7 / 2 : ℝ) * S.T₁ x + (1 / 2 : ℝ) * (S.Φ / S.ρ₁ x) ^ 2)
          (-(D.σ' / S.Φ) * (S.T₁ z - S.T₂ z) - D.g') (Icc 0 1) z ∧
        HasDerivWithinAt (fun x ↦ (7 / 2 : ℝ) * S.T₂ x + (1 / 2 : ℝ) * (S.Φ / S.ρ₂ x) ^ 2)
          (-(D.σ' / S.Φ) * (S.T₁ z - S.T₂ z) - D.g') (Icc 0 1) z) := rfl

/-- Dimensionless inflow and outflow boundary conditions on $[0, 1]$ (with $\rho_{\mathrm{int}}' =
p_{\mathrm{int}}' / T_{\mathrm{int}}'$). -/
def HasDimlessBC (D : DimensionlessParams) (S : DimlessState) : Prop :=
  (7 / 2 : ℝ) * S.T₁ 0 + (1 / 2 : ℝ) * (S.Φ / S.ρ₁ 0) ^ 2 = (7 / 2 : ℝ) * D.TInt' ∧
    S.p₁ 0 / S.ρ₁ 0 ^ diatomicGamma = S.pInt / (S.pInt / D.TInt') ^ diatomicGamma ∧
    (7 / 2 : ℝ) * S.T₂ 1 + (1 / 2 : ℝ) * (S.Φ / S.ρ₂ 1) ^ 2 = 7 / 2 ∧
    S.p₂ 1 / S.ρ₂ 1 ^ diatomicGamma = 1 ∧
    S.p₁ 1 = 1 ∧
    S.p₂ 0 = S.pInt

/-- Unfolding formula for `HasDimlessBC`. -/
lemma hasDimlessBC_def (D : DimensionlessParams) (S : DimlessState) :
    HasDimlessBC D S =
      ((7 / 2 : ℝ) * S.T₁ 0 + (1 / 2 : ℝ) * (S.Φ / S.ρ₁ 0) ^ 2 = (7 / 2 : ℝ) * D.TInt' ∧
        S.p₁ 0 / S.ρ₁ 0 ^ diatomicGamma = S.pInt / (S.pInt / D.TInt') ^ diatomicGamma ∧
        (7 / 2 : ℝ) * S.T₂ 1 + (1 / 2 : ℝ) * (S.Φ / S.ρ₂ 1) ^ 2 = 7 / 2 ∧
        S.p₂ 1 / S.ρ₂ 1 ^ diatomicGamma = 1 ∧
        S.p₁ 1 = 1 ∧
        S.p₂ 0 = S.pInt) := rfl

/-- Complete dimensionless boundary-value problem on $[0, 1]$. -/
def IsDimlessSolution (D : DimensionlessParams) (S : DimlessState) : Prop :=
  S.IsRegular ∧ IsDimlessODE D S ∧ HasDimlessBC D S

/-- Unfolding formula for `IsDimlessSolution`. -/
lemma isDimlessSolution_def (D : DimensionlessParams) (S : DimlessState) :
    IsDimlessSolution D S = (S.IsRegular ∧ IsDimlessODE D S ∧ HasDimlessBC D S) := rfl

@[simp, grind =]
lemma isDimlessSolution_iff {D : DimensionlessParams} {S : DimlessState} :
    IsDimlessSolution D S ↔ S.IsRegular ∧ IsDimlessODE D S ∧ HasDimlessBC D S := Iff.rfl

/-- Nondimensionalization map sending a physical `ExchangerState` to `DimlessState` via the
scales $H$, $T_{\mathrm{ext}}$, $p_{\mathrm{ext}}$, and $\rho_{\mathrm{ext}}$. -/
noncomputable def ExchangerState.toDimless (P : ExchangerParams) (S : ExchangerState) :
    DimlessState where
  T₁ z' := S.T₁ (P.H * z') / P.TExt
  T₂ z' := S.T₂ (P.H * z') / P.TExt
  ρ₁ z' := S.ρ₁ (P.H * z') / P.ρExt
  ρ₂ z' := S.ρ₂ (P.H * z') / P.ρExt
  p₁ z' := S.p₁ (P.H * z') / P.pExt
  p₂ z' := S.p₂ (P.H * z') / P.pExt
  Φ := S.Φ / (P.ρExt * Real.sqrt (P.R * P.TExt / P.m))
  pInt := S.pInt / P.pExt

@[simp, grind =]
lemma ExchangerState.toDimless_T₁ (P : ExchangerParams) (S : ExchangerState) (z' : ℝ) :
    (S.toDimless P).T₁ z' = S.T₁ (P.H * z') / P.TExt := rfl

@[simp, grind =]
lemma ExchangerState.toDimless_T₂ (P : ExchangerParams) (S : ExchangerState) (z' : ℝ) :
    (S.toDimless P).T₂ z' = S.T₂ (P.H * z') / P.TExt := rfl

@[simp, grind =]
lemma ExchangerState.toDimless_ρ₁ (P : ExchangerParams) (S : ExchangerState) (z' : ℝ) :
    (S.toDimless P).ρ₁ z' = S.ρ₁ (P.H * z') / P.ρExt := rfl

@[simp, grind =]
lemma ExchangerState.toDimless_ρ₂ (P : ExchangerParams) (S : ExchangerState) (z' : ℝ) :
    (S.toDimless P).ρ₂ z' = S.ρ₂ (P.H * z') / P.ρExt := rfl

@[simp, grind =]
lemma ExchangerState.toDimless_p₁ (P : ExchangerParams) (S : ExchangerState) (z' : ℝ) :
    (S.toDimless P).p₁ z' = S.p₁ (P.H * z') / P.pExt := rfl

@[simp, grind =]
lemma ExchangerState.toDimless_p₂ (P : ExchangerParams) (S : ExchangerState) (z' : ℝ) :
    (S.toDimless P).p₂ z' = S.p₂ (P.H * z') / P.pExt := rfl

@[simp, grind =]
lemma ExchangerState.toDimless_Φ (P : ExchangerParams) (S : ExchangerState) :
    (S.toDimless P).Φ = S.Φ / (P.ρExt * Real.sqrt (P.R * P.TExt / P.m)) := rfl

@[simp, grind =]
lemma ExchangerState.toDimless_pInt (P : ExchangerParams) (S : ExchangerState) :
    (S.toDimless P).pInt = S.pInt / P.pExt := rfl

end ContinuousStates

end Papers.arxiv_2605_15409
