module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ligia Liani Barz, José Rafael Santos Furlanetto, and Fernando Deeke Sasse, "Compartmental
Epidemiological Models: Discussing Fundamental Elements via the SIR Model", arXiv:2609.21904,
https://arxiv.org/abs/2609.21904 (Letters in Biomathematics 13(3), 224-242 (2026)).
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2609_21904.Compartmental

/-!
# Density-Dependent and Frequency-Dependent SIR Transmission

This module formalizes Section 5 (`\label{sec_transm}`), the basic discrete non-positivity contrast
discussed in Sections 7.1 and 9, and the continuous/discrete disease-free equilibrium and measles
simulation benchmark of Section 9 (`\label{sec_python}`) of Barz, Furlanetto, and Sasse,
*Compartmental Epidemiological Models: Discussing Fundamental Elements via the SIR Model*
(`arXiv:2609.21904`, Letters in Biomathematics 13(3), 224–242, 2026):

1. **General force of infection and homogeneous mixing** (`\label{eq_beta1}`–`\label{eq-beta3}`):
   Defines `forceOfInfection`, `infectionPrevalence`, `homogeneousForceOfInfection`, and
   `homogeneousInfectionFlow`, formalizing $\lambda = c p \nu$, $p = I / N$, and the resulting
   mass-action infection flow $\Phi_{S \to I} = c (I / N) \nu S$.
2. **Density-dependent transmission** (`\label{eq-beta4}`–`\label{eq-beta7b}`,
   `\label{eq-continua_densidade1}`–`\label{eq-continua_densidade3}`,
   `\label{eq_discreta4a}`–`\label{eq_discreta4c}`):
   Defines `densityContactRate` ($c = \kappa N / A$), `densityTransmissionCoeff`
   ($\beta = \kappa \nu$), `barBeta` ($\bar{\beta} = \beta / A$), and `densityInfectionFlow`
   ($\bar{\beta} S I$), proving the factorization identities under `N ≠ 0`. Formalizes the
   continuous ODE predicate `IsDensityContinuousSIR`, its conservative inward-pointing Euclidean
   vector field `densitySIRField`, global existence, uniqueness, and simplex invariance on `[a, b]`
   (`existsUnique_densityContinuousSIR_on_Icc`), and the discrete recurrence
   `densityDiscreteSIRStep` / `densityDiscreteSIR` with conditional simplex invariance and
   negative-`S` counterexample.
3. **Frequency-dependent transmission and fixed-`N` equivalence**
   (`\label{eq-beta8}`–`\label{eq-beta11}`, `\label{eq-continua_freq1}`–`\label{eq-continua_freq3}`,
   `\label{eq_discreta5a}`–`\label{eq_discreta5c}`):
   Defines `freqTransmissionCoeff` ($\beta' = \eta \nu$) and `freqInfectionFlow`
   ($\beta' S I / N$), the continuous ODE predicate `IsFreqContinuousSIR`, the vector field
   `freqSIRField`, global existence, uniqueness, and simplex invariance
   (`existsUnique_freqContinuousSIR_on_Icc`), and the discrete recurrence `freqDiscreteSIRStep` /
   `freqDiscreteSIR` with conditional simplex invariance and negative-`S` counterexample. Proves the
   fixed-`N` mathematical equivalence between frequency-dependent and rescaled density-dependent
   models in both continuous and discrete time (`isFreqContinuousSIR_iff_isDensityContinuousSIR`,
   `freqDiscreteSIRStep_eq_densityDiscreteSIRStep`, `freqDiscreteSIR_eq_densityDiscreteSIR`).
4. **Disease-free equilibria and measles benchmark** (Section 9):
   Characterizes equilibria of the continuous vector fields (`IsDensityEquilibrium`,
   `IsFreqEquilibrium`, `isDensityEquilibrium_iff`, `isFreqEquilibrium_iff`) and fixed points of
   the discrete maps (`densityDiscreteSIRStep_eq_self_iff`, `freqDiscreteSIRStep_eq_self_iff`) as
   exact disease-free states $I = 0$ whenever $\gamma \ne 0$. Instantiates the continuous and
   discrete frequency-dependent systems on the Section 9 measles parameters (`measlesInitState`,
   `existsUnique_measles_continuousSIR`) and exhibits a concrete discrete negative-`S` witness.

## Main declarations

- `Papers.arxiv_2609_21904.forceOfInfection`, `Papers.arxiv_2609_21904.infectionPrevalence`,
  `homogeneousForceOfInfection`, `homogeneousInfectionFlow`:
  general force of infection and homogeneous-mixing infection flow.
- `Papers.arxiv_2609_21904.densityContactRate`, `Papers.arxiv_2609_21904.densityTransmissionCoeff`,
  `Papers.arxiv_2609_21904.barBeta`, `Papers.arxiv_2609_21904.densityInfectionFlow`,
  `Papers.arxiv_2609_21904.homogeneousForceOfInfection_densityContactRate`,
  `Papers.arxiv_2609_21904.homogeneousInfectionFlow_densityContactRate`,
  `Papers.arxiv_2609_21904.densityInfectionFlow_barBeta_eq_homogeneous`:
  density-dependent transmission definitions and derivations.
- `Papers.arxiv_2609_21904.IsDensityContinuousSIR`, `Papers.arxiv_2609_21904.densitySIRField`,
  `Papers.arxiv_2609_21904.existsUnique_densityContinuousSIR_on_Icc`,
  `Papers.arxiv_2609_21904.densityDiscreteSIRStep`, `Papers.arxiv_2609_21904.densityDiscreteSIR`,
  `Papers.arxiv_2609_21904.inSimplex_densityDiscreteSIRStep`,
  `Papers.arxiv_2609_21904.densityDiscreteSIRStep_S_neg_of_large_beta`:
  continuous well-posedness and discrete invariance/instability for density-dependent SIR.
- `Papers.arxiv_2609_21904.freqTransmissionCoeff`, `Papers.arxiv_2609_21904.freqInfectionFlow`,
  `Papers.arxiv_2609_21904.IsFreqContinuousSIR`, `Papers.arxiv_2609_21904.freqSIRField`,
  `Papers.arxiv_2609_21904.existsUnique_freqContinuousSIR_on_Icc`,
  `Papers.arxiv_2609_21904.freqDiscreteSIRStep`, `Papers.arxiv_2609_21904.freqDiscreteSIR`,
  `Papers.arxiv_2609_21904.inSimplex_freqDiscreteSIRStep`,
  `Papers.arxiv_2609_21904.freqDiscreteSIRStep_S_neg_of_large_beta`:
  continuous well-posedness and discrete invariance/instability for frequency-dependent SIR.
- `Papers.arxiv_2609_21904.isFreqContinuousSIR_iff_isDensityContinuousSIR`,
  `Papers.arxiv_2609_21904.freqDiscreteSIRStep_eq_densityDiscreteSIRStep`,
  `Papers.arxiv_2609_21904.freqDiscreteSIR_eq_densityDiscreteSIR`:
  fixed-`N` equivalence between frequency- and density-dependent SIR formulations.
- `Papers.arxiv_2609_21904.IsDensityEquilibrium`, `Papers.arxiv_2609_21904.IsFreqEquilibrium`,
  `isDensityEquilibrium_iff`, `isFreqEquilibrium_iff`,
  `Papers.arxiv_2609_21904.densityDiscreteSIRStep_eq_self_iff`,
  `Papers.arxiv_2609_21904.freqDiscreteSIRStep_eq_self_iff`,
  `Papers.arxiv_2609_21904.measlesInitState`, `Papers.arxiv_2609_21904.measlesInitState_inSimplex`,
  `Papers.arxiv_2609_21904.existsUnique_measles_continuousSIR`,
  `Papers.arxiv_2609_21904.freqDiscreteSIRStep_neg_witness`:
  disease-free equilibrium characterizations and Section 9 measles benchmark.

## Source correspondence

- Source preprint: `arXiv:2609.21904` (Barz, Furlanetto, Sasse, 2026), Sections 5, 7.1, 8, 9.
- `\label{eq_beta1}`, `\label{eq-beta2}`, `\label{eq-beta3}`:
  `Papers.arxiv_2609_21904.forceOfInfection`, `Papers.arxiv_2609_21904.infectionPrevalence`,
  `homogeneousForceOfInfection`, `homogeneousInfectionFlow`.
- `\label{eq-beta4}`, `\label{eq-beta4b}`, `\label{eq-beta5}`, `\label{eq-beta6}`,
  `\label{eq-beta7}`, `\label{eq-beta7b}`:
  `Papers.arxiv_2609_21904.densityContactRate`, `Papers.arxiv_2609_21904.densityTransmissionCoeff`,
  `Papers.arxiv_2609_21904.barBeta`, `Papers.arxiv_2609_21904.densityInfectionFlow`,
  `Papers.arxiv_2609_21904.homogeneousForceOfInfection_densityContactRate`,
  `Papers.arxiv_2609_21904.homogeneousInfectionFlow_densityContactRate_eq`,
  `Papers.arxiv_2609_21904.homogeneousInfectionFlow_densityContactRate`,
  `Papers.arxiv_2609_21904.densityInfectionFlow_barBeta_eq_homogeneous`.
- `\label{eq-continua_densidade1}`–`\label{eq-continua_densidade3}`:
  `IsDensityContinuousSIR`, `isDensityContinuousSIR_iff`,
  `Papers.arxiv_2609_21904.densitySIRField`,
  `Papers.arxiv_2609_21904.existsUnique_densityContinuousSIR_on_Icc`.
- `\label{eq_discreta4a}`–`\label{eq_discreta4c}`:
  `Papers.arxiv_2609_21904.densityDiscreteSIRStep`, `Papers.arxiv_2609_21904.densityDiscreteSIR`,
  `Papers.arxiv_2609_21904.inSimplex_densityDiscreteSIRStep`,
  `Papers.arxiv_2609_21904.densityDiscreteSIRStep_S_neg_of_large_beta`.
- `\label{eq-beta8}`–`\label{eq-beta11}`:
  `Papers.arxiv_2609_21904.freqTransmissionCoeff`, `Papers.arxiv_2609_21904.freqInfectionFlow`,
  `Papers.arxiv_2609_21904.homogeneousForceOfInfection_constContact`,
  `Papers.arxiv_2609_21904.homogeneousInfectionFlow_constContact`.
- `\label{eq-continua_freq1}`–`\label{eq-continua_freq3}`:
  `Papers.arxiv_2609_21904.IsFreqContinuousSIR`, `Papers.arxiv_2609_21904.isFreqContinuousSIR_iff`,
  `freqSIRField`, `existsUnique_freqContinuousSIR_on_Icc`.
- `\label{eq_discreta5a}`–`\label{eq_discreta5c}`:
  `Papers.arxiv_2609_21904.freqDiscreteSIRStep`, `Papers.arxiv_2609_21904.freqDiscreteSIR`,
  `Papers.arxiv_2609_21904.inSimplex_freqDiscreteSIRStep`,
  `Papers.arxiv_2609_21904.freqDiscreteSIRStep_S_neg_of_large_beta`.
- Fixed-`N` equivalence (`\label{sec_transm}` closing remark):
  `Papers.arxiv_2609_21904.isFreqContinuousSIR_iff_isDensityContinuousSIR`,
  `Papers.arxiv_2609_21904.freqDiscreteSIRStep_eq_densityDiscreteSIRStep`,
  `Papers.arxiv_2609_21904.freqDiscreteSIR_eq_densityDiscreteSIR`.
- Disease-free equilibria and measles simulation (`\label{sec_python}`):
  `Papers.arxiv_2609_21904.IsDensityEquilibrium`, `Papers.arxiv_2609_21904.IsFreqEquilibrium`,
  `isDensityEquilibrium_iff`, `isFreqEquilibrium_iff`,
  `Papers.arxiv_2609_21904.isDensityContinuousSIR_const_iff`,
  `Papers.arxiv_2609_21904.isFreqContinuousSIR_const_iff`,
  `Papers.arxiv_2609_21904.densityDiscreteSIRStep_eq_self_iff`,
  `Papers.arxiv_2609_21904.freqDiscreteSIRStep_eq_self_iff`,
  `Papers.arxiv_2609_21904.measlesInitState`, `Papers.arxiv_2609_21904.measlesInitState_inSimplex`,
  `Papers.arxiv_2609_21904.existsUnique_measles_continuousSIR`,
  `Papers.arxiv_2609_21904.freqDiscreteSIRStep_neg_witness`.
-/

@[expose] public section

open Set
open scoped NNReal

namespace Papers.arxiv_2609_21904

/-! ## General Force of Infection and Homogeneous Mixing -/

section ForceOfInfection

/-- Force of infection `λ = c * p * ν`, determined by contact rate `c`, probability `p` that a
contact is with an infectious individual, and per-contact transmission probability `ν`. -/
def forceOfInfection (c p ν : ℝ) : ℝ :=
  c * p * ν

/-- Defining equality for `Epidemiology.SIR.forceOfInfection`. -/
theorem forceOfInfection_def : forceOfInfection = fun c p ν ↦ c * p * ν := rfl

/-- Evaluation of `Epidemiology.SIR.forceOfInfection`. -/
@[simp, grind =]
theorem forceOfInfection_apply (c p ν : ℝ) : forceOfInfection c p ν = c * p * ν := rfl

/-- Infection prevalence `p = I / N`, the proportion of infectious individuals in a population of
size `N`. -/
noncomputable def infectionPrevalence (I N : ℝ) : ℝ :=
  I / N

/-- Defining equality for `Epidemiology.SIR.infectionPrevalence`. -/
theorem infectionPrevalence_def : infectionPrevalence = fun I N ↦ I / N := rfl

/-- Evaluation of `Epidemiology.SIR.infectionPrevalence`. -/
@[simp, grind =]
theorem infectionPrevalence_apply (I N : ℝ) : infectionPrevalence I N = I / N := rfl

/-- Homogeneous-mixing force of infection `λ = c * (I / N) * ν`. -/
noncomputable def homogeneousForceOfInfection (c ν I N : ℝ) : ℝ :=
  forceOfInfection c (infectionPrevalence I N) ν

/-- Defining equality for `Epidemiology.SIR.homogeneousForceOfInfection`. -/
theorem homogeneousForceOfInfection_def (c ν I N : ℝ) :
    homogeneousForceOfInfection c ν I N = forceOfInfection c (infectionPrevalence I N) ν := rfl

/-- Expanded formula for `Epidemiology.SIR.homogeneousForceOfInfection`. -/
@[simp, grind =]
theorem homogeneousForceOfInfection_apply (c ν I N : ℝ) :
    homogeneousForceOfInfection c ν I N = c * (I / N) * ν := rfl

/-- Homogeneous-mixing mass-action infection flow `Φ_{S → I} = c * (I / N) * ν * S`. -/
noncomputable def homogeneousInfectionFlow (c ν S I N : ℝ) : ℝ :=
  linearInfectionFlow (homogeneousForceOfInfection c ν I N) S

/-- Defining equality for `Epidemiology.SIR.homogeneousInfectionFlow`. -/
theorem homogeneousInfectionFlow_def (c ν S I N : ℝ) :
    homogeneousInfectionFlow c ν S I N =
      linearInfectionFlow (homogeneousForceOfInfection c ν I N) S := rfl

/-- Expanded formula for `Epidemiology.SIR.homogeneousInfectionFlow`. -/
@[simp, grind =]
theorem homogeneousInfectionFlow_apply (c ν S I N : ℝ) :
    homogeneousInfectionFlow c ν S I N = c * (I / N) * ν * S := by
  rw [homogeneousInfectionFlow_def, linearInfectionFlow_apply, homogeneousForceOfInfection_apply]

end ForceOfInfection

/-! ## Density-Dependent Transmission -/

section DensityDependent

/-- Density-dependent contact rate `c = κ * (N / A)`, proportional to population density `N / A`
with proportionality constant `κ`. -/
noncomputable def densityContactRate (κ N A : ℝ) : ℝ :=
  κ * (N / A)

/-- Defining equality for `Epidemiology.SIR.densityContactRate`. -/
theorem densityContactRate_def : densityContactRate = fun κ N A ↦ κ * (N / A) := rfl

/-- Evaluation of `Epidemiology.SIR.densityContactRate`. -/
@[simp, grind =]
theorem densityContactRate_apply (κ N A : ℝ) : densityContactRate κ N A = κ * (N / A) := rfl

/-- Density-dependent transmission coefficient `β = κ * ν`. -/
def densityTransmissionCoeff (κ ν : ℝ) : ℝ :=
  κ * ν

/-- Defining equality for `Epidemiology.SIR.densityTransmissionCoeff`. -/
theorem densityTransmissionCoeff_def : densityTransmissionCoeff = fun κ ν ↦ κ * ν := rfl

/-- Evaluation of `Epidemiology.SIR.densityTransmissionCoeff`. -/
@[simp, grind =]
theorem densityTransmissionCoeff_apply (κ ν : ℝ) : densityTransmissionCoeff κ ν = κ * ν := rfl

/-- Area-normalized density-dependent transmission coefficient `\bar{β} = β / A`. -/
noncomputable def barBeta (β A : ℝ) : ℝ :=
  β / A

/-- Defining equality for `Epidemiology.SIR.barBeta`. -/
theorem barBeta_def : barBeta = fun β A ↦ β / A := rfl

/-- Evaluation of `Epidemiology.SIR.barBeta`. -/
@[simp, grind =]
theorem barBeta_apply (β A : ℝ) : barBeta β A = β / A := rfl

/-- Density-dependent mass-action infection flow `Φ_{S → I} = βbar * S * I`. -/
def densityInfectionFlow (βbar S I : ℝ) : ℝ :=
  βbar * S * I

/-- Defining equality for `Epidemiology.SIR.densityInfectionFlow`. -/
theorem densityInfectionFlow_def : densityInfectionFlow = fun βbar S I ↦ βbar * S * I := rfl

/-- Evaluation of `Epidemiology.SIR.densityInfectionFlow`. -/
@[simp, grind =]
theorem densityInfectionFlow_apply (βbar S I : ℝ) :
    densityInfectionFlow βbar S I = βbar * S * I := rfl

/-- For nonzero population `N ≠ 0`, the density-dependent contact rate `κ * (N / A)` yields the
homogeneous force of infection `κ * ν * (I / A)`. -/
theorem homogeneousForceOfInfection_densityContactRate (κ ν I A : ℝ) {N : ℝ} (hN : N ≠ 0) :
    homogeneousForceOfInfection (densityContactRate κ N A) ν I N = κ * ν * (I / A) := by
  simp only [homogeneousForceOfInfection_apply, densityContactRate_apply]
  field_simp [hN]

/-- For nonzero population `N ≠ 0`, the density-dependent homogeneous infection flow simplifies to
`κ * ν * (I * S / A)`. -/
theorem homogeneousInfectionFlow_densityContactRate_eq (κ ν S I A : ℝ) {N : ℝ} (hN : N ≠ 0) :
    homogeneousInfectionFlow (densityContactRate κ N A) ν S I N = κ * ν * (I * S / A) := by
  simp only [homogeneousInfectionFlow_apply, densityContactRate_apply]
  field_simp [hN]

/-- For nonzero population `N ≠ 0`, the density-dependent homogeneous infection flow equals
`(densityTransmissionCoeff κ ν / A) * (S * I)`. -/
theorem homogeneousInfectionFlow_densityContactRate (κ ν S I A : ℝ) {N : ℝ} (hN : N ≠ 0) :
    homogeneousInfectionFlow (densityContactRate κ N A) ν S I N =
      (densityTransmissionCoeff κ ν / A) * (S * I) := by
  rw [homogeneousInfectionFlow_densityContactRate_eq κ ν S I A hN, densityTransmissionCoeff_apply]
  ring

/-- For nonzero population `N ≠ 0`, `densityInfectionFlow (barBeta (densityTransmissionCoeff κ ν) A)
S I` coincides with the density-dependent homogeneous infection flow. -/
theorem densityInfectionFlow_barBeta_eq_homogeneous (κ ν S I A : ℝ) {N : ℝ} (hN : N ≠ 0) :
    densityInfectionFlow (barBeta (densityTransmissionCoeff κ ν) A) S I =
      homogeneousInfectionFlow (densityContactRate κ N A) ν S I N := by
  rw [homogeneousInfectionFlow_densityContactRate κ ν S I A hN, densityInfectionFlow_apply,
    barBeta_apply]
  ring

/-- Continuous-time density-dependent SIR system on `[a, b]` with transmission rate `βbar` and
recovery rate `γ`. -/
def IsDensityContinuousSIR (βbar γ a b : ℝ) (S I R : ℝ → ℝ) : Prop :=
  IsContinuousFlowSIR (fun t ↦ densityInfectionFlow βbar (S t) (I t))
    (fun t ↦ linearRecoveryFlow γ (I t)) a b S I R

/-- Defining characterization of `Epidemiology.SIR.IsDensityContinuousSIR`. -/
theorem isDensityContinuousSIR_def (βbar γ a b : ℝ) (S I R : ℝ → ℝ) :
    IsDensityContinuousSIR βbar γ a b S I R ↔
      IsContinuousFlowSIR (fun t ↦ densityInfectionFlow βbar (S t) (I t))
        (fun t ↦ linearRecoveryFlow γ (I t)) a b S I R := Iff.rfl

/-- Differential-equation characterization of `Epidemiology.SIR.IsDensityContinuousSIR`:
`S' = -(βbar * I * S)`, `I' = βbar * I * S - γ * I`, and `R' = γ * I` on `Ioo a b`. -/
theorem isDensityContinuousSIR_iff (βbar γ a b : ℝ) (S I R : ℝ → ℝ) :
    IsDensityContinuousSIR βbar γ a b S I R ↔
      ContinuousOn S (Icc a b) ∧ ContinuousOn I (Icc a b) ∧ ContinuousOn R (Icc a b) ∧
        ∀ t ∈ Ioo a b,
          HasDerivAt S (-(βbar * I t * S t)) t ∧
          HasDerivAt I (βbar * I t * S t - γ * I t) t ∧
          HasDerivAt R (γ * I t) t := by
  rw [isDensityContinuousSIR_def, isContinuousFlowSIR_def]
  simp only [densityInfectionFlow_apply, linearRecoveryFlow_apply, mul_right_comm βbar]

/-- Equivalence between `Epidemiology.SIR.IsDensityContinuousSIR` and
`Epidemiology.SIR.IsLinearContinuousSIR` with time-dependent force of infection `t ↦ βbar * I t`. -/
theorem isDensityContinuousSIR_iff_isLinearContinuousSIR (βbar γ a b : ℝ) (S I R : ℝ → ℝ) :
    IsDensityContinuousSIR βbar γ a b S I R ↔
      IsLinearContinuousSIR (fun t ↦ βbar * I t) γ a b S I R := by
  rw [isDensityContinuousSIR_iff, isLinearContinuousSIR_iff]

/-- Continuity of the susceptible component of a continuous density-dependent SIR solution. -/
theorem IsDensityContinuousSIR.continuousOn_S {βbar γ a b : ℝ} {S I R : ℝ → ℝ}
    (h : IsDensityContinuousSIR βbar γ a b S I R) : ContinuousOn S (Icc a b) :=
  ((isDensityContinuousSIR_iff βbar γ a b S I R).mp h).1

/-- Continuity of the infectious component of a continuous density-dependent SIR solution. -/
theorem IsDensityContinuousSIR.continuousOn_I {βbar γ a b : ℝ} {S I R : ℝ → ℝ}
    (h : IsDensityContinuousSIR βbar γ a b S I R) : ContinuousOn I (Icc a b) :=
  ((isDensityContinuousSIR_iff βbar γ a b S I R).mp h).2.1

/-- Continuity of the recovered component of a continuous density-dependent SIR solution. -/
theorem IsDensityContinuousSIR.continuousOn_R {βbar γ a b : ℝ} {S I R : ℝ → ℝ}
    (h : IsDensityContinuousSIR βbar γ a b S I R) : ContinuousOn R (Icc a b) :=
  ((isDensityContinuousSIR_iff βbar γ a b S I R).mp h).2.2.1

/-- Total-population conservation for continuous density-dependent SIR trajectories anchored at
`a`. -/
theorem IsDensityContinuousSIR.totalPop_eq_const {βbar γ a b : ℝ} {S I R : ℝ → ℝ}
    (h : IsDensityContinuousSIR βbar γ a b S I R) :
    ∀ t ∈ Icc a b, S t + I t + R t = S a + I a + R a := by
  rw [isDensityContinuousSIR_def] at h
  exact IsContinuousFlowSIR.totalPop_eq_const h

/-- Total-population conservation for continuous density-dependent SIR trajectories anchored at any
reference time `t₀ ∈ Icc a b`. -/
theorem IsDensityContinuousSIR.totalPop_eq_of_mem {βbar γ a b t₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsDensityContinuousSIR βbar γ a b S I R) (ht₀ : t₀ ∈ Icc a b) :
    ∀ t ∈ Icc a b, S t + I t + R t = S t₀ + I t₀ + R t₀ := by
  rw [isDensityContinuousSIR_def] at h
  exact IsContinuousFlowSIR.totalPop_eq_of_mem h ht₀

/-- Euclidean vector field on `EuclideanSpace ℝ (Fin 3)` for the continuous density-dependent SIR
ODE with transmission parameter `βbar` and recovery rate `γ`. -/
def densitySIRField (βbar γ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  massBalanceField
    (sirFlowMatrix (densityInfectionFlow βbar (x 0) (x 1)) (linearRecoveryFlow γ (x 1)))

/-- Defining equality for `Epidemiology.SIR.densitySIRField`. -/
theorem densitySIRField_def (βbar γ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    densitySIRField βbar γ x =
      massBalanceField
        (sirFlowMatrix (densityInfectionFlow βbar (x 0) (x 1)) (linearRecoveryFlow γ (x 1))) :=
  rfl

/-- Susceptible drift coordinate of `Epidemiology.SIR.densitySIRField`. -/
@[simp, grind =]
theorem densitySIRField_apply_zero (βbar γ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    densitySIRField βbar γ x 0 = -(βbar * x 0 * x 1) := by
  rw [densitySIRField_def, massBalanceField_sirFlowMatrix_zero, densityInfectionFlow_apply]

/-- Infectious drift coordinate of `Epidemiology.SIR.densitySIRField`. -/
@[simp, grind =]
theorem densitySIRField_apply_one (βbar γ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    densitySIRField βbar γ x 1 = βbar * x 0 * x 1 - γ * x 1 := by
  rw [densitySIRField_def, massBalanceField_sirFlowMatrix_one, densityInfectionFlow_apply,
    linearRecoveryFlow_apply]

/-- Recovered drift coordinate of `Epidemiology.SIR.densitySIRField`. -/
@[simp, grind =]
theorem densitySIRField_apply_two (βbar γ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    densitySIRField βbar γ x 2 = γ * x 1 := by
  rw [densitySIRField_def, massBalanceField_sirFlowMatrix_two, linearRecoveryFlow_apply]

/-- Evaluation of `Epidemiology.SIR.densitySIRField` on an embedded `SIRState`. -/
theorem densitySIRField_toEuclid (βbar γ : ℝ) (x : SIRState) :
    densitySIRField βbar γ (toEuclid x) =
      toEuclid ⟨-(βbar * x.S * x.I), βbar * x.S * x.I - γ * x.I, γ * x.I⟩ := by
  ext i
  fin_cases i <;> simp

/-- `Epidemiology.SIR.densitySIRField` is conservative: its coordinate sum vanishes identically. -/
theorem sum_densitySIRField_eq_zero (βbar γ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    ∑ i : Fin 3, densitySIRField βbar γ x i = 0 :=
  sum_massBalanceField_eq_zero _

/-- `Epidemiology.SIR.densitySIRField` points inward on the zero faces of `ODE.boxCube (Fin 3) 0 N`
whenever `0 ≤ γ`. -/
theorem densitySIRField_inward {βbar γ N : ℝ} (hγ : 0 ≤ γ)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ ODE.boxCube (Fin 3) 0 N) (i : Fin 3)
    (hxi : x i = 0) : 0 ≤ densitySIRField βbar γ x i := by
  rw [ODE.mem_boxCube_iff] at hx
  fin_cases i
  · change 0 ≤ densitySIRField βbar γ x 0
    have hx0 : x 0 = 0 := hxi
    rw [densitySIRField_apply_zero, hx0, mul_zero, zero_mul, neg_zero]
  · change 0 ≤ densitySIRField βbar γ x 1
    have hx1 : x 1 = 0 := hxi
    rw [densitySIRField_apply_one, hx1, mul_zero, mul_zero, sub_self]
  · change 0 ≤ densitySIRField βbar γ x 2
    rw [densitySIRField_apply_two]
    exact mul_nonneg hγ (hx 1).1

/-- `Epidemiology.SIR.densitySIRField` is Lipschitz on `ODE.boxCube (Fin 3) 0 N` whenever `0 ≤ N`,
with explicit Lipschitz constant `3 * ‖βbar‖₊ * N.toNNReal + 2 * ‖γ‖₊`. -/
theorem densitySIRField_lipschitzOn (βbar γ : ℝ) {N : ℝ} (hN : 0 ≤ N) :
    LipschitzOnWith (3 * ‖βbar‖₊ * N.toNNReal + 2 * ‖γ‖₊) (densitySIRField βbar γ)
      (ODE.boxCube (Fin 3) 0 N) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [ODE.mem_boxCube_iff] at hx hy
  rw [dist_eq_norm, dist_eq_norm,
    ← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (NNReal.coe_nonneg _) (norm_nonneg _)),
    mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [PiLp.sub_apply, densitySIRField_apply_zero, densitySIRField_apply_one,
    densitySIRField_apply_two, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat,
    coe_nnNorm, Real.norm_eq_abs, Real.coe_toNNReal N hN]
  set d₀ : ℝ := x 0 - y 0
  set d₁ : ℝ := x 1 - y 1
  set d₂ : ℝ := x 2 - y 2
  set p : ℝ := x 0 * x 1 - y 0 * y 1
  have hp_eq : p = d₀ * x 1 + y 0 * d₁ := by dsimp [p, d₀, d₁]; ring
  have hx1_sq : x 1 ^ 2 ≤ N ^ 2 := sq_le_sq' (by linarith [(hx 1).1]) (hx 1).2
  have hy0_sq : y 0 ^ 2 ≤ N ^ 2 := sq_le_sq' (by linarith [(hy 0).1]) (hy 0).2
  have hp_sq : p ^ 2 ≤ 2 * N ^ 2 * (d₀ ^ 2 + d₁ ^ 2) := by
    have h1 : (d₀ * x 1 + y 0 * d₁) ^ 2 ≤ 2 * (d₀ ^ 2 * x 1 ^ 2 + y 0 ^ 2 * d₁ ^ 2) := by
      nlinarith [sq_nonneg (d₀ * x 1 - y 0 * d₁)]
    have h2 : d₀ ^ 2 * x 1 ^ 2 ≤ d₀ ^ 2 * N ^ 2 := mul_le_mul_of_nonneg_left hx1_sq (sq_nonneg d₀)
    have h3 : y 0 ^ 2 * d₁ ^ 2 ≤ N ^ 2 * d₁ ^ 2 := mul_le_mul_of_nonneg_right hy0_sq (sq_nonneg d₁)
    rw [hp_eq]
    linarith
  have hcomp : (-βbar * p) ^ 2 + (βbar * p - γ * d₁) ^ 2 + (γ * d₁) ^ 2 ≤
      3 * βbar ^ 2 * p ^ 2 + 3 * γ ^ 2 * d₁ ^ 2 := by
    nlinarith [sq_nonneg (βbar * p + γ * d₁)]
  have hrhs : 3 * βbar ^ 2 * p ^ 2 + 3 * γ ^ 2 * d₁ ^ 2 ≤
      (3 * |βbar| * N + 2 * |γ|) ^ 2 * (d₀ ^ 2 + d₁ ^ 2 + d₂ ^ 2) := by
    have hA : 3 * βbar ^ 2 * p ^ 2 ≤ 6 * βbar ^ 2 * N ^ 2 * (d₀ ^ 2 + d₁ ^ 2) := by
      have hmul := mul_le_mul_of_nonneg_left hp_sq (by positivity : 0 ≤ 3 * βbar ^ 2)
      linarith
    have hB : 3 * γ ^ 2 * d₁ ^ 2 ≤ 4 * γ ^ 2 * (d₀ ^ 2 + d₁ ^ 2 + d₂ ^ 2) := by
      nlinarith [sq_nonneg γ, sq_nonneg d₀, sq_nonneg d₁, sq_nonneg d₂]
    have hC : 6 * βbar ^ 2 * N ^ 2 * (d₀ ^ 2 + d₁ ^ 2) ≤
        9 * βbar ^ 2 * N ^ 2 * (d₀ ^ 2 + d₁ ^ 2 + d₂ ^ 2) := by
      nlinarith [sq_nonneg (βbar * N), sq_nonneg d₀, sq_nonneg d₁, sq_nonneg d₂]
    have hcross : 0 ≤ 12 * |βbar| * N * |γ| * (d₀ ^ 2 + d₁ ^ 2 + d₂ ^ 2) := by positivity
    calc 3 * βbar ^ 2 * p ^ 2 + 3 * γ ^ 2 * d₁ ^ 2
      _ ≤ 9 * βbar ^ 2 * N ^ 2 * (d₀ ^ 2 + d₁ ^ 2 + d₂ ^ 2) +
          4 * γ ^ 2 * (d₀ ^ 2 + d₁ ^ 2 + d₂ ^ 2) := by linarith
      _ ≤ (9 * βbar ^ 2 * N ^ 2 + 12 * |βbar| * N * |γ| + 4 * γ ^ 2) *
          (d₀ ^ 2 + d₁ ^ 2 + d₂ ^ 2) := by linarith
      _ = (3 * |βbar| * N + 2 * |γ|) ^ 2 * (d₀ ^ 2 + d₁ ^ 2 + d₂ ^ 2) := by
          rw [show (3 * |βbar| * N + 2 * |γ|) ^ 2 =
            9 * |βbar| ^ 2 * N ^ 2 + 12 * |βbar| * N * |γ| + 4 * |γ| ^ 2 by ring,
            sq_abs, sq_abs]
  have hgoal : (-(βbar * x 0 * x 1) - -(βbar * y 0 * y 1)) ^ 2 +
      (βbar * x 0 * x 1 - γ * x 1 - (βbar * y 0 * y 1 - γ * y 1)) ^ 2 +
      (γ * x 1 - γ * y 1) ^ 2 =
      (-βbar * p) ^ 2 + (βbar * p - γ * d₁) ^ 2 + (γ * d₁) ^ 2 := by
    dsimp [p, d₁]; ring
  rw [hgoal]
  exact hcomp.trans hrhs

/-- `Epidemiology.SIR.densitySIRField` is Lipschitz on `ODE.boxCube (Fin 3) 0 N` when `0 ≤ βbar`,
`0 ≤ γ`, and `0 ≤ N`, with explicit Lipschitz constant
`3 * βbar.toNNReal * N.toNNReal + 2 * γ.toNNReal`. -/
theorem densitySIRField_lipschitzOn_of_nonneg {βbar γ N : ℝ} (hβ : 0 ≤ βbar) (hγ : 0 ≤ γ)
    (hN : 0 ≤ N) :
    LipschitzOnWith (3 * βbar.toNNReal * N.toNNReal + 2 * γ.toNNReal) (densitySIRField βbar γ)
      (ODE.boxCube (Fin 3) 0 N) := by
  have hβ_eq : ‖βbar‖₊ = βbar.toNNReal := by
    ext; simp [Real.coe_toNNReal βbar hβ, abs_of_nonneg hβ]
  have hγ_eq : ‖γ‖₊ = γ.toNNReal := by
    ext; simp [Real.coe_toNNReal γ hγ, abs_of_nonneg hγ]
  rw [← hβ_eq, ← hγ_eq]
  exact densitySIRField_lipschitzOn βbar γ hN

/-- **Global existence, uniqueness, and simplex invariance on `[a, b]` for the continuous
density-dependent SIR model**: for `a ≤ b`, `0 ≤ βbar`, `0 ≤ γ`, and any initial state
`x₀ ∈ SIRState.InSimplex N`, there exists a unique continuous solution `(S, I, R)` on `[a, b]`
starting at `x₀`, remaining in `SIRState.InSimplex N` for all `t ∈ Icc a b`, and unique among
all continuous nonnegative solutions on `[a, b]`. -/
theorem existsUnique_densityContinuousSIR_on_Icc {βbar γ a b N : ℝ}
    (hab : a ≤ b) (hβ : 0 ≤ βbar) (hγ : 0 ≤ γ) {x₀ : SIRState} (hx₀ : x₀.InSimplex N) :
    ∃ S I R : ℝ → ℝ,
      ContinuousOn S (Icc a b) ∧ ContinuousOn I (Icc a b) ∧ ContinuousOn R (Icc a b) ∧
      S a = x₀.S ∧ I a = x₀.I ∧ R a = x₀.R ∧
      (∀ t ∈ Icc a b, (⟨S t, I t, R t⟩ : SIRState).InSimplex N) ∧
      IsDensityContinuousSIR βbar γ a b S I R ∧
      ∀ S' I' R' : ℝ → ℝ,
        S' a = x₀.S → I' a = x₀.I → R' a = x₀.R →
        (∀ t ∈ Ioo a b, (⟨S' t, I' t, R' t⟩ : SIRState).IsNonneg) →
        IsDensityContinuousSIR βbar γ a b S' I' R' →
        EqOn S' S (Icc a b) ∧ EqOn I' I (Icc a b) ∧ EqOn R' R (Icc a b) := by
  have hx₀_mem : toEuclid x₀ ∈ ODE.massSimplex (Fin 3) N := by
    rw [← sirStateEquivEuclid_apply, ← inSimplex_iff_mem_massSimplex]
    exact hx₀
  obtain ⟨x, hx_cont, hx_a, hx_simp, -, hx_dIoo, hx_uniq⟩ :=
    ODE.existsUnique_simplex_sol_on_Icc (v := fun _ ↦ densitySIRField βbar γ) hab hx₀.nonneg_total
      hx₀_mem (fun _ _ ↦ continuousOn_const)
      (fun _ _ ↦ densitySIRField_lipschitzOn_of_nonneg hβ hγ hx₀.nonneg_total)
      (fun _ _ y _ ↦ sum_densitySIRField_eq_zero βbar γ y)
      (fun _ _ y hy i hyi ↦ densitySIRField_inward hγ hy i hyi)
  let S : ℝ → ℝ := fun t ↦ x t 0
  let I : ℝ → ℝ := fun t ↦ x t 1
  let R : ℝ → ℝ := fun t ↦ x t 2
  have hS_cont : ContinuousOn S (Icc a b) :=
    (EuclideanSpace.proj (0 : Fin 3)).continuous.comp_continuousOn hx_cont
  have hI_cont : ContinuousOn I (Icc a b) :=
    (EuclideanSpace.proj (1 : Fin 3)).continuous.comp_continuousOn hx_cont
  have hR_cont : ContinuousOn R (Icc a b) :=
    (EuclideanSpace.proj (2 : Fin 3)).continuous.comp_continuousOn hx_cont
  have h_eq_state (t : ℝ) : (⟨S t, I t, R t⟩ : SIRState) = ofEuclid (x t) := rfl
  have h_simplex (t : ℝ) (ht : t ∈ Icc a b) : (⟨S t, I t, R t⟩ : SIRState).InSimplex N := by
    rw [h_eq_state, inSimplex_iff_mem_massSimplex, sirStateEquivEuclid_apply]
    have hto : toEuclid (ofEuclid (x t)) = x t := sirStateEquivEuclid.apply_symm_apply (x t)
    rw [hto]
    exact hx_simp t ht
  have h_ode : IsDensityContinuousSIR βbar γ a b S I R := by
    rw [isDensityContinuousSIR_iff]
    refine ⟨hS_cont, hI_cont, hR_cont, fun t ht ↦ ?_⟩
    have hd0 : HasDerivAt S (densitySIRField βbar γ (x t) 0) t := by
      change HasDerivAt (EuclideanSpace.proj (0 : Fin 3) ∘ x)
        (EuclideanSpace.proj (0 : Fin 3) (densitySIRField βbar γ (x t))) t
      exact (EuclideanSpace.proj (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt t (hx_dIoo t ht)
    have hd1 : HasDerivAt I (densitySIRField βbar γ (x t) 1) t := by
      change HasDerivAt (EuclideanSpace.proj (1 : Fin 3) ∘ x)
        (EuclideanSpace.proj (1 : Fin 3) (densitySIRField βbar γ (x t))) t
      exact (EuclideanSpace.proj (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt t (hx_dIoo t ht)
    have hd2 : HasDerivAt R (densitySIRField βbar γ (x t) 2) t := by
      change HasDerivAt (EuclideanSpace.proj (2 : Fin 3) ∘ x)
        (EuclideanSpace.proj (2 : Fin 3) (densitySIRField βbar γ (x t))) t
      exact (EuclideanSpace.proj (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt t (hx_dIoo t ht)
    rw [densitySIRField_apply_zero, mul_right_comm βbar (x t 0) (x t 1)] at hd0
    rw [densitySIRField_apply_one, mul_right_comm βbar (x t 0) (x t 1)] at hd1
    rw [densitySIRField_apply_two] at hd2
    exact ⟨hd0, hd1, hd2⟩
  refine ⟨S, I, R, hS_cont, hI_cont, hR_cont, ?_, ?_, ?_, h_simplex, h_ode, ?_⟩
  · simpa [S] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hx_a
  · simpa [I] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hx_a
  · simpa [R] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hx_a
  · intro S' I' R' haS haI haR hnn hsol'
    let y : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ toEuclid ⟨S' s, I' s, R' s⟩
    have hflow' : IsContinuousFlowSIR (fun t ↦ densityInfectionFlow βbar (S' t) (I' t))
        (fun t ↦ linearRecoveryFlow γ (I' t)) a b S' I' R' := by
      rwa [← isDensityContinuousSIR_def]
    have hy_cont : ContinuousOn y (Icc a b) := hflow'.continuousOn_toEuclid
    have hy_a : y a = toEuclid x₀ := by
      ext i
      fin_cases i <;> simp [y, haS, haI, haR]
    have hy_box : ∀ t ∈ Ioo a b, y t ∈ ODE.boxCube (Fin 3) 0 N := by
      intro t ht
      have htot := hsol'.totalPop_eq_const t (Ioo_subset_Icc_self ht)
      have hsimp' : (⟨S' t, I' t, R' t⟩ : SIRState).InSimplex N := by
        rw [SIRState.inSimplex_iff, SIRState.totalPop_mk]
        refine ⟨hnn t ht, ?_⟩
        rw [htot, haS, haI, haR, ← SIRState.totalPop_def]
        exact hx₀.totalPop_eq
      rw [inSimplex_iff_mem_massSimplex, sirStateEquivEuclid_apply] at hsimp'
      exact ODE.massSimplex_subset_boxCube (Fin 3) N hsimp'
    have hy_deriv : ∀ t ∈ Ioo a b, HasDerivAt y (densitySIRField βbar γ (y t)) t := by
      intro t ht
      have hd := hflow'.hasDerivAt_toEuclid ht
      simpa only [densitySIRField_def, y, toEuclid_apply_zero, toEuclid_apply_one] using hd
    have hy_eq : EqOn y x (Icc a b) := hx_uniq y hy_cont hy_a hy_box hy_deriv
    refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · simpa [y, S] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) (hy_eq ht)
    · simpa [y, I] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) (hy_eq ht)
    · simpa [y, R] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) (hy_eq ht)

/-- Unit-step discrete density-dependent SIR update map. -/
def densityDiscreteSIRStep (βbar γ : ℝ) (x : SIRState) : SIRState :=
  linearDiscreteSIRStep (βbar * x.I) γ x

/-- Defining equality for `Epidemiology.SIR.densityDiscreteSIRStep`. -/
theorem densityDiscreteSIRStep_def (βbar γ : ℝ) (x : SIRState) :
    densityDiscreteSIRStep βbar γ x = linearDiscreteSIRStep (βbar * x.I) γ x := rfl

/-- Susceptible component after one discrete density-dependent SIR step. -/
@[simp, grind =]
theorem densityDiscreteSIRStep_S (βbar γ : ℝ) (x : SIRState) :
    (densityDiscreteSIRStep βbar γ x).S = x.S - βbar * x.S * x.I := by
  rw [densityDiscreteSIRStep_def, linearDiscreteSIRStep_S]
  ring

/-- Infectious component after one discrete density-dependent SIR step. -/
@[simp, grind =]
theorem densityDiscreteSIRStep_I (βbar γ : ℝ) (x : SIRState) :
    (densityDiscreteSIRStep βbar γ x).I = x.I + βbar * x.S * x.I - γ * x.I := by
  rw [densityDiscreteSIRStep_def, linearDiscreteSIRStep_I]
  ring

/-- Recovered component after one discrete density-dependent SIR step. -/
@[simp, grind =]
theorem densityDiscreteSIRStep_R (βbar γ : ℝ) (x : SIRState) :
    (densityDiscreteSIRStep βbar γ x).R = x.R + γ * x.I := by
  rw [densityDiscreteSIRStep_def, linearDiscreteSIRStep_R]

/-- One discrete density-dependent SIR step conserves total population. -/
@[simp, grind =]
theorem totalPop_densityDiscreteSIRStep (βbar γ : ℝ) (x : SIRState) :
    (densityDiscreteSIRStep βbar γ x).totalPop = x.totalPop :=
  totalPop_linearDiscreteSIRStep (βbar * x.I) γ x

/-- Trajectory of the unit-step discrete density-dependent SIR recurrence starting at `x₀`. -/
def densityDiscreteSIR (βbar γ : ℝ) (x₀ : SIRState) (n : ℕ) : SIRState :=
  (densityDiscreteSIRStep βbar γ)^[n] x₀

/-- Defining equality for `Epidemiology.SIR.densityDiscreteSIR`. -/
theorem densityDiscreteSIR_def (βbar γ : ℝ) (x₀ : SIRState) (n : ℕ) :
    densityDiscreteSIR βbar γ x₀ n = (densityDiscreteSIRStep βbar γ)^[n] x₀ := rfl

/-- Step `0` of `Epidemiology.SIR.densityDiscreteSIR` is the initial state `x₀`. -/
@[simp, grind =]
theorem densityDiscreteSIR_zero (βbar γ : ℝ) (x₀ : SIRState) :
    densityDiscreteSIR βbar γ x₀ 0 = x₀ := rfl

/-- Step `n + 1` of `Epidemiology.SIR.densityDiscreteSIR` applies `densityDiscreteSIRStep`. -/
@[simp, grind =]
theorem densityDiscreteSIR_succ (βbar γ : ℝ) (x₀ : SIRState) (n : ℕ) :
    densityDiscreteSIR βbar γ x₀ (n + 1) =
      densityDiscreteSIRStep βbar γ (densityDiscreteSIR βbar γ x₀ n) :=
  Function.iterate_succ_apply' _ _ _

/-- Total-population conservation along the discrete density-dependent SIR trajectory. -/
@[simp, grind =]
theorem totalPop_densityDiscreteSIR (βbar γ : ℝ) (x₀ : SIRState) (n : ℕ) :
    (densityDiscreteSIR βbar γ x₀ n).totalPop = x₀.totalPop := by
  induction n with
  | zero => rfl
  | succ n ih => rw [densityDiscreteSIR_succ, totalPop_densityDiscreteSIRStep, ih]

/-- Single-step simplex invariance for `densityDiscreteSIRStep` under the step-level bound
`βbar * x.I ≤ 1` and `γ ∈ [0, 1]`. -/
theorem inSimplex_densityDiscreteSIRStep_of_le {N βbar γ : ℝ} {x : SIRState} (hx : x.InSimplex N)
    (hβ0 : 0 ≤ βbar) (hβI : βbar * x.I ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    (densityDiscreteSIRStep βbar γ x).InSimplex N := by
  rw [densityDiscreteSIRStep_def]
  exact inSimplex_linearDiscreteSIRStep hx (mul_nonneg hβ0 hx.I_nonneg) hβI hγ0 hγ1

/-- Conditional forward invariance of `SIRState.InSimplex N` under `densityDiscreteSIRStep` when
`0 ≤ βbar`, `βbar * N ≤ 1`, `0 ≤ γ`, and `γ ≤ 1`. -/
theorem inSimplex_densityDiscreteSIRStep {N βbar γ : ℝ} {x : SIRState} (hx : x.InSimplex N)
    (hβ0 : 0 ≤ βbar) (hβN : βbar * N ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    (densityDiscreteSIRStep βbar γ x).InSimplex N :=
  inSimplex_densityDiscreteSIRStep_of_le hx hβ0
    ((mul_le_mul_of_nonneg_left hx.I_le hβ0).trans hβN) hγ0 hγ1

/-- Conditional forward invariance of `SIRState.InSimplex N` along the full discrete
density-dependent SIR trajectory when `0 ≤ βbar`, `βbar * N ≤ 1`, `0 ≤ γ`, and `γ ≤ 1`. -/
theorem inSimplex_densityDiscreteSIR {N βbar γ : ℝ} {x₀ : SIRState} (hx₀ : x₀.InSimplex N)
    (hβ0 : 0 ≤ βbar) (hβN : βbar * N ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (n : ℕ) :
    (densityDiscreteSIR βbar γ x₀ n).InSimplex N := by
  induction n with
  | zero => exact hx₀
  | succ n ih =>
    rw [densityDiscreteSIR_succ]
    exact inSimplex_densityDiscreteSIRStep ih hβ0 hβN hγ0 hγ1

/-- Whenever `0 < x.S` and `1 < βbar * x.I`, one step of `densityDiscreteSIRStep` produces a
strictly negative susceptible count `(densityDiscreteSIRStep βbar γ x).S < 0`. -/
theorem densityDiscreteSIRStep_S_neg_of_large_beta (βbar γ : ℝ) {x : SIRState}
    (hxS : 0 < x.S) (hbig : 1 < βbar * x.I) :
    (densityDiscreteSIRStep βbar γ x).S < 0 := by
  rw [densityDiscreteSIRStep_def, linearDiscreteSIRStep_S_eq_one_sub]
  nlinarith

/-- Explicit numerical witness showing that `densityDiscreteSIRStep` can exit the nonnegative
orthant and population simplex in one step when `βbar * I > 1`. -/
theorem densityDiscreteSIRStep_neg_witness (γ : ℝ) :
    let x₀ : SIRState := ⟨1, 2, 0⟩
    x₀.InSimplex 3 ∧ (densityDiscreteSIRStep 1 γ x₀).S = -1 ∧
      (densityDiscreteSIRStep 1 γ x₀).S < 0 ∧
      ¬ (densityDiscreteSIRStep 1 γ x₀).InSimplex 3 := by
  intro x₀
  refine ⟨⟨⟨by norm_num, by norm_num, by norm_num⟩,
      by dsimp [x₀]; norm_num⟩, ?_, ?_, ?_⟩
  · simp only [x₀, densityDiscreteSIRStep_S]
    norm_num
  · simp only [x₀, densityDiscreteSIRStep_S]
    norm_num
  · intro h
    have hs := h.S_nonneg
    simp only [x₀, densityDiscreteSIRStep_S] at hs
    linarith

end DensityDependent

/-! ## Frequency-Dependent Transmission and Fixed-`N` Equivalence -/

section FrequencyDependent

/-- Frequency-dependent transmission coefficient `β' = η * ν`, the product of constant contact
frequency `η` and per-contact transmission probability `ν`. -/
def freqTransmissionCoeff (η ν : ℝ) : ℝ :=
  η * ν

/-- Defining equality for `Epidemiology.SIR.freqTransmissionCoeff`. -/
theorem freqTransmissionCoeff_def : freqTransmissionCoeff = fun η ν ↦ η * ν := rfl

/-- Evaluation of `Epidemiology.SIR.freqTransmissionCoeff`. -/
@[simp, grind =]
theorem freqTransmissionCoeff_apply (η ν : ℝ) : freqTransmissionCoeff η ν = η * ν := rfl

/-- Frequency-dependent mass-action infection flow `Φ_{S → I} = β' * S * I / N`. -/
noncomputable def freqInfectionFlow (β' N S I : ℝ) : ℝ :=
  β' * S * I / N

/-- Defining equality for `Epidemiology.SIR.freqInfectionFlow`. -/
theorem freqInfectionFlow_def : freqInfectionFlow = fun β' N S I ↦ β' * S * I / N := rfl

/-- Evaluation of `Epidemiology.SIR.freqInfectionFlow`. -/
@[simp, grind =]
theorem freqInfectionFlow_apply (β' N S I : ℝ) :
    freqInfectionFlow β' N S I = β' * S * I / N := rfl

/-- With constant contact rate `c = η`, the homogeneous force of infection equals
`freqTransmissionCoeff η ν * (I / N)`. -/
theorem homogeneousForceOfInfection_constContact (η ν I N : ℝ) :
    homogeneousForceOfInfection η ν I N = freqTransmissionCoeff η ν * (I / N) := by
  simp only [homogeneousForceOfInfection_apply, freqTransmissionCoeff_apply]
  ring

/-- With constant contact rate `c = η`, the homogeneous infection flow equals
`freqInfectionFlow (freqTransmissionCoeff η ν) N S I`. -/
theorem homogeneousInfectionFlow_constContact (η ν S I N : ℝ) :
    homogeneousInfectionFlow η ν S I N =
      freqInfectionFlow (freqTransmissionCoeff η ν) N S I := by
  simp only [homogeneousInfectionFlow_apply, freqInfectionFlow_apply, freqTransmissionCoeff_apply]
  ring

/-- Continuous-time frequency-dependent SIR system on `[a, b]` with transmission rate `β'`,
recovery rate `γ`, and total population `N`. -/
def IsFreqContinuousSIR (β' γ N a b : ℝ) (S I R : ℝ → ℝ) : Prop :=
  IsContinuousFlowSIR (fun t ↦ freqInfectionFlow β' N (S t) (I t))
    (fun t ↦ linearRecoveryFlow γ (I t)) a b S I R

/-- Defining characterization of `Epidemiology.SIR.IsFreqContinuousSIR`. -/
theorem isFreqContinuousSIR_def (β' γ N a b : ℝ) (S I R : ℝ → ℝ) :
    IsFreqContinuousSIR β' γ N a b S I R ↔
      IsContinuousFlowSIR (fun t ↦ freqInfectionFlow β' N (S t) (I t))
        (fun t ↦ linearRecoveryFlow γ (I t)) a b S I R := Iff.rfl

/-- Differential-equation characterization of `Epidemiology.SIR.IsFreqContinuousSIR`:
`S' = -(β' * I * S / N)`, `I' = β' * I * S / N - γ * I`, and `R' = γ * I` on `Ioo a b`. -/
theorem isFreqContinuousSIR_iff (β' γ N a b : ℝ) (S I R : ℝ → ℝ) :
    IsFreqContinuousSIR β' γ N a b S I R ↔
      ContinuousOn S (Icc a b) ∧ ContinuousOn I (Icc a b) ∧ ContinuousOn R (Icc a b) ∧
        ∀ t ∈ Ioo a b,
          HasDerivAt S (-(β' * I t * S t / N)) t ∧
          HasDerivAt I (β' * I t * S t / N - γ * I t) t ∧
          HasDerivAt R (γ * I t) t := by
  rw [isFreqContinuousSIR_def, isContinuousFlowSIR_def]
  simp only [freqInfectionFlow_apply, linearRecoveryFlow_apply, mul_right_comm β']

/-- Equivalence between `Epidemiology.SIR.IsFreqContinuousSIR` and
`Epidemiology.SIR.IsLinearContinuousSIR` with force of infection `t ↦ β' * I t / N`. -/
theorem isFreqContinuousSIR_iff_isLinearContinuousSIR (β' γ N a b : ℝ) (S I R : ℝ → ℝ) :
    IsFreqContinuousSIR β' γ N a b S I R ↔
      IsLinearContinuousSIR (fun t ↦ β' * I t / N) γ a b S I R := by
  rw [isFreqContinuousSIR_iff, isLinearContinuousSIR_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun t _ ↦ ?_
  rw [show β' * I t * S t / N = (β' * I t / N) * S t by ring]

/-- Continuity of the susceptible component of a continuous frequency-dependent SIR solution. -/
theorem IsFreqContinuousSIR.continuousOn_S {β' γ N a b : ℝ} {S I R : ℝ → ℝ}
    (h : IsFreqContinuousSIR β' γ N a b S I R) : ContinuousOn S (Icc a b) :=
  ((isFreqContinuousSIR_iff β' γ N a b S I R).mp h).1

/-- Continuity of the infectious component of a continuous frequency-dependent SIR solution. -/
theorem IsFreqContinuousSIR.continuousOn_I {β' γ N a b : ℝ} {S I R : ℝ → ℝ}
    (h : IsFreqContinuousSIR β' γ N a b S I R) : ContinuousOn I (Icc a b) :=
  ((isFreqContinuousSIR_iff β' γ N a b S I R).mp h).2.1

/-- Continuity of the recovered component of a continuous frequency-dependent SIR solution. -/
theorem IsFreqContinuousSIR.continuousOn_R {β' γ N a b : ℝ} {S I R : ℝ → ℝ}
    (h : IsFreqContinuousSIR β' γ N a b S I R) : ContinuousOn R (Icc a b) :=
  ((isFreqContinuousSIR_iff β' γ N a b S I R).mp h).2.2.1

/-- Total-population conservation for continuous frequency-dependent SIR trajectories anchored at
`a`. -/
theorem IsFreqContinuousSIR.totalPop_eq_const {β' γ N a b : ℝ} {S I R : ℝ → ℝ}
    (h : IsFreqContinuousSIR β' γ N a b S I R) :
    ∀ t ∈ Icc a b, S t + I t + R t = S a + I a + R a := by
  rw [isFreqContinuousSIR_def] at h
  exact IsContinuousFlowSIR.totalPop_eq_const h

/-- Total-population conservation for continuous frequency-dependent SIR trajectories anchored at
any reference time `t₀ ∈ Icc a b`. -/
theorem IsFreqContinuousSIR.totalPop_eq_of_mem {β' γ N a b t₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsFreqContinuousSIR β' γ N a b S I R) (ht₀ : t₀ ∈ Icc a b) :
    ∀ t ∈ Icc a b, S t + I t + R t = S t₀ + I t₀ + R t₀ := by
  rw [isFreqContinuousSIR_def] at h
  exact IsContinuousFlowSIR.totalPop_eq_of_mem h ht₀

/-- **Fixed-`N` continuous mathematical equivalence**: for `N ≠ 0`, the continuous
frequency-dependent SIR system with parameter `β'` is equivalent to the continuous
density-dependent SIR system with rescaled parameter `β' / N`. -/
theorem isFreqContinuousSIR_iff_isDensityContinuousSIR (β' γ : ℝ) {N : ℝ} (hN : N ≠ 0)
    (a b : ℝ) (S I R : ℝ → ℝ) :
    IsFreqContinuousSIR β' γ N a b S I R ↔ IsDensityContinuousSIR (β' / N) γ a b S I R := by
  rw [isFreqContinuousSIR_iff, isDensityContinuousSIR_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun t _ ↦ ?_
  rw [show β' * I t * S t / N = (β' / N) * I t * S t by field_simp [hN]]

/-- Euclidean vector field on `EuclideanSpace ℝ (Fin 3)` for the continuous frequency-dependent SIR
ODE with transmission parameter `β'`, recovery rate `γ`, and total population `N`. -/
noncomputable def freqSIRField (β' γ N : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  massBalanceField
    (sirFlowMatrix (freqInfectionFlow β' N (x 0) (x 1)) (linearRecoveryFlow γ (x 1)))

/-- Defining equality for `Epidemiology.SIR.freqSIRField`. -/
theorem freqSIRField_def (β' γ N : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    freqSIRField β' γ N x =
      massBalanceField
        (sirFlowMatrix (freqInfectionFlow β' N (x 0) (x 1)) (linearRecoveryFlow γ (x 1))) :=
  rfl

/-- Susceptible drift coordinate of `Epidemiology.SIR.freqSIRField`. -/
@[simp, grind =]
theorem freqSIRField_apply_zero (β' γ N : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    freqSIRField β' γ N x 0 = -(β' * x 0 * x 1 / N) := by
  rw [freqSIRField_def, massBalanceField_sirFlowMatrix_zero, freqInfectionFlow_apply]

/-- Infectious drift coordinate of `Epidemiology.SIR.freqSIRField`. -/
@[simp, grind =]
theorem freqSIRField_apply_one (β' γ N : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    freqSIRField β' γ N x 1 = β' * x 0 * x 1 / N - γ * x 1 := by
  rw [freqSIRField_def, massBalanceField_sirFlowMatrix_one, freqInfectionFlow_apply,
    linearRecoveryFlow_apply]

/-- Recovered drift coordinate of `Epidemiology.SIR.freqSIRField`. -/
@[simp, grind =]
theorem freqSIRField_apply_two (β' γ N : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    freqSIRField β' γ N x 2 = γ * x 1 := by
  rw [freqSIRField_def, massBalanceField_sirFlowMatrix_two, linearRecoveryFlow_apply]

/-- Fixed-`N` identification of `Epidemiology.SIR.freqSIRField` with
`Epidemiology.SIR.densitySIRField (β' / N) γ`. -/
theorem freqSIRField_eq_densitySIRField (β' γ N : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    freqSIRField β' γ N x = densitySIRField (β' / N) γ x := by
  ext i
  fin_cases i <;> simp <;> ring

/-- Evaluation of `Epidemiology.SIR.freqSIRField` on an embedded `SIRState`. -/
theorem freqSIRField_toEuclid (β' γ N : ℝ) (x : SIRState) :
    freqSIRField β' γ N (toEuclid x) =
      toEuclid ⟨-(β' * x.S * x.I / N), β' * x.S * x.I / N - γ * x.I, γ * x.I⟩ := by
  ext i
  fin_cases i <;> simp

/-- `Epidemiology.SIR.freqSIRField` is conservative: its coordinate sum vanishes identically. -/
theorem sum_freqSIRField_eq_zero (β' γ N : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    ∑ i : Fin 3, freqSIRField β' γ N x i = 0 :=
  sum_massBalanceField_eq_zero _

/-- `Epidemiology.SIR.freqSIRField` points inward on the zero faces of `ODE.boxCube (Fin 3) 0 N`
whenever `0 ≤ γ`. -/
theorem freqSIRField_inward {β' γ N : ℝ} (hγ : 0 ≤ γ)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ ODE.boxCube (Fin 3) 0 N) (i : Fin 3)
    (hxi : x i = 0) : 0 ≤ freqSIRField β' γ N x i := by
  rw [freqSIRField_eq_densitySIRField]
  exact densitySIRField_inward hγ hx i hxi

/-- `Epidemiology.SIR.freqSIRField` is Lipschitz on `ODE.boxCube (Fin 3) 0 N` whenever `0 < N`. -/
theorem freqSIRField_lipschitzOn (β' γ : ℝ) {N : ℝ} (hN : 0 < N) :
    LipschitzOnWith (3 * ‖β' / N‖₊ * N.toNNReal + 2 * ‖γ‖₊) (freqSIRField β' γ N)
      (ODE.boxCube (Fin 3) 0 N) := by
  have hfun : freqSIRField β' γ N = densitySIRField (β' / N) γ :=
    funext (freqSIRField_eq_densitySIRField β' γ N)
  rw [hfun]
  exact densitySIRField_lipschitzOn (β' / N) γ hN.le

/-- **Global existence, uniqueness, and simplex invariance on `[a, b]` for the continuous
frequency-dependent SIR model**: for `0 < N`, `0 ≤ β'`, `0 ≤ γ`, `a ≤ b`, and any initial state
`x₀ ∈ SIRState.InSimplex N`, there exists a unique continuous solution `(S, I, R)` on `[a, b]`
starting at `x₀`, remaining in `SIRState.InSimplex N` for all `t ∈ Icc a b`, and unique among
all continuous nonnegative solutions on `[a, b]`. -/
theorem existsUnique_freqContinuousSIR_on_Icc {β' γ N a b : ℝ}
    (hN : 0 < N) (hβ : 0 ≤ β') (hγ : 0 ≤ γ) (hab : a ≤ b)
    {x₀ : SIRState} (hx₀ : x₀.InSimplex N) :
    ∃ S I R : ℝ → ℝ,
      ContinuousOn S (Icc a b) ∧ ContinuousOn I (Icc a b) ∧ ContinuousOn R (Icc a b) ∧
      S a = x₀.S ∧ I a = x₀.I ∧ R a = x₀.R ∧
      (∀ t ∈ Icc a b, (⟨S t, I t, R t⟩ : SIRState).InSimplex N) ∧
      IsFreqContinuousSIR β' γ N a b S I R ∧
      ∀ S' I' R' : ℝ → ℝ,
        S' a = x₀.S → I' a = x₀.I → R' a = x₀.R →
        (∀ t ∈ Ioo a b, (⟨S' t, I' t, R' t⟩ : SIRState).IsNonneg) →
        IsFreqContinuousSIR β' γ N a b S' I' R' →
        EqOn S' S (Icc a b) ∧ EqOn I' I (Icc a b) ∧ EqOn R' R (Icc a b) := by
  obtain ⟨S, I, R, hSc, hIc, hRc, haS, haI, haR, hsimp, hdens, huniq⟩ :=
    existsUnique_densityContinuousSIR_on_Icc hab (div_nonneg hβ hN.le) hγ hx₀
  refine ⟨S, I, R, hSc, hIc, hRc, haS, haI, haR, hsimp, ?_, ?_⟩
  · exact (isFreqContinuousSIR_iff_isDensityContinuousSIR β' γ hN.ne' a b S I R).mpr hdens
  · intro S' I' R' haS' haI' haR' hnn hfreq'
    exact huniq S' I' R' haS' haI' haR' hnn
      ((isFreqContinuousSIR_iff_isDensityContinuousSIR β' γ hN.ne' a b S' I' R').mp hfreq')

/-- Unit-step discrete frequency-dependent SIR update map. -/
noncomputable def freqDiscreteSIRStep (β' γ N : ℝ) (x : SIRState) : SIRState :=
  linearDiscreteSIRStep (β' * x.I / N) γ x

/-- Defining equality for `Epidemiology.SIR.freqDiscreteSIRStep`. -/
theorem freqDiscreteSIRStep_def (β' γ N : ℝ) (x : SIRState) :
    freqDiscreteSIRStep β' γ N x = linearDiscreteSIRStep (β' * x.I / N) γ x := rfl

/-- Fixed-`N` equivalence between `freqDiscreteSIRStep` and rescaled `densityDiscreteSIRStep`. -/
theorem freqDiscreteSIRStep_eq_densityDiscreteSIRStep (β' γ N : ℝ) (x : SIRState) :
    freqDiscreteSIRStep β' γ N x = densityDiscreteSIRStep (β' / N) γ x := by
  rw [freqDiscreteSIRStep_def, densityDiscreteSIRStep_def, mul_div_right_comm]

/-- Susceptible component after one discrete frequency-dependent SIR step. -/
@[simp, grind =]
theorem freqDiscreteSIRStep_S (β' γ N : ℝ) (x : SIRState) :
    (freqDiscreteSIRStep β' γ N x).S = x.S - β' * x.S * x.I / N := by
  rw [freqDiscreteSIRStep_def, linearDiscreteSIRStep_S]
  ring

/-- Infectious component after one discrete frequency-dependent SIR step. -/
@[simp, grind =]
theorem freqDiscreteSIRStep_I (β' γ N : ℝ) (x : SIRState) :
    (freqDiscreteSIRStep β' γ N x).I = x.I + β' * x.S * x.I / N - γ * x.I := by
  rw [freqDiscreteSIRStep_def, linearDiscreteSIRStep_I]
  ring

/-- Recovered component after one discrete frequency-dependent SIR step. -/
@[simp, grind =]
theorem freqDiscreteSIRStep_R (β' γ N : ℝ) (x : SIRState) :
    (freqDiscreteSIRStep β' γ N x).R = x.R + γ * x.I := by
  rw [freqDiscreteSIRStep_def, linearDiscreteSIRStep_R]

/-- One discrete frequency-dependent SIR step conserves total population. -/
@[simp, grind =]
theorem totalPop_freqDiscreteSIRStep (β' γ N : ℝ) (x : SIRState) :
    (freqDiscreteSIRStep β' γ N x).totalPop = x.totalPop :=
  totalPop_linearDiscreteSIRStep (β' * x.I / N) γ x

/-- Trajectory of the unit-step discrete frequency-dependent SIR recurrence starting at `x₀`. -/
noncomputable def freqDiscreteSIR (β' γ N : ℝ) (x₀ : SIRState) (n : ℕ) : SIRState :=
  (freqDiscreteSIRStep β' γ N)^[n] x₀

/-- Defining equality for `Epidemiology.SIR.freqDiscreteSIR`. -/
theorem freqDiscreteSIR_def (β' γ N : ℝ) (x₀ : SIRState) (n : ℕ) :
    freqDiscreteSIR β' γ N x₀ n = (freqDiscreteSIRStep β' γ N)^[n] x₀ := rfl

/-- Step `0` of `Epidemiology.SIR.freqDiscreteSIR` is the initial state `x₀`. -/
@[simp, grind =]
theorem freqDiscreteSIR_zero (β' γ N : ℝ) (x₀ : SIRState) :
    freqDiscreteSIR β' γ N x₀ 0 = x₀ := rfl

/-- Step `n + 1` of `Epidemiology.SIR.freqDiscreteSIR` applies `freqDiscreteSIRStep`. -/
@[simp, grind =]
theorem freqDiscreteSIR_succ (β' γ N : ℝ) (x₀ : SIRState) (n : ℕ) :
    freqDiscreteSIR β' γ N x₀ (n + 1) =
      freqDiscreteSIRStep β' γ N (freqDiscreteSIR β' γ N x₀ n) :=
  Function.iterate_succ_apply' _ _ _

/-- Fixed-`N` equivalence between `freqDiscreteSIR` and rescaled `densityDiscreteSIR`. -/
theorem freqDiscreteSIR_eq_densityDiscreteSIR (β' γ N : ℝ) (x₀ : SIRState) (n : ℕ) :
    freqDiscreteSIR β' γ N x₀ n = densityDiscreteSIR (β' / N) γ x₀ n := by
  rw [freqDiscreteSIR_def, densityDiscreteSIR_def]
  have hstep : freqDiscreteSIRStep β' γ N = densityDiscreteSIRStep (β' / N) γ :=
    funext (freqDiscreteSIRStep_eq_densityDiscreteSIRStep β' γ N)
  rw [hstep]

/-- Total-population conservation along the discrete frequency-dependent SIR trajectory. -/
@[simp, grind =]
theorem totalPop_freqDiscreteSIR (β' γ N : ℝ) (x₀ : SIRState) (n : ℕ) :
    (freqDiscreteSIR β' γ N x₀ n).totalPop = x₀.totalPop := by
  rw [freqDiscreteSIR_eq_densityDiscreteSIR, totalPop_densityDiscreteSIR]

/-- Single-step simplex invariance for `freqDiscreteSIRStep` under the step-level bound
`β' * x.I / N ≤ 1` and `γ ∈ [0, 1]`. -/
theorem inSimplex_freqDiscreteSIRStep_of_le {N β' γ : ℝ} {x : SIRState} (hx : x.InSimplex N)
    (hN : 0 < N) (hβ0 : 0 ≤ β') (hβI : β' * x.I / N ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    (freqDiscreteSIRStep β' γ N x).InSimplex N := by
  rw [freqDiscreteSIRStep_eq_densityDiscreteSIRStep]
  refine inSimplex_densityDiscreteSIRStep_of_le hx (div_nonneg hβ0 hN.le) ?_ hγ0 hγ1
  rwa [← mul_div_right_comm]

/-- Conditional forward invariance of `SIRState.InSimplex N` under `freqDiscreteSIRStep` when
`0 < N`, `0 ≤ β'`, `β' ≤ 1`, `0 ≤ γ`, and `γ ≤ 1`. -/
theorem inSimplex_freqDiscreteSIRStep {N β' γ : ℝ} {x : SIRState} (hx : x.InSimplex N)
    (hN : 0 < N) (hβ0 : 0 ≤ β') (hβ1 : β' ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    (freqDiscreteSIRStep β' γ N x).InSimplex N := by
  rw [freqDiscreteSIRStep_eq_densityDiscreteSIRStep]
  refine inSimplex_densityDiscreteSIRStep hx (div_nonneg hβ0 hN.le) ?_ hγ0 hγ1
  rwa [div_mul_cancel₀ _ hN.ne']

/-- Conditional forward invariance of `SIRState.InSimplex N` along the full discrete
frequency-dependent SIR trajectory when `0 < N`, `0 ≤ β' ≤ 1`, and `0 ≤ γ ≤ 1`. -/
theorem inSimplex_freqDiscreteSIR {N β' γ : ℝ} {x₀ : SIRState} (hx₀ : x₀.InSimplex N)
    (hN : 0 < N) (hβ0 : 0 ≤ β') (hβ1 : β' ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (n : ℕ) :
    (freqDiscreteSIR β' γ N x₀ n).InSimplex N := by
  rw [freqDiscreteSIR_eq_densityDiscreteSIR]
  refine inSimplex_densityDiscreteSIR hx₀ (div_nonneg hβ0 hN.le) ?_ hγ0 hγ1 n
  rwa [div_mul_cancel₀ _ hN.ne']

/-- Whenever `0 < x.S`, `0 < N`, and `1 < β' * x.I / N`, one step of `freqDiscreteSIRStep`
produces a strictly negative susceptible count `(freqDiscreteSIRStep β' γ N x).S < 0`. -/
theorem freqDiscreteSIRStep_S_neg_of_large_beta (β' γ N : ℝ) {x : SIRState}
    (hxS : 0 < x.S) (hN : 0 < N) (hbig : 1 < β' * x.I / N) :
    (freqDiscreteSIRStep β' γ N x).S < 0 := by
  rw [freqDiscreteSIRStep_eq_densityDiscreteSIRStep]
  refine densityDiscreteSIRStep_S_neg_of_large_beta (β' / N) γ hxS ?_
  have hlt : N < β' * x.I := (one_lt_div hN).mp hbig
  rw [div_mul_eq_mul_div]
  exact (one_lt_div hN).mpr hlt

end FrequencyDependent

/-! ## Disease-Free Equilibria and Section 9 Measles Benchmark -/

section EquilibriaAndMeasles

/-- Equilibrium predicate for the continuous density-dependent SIR vector field:
`densitySIRField βbar γ (toEuclid x) = 0`. -/
def IsDensityEquilibrium (βbar γ : ℝ) (x : SIRState) : Prop :=
  densitySIRField βbar γ (toEuclid x) = 0

/-- Defining characterization of `Epidemiology.SIR.IsDensityEquilibrium`. -/
theorem isDensityEquilibrium_def (βbar γ : ℝ) (x : SIRState) :
    IsDensityEquilibrium βbar γ x ↔ densitySIRField βbar γ (toEuclid x) = 0 := Iff.rfl

/-- For `γ ≠ 0`, a state `x` is an equilibrium of the density-dependent SIR vector field if and
only if it is disease-free (`x.I = 0`). -/
theorem isDensityEquilibrium_iff (βbar : ℝ) {γ : ℝ} (hγ : γ ≠ 0) (x : SIRState) :
    IsDensityEquilibrium βbar γ x ↔ x.I = 0 := by
  rw [isDensityEquilibrium_def]
  constructor
  · intro h
    have h2 : densitySIRField βbar γ (toEuclid x) 2 = 0 := by rw [h]; rfl
    rw [densitySIRField_apply_two, toEuclid_apply_one] at h2
    exact (mul_eq_zero.mp h2).resolve_left hγ
  · intro hxI
    ext i
    fin_cases i <;> simp [hxI]

/-- Equilibrium predicate for the continuous frequency-dependent SIR vector field:
`freqSIRField β' γ N (toEuclid x) = 0`. -/
def IsFreqEquilibrium (β' γ N : ℝ) (x : SIRState) : Prop :=
  freqSIRField β' γ N (toEuclid x) = 0

/-- Defining characterization of `Epidemiology.SIR.IsFreqEquilibrium`. -/
theorem isFreqEquilibrium_def (β' γ N : ℝ) (x : SIRState) :
    IsFreqEquilibrium β' γ N x ↔ freqSIRField β' γ N (toEuclid x) = 0 := Iff.rfl

/-- For `γ ≠ 0`, a state `x` is an equilibrium of the frequency-dependent SIR vector field if and
only if it is disease-free (`x.I = 0`). -/
theorem isFreqEquilibrium_iff (β' : ℝ) {γ : ℝ} (N : ℝ) (hγ : γ ≠ 0) (x : SIRState) :
    IsFreqEquilibrium β' γ N x ↔ x.I = 0 := by
  rw [isFreqEquilibrium_def, freqSIRField_eq_densitySIRField]
  exact isDensityEquilibrium_iff (β' / N) hγ x

/-- For `a < b` and `γ ≠ 0`, a constant trajectory `(x.S, x.I, x.R)` satisfies the continuous
density-dependent SIR ODEs on `[a, b]` if and only if `x` is disease-free (`x.I = 0`). -/
theorem isDensityContinuousSIR_const_iff (βbar : ℝ) {γ a b : ℝ} (hγ : γ ≠ 0) (hab : a < b)
    (x : SIRState) :
    IsDensityContinuousSIR βbar γ a b (fun _ ↦ x.S) (fun _ ↦ x.I) (fun _ ↦ x.R) ↔
      x.I = 0 := by
  rw [isDensityContinuousSIR_iff]
  constructor
  · rintro ⟨_, _, _, hderiv⟩
    obtain ⟨_, _, hdR⟩ := hderiv ((a + b) / 2) ⟨by linarith, by linarith⟩
    have h0 : (0 : ℝ) = γ * x.I := (hasDerivAt_const ((a + b) / 2) x.R).unique hdR
    exact (mul_eq_zero.mp h0.symm).resolve_left hγ
  · intro hxI
    refine ⟨continuousOn_const, continuousOn_const, continuousOn_const, fun t _ ↦ ⟨?_, ?_, ?_⟩⟩
    · convert hasDerivAt_const t x.S using 1
      simp [hxI]
    · convert hasDerivAt_const t x.I using 1
      simp [hxI]
    · convert hasDerivAt_const t x.R using 1
      simp [hxI]

/-- For `a < b` and `γ ≠ 0`, a constant trajectory `(x.S, x.I, x.R)` satisfies the continuous
frequency-dependent SIR ODEs on `[a, b]` if and only if `x` is disease-free (`x.I = 0`). -/
theorem isFreqContinuousSIR_const_iff (β' : ℝ) {γ N a b : ℝ} (hγ : γ ≠ 0) (hab : a < b)
    (x : SIRState) :
    IsFreqContinuousSIR β' γ N a b (fun _ ↦ x.S) (fun _ ↦ x.I) (fun _ ↦ x.R) ↔
      x.I = 0 := by
  rw [isFreqContinuousSIR_iff]
  constructor
  · rintro ⟨_, _, _, hderiv⟩
    obtain ⟨_, _, hdR⟩ := hderiv ((a + b) / 2) ⟨by linarith, by linarith⟩
    have h0 : (0 : ℝ) = γ * x.I := (hasDerivAt_const ((a + b) / 2) x.R).unique hdR
    exact (mul_eq_zero.mp h0.symm).resolve_left hγ
  · intro hxI
    refine ⟨continuousOn_const, continuousOn_const, continuousOn_const, fun t _ ↦ ⟨?_, ?_, ?_⟩⟩
    · convert hasDerivAt_const t x.S using 1
      simp [hxI]
    · convert hasDerivAt_const t x.I using 1
      simp [hxI]
    · convert hasDerivAt_const t x.R using 1
      simp [hxI]

/-- For `γ ≠ 0`, a state `x` is a fixed point of the basic discrete density-dependent SIR map if
and only if it is disease-free (`x.I = 0`). -/
theorem densityDiscreteSIRStep_eq_self_iff (βbar : ℝ) {γ : ℝ} (hγ : γ ≠ 0) (x : SIRState) :
    densityDiscreteSIRStep βbar γ x = x ↔ x.I = 0 := by
  constructor
  · intro h
    have hR : (densityDiscreteSIRStep βbar γ x).R = x.R := congrArg SIRState.R h
    rw [densityDiscreteSIRStep_R] at hR
    have hmul : γ * x.I = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hγ
  · intro hxI
    ext <;> simp [hxI]

/-- For `γ ≠ 0`, a state `x` is a fixed point of the basic discrete frequency-dependent SIR map if
and only if it is disease-free (`x.I = 0`). -/
theorem freqDiscreteSIRStep_eq_self_iff (β' : ℝ) {γ : ℝ} (N : ℝ) (hγ : γ ≠ 0) (x : SIRState) :
    freqDiscreteSIRStep β' γ N x = x ↔ x.I = 0 := by
  rw [freqDiscreteSIRStep_eq_densityDiscreteSIRStep]
  exact densityDiscreteSIRStep_eq_self_iff (β' / N) hγ x

/-- Initial state `(4999, 1, 0)` of the Section 9 measles simulation benchmark (`N = 5000`). -/
def measlesInitState : SIRState :=
  ⟨4999, 1, 0⟩

/-- Defining equality for `Epidemiology.SIR.measlesInitState`. -/
theorem measlesInitState_def : measlesInitState = ⟨4999, 1, 0⟩ := rfl

/-- Initial susceptible count of `Epidemiology.SIR.measlesInitState`. -/
@[simp, grind =]
theorem measlesInitState_S : measlesInitState.S = 4999 := rfl

/-- Initial infectious count of `Epidemiology.SIR.measlesInitState`. -/
@[simp, grind =]
theorem measlesInitState_I : measlesInitState.I = 1 := rfl

/-- Initial recovered count of `Epidemiology.SIR.measlesInitState`. -/
@[simp, grind =]
theorem measlesInitState_R : measlesInitState.R = 0 := rfl

/-- `Epidemiology.SIR.measlesInitState` lies in the population simplex of size `5000`. -/
theorem measlesInitState_inSimplex : measlesInitState.InSimplex 5000 := by
  rw [SIRState.inSimplex_iff, SIRState.isNonneg_iff, SIRState.totalPop_def]
  norm_num

/-- **Global existence, uniqueness, and simplex invariance for the Section 9 continuous measles
benchmark** (`β' = 1.5`, `γ = 0.12`, `N = 5000`, `t ∈ [0, 50]`, starting at `measlesInitState`). -/
theorem existsUnique_measles_continuousSIR :
    ∃ S I R : ℝ → ℝ,
      ContinuousOn S (Icc 0 50) ∧ ContinuousOn I (Icc 0 50) ∧ ContinuousOn R (Icc 0 50) ∧
      S 0 = 4999 ∧ I 0 = 1 ∧ R 0 = 0 ∧
      (∀ t ∈ Icc 0 50, (⟨S t, I t, R t⟩ : SIRState).InSimplex 5000) ∧
      IsFreqContinuousSIR 1.5 0.12 5000 0 50 S I R ∧
      ∀ S' I' R' : ℝ → ℝ,
        S' 0 = 4999 → I' 0 = 1 → R' 0 = 0 →
        (∀ t ∈ Ioo 0 50, (⟨S' t, I' t, R' t⟩ : SIRState).IsNonneg) →
        IsFreqContinuousSIR 1.5 0.12 5000 0 50 S' I' R' →
        EqOn S' S (Icc 0 50) ∧ EqOn I' I (Icc 0 50) ∧ EqOn R' R (Icc 0 50) :=
  existsUnique_freqContinuousSIR_on_Icc (by norm_num : (0 : ℝ) < 5000)
    (by norm_num : (0 : ℝ) ≤ 1.5) (by norm_num : (0 : ℝ) ≤ 0.12)
    (by norm_num : (0 : ℝ) ≤ 50) measlesInitState_inSimplex

/-- The first unit discrete step of the Section 9 measles parameters (`β' = 1.5`, `γ = 0.12`,
`N = 5000`) starting from `measlesInitState` remains in `SIRState.InSimplex 5000`. -/
theorem measles_discrete_step_one_inSimplex :
    (freqDiscreteSIR 1.5 0.12 5000 measlesInitState 1).InSimplex 5000 := by
  rw [freqDiscreteSIR_succ, freqDiscreteSIR_zero]
  exact inSimplex_freqDiscreteSIRStep_of_le measlesInitState_inSimplex
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Concrete numerical contrast for the basic discrete frequency-dependent SIR step: when `β' = 2`,
`N = 500`, `S₀ = 100`, `I₀ = 400`, `R₀ = 0`, one unit step produces `S₁ = -60 < 0` and exits the
population simplex `SIRState.InSimplex 500`. -/
theorem freqDiscreteSIRStep_neg_witness (γ : ℝ) :
    let x₀ : SIRState := ⟨100, 400, 0⟩
    x₀.InSimplex 500 ∧ (freqDiscreteSIRStep 2 γ 500 x₀).S = -60 ∧
      (freqDiscreteSIRStep 2 γ 500 x₀).S < 0 ∧
      ¬ (freqDiscreteSIRStep 2 γ 500 x₀).InSimplex 500 := by
  intro x₀
  refine ⟨⟨⟨by norm_num, by norm_num, by norm_num⟩,
      by dsimp [x₀]; norm_num⟩, ?_, ?_, ?_⟩
  · simp only [x₀, freqDiscreteSIRStep_S]
    norm_num
  · simp only [x₀, freqDiscreteSIRStep_S]
    norm_num
  · intro h
    have hs := h.S_nonneg
    simp only [x₀, freqDiscreteSIRStep_S] at hs
    linarith

end EquilibriaAndMeasles

end Papers.arxiv_2609_21904
