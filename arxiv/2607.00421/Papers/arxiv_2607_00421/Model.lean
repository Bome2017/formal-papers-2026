module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Sanchez, "When Self-Protection
   Backfires: Adaptive Contact Behavior Expands the Endemic Basin in an Addiction Model with
   Nonlinear Relapse", arXiv:2607.00421v1, https://arxiv.org/abs/2607.00421v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Algebra.Order.Field

/-!
# Epi-Economic SAR Addiction Model: Compartments, Mixing Kernel, and Calibration

This module formalizes Section 2 ("The Extended Model") and the mixing-factor collapse and
calibration results of Section 4 of Fabio Sanchez, *"When Self-Protection Backfires: Adaptive
Contact Behavior Expands the Endemic Basin in an Addiction Model with Nonlinear Relapse"*
(`arXiv:2607.00421v1`):

1. **Parameter spaces and state simplex**: `EpidemiologicalParams`, `BehavioralParams`, their
   admissibility predicates `EpidemiologicalParams.IsAdmissible` and
   `BehavioralParams.IsAdmissible`, the population simplex `simplex3` in
   `EuclideanSpace ℝ (Fin 3)`, and the addiction-free equilibrium `afeState = (1, 0, 0)`.
2. **Classical SAR dynamics and epidemiological thresholds**: the deterrence-reducing function
   `reducingFn`, reproduction thresholds `basicReprodNum` ($\mathcal{R}_0$), `relapseReprodNum`
   ($\mathcal{R}_\phi$), and `turnoverReprodNum` ($\mathcal{R}_\mu$), and the classical SAR ODE
   vector field `classicalVectorField` with simplex conservation and equilibrium at `afeState`.
3. **Conditional proportional mixing and calibration**: `meanContact`, `mixingRate`,
   `bioTransmissibility`, `forceOfAddiction`, and `mixingFactor` ($M = C^s / \bar{C}$).
4. **Calibration limit and mixing-factor collapse**: `tendsto_forceOfAddiction_div_a_afe`,
   `forceOfAddiction_eq_classical_mul_mixingFactor`, `tendsto_mixingFactor_afe`,
   `staticMixingFactor_eq`, `one_le_staticMixingFactor`, and `deriv_mixingFactor_pos`.

## Main declarations

- `Papers.arxiv_2607_00421.EpidemiologicalParams`,
  `Papers.arxiv_2607_00421.EpidemiologicalParams.IsAdmissible`
- `Papers.arxiv_2607_00421.BehavioralParams`,
  `Papers.arxiv_2607_00421.BehavioralParams.IsAdmissible`
- `Papers.arxiv_2607_00421.simplex3`, `Papers.arxiv_2607_00421.afeState`
- `Papers.arxiv_2607_00421.reducingFn`, `Papers.arxiv_2607_00421.basicReprodNum`,
  `Papers.arxiv_2607_00421.relapseReprodNum`, `Papers.arxiv_2607_00421.turnoverReprodNum`
- `Papers.arxiv_2607_00421.classicalVectorField`,
  `Papers.arxiv_2607_00421.classicalVectorField_coord_sum`,
  `Papers.arxiv_2607_00421.classicalVectorField_afe`
- `Papers.arxiv_2607_00421.meanContact`, `Papers.arxiv_2607_00421.mixingRate`,
  `Papers.arxiv_2607_00421.bioTransmissibility`, `Papers.arxiv_2607_00421.forceOfAddiction`,
  `Papers.arxiv_2607_00421.mixingFactor`
- `Papers.arxiv_2607_00421.tendsto_forceOfAddiction_div_a_afe`
- `Papers.arxiv_2607_00421.forceOfAddiction_eq_classical_mul_mixingFactor`,
  `Papers.arxiv_2607_00421.tendsto_mixingFactor_afe`,
  `Papers.arxiv_2607_00421.staticMixingFactor_eq`,
  `Papers.arxiv_2607_00421.one_le_staticMixingFactor`,
  `Papers.arxiv_2607_00421.deriv_mixingFactor_pos`

## Source correspondence

- `adaptive_sar_model.tex`:
  - Section `\label{subsec:classic}`, Eq. `\label{eq:sar_classic}`,
    `\label{eq:thresholds}`: `simplex3`, `reducingFn`, `basicReprodNum`, `relapseReprodNum`,
    `turnoverReprodNum`, `classicalVectorField`.
  - Section `\label{subsec:contact}`, Eq. `\label{eq:mixing}`, `\label{eq:static_contacts}`:
    `meanContact`, `mixingRate`,
    `bioTransmissibility`, `forceOfAddiction`, `staticSusceptibleContact`,
    `staticAddictedContact`, `staticReformedContact`.
  - Lemma `\label{lem:calib}`: `tendsto_forceOfAddiction_div_a_afe`.
  - Lemma `\label{lem:Mfactor}`, Eq. `\label{eq:Mcollapse}`, Eq. `\label{eq:Mstatic}`:
    `mixingFactor`, `forceOfAddiction_eq_classical_mul_mixingFactor`, `mixingFactor_afe`,
    `tendsto_mixingFactor_afe`, `staticMixingFactor_eq`, `one_le_staticMixingFactor`,
    `one_lt_staticMixingFactor`, `hasDerivAt_mixingFactor`, `deriv_mixingFactor_pos`.

## Formalization Notes

None for the results in this module.
-/

@[expose] public section

open Filter Set Topology

noncomputable section

namespace Papers.arxiv_2607_00421

/-! ### Epidemiological and behavioral parameter spaces -/

/-- Epidemiological parameters of the Susceptible-Addicted-Reformed (SAR) model: social influence
rate `β`, transmission scale `κ`, recovery rate `γ`, nonlinear relapse rate `φ`, demographic
turnover rate `μ`, and reformed deterrence willingness factor `ν`. -/
@[ext]
structure EpidemiologicalParams where
  /-- Social influence scaling rate `β > 0`. -/
  β : ℝ
  /-- Baseline transmission coefficient `κ ∈ (0, 1]`. -/
  κ : ℝ
  /-- Recovery rate `γ > 0` from addicted to reformed. -/
  γ : ℝ
  /-- Nonlinear relapse rate `φ > 0` from reformed to addicted. -/
  φ : ℝ
  /-- Demographic birth/death turnover rate `μ > 0`. -/
  μ : ℝ
  /-- Reformed deterrence willingness factor `ν ∈ [0, 1]`. -/
  ν : ℝ

/-- Standing domain admissibility for `EpidemiologicalParams`: strictly positive rates
`β, γ, φ, μ > 0`, `κ ∈ (0, 1]`, and `ν ∈ [0, 1]`. -/
def EpidemiologicalParams.IsAdmissible (p : EpidemiologicalParams) : Prop :=
  0 < p.β ∧ 0 < p.κ ∧ p.κ ≤ 1 ∧ 0 < p.γ ∧ 0 < p.φ ∧ 0 < p.μ ∧ 0 ≤ p.ν ∧ p.ν ≤ 1

/-- Definitional expansion of `EpidemiologicalParams.IsAdmissible`. -/
lemma epidemiologicalParams_isAdmissible_def (p : EpidemiologicalParams) :
    p.IsAdmissible =
      (0 < p.β ∧ 0 < p.κ ∧ p.κ ≤ 1 ∧ 0 < p.γ ∧ 0 < p.φ ∧ 0 < p.μ ∧ 0 ≤ p.ν ∧ p.ν ≤ 1) :=
  rfl

/-- Characterization of `EpidemiologicalParams.IsAdmissible`. -/
@[simp, grind =]
lemma epidemiologicalParams_isAdmissible_iff {p : EpidemiologicalParams} :
    p.IsAdmissible ↔
      0 < p.β ∧ 0 < p.κ ∧ p.κ ≤ 1 ∧ 0 < p.γ ∧ 0 < p.φ ∧ 0 < p.μ ∧ 0 ≤ p.ν ∧ p.ν ≤ 1 :=
  Iff.rfl

lemma EpidemiologicalParams.IsAdmissible.beta_pos {p : EpidemiologicalParams}
    (hp : p.IsAdmissible) : 0 < p.β := hp.1
lemma EpidemiologicalParams.IsAdmissible.kappa_pos {p : EpidemiologicalParams}
    (hp : p.IsAdmissible) : 0 < p.κ := hp.2.1
lemma EpidemiologicalParams.IsAdmissible.kappa_le_one {p : EpidemiologicalParams}
    (hp : p.IsAdmissible) : p.κ ≤ 1 := hp.2.2.1
lemma EpidemiologicalParams.IsAdmissible.gamma_pos {p : EpidemiologicalParams}
    (hp : p.IsAdmissible) : 0 < p.γ := hp.2.2.2.1
lemma EpidemiologicalParams.IsAdmissible.phi_pos {p : EpidemiologicalParams}
    (hp : p.IsAdmissible) : 0 < p.φ := hp.2.2.2.2.1
lemma EpidemiologicalParams.IsAdmissible.mu_pos {p : EpidemiologicalParams}
    (hp : p.IsAdmissible) : 0 < p.μ := hp.2.2.2.2.2.1
lemma EpidemiologicalParams.IsAdmissible.nu_nonneg {p : EpidemiologicalParams}
    (hp : p.IsAdmissible) : 0 ≤ p.ν := hp.2.2.2.2.2.2.1
lemma EpidemiologicalParams.IsAdmissible.nu_le_one {p : EpidemiologicalParams}
    (hp : p.IsAdmissible) : p.ν ≤ 1 := hp.2.2.2.2.2.2.2

/-- Behavioral economic parameters of the adaptive contact model: static contact scale parameters
`bs, ba, br`, utility curvature `γu ∈ (0, 1]`, per-period discount factor `δ ∈ (0, 1)`, and
discrete planning horizon `τ : ℕ`. -/
@[ext]
structure BehavioralParams where
  /-- Susceptible contact utility scale `b^s`. -/
  bs : ℝ
  /-- Addicted contact utility scale `b^a`. -/
  ba : ℝ
  /-- Reformed contact utility scale `b^r`. -/
  br : ℝ
  /-- Flow utility curvature exponent `γ_u ∈ (0, 1]`. -/
  γu : ℝ
  /-- Per-period discount factor `δ ∈ (0, 1)`. -/
  δ : ℝ
  /-- Finite planning horizon `τ` (in periods). -/
  τ : ℕ

/-- Standing domain admissibility for `BehavioralParams`: `0 < b^a ≤ b^s = b^r`, `γ_u ∈ (0, 1]`,
and `δ ∈ (0, 1)`. -/
def BehavioralParams.IsAdmissible (q : BehavioralParams) : Prop :=
  0 < q.ba ∧ q.ba ≤ q.bs ∧ q.br = q.bs ∧ 0 < q.γu ∧ q.γu ≤ 1 ∧ 0 < q.δ ∧ q.δ < 1

/-- Definitional expansion of `BehavioralParams.IsAdmissible`. -/
lemma behavioralParams_isAdmissible_def (q : BehavioralParams) :
    q.IsAdmissible =
      (0 < q.ba ∧ q.ba ≤ q.bs ∧ q.br = q.bs ∧ 0 < q.γu ∧ q.γu ≤ 1 ∧ 0 < q.δ ∧ q.δ < 1) :=
  rfl

/-- Characterization of `BehavioralParams.IsAdmissible`. -/
@[simp, grind =]
lemma behavioralParams_isAdmissible_iff {q : BehavioralParams} :
    q.IsAdmissible ↔
      0 < q.ba ∧ q.ba ≤ q.bs ∧ q.br = q.bs ∧ 0 < q.γu ∧ q.γu ≤ 1 ∧ 0 < q.δ ∧ q.δ < 1 :=
  Iff.rfl

lemma BehavioralParams.IsAdmissible.ba_pos {q : BehavioralParams}
    (hq : q.IsAdmissible) : 0 < q.ba := hq.1
lemma BehavioralParams.IsAdmissible.ba_le_bs {q : BehavioralParams}
    (hq : q.IsAdmissible) : q.ba ≤ q.bs := hq.2.1
lemma BehavioralParams.IsAdmissible.br_eq_bs {q : BehavioralParams}
    (hq : q.IsAdmissible) : q.br = q.bs := hq.2.2.1
lemma BehavioralParams.IsAdmissible.gammau_pos {q : BehavioralParams}
    (hq : q.IsAdmissible) : 0 < q.γu := hq.2.2.2.1
lemma BehavioralParams.IsAdmissible.gammau_le_one {q : BehavioralParams}
    (hq : q.IsAdmissible) : q.γu ≤ 1 := hq.2.2.2.2.1
lemma BehavioralParams.IsAdmissible.delta_pos {q : BehavioralParams}
    (hq : q.IsAdmissible) : 0 < q.δ := hq.2.2.2.2.2.1
lemma BehavioralParams.IsAdmissible.delta_lt_one {q : BehavioralParams}
    (hq : q.IsAdmissible) : q.δ < 1 := hq.2.2.2.2.2.2
lemma BehavioralParams.IsAdmissible.bs_pos {q : BehavioralParams}
    (hq : q.IsAdmissible) : 0 < q.bs := hq.ba_pos.trans_le hq.ba_le_bs

/-- Activity ratio `ρ = b^a / b^s` measuring addicted social activity relative to susceptibles. -/
def activityRatio (q : BehavioralParams) : ℝ := q.ba / q.bs

/-- Definitional expansion of `activityRatio`. -/
lemma activityRatio_def (q : BehavioralParams) : activityRatio q = q.ba / q.bs := rfl

lemma activityRatio_pos {q : BehavioralParams} (hq : q.IsAdmissible) :
    0 < activityRatio q :=
  div_pos hq.ba_pos hq.bs_pos

lemma activityRatio_le_one {q : BehavioralParams} (hq : q.IsAdmissible) :
    activityRatio q ≤ 1 :=
  (div_le_one hq.bs_pos).mpr hq.ba_le_bs

lemma activityRatio_lt_one_iff {q : BehavioralParams} (hq : q.IsAdmissible) :
    activityRatio q < 1 ↔ q.ba < q.bs :=
  div_lt_one hq.bs_pos

/-! ### State simplex and classical SAR dynamics -/

/-- The epidemiological state simplex `Δ = {(s, a, s̃) : s, a, s̃ ≥ 0, s + a + s̃ = 1}` in
`EuclideanSpace ℝ (Fin 3)`, where index `0` is susceptible `s`, index `1` is addicted `a`, and
index `2` is reformed `s̃`. -/
def simplex3 : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ x 0 + x 1 + x 2 = 1}

/-- Definitional expansion of `simplex3`. -/
lemma simplex3_def :
    simplex3 =
      {x : EuclideanSpace ℝ (Fin 3) | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ x 0 + x 1 + x 2 = 1} :=
  rfl

/-- Membership characterization for `simplex3`. -/
@[simp, grind =]
lemma mem_simplex3_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ simplex3 ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ x 0 + x 1 + x 2 = 1 :=
  Iff.rfl

/-- The addiction-free equilibrium `(s, a, s̃) = (1, 0, 0)`. -/
def afeState : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 0]

/-- Definitional expansion of `afeState`. -/
lemma afeState_def : afeState = !₂[1, 0, 0] := rfl

@[simp, grind =]
lemma afeState_zero : afeState 0 = 1 := rfl

@[simp, grind =]
lemma afeState_one : afeState 1 = 0 := rfl

@[simp, grind =]
lemma afeState_two : afeState 2 = 0 := rfl

/-- The addiction-free equilibrium belongs to `simplex3`. -/
lemma afeState_mem_simplex3 : afeState ∈ simplex3 := by
  simp [simplex3]

/-- Deterrence-reducing function `g(s̃) = κ / (1 + ν s̃)` capturing the protective influence of
reformed individuals. -/
def reducingFn (p : EpidemiologicalParams) (st : ℝ) : ℝ :=
  p.κ / (1 + p.ν * st)

/-- Definitional expansion of `reducingFn`. -/
lemma reducingFn_def (p : EpidemiologicalParams) (st : ℝ) :
    reducingFn p st = p.κ / (1 + p.ν * st) :=
  rfl

@[simp, grind =]
lemma reducingFn_zero (p : EpidemiologicalParams) : reducingFn p 0 = p.κ := by
  simp [reducingFn]

lemma reducingFn_pos {p : EpidemiologicalParams} (hp : p.IsAdmissible) {st : ℝ}
    (hst : 0 ≤ st) : 0 < reducingFn p st := by
  rw [reducingFn]
  have hmul : 0 ≤ p.ν * st := mul_nonneg hp.nu_nonneg hst
  exact div_pos hp.kappa_pos (by linarith)

lemma reducingFn_le_kappa {p : EpidemiologicalParams} (hp : p.IsAdmissible) {st : ℝ}
    (hst : 0 ≤ st) : reducingFn p st ≤ p.κ := by
  rw [reducingFn]
  have hmul : 0 ≤ p.ν * st := mul_nonneg hp.nu_nonneg hst
  exact div_le_self hp.kappa_pos.le (by linarith)

/-- Basic reproduction number `R₀ = β κ / (μ + γ)`. -/
def basicReprodNum (p : EpidemiologicalParams) : ℝ :=
  p.β * p.κ / (p.μ + p.γ)

/-- Definitional expansion of `basicReprodNum`. -/
lemma basicReprodNum_def (p : EpidemiologicalParams) :
    basicReprodNum p = p.β * p.κ / (p.μ + p.γ) :=
  rfl

/-- Relapse-driven secondary reproduction number `R_φ = φ / (μ + γ)`. -/
def relapseReprodNum (p : EpidemiologicalParams) : ℝ :=
  p.φ / (p.μ + p.γ)

/-- Definitional expansion of `relapseReprodNum`. -/
lemma relapseReprodNum_def (p : EpidemiologicalParams) :
    relapseReprodNum p = p.φ / (p.μ + p.γ) :=
  rfl

/-- Demographic dilution ratio `R_μ = μ / (μ + γ)`. -/
def turnoverReprodNum (p : EpidemiologicalParams) : ℝ :=
  p.μ / (p.μ + p.γ)

/-- Definitional expansion of `turnoverReprodNum`. -/
lemma turnoverReprodNum_def (p : EpidemiologicalParams) :
    turnoverReprodNum p = p.μ / (p.μ + p.γ) :=
  rfl

lemma basicReprodNum_pos {p : EpidemiologicalParams} (hp : p.IsAdmissible) :
    0 < basicReprodNum p :=
  div_pos (mul_pos hp.beta_pos hp.kappa_pos) (add_pos hp.mu_pos hp.gamma_pos)

/-- Vector field of the classical SAR ODE system on `EuclideanSpace ℝ (Fin 3)`. -/
def classicalVectorField (p : EpidemiologicalParams) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[
    p.μ - p.β * reducingFn p (x 2) * x 0 * x 1 - p.μ * x 0,
    p.β * reducingFn p (x 2) * x 0 * x 1 + p.φ * x 2 * x 1 - (p.μ + p.γ) * x 1,
    p.γ * x 1 - p.φ * x 2 * x 1 - p.μ * x 2
  ]

/-- Definitional expansion of `classicalVectorField`. -/
lemma classicalVectorField_def (p : EpidemiologicalParams) (x : EuclideanSpace ℝ (Fin 3)) :
    classicalVectorField p x =
      !₂[
        p.μ - p.β * reducingFn p (x 2) * x 0 * x 1 - p.μ * x 0,
        p.β * reducingFn p (x 2) * x 0 * x 1 + p.φ * x 2 * x 1 - (p.μ + p.γ) * x 1,
        p.γ * x 1 - p.φ * x 2 * x 1 - p.μ * x 2
      ] :=
  rfl

@[simp, grind =]
lemma classicalVectorField_zero (p : EpidemiologicalParams) (x : EuclideanSpace ℝ (Fin 3)) :
    classicalVectorField p x 0 = p.μ - p.β * reducingFn p (x 2) * x 0 * x 1 - p.μ * x 0 :=
  rfl

@[simp, grind =]
lemma classicalVectorField_one (p : EpidemiologicalParams) (x : EuclideanSpace ℝ (Fin 3)) :
    classicalVectorField p x 1 =
      p.β * reducingFn p (x 2) * x 0 * x 1 + p.φ * x 2 * x 1 - (p.μ + p.γ) * x 1 :=
  rfl

@[simp, grind =]
lemma classicalVectorField_two (p : EpidemiologicalParams) (x : EuclideanSpace ℝ (Fin 3)) :
    classicalVectorField p x 2 = p.γ * x 1 - p.φ * x 2 * x 1 - p.μ * x 2 :=
  rfl

/-- Total compartment mass balance for the classical SAR vector field: the coordinate sum equals
`μ * (1 - (s + a + s̃))`, vanishing identically on `simplex3`. -/
lemma classicalVectorField_coord_sum (p : EpidemiologicalParams)
    (x : EuclideanSpace ℝ (Fin 3)) :
    classicalVectorField p x 0 + classicalVectorField p x 1 + classicalVectorField p x 2 =
      p.μ * (1 - (x 0 + x 1 + x 2)) := by
  simp only [classicalVectorField_zero, classicalVectorField_one, classicalVectorField_two]
  ring

/-- The addiction-free equilibrium `afeState = (1, 0, 0)` is a stationary point of the classical
SAR ODE system. -/
lemma classicalVectorField_afe (p : EpidemiologicalParams) :
    classicalVectorField p afeState = 0 := by
  ext i
  fin_cases i <;> simp [classicalVectorField]

/-! ### Conditional proportional mixing, force of addiction, and calibration -/

/-- Static contact optimum `C^{s*} = b^s / 2` for susceptible individuals. -/
def staticSusceptibleContact (q : BehavioralParams) : ℝ := q.bs / 2

/-- Static contact optimum `C^{a*} = b^a / 2` for addicted individuals. -/
def staticAddictedContact (q : BehavioralParams) : ℝ := q.ba / 2

/-- Static contact optimum `C^{r*} = b^r / 2` for reformed individuals. -/
def staticReformedContact (q : BehavioralParams) : ℝ := q.br / 2

lemma staticSusceptibleContact_def (q : BehavioralParams) :
    staticSusceptibleContact q = q.bs / 2 := rfl

lemma staticAddictedContact_def (q : BehavioralParams) :
    staticAddictedContact q = q.ba / 2 := rfl

lemma staticReformedContact_def (q : BehavioralParams) :
    staticReformedContact q = q.br / 2 := rfl

lemma staticSusceptibleContact_pos {q : BehavioralParams} (hq : q.IsAdmissible) :
    0 < staticSusceptibleContact q :=
  half_pos (hq.1.trans_le hq.2.1)

lemma staticAddictedContact_pos {q : BehavioralParams} (hq : q.IsAdmissible) :
    0 < staticAddictedContact q :=
  half_pos hq.1

lemma staticReformedContact_eq {q : BehavioralParams} (hq : q.IsAdmissible) :
    staticReformedContact q = staticSusceptibleContact q := by
  rw [staticReformedContact_def, staticSusceptibleContact_def, hq.2.2.1]

/-- Population-mean contact level `C̄ = s C^s + a C^a + s̃ C^r`. -/
def meanContact (q : BehavioralParams) (s a st Cs : ℝ) : ℝ :=
  s * Cs + a * staticAddictedContact q + st * staticReformedContact q

/-- Definitional expansion of `meanContact`. -/
lemma meanContact_def (q : BehavioralParams) (s a st Cs : ℝ) :
    meanContact q s a st Cs =
      s * Cs + a * staticAddictedContact q + st * staticReformedContact q :=
  rfl

lemma meanContact_pos {q : BehavioralParams} (hq : q.IsAdmissible) {s a st Cs : ℝ}
    (hs : 0 ≤ s) (ha : 0 ≤ a) (hst : 0 ≤ st) (hsum : s + a + st = 1) (hCs : 0 ≤ Cs)
    (hpos : 0 < a ∨ 0 < st ∨ 0 < Cs) :
    0 < meanContact q s a st Cs := by
  rw [meanContact_def]
  have hCa : 0 < staticAddictedContact q := staticAddictedContact_pos hq
  have hCr : 0 < staticReformedContact q := by
    rw [staticReformedContact_eq hq]
    exact staticSusceptibleContact_pos hq
  have h1 : 0 ≤ s * Cs := mul_nonneg hs hCs
  have h2 : 0 ≤ a * staticAddictedContact q := mul_nonneg ha hCa.le
  have h3 : 0 ≤ st * staticReformedContact q := mul_nonneg hst hCr.le
  rcases hpos with ha0 | hst0 | hCs0
  · have h2' : 0 < a * staticAddictedContact q := mul_pos ha0 hCa
    linarith
  · have h3' : 0 < st * staticReformedContact q := mul_pos hst0 hCr
    linarith
  · by_cases ha0 : 0 < a
    · have h2' : 0 < a * staticAddictedContact q := mul_pos ha0 hCa
      linarith
    · have ha_eq : a = 0 := le_antisymm (not_lt.mp ha0) ha
      by_cases hst0 : 0 < st
      · have h3' : 0 < st * staticReformedContact q := mul_pos hst0 hCr
        linarith
      · have hst_eq : st = 0 := le_antisymm (not_lt.mp hst0) hst
        have hs_eq : s = 1 := by linarith
        rw [hs_eq, ha_eq, hst_eq, one_mul, zero_mul, zero_mul, add_zero, add_zero]
        exact hCs0

/-- Conditional proportional mixing rate `C^{mn} = C^m C^n / C̄`. -/
def mixingRate (Cm Cn Cbar : ℝ) : ℝ :=
  Cm * Cn / Cbar

/-- Definitional expansion of `mixingRate`. -/
lemma mixingRate_def (Cm Cn Cbar : ℝ) : mixingRate Cm Cn Cbar = Cm * Cn / Cbar := rfl

/-- Calibrated biological per-contact transmissibility `β_bio = β / C^{a*} = 2 β / b^a`. -/
def bioTransmissibility (p : EpidemiologicalParams) (q : BehavioralParams) : ℝ :=
  p.β / staticAddictedContact q

/-- Definitional expansion of `bioTransmissibility`. -/
lemma bioTransmissibility_def (p : EpidemiologicalParams) (q : BehavioralParams) :
    bioTransmissibility p q = p.β / staticAddictedContact q :=
  rfl

lemma bioTransmissibility_eq_two_mul {p : EpidemiologicalParams} {q : BehavioralParams} :
    bioTransmissibility p q = 2 * p.β / q.ba := by
  rw [bioTransmissibility_def, staticAddictedContact_def, div_div_eq_mul_div, mul_comm]

/-- Endogenous force of addiction `λ(C^s; s, a, s̃) = β_bio g(s̃) a (C^s C^a / C̄)`. -/
def forceOfAddiction (p : EpidemiologicalParams) (q : BehavioralParams)
    (Cs s a st : ℝ) : ℝ :=
  bioTransmissibility p q * reducingFn p st * a *
    mixingRate Cs (staticAddictedContact q) (meanContact q s a st Cs)

/-- Definitional expansion of `forceOfAddiction`. -/
lemma forceOfAddiction_def (p : EpidemiologicalParams) (q : BehavioralParams)
    (Cs s a st : ℝ) :
    forceOfAddiction p q Cs s a st =
      bioTransmissibility p q * reducingFn p st * a *
        mixingRate Cs (staticAddictedContact q) (meanContact q s a st Cs) :=
  rfl

/-- Scalar behavioral mixing factor `M = C^s / (s C^s + a C^a + s̃ C^r) = C^s / C̄`. -/
def mixingFactor (q : BehavioralParams) (Cs s a st : ℝ) : ℝ :=
  Cs / meanContact q s a st Cs

/-- Definitional expansion of `mixingFactor`. -/
lemma mixingFactor_def (q : BehavioralParams) (Cs s a st : ℝ) :
    mixingFactor q Cs s a st = Cs / meanContact q s a st Cs :=
  rfl

/-- **Mixing-factor collapse**: under calibration `β_bio = β / C^{a*}`, the force of addiction
factors exactly as `λ(C^s; s, a, s̃) = β g(s̃) a · M(C^s; s, a, s̃)`. -/
theorem forceOfAddiction_eq_classical_mul_mixingFactor (p : EpidemiologicalParams)
    {q : BehavioralParams} (hq : q.IsAdmissible) (Cs s a st : ℝ) :
    forceOfAddiction p q Cs s a st =
      p.β * reducingFn p st * a * mixingFactor q Cs s a st := by
  have hCa : staticAddictedContact q ≠ 0 := (staticAddictedContact_pos hq).ne'
  rw [forceOfAddiction_def, bioTransmissibility_def, mixingRate_def, mixingFactor_def]
  field_simp [hCa]

/-- **Calibration limit at the addiction-free equilibrium**: under calibration `β_bio = β / C^{a*}`,
`lim_{a → 0⁺} λ(C^{s*}; 1, a, 0) / a = β κ`. -/
theorem tendsto_forceOfAddiction_div_a_afe (p : EpidemiologicalParams)
    {q : BehavioralParams} (hq : q.IsAdmissible) :
    Tendsto
      (fun a : ℝ ↦ forceOfAddiction p q (staticSusceptibleContact q) 1 a 0 / a)
      (𝓝[>] 0) (𝓝 (p.β * p.κ)) := by
  set c0 := staticSusceptibleContact q
  set ca := staticAddictedContact q
  have hc0_pos : 0 < c0 := staticSusceptibleContact_pos hq
  have hev : (fun a : ℝ ↦ forceOfAddiction p q c0 1 a 0 / a) =ᶠ[𝓝[>] 0]
      fun a : ℝ ↦ p.β * p.κ * (c0 / (c0 + a * ca)) := by
    filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
    have hmean : meanContact q 1 a 0 c0 = c0 + a * ca := by
      simp [meanContact_def, c0, ca]
    rw [forceOfAddiction_eq_classical_mul_mixingFactor p hq c0 1 a 0, mixingFactor_def, hmean,
      reducingFn_zero]
    have ha_ne : a ≠ 0 := ha.ne'
    field_simp [ha_ne]
  refine Tendsto.congr' hev.symm ?_
  have hden : Tendsto (fun a : ℝ ↦ c0 + a * ca) (𝓝 (0 : ℝ)) (𝓝 (c0 + 0 * ca)) :=
    tendsto_const_nhds.add (tendsto_id.mul_const ca)
  have hlim : Tendsto (fun a : ℝ ↦ p.β * p.κ * (c0 / (c0 + a * ca)))
      (𝓝 (0 : ℝ)) (𝓝 (p.β * p.κ * (c0 / (c0 + 0 * ca)))) :=
    Tendsto.const_mul (p.β * p.κ)
      (Tendsto.div tendsto_const_nhds hden (by simpa using hc0_pos.ne'))
  have hlim' : Tendsto (fun a : ℝ ↦ p.β * p.κ * (c0 / (c0 + a * ca)))
      (𝓝 (0 : ℝ)) (𝓝 (p.β * p.κ)) := by
    simpa [hc0_pos.ne'] using hlim
  exact tendsto_nhdsWithin_of_tendsto_nhds hlim'

/-- At the addiction-free equilibrium `(1, 0, 0)`, `mixingFactor` equals `1` for any `C^s ≠ 0`. -/
@[simp]
lemma mixingFactor_afe (q : BehavioralParams) {Cs : ℝ} (hCs : Cs ≠ 0) :
    mixingFactor q Cs 1 0 0 = 1 := by
  rw [mixingFactor_def, meanContact_def]
  simp [hCs]

/-- Continuity of `mixingFactor` at the addiction-free equilibrium `(1, 0, 0)` along any contact
policy converging to `c₀ > 0`. -/
theorem tendsto_mixingFactor_afe {α : Type*} {l : Filter α} (q : BehavioralParams)
    {Cs s a st : α → ℝ} {c0 : ℝ} (hc0 : c0 ≠ 0)
    (hCs : Tendsto Cs l (𝓝 c0)) (hs : Tendsto s l (𝓝 1))
    (ha : Tendsto a l (𝓝 0)) (hst : Tendsto st l (𝓝 0)) :
    Tendsto (fun x ↦ mixingFactor q (Cs x) (s x) (a x) (st x)) l (𝓝 1) := by
  have hden : Tendsto (fun x ↦ meanContact q (s x) (a x) (st x) (Cs x)) l (𝓝 c0) := by
    have h1 := ((hs.mul hCs).add (ha.mul_const (staticAddictedContact q))).add
      (hst.mul_const (staticReformedContact q))
    simpa [meanContact_def] using h1
  have hdiv : Tendsto (fun x ↦ Cs x / meanContact q (s x) (a x) (st x) (Cs x)) l
      (𝓝 (c0 / c0)) :=
    hCs.div hden hc0
  simpa [mixingFactor_def, div_self hc0] using hdiv

/-- Static-contact mixing factor `M_static(a) = 1 / (1 - a (1 - ρ))` when `C^s = C^r = c₀`,
`C^a = ρ c₀`, and `s + a + s̃ = 1`. -/
theorem staticMixingFactor_eq {q : BehavioralParams} (hq : q.IsAdmissible)
    {s a st : ℝ} (hsum : s + a + st = 1) :
    mixingFactor q (staticSusceptibleContact q) s a st =
      1 / (1 - a * (1 - activityRatio q)) := by
  set c0 := staticSusceptibleContact q
  have hc0_pos : 0 < c0 := staticSusceptibleContact_pos hq
  have hc0_ne : c0 ≠ 0 := hc0_pos.ne'
  have hCr : staticReformedContact q = c0 := staticReformedContact_eq hq
  have hCa : staticAddictedContact q = activityRatio q * c0 := by
    dsimp [c0]
    rw [staticAddictedContact_def, activityRatio_def, staticSusceptibleContact_def]
    have hbs_ne : q.bs ≠ 0 := hq.bs_pos.ne'
    field_simp [hbs_ne]
  have hs_eq : s = 1 - a - st := by linarith
  rw [mixingFactor_def, meanContact_def, hCr, hCa, hs_eq]
  field_simp [hc0_ne]
  ring

/-- Under static contacts, `M_static(a) ≥ 1` for all `a ∈ [0, 1)` when `b^a ≤ b^s`. -/
theorem one_le_staticMixingFactor {q : BehavioralParams} (hq : q.IsAdmissible)
    {s a st : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hsum : s + a + st = 1) :
    1 ≤ mixingFactor q (staticSusceptibleContact q) s a st := by
  rw [staticMixingFactor_eq hq hsum]
  have hrho1 : activityRatio q ≤ 1 := activityRatio_le_one hq
  have hden_pos : 0 < 1 - a * (1 - activityRatio q) := by
    have hprod : a * (1 - activityRatio q) ≤ a * 1 :=
      mul_le_mul_of_nonneg_left (sub_le_self 1 (activityRatio_pos hq).le) ha0
    linarith
  rw [one_le_div hden_pos]
  have hnonneg : 0 ≤ a * (1 - activityRatio q) := mul_nonneg ha0 (sub_nonneg.mpr hrho1)
  linarith

/-- Under static contacts with strictly lower addicted activity (`b^a < b^s`) and positive
prevalence `a ∈ (0, 1)`, the static mixing factor strictly exceeds unity: `M_static(a) > 1`. -/
theorem one_lt_staticMixingFactor {q : BehavioralParams} (hq : q.IsAdmissible)
    (hba : q.ba < q.bs) {s a st : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hsum : s + a + st = 1) :
    1 < mixingFactor q (staticSusceptibleContact q) s a st := by
  rw [staticMixingFactor_eq hq hsum]
  have hrho1 : activityRatio q < 1 := (activityRatio_lt_one_iff hq).mpr hba
  have hpos : 0 < a * (1 - activityRatio q) := mul_pos ha0 (sub_pos.mpr hrho1)
  have hden_pos : 0 < 1 - a * (1 - activityRatio q) := by
    have hprod : a * (1 - activityRatio q) ≤ a * 1 :=
      mul_le_mul_of_nonneg_left (sub_le_self 1 (activityRatio_pos hq).le) ha0.le
    linarith
  rw [one_lt_div hden_pos]
  linarith

/-- Exact derivative of `C^s ↦ M(C^s; s, a, s̃)` with respect to `C^s`:
`∂M/∂C^s = (a C^a + s̃ C^r) / C̄²`. -/
theorem hasDerivAt_mixingFactor (q : BehavioralParams) {s a st Cs : ℝ}
    (hmean : meanContact q s a st Cs ≠ 0) :
    HasDerivAt (fun c ↦ mixingFactor q c s a st)
      ((a * staticAddictedContact q + st * staticReformedContact q) /
        (meanContact q s a st Cs) ^ 2) Cs := by
  have hden : HasDerivAt (fun c ↦ meanContact q s a st c) s Cs := by
    simpa [meanContact_def] using (((hasDerivAt_id Cs).const_mul s).add_const
      (a * staticAddictedContact q)).add_const (st * staticReformedContact q)
  have hdiv : HasDerivAt (fun c ↦ c / meanContact q s a st c)
      ((1 * meanContact q s a st Cs - Cs * s) / (meanContact q s a st Cs) ^ 2) Cs :=
    (hasDerivAt_id Cs).div hden hmean
  have hEq : (1 * meanContact q s a st Cs - Cs * s) / (meanContact q s a st Cs) ^ 2 =
      (a * staticAddictedContact q + st * staticReformedContact q) /
        (meanContact q s a st Cs) ^ 2 := by
    rw [meanContact_def]
    ring
  simpa only [mixingFactor_def, hEq] using hdiv

/-- Positivity of `∂M/∂C^s` whenever `a C^a + s̃ C^r > 0` and `C̄ ≠ 0`: cutting susceptible
contact lowers the mixing factor `M`. -/
theorem deriv_mixingFactor_pos (q : BehavioralParams) {s a st Cs : ℝ}
    (hmean : meanContact q s a st Cs ≠ 0)
    (hpos : 0 < a * staticAddictedContact q + st * staticReformedContact q) :
    0 < (a * staticAddictedContact q + st * staticReformedContact q) /
      (meanContact q s a st Cs) ^ 2 :=
  div_pos hpos (sq_pos_of_ne_zero hmean)

end Papers.arxiv_2607_00421

end
