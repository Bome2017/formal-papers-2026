module

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tahani Mtar and Radhouane Fekih-Salem, "Global dynamics and bifurcation analysis of a chemostat
model with obligate mutualism and mortality", arXiv:2603.11002 (v1),
https://arxiv.org/abs/2603.11002. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2603.11002/README.md.
-/

public import PaperLib.Analysis.ODE.Compartmental
public import PaperLib.Analysis.ODE.HyperbolicLinear

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Chemostat Model with Obligate Mutualism and Mortality: Definitions and Core API

Foundational state-space carriers, operating parameters, vector fields, growth hypotheses,
equilibrium and invariant-set predicates, canonical implicit isocline functions, Jacobian matrices,
Routh–Hurwitz stability polynomials, and Monod-mutualism benchmark growth rates for the
three-dimensional chemostat model with obligate mutualism and distinct species removal rates.

## Main declarations

- **State space & mass**: `chemostatVec`, `sum_fin_three_apply`, `totalMass`,
  `totalMassCLM`, `coord_le_totalMass`.
- **Parameters & fields**: `ChemostatParams`, `ChemostatParams.ofRemovalParams`,
  `ChemostatParams.noMortality`, `ChemostatParams.minRemovalRate`,
  `ChemostatParams.HasPosRates`, `chemostatUnscaledField`, `rescaledGrowthOne`,
  `rescaledGrowthTwo`, `chemostatField`, `chemostatPlanarField`,
  `chemostatRescaleCLE`, `chemostatRescaleCLE_chemostatUnscaledField`,
  `totalMass_chemostatField`.
- **Growth hypotheses & profiles**: `growthPartialS`, `growthPartialPartner`,
  `hasDerivAt_fst_of_contDiffAt`, `hasDerivAt_snd_of_contDiffAt`,
  `hasFDerivAt_of_contDiffAt`, `fderiv_apply_of_contDiffAt`,
  `IsObligateMutualismGrowth`, `boundaryGrowthProfile`, `HasBoundaryGrowthThreshold`,
  `HasStrictBoundaryGrowthThreshold`, `HasAtMostTwoBoundaryRoots`.
- **Equilibria, isoclines, Jacobian & Routh–Hurwitz**: `chemostatAttractorSet`,
  `washoutEquilibrium`, `IsChemostatEquilibrium`, `IsPositiveEquilibrium`,
  `chemostatSimplexM`, `chemostatBoundaryDelta`, `interior_chemostatSimplexM`,
  `equilibriumSubstrate`, `isoclineFnOne`, `isoclineFnTwo`, `isoclineGraphOne`,
  `isoclineGraphTwo`, `isoclineFnOne_spec`, `isoclineFnTwo_spec`,
  `chemostatJacobian`, `hasFDerivAt_chemostatField`, `routhCoeffOne`,
  `routhCoeffTwo`, `routhCoeffThree`, `routhCoeffFour`,
  `routhCoeffFour_expanded_eq`.
- **Monod-mutualism benchmarks**: `monodMutualismGrowth`, `paperGrowthOne`,
  `paperGrowthTwo`, `paperMortalityParams`, `paperNoMortalityParams`.

## Source correspondence

- Source preprint: `arXiv:2603.11002v1` (`MFS-HAL-ArXiv-2026-03-11.tex`).
- `\label{ModelYi}`, `\label{ModelMutualism}`, `\label{ModelDiEgaux}`, `\label{ModelDiEqualModRed}`:
  `ChemostatParams.ofRemovalParams`, `ChemostatParams.noMortality`,
  `chemostatUnscaledField`, `rescaledGrowthOne`, `rescaledGrowthTwo`,
  `chemostatField`, `chemostatPlanarField`, `chemostatRescaleCLE`,
  `chemostatRescaleCLE_chemostatUnscaledField`.
- `\label{hyp1}`, `\label{hyp2}`, `\label{hyp3}`, `\label{FunPhi_i}`, `\label{CondExis_xji}`,
  `\label{hyp4}`: `IsObligateMutualismGrowth`, `boundaryGrowthProfile`,
  `HasBoundaryGrowthThreshold`, `HasStrictBoundaryGrowthThreshold`,
  `HasAtMostTwoBoundaryRoots`.
- `\label{ModelSS}`, `\label{ExpSetoil}`, `\label{SetM}`, `\label{LemFi}`, `\label{EquExisEet}`:
  `IsChemostatEquilibrium`, `IsPositiveEquilibrium`, `washoutEquilibrium`,
  `equilibriumSubstrate`, `chemostatSimplexM`, `chemostatBoundaryDelta`,
  `isoclineFnOne`, `isoclineFnTwo`, `isoclineGraphOne`, `isoclineGraphTwo`,
  `isoclineFnOne_spec`, `isoclineFnTwo_spec`.
- `\label{ExprEFGH}`, `\label{Expr-CRH}`, `\label{Expc4}`: `chemostatJacobian`,
  `routhCoeffOne`, `routhCoeffTwo`, `routhCoeffThree`, `routhCoeffFour`,
  `routhCoeffFour_expanded_eq`.
- `\label{SpeciFunc}`, `\label{Tab-Allpar}`: `monodMutualismGrowth`, `paperGrowthOne`,
  `paperGrowthTwo`, `paperMortalityParams`, `paperNoMortalityParams`.
-/

@[expose] public section

namespace Papers.arxiv_2603_11002

open Filter Function Metric ODE Real Set Topology

/-! ### 1. 3D Euclidean State Space and Total Mass -/

/-- Three-component state vector `(s, x₁, x₂)` in `EuclideanSpace ℝ (Fin 3)`. -/
def chemostatVec (s x₁ x₂ : ℝ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![s, x₁, x₂]

theorem chemostatVec_def (s x₁ x₂ : ℝ) : chemostatVec s x₁ x₂ = WithLp.toLp 2 ![s, x₁, x₂] := rfl
@[simp, grind =] theorem chemostatVec_apply_zero (s x₁ x₂ : ℝ) : chemostatVec s x₁ x₂ 0 = s := rfl
@[simp, grind =] theorem chemostatVec_apply_one (s x₁ x₂ : ℝ) : chemostatVec s x₁ x₂ 1 = x₁ := rfl
@[simp, grind =] theorem chemostatVec_apply_two (s x₁ x₂ : ℝ) : chemostatVec s x₁ x₂ 2 = x₂ := rfl
@[simp] theorem chemostatVec_eta (u : EuclideanSpace ℝ (Fin 3)) :
    chemostatVec (u 0) (u 1) (u 2) = u := by ext i; fin_cases i <;> rfl
@[simp] theorem chemostatVec_zero : chemostatVec 0 0 0 = 0 := by ext i; fin_cases i <;> rfl

@[simp, grind =] theorem chemostatVec_ext_iff {s₁ x₁₁ x₁₂ s₂ x₂₁ x₂₂ : ℝ} :
    chemostatVec s₁ x₁₁ x₁₂ = chemostatVec s₂ x₂₁ x₂₂ ↔ s₁ = s₂ ∧ x₁₁ = x₂₁ ∧ x₁₂ = x₂₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_, ?_⟩, fun ⟨hs, hx₁, hx₂⟩ ↦ by rw [hs, hx₁, hx₂]⟩
  · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
  · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h
  · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h

@[simp] theorem chemostatVec_add (s₁ x₁₁ x₁₂ s₂ x₂₁ x₂₂ : ℝ) :
    chemostatVec s₁ x₁₁ x₁₂ + chemostatVec s₂ x₂₁ x₂₂ =
      chemostatVec (s₁ + s₂) (x₁₁ + x₂₁) (x₁₂ + x₂₂) := by ext i; fin_cases i <;> rfl
@[simp] theorem chemostatVec_sub (s₁ x₁₁ x₁₂ s₂ x₂₁ x₂₂ : ℝ) :
    chemostatVec s₁ x₁₁ x₁₂ - chemostatVec s₂ x₂₁ x₂₂ =
      chemostatVec (s₁ - s₂) (x₁₁ - x₂₁) (x₁₂ - x₂₂) := by ext i; fin_cases i <;> rfl
@[simp] theorem chemostatVec_smul (c s x₁ x₂ : ℝ) :
    c • chemostatVec s x₁ x₂ = chemostatVec (c * s) (c * x₁) (c * x₂) := by
  ext i; fin_cases i <;> rfl

/-- Squared Euclidean norm of `chemostatVec s x₁ x₂`. -/
theorem norm_sq_chemostatVec (s x₁ x₂ : ℝ) :
    ‖chemostatVec s x₁ x₂‖ ^ 2 = s ^ 2 + x₁ ^ 2 + x₂ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; simp [add_assoc]

@[simp, grind =] theorem mem_nonnegOrthant_chemostatVec_iff {s x₁ x₂ : ℝ} :
    chemostatVec s x₁ x₂ ∈ nonnegOrthant (Fin 3) ↔ 0 ≤ s ∧ 0 ≤ x₁ ∧ 0 ≤ x₂ := by
  simp [mem_nonnegOrthant_iff, Fin.forall_fin_succ]

/-- Explicit three-term coordinate sum on `EuclideanSpace ℝ (Fin 3)`. -/
theorem sum_fin_three_apply (u : EuclideanSpace ℝ (Fin 3)) :
    ∑ i : Fin 3, u i = u 0 + u 1 + u 2 := Fin.sum_univ_three u

/-- Total mass functional `u 0 + u 1 + u 2` on `EuclideanSpace ℝ (Fin 3)`. -/
def totalMass (u : EuclideanSpace ℝ (Fin 3)) : ℝ := u 0 + u 1 + u 2

theorem totalMass_def (u : EuclideanSpace ℝ (Fin 3)) : totalMass u = u 0 + u 1 + u 2 := rfl
@[simp, grind =] theorem totalMass_chemostatVec (s x₁ x₂ : ℝ) :
    totalMass (chemostatVec s x₁ x₂) = s + x₁ + x₂ := rfl
theorem totalMass_eq_sum (u : EuclideanSpace ℝ (Fin 3)) : totalMass u = ∑ i : Fin 3, u i :=
  (sum_fin_three_apply u).symm
@[simp] theorem totalMass_zero : totalMass 0 = 0 := by simp [totalMass_def]
@[simp] theorem totalMass_add (u v : EuclideanSpace ℝ (Fin 3)) :
    totalMass (u + v) = totalMass u + totalMass v := by
  simp only [totalMass_def, PiLp.add_apply]; ring
@[simp] theorem totalMass_sub (u v : EuclideanSpace ℝ (Fin 3)) :
    totalMass (u - v) = totalMass u - totalMass v := by
  simp only [totalMass_def, PiLp.sub_apply]; ring
@[simp] theorem totalMass_smul (c : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    totalMass (c • u) = c * totalMass u := by
  simp only [totalMass_def, PiLp.smul_apply, smul_eq_mul]; ring

/-- Bundled continuous linear map realizing `totalMass`. -/
noncomputable def totalMassCLM : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  EuclideanSpace.proj 0 + EuclideanSpace.proj 1 + EuclideanSpace.proj 2

theorem totalMassCLM_def :
    totalMassCLM =
      EuclideanSpace.proj (𝕜 := ℝ) 0 + EuclideanSpace.proj 1 + EuclideanSpace.proj 2 := rfl
@[simp, grind =] theorem totalMassCLM_apply (u : EuclideanSpace ℝ (Fin 3)) :
    totalMassCLM u = totalMass u := rfl

/-- Every coordinate in `ODE.nonnegOrthant (Fin 3)` is bounded above by `totalMass`. -/
theorem coord_le_totalMass {u : EuclideanSpace ℝ (Fin 3)}
    (hu : u ∈ nonnegOrthant (Fin 3)) (i : Fin 3) : u i ≤ totalMass u := by
  have h0 := hu 0; have h1 := hu 1; have h2 := hu 2
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, totalMass_def] <;> linarith

/-! ### 2. Operating Parameters and Chemostat Vector Fields -/

/-- Operating and species-removal parameters `(S_in, D, D₁, D₂)` of the two-species chemostat. -/
@[ext]
structure ChemostatParams where
  /-- Input substrate concentration `S_in`. -/
  feedConc : ℝ
  /-- Dilution rate `D`. -/
  dilutionRate : ℝ
  /-- Effective removal rate `D₁` of the first species. -/
  removalRateOne : ℝ
  /-- Effective removal rate `D₂` of the second species. -/
  removalRateTwo : ℝ

namespace ChemostatParams

/-- Construct `ChemostatParams` from retention factors `α₁, α₂` and mortalities `a₁, a₂` via
`Dᵢ = αᵢ * D + aᵢ`. -/
def ofRemovalParams (feedConc dilutionRate alphaOne alphaTwo mortOne mortTwo : ℝ) :
    ChemostatParams :=
  ⟨feedConc, dilutionRate, alphaOne * dilutionRate + mortOne, alphaTwo * dilutionRate + mortTwo⟩

section OfRemoval
variable (s d α₁ α₂ a₁ a₂ : ℝ)
theorem ofRemovalParams_def :
    ofRemovalParams s d α₁ α₂ a₁ a₂ = ⟨s, d, α₁ * d + a₁, α₂ * d + a₂⟩ := rfl
@[simp, grind =] theorem ofRemovalParams_feedConc :
    (ofRemovalParams s d α₁ α₂ a₁ a₂).feedConc = s := rfl
@[simp, grind =] theorem ofRemovalParams_dilutionRate :
    (ofRemovalParams s d α₁ α₂ a₁ a₂).dilutionRate = d := rfl
@[simp, grind =] theorem ofRemovalParams_removalRateOne :
    (ofRemovalParams s d α₁ α₂ a₁ a₂).removalRateOne = α₁ * d + a₁ := rfl
@[simp, grind =] theorem ofRemovalParams_removalRateTwo :
    (ofRemovalParams s d α₁ α₂ a₁ a₂).removalRateTwo = α₂ * d + a₂ := rfl
end OfRemoval

/-- Mortality-free chemostat parameters with equal removal rates `D₁ = D₂ = D`. -/
def noMortality (feedConc dilutionRate : ℝ) : ChemostatParams :=
  ⟨feedConc, dilutionRate, dilutionRate, dilutionRate⟩

theorem noMortality_def (s d : ℝ) : noMortality s d = ⟨s, d, d, d⟩ := rfl
@[simp, grind =] theorem noMortality_feedConc (s d : ℝ) : (noMortality s d).feedConc = s := rfl
@[simp, grind =] theorem noMortality_dilutionRate (s d : ℝ) :
    (noMortality s d).dilutionRate = d := rfl
@[simp, grind =] theorem noMortality_removalRateOne (s d : ℝ) :
    (noMortality s d).removalRateOne = d := rfl
@[simp, grind =] theorem noMortality_removalRateTwo (s d : ℝ) :
    (noMortality s d).removalRateTwo = d := rfl

/-- Minimum removal rate `D_min = min D (min D₁ D₂)`. -/
def minRemovalRate (P : ChemostatParams) : ℝ :=
  min P.dilutionRate (min P.removalRateOne P.removalRateTwo)
theorem minRemovalRate_def (P : ChemostatParams) :
    P.minRemovalRate = min P.dilutionRate (min P.removalRateOne P.removalRateTwo) := rfl
@[simp, grind =] theorem noMortality_minRemovalRate (s d : ℝ) :
    (noMortality s d).minRemovalRate = d := by simp [minRemovalRate_def]
theorem minRemovalRate_le_dilutionRate (P : ChemostatParams) :
    P.minRemovalRate ≤ P.dilutionRate := min_le_left _ _
theorem minRemovalRate_le_removalRateOne (P : ChemostatParams) :
    P.minRemovalRate ≤ P.removalRateOne := (min_le_right _ _).trans (min_le_left _ _)
theorem minRemovalRate_le_removalRateTwo (P : ChemostatParams) :
    P.minRemovalRate ≤ P.removalRateTwo := (min_le_right _ _).trans (min_le_right _ _)

/-- Standing positivity condition `0 < S_in`, `0 < D`, `0 < D₁`, and `0 < D₂`. -/
def HasPosRates (P : ChemostatParams) : Prop :=
  0 < P.feedConc ∧ 0 < P.dilutionRate ∧ 0 < P.removalRateOne ∧ 0 < P.removalRateTwo

theorem hasPosRates_def (P : ChemostatParams) : P.HasPosRates =
    (0 < P.feedConc ∧ 0 < P.dilutionRate ∧ 0 < P.removalRateOne ∧ 0 < P.removalRateTwo) := rfl
@[simp, grind =] theorem hasPosRates_iff {P : ChemostatParams} : P.HasPosRates ↔
    0 < P.feedConc ∧ 0 < P.dilutionRate ∧ 0 < P.removalRateOne ∧ 0 < P.removalRateTwo := Iff.rfl
theorem HasPosRates.feedConc_pos {P : ChemostatParams} (hP : P.HasPosRates) : 0 < P.feedConc := hP.1
theorem HasPosRates.dilutionRate_pos {P : ChemostatParams} (hP : P.HasPosRates) :
    0 < P.dilutionRate := hP.2.1
theorem HasPosRates.removalRateOne_pos {P : ChemostatParams} (hP : P.HasPosRates) :
    0 < P.removalRateOne := hP.2.2.1
theorem HasPosRates.removalRateTwo_pos {P : ChemostatParams} (hP : P.HasPosRates) :
    0 < P.removalRateTwo := hP.2.2.2
theorem HasPosRates.minRemovalRate_pos {P : ChemostatParams} (hP : P.HasPosRates) :
    0 < P.minRemovalRate :=
  lt_min hP.dilutionRate_pos (lt_min hP.removalRateOne_pos hP.removalRateTwo_pos)

end ChemostatParams

/-- Unscaled chemostat vector field with yield coefficients `y₁, y₂` and specific uptake rates
`μ₁, μ₂` on `EuclideanSpace ℝ (Fin 3)`. -/
def chemostatUnscaledField (P : ChemostatParams) (y₁ y₂ : ℝ) (μ₁ μ₂ : ℝ × ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  chemostatVec
    (P.dilutionRate * (P.feedConc - u 0) - μ₁ (u 0, u 2) * u 1 - μ₂ (u 0, u 1) * u 2)
    ((y₁ * μ₁ (u 0, u 2) - P.removalRateOne) * u 1)
    ((y₂ * μ₂ (u 0, u 1) - P.removalRateTwo) * u 2)

theorem chemostatUnscaledField_def (P : ChemostatParams) (y₁ y₂ : ℝ) (μ₁ μ₂ : ℝ × ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) :
    chemostatUnscaledField P y₁ y₂ μ₁ μ₂ u =
      chemostatVec
        (P.dilutionRate * (P.feedConc - u 0) - μ₁ (u 0, u 2) * u 1 - μ₂ (u 0, u 1) * u 2)
        ((y₁ * μ₁ (u 0, u 2) - P.removalRateOne) * u 1)
        ((y₂ * μ₂ (u 0, u 1) - P.removalRateTwo) * u 2) := rfl
@[simp, grind =] theorem chemostatUnscaledField_apply_zero (P : ChemostatParams) (y₁ y₂ : ℝ)
    (μ₁ μ₂ : ℝ × ℝ → ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    chemostatUnscaledField P y₁ y₂ μ₁ μ₂ u 0 =
      P.dilutionRate * (P.feedConc - u 0) - μ₁ (u 0, u 2) * u 1 - μ₂ (u 0, u 1) * u 2 := rfl
@[simp, grind =] theorem chemostatUnscaledField_apply_one (P : ChemostatParams) (y₁ y₂ : ℝ)
    (μ₁ μ₂ : ℝ × ℝ → ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    chemostatUnscaledField P y₁ y₂ μ₁ μ₂ u 1 = (y₁ * μ₁ (u 0, u 2) - P.removalRateOne) * u 1 := rfl
@[simp, grind =] theorem chemostatUnscaledField_apply_two (P : ChemostatParams) (y₁ y₂ : ℝ)
    (μ₁ μ₂ : ℝ × ℝ → ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    chemostatUnscaledField P y₁ y₂ μ₁ μ₂ u 2 = (y₂ * μ₂ (u 0, u 1) - P.removalRateTwo) * u 2 := rfl

/-- Rescaled growth rate `f₁(S, x₂) = y₁ * μ₁(S, y₂ * x₂)` of the first species. -/
def rescaledGrowthOne (y₁ y₂ : ℝ) (μ₁ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := y₁ * μ₁ (p.1, y₂ * p.2)
theorem rescaledGrowthOne_def (y₁ y₂ : ℝ) (μ₁ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    rescaledGrowthOne y₁ y₂ μ₁ p = y₁ * μ₁ (p.1, y₂ * p.2) := rfl
@[simp, grind =] theorem rescaledGrowthOne_apply (y₁ y₂ : ℝ) (μ₁ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    rescaledGrowthOne y₁ y₂ μ₁ p = y₁ * μ₁ (p.1, y₂ * p.2) := rfl

/-- Rescaled growth rate `f₂(S, x₁) = y₂ * μ₂(S, y₁ * x₁)` of the second species. -/
def rescaledGrowthTwo (y₁ y₂ : ℝ) (μ₂ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := y₂ * μ₂ (p.1, y₁ * p.2)
theorem rescaledGrowthTwo_def (y₁ y₂ : ℝ) (μ₂ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    rescaledGrowthTwo y₁ y₂ μ₂ p = y₂ * μ₂ (p.1, y₁ * p.2) := rfl
@[simp, grind =] theorem rescaledGrowthTwo_apply (y₁ y₂ : ℝ) (μ₂ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    rescaledGrowthTwo y₁ y₂ μ₂ p = y₂ * μ₂ (p.1, y₁ * p.2) := rfl

section ChemostatField
variable (P : ChemostatParams) (f₁ f₂ : ℝ × ℝ → ℝ) (u : EuclideanSpace ℝ (Fin 3))

/-- Rescaled three-dimensional autonomous chemostat vector field with obligate mutualism. -/
def chemostatField : EuclideanSpace ℝ (Fin 3) :=
  chemostatVec
    (P.dilutionRate * (P.feedConc - u 0) - f₁ (u 0, u 2) * u 1 - f₂ (u 0, u 1) * u 2)
    ((f₁ (u 0, u 2) - P.removalRateOne) * u 1) ((f₂ (u 0, u 1) - P.removalRateTwo) * u 2)

theorem chemostatField_def : chemostatField P f₁ f₂ u = chemostatVec
    (P.dilutionRate * (P.feedConc - u 0) - f₁ (u 0, u 2) * u 1 - f₂ (u 0, u 1) * u 2)
    ((f₁ (u 0, u 2) - P.removalRateOne) * u 1) ((f₂ (u 0, u 1) - P.removalRateTwo) * u 2) := rfl
@[simp, grind =] theorem chemostatField_apply_zero : chemostatField P f₁ f₂ u 0 =
    P.dilutionRate * (P.feedConc - u 0) - f₁ (u 0, u 2) * u 1 - f₂ (u 0, u 1) * u 2 := rfl
@[simp, grind =] theorem chemostatField_apply_one :
    chemostatField P f₁ f₂ u 1 = (f₁ (u 0, u 2) - P.removalRateOne) * u 1 := rfl
@[simp, grind =] theorem chemostatField_apply_two :
    chemostatField P f₁ f₂ u 2 = (f₂ (u 0, u 1) - P.removalRateTwo) * u 2 := rfl
end ChemostatField

/-- Planar reduced autonomous vector field on `ℝ × ℝ` in the equal-removal-rate regime
`D₁ = D₂ = D` along the invariant mass hyperplane `S = S_in - x₁ - x₂`. -/
def chemostatPlanarField (feedConc dilutionRate : ℝ) (f₁ f₂ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((f₁ (feedConc - p.1 - p.2, p.2) - dilutionRate) * p.1,
    (f₂ (feedConc - p.1 - p.2, p.1) - dilutionRate) * p.2)

theorem chemostatPlanarField_def (s d : ℝ) (f₁ f₂ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    chemostatPlanarField s d f₁ f₂ p =
      ((f₁ (s - p.1 - p.2, p.2) - d) * p.1, (f₂ (s - p.1 - p.2, p.1) - d) * p.2) := rfl
@[simp, grind =] theorem chemostatPlanarField_fst (s d : ℝ) (f₁ f₂ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    (chemostatPlanarField s d f₁ f₂ p).1 = (f₁ (s - p.1 - p.2, p.2) - d) * p.1 := rfl
@[simp, grind =] theorem chemostatPlanarField_snd (s d : ℝ) (f₁ f₂ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    (chemostatPlanarField s d f₁ f₂ p).2 = (f₂ (s - p.1 - p.2, p.1) - d) * p.2 := rfl

/-- Continuous linear equivalence `(S, X₁, X₂) ↦ (S, X₁ / y₁, X₂ / y₂)` rescaling species
densities by nonzero yield coefficients `y₁, y₂`. -/
noncomputable def chemostatRescaleCLE {y₁ y₂ : ℝ} (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0) :
    EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v ↦ chemostatVec (v 0) (v 1 / y₁) (v 2 / y₂)
      invFun := fun v ↦ chemostatVec (v 0) (y₁ * v 1) (y₂ * v 2)
      left_inv := fun v ↦ by simp [mul_div_cancel₀ _ hy₁, mul_div_cancel₀ _ hy₂]
      right_inv := fun v ↦ by simp [mul_div_cancel_left₀ _ hy₁, mul_div_cancel_left₀ _ hy₂]
      map_add' := fun _ _ ↦ by simp [add_div]
      map_smul' := fun _ _ ↦ by simp [mul_div_assoc] }

@[simp, grind =] theorem chemostatRescaleCLE_apply {y₁ y₂ : ℝ} (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0)
    (u : EuclideanSpace ℝ (Fin 3)) :
    chemostatRescaleCLE hy₁ hy₂ u = chemostatVec (u 0) (u 1 / y₁) (u 2 / y₂) := rfl
@[simp, grind =] theorem chemostatRescaleCLE_symm_apply {y₁ y₂ : ℝ} (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0)
    (v : EuclideanSpace ℝ (Fin 3)) :
    (chemostatRescaleCLE hy₁ hy₂).symm v = chemostatVec (v 0) (y₁ * v 1) (y₂ * v 2) := rfl

/-- Linear conjugacy between `chemostatUnscaledField` and `chemostatField` under
`chemostatRescaleCLE`. -/
theorem chemostatRescaleCLE_chemostatUnscaledField {y₁ y₂ : ℝ} (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0)
    (P : ChemostatParams) (μ₁ μ₂ : ℝ × ℝ → ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    chemostatRescaleCLE hy₁ hy₂ (chemostatUnscaledField P y₁ y₂ μ₁ μ₂ u) =
      chemostatField P (rescaledGrowthOne y₁ y₂ μ₁) (rescaledGrowthTwo y₁ y₂ μ₂)
        (chemostatRescaleCLE hy₁ hy₂ u) := by
  simp only [chemostatRescaleCLE_apply, chemostatUnscaledField_def, chemostatField_def,
    chemostatVec_apply_zero, chemostatVec_apply_one, chemostatVec_apply_two,
    rescaledGrowthOne_apply, rescaledGrowthTwo_apply, chemostatVec_ext_iff,
    mul_div_cancel₀ _ hy₁, mul_div_cancel₀ _ hy₂]
  refine ⟨?_, mul_div_assoc _ _ _, mul_div_assoc _ _ _⟩
  have h1 : y₁ * μ₁ (u 0, u 2) * (u 1 / y₁) = μ₁ (u 0, u 2) * u 1 := by
    linear_combination μ₁ (u 0, u 2) * mul_div_cancel₀ (u 1) hy₁
  have h2 : y₂ * μ₂ (u 0, u 1) * (u 2 / y₂) = μ₂ (u 0, u 1) * u 2 := by
    linear_combination μ₂ (u 0, u 1) * mul_div_cancel₀ (u 2) hy₂
  rw [h1, h2]

/-- Total-mass balance identity canceling all nonlinear uptake terms of `chemostatField`. -/
theorem totalMass_chemostatField (P : ChemostatParams) (f₁ f₂ : ℝ × ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) :
    totalMass (chemostatField P f₁ f₂ u) =
      P.dilutionRate * P.feedConc - P.dilutionRate * u 0 -
        P.removalRateOne * u 1 - P.removalRateTwo * u 2 := by
  simp only [chemostatField_def, totalMass_chemostatVec]; ring

/-! ### 3. Growth Hypotheses and Boundary Profiles -/

/-- Partial derivative `∂f/∂S (s, x)` of a bivariate growth function with respect to substrate. -/
noncomputable def growthPartialS (f : ℝ × ℝ → ℝ) (s x : ℝ) : ℝ := deriv (fun r ↦ f (r, x)) s
theorem growthPartialS_def (f : ℝ × ℝ → ℝ) (s x : ℝ) :
    growthPartialS f s x = deriv (fun r ↦ f (r, x)) s := rfl

/-- Partial derivative `∂f/∂x (s, x)` of a bivariate growth function with respect to partner. -/
noncomputable def growthPartialPartner (f : ℝ × ℝ → ℝ) (s x : ℝ) : ℝ := deriv (fun r ↦ f (s, r)) x
theorem growthPartialPartner_def (f : ℝ × ℝ → ℝ) (s x : ℝ) :
    growthPartialPartner f s x = deriv (fun r ↦ f (s, r)) x := rfl

/-- First-argument `HasDerivAt` bridge from `ContDiffAt ℝ 1 f (s, x)`. -/
theorem hasDerivAt_fst_of_contDiffAt {f : ℝ × ℝ → ℝ} {s x : ℝ} (hf : ContDiffAt ℝ 1 f (s, x)) :
    HasDerivAt (fun r ↦ f (r, x)) (growthPartialS f s x) s := by
  have hd : HasDerivAt (fun r ↦ f (r, x)) ((fderiv ℝ f (s, x)) (1, 0)) s :=
    (hf.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s x))
  rwa [growthPartialS_def, hd.deriv]

/-- Second-argument `HasDerivAt` bridge from `ContDiffAt ℝ 1 f (s, x)`. -/
theorem hasDerivAt_snd_of_contDiffAt {f : ℝ × ℝ → ℝ} {s x : ℝ} (hf : ContDiffAt ℝ 1 f (s, x)) :
    HasDerivAt (fun r ↦ f (s, r)) (growthPartialPartner f s x) x := by
  have hd : HasDerivAt (fun r ↦ f (s, r)) ((fderiv ℝ f (s, x)) (0, 1)) x :=
    (hf.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_const x s).prodMk (hasDerivAt_id x))
  rwa [growthPartialPartner_def, hd.deriv]

/-- Explicit expansion of `fderiv ℝ f (s, x)` in terms of `growthPartialS` and
`growthPartialPartner` when `ContDiffAt ℝ 1 f (s, x)`. -/
theorem fderiv_apply_of_contDiffAt {f : ℝ × ℝ → ℝ} {s x : ℝ}
    (hf : ContDiffAt ℝ 1 f (s, x)) (p : ℝ × ℝ) :
    (fderiv ℝ f (s, x)) p = growthPartialS f s x * p.1 + growthPartialPartner f s x * p.2 := by
  have h1 : (fderiv ℝ f (s, x)) (1, 0) = growthPartialS f s x :=
    (((hf.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s x))) :
      HasDerivAt (fun r ↦ f (r, x)) _ s).unique (hasDerivAt_fst_of_contDiffAt hf)
  have h2 : (fderiv ℝ f (s, x)) (0, 1) = growthPartialPartner f s x :=
    (((hf.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_const x s).prodMk (hasDerivAt_id x))) :
      HasDerivAt (fun r ↦ f (s, r)) _ x).unique (hasDerivAt_snd_of_contDiffAt hf)
  have hp : p = p.1 • ((1 : ℝ), (0 : ℝ)) + p.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  conv_lhs => rw [hp]
  rw [map_add, map_smul, map_smul, h1, h2, smul_eq_mul, smul_eq_mul]; ring

/-- Explicit `HasFDerivAt` decomposition of `f` at `(s, x)` when `ContDiffAt ℝ 1 f (s, x)`. -/
theorem hasFDerivAt_of_contDiffAt {f : ℝ × ℝ → ℝ} {s x : ℝ} (hf : ContDiffAt ℝ 1 f (s, x)) :
    HasFDerivAt f
      (growthPartialS f s x • ContinuousLinearMap.fst ℝ ℝ ℝ +
        growthPartialPartner f s x • ContinuousLinearMap.snd ℝ ℝ ℝ) (s, x) := by
  refine (hf.differentiableAt one_ne_zero).hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext ?_)
  intro p; rw [fderiv_apply_of_contDiffAt hf p]; simp [mul_comm]

/-- Standing `C¹`, substrate-dependence, and obligate-mutualism growth hypotheses on `ℝ₊²`. -/
def IsObligateMutualismGrowth (f : ℝ × ℝ → ℝ) : Prop :=
  (∀ s ≥ 0, ∀ x ≥ 0, ContDiffAt ℝ 1 f (s, x)) ∧ (∀ x > 0, f (0, x) = 0) ∧
    (∀ s ≥ 0, ∀ x > 0, 0 < growthPartialS f s x) ∧
    (∀ s > 0, ∀ x ≥ 0, 0 < growthPartialPartner f s x) ∧ (∀ s ≥ 0, f (s, 0) = 0)

theorem isObligateMutualismGrowth_def (f : ℝ × ℝ → ℝ) :
    IsObligateMutualismGrowth f =
      ((∀ s ≥ 0, ∀ x ≥ 0, ContDiffAt ℝ 1 f (s, x)) ∧ (∀ x > 0, f (0, x) = 0) ∧
        (∀ s ≥ 0, ∀ x > 0, 0 < growthPartialS f s x) ∧
        (∀ s > 0, ∀ x ≥ 0, 0 < growthPartialPartner f s x) ∧ (∀ s ≥ 0, f (s, 0) = 0)) := rfl
@[grind =] theorem isObligateMutualismGrowth_iff {f : ℝ × ℝ → ℝ} :
    IsObligateMutualismGrowth f ↔
      (∀ s ≥ 0, ∀ x ≥ 0, ContDiffAt ℝ 1 f (s, x)) ∧ (∀ x > 0, f (0, x) = 0) ∧
        (∀ s ≥ 0, ∀ x > 0, 0 < growthPartialS f s x) ∧
        (∀ s > 0, ∀ x ≥ 0, 0 < growthPartialPartner f s x) ∧ (∀ s ≥ 0, f (s, 0) = 0) := Iff.rfl

namespace IsObligateMutualismGrowth

theorem contDiffAt {f : ℝ × ℝ → ℝ} (hf : IsObligateMutualismGrowth f) {s x : ℝ}
    (hs : 0 ≤ s) (hx : 0 ≤ x) : ContDiffAt ℝ 1 f (s, x) := hf.1 s hs x hx
theorem continuousOn {f : ℝ × ℝ → ℝ} (hf : IsObligateMutualismGrowth f) :
    ContinuousOn f (Ici 0 ×ˢ Ici 0) :=
  fun _ hp ↦ (hf.contDiffAt hp.1 hp.2).continuousAt.continuousWithinAt
theorem zero_left {f : ℝ × ℝ → ℝ} (hf : IsObligateMutualismGrowth f) {x : ℝ} (hx : 0 ≤ x) :
    f (0, x) = 0 := by
  rcases hx.eq_or_lt with rfl | hx_pos; exacts [hf.2.2.2.2 0 le_rfl, hf.2.1 x hx_pos]
theorem zero_right {f : ℝ × ℝ → ℝ} (hf : IsObligateMutualismGrowth f) {s : ℝ} (hs : 0 ≤ s) :
    f (s, 0) = 0 := hf.2.2.2.2 s hs
theorem growthPartialS_pos {f : ℝ × ℝ → ℝ} (hf : IsObligateMutualismGrowth f) {s x : ℝ}
    (hs : 0 ≤ s) (hx : 0 < x) : 0 < growthPartialS f s x := hf.2.2.1 s hs x hx
theorem growthPartialPartner_pos {f : ℝ × ℝ → ℝ} (hf : IsObligateMutualismGrowth f) {s x : ℝ}
    (hs : 0 < s) (hx : 0 ≤ x) : 0 < growthPartialPartner f s x := hf.2.2.2.1 s hs x hx

/-- Strict monotonicity of `s ↦ f (s, x)` on `[0, ∞)` whenever `x > 0`. -/
theorem strictMonoOn_fst {f : ℝ × ℝ → ℝ} (hf : IsObligateMutualismGrowth f) {x : ℝ} (hx : 0 < x) :
    StrictMonoOn (fun s ↦ f (s, x)) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) (fun s hs ↦ ?_) fun s hs ↦ ?_
  · exact (hasDerivAt_fst_of_contDiffAt (hf.contDiffAt hs hx.le)).continuousAt.continuousWithinAt
  · rw [interior_Ici] at hs; exact hf.growthPartialS_pos hs.le hx

/-- Strict monotonicity of `x ↦ f (s, x)` on `[0, ∞)` whenever `s > 0`. -/
theorem strictMonoOn_snd {f : ℝ × ℝ → ℝ} (hf : IsObligateMutualismGrowth f) {s : ℝ} (hs : 0 < s) :
    StrictMonoOn (fun x ↦ f (s, x)) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) (fun x hx ↦ ?_) fun x hx ↦ ?_
  · exact (hasDerivAt_snd_of_contDiffAt (hf.contDiffAt hs.le hx)).continuousAt.continuousWithinAt
  · rw [interior_Ici] at hx; exact hf.growthPartialPartner_pos hs hx.le

theorem monotoneOn_fst {f : ℝ × ℝ → ℝ} (hf : IsObligateMutualismGrowth f) {x : ℝ} (hx : 0 ≤ x) :
    MonotoneOn (fun s ↦ f (s, x)) (Ici 0) := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · intro a ha b hb _; dsimp only; rw [hf.zero_right ha, hf.zero_right hb]
  · exact (hf.strictMonoOn_fst hx_pos).monotoneOn
theorem monotoneOn_snd {f : ℝ × ℝ → ℝ} (hf : IsObligateMutualismGrowth f) {s : ℝ} (hs : 0 ≤ s) :
    MonotoneOn (fun x ↦ f (s, x)) (Ici 0) := by
  rcases hs.eq_or_lt with rfl | hs_pos
  · intro a ha b hb _; dsimp only; rw [hf.zero_left ha, hf.zero_left hb]
  · exact (hf.strictMonoOn_snd hs_pos).monotoneOn
theorem pos_of_pos {f : ℝ × ℝ → ℝ} (hf : IsObligateMutualismGrowth f) {s x : ℝ}
    (hs : 0 < s) (hx : 0 < x) : 0 < f (s, x) := by
  rw [← hf.zero_right hs.le]; exact hf.strictMonoOn_snd hs (le_rfl : (0 : ℝ) ∈ Ici 0) hx.le hx
theorem nonneg_of_nonneg {f : ℝ × ℝ → ℝ} (hf : IsObligateMutualismGrowth f) {s x : ℝ}
    (hs : 0 ≤ s) (hx : 0 ≤ x) : 0 ≤ f (s, x) := by
  rw [← hf.zero_right hs]; exact hf.monotoneOn_snd hs (le_rfl : (0 : ℝ) ∈ Ici 0) hx hx

/-- On the nonnegative quadrant, `f (s, x) = 0` iff `s = 0` or `x = 0`. -/
theorem eq_zero_iff_of_nonneg {f : ℝ × ℝ → ℝ} (hf : IsObligateMutualismGrowth f) {s x : ℝ}
    (hs : 0 ≤ s) (hx : 0 ≤ x) : f (s, x) = 0 ↔ s = 0 ∨ x = 0 := by
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · by_contra! hne; exact (hf.pos_of_pos (hs.lt_of_ne' hne.1) (hx.lt_of_ne' hne.2)).ne' h0
  · rintro (rfl | rfl); exacts [hf.zero_left hx, hf.zero_right hs]

/-- Existence of an open neighborhood `U` of `Ici 0 ×ˢ Ici 0` on which `f` is `C¹`. -/
theorem exists_isOpen_contDiffOn {f : ℝ × ℝ → ℝ} (hf : IsObligateMutualismGrowth f) :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ Ici 0 ×ˢ Ici 0 ⊆ U ∧ ContDiffOn ℝ 1 f U := by
  refine ⟨{p | ContDiffAt ℝ 1 f p}, ?_, fun p hp ↦ hf.contDiffAt hp.1 hp.2,
    fun p hp ↦ hp.contDiffWithinAt⟩
  rw [isOpen_iff_mem_nhds]; intro p hp; exact hp.eventually (by simp)

end IsObligateMutualismGrowth

/-- Boundary growth profile `φ(x) = f(S_in - (D_partner / D) * x, x)` along a coordinate edge of
the simplex `M`. -/
noncomputable def boundaryGrowthProfile (feedConc dilutionRate removalPartner : ℝ)
    (f : ℝ × ℝ → ℝ) (x : ℝ) : ℝ := f (feedConc - (removalPartner / dilutionRate) * x, x)

theorem boundaryGrowthProfile_def (s d r : ℝ) (f : ℝ × ℝ → ℝ) (x : ℝ) :
    boundaryGrowthProfile s d r f x = f (s - (r / d) * x, x) := rfl
@[simp, grind =] theorem boundaryGrowthProfile_apply (s d r : ℝ) (f : ℝ × ℝ → ℝ) (x : ℝ) :
    boundaryGrowthProfile s d r f x = f (s - (r / d) * x, x) := rfl

theorem boundaryGrowthProfile_zero {feedConc : ℝ} (dilutionRate removalPartner : ℝ)
    {f : ℝ × ℝ → ℝ} (hf : IsObligateMutualismGrowth f) (hfeed : 0 ≤ feedConc) :
    boundaryGrowthProfile feedConc dilutionRate removalPartner f 0 = 0 := by
  rw [boundaryGrowthProfile_apply, mul_zero, sub_zero]; exact hf.zero_right hfeed

theorem boundaryGrowthProfile_right_endpoint {feedConc dilutionRate removalPartner : ℝ}
    {f : ℝ × ℝ → ℝ} (hf : IsObligateMutualismGrowth f) (hfeed : 0 ≤ feedConc)
    (hdil : 0 < dilutionRate) (hrem : 0 < removalPartner) :
    boundaryGrowthProfile feedConc dilutionRate removalPartner f
        (dilutionRate * feedConc / removalPartner) = 0 := by
  rw [boundaryGrowthProfile_apply]
  have hd : dilutionRate ≠ 0 := hdil.ne'; have hr : removalPartner ≠ 0 := hrem.ne'
  have hsub : feedConc - (removalPartner / dilutionRate) *
      (dilutionRate * feedConc / removalPartner) = 0 := by field_simp; ring
  rw [hsub]; exact hf.zero_left (div_nonneg (mul_nonneg hdil.le hfeed) hrem.le)

/-- Continuity of `boundaryGrowthProfile` on `[0, D * S_in / D_partner]`. -/
theorem continuousOn_boundaryGrowthProfile (feedConc : ℝ) {dilutionRate removalPartner : ℝ}
    {f : ℝ × ℝ → ℝ} (hf : IsObligateMutualismGrowth f) (hdil : 0 < dilutionRate)
    (hrem : 0 < removalPartner) :
    ContinuousOn (boundaryGrowthProfile feedConc dilutionRate removalPartner f)
      (Icc 0 (dilutionRate * feedConc / removalPartner)) := by
  refine hf.continuousOn.comp (by fun_prop) fun x hx ↦ ⟨?_, hx.1⟩
  have hmul : removalPartner * x ≤ dilutionRate * feedConc := by
    linarith [(le_div_iff₀ hrem).mp hx.2]
  have hdiv : (removalPartner / dilutionRate) * x ≤ feedConc := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hdil]; linarith
  exact sub_nonneg.mpr hdiv

/-- Non-strict boundary threshold condition `D_self ≤ sup_{x ∈ [0, D * S_in / D_partner]} φ(x)`. -/
def HasBoundaryGrowthThreshold (feedConc dilutionRate removalSelf removalPartner : ℝ)
    (f : ℝ × ℝ → ℝ) : Prop :=
  removalSelf ≤ sSup (boundaryGrowthProfile feedConc dilutionRate removalPartner f ''
    Icc 0 (dilutionRate * feedConc / removalPartner))
theorem hasBoundaryGrowthThreshold_def (s d r₁ r₂ : ℝ) (f : ℝ × ℝ → ℝ) :
    HasBoundaryGrowthThreshold s d r₁ r₂ f =
      (r₁ ≤ sSup (boundaryGrowthProfile s d r₂ f '' Icc 0 (d * s / r₂))) := rfl
@[grind =] theorem hasBoundaryGrowthThreshold_iff {s d r₁ r₂ : ℝ} {f : ℝ × ℝ → ℝ} :
    HasBoundaryGrowthThreshold s d r₁ r₂ f ↔
      r₁ ≤ sSup (boundaryGrowthProfile s d r₂ f '' Icc 0 (d * s / r₂)) := Iff.rfl

/-- Strict boundary threshold condition `D_self < sup_{x ∈ [0, D * S_in / D_partner]} φ(x)`. -/
def HasStrictBoundaryGrowthThreshold (feedConc dilutionRate removalSelf removalPartner : ℝ)
    (f : ℝ × ℝ → ℝ) : Prop :=
  removalSelf < sSup (boundaryGrowthProfile feedConc dilutionRate removalPartner f ''
    Icc 0 (dilutionRate * feedConc / removalPartner))
theorem hasStrictBoundaryGrowthThreshold_def (s d r₁ r₂ : ℝ) (f : ℝ × ℝ → ℝ) :
    HasStrictBoundaryGrowthThreshold s d r₁ r₂ f =
      (r₁ < sSup (boundaryGrowthProfile s d r₂ f '' Icc 0 (d * s / r₂))) := rfl
@[grind =] theorem hasStrictBoundaryGrowthThreshold_iff {s d r₁ r₂ : ℝ} {f : ℝ × ℝ → ℝ} :
    HasStrictBoundaryGrowthThreshold s d r₁ r₂ f ↔
      r₁ < sSup (boundaryGrowthProfile s d r₂ f '' Icc 0 (d * s / r₂)) := Iff.rfl

/-- Hypothesis that `φ(x) = D_self` has at most two solutions in `(0, D * S_in / D_partner)`. -/
def HasAtMostTwoBoundaryRoots (feedConc dilutionRate removalSelf removalPartner : ℝ)
    (f : ℝ × ℝ → ℝ) : Prop :=
  ({x : ℝ | x ∈ Ioo 0 (dilutionRate * feedConc / removalPartner) ∧
      boundaryGrowthProfile feedConc dilutionRate removalPartner f x = removalSelf} :
    Set ℝ).encard ≤ (2 : ℕ∞)
theorem hasAtMostTwoBoundaryRoots_def (s d r₁ r₂ : ℝ) (f : ℝ × ℝ → ℝ) :
    HasAtMostTwoBoundaryRoots s d r₁ r₂ f =
      (({x : ℝ | x ∈ Ioo 0 (d * s / r₂) ∧
          boundaryGrowthProfile s d r₂ f x = r₁} : Set ℝ).encard ≤ (2 : ℕ∞)) := rfl
@[grind =] theorem hasAtMostTwoBoundaryRoots_iff {s d r₁ r₂ : ℝ} {f : ℝ × ℝ → ℝ} :
    HasAtMostTwoBoundaryRoots s d r₁ r₂ f ↔
      ({x : ℝ | x ∈ Ioo 0 (d * s / r₂) ∧
          boundaryGrowthProfile s d r₂ f x = r₁} : Set ℝ).encard ≤ (2 : ℕ∞) := Iff.rfl

/-! ### 4. Invariant Sets, Equilibria, Isoclines, Jacobian, and Routh–Hurwitz Polynomials -/

/-- Compact absorbing simplex `Ω = {u ∈ ℝ₊³ | S + x₁ + x₂ ≤ D * S_in / D_min}`. -/
noncomputable def chemostatAttractorSet (P : ChemostatParams) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {u ∈ nonnegOrthant (Fin 3) | totalMass u ≤ P.dilutionRate * P.feedConc / P.minRemovalRate}
theorem chemostatAttractorSet_def (P : ChemostatParams) : chemostatAttractorSet P =
    {u ∈ nonnegOrthant (Fin 3) |
      totalMass u ≤ P.dilutionRate * P.feedConc / P.minRemovalRate} := rfl
@[simp, grind =] theorem mem_chemostatAttractorSet_iff {P : ChemostatParams}
    {u : EuclideanSpace ℝ (Fin 3)} : u ∈ chemostatAttractorSet P ↔
      u ∈ nonnegOrthant (Fin 3) ∧
        totalMass u ≤ P.dilutionRate * P.feedConc / P.minRemovalRate := Iff.rfl

/-- Washout equilibrium `ℰ₀ = (S_in, 0, 0)` where both microbial species are extinct. -/
def washoutEquilibrium (P : ChemostatParams) : EuclideanSpace ℝ (Fin 3) :=
  chemostatVec P.feedConc 0 0
theorem washoutEquilibrium_def (P : ChemostatParams) :
    washoutEquilibrium P = chemostatVec P.feedConc 0 0 := rfl
@[simp, grind =] theorem washoutEquilibrium_apply_zero (P : ChemostatParams) :
    washoutEquilibrium P 0 = P.feedConc := rfl
@[simp, grind =] theorem washoutEquilibrium_apply_one (P : ChemostatParams) :
    washoutEquilibrium P 1 = 0 := rfl
@[simp, grind =] theorem washoutEquilibrium_apply_two (P : ChemostatParams) :
    washoutEquilibrium P 2 = 0 := rfl

/-- Nonnegative equilibrium state of `chemostatField P f₁ f₂`. -/
def IsChemostatEquilibrium (P : ChemostatParams) (f₁ f₂ : ℝ × ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) : Prop :=
  u ∈ nonnegOrthant (Fin 3) ∧ chemostatField P f₁ f₂ u = 0
theorem isChemostatEquilibrium_def (P : ChemostatParams) (f₁ f₂ : ℝ × ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) : IsChemostatEquilibrium P f₁ f₂ u =
      (u ∈ nonnegOrthant (Fin 3) ∧ chemostatField P f₁ f₂ u = 0) := rfl
@[grind =] theorem isChemostatEquilibrium_iff {P : ChemostatParams} {f₁ f₂ : ℝ × ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin 3)} : IsChemostatEquilibrium P f₁ f₂ u ↔
      u ∈ nonnegOrthant (Fin 3) ∧ chemostatField P f₁ f₂ u = 0 := Iff.rfl

/-- Positive coexistence equilibrium `(S*, x₁*, x₂*)` with all three coordinates positive. -/
def IsPositiveEquilibrium (P : ChemostatParams) (f₁ f₂ : ℝ × ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) : Prop :=
  0 < u 0 ∧ 0 < u 1 ∧ 0 < u 2 ∧ chemostatField P f₁ f₂ u = 0
theorem isPositiveEquilibrium_def (P : ChemostatParams) (f₁ f₂ : ℝ × ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) : IsPositiveEquilibrium P f₁ f₂ u =
      (0 < u 0 ∧ 0 < u 1 ∧ 0 < u 2 ∧ chemostatField P f₁ f₂ u = 0) := rfl
@[grind =] theorem isPositiveEquilibrium_iff {P : ChemostatParams} {f₁ f₂ : ℝ × ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin 3)} : IsPositiveEquilibrium P f₁ f₂ u ↔
      0 < u 0 ∧ 0 < u 1 ∧ 0 < u 2 ∧ chemostatField P f₁ f₂ u = 0 := Iff.rfl

/-- Planar feasible triangle `M = {(x₁, x₂) ∈ ℝ₊² | (D₁ / D) * x₁ + (D₂ / D) * x₂ ≤ S_in}`. -/
noncomputable def chemostatSimplexM (P : ChemostatParams) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧
    (P.removalRateOne / P.dilutionRate) * p.1 +
      (P.removalRateTwo / P.dilutionRate) * p.2 ≤ P.feedConc}
theorem chemostatSimplexM_def (P : ChemostatParams) :
    chemostatSimplexM P = {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧
      (P.removalRateOne / P.dilutionRate) * p.1 +
        (P.removalRateTwo / P.dilutionRate) * p.2 ≤ P.feedConc} := rfl
@[simp, grind =] theorem mem_chemostatSimplexM_iff {P : ChemostatParams} {p : ℝ × ℝ} :
    p ∈ chemostatSimplexM P ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 ∧
      (P.removalRateOne / P.dilutionRate) * p.1 +
        (P.removalRateTwo / P.dilutionRate) * p.2 ≤ P.feedConc := Iff.rfl

/-- Upper simplex boundary segment `δ = {(x₁, x₂) ∈ ℝ₊² | (D₁ / D) * x₁ + (D₂ / D) * x₂ = S_in}`. -/
noncomputable def chemostatBoundaryDelta (P : ChemostatParams) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧
    (P.removalRateOne / P.dilutionRate) * p.1 +
      (P.removalRateTwo / P.dilutionRate) * p.2 = P.feedConc}
theorem chemostatBoundaryDelta_def (P : ChemostatParams) :
    chemostatBoundaryDelta P = {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧
      (P.removalRateOne / P.dilutionRate) * p.1 +
        (P.removalRateTwo / P.dilutionRate) * p.2 = P.feedConc} := rfl
@[simp, grind =] theorem mem_chemostatBoundaryDelta_iff {P : ChemostatParams} {p : ℝ × ℝ} :
    p ∈ chemostatBoundaryDelta P ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 ∧
      (P.removalRateOne / P.dilutionRate) * p.1 +
        (P.removalRateTwo / P.dilutionRate) * p.2 = P.feedConc := Iff.rfl

/-- Explicit characterization of `interior (chemostatSimplexM P)` under `P.HasPosRates`. -/
theorem interior_chemostatSimplexM {P : ChemostatParams} (hP : P.HasPosRates) :
    interior (chemostatSimplexM P) =
      {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧
        (P.removalRateOne / P.dilutionRate) * p.1 +
          (P.removalRateTwo / P.dilutionRate) * p.2 < P.feedConc} := by
  let a := P.removalRateOne / P.dilutionRate; let b := P.removalRateTwo / P.dilutionRate
  have ha : 0 < a := div_pos hP.removalRateOne_pos hP.dilutionRate_pos
  have heq : chemostatSimplexM P =
      (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) ∩ {p : ℝ × ℝ | a * p.1 + b * p.2 ≤ P.feedConc} := by
    ext p
    simp only [chemostatSimplexM_def, mem_inter_iff, mem_prod, mem_Ici, mem_ofPred_eq, a, b,
      and_assoc]
  rw [heq, interior_inter, interior_prod_eq, interior_Ici]
  ext p; simp only [mem_inter_iff, mem_prod, mem_Ioi, mem_ofPred_eq, a, b]
  refine ⟨fun ⟨⟨hp1, hp2⟩, hp3⟩ ↦ ⟨hp1, hp2, ?_⟩, fun ⟨hp1, hp2, hp3⟩ ↦ ⟨⟨hp1, hp2⟩, ?_⟩⟩
  · obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp3)
    have hmem : (p.1 + ε / 2, p.2) ∈ ball p ε := by
      rw [mem_ball, Prod.dist_eq, max_lt_iff]; refine ⟨?_, by simpa using hε⟩
      simp only [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]; linarith
    have hle : a * (p.1 + ε / 2) + b * p.2 ≤ P.feedConc := hball hmem
    linarith [mul_pos ha (half_pos hε)]
  · exact mem_interior.mpr ⟨{q : ℝ × ℝ | a * q.1 + b * q.2 < P.feedConc},
      fun _ (hq : a * _ + b * _ < P.feedConc) ↦ hq.le,
      isOpen_lt (by fun_prop) continuous_const, hp3⟩

/-- Equilibrium substrate concentration `S* = S_in - (D₁ / D) * x₁ - (D₂ / D) * x₂`. -/
noncomputable def equilibriumSubstrate (P : ChemostatParams) (x₁ x₂ : ℝ) : ℝ :=
  P.feedConc - (P.removalRateOne / P.dilutionRate) * x₁ -
    (P.removalRateTwo / P.dilutionRate) * x₂

theorem equilibriumSubstrate_def (P : ChemostatParams) (x₁ x₂ : ℝ) :
    equilibriumSubstrate P x₁ x₂ = P.feedConc - (P.removalRateOne / P.dilutionRate) * x₁ -
      (P.removalRateTwo / P.dilutionRate) * x₂ := rfl

/-- Total canonical implicit first-isocline function `F₁(x₂)`, returning the unique root
`x₁ ∈ [0, (D * S_in - D₂ * x₂) / D₁)` of `f₁(equilibriumSubstrate P x₁ x₂, x₂) = D₁` when
`P.HasPosRates`, `x₂ ∈ (0, D * S_in / D₂)`, and such a root exists, and `0` otherwise. -/
noncomputable def isoclineFnOne (P : ChemostatParams) (f₁ : ℝ × ℝ → ℝ) (x₂ : ℝ) : ℝ :=
  sInf {x₁ : ℝ | P.HasPosRates ∧
    x₂ ∈ Ioo 0 (P.dilutionRate * P.feedConc / P.removalRateTwo) ∧
    x₁ ∈ Ico 0 ((P.dilutionRate * P.feedConc - P.removalRateTwo * x₂) / P.removalRateOne) ∧
    f₁ (equilibriumSubstrate P x₁ x₂, x₂) = P.removalRateOne}

theorem isoclineFnOne_def (P : ChemostatParams) (f₁ : ℝ × ℝ → ℝ) (x₂ : ℝ) :
    isoclineFnOne P f₁ x₂ = sInf {x₁ : ℝ | P.HasPosRates ∧
      x₂ ∈ Ioo 0 (P.dilutionRate * P.feedConc / P.removalRateTwo) ∧
      x₁ ∈ Ico 0 ((P.dilutionRate * P.feedConc - P.removalRateTwo * x₂) / P.removalRateOne) ∧
      f₁ (equilibriumSubstrate P x₁ x₂, x₂) = P.removalRateOne} := rfl

/-- Total canonical implicit second-isocline function `F₂(x₁)`, returning the unique root
`x₂ ∈ [0, (D * S_in - D₁ * x₁) / D₂)` of `f₂(equilibriumSubstrate P x₁ x₂, x₁) = D₂` when
`P.HasPosRates`, `x₁ ∈ (0, D * S_in / D₁)`, and such a root exists, and `0` otherwise. -/
noncomputable def isoclineFnTwo (P : ChemostatParams) (f₂ : ℝ × ℝ → ℝ) (x₁ : ℝ) : ℝ :=
  sInf {x₂ : ℝ | P.HasPosRates ∧
    x₁ ∈ Ioo 0 (P.dilutionRate * P.feedConc / P.removalRateOne) ∧
    x₂ ∈ Ico 0 ((P.dilutionRate * P.feedConc - P.removalRateOne * x₁) / P.removalRateTwo) ∧
    f₂ (equilibriumSubstrate P x₁ x₂, x₁) = P.removalRateTwo}

theorem isoclineFnTwo_def (P : ChemostatParams) (f₂ : ℝ × ℝ → ℝ) (x₁ : ℝ) :
    isoclineFnTwo P f₂ x₁ = sInf {x₂ : ℝ | P.HasPosRates ∧
      x₁ ∈ Ioo 0 (P.dilutionRate * P.feedConc / P.removalRateOne) ∧
      x₂ ∈ Ico 0 ((P.dilutionRate * P.feedConc - P.removalRateOne * x₁) / P.removalRateTwo) ∧
      f₂ (equilibriumSubstrate P x₁ x₂, x₁) = P.removalRateTwo} := rfl

/-- Planar graph `γ₁ = {(F₁(x₂), x₂) | x₂ ∈ s}` of `isoclineFnOne` over `s ⊆ ℝ`. -/
noncomputable def isoclineGraphOne (P : ChemostatParams) (f₁ : ℝ × ℝ → ℝ)
    (s : Set ℝ) : Set (ℝ × ℝ) := (fun x₂ ↦ (isoclineFnOne P f₁ x₂, x₂)) '' s

theorem isoclineGraphOne_def (P : ChemostatParams) (f₁ : ℝ × ℝ → ℝ) (s : Set ℝ) :
    isoclineGraphOne P f₁ s = (fun x₂ ↦ (isoclineFnOne P f₁ x₂, x₂)) '' s := rfl
@[simp, grind =] theorem mem_isoclineGraphOne_iff {P : ChemostatParams} {f₁ : ℝ × ℝ → ℝ}
    {s : Set ℝ} {p : ℝ × ℝ} :
    p ∈ isoclineGraphOne P f₁ s ↔ p.2 ∈ s ∧ p.1 = isoclineFnOne P f₁ p.2 := by
  rcases p with ⟨x₁, x₂⟩; simp only [isoclineGraphOne_def, mem_image, Prod.mk.injEq]
  exact ⟨fun ⟨y, hy, hx₁, hyx⟩ ↦ ⟨hyx ▸ hy, (hyx ▸ hx₁).symm⟩,
    fun ⟨hx₂, hx₁⟩ ↦ ⟨x₂, hx₂, hx₁.symm, rfl⟩⟩

/-- Planar graph `γ₂ = {(x₁, F₂(x₁)) | x₁ ∈ s}` of `isoclineFnTwo` over `s ⊆ ℝ`. -/
noncomputable def isoclineGraphTwo (P : ChemostatParams) (f₂ : ℝ × ℝ → ℝ)
    (s : Set ℝ) : Set (ℝ × ℝ) := (fun x₁ ↦ (x₁, isoclineFnTwo P f₂ x₁)) '' s

theorem isoclineGraphTwo_def (P : ChemostatParams) (f₂ : ℝ × ℝ → ℝ) (s : Set ℝ) :
    isoclineGraphTwo P f₂ s = (fun x₁ ↦ (x₁, isoclineFnTwo P f₂ x₁)) '' s := rfl
@[simp, grind =] theorem mem_isoclineGraphTwo_iff {P : ChemostatParams} {f₂ : ℝ × ℝ → ℝ}
    {s : Set ℝ} {p : ℝ × ℝ} :
    p ∈ isoclineGraphTwo P f₂ s ↔ p.1 ∈ s ∧ p.2 = isoclineFnTwo P f₂ p.1 := by
  rcases p with ⟨x₁, x₂⟩; simp only [isoclineGraphTwo_def, mem_image, Prod.mk.injEq]
  exact ⟨fun ⟨y, hy, hyx, hx₂⟩ ↦ ⟨hyx ▸ hy, (hyx ▸ hx₂).symm⟩,
    fun ⟨hx₁, hx₂⟩ ↦ ⟨x₁, hx₁, rfl, hx₂.symm⟩⟩

private theorem existsUnique_isocline_aux {feedConc dilutionRate remSelf remPartner xPartner : ℝ}
    {f : ℝ × ℝ → ℝ} (hf : IsObligateMutualismGrowth f) (hdil : 0 < dilutionRate)
    (hself : 0 < remSelf) (hpart : 0 < remPartner)
    (hx : xPartner ∈ Ioo 0 (dilutionRate * feedConc / remPartner))
    (hbound : remSelf ≤ boundaryGrowthProfile feedConc dilutionRate remPartner f xPartner) :
    ∃! xSelf : ℝ,
      xSelf ∈ Ico 0 ((dilutionRate * feedConc - remPartner * xPartner) / remSelf) ∧
        f (feedConc - (remSelf / dilutionRate) * xSelf - (remPartner / dilutionRate) * xPartner,
            xPartner) = remSelf := by
  let B := (dilutionRate * feedConc - remPartner * xPartner) / remSelf
  let sub : ℝ → ℝ := fun x ↦
    feedConc - (remSelf / dilutionRate) * x - (remPartner / dilutionRate) * xPartner
  let g : ℝ → ℝ := fun x ↦ f (sub x, xPartner)
  have hB_pos : 0 < B := div_pos (by linarith [(lt_div_iff₀ hpart).mp hx.2]) hself
  have hsub_eq (x : ℝ) : sub x = (remSelf / dilutionRate) * (B - x) := by
    have hd : dilutionRate ≠ 0 := hdil.ne'; have hs : remSelf ≠ 0 := hself.ne'
    dsimp [sub, B]; field_simp; ring
  have hratio_pos : 0 < remSelf / dilutionRate := div_pos hself hdil
  have hanti : StrictAntiOn g (Icc 0 B) := by
    intro a ha b hb hab
    have hsa : 0 ≤ sub a := by rw [hsub_eq]; exact mul_nonneg hratio_pos.le (sub_nonneg.mpr ha.2)
    have hsb : 0 ≤ sub b := by rw [hsub_eq]; exact mul_nonneg hratio_pos.le (sub_nonneg.mpr hb.2)
    have hslt : sub b < sub a := by
      rw [hsub_eq b, hsub_eq a]; exact mul_lt_mul_of_pos_left (sub_lt_sub_left hab B) hratio_pos
    exact hf.strictMonoOn_fst hx.1 hsb hsa hslt
  have hcont : ContinuousOn g (Icc 0 B) := by
    refine hf.continuousOn.comp (by fun_prop) fun x hxB ↦ ⟨?_, hx.1.le⟩
    rw [hsub_eq]; exact mul_nonneg hratio_pos.le (sub_nonneg.mpr hxB.2)
  have hg0 : g 0 = boundaryGrowthProfile feedConc dilutionRate remPartner f xPartner := by
    simp [g, sub, boundaryGrowthProfile_apply]
  have hgB : g B = 0 := by
    dsimp [g]; rw [hsub_eq B, sub_self, mul_zero]; exact hf.zero_left hx.1.le
  have hmem_Icc : remSelf ∈ Icc (g B) (g 0) := ⟨by rw [hgB]; exact hself.le, by rwa [hg0]⟩
  obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ := intermediate_value_Icc' hB_pos.le hcont hmem_Icc
  have hx₀_ne : x₀ ≠ B := fun hEq ↦ hself.ne (by rw [← hx₀_eq, hEq, hgB])
  refine ⟨x₀, ⟨⟨hx₀_mem.1, hx₀_mem.2.lt_of_ne hx₀_ne⟩, hx₀_eq⟩, fun y ⟨hy_mem, hy_eq⟩ ↦ ?_⟩
  exact hanti.injOn ⟨hy_mem.1, hy_mem.2.le⟩ hx₀_mem (hy_eq.trans hx₀_eq.symm)

/-- Existence and uniqueness specification for `isoclineFnOne`. -/
theorem isoclineFnOne_spec {P : ChemostatParams} (hP : P.HasPosRates) {f₁ : ℝ × ℝ → ℝ}
    (hf₁ : IsObligateMutualismGrowth f₁) {x₂ : ℝ}
    (hx₂ : x₂ ∈ Ioo 0 (P.dilutionRate * P.feedConc / P.removalRateTwo))
    (hbound : P.removalRateOne ≤
      boundaryGrowthProfile P.feedConc P.dilutionRate P.removalRateTwo f₁ x₂) :
    (isoclineFnOne P f₁ x₂ ∈
        Ico 0 ((P.dilutionRate * P.feedConc - P.removalRateTwo * x₂) / P.removalRateOne) ∧
      f₁ (equilibriumSubstrate P (isoclineFnOne P f₁ x₂) x₂, x₂) = P.removalRateOne) ∧
      ∀ x₁ ∈ Ico 0 ((P.dilutionRate * P.feedConc - P.removalRateTwo * x₂) / P.removalRateOne),
        f₁ (equilibriumSubstrate P x₁ x₂, x₂) = P.removalRateOne →
          x₁ = isoclineFnOne P f₁ x₂ := by
  obtain ⟨x₀, hx₀, huniq⟩ := existsUnique_isocline_aux hf₁ hP.dilutionRate_pos
    hP.removalRateOne_pos hP.removalRateTwo_pos hx₂ hbound
  have hset : {x₁ : ℝ | P.HasPosRates ∧
      x₂ ∈ Ioo 0 (P.dilutionRate * P.feedConc / P.removalRateTwo) ∧
      x₁ ∈ Ico 0 ((P.dilutionRate * P.feedConc - P.removalRateTwo * x₂) / P.removalRateOne) ∧
      f₁ (equilibriumSubstrate P x₁ x₂, x₂) = P.removalRateOne} = {x₀} :=
    Set.eq_singleton_iff_unique_mem.mpr
      ⟨⟨hP, hx₂, hx₀.1, hx₀.2⟩, fun y ⟨_, _, hy₁, hy₂⟩ ↦ huniq y ⟨hy₁, hy₂⟩⟩
  have heval : isoclineFnOne P f₁ x₂ = x₀ := by rw [isoclineFnOne_def, hset, csInf_singleton]
  rw [heval]; exact ⟨hx₀, fun x₁ hx₁_mem hx₁_eq ↦ huniq x₁ ⟨hx₁_mem, hx₁_eq⟩⟩

/-- Existence and uniqueness specification for `isoclineFnTwo`. -/
theorem isoclineFnTwo_spec {P : ChemostatParams} (hP : P.HasPosRates) {f₂ : ℝ × ℝ → ℝ}
    (hf₂ : IsObligateMutualismGrowth f₂) {x₁ : ℝ}
    (hx₁ : x₁ ∈ Ioo 0 (P.dilutionRate * P.feedConc / P.removalRateOne))
    (hbound : P.removalRateTwo ≤
      boundaryGrowthProfile P.feedConc P.dilutionRate P.removalRateOne f₂ x₁) :
    (isoclineFnTwo P f₂ x₁ ∈
        Ico 0 ((P.dilutionRate * P.feedConc - P.removalRateOne * x₁) / P.removalRateTwo) ∧
      f₂ (equilibriumSubstrate P x₁ (isoclineFnTwo P f₂ x₁), x₁) = P.removalRateTwo) ∧
      ∀ x₂ ∈ Ico 0 ((P.dilutionRate * P.feedConc - P.removalRateOne * x₁) / P.removalRateTwo),
        f₂ (equilibriumSubstrate P x₁ x₂, x₁) = P.removalRateTwo →
          x₂ = isoclineFnTwo P f₂ x₁ := by
  have heq_sub (x₂ : ℝ) : equilibriumSubstrate P x₁ x₂ =
      P.feedConc - (P.removalRateTwo / P.dilutionRate) * x₂ -
        (P.removalRateOne / P.dilutionRate) * x₁ := by rw [equilibriumSubstrate_def]; ring
  obtain ⟨x₀, hx₀, huniq⟩ := existsUnique_isocline_aux hf₂ hP.dilutionRate_pos
    hP.removalRateTwo_pos hP.removalRateOne_pos hx₁ hbound
  have hx₀' :
      x₀ ∈ Ico 0 ((P.dilutionRate * P.feedConc - P.removalRateOne * x₁) / P.removalRateTwo) ∧
        f₂ (equilibriumSubstrate P x₁ x₀, x₁) = P.removalRateTwo := by rwa [heq_sub]
  have hset : {x₂ : ℝ | P.HasPosRates ∧
      x₁ ∈ Ioo 0 (P.dilutionRate * P.feedConc / P.removalRateOne) ∧
      x₂ ∈ Ico 0 ((P.dilutionRate * P.feedConc - P.removalRateOne * x₁) / P.removalRateTwo) ∧
      f₂ (equilibriumSubstrate P x₁ x₂, x₁) = P.removalRateTwo} = {x₀} :=
    Set.eq_singleton_iff_unique_mem.mpr
      ⟨⟨hP, hx₁, hx₀'.1, hx₀'.2⟩, fun y ⟨_, _, hy₁, hy₂⟩ ↦ huniq y ⟨hy₁, by rwa [← heq_sub]⟩⟩
  have heval : isoclineFnTwo P f₂ x₁ = x₀ := by rw [isoclineFnTwo_def, hset, csInf_singleton]
  rw [heval]; exact ⟨hx₀', fun x₂ hx₂_mem hx₂_eq ↦ huniq x₂ ⟨hx₂_mem, by rwa [← heq_sub]⟩⟩

/-- Explicit `3 × 3` Jacobian matrix of `chemostatField P f₁ f₂` at a state `u`. -/
noncomputable def chemostatJacobian (P : ChemostatParams) (f₁ f₂ : ℝ × ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  let E := growthPartialS f₁ (u 0) (u 2); let F := growthPartialS f₂ (u 0) (u 1)
  let G := growthPartialPartner f₁ (u 0) (u 2); let H := growthPartialPartner f₂ (u 0) (u 1)
  Matrix.of fun (i j : Fin 3) ↦ match i, j with
    | 0, 0 => -P.dilutionRate - E * u 1 - F * u 2
    | 0, 1 => -f₁ (u 0, u 2) - H * u 2 | 0, 2 => -f₂ (u 0, u 1) - G * u 1
    | 1, 0 => E * u 1 | 1, 1 => f₁ (u 0, u 2) - P.removalRateOne | 1, 2 => G * u 1
    | 2, 0 => F * u 2 | 2, 1 => H * u 2 | 2, 2 => f₂ (u 0, u 1) - P.removalRateTwo

theorem chemostatJacobian_def (P : ChemostatParams) (f₁ f₂ : ℝ × ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) :
    chemostatJacobian P f₁ f₂ u =
      let E := growthPartialS f₁ (u 0) (u 2); let F := growthPartialS f₂ (u 0) (u 1)
      let G := growthPartialPartner f₁ (u 0) (u 2); let H := growthPartialPartner f₂ (u 0) (u 1)
      Matrix.of fun (i j : Fin 3) ↦ match i, j with
        | 0, 0 => -P.dilutionRate - E * u 1 - F * u 2
        | 0, 1 => -f₁ (u 0, u 2) - H * u 2 | 0, 2 => -f₂ (u 0, u 1) - G * u 1
        | 1, 0 => E * u 1 | 1, 1 => f₁ (u 0, u 2) - P.removalRateOne | 1, 2 => G * u 1
        | 2, 0 => F * u 2 | 2, 1 => H * u 2 | 2, 2 => f₂ (u 0, u 1) - P.removalRateTwo := rfl

section JacobianEntries

variable (P : ChemostatParams) (f₁ f₂ : ℝ × ℝ → ℝ) (u : EuclideanSpace ℝ (Fin 3))

@[simp, grind =] theorem chemostatJacobian_apply_zero_zero :
    chemostatJacobian P f₁ f₂ u 0 0 =
      -P.dilutionRate - growthPartialS f₁ (u 0) (u 2) * u 1 -
        growthPartialS f₂ (u 0) (u 1) * u 2 := rfl
@[simp, grind =] theorem chemostatJacobian_apply_zero_one :
    chemostatJacobian P f₁ f₂ u 0 1 =
      -f₁ (u 0, u 2) - growthPartialPartner f₂ (u 0) (u 1) * u 2 := rfl
@[simp, grind =] theorem chemostatJacobian_apply_zero_two :
    chemostatJacobian P f₁ f₂ u 0 2 =
      -f₂ (u 0, u 1) - growthPartialPartner f₁ (u 0) (u 2) * u 1 := rfl
@[simp, grind =] theorem chemostatJacobian_apply_one_zero :
    chemostatJacobian P f₁ f₂ u 1 0 = growthPartialS f₁ (u 0) (u 2) * u 1 := rfl
@[simp, grind =] theorem chemostatJacobian_apply_one_one :
    chemostatJacobian P f₁ f₂ u 1 1 = f₁ (u 0, u 2) - P.removalRateOne := rfl
@[simp, grind =] theorem chemostatJacobian_apply_one_two :
    chemostatJacobian P f₁ f₂ u 1 2 = growthPartialPartner f₁ (u 0) (u 2) * u 1 := rfl
@[simp, grind =] theorem chemostatJacobian_apply_two_zero :
    chemostatJacobian P f₁ f₂ u 2 0 = growthPartialS f₂ (u 0) (u 1) * u 2 := rfl
@[simp, grind =] theorem chemostatJacobian_apply_two_one :
    chemostatJacobian P f₁ f₂ u 2 1 = growthPartialPartner f₂ (u 0) (u 1) * u 2 := rfl
@[simp, grind =] theorem chemostatJacobian_apply_two_two :
    chemostatJacobian P f₁ f₂ u 2 2 = f₂ (u 0, u 1) - P.removalRateTwo := rfl

end JacobianEntries

/-- Fréchet derivative of `chemostatField P f₁ f₂` at any state `u` in `ODE.nonnegOrthant`
equals `Matrix.toEuclideanCLM (chemostatJacobian P f₁ f₂ u)`. -/
theorem hasFDerivAt_chemostatField (P : ChemostatParams) {f₁ f₂ : ℝ × ℝ → ℝ}
    (hf₁ : IsObligateMutualismGrowth f₁) (hf₂ : IsObligateMutualismGrowth f₂)
    {u : EuclideanSpace ℝ (Fin 3)} (hu : u ∈ nonnegOrthant (Fin 3)) :
    HasFDerivAt (chemostatField P f₁ f₂)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (chemostatJacobian P f₁ f₂ u)) u := by
  let p₀ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p₁ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let p₂ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 2
  have hp₀ : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) p₀ u := p₀.hasFDerivAt
  have hp₁ : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) p₁ u := p₁.hasFDerivAt
  have hp₂ : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) p₂ u := p₂.hasFDerivAt
  have hF₁ := (hasFDerivAt_of_contDiffAt (hf₁.contDiffAt (hu 0) (hu 2))).comp u (hp₀.prodMk hp₂)
  have hF₂ := (hasFDerivAt_of_contDiffAt (hf₂.contDiffAt (hu 0) (hu 1))).comp u (hp₀.prodMk hp₁)
  have hc₀ :=
    (((hasFDerivAt_const P.feedConc u).sub hp₀).const_mul P.dilutionRate).sub (hF₁.mul hp₁)
      |>.sub (hF₂.mul hp₂)
  have hc₁ := (hF₁.sub (hasFDerivAt_const P.removalRateOne u)).mul hp₁
  have hc₂ := (hF₂.sub (hasFDerivAt_const P.removalRateTwo u)).mul hp₂
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)
  let A := Matrix.toEuclideanCLM (𝕜 := ℝ) (chemostatJacobian P f₁ f₂ u)
  let L : Fin 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    fun i ↦ ContinuousLinearMap.proj i ∘L (e.toContinuousLinearMap ∘L A)
  have hpi : HasFDerivAt (fun v i ↦ e (chemostatField P f₁ f₂ v) i) (ContinuousLinearMap.pi L) u :=
    hasFDerivAt_pi.mpr fun i ↦ by
      fin_cases i
      · exact hc₀.congr_fderiv (ContinuousLinearMap.ext fun w ↦ by
          simp [L, e, A, p₀, p₁, p₂, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring)
      · exact hc₁.congr_fderiv (ContinuousLinearMap.ext fun w ↦ by
          simp [L, e, A, p₀, p₁, p₂, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring)
      · exact hc₂.congr_fderiv (ContinuousLinearMap.ext fun w ↦ by
          simp [L, e, A, p₀, p₁, p₂, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring)
  have hcomp := e.symm.toContinuousLinearMap.hasFDerivAt.comp u hpi
  have hfun : (e.symm.toContinuousLinearMap ∘ fun v i ↦ e (chemostatField P f₁ f₂ v) i) =
      chemostatField P f₁ f₂ := by ext v i; simp [e]
  have hop : e.symm.toContinuousLinearMap ∘L ContinuousLinearMap.pi L = A := by ext v i; simp [L, e]
  rwa [hfun, hop] at hcomp

section RouthCoeffs

variable (P : ChemostatParams) (f₁ f₂ : ℝ × ℝ → ℝ) (u : EuclideanSpace ℝ (Fin 3))

/-- First Routh–Hurwitz coefficient `c₁ = D + E * x₁ + F * x₂` at state `u`. -/
noncomputable def routhCoeffOne : ℝ :=
  P.dilutionRate + growthPartialS f₁ (u 0) (u 2) * u 1 + growthPartialS f₂ (u 0) (u 1) * u 2
theorem routhCoeffOne_def : routhCoeffOne P f₁ f₂ u =
    P.dilutionRate + growthPartialS f₁ (u 0) (u 2) * u 1 +
      growthPartialS f₂ (u 0) (u 1) * u 2 := rfl

/-- Second Routh–Hurwitz coefficient `c₂ = D₁ * E * x₁ + D₂ * F * x₂ + (F*G + E*H - G*H) * x₁ * x₂`
at state `u`. -/
noncomputable def routhCoeffTwo : ℝ :=
  let E := growthPartialS f₁ (u 0) (u 2); let F := growthPartialS f₂ (u 0) (u 1)
  let G := growthPartialPartner f₁ (u 0) (u 2); let H := growthPartialPartner f₂ (u 0) (u 1)
  P.removalRateOne * E * u 1 + P.removalRateTwo * F * u 2 + (F * G + E * H - G * H) * u 1 * u 2
theorem routhCoeffTwo_def : routhCoeffTwo P f₁ f₂ u =
    let E := growthPartialS f₁ (u 0) (u 2); let F := growthPartialS f₂ (u 0) (u 1)
    let G := growthPartialPartner f₁ (u 0) (u 2); let H := growthPartialPartner f₂ (u 0) (u 1)
    P.removalRateOne * E * u 1 + P.removalRateTwo * F * u 2 +
      (F * G + E * H - G * H) * u 1 * u 2 := rfl

/-- Third Routh–Hurwitz coefficient `c₃ = (D₁ * F * G + D₂ * E * H - D * G * H) * x₁ * x₂` at
state `u`. -/
noncomputable def routhCoeffThree : ℝ :=
  let E := growthPartialS f₁ (u 0) (u 2); let F := growthPartialS f₂ (u 0) (u 1)
  let G := growthPartialPartner f₁ (u 0) (u 2); let H := growthPartialPartner f₂ (u 0) (u 1)
  (P.removalRateOne * F * G + P.removalRateTwo * E * H - P.dilutionRate * G * H) * u 1 * u 2
theorem routhCoeffThree_def : routhCoeffThree P f₁ f₂ u =
    let E := growthPartialS f₁ (u 0) (u 2); let F := growthPartialS f₂ (u 0) (u 1)
    let G := growthPartialPartner f₁ (u 0) (u 2); let H := growthPartialPartner f₂ (u 0) (u 1)
    (P.removalRateOne * F * G + P.removalRateTwo * E * H - P.dilutionRate * G * H) *
      u 1 * u 2 := rfl

/-- Fourth Routh–Hurwitz determinant `c₄ = c₁ * c₂ - c₃`. -/
noncomputable def routhCoeffFour : ℝ :=
  routhCoeffOne P f₁ f₂ u * routhCoeffTwo P f₁ f₂ u - routhCoeffThree P f₁ f₂ u
theorem routhCoeffFour_def : routhCoeffFour P f₁ f₂ u =
    routhCoeffOne P f₁ f₂ u * routhCoeffTwo P f₁ f₂ u - routhCoeffThree P f₁ f₂ u := rfl

/-- Expanded polynomial identity for `routhCoeffFour` in terms of `E, F, G, H` and `x₁, x₂`. -/
theorem routhCoeffFour_expanded_eq :
    routhCoeffFour P f₁ f₂ u =
      let E := growthPartialS f₁ (u 0) (u 2); let F := growthPartialS f₂ (u 0) (u 1)
      let G := growthPartialPartner f₁ (u 0) (u 2); let H := growthPartialPartner f₂ (u 0) (u 1)
      P.removalRateOne * E ^ 2 * u 1 ^ 2 + P.removalRateTwo * F ^ 2 * u 2 ^ 2 +
        P.dilutionRate * P.removalRateOne * E * u 1 +
        P.dilutionRate * P.removalRateTwo * F * u 2 +
        ((P.removalRateOne + P.removalRateTwo) * E * F +
          (P.dilutionRate - P.removalRateOne) * F * G +
          (P.dilutionRate - P.removalRateTwo) * E * H) * u 1 * u 2 +
        (F * G + E * H - G * H) * (E * u 1 ^ 2 * u 2 + F * u 1 * u 2 ^ 2) := by
  simp only [routhCoeffFour_def, routhCoeffOne_def, routhCoeffTwo_def, routhCoeffThree_def]; ring

end RouthCoeffs

/-! ### 5. Monod-Mutualism Growth Functions and Simulation Parameters -/

/-- Specific Monod-mutualism growth function `f(S, x) = (m * S / (k + S)) * (x / (l + x))`. -/
noncomputable def monodMutualismGrowth (m k l : ℝ) (p : ℝ × ℝ) : ℝ :=
  (m * p.1 / (k + p.1)) * (p.2 / (l + p.2))
theorem monodMutualismGrowth_def (m k l : ℝ) (p : ℝ × ℝ) :
    monodMutualismGrowth m k l p = (m * p.1 / (k + p.1)) * (p.2 / (l + p.2)) := rfl
@[simp, grind =] theorem monodMutualismGrowth_apply (m k l : ℝ) (p : ℝ × ℝ) :
    monodMutualismGrowth m k l p = (m * p.1 / (k + p.1)) * (p.2 / (l + p.2)) := rfl

/-- Benchmark Monod-mutualism growth function `f₁` (`m₁ = 4`, `K₁ = 1 / 5`, `L₁ = 3 / 10`). -/
noncomputable def paperGrowthOne : ℝ × ℝ → ℝ := monodMutualismGrowth 4 (1 / 5) (3 / 10)
theorem paperGrowthOne_def : paperGrowthOne = monodMutualismGrowth 4 (1 / 5) (3 / 10) := rfl
@[simp, grind =] theorem paperGrowthOne_apply (p : ℝ × ℝ) :
    paperGrowthOne p = (4 * p.1 / (1 / 5 + p.1)) * (p.2 / (3 / 10 + p.2)) := rfl

/-- Benchmark Monod-mutualism growth function `f₂` (`m₂ = 4`, `K₂ = 1 / 10`, `L₂ = 1 / 5`). -/
noncomputable def paperGrowthTwo : ℝ × ℝ → ℝ := monodMutualismGrowth 4 (1 / 10) (1 / 5)
theorem paperGrowthTwo_def : paperGrowthTwo = monodMutualismGrowth 4 (1 / 10) (1 / 5) := rfl
@[simp, grind =] theorem paperGrowthTwo_apply (p : ℝ × ℝ) :
    paperGrowthTwo p = (4 * p.1 / (1 / 10 + p.1)) * (p.2 / (1 / 5 + p.2)) := rfl

/-- Benchmark operating parameters with positive mortality (`α₁ = α₂ = 1`, `a₁ = 4 / 5`,
`a₂ = 3 / 2`, so `D₁ = D + 4 / 5` and `D₂ = D + 3 / 2`). -/
noncomputable def paperMortalityParams (feedConc dilutionRate : ℝ) : ChemostatParams :=
  ChemostatParams.ofRemovalParams feedConc dilutionRate 1 1 (4 / 5) (3 / 2)

section PaperParams
variable (s d : ℝ)
theorem paperMortalityParams_def :
    paperMortalityParams s d = ChemostatParams.ofRemovalParams s d 1 1 (4 / 5) (3 / 2) := rfl
@[simp, grind =] theorem paperMortalityParams_feedConc :
    (paperMortalityParams s d).feedConc = s := rfl
@[simp, grind =] theorem paperMortalityParams_dilutionRate :
    (paperMortalityParams s d).dilutionRate = d := rfl
@[simp, grind =] theorem paperMortalityParams_removalRateOne :
    (paperMortalityParams s d).removalRateOne = d + 4 / 5 := by simp [paperMortalityParams_def]
@[simp, grind =] theorem paperMortalityParams_removalRateTwo :
    (paperMortalityParams s d).removalRateTwo = d + 3 / 2 := by simp [paperMortalityParams_def]
end PaperParams

/-- Benchmark operating parameters without mortality (`α₁ = α₂ = 1`, `a₁ = a₂ = 0`, so
`D₁ = D₂ = D`). -/
def paperNoMortalityParams (feedConc dilutionRate : ℝ) : ChemostatParams :=
  ChemostatParams.noMortality feedConc dilutionRate

section PaperNoMortParams
variable (s d : ℝ)
theorem paperNoMortalityParams_def :
    paperNoMortalityParams s d = ChemostatParams.noMortality s d := rfl
@[simp, grind =] theorem paperNoMortalityParams_feedConc :
    (paperNoMortalityParams s d).feedConc = s := rfl
@[simp, grind =] theorem paperNoMortalityParams_dilutionRate :
    (paperNoMortalityParams s d).dilutionRate = d := rfl
@[simp, grind =] theorem paperNoMortalityParams_removalRateOne :
    (paperNoMortalityParams s d).removalRateOne = d := rfl
@[simp, grind =] theorem paperNoMortalityParams_removalRateTwo :
    (paperNoMortalityParams s d).removalRateTwo = d := rfl
end PaperNoMortParams

end Papers.arxiv_2603_11002
