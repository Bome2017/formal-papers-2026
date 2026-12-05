module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huaning Liu, Gokce Dayanikli, "Modeling
   Epidemic Spread with Strategic Vaccination and Socialization: a Mean Field Game Analysis",
   arXiv:2604.22946, https://arxiv.org/abs/2604.22946. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Compartmental
public import PaperLib.Probability.MarkovProcess.RateEvolution
public import Mathlib.Topology.Order.Cadlag

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Order.ProjIcc

/-!
# Epidemic Mean Field Game Model, CTMC Generators, Costs, and Equilibrium Definitions

Canonical carrier types, continuous-time Markov chain (CTMC) transition-rate generators bridged to
`Matrix.IsMarkovGenerator` and `Matrix.markovFlow`, running/total/value cost functionals,
mean-field Nash equilibrium (`IsMFNE`), full/clamped/sub-FBODE solution predicates, model
regularity (`ModelRegularity`), and paper-calibrated benchmark parameter instances
(`tableOneSinglePopSIR`, `tableTwoMultiPopSIR`).

## Main declarations

All public declarations live in `namespace Papers.arxiv_2604_22946`:

- **State space and game parameters**: `EpidemicState`, `MultiPopSIR`, `ModelRegularity`.
- **Admissible controls and measurability**: `MeasurableControl`, `EpidemicControl`,
  `EpidemicControl.toMeasurableControl`, `EpidemicControl.ofContinuous`,
  `EpidemicControl.ofThresholdJump`, `EpidemicControl.ofContinuousUpperCut`.
- **CTMC generator and Markov state flows**: `epidemicMatrix`, `isMarkovGenerator_epidemicMatrix`,
  `agentGenerator`, `isLocallyIntegrableGenerator_agentGenerator`, `repGenerator`,
  `isLocallyIntegrableGenerator_repGenerator`, `controlledStateFlow`,
  `controlledStateFlow_mem_simplex`.
- **Running costs, value functions, and MFNE**: `runningCost`, `runningCost_bound`,
  `meanFieldAggregate`, `costFrom`, `totalCost`, `valueFunction`, `IsMFNE`.
- **FBODE solution predicates**: `unclampedOptAlpha`, `clampedOptAlpha`, `optVac`,
  `IsFBODESolution`, `IsClampedFBODESolution`, `IsSubFBODESolution`.
- **Benchmarks**: `tableOneSinglePopSIR`, `tableTwoMultiPopSIR`,
  `modelRegularity_tableOneSinglePopSIR`, `modelRegularity_tableTwoMultiPopSIR`.

## Source correspondence

Anchored to `main_bb_arxiv.tex` (`arXiv:2604.22946`):
- Section 2.1–2.2 (lines 240–294): `EpidemicState`, `MultiPopSIR`, `EpidemicControl`,
  `epidemicMatrix`, `meanFieldAggregate`, `totalCost`, `valueFunction`, `runningCost`.
- Definition 2.1 (lines 271–275): `IsMFNE`.
- Theorem 2.2 (lines 305–331): `unclampedOptAlpha`, `clampedOptAlpha`, `optVac`,
  `IsFBODESolution`, `IsClampedFBODESolution`.
- Assumption 2.3 (`\label{assu:model_regularity}`, lines 353–357): `ModelRegularity`.
- Section 2.3 (lines 424–444): `IsSubFBODESolution`.
- Section 4 Tables 1–3 (lines 611–640, 704–744): `tableOneSinglePopSIR`, `tableTwoMultiPopSIR`.

## Formalization Notes

None (discrepancies between unclamped `(311)` and constrained `[0, 1]` admissibility are analyzed
with explicit counterexamples in `UnclampedCounterexample.lean`).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2604_22946

/-! ### Finite Epidemic State Space -/

section StateSpace

/-- The three SIR epidemic health compartments: Susceptible (`S`), Infected (`I`), and
Recovered (`R`). -/
inductive EpidemicState : Type where
  | S : EpidemicState
  | I : EpidemicState
  | R : EpidemicState
  deriving DecidableEq, Inhabited

/-- Canonical equivalence between `EpidemicState` and `Fin 3`. -/
def epidemicStateEquivFinThree : EpidemicState ≃ Fin 3 where
  toFun
    | .S => 0
    | .I => 1
    | .R => 2
  invFun
    | ⟨0, _⟩ => .S
    | ⟨1, _⟩ => .I
    | ⟨2, _⟩ => .R
  left_inv e := by cases e <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype EpidemicState :=
  Fintype.ofEquiv (Fin 3) epidemicStateEquivFinThree.symm

@[simp, grind =]
theorem fintype_card_epidemicState : Fintype.card EpidemicState = 3 :=
  Fintype.card_congr epidemicStateEquivFinThree

/-- Expanding a sum over `EpidemicState` into its three components `S`, `I`, `R`. -/
@[simp, grind =]
theorem sum_epidemicState {M : Type*} [AddCommMonoid M] (f : EpidemicState → M) :
    (∑ e : EpidemicState, f e) = f .S + f .I + f .R := by
  have heq : (∑ e : EpidemicState, f e) = ∑ i : Fin 3, f (epidemicStateEquivFinThree.symm i) :=
    Fintype.sum_equiv epidemicStateEquivFinThree _ _ fun e ↦ by simp
  rw [heq, Fin.sum_univ_three]
  rfl

/-- Unfolding `∀ e : EpidemicState, P e` into the three explicit states `S`, `I`, `R`. -/
@[simp]
theorem forall_epidemicState_iff {P : EpidemicState → Prop} :
    (∀ e : EpidemicState, P e) ↔ P .S ∧ P .I ∧ P .R :=
  ⟨fun h ↦ ⟨h .S, h .I, h .R⟩, fun h e ↦ by cases e <;> [exact h.1; exact h.2.1; exact h.2.2]⟩

/-- Unfolding `∃ e : EpidemicState, P e` into the three explicit states `S`, `I`, `R`. -/
theorem exists_epidemicState_iff {P : EpidemicState → Prop} :
    (∃ e : EpidemicState, P e) ↔ P .S ∨ P .I ∨ P .R :=
  ⟨fun ⟨e, he⟩ ↦ by
      cases e <;> [exact Or.inl he; exact Or.inr (Or.inl he); exact Or.inr (Or.inr he)],
    fun h ↦ by
      rcases h with hS | hI | hR <;> [exact ⟨.S, hS⟩; exact ⟨.I, hI⟩; exact ⟨.R, hR⟩]⟩

/-- The state-space simplex `Δ_E = {p ∈ ℝ_+^E | ∑ e, p e = 1}` in
`EuclideanSpace ℝ EpidemicState`. -/
abbrev epidemicSimplex : Set (EuclideanSpace ℝ EpidemicState) :=
  ODE.massSimplex EpidemicState 1

end StateSpace

/-! ### Multi-Population SIR Mean Field Game Parameters -/

section GameParameters

/-- Parameter specification for the `K`-group continuous-time SIR mean field game with strategic
socialization and vaccination controls on `[0, horizon]`. -/
structure MultiPopSIR (K : ℕ) where
  /-- Finite time horizon `T > 0`. -/
  horizon : ℝ
  horizon_pos : 0 < horizon
  /-- Population share `m^k > 0` of group `k`, summing to `1`. -/
  groupMass : Fin K → ℝ
  groupMass_pos : ∀ k, 0 < groupMass k
  groupMass_sum : ∑ k, groupMass k = 1
  /-- Base transmission rate `β^k > 0` of group `k`. -/
  transmissionRate : Fin K → ℝ
  transmissionRate_pos : ∀ k, 0 < transmissionRate k
  /-- Vaccination efficacy rate `κ^k > 0` of group `k`. -/
  vaccineEfficacy : Fin K → ℝ
  vaccineEfficacy_pos : ∀ k, 0 < vaccineEfficacy k
  /-- Recovery rate `γ^k > 0` of group `k`. -/
  recoveryRate : Fin K → ℝ
  recoveryRate_pos : ∀ k, 0 < recoveryRate k
  /-- Policy-deviation cost weight `c_λ^k > 0` in state `S`. -/
  socialCost : Fin K → ℝ
  socialCost_pos : ∀ k, 0 < socialCost k
  /-- Linear vaccination cost coefficient `c_ν^k > 0` in state `S`. -/
  vaccineCost : Fin K → ℝ
  vaccineCost_pos : ∀ k, 0 < vaccineCost k
  /-- Per-unit-time infection cost `c_I^k > 0` in state `I`. -/
  infectionCost : Fin K → ℝ
  infectionCost_pos : ∀ k, 0 < infectionCost k
  /-- Inter-group contact matrix entries `w(k, l) ∈ [0, 1]`. -/
  connectivity : Fin K → Fin K → ℝ
  connectivity_mem_Icc : ∀ k l, connectivity k l ∈ Set.Icc (0 : ℝ) 1
  /-- Exogenous social-distancing guidelines `λ_t^{k, e} ∈ (0, 1]`, continuous on `[0, T]`. -/
  guideline : Fin K → EpidemicState → ℝ → ℝ
  guideline_mem_Ioc : ∀ k e t, t ∈ Set.Icc (0 : ℝ) horizon → guideline k e t ∈ Set.Ioc (0 : ℝ) 1
  guideline_continuousOn : ∀ k e, ContinuousOn (guideline k e) (Set.Icc (0 : ℝ) horizon)
  /-- Initial state distribution `π_0^k ∈ Δ_E` for each group `k`. -/
  initDist : Fin K → EuclideanSpace ℝ EpidemicState
  initDist_mem_simplex : ∀ k, initDist k ∈ epidemicSimplex

namespace MultiPopSIR

/-- Because `∑ k : Fin K, G.groupMass k = 1`, the number of population groups `K` is positive. -/
theorem groups_pos {K : ℕ} (G : MultiPopSIR K) : 0 < K := by
  by_contra h
  have hK0 : K = 0 := Nat.eq_zero_of_not_pos h
  subst hK0
  have hs := G.groupMass_sum
  simp at hs

/-- Nonzero group count derived from `G.groupMass_sum = 1`. -/
theorem neZero_groups {K : ℕ} (G : MultiPopSIR K) : NeZero K :=
  ⟨G.groups_pos.ne'⟩

/-- Nonempty group index type derived from `G.groupMass_sum = 1`. -/
theorem nonempty_groups {K : ℕ} (G : MultiPopSIR K) : Nonempty (Fin K) :=
  ⟨⟨0, G.groups_pos⟩⟩

/-- Each group mass lies in `(0, 1]`. -/
theorem groupMass_le_one {K : ℕ} (G : MultiPopSIR K) (k : Fin K) : G.groupMass k ≤ 1 := by
  rw [← G.groupMass_sum]
  exact Finset.single_le_sum (fun j _ ↦ (G.groupMass_pos j).le) (Finset.mem_univ k)

/-- Upper bound constant `W̄ = max_{k, l} w(k, l) * m^l` appearing in aggregate bounds. -/
noncomputable def maxWeightedConnectivity {K : ℕ} (G : MultiPopSIR K) : ℝ :=
  let _ : Nonempty (Fin K) := G.nonempty_groups
  Finset.univ.sup' Finset.univ_nonempty fun k ↦
    Finset.univ.sup' Finset.univ_nonempty fun l ↦ G.connectivity k l * G.groupMass l

theorem maxWeightedConnectivity_nonneg {K : ℕ} (G : MultiPopSIR K) :
    0 ≤ G.maxWeightedConnectivity := by
  let _ : Nonempty (Fin K) := G.nonempty_groups
  obtain ⟨k₀⟩ := G.nonempty_groups
  refine le_trans (mul_nonneg (G.connectivity_mem_Icc k₀ k₀).1 (G.groupMass_pos k₀).le) ?_
  have h1 : G.connectivity k₀ k₀ * G.groupMass k₀ ≤
      Finset.univ.sup' Finset.univ_nonempty (fun l ↦ G.connectivity k₀ l * G.groupMass l) :=
    Finset.le_sup' (fun l ↦ G.connectivity k₀ l * G.groupMass l) (Finset.mem_univ k₀)
  have h2 : Finset.univ.sup' Finset.univ_nonempty (fun l ↦ G.connectivity k₀ l * G.groupMass l) ≤
      G.maxWeightedConnectivity :=
    Finset.le_sup' (fun k ↦
      Finset.univ.sup' Finset.univ_nonempty (fun l ↦ G.connectivity k l * G.groupMass l))
      (Finset.mem_univ k₀)
  exact h1.trans h2

theorem mul_groupMass_le_maxWeightedConnectivity {K : ℕ} (G : MultiPopSIR K) (k l : Fin K) :
    G.connectivity k l * G.groupMass l ≤ G.maxWeightedConnectivity := by
  let _ : Nonempty (Fin K) := G.nonempty_groups
  have h1 : G.connectivity k l * G.groupMass l ≤
      Finset.univ.sup' Finset.univ_nonempty (fun j ↦ G.connectivity k j * G.groupMass j) :=
    Finset.le_sup' (fun j ↦ G.connectivity k j * G.groupMass j) (Finset.mem_univ l)
  have h2 : Finset.univ.sup' Finset.univ_nonempty (fun j ↦ G.connectivity k j * G.groupMass j) ≤
      G.maxWeightedConnectivity :=
    Finset.le_sup' (fun i ↦
      Finset.univ.sup' Finset.univ_nonempty (fun j ↦ G.connectivity i j * G.groupMass j))
      (Finset.mem_univ k)
  exact h1.trans h2

/-- Upper bound constant `Z̄ = max_k ∑_l w(k, l) * m^l` on the aggregate vector. -/
noncomputable def maxAggregateBound {K : ℕ} (G : MultiPopSIR K) : ℝ :=
  let _ : Nonempty (Fin K) := G.nonempty_groups
  Finset.univ.sup' Finset.univ_nonempty fun k ↦ ∑ l, G.connectivity k l * G.groupMass l

theorem sum_connectivity_mul_le_maxAggregateBound {K : ℕ} (G : MultiPopSIR K) (k : Fin K) :
    (∑ l, G.connectivity k l * G.groupMass l) ≤ G.maxAggregateBound := by
  let _ : Nonempty (Fin K) := G.nonempty_groups
  exact Finset.le_sup' (fun j ↦ ∑ l, G.connectivity j l * G.groupMass l) (Finset.mem_univ k)

theorem maxAggregateBound_nonneg {K : ℕ} (G : MultiPopSIR K) : 0 ≤ G.maxAggregateBound := by
  obtain ⟨k₀⟩ := G.nonempty_groups
  exact le_trans
    (Finset.sum_nonneg fun l _ ↦ mul_nonneg (G.connectivity_mem_Icc k₀ l).1 (G.groupMass_pos l).le)
    (G.sum_connectivity_mul_le_maxAggregateBound k₀)

/-- Uniform upper bound `c̄ = max_k max {c_ν^k, c_I^k, c_λ^k}` on cost coefficients. -/
noncomputable def maxCostCoeff {K : ℕ} (G : MultiPopSIR K) : ℝ :=
  let _ : Nonempty (Fin K) := G.nonempty_groups
  Finset.univ.sup' Finset.univ_nonempty fun k ↦
    max (G.vaccineCost k) (max (G.infectionCost k) (G.socialCost k))

private lemma costTriple_le_maxCostCoeff {K : ℕ} (G : MultiPopSIR K) (k : Fin K) :
    max (G.vaccineCost k) (max (G.infectionCost k) (G.socialCost k)) ≤ G.maxCostCoeff := by
  let _ : Nonempty (Fin K) := G.nonempty_groups
  exact Finset.le_sup'
    (fun j ↦ max (G.vaccineCost j) (max (G.infectionCost j) (G.socialCost j)))
    (Finset.mem_univ k)

theorem maxCostCoeff_pos {K : ℕ} (G : MultiPopSIR K) : 0 < G.maxCostCoeff := by
  obtain ⟨k₀⟩ := G.nonempty_groups
  exact lt_of_lt_of_le (lt_max_iff.mpr (Or.inl (G.vaccineCost_pos k₀)))
    (G.costTriple_le_maxCostCoeff k₀)

theorem vaccineCost_le_maxCostCoeff {K : ℕ} (G : MultiPopSIR K) (k : Fin K) :
    G.vaccineCost k ≤ G.maxCostCoeff :=
  le_trans (le_max_left _ _) (G.costTriple_le_maxCostCoeff k)

theorem infectionCost_le_maxCostCoeff {K : ℕ} (G : MultiPopSIR K) (k : Fin K) :
    G.infectionCost k ≤ G.maxCostCoeff :=
  le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (G.costTriple_le_maxCostCoeff k)

theorem socialCost_le_maxCostCoeff {K : ℕ} (G : MultiPopSIR K) (k : Fin K) :
    G.socialCost k ≤ G.maxCostCoeff :=
  le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (G.costTriple_le_maxCostCoeff k)

/-- Uniform lower bound `c̲ = min_k min {c_ν^k, c_I^k, c_λ^k} > 0` on cost coefficients. -/
noncomputable def minCostCoeff {K : ℕ} (G : MultiPopSIR K) : ℝ :=
  let _ : Nonempty (Fin K) := G.nonempty_groups
  Finset.univ.inf' Finset.univ_nonempty fun k ↦
    min (G.vaccineCost k) (min (G.infectionCost k) (G.socialCost k))

theorem minCostCoeff_pos {K : ℕ} (G : MultiPopSIR K) : 0 < G.minCostCoeff := by
  let _ : Nonempty (Fin K) := G.nonempty_groups
  rw [minCostCoeff, Finset.lt_inf'_iff]
  intro k _
  exact lt_min (G.vaccineCost_pos k) (lt_min (G.infectionCost_pos k) (G.socialCost_pos k))

theorem minCostCoeff_le_socialCost {K : ℕ} (G : MultiPopSIR K) (k : Fin K) :
    G.minCostCoeff ≤ G.socialCost k := by
  let _ : Nonempty (Fin K) := G.nonempty_groups
  have h1 := Finset.inf'_le (f := fun j ↦
    min (G.vaccineCost j) (min (G.infectionCost j) (G.socialCost j))) (Finset.mem_univ k)
  exact le_trans h1 (le_trans (min_le_right _ _) (min_le_right _ _))

/-- Uniform upper bound `β̄ = max_k β^k`. -/
noncomputable def maxTransmissionRate {K : ℕ} (G : MultiPopSIR K) : ℝ :=
  let _ : Nonempty (Fin K) := G.nonempty_groups
  Finset.univ.sup' Finset.univ_nonempty G.transmissionRate

theorem transmissionRate_le_max {K : ℕ} (G : MultiPopSIR K) (k : Fin K) :
    G.transmissionRate k ≤ G.maxTransmissionRate := by
  let _ : Nonempty (Fin K) := G.nonempty_groups
  exact Finset.le_sup' G.transmissionRate (Finset.mem_univ k)

theorem maxTransmissionRate_pos {K : ℕ} (G : MultiPopSIR K) : 0 < G.maxTransmissionRate := by
  obtain ⟨k₀⟩ := G.nonempty_groups
  exact lt_of_lt_of_le (G.transmissionRate_pos k₀) (G.transmissionRate_le_max k₀)

/-- Uniform upper bound `κ̄ = max_k κ^k`. -/
noncomputable def maxVaccineEfficacy {K : ℕ} (G : MultiPopSIR K) : ℝ :=
  let _ : Nonempty (Fin K) := G.nonempty_groups
  Finset.univ.sup' Finset.univ_nonempty G.vaccineEfficacy

theorem vaccineEfficacy_le_max {K : ℕ} (G : MultiPopSIR K) (k : Fin K) :
    G.vaccineEfficacy k ≤ G.maxVaccineEfficacy := by
  let _ : Nonempty (Fin K) := G.nonempty_groups
  exact Finset.le_sup' G.vaccineEfficacy (Finset.mem_univ k)

theorem maxVaccineEfficacy_pos {K : ℕ} (G : MultiPopSIR K) : 0 < G.maxVaccineEfficacy := by
  obtain ⟨k₀⟩ := G.nonempty_groups
  exact lt_of_lt_of_le (G.vaccineEfficacy_pos k₀) (G.vaccineEfficacy_le_max k₀)

/-- Uniform upper bound `γ̄ = max_k γ^k`. -/
noncomputable def maxRecoveryRate {K : ℕ} (G : MultiPopSIR K) : ℝ :=
  let _ : Nonempty (Fin K) := G.nonempty_groups
  Finset.univ.sup' Finset.univ_nonempty G.recoveryRate

theorem recoveryRate_le_max {K : ℕ} (G : MultiPopSIR K) (k : Fin K) :
    G.recoveryRate k ≤ G.maxRecoveryRate := by
  let _ : Nonempty (Fin K) := G.nonempty_groups
  exact Finset.le_sup' G.recoveryRate (Finset.mem_univ k)

theorem maxRecoveryRate_pos {K : ℕ} (G : MultiPopSIR K) : 0 < G.maxRecoveryRate := by
  obtain ⟨k₀⟩ := G.nonempty_groups
  exact lt_of_lt_of_le (G.recoveryRate_pos k₀) (G.recoveryRate_le_max k₀)

/-- Uniform bound `C_f := max (2 * c̄) (1 + c̄)` on the running cost over
`[0, T] × E × [0, 1] × [0, 1]`. -/
noncomputable def runningCostBound {K : ℕ} (G : MultiPopSIR K) : ℝ :=
  max (2 * G.maxCostCoeff) (1 + G.maxCostCoeff)

theorem runningCostBound_pos {K : ℕ} (G : MultiPopSIR K) : 0 < G.runningCostBound :=
  lt_of_lt_of_le (mul_pos two_pos G.maxCostCoeff_pos) (le_max_left _ _)

/-- Uniform total departure rate bound `q̄ = β̄ * Z̄ + κ̄ + γ̄` across all states and admissible
controls. -/
noncomputable def maxDepartureRateBound {K : ℕ} (G : MultiPopSIR K) : ℝ :=
  G.maxTransmissionRate * G.maxAggregateBound + G.maxVaccineEfficacy + G.maxRecoveryRate

theorem maxDepartureRateBound_pos {K : ℕ} (G : MultiPopSIR K) : 0 < G.maxDepartureRateBound := by
  have h1 : 0 ≤ G.maxTransmissionRate * G.maxAggregateBound :=
    mul_nonneg G.maxTransmissionRate_pos.le G.maxAggregateBound_nonneg
  have h2 := G.maxVaccineEfficacy_pos
  have h3 := G.maxRecoveryRate_pos
  dsimp only [maxDepartureRateBound]
  linarith

end MultiPopSIR

/-- Model regularity condition: for every group `k`, there exists a group `l(k)` with strictly
positive initial infected mass `π_0^{l(k)}(I) > 0` and strictly positive inter-group weight
`w(k, l(k)) > 0`. -/
def ModelRegularity {K : ℕ} (G : MultiPopSIR K) : Prop :=
  ∀ k : Fin K, ∃ l : Fin K, 0 < G.initDist l .I ∧ 0 < G.connectivity k l

theorem modelRegularity_def {K : ℕ} (G : MultiPopSIR K) :
    ModelRegularity G =
      ∀ k : Fin K, ∃ l : Fin K, 0 < G.initDist l .I ∧ 0 < G.connectivity k l :=
  rfl

@[simp, grind =]
theorem modelRegularity_iff {K : ℕ} (G : MultiPopSIR K) :
    ModelRegularity G ↔
      ∀ k : Fin K, ∃ l : Fin K, 0 < G.initDist l .I ∧ 0 < G.connectivity k l :=
  Iff.rfl

end GameParameters

/-! ### Admissible Controls and Càdlàg Measurability -/

section Controls

/-- A general bounded measurable Markovian control pair `(α, ν)` on `[0, T]` taking values in
`[0, 1]`. -/
structure MeasurableControl (T : ℝ) where
  /-- State-dependent socialization control `α_t(e) ∈ [0, 1]`. -/
  social : EpidemicState → ℝ → ℝ
  social_measurable : ∀ e, AEStronglyMeasurable (social e) (volume.restrict (Set.Icc (0 : ℝ) T))
  social_mem_Icc : ∀ e t, t ∈ Set.Icc (0 : ℝ) T → social e t ∈ Set.Icc (0 : ℝ) 1
  /-- Vaccination rate control `ν_t ∈ [0, 1]`. -/
  vaccine : ℝ → ℝ
  vaccine_measurable : AEStronglyMeasurable vaccine (volume.restrict (Set.Icc (0 : ℝ) T))
  vaccine_mem_Icc : ∀ t, t ∈ Set.Icc (0 : ℝ) T → vaccine t ∈ Set.Icc (0 : ℝ) 1

/-- An admissible control pair `(α, ν)` for a representative agent over `[0, T]`:
socialization `α(e) ∈ C([0, T]; [0, 1])` for each state `e ∈ E`, and vaccination
`ν ∈ D([0, T]; [0, 1])` (càdlàg on `[0, T]` and continuous within `[0, T]` at `T`). -/
structure EpidemicControl (T : ℝ) where
  /-- Continuous state-dependent socialization control `α_t(e) ∈ [0, 1]`. -/
  social : EpidemicState → ℝ → ℝ
  social_continuousOn : ∀ e, ContinuousOn (social e) (Set.Icc (0 : ℝ) T)
  social_mem_Icc : ∀ e t, t ∈ Set.Icc (0 : ℝ) T → social e t ∈ Set.Icc (0 : ℝ) 1
  /-- Càdlàg vaccination rate control `ν_t ∈ [0, 1]` continuous at `T`. -/
  vaccine : ℝ → ℝ
  vaccine_cadlag : IsCadlag ((Set.Icc (0 : ℝ) T).domRestrict vaccine)
  vaccine_cont_right : ContinuousWithinAt vaccine (Set.Icc (0 : ℝ) T) T
  vaccine_mem_Icc : ∀ t, t ∈ Set.Icc (0 : ℝ) T → vaccine t ∈ Set.Icc (0 : ℝ) 1

/-- Any function `ν : ℝ → ℝ` that is càdlàg on `[0, T]` (`0 ≤ T`) is a.e. strongly measurable on
`[0, T]` as the pointwise limit of right-step dyadic approximations. -/
theorem aestronglyMeasurable_Icc_of_isCadlag {T : ℝ} (hT : 0 ≤ T) {ν : ℝ → ℝ}
    (hcad : IsCadlag ((Set.Icc (0 : ℝ) T).domRestrict ν)) :
    AEStronglyMeasurable ν (volume.restrict (Set.Icc (0 : ℝ) T)) := by
  let νExt : ℝ → ℝ := fun t ↦ if t < 0 then ν 0 else if t ≤ T then ν t else ν T
  have hEqOn : Set.EqOn νExt ν (Set.Icc (0 : ℝ) T) := fun t ht ↦ by
    dsimp only [νExt]
    rw [ite_eq_right (not_lt.mpr ht.1), ite_eq_left ht.2]
  have hlim : ∀ t : ℝ,
      Tendsto (fun n : ℕ ↦ νExt (((⌊(2 : ℝ) ^ n * t⌋ : ℝ) + 1) / (2 : ℝ) ^ n)) atTop
        (𝓝 (νExt t)) := by
    intro t
    let q : ℕ → ℝ := fun n ↦ (((⌊(2 : ℝ) ^ n * t⌋ : ℝ) + 1) / (2 : ℝ) ^ n)
    have hq_gt : ∀ n : ℕ, t < q n := fun n ↦ by
      have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      rw [lt_div_iff₀ hpow]
      linarith [Int.lt_floor_add_one ((2 : ℝ) ^ n * t)]
    have hq_le : ∀ n : ℕ, q n ≤ t + (1 / (2 : ℝ) ^ n) := fun n ↦ by
      have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      rw [div_le_iff₀ hpow, add_mul, one_div_mul_cancel hpow.ne']
      linarith [Int.floor_le ((2 : ℝ) ^ n * t)]
    have hpow_tend : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa only [one_div, inv_pow] using
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (2 : ℝ)⁻¹ < 1)
    have hq_tend : Tendsto q atTop (𝓝 t) := by
      refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ ?_) hpow_tend)
      rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr (hq_gt n))]
      linarith [hq_le n]
    by_cases ht0 : t < 0
    · obtain ⟨N, hN⟩ := (hq_tend.eventually (Iio_mem_nhds ht0)).exists_forall_of_atTop
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
      dsimp only [νExt]
      rw [ite_eq_left ht0, ite_eq_left (hN n hn)]
    · push Not at ht0
      by_cases htT : t < T
      · obtain ⟨N, hN⟩ := (hq_tend.eventually (Iio_mem_nhds htT)).exists_forall_of_atTop
        have hrc : ContinuousWithinAt ((Set.Icc (0 : ℝ) T).domRestrict ν)
            (Set.Ioi (⟨t, ⟨ht0, htT.le⟩⟩ : Set.Icc (0 : ℝ) T)) ⟨t, ⟨ht0, htT.le⟩⟩ :=
          hcad.isRightContinuous ⟨t, ⟨ht0, htT.le⟩⟩
        have hmem_Icc : ∀ n, N ≤ n → q n ∈ Set.Icc (0 : ℝ) T := fun n hn ↦
          ⟨ht0.trans (hq_gt n).le, (hN n hn).le⟩
        have hsub_tend : Tendsto
            (fun n ↦ if h : N ≤ n then (⟨q n, hmem_Icc n h⟩ : Set.Icc (0 : ℝ) T)
              else ⟨t, ⟨ht0, htT.le⟩⟩) atTop
            (𝓝[>] (⟨t, ⟨ht0, htT.le⟩⟩ : Set.Icc (0 : ℝ) T)) := by
          rw [tendsto_nhdsWithin_iff]
          constructor
          · rw [tendsto_subtype_rng]
            exact hq_tend.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ by simp [hn]⟩)
          · filter_upwards [eventually_ge_atTop N] with n hn
            change (⟨t, ⟨ht0, htT.le⟩⟩ : Set.Icc (0 : ℝ) T) < _
            simp only [hn, ↓reduceDIte]
            exact hq_gt n
        have hcomp := hrc.tendsto.comp hsub_tend
        have hcomp' : Tendsto
            (fun n ↦ νExt (q n)) atTop
            (𝓝 ((Set.Icc (0 : ℝ) T).domRestrict ν ⟨t, ⟨ht0, htT.le⟩⟩)) :=
          hcomp.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ by
            simp only [Function.comp_apply, hn, ↓reduceDIte, Set.domRestrict_apply]
            dsimp only [νExt]
            rw [ite_eq_right (not_lt.mpr (hmem_Icc n hn).1), ite_eq_left (hmem_Icc n hn).2]⟩)
        have hval : ((Set.Icc (0 : ℝ) T).domRestrict ν ⟨t, ⟨ht0, htT.le⟩⟩) = νExt t := by
          simp only [Set.domRestrict_apply, νExt, ite_eq_right (not_lt.mpr ht0), ite_eq_left htT.le]
        rwa [hval] at hcomp'
      · push Not at htT
        refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨0, fun n _ ↦ ?_⟩)
        have hq_ge : T < q n := lt_of_le_of_lt htT (hq_gt n)
        dsimp only [νExt]
        rw [ite_eq_right (not_lt.mpr (hT.trans hq_ge.le)), ite_eq_right (not_le.mpr hq_ge),
          ite_eq_right (not_lt.mpr ht0)]
        split_ifs with hle
        · have heq : t = T := le_antisymm hle htT
          subst heq; rfl
        · rfl
  have hmeas_approx : ∀ n : ℕ,
      Measurable (fun t : ℝ ↦ νExt (((⌊(2 : ℝ) ^ n * t⌋ : ℝ) + 1) / (2 : ℝ) ^ n)) := by
    intro n
    have hfl : Measurable (fun t : ℝ ↦ ⌊(2 : ℝ) ^ n * t⌋) :=
      Int.measurable_floor.comp (measurable_const.mul measurable_id)
    have hstep : Measurable (fun k : ℤ ↦ νExt (((k : ℝ) + 1) / (2 : ℝ) ^ n)) :=
      measurable_of_countable _
    exact hstep.comp hfl
  have hmeas_ext : Measurable νExt :=
    measurable_of_tendsto_metrizable hmeas_approx (tendsto_pi_nhds.mpr hlim)
  exact hmeas_ext.aestronglyMeasurable.congr
    ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hEqOn))

/-- Every `EpidemicControl T` (with `0 ≤ T`) induces a `MeasurableControl T`. -/
def EpidemicControl.toMeasurableControl {T : ℝ} (hT : 0 ≤ T) (u : EpidemicControl T) :
    MeasurableControl T where
  social := u.social
  social_measurable e := (u.social_continuousOn e).aestronglyMeasurable measurableSet_Icc
  social_mem_Icc := u.social_mem_Icc
  vaccine := u.vaccine
  vaccine_measurable := aestronglyMeasurable_Icc_of_isCadlag hT u.vaccine_cadlag
  vaccine_mem_Icc := u.vaccine_mem_Icc

/-- Any continuous socialization and continuous vaccination pair on `[0, T]` forms an admissible
`EpidemicControl T`. -/
def EpidemicControl.ofContinuous {T : ℝ}
    (α : EpidemicState → ℝ → ℝ)
    (hα_cont : ∀ e, ContinuousOn (α e) (Set.Icc (0 : ℝ) T))
    (hα_mem : ∀ e t, t ∈ Set.Icc (0 : ℝ) T → α e t ∈ Set.Icc (0 : ℝ) 1)
    (ν : ℝ → ℝ)
    (hν_cont : ContinuousOn ν (Set.Icc (0 : ℝ) T))
    (hν_mem : ∀ t, t ∈ Set.Icc (0 : ℝ) T → ν t ∈ Set.Icc (0 : ℝ) 1) :
    EpidemicControl T where
  social := α
  social_continuousOn := hα_cont
  social_mem_Icc := hα_mem
  vaccine := ν
  vaccine_cadlag := (continuousOn_iff_continuous_domRestrict.mp hν_cont).isCadlag
  vaccine_cont_right := by
    by_cases hT : 0 ≤ T
    · exact hν_cont T (Set.right_mem_Icc.mpr hT)
    · simp only [ContinuousWithinAt, Set.Icc_eq_empty hT, nhdsWithin_empty, tendsto_bot]
  vaccine_mem_Icc := hν_mem

theorem isCadlag_thresholdJump (T t₁ : ℝ) :
    IsCadlag ((Set.Icc (0 : ℝ) T).domRestrict (fun t : ℝ ↦ if t < t₁ then (1 : ℝ) else 0)) := by
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · rw [ContinuousWithinAt, Set.domRestrict_apply]
    by_cases ht : t.1 < t₁
    · rw [ite_eq_left ht]
      have hnh : (Subtype.val ⁻¹' Set.Iio t₁ : Set (Set.Icc (0 : ℝ) T)) ∈ 𝓝 t :=
        (isOpen_Iio.preimage continuous_subtype_val).mem_nhds ht
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [nhdsWithin_le_nhds hnh] with s hs
      rw [Set.domRestrict_apply, ite_eq_left (show s.1 < t₁ from hs)]
    · push Not at ht
      rw [ite_eq_right (not_lt.mpr ht)]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
      rw [Set.domRestrict_apply, ite_eq_right (not_lt.mpr (ht.trans (show t.1 < s.1 from hs).le))]
  · by_cases ht : t.1 ≤ t₁
    · refine ⟨1, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s (hs : s < t)
      rw [Set.domRestrict_apply, ite_eq_left (lt_of_lt_of_le (show s.1 < t.1 from hs) ht)]
    · push Not at ht
      refine ⟨0, tendsto_const_nhds.congr' ?_⟩
      have hnh : (Subtype.val ⁻¹' Set.Ioi t₁ : Set (Set.Icc (0 : ℝ) T)) ∈ 𝓝 t :=
        (isOpen_Ioi.preimage continuous_subtype_val).mem_nhds ht
      filter_upwards [nhdsWithin_le_nhds hnh] with s hs
      rw [Set.domRestrict_apply, ite_eq_right (not_lt.mpr (show t₁ < s.1 from hs).le)]

theorem continuousWithinAt_thresholdJump {T t₁ : ℝ} (ht₁ : t₁ < T) :
    ContinuousWithinAt (fun t : ℝ ↦ if t < t₁ then (1 : ℝ) else 0) (Set.Icc (0 : ℝ) T) T := by
  rw [ContinuousWithinAt, ite_eq_right (not_lt.mpr ht₁.le)]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ht₁)] with s hs
  exact (ite_eq_right (not_lt.mpr (show t₁ < s from hs).le)).symm

/-- A continuous-socialization, threshold-indicator vaccination pair `ν_t = 1_{t < t₁}` (with
`t₁ < T`) is an admissible `EpidemicControl T`. -/
noncomputable def EpidemicControl.ofThresholdJump {T : ℝ}
    (α : EpidemicState → ℝ → ℝ)
    (hα_cont : ∀ e, ContinuousOn (α e) (Set.Icc (0 : ℝ) T))
    (hα_mem : ∀ e t, t ∈ Set.Icc (0 : ℝ) T → α e t ∈ Set.Icc (0 : ℝ) 1)
    {t₁ : ℝ} (ht₁ : t₁ < T) :
    EpidemicControl T where
  social := α
  social_continuousOn := hα_cont
  social_mem_Icc := hα_mem
  vaccine := fun t ↦ if t < t₁ then 1 else 0
  vaccine_cadlag := isCadlag_thresholdJump T t₁
  vaccine_cont_right := continuousWithinAt_thresholdJump ht₁
  vaccine_mem_Icc t _ := by split_ifs <;> norm_num

/-- Any continuous-socialization pair with vaccination rule `ν_t = 1_{c < u_t}` coinciding on
`[0, T]` with a threshold indicator `1_{t < t₁}` (`t₁ < T`) is an admissible `EpidemicControl T`. -/
noncomputable def EpidemicControl.ofContinuousUpperCut {T : ℝ}
    (α : EpidemicState → ℝ → ℝ)
    (hα_cont : ∀ e, ContinuousOn (α e) (Set.Icc (0 : ℝ) T))
    (hα_mem : ∀ e t, t ∈ Set.Icc (0 : ℝ) T → α e t ∈ Set.Icc (0 : ℝ) 1)
    (u : ℝ → ℝ) (c : ℝ) {t₁ : ℝ} (ht₁ : t₁ < T)
    (heq : ∀ t ∈ Set.Icc (0 : ℝ) T, (c < u t ↔ t < t₁)) :
    EpidemicControl T :=
  let ν : ℝ → ℝ := fun t ↦ if c < u t then 1 else 0
  have hdom : (Set.Icc (0 : ℝ) T).domRestrict ν =
      (Set.Icc (0 : ℝ) T).domRestrict (fun t : ℝ ↦ if t < t₁ then (1 : ℝ) else 0) := by
    ext t
    simp only [Set.domRestrict_apply, ν]
    split_ifs with h1 h2 h2
    · rfl
    · exact False.elim (h2 ((heq t.1 t.2).mp h1))
    · exact False.elim (h1 ((heq t.1 t.2).mpr h2))
    · rfl
  { social := α
    social_continuousOn := hα_cont
    social_mem_Icc := hα_mem
    vaccine := ν
    vaccine_cadlag := hdom ▸ isCadlag_thresholdJump T t₁
    vaccine_cont_right := by
      by_cases hT : 0 ≤ T
      · have hT_mem : T ∈ Set.Icc (0 : ℝ) T := Set.right_mem_Icc.mpr hT
        have hνT : ν T = 0 := by
          dsimp only [ν]
          rw [ite_eq_right]
          intro hlt
          exact not_lt.mpr ht₁.le ((heq T hT_mem).mp hlt)
        rw [ContinuousWithinAt, hνT]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Ioi_mem_nhds ht₁)] with s hs_mem hs_gt
        dsimp only [ν]
        rw [ite_eq_right]
        intro hlt
        exact not_lt.mpr (show t₁ < s from hs_gt).le ((heq s hs_mem).mp hlt)
      · simp only [ContinuousWithinAt, Set.Icc_eq_empty hT, nhdsWithin_empty, tendsto_bot]
    vaccine_mem_Icc := fun t _ ↦ by dsimp only [ν]; split_ifs <;> norm_num }

end Controls

/-! ### CTMC Generator and Controlled Probability Flows -/

section Generators

/-- Transition-rate matrix `Q(α_t^k(S), ν_t^k; Z_t^k)` for the 3-state SIR CTMC on
`EpidemicState = {S, I, R}`:
- `S → I` at rate `β * αS * Z`, `S → R` at rate `κ * ν`,
- `I → R` at rate `γ`,
- `R` is absorbing. -/
def epidemicMatrix (β αS κ ν γ Z : ℝ) : Matrix EpidemicState EpidemicState ℝ
  | .S, .S => -(β * αS * Z + κ * ν)
  | .S, .I => β * αS * Z
  | .S, .R => κ * ν
  | .I, .S => 0
  | .I, .I => -γ
  | .I, .R => γ
  | .R, .S => 0
  | .R, .I => 0
  | .R, .R => 0

@[simp] theorem epidemicMatrix_SS (β αS κ ν γ Z : ℝ) :
    epidemicMatrix β αS κ ν γ Z .S .S = -(β * αS * Z + κ * ν) := rfl
@[simp] theorem epidemicMatrix_SI (β αS κ ν γ Z : ℝ) :
    epidemicMatrix β αS κ ν γ Z .S .I = β * αS * Z := rfl
@[simp] theorem epidemicMatrix_SR (β αS κ ν γ Z : ℝ) :
    epidemicMatrix β αS κ ν γ Z .S .R = κ * ν := rfl
@[simp] theorem epidemicMatrix_IS (β αS κ ν γ Z : ℝ) :
    epidemicMatrix β αS κ ν γ Z .I .S = 0 := rfl
@[simp] theorem epidemicMatrix_II (β αS κ ν γ Z : ℝ) :
    epidemicMatrix β αS κ ν γ Z .I .I = -γ := rfl
@[simp] theorem epidemicMatrix_IR (β αS κ ν γ Z : ℝ) :
    epidemicMatrix β αS κ ν γ Z .I .R = γ := rfl
@[simp] theorem epidemicMatrix_RS (β αS κ ν γ Z : ℝ) :
    epidemicMatrix β αS κ ν γ Z .R .S = 0 := rfl
@[simp] theorem epidemicMatrix_RI (β αS κ ν γ Z : ℝ) :
    epidemicMatrix β αS κ ν γ Z .R .I = 0 := rfl
@[simp] theorem epidemicMatrix_RR (β αS κ ν γ Z : ℝ) :
    epidemicMatrix β αS κ ν γ Z .R .R = 0 := rfl

/-- When all transition rate factors are nonnegative, `epidemicMatrix` is a Markov generator. -/
theorem isMarkovGenerator_epidemicMatrix {β αS κ ν γ Z : ℝ}
    (hβ : 0 ≤ β) (hα : 0 ≤ αS) (hκ : 0 ≤ κ) (hν : 0 ≤ ν) (hγ : 0 ≤ γ) (hZ : 0 ≤ Z) :
    (epidemicMatrix β αS κ ν γ Z).IsMarkovGenerator := by
  refine ⟨fun {i j} hij ↦ ?_, fun i ↦ ?_⟩
  · cases i <;> cases j
    · exact False.elim (hij rfl)
    · exact mul_nonneg (mul_nonneg hβ hα) hZ
    · exact mul_nonneg hκ hν
    · exact le_rfl
    · exact False.elim (hij rfl)
    · exact hγ
    · exact le_rfl
    · exact le_rfl
    · exact False.elim (hij rfl)
  · cases i <;> simp only [sum_epidemicState, epidemicMatrix_SS, epidemicMatrix_SI,
      epidemicMatrix_SR, epidemicMatrix_IS, epidemicMatrix_II, epidemicMatrix_IR,
      epidemicMatrix_RS, epidemicMatrix_RI, epidemicMatrix_RR] <;> ring

/-- Explicit total off-diagonal departure rate of `epidemicMatrix`. -/
theorem totalOffDiagRate_epidemicMatrix {β αS κ ν γ Z : ℝ} :
    Matrix.totalOffDiagRate (epidemicMatrix β αS κ ν γ Z) = β * αS * Z + κ * ν + γ := by
  simp only [Matrix.totalOffDiagRate_def, sum_epidemicState]
  have hS : (∑ j ∈ Finset.univ.erase EpidemicState.S, epidemicMatrix β αS κ ν γ Z .S j) =
      β * αS * Z + κ * ν := by
    have := Finset.add_sum_erase (Finset.univ : Finset EpidemicState)
      (fun j ↦ epidemicMatrix β αS κ ν γ Z .S j) (Finset.mem_univ .S)
    rw [sum_epidemicState] at this
    simp only [epidemicMatrix_SS, epidemicMatrix_SI, epidemicMatrix_SR] at this
    linarith
  have hI : (∑ j ∈ Finset.univ.erase EpidemicState.I, epidemicMatrix β αS κ ν γ Z .I j) = γ := by
    have := Finset.add_sum_erase (Finset.univ : Finset EpidemicState)
      (fun j ↦ epidemicMatrix β αS κ ν γ Z .I j) (Finset.mem_univ .I)
    rw [sum_epidemicState] at this
    simp only [epidemicMatrix_IS, epidemicMatrix_II, epidemicMatrix_IR] at this
    linarith
  have hR : (∑ j ∈ Finset.univ.erase EpidemicState.R, epidemicMatrix β αS κ ν γ Z .R j) = 0 := by
    have := Finset.add_sum_erase (Finset.univ : Finset EpidemicState)
      (fun j ↦ epidemicMatrix β αS κ ν γ Z .R j) (Finset.mem_univ .R)
    rw [sum_epidemicState] at this
    simp only [epidemicMatrix_RS, epidemicMatrix_RI, epidemicMatrix_RR] at this
    linarith
  rw [hS, hI, hR, add_zero]

/-- Measurable `[0, 1]`-valued representative of an a.e. strongly measurable function
on `[0, T]`. -/
noncomputable def measurableUnitOn (T : ℝ) (f : ℝ → ℝ) : ℝ → ℝ := by
  classical
  exact if h : AEStronglyMeasurable f (volume.restrict (Set.Icc (0 : ℝ) T)) then
    fun t ↦ if t ∈ Set.Icc (0 : ℝ) T then (Set.projIcc 0 1 zero_le_one (h.mk f t) : ℝ) else 0
  else 0

theorem measurable_measurableUnitOn (T : ℝ) (f : ℝ → ℝ) : Measurable (measurableUnitOn T f) := by
  classical
  dsimp only [measurableUnitOn]
  split_ifs with h
  · refine Measurable.ite measurableSet_Icc ?_ measurable_const
    exact measurable_subtype_coe.comp
      ((continuous_projIcc (a := (0 : ℝ)) (b := 1)).measurable.comp
        h.stronglyMeasurable_mk.measurable)
  · exact measurable_const

theorem measurableUnitOn_mem_Icc (T : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    measurableUnitOn T f t ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  dsimp only [measurableUnitOn]
  split_ifs with h
  · dsimp only
    split_ifs
    · exact (Set.projIcc 0 1 zero_le_one (h.mk f t)).2
    · exact Set.left_mem_Icc.mpr zero_le_one
  · exact Set.left_mem_Icc.mpr zero_le_one

theorem measurableUnitOn_ae_eq {T : ℝ} {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Set.Icc (0 : ℝ) T)))
    (hf_mem : ∀ t ∈ Set.Icc (0 : ℝ) T, f t ∈ Set.Icc (0 : ℝ) 1) :
    measurableUnitOn T f =ᵐ[volume.restrict (Set.Icc (0 : ℝ) T)] f := by
  classical
  have h1 : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) T), t ∈ Set.Icc (0 : ℝ) T :=
    ae_restrict_mem measurableSet_Icc
  filter_upwards [h1, hf.ae_eq_mk] with t ht hmk
  simp only [measurableUnitOn, hf, ↓reduceDIte, ht, ↓reduceIte, ← hmk]
  exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (hf_mem t ht))

/-- Measurable nonnegative representative of `Z : ℝ → ℝ` on `[0, T]`. -/
noncomputable def measurableNonnegOn (T : ℝ) (Z : ℝ → ℝ) : ℝ → ℝ := by
  classical
  exact if h : AEStronglyMeasurable Z (volume.restrict (Set.Icc (0 : ℝ) T)) then
    fun t ↦ if t ∈ Set.Icc (0 : ℝ) T then max (h.mk Z t) 0 else 0
  else 0

theorem measurable_measurableNonnegOn (T : ℝ) (Z : ℝ → ℝ) :
    Measurable (measurableNonnegOn T Z) := by
  classical
  dsimp only [measurableNonnegOn]
  split_ifs with h
  · exact Measurable.ite measurableSet_Icc
      (h.stronglyMeasurable_mk.measurable.max measurable_const) measurable_const
  · exact measurable_const

theorem measurableNonnegOn_nonneg (T : ℝ) (Z : ℝ → ℝ) (t : ℝ) :
    0 ≤ measurableNonnegOn T Z t := by
  classical
  dsimp only [measurableNonnegOn]
  split_ifs
  · dsimp only
    split_ifs
    · exact le_max_right _ _
    · exact le_rfl
  · exact le_rfl

theorem measurableNonnegOn_ae_eq {T : ℝ} {Z : ℝ → ℝ}
    (hZ : AEStronglyMeasurable Z (volume.restrict (Set.Icc (0 : ℝ) T)))
    (hZ_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) T, 0 ≤ Z t) :
    measurableNonnegOn T Z =ᵐ[volume.restrict (Set.Icc (0 : ℝ) T)] Z := by
  classical
  have h1 : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) T), t ∈ Set.Icc (0 : ℝ) T :=
    ae_restrict_mem measurableSet_Icc
  filter_upwards [h1, hZ.ae_eq_mk] with t ht hmk
  simp only [measurableNonnegOn, hZ, ↓reduceDIte, ht, ↓reduceIte, ← hmk]
  exact max_eq_left (hZ_nonneg t ht)

/-- Time-dependent Markov generator of a representative agent in group `k` using measurable
control `u` and mean-field aggregate `Z`. -/
noncomputable def agentGenerator {K : ℕ} (G : MultiPopSIR K) (k : Fin K) (Z : ℝ → ℝ)
    (u : MeasurableControl G.horizon) (t : ℝ) : Matrix EpidemicState EpidemicState ℝ :=
  if t ∈ Set.Icc (0 : ℝ) G.horizon then
    epidemicMatrix (G.transmissionRate k) (measurableUnitOn G.horizon (u.social .S) t)
      (G.vaccineEfficacy k) (measurableUnitOn G.horizon u.vaccine t)
      (G.recoveryRate k) (measurableNonnegOn G.horizon Z t)
  else 0

theorem measurable_agentGenerator {K : ℕ} (G : MultiPopSIR K) (k : Fin K) (Z : ℝ → ℝ)
    (u : MeasurableControl G.horizon) : Measurable (agentGenerator G k Z u) := by
  refine Measurable.ite measurableSet_Icc ?_ measurable_const
  refine Measurable.of_eval fun e₁ ↦ Measurable.of_eval fun e₂ ↦ ?_
  have hα := measurable_measurableUnitOn G.horizon (u.social .S)
  have hν := measurable_measurableUnitOn G.horizon u.vaccine
  have hZ := measurable_measurableNonnegOn G.horizon Z
  cases e₁ <;> cases e₂ <;> simp only [epidemicMatrix]
  · exact ((measurable_const.mul hα).mul hZ |>.add (measurable_const.mul hν)).neg
  · exact (measurable_const.mul hα).mul hZ
  · exact measurable_const.mul hν
  · exact measurable_const
  · exact measurable_const
  · exact measurable_const
  · exact measurable_const
  · exact measurable_const
  · exact measurable_const

theorem isMarkovGenerator_agentGenerator {K : ℕ} (G : MultiPopSIR K) (k : Fin K) (Z : ℝ → ℝ)
    (u : MeasurableControl G.horizon) (t : ℝ) :
    (agentGenerator G k Z u t).IsMarkovGenerator := by
  dsimp only [agentGenerator]
  split_ifs
  · exact isMarkovGenerator_epidemicMatrix (G.transmissionRate_pos k).le
      (measurableUnitOn_mem_Icc G.horizon (u.social .S) t).1
      (G.vaccineEfficacy_pos k).le
      (measurableUnitOn_mem_Icc G.horizon u.vaccine t).1
      (G.recoveryRate_pos k).le
      (measurableNonnegOn_nonneg G.horizon Z t)
  · exact ⟨fun _ _ _ ↦ le_rfl, fun _ ↦ by simp⟩

/-- Whenever `Z` is integrable on `[0, G.horizon]`, `agentGenerator G k Z u` is a locally integrable
Markov generator. -/
theorem isLocallyIntegrableGenerator_agentGenerator {K : ℕ} (G : MultiPopSIR K) (k : Fin K)
    {Z : ℝ → ℝ} (hZ : IntegrableOn Z (Set.Icc (0 : ℝ) G.horizon))
    (u : MeasurableControl G.horizon) :
    Matrix.IsLocallyIntegrableGenerator (agentGenerator G k Z u) := by
  refine ⟨measurable_agentGenerator G k Z u, fun t _ ↦ isMarkovGenerator_agentGenerator G k Z u t,
    fun T _ ↦ ?_⟩
  have hZ_int : IntegrableOn (measurableNonnegOn G.horizon Z) (Set.Icc (0 : ℝ) T) := by
    have h1 : IntegrableOn (fun t ↦ max (Z t) 0) (Set.Icc (0 : ℝ) G.horizon) := by
      refine hZ.norm.mono' ((continuous_id.max continuous_const).comp_aestronglyMeasurable
        hZ.aestronglyMeasurable) ?_
      filter_upwards with t
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_abs_self _) (abs_nonneg _)
    have h2 : IntegrableOn (measurableNonnegOn G.horizon Z) (Set.Icc (0 : ℝ) G.horizon) := by
      refine h1.congr ?_
      have hmem := ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0 : ℝ)) (b := G.horizon))
      filter_upwards [hmem, hZ.aestronglyMeasurable.ae_eq_mk] with t ht hmk
      simp only [measurableNonnegOn, hZ.aestronglyMeasurable, ↓reduceDIte, ht, ↓reduceIte, ← hmk]
    have hsub : IntegrableOn (measurableNonnegOn G.horizon Z)
        (Set.Icc (0 : ℝ) G.horizon ∩ Set.Icc (0 : ℝ) T) :=
      h2.mono_set Set.inter_subset_left
    have hzero : IntegrableOn (measurableNonnegOn G.horizon Z)
        (Set.Icc (0 : ℝ) T \ Set.Icc (0 : ℝ) G.horizon) := by
      refine integrableOn_zero.congr_fun ?_ (measurableSet_Icc.diff measurableSet_Icc)
      intro t ⟨_, ht_not⟩
      classical
      dsimp only [measurableNonnegOn]
      split_ifs with h
      · exact (ite_eq_right ht_not).symm
      · rfl
    have hunion : Set.Icc (0 : ℝ) T =
        (Set.Icc (0 : ℝ) G.horizon ∩ Set.Icc (0 : ℝ) T) ∪
          (Set.Icc (0 : ℝ) T \ Set.Icc (0 : ℝ) G.horizon) := by
      ext t; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]; tauto
    rw [hunion]
    exact hsub.union hzero
  have hdom : IntegrableOn
      (fun t ↦ G.transmissionRate k * measurableNonnegOn G.horizon Z t +
        (G.vaccineEfficacy k + G.recoveryRate k))
      (Set.Icc (0 : ℝ) T) :=
    (hZ_int.const_mul (G.transmissionRate k)).add (integrableOn_const (hs := measure_Icc_lt_top.ne))
  refine hdom.mono' ?_ ?_
  · exact (Finset.measurable_sum _ fun _ _ ↦ Finset.measurable_sum _ fun _ _ ↦
      (measurable_agentGenerator G k Z u).eval_matrix).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t _
    have hnn :=
      Matrix.totalOffDiagRate_nonneg (isMarkovGenerator_agentGenerator G k Z u t).isMetzler
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    dsimp only [agentGenerator]
    split_ifs with ht
    · rw [totalOffDiagRate_epidemicMatrix]
      have hα1 : measurableUnitOn G.horizon (u.social .S) t ≤ 1 :=
        (measurableUnitOn_mem_Icc G.horizon (u.social .S) t).2
      have hν1 : measurableUnitOn G.horizon u.vaccine t ≤ 1 :=
        (measurableUnitOn_mem_Icc G.horizon u.vaccine t).2
      have h1 : G.transmissionRate k * measurableUnitOn G.horizon (u.social .S) t *
          measurableNonnegOn G.horizon Z t ≤
          G.transmissionRate k * measurableNonnegOn G.horizon Z t := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_left (measurableNonnegOn_nonneg G.horizon Z t) hα1)
          (G.transmissionRate_pos k).le
      have h2 : G.vaccineEfficacy k * measurableUnitOn G.horizon u.vaccine t ≤
          G.vaccineEfficacy k :=
        mul_le_of_le_one_right (G.vaccineEfficacy_pos k).le hν1
      linarith
    · rw [Matrix.totalOffDiagRate_zero]
      have hZnn := measurableNonnegOn_nonneg G.horizon Z t
      have hβ := (G.transmissionRate_pos k).le
      have hκ := (G.vaccineEfficacy_pos k).le
      have hγ := (G.recoveryRate_pos k).le
      nlinarith

/-- On `[0, G.horizon]`, `agentGenerator G k Z u` agrees a.e. with the direct matrix evaluation
`epidemicMatrix (G.transmissionRate k) (u.social .S t) ... (Z t)` whenever `0 ≤ Z` on `[0, T]`. -/
theorem agentGenerator_ae_eq {K : ℕ} (G : MultiPopSIR K) (k : Fin K) {Z : ℝ → ℝ}
    (hZ_meas : AEStronglyMeasurable Z (volume.restrict (Set.Icc (0 : ℝ) G.horizon)))
    (hZ_nn : ∀ t ∈ Set.Icc (0 : ℝ) G.horizon, 0 ≤ Z t)
    (u : MeasurableControl G.horizon) :
    agentGenerator G k Z u =ᵐ[volume.restrict (Set.Icc (0 : ℝ) G.horizon)]
      (fun t ↦ epidemicMatrix (G.transmissionRate k) (u.social .S t)
        (G.vaccineEfficacy k) (u.vaccine t) (G.recoveryRate k) (Z t)) := by
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    measurableUnitOn_ae_eq (u.social_measurable .S) (u.social_mem_Icc .S),
    measurableUnitOn_ae_eq u.vaccine_measurable u.vaccine_mem_Icc,
    measurableNonnegOn_ae_eq hZ_meas hZ_nn] with t ht hα hν hZ
  simp only [agentGenerator, ht, ↓reduceIte, hα, hν, hZ]

/-- Direct Markov generator built from raw functions `Z, αS, ν : ℝ → ℝ` on `[0, G.horizon]`. -/
noncomputable def repGenerator {K : ℕ} (G : MultiPopSIR K) (k : Fin K)
    (Z αS ν : ℝ → ℝ) (t : ℝ) : Matrix EpidemicState EpidemicState ℝ :=
  if t ∈ Set.Icc (0 : ℝ) G.horizon then
    epidemicMatrix (G.transmissionRate k) (measurableUnitOn G.horizon αS t)
      (G.vaccineEfficacy k) (measurableUnitOn G.horizon ν t)
      (G.recoveryRate k) (measurableNonnegOn G.horizon Z t)
  else 0

theorem isLocallyIntegrableGenerator_repGenerator {K : ℕ} (G : MultiPopSIR K) (k : Fin K)
    {Z αS ν : ℝ → ℝ}
    (hZ : IntegrableOn Z (Set.Icc (0 : ℝ) G.horizon))
    (hα_meas : AEStronglyMeasurable αS (volume.restrict (Set.Icc (0 : ℝ) G.horizon)))
    (hα_mem : ∀ t ∈ Set.Icc (0 : ℝ) G.horizon, αS t ∈ Set.Icc (0 : ℝ) 1)
    (hν_meas : AEStronglyMeasurable ν (volume.restrict (Set.Icc (0 : ℝ) G.horizon)))
    (hν_mem : ∀ t ∈ Set.Icc (0 : ℝ) G.horizon, ν t ∈ Set.Icc (0 : ℝ) 1) :
    Matrix.IsLocallyIntegrableGenerator (repGenerator G k Z αS ν) := by
  let u : MeasurableControl G.horizon :=
    { social := fun _ ↦ αS
      social_measurable := fun _ ↦ hα_meas
      social_mem_Icc := fun _ ↦ hα_mem
      vaccine := ν
      vaccine_measurable := hν_meas
      vaccine_mem_Icc := hν_mem }
  exact isLocallyIntegrableGenerator_agentGenerator G k hZ u

/-- Controlled probability state flow `t ↦ p_t^k` on `EuclideanSpace ℝ EpidemicState` starting
from an initial distribution `η₀` under measurable control `u` and aggregate `Z`. -/
noncomputable def controlledStateFlow {K : ℕ} (G : MultiPopSIR K) (k : Fin K)
    (Z : ℝ → ℝ) (u : MeasurableControl G.horizon) (η₀ : EuclideanSpace ℝ EpidemicState)
    (t : ℝ) : EuclideanSpace ℝ EpidemicState :=
  Matrix.markovFlow (agentGenerator G k Z u) η₀ t

theorem controlledStateFlow_mem_simplex {K : ℕ} (G : MultiPopSIR K) (k : Fin K)
    {Z : ℝ → ℝ} (hZ : IntegrableOn Z (Set.Icc (0 : ℝ) G.horizon))
    (u : MeasurableControl G.horizon) {η₀ : EuclideanSpace ℝ EpidemicState}
    (hη₀ : η₀ ∈ epidemicSimplex) {t : ℝ} (ht : 0 ≤ t) :
    controlledStateFlow G k Z u η₀ t ∈ epidemicSimplex :=
  Matrix.markovFlow_mem_simplex (isLocallyIntegrableGenerator_agentGenerator G k hZ u) hη₀ ht

end Generators

/-! ### Running Costs, Value Functions, and Mean Field Nash Equilibrium -/

section CostsAndEquilibrium

/-- Running cost `f^k(t, e, α, ν)` for a representative agent of group `k` in state `e`:
- `S`: `c_λ^k (λ_t^{k, S} - α)^2 + c_ν^k ν`
- `I`: `(λ_t^{k, I} - α)^2 + c_I^k`
- `R`: `(λ_t^{k, R} - α)^2`. -/
def runningCost {K : ℕ} (G : MultiPopSIR K) (k : Fin K) (t : ℝ) (e : EpidemicState)
    (α ν : ℝ) : ℝ :=
  match e with
  | .S => G.socialCost k * (G.guideline k .S t - α) ^ 2 + G.vaccineCost k * ν
  | .I => (G.guideline k .I t - α) ^ 2 + G.infectionCost k
  | .R => (G.guideline k .R t - α) ^ 2

@[simp] theorem runningCost_S {K : ℕ} (G : MultiPopSIR K) (k : Fin K) (t α ν : ℝ) :
    runningCost G k t .S α ν =
      G.socialCost k * (G.guideline k .S t - α) ^ 2 + G.vaccineCost k * ν := rfl

@[simp] theorem runningCost_I {K : ℕ} (G : MultiPopSIR K) (k : Fin K) (t α ν : ℝ) :
    runningCost G k t .I α ν = (G.guideline k .I t - α) ^ 2 + G.infectionCost k := rfl

@[simp] theorem runningCost_R {K : ℕ} (G : MultiPopSIR K) (k : Fin K) (t α ν : ℝ) :
    runningCost G k t .R α ν = (G.guideline k .R t - α) ^ 2 := rfl

theorem runningCost_nonneg {K : ℕ} (G : MultiPopSIR K) (k : Fin K) (t : ℝ) (e : EpidemicState)
    (α : ℝ) {ν : ℝ} (hν : 0 ≤ ν) :
    0 ≤ runningCost G k t e α ν := by
  cases e <;> simp only [runningCost_S, runningCost_I, runningCost_R]
  · exact add_nonneg (mul_nonneg (G.socialCost_pos k).le (sq_nonneg _))
      (mul_nonneg (G.vaccineCost_pos k).le hν)
  · exact add_nonneg (sq_nonneg _) (G.infectionCost_pos k).le
  · exact sq_nonneg _

theorem runningCost_le_runningCostBound {K : ℕ} (G : MultiPopSIR K) (k : Fin K)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) G.horizon) (e : EpidemicState)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) {ν : ℝ} (hν : ν ∈ Set.Icc (0 : ℝ) 1) :
    runningCost G k t e α ν ≤ G.runningCostBound := by
  have hsq : ∀ e', (G.guideline k e' t - α) ^ 2 ≤ 1 := fun e' ↦ by
    have hlam := G.guideline_mem_Ioc k e' t ht
    have habs : |G.guideline k e' t - α| ≤ 1 := abs_le.mpr ⟨by linarith [hlam.1, hα.2],
      by linarith [hlam.2, hα.1]⟩
    rw [← sq_abs (G.guideline k e' t - α)]
    nlinarith [abs_nonneg (G.guideline k e' t - α)]
  cases e <;> simp only [runningCost_S, runningCost_I, runningCost_R, MultiPopSIR.runningCostBound]
  · have h1 : G.socialCost k * (G.guideline k .S t - α) ^ 2 ≤ G.maxCostCoeff := by
      have hm := mul_le_of_le_one_right (G.socialCost_pos k).le (hsq .S)
      exact hm.trans (G.socialCost_le_maxCostCoeff k)
    have h2 : G.vaccineCost k * ν ≤ G.maxCostCoeff :=
      (mul_le_of_le_one_right (G.vaccineCost_pos k).le hν.2).trans (G.vaccineCost_le_maxCostCoeff k)
    exact (add_le_add h1 h2).trans (by rw [← two_mul]; exact le_max_left _ _)
  · have h1 : (G.guideline k .I t - α) ^ 2 ≤ 1 := hsq .I
    have h2 : G.infectionCost k ≤ G.maxCostCoeff := G.infectionCost_le_maxCostCoeff k
    exact (add_le_add h1 h2).trans (le_max_right _ _)
  · have h1 : (G.guideline k .R t - α) ^ 2 ≤ 1 := hsq .R
    have hc := G.maxCostCoeff_pos.le
    exact h1.trans (le_trans (by linarith) (le_max_right _ _))

theorem runningCost_bound {K : ℕ} (G : MultiPopSIR K) (k : Fin K)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) G.horizon) (e : EpidemicState)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) {ν : ℝ} (hν : ν ∈ Set.Icc (0 : ℝ) 1) :
    |runningCost G k t e α ν| ≤ G.runningCostBound := by
  rw [abs_of_nonneg (runningCost_nonneg G k t e α hν.1)]
  exact runningCost_le_runningCostBound G k ht e hα hν

/-- Mean-field infection interaction aggregate
`Z_t^k = ∑ l, w(k, l) * α_t^l(I) * p_t^l(I) * m^l`. -/
def meanFieldAggregate {K : ℕ} (G : MultiPopSIR K) (αI : Fin K → ℝ → ℝ)
    (p : Fin K → ℝ → EuclideanSpace ℝ EpidemicState) (t : ℝ) (k : Fin K) : ℝ :=
  ∑ l : Fin K, G.connectivity k l * αI l t * p l t .I * G.groupMass l

theorem meanFieldAggregate_nonneg {K : ℕ} (G : MultiPopSIR K)
    {αI : Fin K → ℝ → ℝ} {p : Fin K → ℝ → EuclideanSpace ℝ EpidemicState} {t : ℝ}
    (hα : ∀ l, 0 ≤ αI l t) (hp : ∀ l, 0 ≤ p l t .I) (k : Fin K) :
    0 ≤ meanFieldAggregate G αI p t k :=
  Finset.sum_nonneg fun l _ ↦
    mul_nonneg (mul_nonneg (mul_nonneg (G.connectivity_mem_Icc k l).1 (hα l)) (hp l))
      (G.groupMass_pos l).le

theorem meanFieldAggregate_le_maxAggregateBound {K : ℕ} (G : MultiPopSIR K)
    {αI : Fin K → ℝ → ℝ} {p : Fin K → ℝ → EuclideanSpace ℝ EpidemicState} {t : ℝ}
    (hα : ∀ l, αI l t ∈ Set.Icc (0 : ℝ) 1)
    (hp : ∀ l, p l t .I ∈ Set.Icc (0 : ℝ) 1) (k : Fin K) :
    meanFieldAggregate G αI p t k ≤ G.maxAggregateBound := by
  refine le_trans (Finset.sum_le_sum fun l _ ↦ ?_) (G.sum_connectivity_mul_le_maxAggregateBound k)
  have h1 : G.connectivity k l * αI l t * p l t .I ≤ G.connectivity k l := by
    have ha := mul_le_of_le_one_right (G.connectivity_mem_Icc k l).1 (hα l).2
    exact (mul_le_of_le_one_right (mul_nonneg (G.connectivity_mem_Icc k l).1 (hα l).1)
      (hp l).2).trans ha
  exact mul_le_mul_of_nonneg_right h1 (G.groupMass_pos l).le

/-- Expected cost-to-go from `(t₀, e₀)` under measurable control `u` and mean-field aggregate `Z`:
`∫ s in t₀..T, ∑ e, P_{t₀, s}(e₀, e) f^k(s, e, α_s(e), ν_s)`. -/
noncomputable def costFrom {K : ℕ} (G : MultiPopSIR K) (k : Fin K)
    (Z : Fin K → ℝ → ℝ) (u : MeasurableControl G.horizon) (t₀ : ℝ) (e₀ : EpidemicState) : ℝ :=
  ∫ s in t₀..G.horizon, ∑ e : EpidemicState,
    Matrix.markovEvolution (agentGenerator G k (Z k) u) t₀ s e₀ e *
      runningCost G k s e (u.social e s) (u.vaccine s)

/-- Total expected cost `J^k(α^k, ν^k; Z)` starting from the initial group distribution `π_0^k`. -/
noncomputable def totalCost {K : ℕ} (G : MultiPopSIR K) (k : Fin K)
    (Z : Fin K → ℝ → ℝ) (u : MeasurableControl G.horizon) : ℝ :=
  ∑ e₀ : EpidemicState, G.initDist k e₀ * costFrom G k Z u 0 e₀

/-- Value function `u_t^k(e)` defined as the infimum of `costFrom` over all admissible controls
`u : EpidemicControl G.horizon`. -/
noncomputable def valueFunction {K : ℕ} (G : MultiPopSIR K) (k : Fin K)
    (Z : Fin K → ℝ → ℝ) (t : ℝ) (e : EpidemicState) : ℝ :=
  sInf {c : ℝ | ∃ u : EpidemicControl G.horizon,
    c = costFrom G k Z (u.toMeasurableControl G.horizon_pos.le) t e}

/-- Multi-population Mean Field Nash Equilibrium: `(u, Z, p)` is an MFNE if each `p^k` is the
controlled state flow starting at `π_0^k`, `Z` satisfies the mean-field aggregate consistency
equation `Z_t^k = ∑_l w(k,l) α_t^l(I) p_t^l(I) m^l`, and no representative agent `k` can strictly
reduce her total cost by deviating to any admissible `EpidemicControl G.horizon`. -/
def IsMFNE {K : ℕ} (G : MultiPopSIR K) (u : Fin K → EpidemicControl G.horizon)
    (Z : Fin K → ℝ → ℝ) (p : Fin K → ℝ → EuclideanSpace ℝ EpidemicState) : Prop :=
  (∀ k, ∀ t ∈ Set.Icc (0 : ℝ) G.horizon,
    p k t = controlledStateFlow G k (Z k) ((u k).toMeasurableControl G.horizon_pos.le)
      (G.initDist k) t) ∧
  (∀ k, ∀ t ∈ Set.Icc (0 : ℝ) G.horizon,
    Z k t = meanFieldAggregate G (fun l ↦ (u l).social .I) p t k) ∧
  (∀ k, ∀ v : EpidemicControl G.horizon,
    totalCost G k Z ((u k).toMeasurableControl G.horizon_pos.le) ≤
      totalCost G k Z (v.toMeasurableControl G.horizon_pos.le))

end CostsAndEquilibrium

/-! ### FBODE Systems: Unclamped, Clamped, and Sub-FBODE -/

section FBODE

/-- Unclamped optimal susceptible socialization formula
`λ_t^{k, S} + β^k Z_t^k (u_t^k(S) - u_t^k(I)) / (2 c_λ^k)`. -/
noncomputable def unclampedOptAlpha {K : ℕ} (G : MultiPopSIR K) (k : Fin K)
    (Z : Fin K → ℝ → ℝ) (u : Fin K → EpidemicState → ℝ → ℝ) (t : ℝ) : ℝ :=
  G.guideline k .S t + G.transmissionRate k * Z k t * (u k .S t - u k .I t) / (2 * G.socialCost k)

/-- Clamped optimal susceptible socialization formula projected onto `[0, 1]`, giving the exact
constrained minimizer of `α ↦ H^k(t, S, Z, α, ν, u)` over `α ∈ [0, 1]`. -/
noncomputable def clampedOptAlpha {K : ℕ} (G : MultiPopSIR K) (k : Fin K)
    (Z : Fin K → ℝ → ℝ) (u : Fin K → EpidemicState → ℝ → ℝ) (t : ℝ) : ℝ :=
  (Set.projIcc 0 1 zero_le_one (unclampedOptAlpha G k Z u t) : ℝ)

theorem clampedOptAlpha_mem_Icc {K : ℕ} (G : MultiPopSIR K) (k : Fin K)
    (Z : Fin K → ℝ → ℝ) (u : Fin K → EpidemicState → ℝ → ℝ) (t : ℝ) :
    clampedOptAlpha G k Z u t ∈ Set.Icc (0 : ℝ) 1 :=
  (Set.projIcc 0 1 zero_le_one (unclampedOptAlpha G k Z u t)).2

theorem clampedOptAlpha_eq_unclamped {K : ℕ} (G : MultiPopSIR K) (k : Fin K)
    {Z : Fin K → ℝ → ℝ} {u : Fin K → EpidemicState → ℝ → ℝ} {t : ℝ}
    (h : unclampedOptAlpha G k Z u t ∈ Set.Icc (0 : ℝ) 1) :
    clampedOptAlpha G k Z u t = unclampedOptAlpha G k Z u t :=
  congrArg Subtype.val (Set.projIcc_of_mem zero_le_one h)

/-- Optimal vaccination feedback rule `ν̂_t^k = 1_{κ^k u_t^k(S) > c_ν^k}`. -/
noncomputable def optVac {K : ℕ} (G : MultiPopSIR K) (k : Fin K)
    (u : Fin K → EpidemicState → ℝ → ℝ) (t : ℝ) : ℝ :=
  if G.vaccineCost k < G.vaccineEfficacy k * u k .S t then 1 else 0

theorem optVac_mem_Icc {K : ℕ} (G : MultiPopSIR K) (k : Fin K)
    (u : Fin K → EpidemicState → ℝ → ℝ) (t : ℝ) :
    optVac G k u t ∈ Set.Icc (0 : ℝ) 1 := by
  dsimp only [optVac]
  split_ifs <;> norm_num

/-- Carathéodory solution predicate for the unclamped FBODE system using `unclampedOptAlpha`. -/
def IsFBODESolution {K : ℕ} (G : MultiPopSIR K)
    (u : Fin K → EpidemicState → ℝ → ℝ)
    (p : Fin K → ℝ → EuclideanSpace ℝ EpidemicState) : Prop :=
  let Z : Fin K → ℝ → ℝ := fun k t ↦ meanFieldAggregate G (fun l ↦ G.guideline l .I) p t k
  let αS : Fin K → ℝ → ℝ := fun k t ↦ unclampedOptAlpha G k Z u t
  let ν : Fin K → ℝ → ℝ := fun k t ↦ optVac G k u t
  (∀ k e, AbsolutelyContinuousOnInterval (u k e) 0 G.horizon) ∧
  (∀ k, AbsolutelyContinuousOnInterval (p k) 0 G.horizon) ∧
  (∀ k e, u k e G.horizon = 0) ∧
  (∀ k, p k 0 = G.initDist k) ∧
  (∀ k, ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) G.horizon),
    HasDerivAt (fun s ↦ p k s .S)
      (-(G.transmissionRate k * αS k t * Z k t * p k t .S) -
        G.vaccineEfficacy k * ν k t * p k t .S) t ∧
    HasDerivAt (fun s ↦ p k s .I)
      (G.transmissionRate k * αS k t * Z k t * p k t .S - G.recoveryRate k * p k t .I) t ∧
    HasDerivAt (fun s ↦ p k s .R)
      (G.recoveryRate k * p k t .I + G.vaccineEfficacy k * ν k t * p k t .S) t) ∧
  (∀ k, ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) G.horizon),
    HasDerivAt (u k .S)
      (G.transmissionRate k * αS k t * Z k t * (u k .S t - u k .I t) +
        G.vaccineEfficacy k * ν k t * (u k .S t - u k .R t) -
        G.socialCost k * (G.guideline k .S t - αS k t) ^ 2 - G.vaccineCost k * ν k t) t ∧
    HasDerivAt (u k .I)
      (G.recoveryRate k * (u k .I t - u k .R t) - G.infectionCost k) t ∧
    HasDerivAt (u k .R) 0 t)

/-- Carathéodory solution predicate for the **clamped** FBODE system using `clampedOptAlpha`
(exact `[0, 1]`-constrained best response). -/
def IsClampedFBODESolution {K : ℕ} (G : MultiPopSIR K)
    (u : Fin K → EpidemicState → ℝ → ℝ)
    (p : Fin K → ℝ → EuclideanSpace ℝ EpidemicState) : Prop :=
  let Z : Fin K → ℝ → ℝ := fun k t ↦ meanFieldAggregate G (fun l ↦ G.guideline l .I) p t k
  let αS : Fin K → ℝ → ℝ := fun k t ↦ clampedOptAlpha G k Z u t
  let ν : Fin K → ℝ → ℝ := fun k t ↦ optVac G k u t
  (∀ k e, AbsolutelyContinuousOnInterval (u k e) 0 G.horizon) ∧
  (∀ k, AbsolutelyContinuousOnInterval (p k) 0 G.horizon) ∧
  (∀ k e, u k e G.horizon = 0) ∧
  (∀ k, p k 0 = G.initDist k) ∧
  (∀ k, ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) G.horizon),
    HasDerivAt (fun s ↦ p k s .S)
      (-(G.transmissionRate k * αS k t * Z k t * p k t .S) -
        G.vaccineEfficacy k * ν k t * p k t .S) t ∧
    HasDerivAt (fun s ↦ p k s .I)
      (G.transmissionRate k * αS k t * Z k t * p k t .S - G.recoveryRate k * p k t .I) t ∧
    HasDerivAt (fun s ↦ p k s .R)
      (G.recoveryRate k * p k t .I + G.vaccineEfficacy k * ν k t * p k t .S) t) ∧
  (∀ k, ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) G.horizon),
    HasDerivAt (u k .S)
      (G.transmissionRate k * αS k t * Z k t * (u k .S t - u k .I t) +
        G.vaccineEfficacy k * ν k t * (u k .S t - u k .R t) -
        G.socialCost k * (G.guideline k .S t - αS k t) ^ 2 - G.vaccineCost k * ν k t) t ∧
    HasDerivAt (u k .I)
      (G.recoveryRate k * (u k .I t - u k .R t) - G.infectionCost k) t ∧
    HasDerivAt (u k .R) 0 t)

/-- Carathéodory solution predicate for the reduced **sub-FBODE** system with exogenously fixed
vaccination jump times `t₁ : Fin K → ℝ` and `ν̃_t^k = 1_{t < t₁^k}`. -/
def IsSubFBODESolution {K : ℕ} (G : MultiPopSIR K) (t₁ : Fin K → ℝ)
    (u : Fin K → EpidemicState → ℝ → ℝ)
    (p : Fin K → ℝ → EuclideanSpace ℝ EpidemicState) : Prop :=
  let Z : Fin K → ℝ → ℝ := fun k t ↦ meanFieldAggregate G (fun l ↦ G.guideline l .I) p t k
  let αS : Fin K → ℝ → ℝ := fun k t ↦ clampedOptAlpha G k Z u t
  let ν : Fin K → ℝ → ℝ := fun k t ↦ if t < t₁ k then 1 else 0
  (∀ k e, AbsolutelyContinuousOnInterval (u k e) 0 G.horizon) ∧
  (∀ k, AbsolutelyContinuousOnInterval (p k) 0 G.horizon) ∧
  (∀ k e, u k e G.horizon = 0) ∧
  (∀ k, p k 0 = G.initDist k) ∧
  (∀ k, ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) G.horizon),
    HasDerivAt (fun s ↦ p k s .S)
      (-(G.transmissionRate k * αS k t * Z k t * p k t .S) -
        G.vaccineEfficacy k * ν k t * p k t .S) t ∧
    HasDerivAt (fun s ↦ p k s .I)
      (G.transmissionRate k * αS k t * Z k t * p k t .S - G.recoveryRate k * p k t .I) t ∧
    HasDerivAt (fun s ↦ p k s .R)
      (G.recoveryRate k * p k t .I + G.vaccineEfficacy k * ν k t * p k t .S) t) ∧
  (∀ k, ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) G.horizon),
    HasDerivAt (u k .S)
      (G.transmissionRate k * αS k t * Z k t * (u k .S t - u k .I t) +
        G.vaccineEfficacy k * ν k t * (u k .S t - u k .R t) -
        G.socialCost k * (G.guideline k .S t - αS k t) ^ 2 - G.vaccineCost k * ν k t) t ∧
    HasDerivAt (u k .I)
      (G.recoveryRate k * (u k .I t - u k .R t) - G.infectionCost k) t ∧
    HasDerivAt (u k .R) 0 t)

end FBODE

/-! ### Paper-Calibrated Parameter Benchmarks (Tables 1–3) -/

section Benchmarks

/-- Single-population benchmark configuration (`T = 80`, `β = 0.4`, `γ = 1/7`, `κ = 0.005`,
`c_λ = 1`, `c_I = 1`, `c_ν = 0.001`, `λ = (0.9, 0.9, 0.9)`, `π₀ = (0.99, 0.01, 0)`). -/
noncomputable def tableOneSinglePopSIR : MultiPopSIR 1 where
  horizon := 80
  horizon_pos := by norm_num
  groupMass := fun _ ↦ 1
  groupMass_pos := fun _ ↦ by norm_num
  groupMass_sum := by simp
  transmissionRate := fun _ ↦ 2 / 5
  transmissionRate_pos := fun _ ↦ by norm_num
  vaccineEfficacy := fun _ ↦ 1 / 200
  vaccineEfficacy_pos := fun _ ↦ by norm_num
  recoveryRate := fun _ ↦ 1 / 7
  recoveryRate_pos := fun _ ↦ by norm_num
  socialCost := fun _ ↦ 1
  socialCost_pos := fun _ ↦ by norm_num
  vaccineCost := fun _ ↦ 1 / 1000
  vaccineCost_pos := fun _ ↦ by norm_num
  infectionCost := fun _ ↦ 1
  infectionCost_pos := fun _ ↦ by norm_num
  connectivity := fun _ _ ↦ 1
  connectivity_mem_Icc := fun _ _ ↦ ⟨by norm_num, by norm_num⟩
  guideline := fun _ _ _ ↦ 9 / 10
  guideline_mem_Ioc := fun _ _ _ _ ↦ ⟨by norm_num, by norm_num⟩
  guideline_continuousOn := fun _ _ ↦ continuousOn_const
  initDist := fun _ ↦ WithLp.toLp 2 fun
    | .S => 99 / 100
    | .I => 1 / 100
    | .R => 0
  initDist_mem_simplex := by
    intro _
    refine ⟨fun e ↦ by cases e <;> norm_num, ?_⟩
    simp only [sum_epidemicState]
    norm_num

theorem modelRegularity_tableOneSinglePopSIR : ModelRegularity tableOneSinglePopSIR := by
  intro k
  refine ⟨0, ?_, ?_⟩ <;> norm_num [tableOneSinglePopSIR]

/-- Three-group socio-economic benchmark configuration (`low`, `middle`, `high` income) with
`T = 80`, `m = (0.3224, 0.3164, 0.3612)`, `β = (0.40, 0.35, 0.30)`, `κ = (0.003, 0.003, 0.003)`,
`γ = (1/7, 1/7, 1/7)`, `c_ν = (0.015, 0.013, 0.009)`, `c_I = (1.05, 1.00, 0.80)`,
`c_λ = (1, 1, 1)`, and contact matrix with `1` on the diagonal and `0.925` off-diagonal. -/
noncomputable def tableTwoMultiPopSIR : MultiPopSIR 3 where
  horizon := 80
  horizon_pos := by norm_num
  groupMass := ![3224 / 10000, 3164 / 10000, 3612 / 10000]
  groupMass_pos := fun k ↦ by fin_cases k <;> norm_num
  groupMass_sum := by
    rw [Fin.sum_univ_three]
    norm_num
  transmissionRate := ![40 / 100, 35 / 100, 30 / 100]
  transmissionRate_pos := fun k ↦ by fin_cases k <;> norm_num
  vaccineEfficacy := fun _ ↦ 3 / 1000
  vaccineEfficacy_pos := fun _ ↦ by norm_num
  recoveryRate := fun _ ↦ 1 / 7
  recoveryRate_pos := fun _ ↦ by norm_num
  socialCost := fun _ ↦ 1
  socialCost_pos := fun _ ↦ by norm_num
  vaccineCost := ![15 / 1000, 13 / 1000, 9 / 1000]
  vaccineCost_pos := fun k ↦ by fin_cases k <;> norm_num
  infectionCost := ![105 / 100, 1, 80 / 100]
  infectionCost_pos := fun k ↦ by fin_cases k <;> norm_num
  connectivity := fun k l ↦ if k = l then 1 else 925 / 1000
  connectivity_mem_Icc := fun k l ↦ by split_ifs <;> norm_num
  guideline := fun _ _ _ ↦ 9 / 10
  guideline_mem_Ioc := fun _ _ _ _ ↦ ⟨by norm_num, by norm_num⟩
  guideline_continuousOn := fun _ _ ↦ continuousOn_const
  initDist := fun _ ↦ WithLp.toLp 2 fun
    | .S => 99 / 100
    | .I => 1 / 100
    | .R => 0
  initDist_mem_simplex := by
    intro _
    refine ⟨fun e ↦ by cases e <;> norm_num, ?_⟩
    simp only [sum_epidemicState]
    norm_num

theorem modelRegularity_tableTwoMultiPopSIR : ModelRegularity tableTwoMultiPopSIR := by
  intro k
  refine ⟨k, ?_, ?_⟩
  · norm_num [tableTwoMultiPopSIR]
  · simp [tableTwoMultiPopSIR]

end Benchmarks

end Papers.arxiv_2604_22946
