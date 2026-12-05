module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annika Buchholz, Stephanie Riedmüller,
   Matthew Passage, Janina Zittel, "Benchmarking Realistic Synthetic Instances Against a
   Large-Scale District Heating Network: A Multi-Objective Optimization Study for Berlin",
   arXiv:2606.02195, https://arxiv.org/abs/2606.02195. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.UnitCommitment.MinUpDown
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2606_02195.Components
public import Papers.arxiv_2606_02195.NetworkModel

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Mixed-Integer Program Formulation for Multi-Energy District Heating Operations

This module formalizes the mixed-integer linear programming (MIP) unit commitment and network
flow formulation from Section 4.1 (`\label{mip}`–`\label{eq:capacities}`) of Buchholz,
Riedmüller, Passage, and Zittel (`arXiv:2606.02195`) under standard Lean axioms.

1. **MIP parameter, decision, and objective structures (`HeatingMipParams`,
   `HeatingMipDecision`, `HeatingMipCostWeights`)**:
   demand profiles, per-converter conversion maps, minimum up/down-time index sets, ramping
   limits, time-varying storage loss/load/unload coefficients, global capacity bounds, binary
   commitment/status-change variables, converter/storage inflows and outflows, storage levels,
   market purchases/sales, and the tri-objective cost/emissions/CHP-heat criteria.
2. **Constraint predicates (`IsBinaryVars`, `IsNonnegFlows`, `SatisfiesBalance`,
   `SatisfiesConversion`, `SatisfiesLiteralActivation`, `SatisfiesRepairedActivation`,
   `SatisfiesMinUpDown`, `SatisfiesRamping`, `SatisfiesStorage`, `SatisfiesCapacities`,
   `IsRepairedFeasible`, `IsLiteralFeasible`)**:
   both the literal source activation constraint and the repaired start-up constraint replacing
   `1 - z_{i,t}` by `1 - z_{i,t-1}` (with `s_{i,0} = 0` at `t = 0`), together with forward and
   strictly-past sliding windows (`forwardWindow`, `strictPastWindow`).
3. **Activation erratum disproof (`literalActivation_s_eq_zero`,
   `literalActivation_z_antitone`, `literalActivation_minUpDown_trivial`,
   `literalActivation_infeasible_on_startup`)**:
   proofs that the literal activation inequalities force `s_{i,t} = 0` everywhere, forbid every
   start-up (`z_{i,t+1} ≤ z_{i,t}`), collapse both minimum up/down-time constraints to tautologies,
   and render every feasible start-up schedule infeasible.
4. **Repaired bridges, storage evolution, objective properties, and benchmark witnesses
   (`repairedActivation_eq_startUpVec`, `repairedActivation_minUp_persistence`,
   `repairedActivation_minDown_persistence`, `storage_telescoping`,
   `witness_heatingMip_feasible`, `witness_heatingMip_objectives_pos`)**:
   uniqueness of `s` as `UnitCommitment.startUpVec`, bridges to `UnitCommitment.IsMinUpWindow`,
   `UnitCommitment.IsMinDownWindow`, and `UnitCommitment.IsStartShutConsistent`, closed-form
   storage decay and telescoping, nonnegativity/scaling/sign properties of the three objectives,
   network-role dimension bridges for `modelBaseNetwork`, and a concrete non-degenerate feasible
   six-period instance with nonzero demand, conversion, storage charging/discharging, unit
   start-ups, and strictly positive operational cost, CO₂ emissions, and CHP heat production.

## Main declarations

- `HeatingMipParams`, `HeatingMipDecision`, `HeatingMipCostWeights`, `operationalCost`,
  `operationalCost_zero_sale`, `operationalCost_add_startUp`, `operationalCost_scale`,
  `operationalCost_nonneg_of_zero_sale`, `totalEmissions`, `totalEmissions_nonneg`, `chpHeat`,
  `negChpHeat`, `negChpHeat_eq_neg_chpHeat`, `chpHeat_nonneg`, `negChpHeat_nonpos`,
  `chpHeat_le_totalOut`
- `forwardWindow`, `strictPastWindow`, `IsBinaryVars`, `IsNonnegFlows`, `SatisfiesBalance`,
  `SatisfiesConversion`, `SatisfiesLiteralActivation`, `SatisfiesRepairedActivation`,
  `SatisfiesMinUpDown`, `SatisfiesRamping`, `SatisfiesStorage`, `SatisfiesCapacities`,
  `IsRepairedFeasible`, `IsLiteralFeasible`
- `literalActivation_s_eq_zero`, `literalActivation_z_antitone`,
  `literalActivation_minUpDown_trivial`, `literalActivation_infeasible_on_startup`
- `repairedActivation_eq_startUpVec`, `repairedActivation_startShutConsistent`,
  `satisfiesMinUpDown_mem_eq_one`, `repairedActivation_minUp_persistence`,
  `repairedActivation_minDown_persistence`, `backwardWindow_minUp_forbids_startup`
- `storage_step`, `storage_const_decay`, `storage_telescoping`, `witness_heatingMip_feasible`,
  `witness_heatingMip_objectives_pos`

## Source correspondence

- `main.tex`, Section 4.1 (`MIP formulation`):
  - Objective `\label{mip}`: `HeatingMipCostWeights`, `operationalCost`, `totalEmissions`,
    `chpHeat`, `negChpHeat`, `witness_heatingMip_objectives_pos`.
  - Balance `\label{eq:balance}`: `SatisfiesBalance`.
  - Conversion `\label{eq:conversion}`: `SatisfiesConversion`.
  - Activation `\label{eq:activation}`: `SatisfiesLiteralActivation`,
    `SatisfiesRepairedActivation`.
  - Minimum up/down times `\label{eq:minupdown}`: `SatisfiesMinUpDown`, `forwardWindow`,
    `strictPastWindow`.
  - Ramping `\label{eq:ramping}`: `SatisfiesRamping`.
  - Storage dynamics `\label{eq:storage}`: `SatisfiesStorage`, `storage_telescoping`.
  - Capacity bounds `\label{eq:capacities}`: `SatisfiesCapacities`.

## Formalization Notes

- In `main.tex` (Section 4.1), the
  second inequality of the start-up activation constraint reads `s_{i,t} ≤ 1 - z_{i,t}` rather
  than `s_{i,t} ≤ 1 - z_{i,t-1}`. Together with `s_{i,t} ≤ z_{i,t}` and `s_{i,t}, z_{i,t} ∈ {0,1}`,
  this forces `s_{i,t} = 0` for all `i, t` (`literalActivation_s_eq_zero`), implies
  `z_{i,t+1} ≤ z_{i,t}` (`literalActivation_z_antitone`), makes `\label{eq:minupdown}` vacuous
  (`literalActivation_minUpDown_trivial`), and excludes every trajectory in which any unit starts
  up (`literalActivation_infeasible_on_startup`). Replacing `1 - z_{i,t}` by `1 - z_{i,t-1}`
  for `t > 0` and fixing `s_{i,0} = 0` (`SatisfiesRepairedActivation`) restores exact agreement
  with `UnitCommitment.startUpVec` (`repairedActivation_eq_startUpVec`) and admits realistic
  start-up schedules (`witness_heatingMip_feasible`).
-/

@[expose] public section

namespace Papers.arxiv_2606_02195

open Finset PaperLib

/-! ### Parameters, decision variables, and objective criteria -/

section Structures

/-- Input parameters for the discrete-time multi-energy district heating MIP over unit set `I`,
storage set `K`, resource set `R`, and `T` time steps. -/
@[ext]
structure HeatingMipParams (I K R : Type*) (T : ℕ) where
  /-- Resource demand profile `d_t^r`. -/
  demand : R → Fin T → ℝ
  /-- Conversion map `φ_{i,t}^{r₁, r₂}` mapping input flow of `r₁` to output flow of `r₂`. -/
  convMap : I → Fin T → R → R → ℝ → ℝ
  /-- Minimum up-time window `T^{up}_{i,t}` for unit `i` at step `t`. -/
  minUpWindow : I → Fin T → Finset (Fin T)
  /-- Minimum down-time window `T^{down}_{i,t}` for unit `i` at step `t`. -/
  minDownWindow : I → Fin T → Finset (Fin T)
  /-- Upward ramping limit `a_i^{up}` for unit `i`. -/
  rampUp : I → ℝ
  /-- Downward ramping limit `a_i^{down}` for unit `i`. -/
  rampDown : I → ℝ
  /-- Storage retention factor `a_{t,k}^{loss}` at step `t` for storage `k`. -/
  lossCoeff : Fin T → K → ℝ
  /-- Storage charging efficiency `a_{t,k}^{load}` at step `t` for storage `k`. -/
  loadCoeff : Fin T → K → ℝ
  /-- Storage discharging coefficient `a_{t,k}^{unload}` at step `t` for storage `k`. -/
  unloadCoeff : Fin T → K → ℝ
  /-- Global lower capacity bound `q_{min}`. -/
  qMin : ℝ
  /-- Global upper capacity bound `q_{max}`. -/
  qMax : ℝ

/-- Decision variables for the discrete-time multi-energy district heating MIP. -/
@[ext]
structure HeatingMipDecision (I K R : Type*) (T : ℕ) where
  /-- Unit commitment status `z_{i,t}`. -/
  z : I → Fin T → ℝ
  /-- Unit start-up status-change indicator `s_{i,t}`. -/
  s : I → Fin T → ℝ
  /-- Incoming resource flow `x_{t, i^{in}}^r` into converter `i`. -/
  xIn : I → R → Fin T → ℝ
  /-- Outgoing resource flow `x_{t, i^{out}}^r` from converter `i`. -/
  xOut : I → R → Fin T → ℝ
  /-- Incoming charging flow `x_{t, k^{in}}^r` into storage `k`. -/
  kIn : K → R → Fin T → ℝ
  /-- Outgoing discharging flow `x_{t, k^{out}}^r` from storage `k`. -/
  kOut : K → R → Fin T → ℝ
  /-- Storage level `h_{t,k}^r` of resource `r` in storage `k` at step `t`. -/
  h : K → R → Fin T → ℝ
  /-- Purchased resource flow `p_t^r`. -/
  p : R → Fin T → ℝ
  /-- Sold resource flow `e_t^r`. -/
  e : R → Fin T → ℝ

/-- Cost, emission, and CHP-designation weights for the tri-objective MIP criteria. -/
@[ext]
structure HeatingMipCostWeights (I R : Type*) (T : ℕ) where
  /-- Market purchase price for resource `r` at time step `t`. -/
  purchasePrice : R → Fin T → ℝ
  /-- Market sale revenue price for resource `r` at time step `t`. -/
  salePrice : R → Fin T → ℝ
  /-- Start-up cost per activation of generating unit `i`. -/
  startUpCost : I → ℝ
  /-- Resource emission factor `r_f` per unit of converter input flow. -/
  emissionFactor : R → ℝ
  /-- Emission certificate price `r_c` at time step `t`. -/
  emissionPrice : Fin T → ℝ
  /-- Subset of generating units classified as combined heat and power (CHP) plants. -/
  chpUnits : Finset I
  /-- Resource representing thermal district heating energy. -/
  heatResource : R

end Structures

/-! ### Tri-objective evaluation functionals -/

section Objectives
variable {I K R : Type*} {T : ℕ}

/-- Total operational cost combining net resource procurement and unit start-up costs. -/
def operationalCost [Fintype I] [Fintype R]
    (W : HeatingMipCostWeights I R T) (d : HeatingMipDecision I K R T) : ℝ :=
  (∑ t : Fin T, ∑ r : R, (W.purchasePrice r t * d.p r t - W.salePrice r t * d.e r t)) +
    ∑ t : Fin T, ∑ i : I, W.startUpCost i * d.s i t

lemma operationalCost_def [Fintype I] [Fintype R]
    (W : HeatingMipCostWeights I R T) (d : HeatingMipDecision I K R T) :
    operationalCost W d =
      (∑ t : Fin T, ∑ r : R, (W.purchasePrice r t * d.p r t - W.salePrice r t * d.e r t)) +
        ∑ t : Fin T, ∑ i : I, W.startUpCost i * d.s i t := rfl

/-- When all resource sale prices vanish, `operationalCost` reduces to total resource purchase
costs plus unit start-up costs. -/
theorem operationalCost_zero_sale [Fintype I] [Fintype R]
    {W : HeatingMipCostWeights I R T} {d : HeatingMipDecision I K R T}
    (hsale : ∀ r : R, ∀ t : Fin T, W.salePrice r t = 0) :
    operationalCost W d =
      (∑ t : Fin T, ∑ r : R, W.purchasePrice r t * d.p r t) +
        ∑ t : Fin T, ∑ i : I, W.startUpCost i * d.s i t := by
  simp only [operationalCost_def]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  rw [hsale r t, zero_mul, sub_zero]

/-- Shifting unit start-up costs by `c : I → ℝ` increases `operationalCost` by the weighted
sum of start-up indicators `∑ t, ∑ i, c i * d.s i t`. -/
theorem operationalCost_add_startUp [Fintype I] [Fintype R]
    (W : HeatingMipCostWeights I R T) (d : HeatingMipDecision I K R T) (c : I → ℝ) :
    operationalCost { W with startUpCost := fun i ↦ W.startUpCost i + c i } d =
      operationalCost W d + ∑ t : Fin T, ∑ i : I, c i * d.s i t := by
  simp only [operationalCost_def, add_mul, Finset.sum_add_distrib]
  ring

/-- Scaling purchase prices, sale prices, and start-up costs by `c` scales `operationalCost`
by `c`. -/
theorem operationalCost_scale [Fintype I] [Fintype R]
    (c : ℝ) (W : HeatingMipCostWeights I R T) (d : HeatingMipDecision I K R T) :
    operationalCost
      { W with
        purchasePrice := fun r t ↦ c * W.purchasePrice r t
        salePrice := fun r t ↦ c * W.salePrice r t
        startUpCost := fun i ↦ c * W.startUpCost i } d =
      c * operationalCost W d := by
  simp only [operationalCost_def, mul_add, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring

/-- Total CO2 emissions aggregated via `emissionCost` over all converters and input resources. -/
def totalEmissions [Fintype I] [Fintype R]
    (W : HeatingMipCostWeights I R T) (d : HeatingMipDecision I K R T) : ℝ :=
  ∑ t : Fin T, ∑ i : I, ∑ r : R,
    emissionCost (W.emissionFactor r) (W.emissionPrice t) (d.xIn i r t)

lemma totalEmissions_def [Fintype I] [Fintype R]
    (W : HeatingMipCostWeights I R T) (d : HeatingMipDecision I K R T) :
    totalEmissions W d = ∑ t : Fin T, ∑ i : I, ∑ r : R,
      emissionCost (W.emissionFactor r) (W.emissionPrice t) (d.xIn i r t) := rfl

/-- Total heat production from combined heat and power (CHP) units. -/
def chpHeat (W : HeatingMipCostWeights I R T) (d : HeatingMipDecision I K R T) : ℝ :=
  ∑ t : Fin T, ∑ i ∈ W.chpUnits, d.xOut i W.heatResource t

lemma chpHeat_def (W : HeatingMipCostWeights I R T) (d : HeatingMipDecision I K R T) :
    chpHeat W d = ∑ t : Fin T, ∑ i ∈ W.chpUnits, d.xOut i W.heatResource t := rfl

/-- Negative total heat production from combined heat and power units (to be minimized). -/
def negChpHeat (W : HeatingMipCostWeights I R T) (d : HeatingMipDecision I K R T) : ℝ :=
  - ∑ t : Fin T, ∑ i ∈ W.chpUnits, d.xOut i W.heatResource t

lemma negChpHeat_def (W : HeatingMipCostWeights I R T) (d : HeatingMipDecision I K R T) :
    negChpHeat W d = - ∑ t : Fin T, ∑ i ∈ W.chpUnits, d.xOut i W.heatResource t := rfl

@[simp, grind =]
theorem negChpHeat_eq_neg_chpHeat (W : HeatingMipCostWeights I R T)
    (d : HeatingMipDecision I K R T) :
    negChpHeat W d = -chpHeat W d := rfl

end Objectives

/-! ### Sliding time windows and MIP constraint predicates -/

section Windows

/-- Forward sliding window `{τ : Fin T | t ≤ τ < t + m}` starting at `t`, dual to
`UnitCommitment.backwardWindow`. -/
def forwardWindow (T m : ℕ) (t : Fin T) : Finset (Fin T) :=
  Finset.univ.filter fun τ : Fin T ↦ τ.val + 1 ≤ t.val + m ∧ t.val ≤ τ.val

lemma forwardWindow_def (T m : ℕ) (t : Fin T) : forwardWindow T m t =
    Finset.univ.filter fun τ : Fin T ↦ τ.val + 1 ≤ t.val + m ∧ t.val ≤ τ.val := rfl

@[simp, grind =] theorem mem_forwardWindow {T m : ℕ} {t τ : Fin T} :
    τ ∈ forwardWindow T m t ↔ τ.val + 1 ≤ t.val + m ∧ t.val ≤ τ.val := by simp [forwardWindow]

/-- Membership duality between `forwardWindow` and `UnitCommitment.backwardWindow`. -/
theorem mem_forwardWindow_iff_mem_backwardWindow {T m : ℕ} {t τ : Fin T} :
    τ ∈ forwardWindow T m t ↔ t ∈ UnitCommitment.backwardWindow T m τ := by
  rw [mem_forwardWindow, UnitCommitment.backwardWindow_def, Finset.mem_filter]
  simp

@[simp, grind =] theorem forwardWindow_zero {T : ℕ} (t : Fin T) : forwardWindow T 0 t = ∅ := by
  ext τ; simp only [mem_forwardWindow, Finset.notMem_empty, iff_false]; omega

@[simp, grind =] theorem forwardWindow_one {T : ℕ} (t : Fin T) : forwardWindow T 1 t = {t} := by
  ext τ; simp only [mem_forwardWindow, Finset.mem_singleton, Fin.ext_iff]; omega

/-- Strictly past sliding window `{τ : Fin T | t - m ≤ τ < t}` preceding `t`. -/
def strictPastWindow (T m : ℕ) (t : Fin T) : Finset (Fin T) :=
  Finset.univ.filter fun τ : Fin T ↦ t.val ≤ τ.val + m ∧ τ.val < t.val

lemma strictPastWindow_def (T m : ℕ) (t : Fin T) : strictPastWindow T m t =
    Finset.univ.filter fun τ : Fin T ↦ t.val ≤ τ.val + m ∧ τ.val < t.val := rfl

@[simp, grind =] theorem mem_strictPastWindow {T m : ℕ} {t τ : Fin T} :
    τ ∈ strictPastWindow T m t ↔ t.val ≤ τ.val + m ∧ τ.val < t.val := by simp [strictPastWindow]

@[simp, grind =] theorem strictPastWindow_zero {T : ℕ} (t : Fin T) :
    strictPastWindow T 0 t = ∅ := by
  ext τ; simp only [mem_strictPastWindow, Finset.notMem_empty, iff_false]; omega

end Windows

section Constraints
variable {I K R : Type*} {T : ℕ}

/-- Binary integrality `z_{i,t}, s_{i,t} ∈ {0, 1}` for all units and time steps. -/
def IsBinaryVars (d : HeatingMipDecision I K R T) : Prop :=
  ∀ i : I, ∀ t : Fin T, (d.z i t = 0 ∨ d.z i t = 1) ∧ (d.s i t = 0 ∨ d.s i t = 1)

lemma isBinaryVars_def (d : HeatingMipDecision I K R T) :
    IsBinaryVars d ↔
      ∀ i : I, ∀ t : Fin T, (d.z i t = 0 ∨ d.z i t = 1) ∧ (d.s i t = 0 ∨ d.s i t = 1) := Iff.rfl

/-- Nonnegativity `0 ≤ x_{in}, x_{out}, k_{in}, k_{out}, p, e` of all resource flow variables. -/
def IsNonnegFlows (d : HeatingMipDecision I K R T) : Prop :=
  (∀ i : I, ∀ r : R, ∀ t : Fin T, 0 ≤ d.xIn i r t ∧ 0 ≤ d.xOut i r t) ∧
    (∀ k : K, ∀ r : R, ∀ t : Fin T, 0 ≤ d.kIn k r t ∧ 0 ≤ d.kOut k r t) ∧
    (∀ r : R, ∀ t : Fin T, 0 ≤ d.p r t ∧ 0 ≤ d.e r t)

lemma isNonnegFlows_def (d : HeatingMipDecision I K R T) :
    IsNonnegFlows d ↔
      (∀ i : I, ∀ r : R, ∀ t : Fin T, 0 ≤ d.xIn i r t ∧ 0 ≤ d.xOut i r t) ∧
        (∀ k : K, ∀ r : R, ∀ t : Fin T, 0 ≤ d.kIn k r t ∧ 0 ≤ d.kOut k r t) ∧
        (∀ r : R, ∀ t : Fin T, 0 ≤ d.p r t ∧ 0 ≤ d.e r t) := Iff.rfl

/-- Nodal and system-wide resource balance at every resource `r` and time step `t`. -/
def SatisfiesBalance [Fintype I] [Fintype K]
    (P : HeatingMipParams I K R T) (d : HeatingMipDecision I K R T) : Prop :=
  ∀ r : R, ∀ t : Fin T,
    (∑ i : I, d.xOut i r t) + (∑ k : K, d.kOut k r t) + d.p r t =
      P.demand r t + (∑ i : I, d.xIn i r t) + (∑ k : K, d.kIn k r t) + d.e r t

lemma satisfiesBalance_def [Fintype I] [Fintype K]
    (P : HeatingMipParams I K R T) (d : HeatingMipDecision I K R T) :
    SatisfiesBalance P d ↔ ∀ r : R, ∀ t : Fin T,
      (∑ i : I, d.xOut i r t) + (∑ k : K, d.kOut k r t) + d.p r t =
        P.demand r t + (∑ i : I, d.xIn i r t) + (∑ k : K, d.kIn k r t) + d.e r t := Iff.rfl

/-- Resource conversion constraint `x_{t, i^{out}}^{r₂} = φ_{i,t}^{r₁, r₂}(x_{t, i^{in}}^{r₁})`.
-/
def SatisfiesConversion (P : HeatingMipParams I K R T)
    (d : HeatingMipDecision I K R T) : Prop :=
  ∀ i : I, ∀ t : Fin T, ∀ r₁ r₂ : R, d.xOut i r₂ t = P.convMap i t r₁ r₂ (d.xIn i r₁ t)

lemma satisfiesConversion_def (P : HeatingMipParams I K R T)
    (d : HeatingMipDecision I K R T) : SatisfiesConversion P d ↔
      ∀ i : I, ∀ t : Fin T, ∀ r₁ r₂ : R,
        d.xOut i r₂ t = P.convMap i t r₁ r₂ (d.xIn i r₁ t) := Iff.rfl

/-- Literal source activation constraints (`s_{i,t} ≤ z_{i,t}`, `s_{i,t} ≤ 1 - z_{i,t}`, and
`s_{i,k+1} ≥ z_{i,k+1} - z_{i,k}` for `k + 1 < T`). -/
def SatisfiesLiteralActivation (d : HeatingMipDecision I K R T) : Prop :=
  (∀ i : I, ∀ t : Fin T, d.s i t ≤ d.z i t ∧ d.s i t ≤ 1 - d.z i t) ∧
    (∀ i : I, ∀ k : ℕ, ∀ hk : k + 1 < T,
      d.z i ⟨k + 1, hk⟩ - d.z i ⟨k, Nat.lt_of_succ_lt hk⟩ ≤ d.s i ⟨k + 1, hk⟩)

lemma satisfiesLiteralActivation_def (d : HeatingMipDecision I K R T) :
    SatisfiesLiteralActivation d ↔
      (∀ i : I, ∀ t : Fin T, d.s i t ≤ d.z i t ∧ d.s i t ≤ 1 - d.z i t) ∧
        (∀ i : I, ∀ k : ℕ, ∀ hk : k + 1 < T,
          d.z i ⟨k + 1, hk⟩ - d.z i ⟨k, Nat.lt_of_succ_lt hk⟩ ≤ d.s i ⟨k + 1, hk⟩) := Iff.rfl

/-- Repaired start-up activation constraints: `s_{i,0} = 0` when `0 < T`, `s_{i,t} ≤ z_{i,t}`,
`s_{i,k+1} ≤ 1 - z_{i,k}`, and `s_{i,k+1} ≥ z_{i,k+1} - z_{i,k}` for `k + 1 < T`. -/
def SatisfiesRepairedActivation (d : HeatingMipDecision I K R T) : Prop :=
  (∀ i : I, ∀ h0 : 0 < T, d.s i ⟨0, h0⟩ = 0) ∧
    (∀ i : I, ∀ t : Fin T, d.s i t ≤ d.z i t) ∧
    (∀ i : I, ∀ k : ℕ, ∀ hk : k + 1 < T,
      d.s i ⟨k + 1, hk⟩ ≤ 1 - d.z i ⟨k, Nat.lt_of_succ_lt hk⟩ ∧
        d.z i ⟨k + 1, hk⟩ - d.z i ⟨k, Nat.lt_of_succ_lt hk⟩ ≤ d.s i ⟨k + 1, hk⟩)

lemma satisfiesRepairedActivation_def (d : HeatingMipDecision I K R T) :
    SatisfiesRepairedActivation d ↔
      (∀ i : I, ∀ h0 : 0 < T, d.s i ⟨0, h0⟩ = 0) ∧
        (∀ i : I, ∀ t : Fin T, d.s i t ≤ d.z i t) ∧
        (∀ i : I, ∀ k : ℕ, ∀ hk : k + 1 < T,
          d.s i ⟨k + 1, hk⟩ ≤ 1 - d.z i ⟨k, Nat.lt_of_succ_lt hk⟩ ∧
            d.z i ⟨k + 1, hk⟩ - d.z i ⟨k, Nat.lt_of_succ_lt hk⟩ ≤ d.s i ⟨k + 1, hk⟩) := Iff.rfl

/-- Minimum up-time and minimum down-time window inequalities. -/
def SatisfiesMinUpDown (P : HeatingMipParams I K R T)
    (d : HeatingMipDecision I K R T) : Prop :=
  ∀ i : I, ∀ t : Fin T,
    (∑ τ ∈ P.minUpWindow i t, (d.s i t - d.z i τ)) ≤ 0 ∧
      (∑ τ ∈ P.minDownWindow i t, (d.s i t + d.z i τ - 1)) ≤ 0

lemma satisfiesMinUpDown_def (P : HeatingMipParams I K R T) (d : HeatingMipDecision I K R T) :
    SatisfiesMinUpDown P d ↔ ∀ i : I, ∀ t : Fin T,
      (∑ τ ∈ P.minUpWindow i t, (d.s i t - d.z i τ)) ≤ 0 ∧
        (∑ τ ∈ P.minDownWindow i t, (d.s i t + d.z i τ - 1)) ≤ 0 := Iff.rfl

/-- Upward and downward converter output ramping constraints for every transition `t + 1 < T`. -/
def SatisfiesRamping (P : HeatingMipParams I K R T)
    (d : HeatingMipDecision I K R T) : Prop :=
  ∀ i : I, ∀ r : R, ∀ t : Fin T, ∀ ht : t.val + 1 < T,
    d.xOut i r ⟨t.val + 1, ht⟩ - d.xOut i r t ≤ P.rampUp i ∧
      d.xOut i r t - d.xOut i r ⟨t.val + 1, ht⟩ ≤ P.rampDown i

lemma satisfiesRamping_def (P : HeatingMipParams I K R T) (d : HeatingMipDecision I K R T) :
    SatisfiesRamping P d ↔ ∀ i : I, ∀ r : R, ∀ t : Fin T, ∀ ht : t.val + 1 < T,
      d.xOut i r ⟨t.val + 1, ht⟩ - d.xOut i r t ≤ P.rampUp i ∧
        d.xOut i r t - d.xOut i r ⟨t.val + 1, ht⟩ ≤ P.rampDown i := Iff.rfl

/-- Linear discrete-time storage dynamics `h_{t+1,k}^r = a^{loss} h_{t,k}^r + a^{load} x_{in} -
a^{unload} x_{out}` for `t + 1 < T`. -/
def SatisfiesStorage (P : HeatingMipParams I K R T)
    (d : HeatingMipDecision I K R T) : Prop :=
  ∀ k : K, ∀ r : R, ∀ t : Fin T, ∀ ht : t.val + 1 < T,
    d.h k r ⟨t.val + 1, ht⟩ =
      P.lossCoeff t k * d.h k r t +
        P.loadCoeff t k * d.kIn k r t - P.unloadCoeff t k * d.kOut k r t

lemma satisfiesStorage_def (P : HeatingMipParams I K R T) (d : HeatingMipDecision I K R T) :
    SatisfiesStorage P d ↔ ∀ k : K, ∀ r : R, ∀ t : Fin T, ∀ ht : t.val + 1 < T,
      d.h k r ⟨t.val + 1, ht⟩ = P.lossCoeff t k * d.h k r t +
        P.loadCoeff t k * d.kIn k r t - P.unloadCoeff t k * d.kOut k r t := Iff.rfl

/-- Global upper and lower capacity limits `q_{min} ≤ h, x, p, e ≤ q_{max}`. -/
def SatisfiesCapacities (P : HeatingMipParams I K R T)
    (d : HeatingMipDecision I K R T) : Prop :=
  (∀ k : K, ∀ r : R, ∀ t : Fin T,
    P.qMin ≤ d.h k r t ∧ d.h k r t ≤ P.qMax ∧
      P.qMin ≤ d.kIn k r t ∧ d.kIn k r t ≤ P.qMax ∧
      P.qMin ≤ d.kOut k r t ∧ d.kOut k r t ≤ P.qMax) ∧
    (∀ i : I, ∀ r : R, ∀ t : Fin T,
      P.qMin ≤ d.xIn i r t ∧ d.xIn i r t ≤ P.qMax ∧
        P.qMin ≤ d.xOut i r t ∧ d.xOut i r t ≤ P.qMax) ∧
    (∀ r : R, ∀ t : Fin T,
      P.qMin ≤ d.p r t ∧ d.p r t ≤ P.qMax ∧ P.qMin ≤ d.e r t ∧ d.e r t ≤ P.qMax)

lemma satisfiesCapacities_def (P : HeatingMipParams I K R T) (d : HeatingMipDecision I K R T) :
    SatisfiesCapacities P d ↔
      (∀ k : K, ∀ r : R, ∀ t : Fin T, P.qMin ≤ d.h k r t ∧ d.h k r t ≤ P.qMax ∧
        P.qMin ≤ d.kIn k r t ∧ d.kIn k r t ≤ P.qMax ∧
        P.qMin ≤ d.kOut k r t ∧ d.kOut k r t ≤ P.qMax) ∧
      (∀ i : I, ∀ r : R, ∀ t : Fin T, P.qMin ≤ d.xIn i r t ∧ d.xIn i r t ≤ P.qMax ∧
        P.qMin ≤ d.xOut i r t ∧ d.xOut i r t ≤ P.qMax) ∧
      (∀ r : R, ∀ t : Fin T, P.qMin ≤ d.p r t ∧ d.p r t ≤ P.qMax ∧
        P.qMin ≤ d.e r t ∧ d.e r t ≤ P.qMax) := Iff.rfl

/-- Full feasibility under the repaired start-up activation constraint. -/
def IsRepairedFeasible [Fintype I] [Fintype K]
    (P : HeatingMipParams I K R T) (d : HeatingMipDecision I K R T) : Prop :=
  IsBinaryVars d ∧ IsNonnegFlows d ∧ SatisfiesBalance P d ∧ SatisfiesConversion P d ∧
    SatisfiesRepairedActivation d ∧ SatisfiesMinUpDown P d ∧ SatisfiesRamping P d ∧
    SatisfiesStorage P d ∧ SatisfiesCapacities P d

lemma isRepairedFeasible_def [Fintype I] [Fintype K]
    (P : HeatingMipParams I K R T) (d : HeatingMipDecision I K R T) :
    IsRepairedFeasible P d ↔
      IsBinaryVars d ∧ IsNonnegFlows d ∧ SatisfiesBalance P d ∧ SatisfiesConversion P d ∧
        SatisfiesRepairedActivation d ∧ SatisfiesMinUpDown P d ∧ SatisfiesRamping P d ∧
        SatisfiesStorage P d ∧ SatisfiesCapacities P d := Iff.rfl

/-- Full feasibility under the literal source activation constraint. -/
def IsLiteralFeasible [Fintype I] [Fintype K]
    (P : HeatingMipParams I K R T) (d : HeatingMipDecision I K R T) : Prop :=
  IsBinaryVars d ∧ IsNonnegFlows d ∧ SatisfiesBalance P d ∧ SatisfiesConversion P d ∧
    SatisfiesLiteralActivation d ∧ SatisfiesMinUpDown P d ∧ SatisfiesRamping P d ∧
    SatisfiesStorage P d ∧ SatisfiesCapacities P d

lemma isLiteralFeasible_def [Fintype I] [Fintype K]
    (P : HeatingMipParams I K R T) (d : HeatingMipDecision I K R T) :
    IsLiteralFeasible P d ↔
      IsBinaryVars d ∧ IsNonnegFlows d ∧ SatisfiesBalance P d ∧ SatisfiesConversion P d ∧
        SatisfiesLiteralActivation d ∧ SatisfiesMinUpDown P d ∧ SatisfiesRamping P d ∧
        SatisfiesStorage P d ∧ SatisfiesCapacities P d := Iff.rfl

end Constraints

/-! ### Activation constraint erratum analysis -/

section ActivationErratum
variable {I K R : Type*} {T : ℕ}

/-- Under binary status variables and `SatisfiesLiteralActivation`, every status-change variable
`d.s i t` is forced to zero. -/
theorem literalActivation_s_eq_zero {d : HeatingMipDecision I K R T}
    (hbin : IsBinaryVars d) (hlit : SatisfiesLiteralActivation d)
    (i : I) (t : Fin T) : d.s i t = 0 := by
  obtain ⟨hz, hs⟩ := hbin i t
  obtain ⟨h1, h2⟩ := hlit.1 i t
  rcases hz with hz | hz <;> rcases hs with hs | hs <;> linarith

/-- Under binary status variables and `SatisfiesLiteralActivation`, every unit commitment trajectory
`d.z i` is nonincreasing (`d.z i (k + 1) ≤ d.z i k`), prohibiting start-ups. -/
theorem literalActivation_z_antitone {d : HeatingMipDecision I K R T}
    (hbin : IsBinaryVars d) (hlit : SatisfiesLiteralActivation d)
    (i : I) {k : ℕ} (hk : k + 1 < T) :
    d.z i ⟨k + 1, hk⟩ ≤ d.z i ⟨k, Nat.lt_of_succ_lt hk⟩ :=
  by linarith [literalActivation_s_eq_zero hbin hlit i ⟨k + 1, hk⟩, hlit.2 i k hk]

/-- Whenever `d.s i t = 0` and `0 ≤ d.z i t ≤ 1`, `SatisfiesMinUpDown P d` holds vacuously for
arbitrary minimum up/down-time window sets. -/
theorem literalActivation_minUpDown_trivial (P : HeatingMipParams I K R T)
    {d : HeatingMipDecision I K R T}
    (hs : ∀ i : I, ∀ t : Fin T, d.s i t = 0)
    (hz : ∀ i : I, ∀ t : Fin T, 0 ≤ d.z i t ∧ d.z i t ≤ 1) :
    SatisfiesMinUpDown P d := by
  intro i t
  refine ⟨Finset.sum_nonpos fun τ _ ↦ ?_, Finset.sum_nonpos fun τ _ ↦ ?_⟩
  · rw [hs i t, zero_sub]; exact neg_nonpos.mpr (hz i τ).1
  · rw [hs i t, zero_add]; exact sub_nonpos.mpr (hz i τ).2

/-- Combining `literalActivation_s_eq_zero` and `literalActivation_minUpDown_trivial`: any binary
trajectory satisfying `SatisfiesLiteralActivation` satisfies `SatisfiesMinUpDown P d` regardless of
`P.minUpWindow` and `P.minDownWindow`. -/
theorem literalActivation_satisfiesMinUpDown_of_binary (P : HeatingMipParams I K R T)
    {d : HeatingMipDecision I K R T}
    (hbin : IsBinaryVars d) (hlit : SatisfiesLiteralActivation d) :
    SatisfiesMinUpDown P d :=
  literalActivation_minUpDown_trivial P (literalActivation_s_eq_zero hbin hlit) fun i t ↦ by
    rcases (hbin i t).1 with h | h <;> simp [h]

private def startupCounterexampleParams : HeatingMipParams Unit Empty Unit 2 where
  demand _ t := if t.val = 0 then 0 else 8
  convMap _ _ _ _ x := (0.8 : ℝ) * x
  minUpWindow _ t := forwardWindow 2 1 t
  minDownWindow _ t := strictPastWindow 2 1 t
  rampUp _ := 10
  rampDown _ := 10
  lossCoeff _ k := k.elim
  loadCoeff _ k := k.elim
  unloadCoeff _ k := k.elim
  qMin := 0
  qMax := 20

private def startupCounterexampleDecision : HeatingMipDecision Unit Empty Unit 2 where
  z _ t := if t.val = 0 then 0 else 1
  s _ t := if t.val = 0 then 0 else 1
  xIn _ _ t := if t.val = 0 then 0 else 10
  xOut _ _ t := if t.val = 0 then 0 else 8
  kIn k := k.elim
  kOut k := k.elim
  h k := k.elim
  p _ t := if t.val = 0 then 0 else 10
  e _ _ := 0

/-- Concrete counterexample on `I = Unit, K = Empty, R = Unit, T = 2` where a unit turns on at
`t = 1` (`z () 0 = 0`, `z () 1 = 1`): all operational, balance, conversion, min-up/down, ramping,
capacity, and repaired activation constraints hold, yet no `s` satisfies
`SatisfiesLiteralActivation` (nor `IsLiteralFeasible`). -/
theorem literalActivation_infeasible_on_startup :
    ∃ (P : HeatingMipParams Unit Empty Unit 2)
      (d : HeatingMipDecision Unit Empty Unit 2),
      d.z () ⟨0, by omega⟩ = 0 ∧ d.z () ⟨1, by omega⟩ = 1 ∧
        IsRepairedFeasible P d ∧
        (¬ ∃ s : Unit → Fin 2 → ℝ, SatisfiesLiteralActivation { d with s := s }) ∧
        (¬ ∃ s : Unit → Fin 2 → ℝ, IsLiteralFeasible P { d with s := s }) := by
  refine ⟨startupCounterexampleParams, startupCounterexampleDecision,
    by simp [startupCounterexampleDecision], by simp [startupCounterexampleDecision],
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i t; fin_cases t <;> simp [startupCounterexampleDecision]
  · refine ⟨fun i r t ↦ ?_, fun k ↦ k.elim, fun r t ↦ ?_⟩ <;>
      fin_cases t <;> simp [startupCounterexampleDecision]
  · intro r t; fin_cases t <;> simp [startupCounterexampleParams, startupCounterexampleDecision]
  · intro i t r₁ r₂
    fin_cases t <;> simp [startupCounterexampleParams, startupCounterexampleDecision]; norm_num
  · refine ⟨fun i h0 ↦ by simp [startupCounterexampleDecision], fun i t ↦ ?_, fun i k hk ↦ ?_⟩
    · fin_cases t <;> simp [startupCounterexampleDecision]
    · obtain rfl : k = 0 := by omega
      simp [startupCounterexampleDecision]
  · intro i t
    fin_cases t
    · have h00 : strictPastWindow 2 1 (0 : Fin 2) = ∅ := by ext τ; fin_cases τ <;> simp
      simp [startupCounterexampleParams, startupCounterexampleDecision, h00]
    · have h01 : strictPastWindow 2 1 (1 : Fin 2) = {0} := by ext τ; fin_cases τ <;> simp
      simp [startupCounterexampleParams, startupCounterexampleDecision, h01]
  · intro i r t ht
    fin_cases t
    · simp [startupCounterexampleParams, startupCounterexampleDecision]; norm_num
    · simp at ht
  · intro k; exact k.elim
  · refine ⟨fun k ↦ k.elim, fun i r t ↦ ?_, fun r t ↦ ?_⟩ <;>
      fin_cases t <;> simp [startupCounterexampleParams, startupCounterexampleDecision] <;>
      norm_num
  · rintro ⟨s, hlit⟩
    have h1 := (hlit.1 () ⟨1, by omega⟩).2
    have h2 := hlit.2 () 0 (by omega : 0 + 1 < 2)
    simp only [startupCounterexampleDecision] at h1 h2
    norm_num at h1 h2
    linarith
  · rintro ⟨s, hfeas⟩
    have h1 := (hfeas.2.2.2.2.1.1 () ⟨1, by omega⟩).2
    have h2 := hfeas.2.2.2.2.1.2 () 0 (by omega : 0 + 1 < 2)
    simp only [startupCounterexampleDecision] at h1 h2
    norm_num at h1 h2
    linarith

end ActivationErratum

/-! ### Bridges to `UnitCommitment` under repaired activation -/

section RepairedBridges
variable {I K R : Type*} {T : ℕ}

/-- Under `IsBinaryVars` and `SatisfiesRepairedActivation`, `d.s i` equals the canonical binary
start-up vector `UnitCommitment.startUpVec (d.z i)`. -/
theorem repairedActivation_eq_startUpVec {d : HeatingMipDecision I K R T}
    (hbin : IsBinaryVars d) (hrep : SatisfiesRepairedActivation d)
    (i : I) (t : Fin T) :
    d.s i t = UnitCommitment.startUpVec (d.z i) t := by
  obtain ⟨k, hk⟩ := t
  cases k with
  | zero => rw [hrep.1 i hk, UnitCommitment.startUpVec_def]; simp
  | succ k =>
    have hk' : k < T := Nat.lt_of_succ_lt hk
    rw [UnitCommitment.startUpVec_def]; simp only [Nat.succ_pos', dite_eq_left, Nat.add_sub_cancel]
    have h0 := hrep.2.1 i ⟨k + 1, hk⟩
    obtain ⟨h1, h2⟩ := hrep.2.2 i k hk
    rcases (hbin i ⟨k + 1, hk⟩).1 with hz1 | hz1 <;>
      rcases (hbin i ⟨k, hk'⟩).1 with hz0 | hz0 <;>
      rcases (hbin i ⟨k + 1, hk⟩).2 with hs | hs <;>
      simp [hz1, hz0] <;> linarith

/-- Under `IsBinaryVars` and `SatisfiesRepairedActivation`, `(d.z i, d.s i, shutDownVec (d.z i))`
satisfies `UnitCommitment.IsStartShutConsistent`. -/
theorem repairedActivation_startShutConsistent {d : HeatingMipDecision I K R T}
    (hbin : IsBinaryVars d) (hrep : SatisfiesRepairedActivation d) (i : I) :
    UnitCommitment.IsStartShutConsistent (d.z i) (d.s i) (UnitCommitment.shutDownVec (d.z i)) := by
  have hs : d.s i = UnitCommitment.startUpVec (d.z i) :=
    funext (repairedActivation_eq_startUpVec hbin hrep i)
  rw [hs]
  exact UnitCommitment.startUpVec_shutDownVec_consistent fun t ↦ (hbin i t).1

/-- For any minimum up-time window `P.minUpWindow`, `SatisfiesMinUpDown P d` with `d.z i ≤ 1`
and `d.s i t₀ = 1` forces `d.z i τ = 1` for every `τ ∈ P.minUpWindow i t₀`. -/
theorem satisfiesMinUpDown_mem_eq_one {P : HeatingMipParams I K R T}
    {d : HeatingMipDecision I K R T} {i : I} (hmud : SatisfiesMinUpDown P d)
    (hz : ∀ τ : Fin T, d.z i τ ≤ 1) {t₀ τ : Fin T} (hs : d.s i t₀ = 1)
    (hmem : τ ∈ P.minUpWindow i t₀) : d.z i τ = 1 := by
  have hsum := (hmud i t₀).1
  have hnonneg : ∀ x ∈ P.minUpWindow i t₀, 0 ≤ d.s i t₀ - d.z i x := fun x _ ↦ by
    have := hz x; linarith
  have hle : d.s i t₀ - d.z i τ ≤ ∑ x ∈ P.minUpWindow i t₀, (d.s i t₀ - d.z i x) :=
    Finset.single_le_sum hnonneg hmem
  linarith [hz τ]

private lemma mem_backwardWindow {T m : ℕ} {t h : Fin T} :
    h ∈ UnitCommitment.backwardWindow T m t ↔ t.val + 1 ≤ h.val + m ∧ h.val ≤ t.val := by
  rw [UnitCommitment.backwardWindow_def, Finset.mem_filter]
  simp

private theorem windowSum_le_of_atMostOne {T m : ℕ} {f g : Fin T → ℝ}
    (hf : ∀ h : Fin T, f h = 0 ∨ f h = 1) (hg : ∀ t : Fin T, 0 ≤ g t)
    (hno_two : ∀ {a b : Fin T}, a.val < b.val → b.val < a.val + m → f a = 1 → f b = 1 → False)
    (hact : ∀ {h t : Fin T}, h ∈ UnitCommitment.backwardWindow T m t → f h = 1 → g t = 1)
    (t : Fin T) : UnitCommitment.windowSum m f t ≤ g t := by
  classical
  rw [UnitCommitment.windowSum_def]
  let S : Finset (Fin T) := (UnitCommitment.backwardWindow T m t).filter fun h ↦ f h = 1
  by_cases hS : S.Nonempty
  · obtain ⟨h₀, hh₀⟩ := hS
    simp only [S, Finset.mem_filter, mem_backwardWindow] at hh₀
    have hh₀_mem : h₀ ∈ UnitCommitment.backwardWindow T m t := by
      rw [mem_backwardWindow]; exact hh₀.1
    have hgt : g t = 1 := hact hh₀_mem hh₀.2
    have huniq : ∀ h ∈ UnitCommitment.backwardWindow T m t, f h = if h = h₀ then 1 else 0 := by
      intro h hh
      rw [mem_backwardWindow] at hh
      by_cases heq : h = h₀
      · subst heq; simp [hh₀.2]
      · simp only [heq, ite_false]
        rcases hf h with h0 | h1
        · exact h0
        · exfalso
          rcases Nat.lt_or_gt_of_ne (fun hv ↦ heq (Fin.ext hv)) with hlt | hgt'
          · exact hno_two hlt (by omega) h1 hh₀.2
          · exact hno_two hgt' (by omega) hh₀.2 h1
    rw [Finset.sum_congr rfl huniq, Finset.sum_ite_eq']
    simp [hh₀_mem, hgt]
  · have hzero : ∀ h ∈ UnitCommitment.backwardWindow T m t, f h = 0 := fun h hh ↦ by
      rcases hf h with h0 | h1
      · exact h0
      · exact False.elim (hS ⟨h, Finset.mem_filter.mpr ⟨hh, h1⟩⟩)
    rw [Finset.sum_eq_zero hzero]
    exact hg t

/-- Bridge from `SatisfiesMinUpDown` (with forward up-time window `forwardWindow T mUp`) and
`SatisfiesRepairedActivation` to `UnitCommitment.IsMinUpWindow` and persistence `d.z i τ = 1`. -/
theorem repairedActivation_minUp_persistence {P : HeatingMipParams I K R T}
    {d : HeatingMipDecision I K R T} (hbin : IsBinaryVars d)
    (hrep : SatisfiesRepairedActivation d) (hmud : SatisfiesMinUpDown P d)
    {i : I} {mUp : ℕ} (hwin : ∀ t : Fin T, P.minUpWindow i t = forwardWindow T mUp t) :
    UnitCommitment.IsMinUpWindow mUp (d.z i) (d.s i) ∧
      (∀ t₀ τ : Fin T, d.s i t₀ = 1 → t₀.val ≤ τ.val → τ.val < t₀.val + mUp → d.z i τ = 1) := by
  have hz1 : ∀ τ : Fin T, d.z i τ ≤ 1 := fun τ ↦ by rcases (hbin i τ).1 with h | h <;> linarith
  have hz0 : ∀ τ : Fin T, 0 ≤ d.z i τ := fun τ ↦ by rcases (hbin i τ).1 with h | h <;> linarith
  have hpersist : ∀ t₀ τ : Fin T,
      d.s i t₀ = 1 → t₀.val ≤ τ.val → τ.val < t₀.val + mUp → d.z i τ = 1 := by
    intro t₀ τ hs0 hlo hhi
    exact satisfiesMinUpDown_mem_eq_one hmud hz1 hs0
      (by rw [hwin t₀, mem_forwardWindow]; exact ⟨by omega, hlo⟩)
  have hno_two : ∀ {a b : Fin T}, a.val < b.val → b.val < a.val + mUp →
      d.s i a = 1 → d.s i b = 1 → False := by
    intro a b hab hwin_ab hsa hsb
    let k := b.val - 1
    have hk : k + 1 < T := by dsimp [k]; omega
    have hk_eq : (⟨k + 1, hk⟩ : Fin T) = b := Fin.ext (by dsimp [k]; omega)
    have hact := (hrep.2.2 i k hk).1
    have hzprev : d.z i ⟨k, Nat.lt_of_succ_lt hk⟩ = 1 :=
      hpersist a ⟨k, Nat.lt_of_succ_lt hk⟩ hsa (by dsimp [k]; omega) (by dsimp [k]; omega)
    rw [hk_eq] at hact
    linarith
  refine ⟨fun t ↦ windowSum_le_of_atMostOne (fun h ↦ (hbin i h).2) hz0 hno_two ?_ t, hpersist⟩
  intro h t' hh hs
  rw [mem_backwardWindow] at hh
  exact hpersist h t' hs hh.2 (by omega)

/-- Note on window orientation in `SatisfiesMinUpDown`: if `P.minUpWindow i` is instead set to
`UnitCommitment.backwardWindow T mUp` with `2 ≤ mUp`, then `SatisfiesMinUpDown` forbids every
start-up (`d.s i t = 0` for all `t`). -/
theorem backwardWindow_minUp_forbids_startup {P : HeatingMipParams I K R T}
    {d : HeatingMipDecision I K R T} (hbin : IsBinaryVars d)
    (hrep : SatisfiesRepairedActivation d) (hmud : SatisfiesMinUpDown P d)
    {i : I} {mUp : ℕ} (hm : 2 ≤ mUp)
    (hwin : ∀ t : Fin T, P.minUpWindow i t = UnitCommitment.backwardWindow T mUp t)
    (t : Fin T) : d.s i t = 0 := by
  obtain ⟨k, hk⟩ := t
  cases k with
  | zero => exact hrep.1 i hk
  | succ k =>
    rcases (hbin i ⟨k + 1, hk⟩).2 with hs0 | hs1
    · exact hs0
    · exfalso
      have hk' : k < T := Nat.lt_of_succ_lt hk
      have hact := (hrep.2.2 i k hk).1
      have hz0 : d.z i ⟨k, hk'⟩ = 0 := by rcases (hbin i ⟨k, hk'⟩).1 with h | h <;> linarith
      have hz1 : ∀ τ : Fin T, d.z i τ ≤ 1 := fun τ ↦ by rcases (hbin i τ).1 with h | h <;> linarith
      have hmem : (⟨k, hk'⟩ : Fin T) ∈ P.minUpWindow i ⟨k + 1, hk⟩ := by
        rw [hwin ⟨k + 1, hk⟩, mem_backwardWindow]; dsimp; omega
      have hz_eq := satisfiesMinUpDown_mem_eq_one hmud hz1 hs1 hmem
      linarith

/-- Bridge from `SatisfiesMinUpDown` (with strictly past down-time window
`strictPastWindow T mDown`) and `SatisfiesRepairedActivation` to `UnitCommitment.IsMinDownWindow`
for `UnitCommitment.shutDownVec (d.z i)` and down-time persistence `d.z i τ = 0`. -/
theorem repairedActivation_minDown_persistence {P : HeatingMipParams I K R T}
    {d : HeatingMipDecision I K R T} (hbin : IsBinaryVars d)
    (hrep : SatisfiesRepairedActivation d) (hmud : SatisfiesMinUpDown P d)
    {i : I} {mDown : ℕ} (hwin : ∀ t : Fin T, P.minDownWindow i t = strictPastWindow T mDown t) :
    UnitCommitment.IsMinDownWindow mDown (d.z i) (UnitCommitment.shutDownVec (d.z i)) ∧
      (∀ t₀ τ : Fin T, UnitCommitment.shutDownVec (d.z i) t₀ = 1 →
        t₀.val ≤ τ.val → τ.val < t₀.val + mDown → d.z i τ = 0) := by
  have hz0 : ∀ τ : Fin T, 0 ≤ d.z i τ := fun τ ↦ by rcases (hbin i τ).1 with h | h <;> linarith
  have hz1 : ∀ τ : Fin T, 0 ≤ 1 - d.z i τ := fun τ ↦ by rcases (hbin i τ).1 with h | h <;> linarith
  have hpast : ∀ t' τ : Fin T, d.s i t' = 1 → t'.val ≤ τ.val + mDown → τ.val < t'.val →
      d.z i τ = 0 := by
    intro t' τ hs1 hlo hlt
    have hmem : τ ∈ P.minDownWindow i t' := by rw [hwin t', mem_strictPastWindow]; exact ⟨hlo, hlt⟩
    have hsum := (hmud i t').2
    have hnonneg : ∀ x ∈ P.minDownWindow i t', 0 ≤ d.s i t' + d.z i x - 1 := fun x _ ↦ by
      have := hz0 x; linarith
    have hle := Finset.single_le_sum hnonneg hmem
    linarith [hz0 τ]
  have hpersist : ∀ t₀ τ : Fin T, UnitCommitment.shutDownVec (d.z i) t₀ = 1 →
      t₀.val ≤ τ.val → τ.val < t₀.val + mDown → d.z i τ = 0 := by
    intro t₀ τ hw0 hlo hhi
    have ht0_pos : 0 < t₀.val := by
      rcases Nat.eq_zero_or_pos t₀.val with h0 | hp
      · rw [show t₀ = ⟨0, t₀.pos⟩ from Fin.ext h0, UnitCommitment.shutDownVec_def] at hw0
        simp at hw0
      · exact hp
    let k₀ := t₀.val - 1; have hk₀ : k₀ + 1 < T := by dsimp [k₀]; omega
    have ht0_eq : (⟨k₀ + 1, hk₀⟩ : Fin T) = t₀ := Fin.ext (by dsimp [k₀]; omega)
    rw [← ht0_eq, UnitCommitment.shutDownVec_def] at hw0
    simp only [Nat.succ_pos', dite_eq_left, Nat.add_sub_cancel] at hw0
    split_ifs at hw0 with hpair
    · obtain ⟨hz_k1, hz_k0⟩ := hpair
      rcases (hbin i τ).1 with hτ0 | hτ1
      · exact hτ0
      · exfalso
        have hgt : k₀ + 1 < τ.val := by
          have hne : τ.val ≠ k₀ + 1 := fun heq ↦ by
            rw [show τ = ⟨k₀ + 1, hk₀⟩ from Fin.ext heq, hz_k1] at hτ1; norm_num at hτ1
          dsimp [k₀] at hlo ⊢; omega
        let S : Finset (Fin T) := Finset.univ.filter fun u : Fin T ↦
          k₀ + 1 < u.val ∧ u.val ≤ τ.val ∧ d.z i u = 1
        have hS : S.Nonempty := ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, le_rfl, hτ1⟩⟩
        let u := S.min' hS
        obtain ⟨_, hu_gt, hu_le, hu_one⟩ := Finset.mem_filter.mp (Finset.min'_mem S hS)
        let j := u.val - 1; have hj : j + 1 < T := by dsimp [j]; omega
        have hu_eq : (⟨j + 1, hj⟩ : Fin T) = u := Fin.ext (by dsimp [j]; omega)
        have hz_prev : d.z i ⟨j, Nat.lt_of_succ_lt hj⟩ = 0 := by
          rcases Nat.eq_or_lt_of_le (show k₀ + 1 ≤ j by dsimp [j]; omega) with heq | hlt
          · rw [show (⟨j, Nat.lt_of_succ_lt hj⟩ : Fin T) = ⟨k₀ + 1, hk₀⟩ from Fin.ext heq.symm,
              hz_k1]
          · rcases (hbin i ⟨j, Nat.lt_of_succ_lt hj⟩).1 with hp0 | hp1
            · exact hp0
            · exfalso
              have hp_le := Finset.min'_le S ⟨j, Nat.lt_of_succ_lt hj⟩
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, by dsimp [j] at *; omega, hp1⟩)
              change u.val ≤ j at hp_le; dsimp [j] at hp_le; omega
        have hs_u : d.s i u = 1 := by
          have hact2 := (hrep.2.2 i j hj).2; rw [hu_eq] at hact2
          rcases (hbin i u).2 with hs0 | hs1
          · linarith
          · exact hs1
        have hz_k0_zero := hpast u ⟨k₀, Nat.lt_of_succ_lt hk₀⟩ hs_u
          (by dsimp [k₀] at hhi ⊢; omega) (by dsimp [k₀] at *; omega)
        linarith [hz_k0, hz_k0_zero]
    · norm_num at hw0
  have hno_two : ∀ {a b : Fin T}, a.val < b.val → b.val < a.val + mDown →
      UnitCommitment.shutDownVec (d.z i) a = 1 → UnitCommitment.shutDownVec (d.z i) b = 1 →
      False := by
    intro a b hab hwin_ab hwa hwb
    have hb_pos : 0 < b.val := by omega
    let k := b.val - 1; have hk : k + 1 < T := by dsimp [k]; omega
    rw [← (Fin.ext (by dsimp [k]; omega) : (⟨k + 1, hk⟩ : Fin T) = b),
      UnitCommitment.shutDownVec_def] at hwb
    simp only [Nat.succ_pos', dite_eq_left, Nat.add_sub_cancel] at hwb
    split_ifs at hwb with hpair
    · have hzprev := hpersist a ⟨k, Nat.lt_of_succ_lt hk⟩ hwa
        (by dsimp [k]; omega) (by dsimp [k]; omega)
      linarith [hpair.2]
    · norm_num at hwb
  refine ⟨fun t ↦ windowSum_le_of_atMostOne (UnitCommitment.shutDownVec_binary _) hz1
    hno_two ?_ t, hpersist⟩
  intro h t' hh hw
  rw [mem_backwardWindow] at hh
  rw [hpersist h t' hw hh.2 (by omega), sub_zero]

end RepairedBridges

/-! ### Storage dynamics, objective properties, and network dimensions -/

section StorageAndObjectives
variable {I K R : Type*} {T : ℕ}

/-- One-step storage balance recurrence extracted from `SatisfiesStorage`. -/
theorem storage_step {P : HeatingMipParams I K R T} {d : HeatingMipDecision I K R T}
    (hst : SatisfiesStorage P d) (k : K) (r : R) {j : ℕ} (hj : j + 1 < T) :
    d.h k r ⟨j + 1, hj⟩ =
      P.lossCoeff ⟨j, Nat.lt_of_succ_lt hj⟩ k * d.h k r ⟨j, Nat.lt_of_succ_lt hj⟩ +
        P.loadCoeff ⟨j, Nat.lt_of_succ_lt hj⟩ k * d.kIn k r ⟨j, Nat.lt_of_succ_lt hj⟩ -
        P.unloadCoeff ⟨j, Nat.lt_of_succ_lt hj⟩ k * d.kOut k r ⟨j, Nat.lt_of_succ_lt hj⟩ :=
  hst k r ⟨j, Nat.lt_of_succ_lt hj⟩ hj

/-- Closed-form storage evolution under a constant retention factor `lossCoeff τ k = α`. -/
theorem storage_const_decay {P : HeatingMipParams I K R T} {d : HeatingMipDecision I K R T}
    (hst : SatisfiesStorage P d) {k : K} (r : R) {α : ℝ}
    (hloss : ∀ τ : Fin T, P.lossCoeff τ k = α) (h0 : 0 < T) (t : Fin T) :
    d.h k r t = α ^ t.val * d.h k r ⟨0, h0⟩ +
      ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ s.val < t.val),
        α ^ (t.val - 1 - s.val) *
          (P.loadCoeff s k * d.kIn k r s - P.unloadCoeff s k * d.kOut k r s) := by
  obtain ⟨m, hm⟩ := t
  induction m with
  | zero =>
    have hempty : Finset.univ.filter (fun s : Fin T ↦ s.val < 0) = ∅ := by ext s; simp
    change d.h k r ⟨0, hm⟩ = α ^ 0 * d.h k r ⟨0, h0⟩ +
      ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ s.val < 0),
        α ^ (0 - 1 - s.val) *
          (P.loadCoeff s k * d.kIn k r s - P.unloadCoeff s k * d.kOut k r s)
    rw [hempty, Finset.sum_empty, pow_zero, one_mul, add_zero]
  | succ m ih =>
    have hm' : m < T := Nat.lt_of_succ_lt hm
    let sPrev : Finset (Fin T) := Finset.univ.filter fun s : Fin T ↦ s.val < m
    let sCurr : Finset (Fin T) := Finset.univ.filter fun s : Fin T ↦ s.val < m + 1
    have hnot : (⟨m, hm'⟩ : Fin T) ∉ sPrev := by
      simp only [sPrev, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hset : sCurr = insert ⟨m, hm'⟩ sPrev := by
      ext s; simp only [sCurr, sPrev, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Fin.ext_iff]; omega
    have hstep := storage_step hst k r hm
    rw [hloss ⟨m, hm'⟩] at hstep
    have hih := ih hm'
    dsimp only at hih
    let net : Fin T → ℝ := fun s ↦ P.loadCoeff s k * d.kIn k r s - P.unloadCoeff s k * d.kOut k r s
    have hsum_mul : α * (∑ s ∈ sPrev, α ^ (m - 1 - s.val) * net s) =
        ∑ s ∈ sPrev, α ^ (m + 1 - 1 - s.val) * net s := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hs_lt : s.val < m := (Finset.mem_filter.mp hs).2
      have hexp : m + 1 - 1 - s.val = (m - 1 - s.val) + 1 := by omega
      rw [hexp, pow_succ', mul_assoc]
    have hcur_term : net ⟨m, hm'⟩ = α ^ (m + 1 - 1 - m) * net ⟨m, hm'⟩ := by
      have hexp : m + 1 - 1 - m = 0 := by omega
      rw [hexp, pow_zero, one_mul]
    have hstep' : d.h k r ⟨m + 1, hm⟩ = α * d.h k r ⟨m, hm'⟩ + net ⟨m, hm'⟩ := by
      simpa [net, add_sub_assoc] using hstep
    change d.h k r ⟨m + 1, hm⟩ =
      α ^ (m + 1) * d.h k r ⟨0, h0⟩ + ∑ s ∈ sCurr, α ^ (m + 1 - 1 - s.val) * net s
    rw [hstep', hih, mul_add, ← mul_assoc, ← pow_succ', hsum_mul, hcur_term, add_assoc,
      add_comm (∑ s ∈ sPrev, α ^ (m + 1 - 1 - s.val) * net s), hset, Finset.sum_insert hnot]

/-- Unitwise storage telescoping formula when `P.lossCoeff τ k = 1` for all `τ`. -/
theorem storage_telescoping_of_unit {P : HeatingMipParams I K R T}
    {d : HeatingMipDecision I K R T} (hst : SatisfiesStorage P d) {k : K} (r : R)
    (hloss : ∀ τ : Fin T, P.lossCoeff τ k = 1) (h0 : 0 < T) (t : Fin T) :
    d.h k r t = d.h k r ⟨0, h0⟩ +
      ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ s.val < t.val),
        (P.loadCoeff s k * d.kIn k r s - P.unloadCoeff s k * d.kOut k r s) := by
  simpa using storage_const_decay hst r hloss h0 t

/-- Discrete storage evolution formula when `P.lossCoeff = fun _ _ ↦ 1`. -/
theorem storage_telescoping {P : HeatingMipParams I K R T} {d : HeatingMipDecision I K R T}
    (hst : SatisfiesStorage P d) (hloss : P.lossCoeff = fun _ _ ↦ 1)
    (h0 : 0 < T) (k : K) (r : R) (t : Fin T) :
    d.h k r t = d.h k r ⟨0, h0⟩ +
      ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ s.val < t.val),
        (P.loadCoeff s k * d.kIn k r s - P.unloadCoeff s k * d.kOut k r s) :=
  storage_telescoping_of_unit hst r (fun τ ↦ congrFun (congrFun hloss τ) k) h0 t

/-- Nonnegativity of `operationalCost` under nonnegative purchase prices, zero sale prices,
nonnegative start-up costs, nonnegative flows, and binary commitment/start-up variables. -/
theorem operationalCost_nonneg_of_zero_sale [Fintype I] [Fintype R]
    {W : HeatingMipCostWeights I R T} {d : HeatingMipDecision I K R T}
    (hp : ∀ r : R, ∀ t : Fin T, 0 ≤ W.purchasePrice r t)
    (hsale : ∀ r : R, ∀ t : Fin T, W.salePrice r t = 0)
    (hsu : ∀ i : I, 0 ≤ W.startUpCost i)
    (hfl : IsNonnegFlows d) (hbin : IsBinaryVars d) :
    0 ≤ operationalCost W d := by
  rw [operationalCost_zero_sale hsale]
  refine add_nonneg
    (Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun r _ ↦ mul_nonneg (hp r t) (hfl.2.2 r t).1)
    (Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun i _ ↦ ?_)
  have hs0 : 0 ≤ d.s i t := by rcases (hbin i t).2 with h | h <;> linarith
  exact mul_nonneg (hsu i) hs0

/-- Nonnegativity of `totalEmissions` under nonnegative emission factors, prices, and flows. -/
theorem totalEmissions_nonneg [Fintype I] [Fintype R]
    {W : HeatingMipCostWeights I R T} {d : HeatingMipDecision I K R T}
    (hf : ∀ r : R, 0 ≤ W.emissionFactor r) (hp : ∀ t : Fin T, 0 ≤ W.emissionPrice t)
    (hfl : IsNonnegFlows d) : 0 ≤ totalEmissions W d :=
  Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun r _ ↦
    emissionCost_nonneg (hf r) (hp t) (hfl.1 i r t).1

/-- Nonnegativity of `chpHeat` under nonnegative converter flows. -/
theorem chpHeat_nonneg (W : HeatingMipCostWeights I R T) {d : HeatingMipDecision I K R T}
    (hfl : IsNonnegFlows d) : 0 ≤ chpHeat W d := by
  rw [chpHeat_def]
  exact Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun i _ ↦ (hfl.1 i W.heatResource t).2

/-- Nonpositivity of `negChpHeat` under nonnegative converter flows. -/
theorem negChpHeat_nonpos (W : HeatingMipCostWeights I R T) {d : HeatingMipDecision I K R T}
    (hfl : IsNonnegFlows d) : negChpHeat W d ≤ 0 := by
  rw [negChpHeat_eq_neg_chpHeat, neg_nonpos]
  exact chpHeat_nonneg W hfl

/-- CHP heat production never exceeds total output of `W.heatResource` across all generating
units when converter flows are nonnegative. -/
theorem chpHeat_le_totalOut [Fintype I] (W : HeatingMipCostWeights I R T)
    {d : HeatingMipDecision I K R T} (hfl : IsNonnegFlows d) :
    chpHeat W d ≤ ∑ t : Fin T, ∑ i : I, d.xOut i W.heatResource t := by
  rw [chpHeat_def]
  refine Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    fun i _ _ ↦ (hfl.1 i W.heatResource t).2

/-- Converter vertex subtype extracted from an `EnergyNetwork V`. -/
abbrev NetworkConverters {V : Type*} [Fintype V] (N : EnergyNetwork V) : Type _ :=
  {v : V // v ∈ N.roleNodes .converter}

/-- Storage vertex subtype extracted from an `EnergyNetwork V`. -/
abbrev NetworkStorages {V : Type*} [Fintype V] (N : EnergyNetwork V) : Type _ :=
  {v : V // v ∈ N.roleNodes .storage}

/-- Exact component and resource cardinalities when `HeatingMipParams` is instantiated on the
concrete two-production-site `modelBaseNetwork`. -/
theorem modelBase_mip_cardinalities :
    Fintype.card (NetworkConverters modelBaseNetwork) = 8 ∧
      Fintype.card (NetworkStorages modelBaseNetwork) = 1 ∧
      Fintype.card Resource = 5 := by
  refine ⟨?_, ?_, card_resource⟩
  · rw [Fintype.card_coe]; exact modelBase_roleNodes_cards.1
  · rw [Fintype.card_coe]; exact modelBase_roleNodes_cards.2.1

end StorageAndObjectives

/-! ### Non-degenerate six-period feasible benchmark witness -/

section Witness

private def witnessParams : HeatingMipParams (Fin 2) (Fin 1) (Fin 2) 6 where
  demand
    | 0 => ![0, 0, 0, 0, 0, 0]
    | 1 => ![5, 4, 5, 19, 18, 4]
  convMap i _ r₁ r₂ := linearConversion <| match i, r₁, r₂ with
    | 0, 0, 1 => 0.8 | 0, 1, 1 => 4 | 1, 0, 1 => 0.9 | 1, 1, 1 => 4.5 | _, _, _ => 0
  minUpWindow _ t := forwardWindow 6 2 t
  minDownWindow i t := strictPastWindow 6 (if i = 0 then 1 else 2) t
  rampUp _ := 10
  rampDown _ := 10
  lossCoeff _ _ := 0.9
  loadCoeff _ _ := 1
  unloadCoeff _ _ := 1
  qMin := 0
  qMax := 50

private def witnessDecision : HeatingMipDecision (Fin 2) (Fin 1) (Fin 2) 6 where
  z | 0 => ![0, 1, 1, 1, 1, 1] | 1 => ![0, 0, 0, 1, 1, 0]
  s | 0 => ![0, 1, 0, 0, 0, 0] | 1 => ![0, 0, 0, 1, 0, 0]
  xIn
    | 0, 0 => ![0, 10, 15, 15, 15, 10] | 0, 1 => ![0, 2, 3, 3, 3, 2]
    | 1, 0 => ![0, 0, 0, 10, 10, 0] | 1, 1 => ![0, 0, 0, 2, 2, 0]
  xOut
    | 0, 0 => ![0, 0, 0, 0, 0, 0] | 0, 1 => ![0, 8, 12, 12, 12, 8]
    | 1, 0 => ![0, 0, 0, 0, 0, 0] | 1, 1 => ![0, 0, 0, 9, 9, 0]
  kIn | 0, 0 => ![0, 0, 0, 0, 0, 0] | 0, 1 => ![0, 2, 4, 0, 0, 2]
  kOut | 0, 0 => ![0, 0, 0, 0, 0, 0] | 0, 1 => ![5, 0, 0, 3, 2, 0]
  h | 0, 0 => ![0, 0, 0, 0, 0, 0] | 0, 1 => ![10, 4, 5.6, 9.04, 5.136, 2.6224]
  p | 0 => ![0, 10, 15, 25, 25, 10] | 1 => ![0, 0, 0, 0, 0, 0]
  e _ _ := 0

private def witnessCostWeights : HeatingMipCostWeights (Fin 2) (Fin 2) 6 where
  purchasePrice
    | 0, _ => 40
    | 1, _ => 60
  salePrice _ _ := 0
  startUpCost _ := 100
  emissionFactor
    | 0 => 0.2
    | 1 => 0
  emissionPrice _ := 50
  chpUnits := {0}
  heatResource := 1

private theorem witness_isRepairedFeasible : IsRepairedFeasible witnessParams witnessDecision := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i t; fin_cases i <;> fin_cases t <;> simp [witnessDecision]
  · refine ⟨fun i r t ↦ ?_, fun k r t ↦ ?_, fun r t ↦ ?_⟩
    · fin_cases i <;> fin_cases r <;> fin_cases t <;> simp [witnessDecision]
    · fin_cases k; fin_cases r <;> fin_cases t <;> simp [witnessDecision]
    · fin_cases r <;> fin_cases t <;> simp [witnessDecision]
  · intro r t; simp only [Fin.sum_univ_two, Fin.sum_univ_one]
    fin_cases r <;> fin_cases t <;> simp [witnessParams, witnessDecision] <;> norm_num
  · intro i t r₁ r₂
    fin_cases i <;> fin_cases r₁ <;> fin_cases r₂ <;> fin_cases t <;>
      simp [witnessParams, witnessDecision] <;> norm_num
  · refine ⟨fun i h0 ↦ by fin_cases i <;> simp [witnessDecision],
      fun i t ↦ by fin_cases i <;> fin_cases t <;> simp [witnessDecision], fun i k hk ↦ ?_⟩
    have hkr : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    fin_cases i <;> rcases hkr with rfl | rfl | rfl | rfl | rfl <;> simp [witnessDecision]
  · intro i t
    by_cases hs0 : witnessDecision.s i t = 0
    · have hz01 : ∀ τ, 0 ≤ witnessDecision.z i τ ∧ witnessDecision.z i τ ≤ 1 := fun τ ↦ by
        fin_cases i <;> fin_cases τ <;> simp [witnessDecision]
      exact ⟨Finset.sum_nonpos fun τ _ ↦ by linarith [(hz01 τ).1],
        Finset.sum_nonpos fun τ _ ↦ by linarith [(hz01 τ).2]⟩
    · have hit : (i = 0 ∧ t = ⟨1, by omega⟩) ∨ (i = 1 ∧ t = ⟨3, by omega⟩) := by
        fin_cases i <;> fin_cases t <;> simp [witnessDecision] at hs0 <;> simp
      rcases hit with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hup : forwardWindow 6 2 (⟨1, by omega⟩ : Fin 6) =
            {⟨1, by omega⟩, ⟨2, by omega⟩} := by ext τ; fin_cases τ <;> simp
        have hdn : strictPastWindow 6 1 (⟨1, by omega⟩ : Fin 6) = {⟨0, by omega⟩} := by
          ext τ; fin_cases τ <;> simp
        simp only [witnessParams, witnessDecision, ite_true, hup, hdn]
        exact ⟨by rw [Finset.sum_pair (by decide)]; simp, by simp⟩
      · have hup : forwardWindow 6 2 (⟨3, by omega⟩ : Fin 6) =
            {⟨3, by omega⟩, ⟨4, by omega⟩} := by ext τ; fin_cases τ <;> simp
        have hdn : strictPastWindow 6 2 (⟨3, by omega⟩ : Fin 6) =
            {⟨1, by omega⟩, ⟨2, by omega⟩} := by ext τ; fin_cases τ <;> simp
        have hif : (if (1 : Fin 2) = 0 then 1 else 2) = 2 := by decide
        dsimp only [witnessParams, witnessDecision]; rw [hif, hup, hdn]
        exact ⟨by rw [Finset.sum_pair (by decide)]; simp,
          by rw [Finset.sum_pair (by decide)]; simp⟩
  · intro i r t ht; fin_cases i <;> fin_cases r <;> fin_cases t <;>
      simp [witnessParams, witnessDecision] at ht ⊢ <;> norm_num
  · intro k r t ht; fin_cases k; fin_cases r <;> fin_cases t <;>
      simp [witnessParams, witnessDecision] at ht ⊢ <;> norm_num
  · refine ⟨fun k r t ↦ ?_, fun i r t ↦ ?_, fun r t ↦ ?_⟩
    · fin_cases k; fin_cases r <;> fin_cases t <;>
        simp [witnessParams, witnessDecision] <;> norm_num
    · fin_cases i <;> fin_cases r <;> fin_cases t <;>
        simp [witnessParams, witnessDecision] <;> norm_num
    · fin_cases r <;> fin_cases t <;> simp [witnessParams, witnessDecision] <;> norm_num

/-- Concrete non-degenerate feasible instance on `I = Fin 2, K = Fin 1, R = Fin 2, T = 6` with
strictly positive heat demand across all six periods, nonzero linear resource conversion, active
storage charging and discharging, a unit starting up at `t = 1`, and a second unit operating on
`t = 3, 4`. -/
theorem witness_heatingMip_feasible :
    ∃ (P : HeatingMipParams (Fin 2) (Fin 1) (Fin 2) 6)
      (d : HeatingMipDecision (Fin 2) (Fin 1) (Fin 2) 6),
      IsRepairedFeasible P d ∧
        (∀ t : Fin 6, 0 < P.demand 1 t) ∧
        (0 < d.xOut 0 1 ⟨1, by omega⟩) ∧
        (0 < d.kIn 0 1 ⟨1, by omega⟩) ∧
        (0 < d.kOut 0 1 ⟨0, by omega⟩) ∧
        (d.s 0 ⟨1, by omega⟩ = 1) :=
  ⟨witnessParams, witnessDecision, witness_isRepairedFeasible,
    fun t ↦ by fin_cases t <;> simp [witnessParams], by simp [witnessDecision],
    by simp [witnessDecision], by simp [witnessDecision], by simp [witnessDecision]⟩

/-- Concrete non-degenerate feasible instance and cost/emission/CHP weights on `I = Fin 2,
K = Fin 1, R = Fin 2, T = 6` attaining strictly positive operational cost (`3600`), CO₂ emissions
(`850`), and CHP heat production (`52`, with `negChpHeat = -52`). -/
theorem witness_heatingMip_objectives_pos :
    ∃ (P : HeatingMipParams (Fin 2) (Fin 1) (Fin 2) 6)
      (W : HeatingMipCostWeights (Fin 2) (Fin 2) 6)
      (d : HeatingMipDecision (Fin 2) (Fin 1) (Fin 2) 6),
      IsRepairedFeasible P d ∧
        0 < operationalCost W d ∧ 0 < totalEmissions W d ∧ 0 < chpHeat W d ∧
        operationalCost W d = 3600 ∧ totalEmissions W d = 850 ∧
        chpHeat W d = 52 ∧ negChpHeat W d = -52 := by
  have hcost : operationalCost witnessCostWeights witnessDecision = 3600 := by
    simp only [operationalCost_def, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue,
      witnessCostWeights, witnessDecision]
    norm_num
  have hemit : totalEmissions witnessCostWeights witnessDecision = 850 := by
    simp only [totalEmissions_def, emissionCost_apply, Fin.sum_univ_succ, Fin.sum_univ_zero,
      Fin.isValue, witnessCostWeights, witnessDecision]
    norm_num
  have hchp : chpHeat witnessCostWeights witnessDecision = 52 := by
    simp only [chpHeat_def, witnessCostWeights, Finset.sum_singleton, Fin.sum_univ_succ,
      Fin.sum_univ_zero, Fin.isValue, witnessDecision]
    norm_num
  have hneg : negChpHeat witnessCostWeights witnessDecision = -52 := by
    rw [negChpHeat_eq_neg_chpHeat, hchp]
  refine ⟨witnessParams, witnessCostWeights, witnessDecision, witness_isRepairedFeasible,
    by linarith, by linarith, by linarith, hcost, hemit, hchp, hneg⟩

end Witness

end Papers.arxiv_2606_02195
