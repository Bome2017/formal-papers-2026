module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc E. Pfetsch, Lea Rehlich,
   Florian Steinke, and Stefan Ulbrich, "Global Optimization of Flexible District Heating
   Networks", arXiv:2608.18046, https://arxiv.org/abs/2608.18046.
   Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors or licensors is implied.
   See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2608_18046.StationaryProperties

import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cyclic Symmetric Heating Network Witnesses, Counterexamples, and Metrics

Concrete 6-node, 9-arc symmetric cyclic heating network `cycNet` instantiating
`Papers.arxiv_2608_18046.StationaryProperties`, together with benchmark evaluation metrics from
Sections 4.4–4.5 of `arXiv:2608.18046`:

1. **Joint non-vacuity witness (`cycNetPosDemandState_feasible`)**:
   a feasible stationary state on `cycNet` with strictly positive heat demands and a `3-4-5`
   Pythagorean flow assignment on the supply and return pipe triangles.
2. **Counterexample witnesses**:
   - `tempApprox_flow_bound_fails_at_ambient`: Remark 2's lower flow bound fails when
     `T_a^{\mathrm{start}} = T_a^{\mathrm{end}} = \tau` without strict
     `T_a^{\mathrm{start}} > \tau`.
   - `cycNetZeroBinState_feasible_and_violates_binaryFlow`: `eq:BinaryFlowConservation` fails at
     zero-flow vertices.
   - `cycNetZeroCycState_feasible_and_violates_cycleCut`: `eq:CycleConstraints` fails on zero-flow
     cycles.
   - `cycNetUnequalElevState_pressure_diff_ne_neg`: return pressure differences fail to negate
     supply pressure differences under non-constant node elevations (even with paired equal
     heights `h(mirrorNode v) = h v`), and the `+ \rho g (h_u - h_v)` gravity sign in Appendix A
     (`sec:ImplementedModel`) fails on pipe `0`.
   - `implemented_tpipe_sign_counterexample`: Appendix A `+ m^-_a T_v` sign discrepancy on
     negative-flow arc `2` of `cycNetPosDemandState`.
3. **Benchmark metrics (`shiftedGeometricMean`, `relGap`)**:
   shifted geometric mean (Section 4.4, Footnote 1), AM–GM bound, and relative primal–dual
   optimality gap (Section 4.5).

## Source correspondence

- `heatnetpaper.tex` (`arXiv:2608.18046`):
  - Section 2.3 (Remark 2), Sections 3.1–3.2, and Appendix A (`sec:ImplementedModel`) witnesses:
    `tempApprox_flow_bound_fails_at_ambient`, `cycNet`, `cycNetSymmetry`, `cycNetSupplyCycle`,
    `cycNetPosDemandState_feasible`, `cycNetZeroBinState_feasible_and_violates_binaryFlow`,
    `cycNetZeroCycState_feasible_and_violates_cycleCut`,
    `cycNetUnequalElevState_pressure_diff_ne_neg`, `implemented_ppipe_gravity_sign_counterexample`,
    `implemented_tpipe_sign_counterexample`.
  - Section 4.4 (`shiftedGeometricMean`, Footnote 1) and Section 4.5 (`relGap`):
    `shiftedGeometricMean`, `shiftedGeometricMean_le_arithMean`, `relGap`, `primal_le_of_relGap_le`.

-/

@[expose] public section

namespace Papers.arxiv_2608_18046.DistrictHeating

section Benchmarks

/-- Concrete 6-node, 9-arc symmetric cyclic heating network: supply triangle `0 → 1 → 2 → 0`,
paired return triangle `4 → 3 → 5 → 4`, heating arc `3 → 0`, and demand arcs `1 → 4`, `2 → 5`. -/
def cycNet : HeatingNetwork (Fin 6) (Fin 9) where
  part | 0 | 1 | 2 => .supply | _ => .returnPart
  src | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 4 | 4 => 5 | 5 => 3 | 6 => 3 | 7 => 1 | 8 => 2
  tgt | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 3 | 4 => 4 | 5 => 5 | 6 => 0 | 7 => 4 | 8 => 5
  kind | 0 | 1 | 2 => .supplyPipe | 3 | 4 | 5 => .returnPipe | 6 => .heating | _ => .demand
  src_tgt_of_supplyPipe := by intro a ha; fin_cases a <;> simp_all
  src_tgt_of_returnPipe := by intro a ha; fin_cases a <;> simp_all
  src_tgt_of_heating := by intro a ha; fin_cases a <;> simp_all
  src_tgt_of_demand := by intro a ha; fin_cases a <;> simp_all

/-- `cycNet` is a simple heating network (no self-loops, parallel arcs, or antiparallel arcs). -/
theorem cycNet_isSimple : cycNet.IsSimple := by
  rw [HeatingNetwork.isSimple_iff]
  refine ⟨fun a ↦ by fin_cases a <;> decide, fun a₁ a₂ h ↦ ?_⟩
  fin_cases a₁ <;> fin_cases a₂ <;> simp_all [cycNet]

/-- Explicit supply--return symmetry on `cycNet`. -/
def cycNetSymmetry : SupplyReturnSymmetry cycNet where
  mirrorNode | 0 => 3 | 1 => 4 | 2 => 5 | 3 => 0 | 4 => 1 | 5 => 2
  mirrorNode_involutive := fun v ↦ by fin_cases v <;> rfl
  part_mirrorNode := fun v ↦ by fin_cases v <;> rfl
  mirrorPipe | 0 => 3 | 1 => 4 | 2 => 5 | 3 => 0 | 4 => 1 | 5 => 2 | a => a
  mirrorPipe_involutive := fun a _ ↦ by fin_cases a <;> rfl
  kind_mirrorPipe_supply := fun {a} ha ↦ by fin_cases a <;> simp_all [cycNet]
  kind_mirrorPipe_return := fun {a} ha ↦ by fin_cases a <;> simp_all [cycNet]
  src_mirrorPipe := fun {a} ha ↦ by fin_cases a <;> simp_all [cycNet]
  tgt_mirrorPipe := fun {a} ha ↦ by fin_cases a <;> simp_all [cycNet]
  nonPipe_connects_mirror := fun {b} hb ↦ by fin_cases b <;> simp_all [cycNet]

/-- The directed 3-cycle `0 → 1 → 2 → 0` in the supply part of `cycNet`. -/
def cycNetSupplyCycle : OrientedCycle cycNet where
  start := 0
  walk := TauCeti.ArrowWalk.cons (Q := TauCeti.ResidualHom cycNet.Hom)
    (TauCeti.ArrowWalk.cons (Q := TauCeti.ResidualHom cycNet.Hom)
      (TauCeti.ArrowWalk.cons (Q := TauCeti.ResidualHom cycNet.Hom)
        (TauCeti.ArrowWalk.nil 0) (Sum.inl ⟨0, rfl, rfl⟩))
      (Sum.inl ⟨1, rfl, rfl⟩))
    (Sum.inl ⟨2, rfl, rfl⟩)
  isCycle := by rw [TauCeti.ArrowWalk.isCycle_def]; exact ⟨by simp, by decide⟩
  nodup_arcs := by
    rw [TauCeti.ArrowWalk.arrows_cons, TauCeti.ArrowWalk.arrows_cons,
      TauCeti.ArrowWalk.arrows_cons, TauCeti.ArrowWalk.arrows_nil]
    simp only [List.nil_append, List.cons_append, List.map_cons, List.map_nil]
    decide

/-- `cycNetSupplyCycle` lies in the supply pipe graph `A^S`. -/
theorem cycNetSupplyCycle_inSupply : cycNetSupplyCycle.InSupply := fun s hs ↦ by
  change s ∈ (TauCeti.ArrowWalk.cons (Q := TauCeti.ResidualHom cycNet.Hom)
    (TauCeti.ArrowWalk.cons (Q := TauCeti.ResidualHom cycNet.Hom)
      (TauCeti.ArrowWalk.cons (Q := TauCeti.ResidualHom cycNet.Hom)
        (TauCeti.ArrowWalk.nil 0) (Sum.inl ⟨0, rfl, rfl⟩))
      (Sum.inl ⟨1, rfl, rfl⟩)) (Sum.inl ⟨2, rfl, rfl⟩)).arrows at hs
  rw [TauCeti.ArrowWalk.arrows_cons, TauCeti.ArrowWalk.arrows_cons,
    TauCeti.ArrowWalk.arrows_cons, TauCeti.ArrowWalk.arrows_nil] at hs
  simp only [List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl <;> rfl

/-- Physical parameter family on `cycNet` parameterized by ambient temperature and demands. -/
noncomputable def cycNetParams (τ d7 d8 : ℝ) : StationaryParams cycNet where
  zeta _ := 1
  length _ := 1
  heatLoss _ := 1
  maxFlow _ := 10
  maxTemp _ := 100
  minHeatPower _ := -1000
  pumpEff _ := 1
  heatDemand a := if a = 7 then d7 else if a = 8 then d8 else 0
  minPressureDrop := 1
  height _ := 0
  heatCap := 4
  ambientTemp := τ
  waterDensity := 1000
  gravity := 10
  refNode := 0
  refPressure := 10
  fixedReturnTemp := 40

/-- `cycNetParams` satisfies `IsPhysical`. -/
theorem cycNetParams_isPhysical (τ d7 d8 : ℝ) : (cycNetParams τ d7 d8).IsPhysical where
  zeta_pos := fun _ _ ↦ by norm_num [cycNetParams]
  heatCap_pos := by norm_num [cycNetParams]
  waterDensity_pos := by norm_num [cycNetParams]
  gravity_pos := by norm_num [cycNetParams]
  pumpEff_mem := fun _ _ ↦ by norm_num [cycNetParams]
  minPressureDrop_pos := by norm_num [cycNetParams]
  maxFlow_nonneg := fun _ _ ↦ by norm_num [cycNetParams]
  heatLoss_nonneg := fun _ _ ↦ by norm_num [cycNetParams]
  length_nonneg := fun _ _ ↦ by norm_num [cycNetParams]

private lemma cycNet_outArcs_eq (v : Fin 6) :
    cycNet.outArcs v = match v with
      | 0 => {0} | 1 => {1, 7} | 2 => {2, 8}
      | 3 => {5, 6} | 4 => {3} | 5 => {4} := by
  fin_cases v <;> (ext a; rw [HeatingNetwork.mem_outArcs]; fin_cases a <;> decide)

private lemma cycNet_inArcs_eq (v : Fin 6) :
    cycNet.inArcs v = match v with
      | 0 => {2, 6} | 1 => {0} | 2 => {1}
      | 3 => {3} | 4 => {4, 7} | 5 => {5, 8} := by
  fin_cases v <;> (ext a; rw [HeatingNetwork.mem_inArcs]; fin_cases a <;> decide)

private lemma cycNet_zero_feasible_of {bP bN : Fin 9 → ℝ}
    (hbin : ∀ a, (bP a = 0 ∨ bP a = 1) ∧ (bN a = 0 ∨ bN a = 1) ∧ bP a + bN a = 1)
    (hnp : ∀ a, (cycNet.kind a).isPipe = false → bP a = 1 ∧ bN a = 0) :
    IsStationaryFeasible cycNet (cycNetParams 40 0 0)
      { flow := fun _ ↦ 0
        pressure := fun v ↦ if cycNet.part v = .supply then 10 else 9
        nodeTemp := fun _ ↦ 40, startTemp := fun _ ↦ 40, endTemp := fun _ ↦ 40
        bPos := bP, bNeg := bN, heatPower := fun _ ↦ 0, pumpPower := fun _ ↦ 0 } where
  mass_conservation := fun _ ↦ by simp
  temp_mixing := fun _ ↦ by rw [tempMixingEq_iff]; simp
  pipe_pressure := fun a ha ↦ by
    fin_cases a <;> first | exact absurd ha (by decide) | norm_num [cycNet, cycNetParams]
  demand_pressure := fun a ha ↦ by
    fin_cases a <;> first | exact absurd ha (by decide) | norm_num [cycNet, cycNetParams]
  pump_power := fun a ha ↦ by
    fin_cases a <;> first | exact absurd ha (by decide) | norm_num [cycNetParams]
  pipe_temp := fun _ _ ↦ by norm_num [cycNetParams]
  demand_heat := fun a ha ↦ by
    fin_cases a <;> first | exact absurd ha (by decide) | norm_num [cycNetParams]
  heating_power := fun _ _ ↦ by norm_num [cycNetParams]
  pipe_startTemp := fun a _ ↦ by have := (hbin a).2.2; linarith
  bin_sum := fun a _ ↦ (hbin a).2.2
  ref_pressure := by norm_num [cycNet, cycNetParams]
  flow_lower_pipe := fun a _ ↦ by rcases (hbin a).2.1 with h | h <;> norm_num [cycNetParams, h]
  flow_upper_pipe := fun a _ ↦ by rcases (hbin a).1 with h | h <;> norm_num [cycNetParams, h]
  nodeTemp_ge_ambient := fun _ ↦ by norm_num [cycNetParams]
  pipe_endTemp_ge_ambient := fun _ _ ↦ by norm_num [cycNetParams]
  demand_endTemp := fun _ _ ↦ by norm_num [cycNetParams]
  heating_endTemp_le := fun _ _ ↦ by norm_num [cycNetParams]
  pumpPower_nonneg := fun _ _ ↦ by norm_num
  heatPower_ge := fun _ _ ↦ by norm_num [cycNetParams]
  heatPower_nonpos := fun _ _ ↦ by norm_num
  flow_nonneg_nonPipe := fun _ _ ↦ by norm_num
  bPos_binary := fun a _ ↦ (hbin a).1
  bNeg_binary := fun a _ ↦ (hbin a).2.1
  bPos_nonPipe := hnp

/-- Zero-flow state on `cycNet` with `bPos 0 = 0, bNeg 0 = 1` and `bPos = 1` elsewhere. -/
def cycNetZeroBinState : StationaryState (Fin 6) (Fin 9) where
  flow _ := 0
  pressure v := if cycNet.part v = .supply then 10 else 9
  nodeTemp _ := 40
  startTemp _ := 40
  endTemp _ := 40
  bPos a := if a = 0 then 0 else 1
  bNeg a := if a = 0 then 1 else 0
  heatPower _ := 0
  pumpPower _ := 0

/-- `cycNetZeroBinState` is stationary-feasible while both incoming (at node `1`) and outgoing
(at node `0`) binary flow-direction sums vanish (`0 < 1`). -/
theorem cycNetZeroBinState_feasible_and_violates_binaryFlow :
    IsStationaryFeasible cycNet (cycNetParams 40 0 0) cycNetZeroBinState ∧
      (∑ a ∈ cycNet.inArcs 1, cycNetZeroBinState.bPos a) +
        (∑ a ∈ cycNet.outArcs 1, cycNetZeroBinState.bNeg a) = 0 ∧
      (∑ a ∈ cycNet.outArcs 0, cycNetZeroBinState.bPos a) +
        (∑ a ∈ cycNet.inArcs 0, cycNetZeroBinState.bNeg a) = 0 := by
  refine ⟨cycNet_zero_feasible_of (fun a ↦ by fin_cases a <;> simp)
      (fun a ha ↦ by fin_cases a <;> (try exact absurd ha (by decide)) <;> simp), ?_, ?_⟩
  · rw [cycNet_inArcs_eq, cycNet_outArcs_eq]; norm_num [cycNetZeroBinState]
  · rw [cycNet_outArcs_eq, cycNet_inArcs_eq]; norm_num [cycNetZeroBinState]

/-- Zero-flow state on `cycNet` with `bPos ≡ 1, bNeg ≡ 0` on all pipes. -/
def cycNetZeroCycState : StationaryState (Fin 6) (Fin 9) where
  flow _ := 0
  pressure v := if cycNet.part v = .supply then 10 else 9
  nodeTemp _ := 40
  startTemp _ := 40
  endTemp _ := 40
  bPos _ := 1
  bNeg _ := 0
  heatPower _ := 0
  pumpPower _ := 0

/-- `cycNetZeroCycState` is feasible while `cycNetSupplyCycle` has forward sum `3 > 2`. -/
theorem cycNetZeroCycState_feasible_and_violates_cycleCut :
    IsStationaryFeasible cycNet (cycNetParams 40 0 0) cycNetZeroCycState ∧
      (cycNetSupplyCycle.len : ℝ) - 1 <
        (∑ a ∈ cycNetSupplyCycle.forwardArcs, cycNetZeroCycState.bPos a) +
          (∑ a ∈ cycNetSupplyCycle.backwardArcs, cycNetZeroCycState.bNeg a) := by
  refine ⟨cycNet_zero_feasible_of (fun _ ↦ by simp) (fun _ _ ↦ by simp), ?_⟩
  have hF : cycNetSupplyCycle.forwardArcs = {0, 1, 2} := by
    ext a; rw [OrientedCycle.mem_forwardArcs]
    change (∃ s ∈ (TauCeti.ArrowWalk.cons (Q := TauCeti.ResidualHom cycNet.Hom)
      (TauCeti.ArrowWalk.cons (Q := TauCeti.ResidualHom cycNet.Hom)
        (TauCeti.ArrowWalk.cons (Q := TauCeti.ResidualHom cycNet.Hom)
          (TauCeti.ArrowWalk.nil 0) (Sum.inl ⟨0, rfl, rfl⟩))
        (Sum.inl ⟨1, rfl, rfl⟩)) (Sum.inl ⟨2, rfl, rfl⟩)).arrows, _) ↔ _
    rw [TauCeti.ArrowWalk.arrows_cons, TauCeti.ArrowWalk.arrows_cons,
      TauCeti.ArrowWalk.arrows_cons, TauCeti.ArrowWalk.arrows_nil]
    simp only [List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left]
    fin_cases a <;> decide
  have hB : cycNetSupplyCycle.backwardArcs = ∅ := by
    ext a; rw [OrientedCycle.mem_backwardArcs]
    change (∃ s ∈ (TauCeti.ArrowWalk.cons (Q := TauCeti.ResidualHom cycNet.Hom)
      (TauCeti.ArrowWalk.cons (Q := TauCeti.ResidualHom cycNet.Hom)
        (TauCeti.ArrowWalk.cons (Q := TauCeti.ResidualHom cycNet.Hom)
          (TauCeti.ArrowWalk.nil 0) (Sum.inl ⟨0, rfl, rfl⟩))
        (Sum.inl ⟨1, rfl, rfl⟩)) (Sum.inl ⟨2, rfl, rfl⟩)).arrows, _) ↔ _
    rw [TauCeti.ArrowWalk.arrows_cons, TauCeti.ArrowWalk.arrows_cons,
      TauCeti.ArrowWalk.arrows_cons, TauCeti.ArrowWalk.arrows_nil]
    simp only [List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left]
    fin_cases a <;> decide
  have hlen : cycNetSupplyCycle.len = 3 := by rw [OrientedCycle.len_def]; rfl
  rw [hF, hB, hlen]; norm_num [cycNetZeroCycState]

/-- Positive-demand stationary state on `cycNet` with `3-4-5` Pythagorean cycle flows. -/
noncomputable def cycNetPosDemandState : StationaryState (Fin 6) (Fin 9) where
  flow | 0 => 4 | 1 => 3 | 2 => -5 | 3 => 4 | 4 => 3 | 5 => -5 | 6 => 9 | 7 => 1 | 8 => 8
  pressure | 0 => 10 | 1 => -6 | 2 => -15 | 3 => -41 | 4 => -25 | 5 => -16
  nodeTemp
    | 0 => 60 | 1 => 115 / 2 | 2 => 3625 / 64 | 3 => 5525 / 144 | 4 => 155 / 4 | 5 => 40
  startTemp
    | 0 => 60 | 1 => 115 / 2 | 2 => 60 | 3 => 155 / 4 | 4 => 40 | 5 => 40
    | 6 => 5525 / 144 | 7 => 115 / 2 | 8 => 3625 / 64
  endTemp
    | 0 => 115 / 2 | 1 => 435 / 8 | 2 => 58 | 3 => 2405 / 64 | 4 => 115 / 3 | 5 => 39
    | 6 => 60 | 7 => 40 | 8 => 40
  bPos | 2 | 5 => 0 | _ => 1
  bNeg | 2 | 5 => 1 | _ => 0
  heatPower | 6 => -3115 / 4 | _ => 0
  pumpPower | 6 => 459 / 1000 | _ => 0

/-- Joint non-vacuity witness: `cycNetPosDemandState` is feasible for
`cycNetParams 20 70 (1065/2)`. -/
theorem cycNetPosDemandState_feasible :
    IsStationaryFeasible cycNet (cycNetParams 20 70 (1065 / 2)) cycNetPosDemandState :=
  { mass_conservation := fun v ↦ by
      fin_cases v <;> rw [cycNet_outArcs_eq, cycNet_inArcs_eq] <;> norm_num [cycNetPosDemandState]
    temp_mixing := fun v ↦ by
      rw [tempMixingEq_iff]
      fin_cases v <;> rw [cycNet_outArcs_eq, cycNet_inArcs_eq] <;> norm_num [cycNetPosDemandState]
    pipe_pressure := fun a ha ↦ by
      fin_cases a <;>
        first | exact absurd ha (by decide) | norm_num [cycNet, cycNetPosDemandState, cycNetParams]
    demand_pressure := fun a ha ↦ by
      fin_cases a <;>
        first | exact absurd ha (by decide) | norm_num [cycNet, cycNetPosDemandState, cycNetParams]
    pump_power := fun a ha ↦ by
      fin_cases a <;>
        first | exact absurd ha (by decide) | norm_num [cycNet, cycNetPosDemandState, cycNetParams]
    pipe_temp := fun a ha ↦ by
      fin_cases a <;>
        first | exact absurd ha (by decide) | norm_num [cycNetPosDemandState, cycNetParams]
    demand_heat := fun a ha ↦ by
      fin_cases a <;>
        first | exact absurd ha (by decide) | norm_num [cycNet, cycNetPosDemandState, cycNetParams]
    heating_power := fun a ha ↦ by
      fin_cases a <;>
        first | exact absurd ha (by decide) | norm_num [cycNet, cycNetPosDemandState, cycNetParams]
    pipe_startTemp := fun a ha ↦ by
      fin_cases a <;>
        first | exact absurd ha (by decide) | norm_num [cycNet, cycNetPosDemandState]
    bin_sum := fun a ha ↦ by
      fin_cases a <;>
        first | exact absurd ha (by decide) | norm_num [cycNetPosDemandState]
    ref_pressure := by norm_num [cycNetPosDemandState, cycNetParams]
    flow_lower_pipe := fun a ha ↦ by
      fin_cases a <;>
        first | exact absurd ha (by decide) | norm_num [cycNetPosDemandState, cycNetParams]
    flow_upper_pipe := fun a ha ↦ by
      fin_cases a <;>
        first | exact absurd ha (by decide) | norm_num [cycNetPosDemandState, cycNetParams]
    nodeTemp_ge_ambient := fun v ↦ by fin_cases v <;> norm_num [cycNetPosDemandState, cycNetParams]
    pipe_endTemp_ge_ambient := fun a ha ↦ by
      fin_cases a <;>
        first | exact absurd ha (by decide) | norm_num [cycNetPosDemandState, cycNetParams]
    demand_endTemp := fun a ha ↦ by
      fin_cases a <;>
        first | exact absurd ha (by decide) | norm_num [cycNetPosDemandState, cycNetParams]
    heating_endTemp_le := fun a ha ↦ by
      fin_cases a <;>
        first | exact absurd ha (by decide) | norm_num [cycNetPosDemandState, cycNetParams]
    pumpPower_nonneg := fun a ha ↦ by
      fin_cases a <;>
        first | exact absurd ha (by decide) | norm_num [cycNetPosDemandState]
    heatPower_ge := fun a ha ↦ by
      fin_cases a <;>
        first | exact absurd ha (by decide) | norm_num [cycNetPosDemandState, cycNetParams]
    heatPower_nonpos := fun a ha ↦ by
      fin_cases a <;> first | exact absurd ha (by decide) | norm_num [cycNetPosDemandState]
    flow_nonneg_nonPipe := fun a ha ↦ by
      fin_cases a <;> first | exact absurd ha (by decide) | norm_num [cycNetPosDemandState]
    bPos_binary := fun a ha ↦ by
      fin_cases a <;>
        first | exact absurd ha (by decide) | norm_num [cycNetPosDemandState]
    bNeg_binary := fun a ha ↦ by
      fin_cases a <;>
        first | exact absurd ha (by decide) | norm_num [cycNetPosDemandState]
    bPos_nonPipe := fun a ha ↦ by
      fin_cases a <;> first | exact absurd ha (by decide) | norm_num [cycNetPosDemandState] }

/-- When both start and end pipe temperatures equal ambient temperature (`tStart = tEnd = τ`),
any positive flow `0 < m < μ * ℓ / c_p` satisfies `tEnd = approxPipeEndTemp tStart τ μ c_p ℓ m`
and the cleared polynomial equation while violating `μ * ℓ / c_p ≤ |m|`. -/
theorem tempApprox_flow_bound_fails_at_ambient :
    let τ : ℝ := 20
    let tStart : ℝ := 20
    let tEnd : ℝ := 20
    let μ : ℝ := 1
    let ℓ : ℝ := 1
    let c_p : ℝ := 4
    let m : ℝ := 1 / 8
    0 < m ∧ τ ≤ tStart ∧ τ ≤ tEnd ∧
      tEnd = approxPipeEndTemp tStart τ μ c_p ℓ m ∧
      |m| * tEnd = |m| * tStart - (μ * ℓ / c_p) * (tStart - τ) ∧
      ¬ (μ * ℓ / c_p ≤ |m|) := by
  norm_num [approxPipeEndTemp_def]

/-- On `cycNetPosDemandState` at pipe `2` (`m = -5 < 0`), the polynomial thermal loss equation
(`implemented_tpipe_corrected`) holds, whereas replacing `- m^-_a T_v` by `+ m^-_a T_v` fails
(`290 ≠ -310`). -/
theorem implemented_tpipe_sign_counterexample :
    let x := cycNetPosDemandState
    let P := cycNetParams 20 70 (1065 / 2)
    let m := x.flow 2
    let mPos := m * x.bPos 2
    let mNeg := m * x.bNeg 2
    let c := P.heatLoss 2 * P.length 2 / P.heatCap
    |m| * x.endTemp 2 = |m| * x.startTemp 2 - c * (x.startTemp 2 - P.ambientTemp) ∧
      mPos * x.endTemp 2 - mNeg * x.endTemp 2 ≠
        mPos * x.nodeTemp (cycNet.src 2) + mNeg * x.nodeTemp (cycNet.tgt 2) -
          c * (x.bPos 2 * x.nodeTemp (cycNet.src 2) + x.bNeg 2 * x.nodeTemp (cycNet.tgt 2) -
            P.ambientTemp) := by
  refine ⟨cycNetPosDemandState_feasible.pipe_temp 2 rfl, ?_⟩
  norm_num [cycNetPosDemandState, cycNetParams, cycNet]

/-- Positive-demand feasible state on `cycNet` with paired equal elevations (`h(mirrorNode v) =
h v` equal to `1` m at nodes `1, 4` and `0` m elsewhere) where return pressure differences do not
equal the negatives of supply pressure differences (`9984 ≠ -10016` on pipe `0`). -/
theorem cycNetUnequalElevState_pressure_diff_ne_neg :
    let P : StationaryParams cycNet :=
      { cycNetParams 20 70 (1065 / 2) with height := fun v ↦ if v = 1 ∨ v = 4 then 1 else 0 }
    let x : StationaryState (Fin 6) (Fin 9) :=
      { cycNetPosDemandState with
        pressure := fun v ↦ cycNetPosDemandState.pressure v - 10000 * P.height v }
    P.IsPhysical ∧
      (∀ v, P.height (cycNetSymmetry.mirrorNode v) = P.height v) ∧
      IsStationaryFeasible cycNet P x ∧
      x.pressure (cycNetSymmetry.mirrorNode (cycNet.src 0)) -
          x.pressure (cycNetSymmetry.mirrorNode (cycNet.tgt 0)) ≠
        -(x.pressure (cycNet.src 0) - x.pressure (cycNet.tgt 0)) := by
  intro P x
  have hP : P.IsPhysical :=
    { zeta_pos := (cycNetParams_isPhysical 20 70 (1065 / 2)).zeta_pos
      heatCap_pos := (cycNetParams_isPhysical 20 70 (1065 / 2)).heatCap_pos
      waterDensity_pos := (cycNetParams_isPhysical 20 70 (1065 / 2)).waterDensity_pos
      gravity_pos := (cycNetParams_isPhysical 20 70 (1065 / 2)).gravity_pos
      pumpEff_mem := (cycNetParams_isPhysical 20 70 (1065 / 2)).pumpEff_mem
      minPressureDrop_pos := (cycNetParams_isPhysical 20 70 (1065 / 2)).minPressureDrop_pos
      maxFlow_nonneg := (cycNetParams_isPhysical 20 70 (1065 / 2)).maxFlow_nonneg
      heatLoss_nonneg := (cycNetParams_isPhysical 20 70 (1065 / 2)).heatLoss_nonneg
      length_nonneg := (cycNetParams_isPhysical 20 70 (1065 / 2)).length_nonneg }
  have hht : ∀ v, P.height (cycNetSymmetry.mirrorNode v) = P.height v := fun v ↦ by
    fin_cases v <;> simp [P, cycNetSymmetry]
  have h0 := cycNetPosDemandState_feasible
  have hfeas : IsStationaryFeasible cycNet P x :=
    { mass_conservation := h0.mass_conservation
      temp_mixing := h0.temp_mixing
      pipe_pressure := fun a ha ↦ by
        fin_cases a <;>
          first | exact absurd ha (by decide) | norm_num [cycNet, P, x, cycNetPosDemandState,
            cycNetParams]
      demand_pressure := fun a ha ↦ by
        fin_cases a <;>
          first | exact absurd ha (by decide) | norm_num [cycNet, P, x, cycNetPosDemandState,
            cycNetParams]
      pump_power := fun a ha ↦ by
        fin_cases a <;>
          first | exact absurd ha (by decide) | norm_num [cycNet, P, x, cycNetPosDemandState,
            cycNetParams]
      pipe_temp := h0.pipe_temp
      demand_heat := h0.demand_heat
      heating_power := h0.heating_power
      pipe_startTemp := h0.pipe_startTemp
      bin_sum := h0.bin_sum
      ref_pressure := by norm_num [cycNet, P, x, cycNetPosDemandState, cycNetParams]
      flow_lower_pipe := h0.flow_lower_pipe
      flow_upper_pipe := h0.flow_upper_pipe
      nodeTemp_ge_ambient := h0.nodeTemp_ge_ambient
      pipe_endTemp_ge_ambient := h0.pipe_endTemp_ge_ambient
      demand_endTemp := h0.demand_endTemp
      heating_endTemp_le := h0.heating_endTemp_le
      pumpPower_nonneg := h0.pumpPower_nonneg
      heatPower_ge := h0.heatPower_ge
      heatPower_nonpos := h0.heatPower_nonpos
      flow_nonneg_nonPipe := h0.flow_nonneg_nonPipe
      bPos_binary := h0.bPos_binary
      bNeg_binary := h0.bNeg_binary
      bPos_nonPipe := h0.bPos_nonPipe }
  refine ⟨hP, hht, hfeas, ?_⟩
  norm_num [cycNet, cycNetSymmetry, P, x, cycNetPosDemandState]

/-- On the elevated physical feasible state on `cycNet` (`h_0 = 0`, `h_1 = 1` m), the pipe
momentum equation with `- ρ g (h_u - h_v)` holds on supply pipe `0` (`10016 = 16 - (-10000)`),
whereas writing `+ ρ g (h_u - h_v)` on the right-hand side fails (`10016 ≠ -9984`). -/
theorem implemented_ppipe_gravity_sign_counterexample :
    let P : StationaryParams cycNet :=
      { cycNetParams 20 70 (1065 / 2) with height := fun v ↦ if v = 1 ∨ v = 4 then 1 else 0 }
    let x : StationaryState (Fin 6) (Fin 9) :=
      { cycNetPosDemandState with
        pressure := fun v ↦ cycNetPosDemandState.pressure v - 10000 * P.height v }
    IsStationaryFeasible cycNet P x ∧
      x.pressure (cycNet.src 0) - x.pressure (cycNet.tgt 0) ≠
        P.zeta 0 * x.flow 0 * |x.flow 0| +
          P.waterDensity * P.gravity * (P.height (cycNet.src 0) - P.height (cycNet.tgt 0)) := by
  intro P x
  refine ⟨cycNetUnequalElevState_pressure_diff_ne_neg.2.2.1, ?_⟩
  norm_num [cycNet, P, x, cycNetPosDemandState, cycNetParams]

end Benchmarks

/-! ### Benchmark Metrics (`shiftedGeometricMean` and `relGap`) -/

section Metrics

/-- Shifted geometric mean `(∏ i, (t i + s))^(1/n) - s` with shift `s`. -/
noncomputable def shiftedGeometricMean {n : ℕ} (s : ℝ) (t : Fin n → ℝ) : ℝ :=
  (∏ i : Fin n, (t i + s)) ^ ((1 : ℝ) / n) - s

/-- Definitional expansion of `shiftedGeometricMean`. -/
theorem shiftedGeometricMean_def {n : ℕ} (s : ℝ) (t : Fin n → ℝ) :
    shiftedGeometricMean s t = (∏ i : Fin n, (t i + s)) ^ ((1 : ℝ) / n) - s := rfl

/-- The shifted geometric mean of a constant sequence equals that constant. -/
theorem shiftedGeometricMean_const {n : ℕ} (hn : 0 < n) {s c : ℝ} (hcs : 0 ≤ c + s) :
    shiftedGeometricMean s (fun _ : Fin n ↦ c) = c := by
  rw [shiftedGeometricMean_def, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.rpow_natCast, ← Real.rpow_mul hcs,
    mul_one_div_cancel (Nat.cast_ne_zero.mpr hn.ne'), Real.rpow_one]
  ring

private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

/-- Monotonicity of `shiftedGeometricMean` in its coordinate vector. -/
theorem shiftedGeometricMean_mono {n : ℕ} {s : ℝ} {t₁ t₂ : Fin n → ℝ}
    (h1 : ∀ i, 0 ≤ t₁ i + s) (h12 : ∀ i, t₁ i ≤ t₂ i) :
    shiftedGeometricMean s t₁ ≤ shiftedGeometricMean s t₂ := by
  rw [shiftedGeometricMean_def, shiftedGeometricMean_def]
  have hprod := prod_le_prod_nonneg Finset.univ (g := fun i ↦ t₂ i + s) (fun i _ ↦ h1 i)
    fun i _ ↦ by linarith [h12 i]
  have hpow := Real.rpow_le_rpow (Finset.prod_nonneg fun i _ ↦ h1 i) hprod
    (by positivity : (0 : ℝ) ≤ (1 : ℝ) / n)
  linarith

/-- Nonnegativity of `shiftedGeometricMean` on nonnegative data and nonnegative shift. -/
theorem shiftedGeometricMean_nonneg {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : 0 ≤ s)
    {t : Fin n → ℝ} (ht : ∀ i, 0 ≤ t i) : 0 ≤ shiftedGeometricMean s t := by
  have h0 : shiftedGeometricMean s (fun _ : Fin n ↦ 0) = 0 :=
    shiftedGeometricMean_const hn (by linarith)
  have hm := shiftedGeometricMean_mono (s := s) (t₁ := fun _ : Fin n ↦ 0) (t₂ := t)
    (fun _ ↦ by linarith) ht
  linarith

/-- AM--GM inequality for the shifted geometric mean:
`shiftedGeometricMean s t ≤ (∑ i, t i) / n`. -/
theorem shiftedGeometricMean_le_arithMean {n : ℕ} (hn : 0 < n) {s : ℝ} {t : Fin n → ℝ}
    (hnonneg : ∀ i, 0 ≤ t i + s) :
    shiftedGeometricMean s t ≤ (∑ i : Fin n, t i) / n := by
  rw [shiftedGeometricMean_def]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hw : ∀ i ∈ (Finset.univ : Finset (Fin n)), (0 : ℝ) ≤ (1 : ℝ) / n := fun _ _ ↦ by positivity
  have hw' : ∑ _i ∈ (Finset.univ : Finset (Fin n)), (1 : ℝ) / n = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one_div_cancel hn_ne]
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ ↦ (1 : ℝ) / n)
    (fun i ↦ t i + s) hw hw' (fun i _ ↦ hnonneg i)
  have harith : ∑ i : Fin n, ((1 : ℝ) / n) * (t i + s) = (∑ i : Fin n, t i) / n + s := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_ne]
  have hprod : ∏ i : Fin n, (t i + s) ^ ((1 : ℝ) / n) =
      (∏ i : Fin n, (t i + s)) ^ ((1 : ℝ) / n) := by
    simpa using (Real.finsetProd_rpow Finset.univ (fun i ↦ t i + s)
      (fun i _ ↦ hnonneg i) ((1 : ℝ) / n))
  rw [hprod, harith] at hamgm
  linarith

/-- Relative primal--dual optimality gap `(p - d) / d`. -/
noncomputable def relGap (d p : ℝ) : ℝ := (p - d) / d

/-- Definitional expansion of `relGap`. -/
theorem relGap_def (d p : ℝ) : relGap d p = (p - d) / d := rfl
@[simp, grind =] theorem relGap_self (d : ℝ) : relGap d d = 0 := by
  rw [relGap_def, sub_self, zero_div]
/-- Nonnegativity of `relGap d p` when `0 < d ≤ p`. -/
theorem relGap_nonneg_of_le {d p : ℝ} (hd : 0 < d) (hle : d ≤ p) : 0 ≤ relGap d p := by
  rw [relGap_def]; exact div_nonneg (sub_nonneg.mpr hle) hd.le
/-- Zero-gap characterization `relGap d p = 0 ↔ p = d` for `d ≠ 0`. -/
theorem relGap_eq_zero_iff {d p : ℝ} (hd : d ≠ 0) : relGap d p = 0 ↔ p = d := by
  rw [relGap_def, div_eq_zero_iff, sub_eq_zero]; exact ⟨fun h ↦ h.resolve_right hd, Or.inl⟩
/-- Monotonicity of `relGap d p` in the primal bound `p`. -/
theorem relGap_mono_primal {d p₁ p₂ : ℝ} (hd : 0 < d) (hp : p₁ ≤ p₂) :
    relGap d p₁ ≤ relGap d p₂ := by
  rw [relGap_def, relGap_def]; exact div_le_div_of_nonneg_right (sub_le_sub_right hp d) hd.le
/-- Antitonicity of `relGap d p` in the positive dual bound `d` for `0 ≤ p`. -/
theorem relGap_anti_dual {d₁ d₂ p : ℝ} (hd₁ : 0 < d₁) (h12 : d₁ ≤ d₂) (hp : 0 ≤ p) :
    relGap d₂ p ≤ relGap d₁ p := by
  have hd₂ : 0 < d₂ := lt_of_lt_of_le hd₁ h12
  rw [relGap_def, relGap_def, sub_div, sub_div, div_self hd₁.ne', div_self hd₂.ne']
  linarith [div_le_div_of_nonneg_left hp hd₁ h12]
/-- Upper bound on the primal objective `p` from a relative gap bound `relGap d p ≤ ε`. -/
theorem primal_le_of_relGap_le {d p ε : ℝ} (hd : 0 < d) (hgap : relGap d p ≤ ε) :
    p ≤ (1 + ε) * d := by
  rw [relGap_def, div_le_iff₀ hd] at hgap; linarith

end Metrics

end Papers.arxiv_2608_18046.DistrictHeating
