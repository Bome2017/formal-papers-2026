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

public import Papers.arxiv_2608_18046.StorageDecomp

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Concrete Storage Network Witnesses, Optimality Verification, and Counterexamples

Concrete parallel-storage district heating network instances instantiating
`Papers.arxiv_2608_18046.StorageModel` and `Papers.arxiv_2608_18046.StorageDecomp`:

1. **Joint intended-domain witness and exact global optimality (`storageExNet`,
   `storageExAssumption`, `storageExFull_feasible`, `storageExD1_optimal`, `storageExD2_optimal`,
   `storageEx_isOptimal_mergeSolution`)**:
   a 4-node, 5-arc, 3-step physical network with strictly positive demands (`80`, `160`, `80`),
   time-varying heat costs (`10`, `1`, `10`), and a full discharge–charge–discharge cycle
   (`-80`, `+80`, `-80`) jointly inhabiting every hypothesis of
   `StorageAssumption.isOptimal_mergeSolution`.
2. **Compiling counterexamples for Section 6 omitted bounds and conditions**:
   - `decomp2Literal_mergeSolution_not_fullFeasible`: literal `(D'')` feasibility omits bounds
     needed for Lemma 8 (`lem:feasibilityParallel`).
   - `transferD1_no_solution_without_retLeSup`, `transferD1_no_solution_without_pressRise`,
     `transferToDecomp1_fails_without_tempLe`: sharpness of the three side conditions in
     Lemma 9 (`lem:SolutionTransferD1`).
   - `transferD2_no_bounded_solution_without_discharging_bound`,
     `transferD2_no_bounded_solution_without_charging_bound`,
     `transferD2_no_bounded_solution_without_pressRise`,
     `transferD2_no_literal_solution_without_pos_heating_flow`: common-parameter sharpness of the
     side conditions in Lemma 11 (`lem:SolutionTransferD2`).
   - `decompOptimal_fails_without_tempLe`: counterexample refuting unguarded Lemma 12
     (`lem:DecompOptimal`) and Corollary 13 (`cor:DecompOptimal`) under Assumption 7
     (`ass:Storage`).

## Source correspondence

- `heatnetpaper.tex` (`arXiv:2608.18046`):
  - Section 6.2–6.3 (`ass:Storage` [Assumption 7], `lem:feasibilityParallel` [Lemma 8],
    `lem:SolutionTransferD1` [Lemma 9], `lem:SolutionTransferD2` [Lemma 11],
    `lem:DecompOptimal` [Lemma 12], `cor:DecompOptimal` [Corollary 13]):
    `storageExNet`, `storageExAssumption`, `storageExD1_optimal`, `storageExD2_optimal`,
    `storageEx_isOptimal_mergeSolution`, and counterexample theorems.

-/

@[expose] public section

namespace Papers.arxiv_2608_18046.DistrictHeating.Storage

section StorageBenchmarks

/-- Concrete 4-node, 5-arc parallel-storage network:
nodes `0` (`r(a)`), `1` (`r_D`) in the return part and `2` (`s(a)`), `3` (`s_D`) in the supply
part; arcs `0 : 2 → 3` (`S(a)`), `1 : 3 → 1` (`a^D`), `2 : 1 → 0` (`R(a)`), `3 : 0 → 2`
(`h(a)`), and `4 : 0 → 2` (`a`). -/
def storageExNet : StorageNetwork (Fin 4) (Fin 5) where
  isSupply | 0 | 1 => false | 2 | 3 => true
  src | 0 => 2 | 1 => 3 | 2 => 1 | 3 => 0 | 4 => 0
  tgt | 0 => 3 | 1 => 1 | 2 => 0 | 3 => 2 | 4 => 2
  kind | 0 => .supplyPipe | 1 => .demand | 2 => .returnPipe | 3 => .heating | 4 => .storage
  endpoints_valid a := by fin_cases a <;> decide

/-- Physical 3-step parameter family on `storageExNet` with time-varying demands `(80, 160, 80)`
and heat costs `(10, 1, 10)`, parameterized by node height function `ht` and upper heating
temperature `tMax`. -/
noncomputable def storageExParams (ht : Fin 4 → ℝ) (tMax : ℝ) :
    StorageParams storageExNet 3 :=
  { zeta := fun _ ↦ 1, length := fun _ ↦ 1, heatLoss := fun _ _ ↦ 0, maxFlow := fun _ _ ↦ 10
    maxTemp := fun _ ↦ tMax, pumpEff := fun _ ↦ 1
    heatDemand := fun a t ↦ if a = 1 then (if t = 1 then 160 else 80) else 0
    minPressureDrop := 1, height := ht, heatCap := 4, ambientTemp := 20
    waterDensity := 1000, gravity := 10, refNode := 0, refPressure := 10
    fixedReturnTemp := 40, storageCap := fun _ ↦ 80, elecCost := fun _ _ ↦ 1
    heatCost := fun _ t ↦ if t = 1 then 1 else 10 }

/-- `storageExParams ht tMax` satisfies `StorageParams.IsPhysical`. -/
theorem storageExParams_isPhysical (ht : Fin 4 → ℝ) (tMax : ℝ) :
    (storageExParams ht tMax).IsPhysical :=
  { heatCap_pos := by norm_num [storageExParams]
    waterDensity_pos := by norm_num [storageExParams]
    gravity_pos := by norm_num [storageExParams]
    minPressureDrop_pos := by norm_num [storageExParams]
    pumpEff_pos := fun _ _ ↦ by norm_num [storageExParams]
    pumpEff_le_one := fun _ _ ↦ by norm_num [storageExParams]
    storageCap_pos := fun _ _ ↦ by norm_num [storageExParams]
    maxFlow_nonneg := fun _ _ _ ↦ by norm_num [storageExParams] }

/-- Explicit `StorageAssumption` instance on `storageExNet` pairing storage `4` with heating `3`,
return connector `2`, and supply connector `0`. -/
def storageExAssumption {m : ℕ} (P : StorageParams storageExNet m)
    (heff : ∀ a, storageExNet.kind a = .heating ∨ storageExNet.kind a = .storage →
      P.pumpEff a = 1)
    (hcost : ∀ t, P.elecCost 4 t = P.elecCost 3 t) :
    StorageAssumption storageExNet P where
  constEff := 1
  constEff_pos := zero_lt_one
  pumpEff_eq := heff
  hArc _ := 3
  sArc _ := 4
  hArc_heating {a} ha := by fin_cases a <;> simp_all [storageExNet]
  hArc_src {a} ha := by fin_cases a <;> simp_all [storageExNet]
  hArc_tgt {a} ha := by fin_cases a <;> simp_all [storageExNet]
  sArc_storage {h} hh := by fin_cases h <;> simp_all [storageExNet]
  hArc_sArc {h} hh := by fin_cases h <;> simp_all [storageExNet]
  sArc_hArc {a} ha := by fin_cases a <;> simp_all [storageExNet]
  retArc _ := 2
  supArc _ := 0
  retArc_kind {a} ha := by fin_cases a <;> simp_all [storageExNet]
  retArc_tgt {a} ha := by fin_cases a <;> simp_all [storageExNet]
  supArc_kind {a} ha := by fin_cases a <;> simp_all [storageExNet]
  supArc_src {a} ha := by fin_cases a <;> simp_all [storageExNet]
  inArc_src_eq {a e} ha htgt := by fin_cases a <;> fin_cases e <;> simp_all [storageExNet]
  outArc_src_eq {a e} ha hsrc := by fin_cases a <;> fin_cases e <;> simp_all [storageExNet]
  inArc_tgt_eq {a e} ha htgt := by fin_cases a <;> fin_cases e <;> simp_all [storageExNet]
  outArc_tgt_eq {a e} ha hsrc := by fin_cases a <;> fin_cases e <;> simp_all [storageExNet]
  elecCost_eq {a} ha t := by
    have ha4 : a = 4 := by fin_cases a <;> simp_all [storageExNet]
    subst ha4; exact hcost t

private lemma storageExAssumption_hArc {m : ℕ} (P : StorageParams storageExNet m)
    (heff : ∀ a, storageExNet.kind a = .heating ∨ storageExNet.kind a = .storage →
      P.pumpEff a = 1)
    (hcost : ∀ t, P.elecCost 4 t = P.elecCost 3 t) (a : Fin 5) :
    (storageExAssumption P heff hcost).hArc a = 3 := rfl

private lemma storageExAssumption_retArc {m : ℕ} (P : StorageParams storageExNet m)
    (heff : ∀ a, storageExNet.kind a = .heating ∨ storageExNet.kind a = .storage →
      P.pumpEff a = 1)
    (hcost : ∀ t, P.elecCost 4 t = P.elecCost 3 t) (a : Fin 5) :
    (storageExAssumption P heff hcost).retArc a = 2 := rfl

private lemma storageExAssumption_supArc {m : ℕ} (P : StorageParams storageExNet m)
    (heff : ∀ a, storageExNet.kind a = .heating ∨ storageExNet.kind a = .storage →
      P.pumpEff a = 1)
    (hcost : ∀ t, P.elecCost 4 t = P.elecCost 3 t) (a : Fin 5) :
    (storageExAssumption P heff hcost).supArc a = 0 := rfl

private lemma hasPositiveConnectorFlow_storageEx {m : ℕ} (P : StorageParams storageExNet m)
    (heff : ∀ a, storageExNet.kind a = .heating ∨ storageExNet.kind a = .storage →
      P.pumpEff a = 1)
    (hcost : ∀ t, P.elecCost 4 t = P.elecCost 3 t)
    {x : StorageState (Fin 4) (Fin 5) m}
    (hret : ∀ t, 0 ≤ x.flow 2 t ∧ x.bPos 2 t = 1 ∧ x.bNeg 2 t = 0)
    (hsup : ∀ t, 0 ≤ x.flow 0 t ∧ x.bPos 0 t = 1 ∧ x.bNeg 0 t = 0) :
    HasPositiveConnectorFlow (storageExAssumption P heff hcost) x where
  retFlow_nonneg a t _ := by rw [storageExAssumption_retArc]; exact (hret t).1
  retDir a t _ := by rw [storageExAssumption_retArc]; exact (hret t).2
  supFlow_nonneg a t _ := by rw [storageExAssumption_supArc]; exact (hsup t).1
  supDir a t _ := by rw [storageExAssumption_supArc]; exact (hsup t).2

private lemma storageEx_outArcs_eq (v : Fin 4) :
    storageExNet.outArcs v = match v with
      | 0 => {3, 4} | 1 => {2} | 2 => {0} | 3 => {1} := by
  fin_cases v <;> (ext a; rw [storageExNet.mem_outArcs]; fin_cases a <;> decide)

private lemma storageEx_inArcs_eq (v : Fin 4) :
    storageExNet.inArcs v = match v with
      | 0 => {2} | 1 => {1} | 2 => {3, 4} | 3 => {0} := by
  fin_cases v <;> (ext a; rw [storageExNet.mem_inArcs]; fin_cases a <;> decide)

private lemma cumStoragePower_fin3_0 {V A : Type*} (x : StorageState V A 3) (a : A) :
    cumStoragePower x a 0 = x.storagePower a 0 := by
  rw [cumStoragePower_def, show (Finset.univ.filter fun l : Fin 3 ↦ l ≤ 0) = {0} by decide,
    Finset.sum_singleton]

private lemma cumStoragePower_fin3_1 {V A : Type*} (x : StorageState V A 3) (a : A) :
    cumStoragePower x a 1 = x.storagePower a 0 + x.storagePower a 1 := by
  rw [cumStoragePower_def, show (Finset.univ.filter fun l : Fin 3 ↦ l ≤ 1) = {0, 1} by decide,
    Finset.sum_pair (by decide)]

private lemma cumStoragePower_fin3_2 {V A : Type*} (x : StorageState V A 3) (a : A) :
    cumStoragePower x a 2 = x.storagePower a 0 + x.storagePower a 1 + x.storagePower a 2 := by
  rw [cumStoragePower_def, show (Finset.univ.filter fun l : Fin 3 ↦ l ≤ 2) = {0, 1, 2} by decide,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide), add_assoc]

private lemma cumStoragePower_fin2_0 {V A : Type*} (x : StorageState V A 2) (a : A) :
    cumStoragePower x a 0 = x.storagePower a 0 := by
  rw [cumStoragePower_def, show (Finset.univ.filter fun l : Fin 2 ↦ l ≤ 0) = {0} by decide,
    Finset.sum_singleton]

private lemma cumStoragePower_fin2_1 {V A : Type*} (x : StorageState V A 2) (a : A) :
    cumStoragePower x a 1 = x.storagePower a 0 + x.storagePower a 1 := by
  rw [cumStoragePower_def, show (Finset.univ.filter fun l : Fin 2 ↦ l ≤ 1) = {0, 1} by decide,
    Finset.sum_pair (by decide)]

/-- Default `StorageAssumption` on `storageExParams`. -/
noncomputable def storageExAssump3 (ht : Fin 4 → ℝ) (tMax : ℝ) :
    StorageAssumption storageExNet (storageExParams ht tMax) :=
  storageExAssumption (storageExParams ht tMax) (fun _ _ ↦ rfl) (fun _ ↦ rfl)

/-- Optimal storage-free first-stage state `(D')` on `storageExNet` with flat heights and
`maxTemp = 60`: flow `1` at `t ∈ {0, 2}` and `2` at `t = 1`. -/
noncomputable def storageExD1 : StorageState (Fin 4) (Fin 5) 3 where
  flow a t := if a = 4 then 0 else if t = 1 then 2 else 1
  pressure v t := match v with
    | 0 => 10
    | 1 => if t = 1 then 14 else 11
    | 2 => if t = 1 then 19 else 13
    | 3 => if t = 1 then 15 else 12
  nodeTemp v _ := match v with | 0 | 1 => 40 | 2 | 3 => 60
  startTemp a _ := match a with | 0 | 1 => 60 | 2 | 3 | 4 => 40
  endTemp a _ := match a with | 0 | 3 => 60 | 1 | 2 | 4 => 40
  bPos _ _ := 1
  bNeg _ _ := 0
  heatPower a t := if a = 3 then (if t = 1 then -160 else -80) else 0
  storagePower _ _ := 0
  pumpPower a t := if a = 3 then (if t = 1 then 18 / 1000 else 3 / 1000) else 0

private lemma stepFeasible_storageEx {m : ℕ} {P : StorageParams storageExNet m}
    {x : StorageState (Fin 4) (Fin 5) m} {t : Fin m}
    (hf0 : x.flow 3 t + x.flow 4 t - x.flow 2 t = 0)
    (hf1 : x.flow 2 t - x.flow 1 t = 0)
    (hf2 : x.flow 0 t - (x.flow 3 t + x.flow 4 t) = 0)
    (hf3 : x.flow 1 t - x.flow 0 t = 0)
    (htm0 : (x.bPos 2 t * x.flow 2 t - (x.bNeg 3 t * x.flow 3 t + x.bNeg 4 t * x.flow 4 t)) *
        x.nodeTemp 0 t =
      x.bPos 2 t * x.flow 2 t * x.endTemp 2 t -
        (x.bNeg 3 t * x.flow 3 t * x.endTemp 3 t + x.bNeg 4 t * x.flow 4 t * x.endTemp 4 t))
    (htm1 : (x.bPos 1 t * x.flow 1 t - x.bNeg 2 t * x.flow 2 t) * x.nodeTemp 1 t =
      x.bPos 1 t * x.flow 1 t * x.endTemp 1 t - x.bNeg 2 t * x.flow 2 t * x.endTemp 2 t)
    (htm2 : (x.bPos 3 t * x.flow 3 t + x.bPos 4 t * x.flow 4 t - x.bNeg 0 t * x.flow 0 t) *
        x.nodeTemp 2 t =
      x.bPos 3 t * x.flow 3 t * x.endTemp 3 t + x.bPos 4 t * x.flow 4 t * x.endTemp 4 t -
        x.bNeg 0 t * x.flow 0 t * x.endTemp 0 t)
    (htm3 : (x.bPos 0 t * x.flow 0 t - x.bNeg 1 t * x.flow 1 t) * x.nodeTemp 3 t =
      x.bPos 0 t * x.flow 0 t * x.endTemp 0 t - x.bNeg 1 t * x.flow 1 t * x.endTemp 1 t)
    (hpp0 : x.pressure 2 t - x.pressure 3 t - P.zeta 0 * x.flow 0 t * |x.flow 0 t| +
      P.waterDensity * P.gravity * (P.height 2 - P.height 3) = 0)
    (hpp2 : x.pressure 1 t - x.pressure 0 t - P.zeta 2 * x.flow 2 t * |x.flow 2 t| +
      P.waterDensity * P.gravity * (P.height 1 - P.height 0) = 0)
    (hdp : P.minPressureDrop ≤ x.pressure 3 t - x.pressure 1 t)
    (hp3 : x.pumpPower 3 t =
      (1 / (P.pumpEff 3 * P.waterDensity)) * (x.pressure 2 t - x.pressure 0 t) * x.flow 3 t)
    (hp4 : x.pumpPower 4 t =
      (1 / (P.pumpEff 4 * P.waterDensity)) * (x.pressure 2 t - x.pressure 0 t) * x.flow 4 t)
    (hpt0 : |x.flow 0 t| * x.endTemp 0 t = |x.flow 0 t| * x.startTemp 0 t -
      (P.heatLoss 0 t * P.length 0 / P.heatCap) * (x.startTemp 0 t - P.ambientTemp))
    (hpt2 : |x.flow 2 t| * x.endTemp 2 t = |x.flow 2 t| * x.startTemp 2 t -
      (P.heatLoss 2 t * P.length 2 / P.heatCap) * (x.startTemp 2 t - P.ambientTemp))
    (hdh : P.heatCap * x.flow 1 t * (x.nodeTemp 3 t - P.fixedReturnTemp) = P.heatDemand 1 t)
    (hhh : x.heatPower 3 t = P.heatCap * x.flow 3 t * (x.nodeTemp 0 t - x.endTemp 3 t))
    (hsh : x.storagePower 4 t = P.heatCap * |x.flow 4 t| * (x.startTemp 4 t - x.endTemp 4 t))
    (hss : x.storagePower 4 t * x.flow 4 t ≤ 0)
    (hst0 : x.startTemp 0 t = x.nodeTemp 2 t * x.bPos 0 t + x.nodeTemp 3 t * x.bNeg 0 t)
    (hst2 : x.startTemp 2 t = x.nodeTemp 1 t * x.bPos 2 t + x.nodeTemp 0 t * x.bNeg 2 t)
    (hst4 : x.startTemp 4 t = x.nodeTemp 0 t * x.bPos 4 t + x.nodeTemp 2 t * x.bNeg 4 t)
    (hhst : x.startTemp 3 t = x.nodeTemp 0 t)
    (hfd : (x.bPos 1 t = 1 ∧ x.bNeg 1 t = 0) ∧ (x.bPos 3 t = 1 ∧ x.bNeg 3 t = 0))
    (hds : x.bPos 0 t + x.bNeg 0 t = 1 ∧ x.bPos 2 t + x.bNeg 2 t = 1 ∧
      x.bPos 4 t + x.bNeg 4 t = 1)
    (href : x.pressure P.refNode t = P.refPressure)
    (hfb : (-P.maxFlow 0 t * x.bNeg 0 t ≤ x.flow 0 t ∧ x.flow 0 t ≤ P.maxFlow 0 t * x.bPos 0 t) ∧
      (-P.maxFlow 2 t * x.bNeg 2 t ≤ x.flow 2 t ∧ x.flow 2 t ≤ P.maxFlow 2 t * x.bPos 2 t) ∧
      (-P.maxFlow 4 t * x.bNeg 4 t ≤ x.flow 4 t ∧ x.flow 4 t ≤ P.maxFlow 4 t * x.bPos 4 t))
    (hntl : ∀ v, P.ambientTemp ≤ x.nodeTemp v t)
    (hetl : ∀ a, P.ambientTemp ≤ x.endTemp a t)
    (hdet : x.endTemp 1 t = P.fixedReturnTemp)
    (hhetu : x.endTemp 3 t ≤ P.maxTemp 3)
    (hhpn : 0 ≤ x.pumpPower 3 t)
    (hhhn : x.heatPower 3 t ≤ 0)
    (hfnn : 0 ≤ x.flow 1 t ∧ 0 ≤ x.flow 3 t)
    (hdb : ((x.bPos 0 t = 0 ∨ x.bPos 0 t = 1) ∧ (x.bNeg 0 t = 0 ∨ x.bNeg 0 t = 1)) ∧
      ((x.bPos 2 t = 0 ∨ x.bPos 2 t = 1) ∧ (x.bNeg 2 t = 0 ∨ x.bNeg 2 t = 1)) ∧
      ((x.bPos 4 t = 0 ∨ x.bPos 4 t = 1) ∧ (x.bNeg 4 t = 0 ∨ x.bNeg 4 t = 1))) :
    IsStepFeasible storageExNet P x t where
  flowCons v := by
    fin_cases v <;> rw [storageEx_outArcs_eq, storageEx_inArcs_eq] <;>
      simp only [Finset.sum_pair (by decide : (3 : Fin 5) ≠ 4), Finset.sum_singleton, Fin.isValue]
    · exact hf0
    · exact hf1
    · exact hf2
    · exact hf3
  tempMix v := by
    rw [storageTempMixingEq_def]
    fin_cases v <;> rw [storageEx_outArcs_eq, storageEx_inArcs_eq] <;>
      simp only [Finset.sum_pair (by decide : (3 : Fin 5) ≠ 4), Finset.sum_singleton, Fin.isValue]
    · exact htm0
    · exact htm1
    · exact htm2
    · exact htm3
  pipePressure a ha := by
    fin_cases a <;> first | exact absurd ha (by decide) | exact hpp0 | exact hpp2
  demandPressure a ha := by
    fin_cases a <;> first | exact absurd ha (by decide) | exact hdp
  pumpPowerEq a ha := by
    fin_cases a <;> first | exact absurd ha (by decide) | exact hp3 | exact hp4
  pipeTemp a ha := by
    fin_cases a <;> first | exact absurd ha (by decide) | exact hpt0 | exact hpt2
  demandHeat a ha := by
    fin_cases a <;> first | exact absurd ha (by decide) | exact hdh
  heatingHeat a ha := by
    fin_cases a <;> first | exact absurd ha (by decide) | exact hhh
  storageHeat a ha := by
    fin_cases a <;> first | exact absurd ha (by decide) | exact hsh
  storageSign a ha := by
    fin_cases a <;> first | exact absurd ha (by decide) | exact hss
  startTempEq a ha := by
    fin_cases a <;> first | exact absurd ha (by decide) | exact hst0 | exact hst2 | exact hst4
  heatingStartTemp a ha := by
    fin_cases a <;> first | exact absurd ha (by decide) | exact hhst
  fixedDir a ha := by
    fin_cases a <;> first | exact absurd ha (by decide) | exact hfd.1 | exact hfd.2
  dirSum a ha := by
    fin_cases a <;> first
      | exact absurd ha (by decide) | exact hds.1 | exact hds.2.1 | exact hds.2.2
  refPressureEq := href
  flowBounds a ha := by
    fin_cases a <;> first
      | exact absurd ha (by decide) | exact hfb.1 | exact hfb.2.1 | exact hfb.2.2
  nodeTempLower := hntl
  endTempLower := hetl
  demandEndTemp a ha := by
    fin_cases a <;> first | exact absurd ha (by decide) | exact hdet
  heatingEndTempUpper a ha := by
    fin_cases a <;> first | exact absurd ha (by decide) | exact hhetu
  heatingPumpNonneg a ha := by
    fin_cases a <;> first | exact absurd ha (by decide) | exact hhpn
  heatingHeatNonpos a ha := by
    fin_cases a <;> first | exact absurd ha (by decide) | exact hhhn
  fixedArcFlowNonneg a ha := by
    fin_cases a <;> first | exact absurd ha (by decide) | exact hfnn.1 | exact hfnn.2
  dirBinary a ha := by
    fin_cases a <;> first
      | exact absurd ha (by decide) | exact hdb.1 | exact hdb.2.1 | exact hdb.2.2

private lemma decomp1_step_lb_storageEx {m : ℕ} {P : StorageParams storageExNet m}
    {H : StorageAssumption storageExNet P} {y : StorageState (Fin 4) (Fin 5) m}
    (hy : IsDecomp1Feasible storageExNet P y) (hypos : HasPositiveConnectorFlow H y)
    (t : Fin m) (hsup_eq : H.supArc 4 = 0) (hret_eq : H.retArc 4 = 2)
    (hl0 : P.heatLoss 0 t = 0) (hl2 : P.heatLoss 2 t = 0)
    (hcp : P.heatCap = 4) (htfix : P.fixedReturnTemp = 40) (htmax : P.maxTemp 3 = 60)
    (hz0 : P.zeta 0 = 1) (hz2 : P.zeta 2 = 1) (hminp : P.minPressureDrop = 1)
    (hh0 : P.height 0 = 0) (hh1 : P.height 1 = 0) (hh2 : P.height 2 = 0) (hh3 : P.height 3 = 0)
    (heff : P.pumpEff 3 = 1) (hrho : P.waterDensity = 1000)
    (hdem_pos : 0 < P.heatDemand 1 t) :
    y.heatPower 3 t = -P.heatDemand 1 t ∧
      P.heatDemand 1 t ≤ 80 * y.flow 3 t ∧
      (1 + 2 * y.flow 3 t * y.flow 3 t) * y.flow 3 t / 1000 ≤ y.pumpPower 3 t := by
  have hs := hy.full.step t
  have h4 : y.flow 4 t = 0 := hy.storageFlowZero 4 t rfl
  have hf0 : y.flow 2 t = y.flow 3 t := by
    have h := hs.flowCons 0; rw [storageEx_outArcs_eq, storageEx_inArcs_eq] at h
    norm_num [h4] at h; linarith [h]
  have hf2 : y.flow 0 t = y.flow 3 t := by
    have h := hs.flowCons 2; rw [storageEx_outArcs_eq, storageEx_inArcs_eq] at h
    norm_num [h4] at h; linarith [h]
  have hf3 : y.flow 1 t = y.flow 3 t := by
    have h := hs.flowCons 3; rw [storageEx_outArcs_eq, storageEx_inArcs_eq] at h
    norm_num at h; linarith [h]
  have hdemand := hs.demandHeat 1 rfl
  simp only [storageExNet, hf3, hcp, htfix] at hdemand
  have hm_nn : 0 ≤ y.flow 3 t := hs.fixedArcFlowNonneg 3 (Or.inr rfl)
  have hm_pos : 0 < y.flow 3 t := lt_of_le_of_ne hm_nn fun hm0 ↦ by
    rw [← hm0, mul_zero, zero_mul] at hdemand; linarith [hdemand, hdem_pos]
  have hm_ne : y.flow 3 t ≠ 0 := hm_pos.ne'
  have hbS : y.bPos 0 t = 1 ∧ y.bNeg 0 t = 0 := by
    have := hypos.supDir 4 t rfl; rwa [hsup_eq] at this
  have hbR : y.bPos 2 t = 1 ∧ y.bNeg 2 t = 0 := by
    have := hypos.retDir 4 t rfl; rwa [hret_eq] at this
  have hT2 : y.nodeTemp 2 t = y.endTemp 3 t := by
    have h := hs.tempMix 2; rw [storageTempMixingEq_def, storageEx_outArcs_eq,
      storageEx_inArcs_eq] at h
    have hbH := hs.fixedDir 3 (Or.inl rfl)
    simp only [Finset.sum_pair (by decide : (3 : Fin 5) ≠ 4), Finset.sum_singleton,
      h4, hbS.2, hbH.1, zero_mul, mul_zero, sub_zero, add_zero, one_mul] at h
    exact mul_left_cancel₀ hm_ne h
  have hT0_end : y.endTemp 0 t = y.nodeTemp 2 t := by
    have h := hs.pipeTemp 0 rfl
    have hst := hs.startTempEq 0 (by decide)
    rw [hbS.1, hbS.2, mul_one, mul_zero, add_zero] at hst
    rw [hst, hf2, abs_of_pos hm_pos, hl0] at h
    simp only [zero_mul, zero_div, sub_zero] at h
    exact mul_left_cancel₀ hm_ne h
  have hT3 : y.nodeTemp 3 t = y.endTemp 0 t := by
    have h := hs.tempMix 3; rw [storageTempMixingEq_def, storageEx_outArcs_eq,
      storageEx_inArcs_eq] at h
    have hbD := hs.fixedDir 1 (Or.inr rfl)
    simp only [Finset.sum_singleton, hbS.1, hbD.2, one_mul, zero_mul, sub_zero, hf2, hf3] at h
    exact mul_left_cancel₀ hm_ne h
  have hT1 : y.nodeTemp 1 t = 40 := by
    have h := hs.tempMix 1; rw [storageTempMixingEq_def, storageEx_outArcs_eq,
      storageEx_inArcs_eq] at h
    have hbD := hs.fixedDir 1 (Or.inr rfl)
    have het1 : y.endTemp 1 t = 40 := by rw [hs.demandEndTemp 1 rfl, htfix]
    simp only [Finset.sum_singleton, hbD.1, hbR.2, one_mul, zero_mul, sub_zero, het1, hf0,
      hf3] at h
    exact mul_left_cancel₀ hm_ne h
  have hT2_end : y.endTemp 2 t = y.nodeTemp 1 t := by
    have h := hs.pipeTemp 2 rfl
    have hst := hs.startTempEq 2 (by decide)
    rw [hbR.1, hbR.2, mul_one, mul_zero, add_zero] at hst
    rw [hst, hf0, abs_of_pos hm_pos, hl2] at h
    simp only [zero_mul, zero_div, sub_zero] at h
    exact mul_left_cancel₀ hm_ne h
  have hT0 : y.nodeTemp 0 t = y.endTemp 2 t := by
    have h := hs.tempMix 0; rw [storageTempMixingEq_def, storageEx_outArcs_eq,
      storageEx_inArcs_eq] at h
    have hbH := hs.fixedDir 3 (Or.inl rfl)
    simp only [Finset.sum_pair (by decide : (3 : Fin 5) ≠ 4), Finset.sum_singleton,
      hbR.1, hbH.2, h4, one_mul, zero_mul, mul_zero, zero_add, sub_zero, hf0] at h
    exact mul_left_cancel₀ hm_ne h
  have hT3_le : y.nodeTemp 3 t ≤ 60 := by
    rw [hT3, hT0_end, hT2, ← htmax]; exact hs.heatingEndTempUpper 3 rfl
  have hQ_eq : y.heatPower 3 t = -P.heatDemand 1 t := by
    have hQ := hs.heatingHeat 3 rfl
    simp only [storageExNet, hcp] at hQ
    rw [hT0, hT2_end, hT1, ← hT2, ← hT0_end, ← hT3] at hQ
    linear_combination hQ - hdemand
  have hdem_le : P.heatDemand 1 t ≤ 80 * y.flow 3 t := by
    have hsub : y.nodeTemp 3 t - 40 ≤ 20 := by linarith [hT3_le]
    nlinarith [hdemand, hsub, hm_nn]
  have hpR := hs.pipePressure 2 rfl
  have hpS := hs.pipePressure 0 rfl
  have hpD := hs.demandPressure 1 rfl
  simp only [storageExNet, hz0, hz2, hminp, hh0, hh1, hh2, hh3, sub_self, mul_zero, add_zero,
    one_mul] at hpR hpS hpD
  rw [hf0, abs_of_pos hm_pos] at hpR
  rw [hf2, abs_of_pos hm_pos] at hpS
  have hdp : 1 + 2 * y.flow 3 t * y.flow 3 t ≤ y.pressure 2 t - y.pressure 0 t := by
    linarith [hpR, hpS, hpD]
  have hpP := hs.pumpPowerEq 3 (Or.inl rfl)
  simp only [storageExNet, heff, hrho, one_mul] at hpP
  exact ⟨hQ_eq, hdem_le, by nlinarith [hpP, hdp, hm_nn]⟩

private lemma storageExD1_stepFeasible (t : Fin 3) :
    IsStepFeasible storageExNet (storageExParams (fun _ ↦ 0) 60) storageExD1 t := by
  fin_cases t <;>
    (refine stepFeasible_storageEx ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (fun v ↦ by fin_cases v <;> norm_num [storageExParams, storageExD1])
      (fun a ↦ by fin_cases a <;> norm_num [storageExParams, storageExD1]) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [storageExParams, storageExD1])

/-- `storageExD1` is feasible for `(D')` with positive connector flows. -/
theorem storageExD1_feasible :
    IsDecomp1Feasible storageExNet (storageExParams (fun _ ↦ 0) 60) storageExD1 ∧
      HasPositiveConnectorFlow (storageExAssump3 (fun _ ↦ 0) 60) storageExD1 := by
  refine ⟨⟨⟨storageExD1_stepFeasible, ?_, ?_⟩, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
    intro a t ha <;> fin_cases a <;> fin_cases t <;>
    simp_all [storageExNet, storageExParams, storageExD1, storageExAssump3,
      storageExAssumption, Fin.isValue, cumStoragePower_fin3_0, cumStoragePower_fin3_1,
      cumStoragePower_fin3_2]

/-- Global optimality of `storageExD1` among all `(D')`-feasible states with positive connector
flows on `storageExNet`. -/
theorem storageExD1_optimal :
    ∀ y, IsDecomp1Feasible storageExNet (storageExParams (fun _ ↦ 0) 60) y →
      HasPositiveConnectorFlow (storageExAssump3 (fun _ ↦ 0) 60) y →
      decomp1Objective storageExNet (storageExParams (fun _ ↦ 0) 60) storageExD1 ≤
        decomp1Objective storageExNet (storageExParams (fun _ ↦ 0) 60) y := by
  intro y hy hpos
  rw [decomp1Objective_def, decomp1Objective_def]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  rw [decomp1StepObjective_def, decomp1StepObjective_def]
  have hH : storageExNet.heatingArcs = {3} := by
    ext a; rw [storageExNet.mem_heatingArcs]; fin_cases a <;> decide
  rw [hH, Finset.sum_singleton, Finset.sum_singleton]
  obtain ⟨hQ_eq, hdem_le, hpP_ge⟩ := decomp1_step_lb_storageEx hy hpos t rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by fin_cases t <;> norm_num [storageExParams])
  rw [hQ_eq]
  fin_cases t <;> norm_num [storageExParams, storageExD1] at hdem_le hpP_ge ⊢
  · nlinarith [hdem_le, hpP_ge, sq_nonneg (y.flow 3 0 - 1)]
  · nlinarith [hdem_le, hpP_ge, sq_nonneg (y.flow 3 1 - 2)]
  · nlinarith [hdem_le, hpP_ge, sq_nonneg (y.flow 3 2 - 1)]

/-- Optimal full-model (and optimal `(D'')`) state on `storageExNet` with `n = 3`: discharges
`80` at `t = 0`, charges `+80` at `t = 1` (`flow 4 1 = -1`), and discharges `80` at `t = 2`. -/
noncomputable def storageExFull : StorageState (Fin 4) (Fin 5) 3 where
  flow a t := match a with
    | 0 | 1 | 2 => if t = 1 then 2 else 1
    | 3 => if t = 1 then 3 else 0
    | 4 => if t = 1 then -1 else 1
  pressure := storageExD1.pressure
  nodeTemp := storageExD1.nodeTemp
  startTemp a t := match a with
    | 4 => if t = 1 then 60 else 40
    | _ => storageExD1.startTemp a t
  endTemp a t := match a with
    | 4 => if t = 1 then 40 else 60
    | _ => storageExD1.endTemp a t
  bPos a t := match a with | 4 => (if t = 1 then 0 else 1) | _ => 1
  bNeg a t := match a with | 4 => (if t = 1 then 1 else 0) | _ => 0
  heatPower a t := if a = 3 then (if t = 1 then -240 else 0) else 0
  storagePower a t := if a = 4 then (if t = 1 then 80 else -80) else 0
  pumpPower a t := match a with
    | 3 => if t = 1 then 27 / 1000 else 0
    | 4 => if t = 1 then -9 / 1000 else 3 / 1000
    | _ => 0

private lemma storageExFull_stepFeasible (t : Fin 3) :
    IsStepFeasible storageExNet (storageExParams (fun _ ↦ 0) 60) storageExFull t := by
  fin_cases t <;>
    (refine stepFeasible_storageEx ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (fun v ↦ by fin_cases v <;> norm_num [storageExParams, storageExFull, storageExD1])
      (fun a ↦ by fin_cases a <;> norm_num [storageExParams, storageExFull, storageExD1])
      ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [storageExParams, storageExFull, storageExD1])

/-- `storageExFull` is full-feasible with positive connector flows. -/
theorem storageExFull_feasible :
    IsFullFeasible storageExNet (storageExParams (fun _ ↦ 0) 60) storageExFull ∧
      HasPositiveConnectorFlow (storageExAssump3 (fun _ ↦ 0) 60) storageExFull := by
  refine ⟨⟨storageExFull_stepFeasible, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
    intro a t ha <;> fin_cases a <;> fin_cases t <;>
    simp_all [storageExNet, storageExParams, storageExFull, storageExAssump3,
      storageExAssumption, Fin.isValue, cumStoragePower_fin3_0, cumStoragePower_fin3_1,
      cumStoragePower_fin3_2]

/-- `storageExFull` is bound-complete second-stage feasible with input `storageExD1` and
globally optimal among all `IsDecomp2BoundedFeasible` states. -/
theorem storageExD2_optimal :
    IsDecomp2BoundedFeasible (storageExAssump3 (fun _ ↦ 0) 60) storageExD1 storageExFull ∧
      ∀ z, IsDecomp2BoundedFeasible (storageExAssump3 (fun _ ↦ 0) 60) storageExD1 z →
        decomp2Objective storageExNet (storageExParams (fun _ ↦ 0) 60) storageExFull ≤
          decomp2Objective storageExNet (storageExParams (fun _ ↦ 0) 60) z := by
  have hbd : IsDecomp2BoundedFeasible (storageExAssump3 (fun _ ↦ 0) 60) storageExD1
      storageExFull := by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      intro a t ha <;> fin_cases a <;> fin_cases t <;>
      simp_all [storageExNet, storageExParams, storageExFull, storageExD1, storageExAssump3,
        storageExAssumption, Fin.isValue, cumStoragePower_fin3_0, cumStoragePower_fin3_1,
        cumStoragePower_fin3_2] <;> norm_num
  refine ⟨hbd, fun z hz ↦ ?_⟩
  let H := storageExAssump3 (fun _ ↦ 0) 60
  have hobj : ∀ w, IsDecomp2BoundedFeasible H storageExD1 w →
      decomp2Objective storageExNet (storageExParams (fun _ ↦ 0) 60) w =
        (3 / 1000 + 800 + (18 / 1000 + 160) + (3 / 1000 + 800)) +
          (10 * w.storagePower 4 0 + w.storagePower 4 1 + 10 * w.storagePower 4 2) := by
    intro w hw
    rw [decomp2Objective_eq_fullObjective, H.fullObjective_eq_sum_storage]
    have hS : storageExNet.storageArcs = {4} := by
      ext a; rw [storageExNet.mem_storageArcs]; fin_cases a <;> decide
    rw [hS, Fin.sum_univ_three]
    simp only [Finset.sum_singleton]
    have h0 := hw.literal.costBalance 4 0 rfl
    have h1 := hw.literal.costBalance 4 1 rfl
    have h2 := hw.literal.costBalance 4 2 rfl
    norm_num [storageExParams, H, storageExAssump3, storageExAssumption, storageExD1,
      Fin.isValue] at h0 h1 h2 ⊢
    linarith
  rw [hobj storageExFull hbd, hobj z hz]
  have h0_lo := hz.literal.storageCapLower 4 0 rfl
  have h1_hi := hz.literal.storageCapUpper 4 1 rfl
  have h2_lo := hz.literal.storageCapLower 4 2 rfl
  rw [cumStoragePower_fin3_0] at h0_lo
  rw [cumStoragePower_fin3_1] at h1_hi
  rw [cumStoragePower_fin3_2] at h2_lo
  norm_num [storageExParams, storageExFull, Fin.isValue] at h0_lo h1_hi h2_lo ⊢
  linarith

/-- Joint intended-domain instantiation of `StorageAssumption.isOptimal_mergeSolution`: every
hypothesis of the valid-transfer decomposition optimality theorem holds jointly on
`(storageExFull, storageExD1, storageExFull)`. -/
theorem storageEx_isOptimal_mergeSolution :
    IsFullFeasible storageExNet (storageExParams (fun _ ↦ 0) 60)
        (mergeSolution (storageExAssump3 (fun _ ↦ 0) 60) storageExD1 storageExFull) ∧
      fullObjective storageExNet (storageExParams (fun _ ↦ 0) 60)
          (mergeSolution (storageExAssump3 (fun _ ↦ 0) 60) storageExD1 storageExFull) ≤
        fullObjective storageExNet (storageExParams (fun _ ↦ 0) 60) storageExFull :=
  (storageExAssump3 (fun _ ↦ 0) 60).isOptimal_mergeSolution
    (storageExParams_isPhysical (fun _ ↦ 0) 60)
    storageExFull_feasible.1 storageExFull_feasible.2
    storageExD1_feasible.1 storageExD1_feasible.2 storageExD1_optimal
    storageExD2_optimal.1 storageExD2_optimal.2
    (fun a t ha ↦ by fin_cases a <;> simp_all [storageExNet, storageExParams, storageExFull,
      storageExD1, storageExAssump3, storageExAssumption])
    (fun a t ha ↦ by fin_cases a <;> simp_all [storageExNet, storageExFull, storageExD1,
      storageExAssump3, storageExAssumption]; norm_num)
    (fun a t ha ↦ by fin_cases a <;> fin_cases t <;> simp_all [storageExNet, storageExFull,
      storageExD1] <;> norm_num)
    (fun a t ha _ ↦ by fin_cases a <;> fin_cases t <;> simp_all [storageExNet, storageExParams,
      storageExFull, storageExD1, storageExAssump3, storageExAssumption]; norm_num)
    (fun a t ha _ ↦ by fin_cases a <;> fin_cases t <;> simp_all [storageExNet, storageExParams,
      storageExFull, storageExD1, storageExAssump3, storageExAssumption] <;> norm_num)
    (fun a t ha ↦ by fin_cases a <;> fin_cases t <;> simp_all [storageExNet, storageExD1] <;>
      norm_num)

/-! ### Counterexamples for Section 6 Errata -/

/-- Counterexample showing that merging under literal `(D'')` feasibility need not preserve full
feasibility: modifying `storageExD1` by shifting pump power `P_{a,0}'' = -1` and
`P_{h(a),0}'' = 3/1000 + 1` preserves every constraint of `IsDecomp2LiteralFeasible`, yet
`mergeSolution` violates `IsStepFeasible.pumpPowerEq` on the storage arc. -/
theorem decomp2Literal_mergeSolution_not_fullFeasible :
    ∃ x'' : StorageState (Fin 4) (Fin 5) 3,
      IsDecomp2LiteralFeasible (storageExAssump3 (fun _ ↦ 0) 60) storageExD1 x'' ∧
      ¬ IsFullFeasible storageExNet (storageExParams (fun _ ↦ 0) 60)
          (mergeSolution (storageExAssump3 (fun _ ↦ 0) 60) storageExD1 x'') := by
  let x'' : StorageState (Fin 4) (Fin 5) 3 :=
    { storageExD1 with
      pumpPower := fun a t ↦
        if t = 0 then (if a = 4 then -1 else if a = 3 then 3 / 1000 + 1 else 0)
        else storageExD1.pumpPower a t }
  refine ⟨x'', ?_, fun hfull ↦ ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      intro a t ha <;> fin_cases a <;> fin_cases t <;>
      simp_all [storageExNet, storageExParams, storageExD1, storageExAssump3,
        storageExAssumption, Fin.isValue, cumStoragePower_fin3_0, cumStoragePower_fin3_1,
        cumStoragePower_fin3_2, x''] <;> norm_num
  · have hp := (hfull.step 0).pumpPowerEq 4 (Or.inr rfl)
    rw [mergeSolution_pumpPower, mergeSolution_flow, mergeSolution_pressure,
      mergeSolution_pressure] at hp
    simp [storageExNet, storageExParams, storageExD1, x''] at hp

/-- Two-pair parallel-storage network (`6` nodes, `9` arcs): nodes `0, 1, 4` in the return part,
`2, 3, 5` in the supply part; arcs `0, 1` supply pipes to `5`, `2 : 5 → 4` demand, `3, 4` return
pipes from `4`, `(5, 6)` heating/storage at `(0, 2)`, and `(7, 8)` heating/storage at `(1, 3)`. -/
def twoPairNet : StorageNetwork (Fin 6) (Fin 9) where
  isSupply | 0 | 1 | 4 => false | 2 | 3 | 5 => true
  src | 0 => 2 | 1 => 3 | 2 => 5 | 3 => 4 | 4 => 4 | 5 => 0 | 6 => 0 | 7 => 1 | 8 => 1
  tgt | 0 => 5 | 1 => 5 | 2 => 4 | 3 => 0 | 4 => 1 | 5 => 2 | 6 => 2 | 7 => 3 | 8 => 3
  kind
    | 0 | 1 => .supplyPipe | 2 => .demand | 3 | 4 => .returnPipe
    | 5 | 7 => .heating | 6 | 8 => .storage
  endpoints_valid a := by fin_cases a <;> decide

/-- Physical 2-step parameters on `twoPairNet`. -/
noncomputable def twoPairParams : StorageParams twoPairNet 2 :=
  { zeta := fun _ ↦ 1, length := fun _ ↦ 1, heatLoss := fun _ _ ↦ 0, maxFlow := fun _ _ ↦ 10
    maxTemp := fun _ ↦ 90, pumpEff := fun _ ↦ 1, heatDemand := fun a _ ↦ if a = 2 then 160 else 0
    minPressureDrop := 1, height := fun _ ↦ 0, heatCap := 4, ambientTemp := 20
    waterDensity := 1000, gravity := 10, refNode := 0, refPressure := 10
    fixedReturnTemp := 40, storageCap := fun _ ↦ 100, elecCost := fun _ _ ↦ 1
    heatCost := fun _ _ ↦ 1 }

/-- `twoPairParams` satisfies `StorageParams.IsPhysical`. -/
theorem twoPairParams_isPhysical : twoPairParams.IsPhysical :=
  { heatCap_pos := by norm_num [twoPairParams], waterDensity_pos := by norm_num [twoPairParams]
    gravity_pos := by norm_num [twoPairParams], minPressureDrop_pos := by norm_num [twoPairParams]
    pumpEff_pos := fun _ _ ↦ by norm_num [twoPairParams]
    pumpEff_le_one := fun _ _ ↦ by norm_num [twoPairParams]
    storageCap_pos := fun _ _ ↦ by norm_num [twoPairParams]
    maxFlow_nonneg := fun _ _ _ ↦ by norm_num [twoPairParams] }

/-- Explicit `StorageAssumption` instance on `twoPairNet`. -/
noncomputable def twoPairAssump : StorageAssumption twoPairNet twoPairParams where
  constEff := 1
  constEff_pos := zero_lt_one
  pumpEff_eq _ _ := rfl
  hArc a := if a = 6 then 5 else 7
  sArc h := if h = 5 then 6 else 8
  hArc_heating {a} ha := by fin_cases a <;> simp_all [twoPairNet]
  hArc_src {a} ha := by fin_cases a <;> simp_all [twoPairNet]
  hArc_tgt {a} ha := by fin_cases a <;> simp_all [twoPairNet]
  sArc_storage {h} hh := by fin_cases h <;> simp_all [twoPairNet]
  hArc_sArc {h} hh := by fin_cases h <;> simp_all [twoPairNet]
  sArc_hArc {a} ha := by fin_cases a <;> simp_all [twoPairNet]
  retArc a := if a = 6 then 3 else 4
  supArc a := if a = 6 then 0 else 1
  retArc_kind {a} ha := by fin_cases a <;> simp_all [twoPairNet]
  retArc_tgt {a} ha := by fin_cases a <;> simp_all [twoPairNet]
  supArc_kind {a} ha := by fin_cases a <;> simp_all [twoPairNet]
  supArc_src {a} ha := by fin_cases a <;> simp_all [twoPairNet]
  inArc_src_eq {a e} ha htgt := by
    fin_cases a <;> fin_cases e <;> simp_all [twoPairNet]
  outArc_src_eq {a e} ha hsrc := by
    fin_cases a <;> fin_cases e <;> simp_all [twoPairNet]
  inArc_tgt_eq {a e} ha htgt := by
    fin_cases a <;> fin_cases e <;> simp_all [twoPairNet]
  outArc_tgt_eq {a e} ha hsrc := by
    fin_cases a <;> fin_cases e <;> simp_all [twoPairNet]
  elecCost_eq _ _ := rfl

private lemma twoPairAssump_hArc (a : Fin 9) :
    twoPairAssump.hArc a = if a = 6 then 5 else 7 := rfl

private lemma twoPairAssump_retArc (a : Fin 9) :
    twoPairAssump.retArc a = if a = 6 then 3 else 4 := rfl

private lemma twoPairAssump_supArc (a : Fin 9) :
    twoPairAssump.supArc a = if a = 6 then 0 else 1 := rfl

private lemma twoPair_outArcs_eq (v : Fin 6) :
    twoPairNet.outArcs v = match v with
      | 0 => {5, 6} | 1 => {7, 8} | 2 => {0} | 3 => {1} | 4 => {3, 4} | 5 => {2} := by
  fin_cases v <;> (ext a; rw [twoPairNet.mem_outArcs]; fin_cases a <;> decide)

private lemma twoPair_inArcs_eq (v : Fin 6) :
    twoPairNet.inArcs v = match v with
      | 0 => {3} | 1 => {4} | 2 => {5, 6} | 3 => {7, 8} | 4 => {2} | 5 => {0, 1} := by
  fin_cases v <;> (ext a; rw [twoPairNet.mem_inArcs]; fin_cases a <;> decide)

private lemma stepFeasible_twoPair {x : StorageState (Fin 6) (Fin 9) 2} {t : Fin 2}
    (hfc : ∀ v : Fin 6, (match v with
      | 0 => x.flow 5 t + x.flow 6 t - x.flow 3 t
      | 1 => x.flow 7 t + x.flow 8 t - x.flow 4 t
      | 2 => x.flow 0 t - (x.flow 5 t + x.flow 6 t)
      | 3 => x.flow 1 t - (x.flow 7 t + x.flow 8 t)
      | 4 => x.flow 3 t + x.flow 4 t - x.flow 2 t
      | 5 => x.flow 2 t - (x.flow 0 t + x.flow 1 t)) = 0)
    (htm : ∀ v, storageTempMixingEq twoPairNet x v t)
    (hpp : ∀ a ∈ ({0, 1, 3, 4} : Finset (Fin 9)),
      x.pressure (twoPairNet.src a) t - x.pressure (twoPairNet.tgt a) t -
        x.flow a t * |x.flow a t| = 0)
    (hdp : 1 ≤ x.pressure 5 t - x.pressure 4 t)
    (hppow : ∀ a ∈ ({5, 6, 7, 8} : Finset (Fin 9)),
      x.pumpPower a t = (1 / 1000) *
        (x.pressure (twoPairNet.tgt a) t - x.pressure (twoPairNet.src a) t) * x.flow a t)
    (hpt : ∀ a ∈ ({0, 1, 3, 4} : Finset (Fin 9)),
      |x.flow a t| * x.endTemp a t = |x.flow a t| * x.startTemp a t)
    (hdh : 4 * x.flow 2 t * (x.nodeTemp 5 t - 40) = 160)
    (hhh : ∀ a ∈ ({5, 7} : Finset (Fin 9)),
      x.heatPower a t = 4 * x.flow a t * (x.nodeTemp (twoPairNet.src a) t - x.endTemp a t))
    (hsh : ∀ a ∈ ({6, 8} : Finset (Fin 9)),
      x.storagePower a t = 4 * |x.flow a t| * (x.startTemp a t - x.endTemp a t))
    (hss : ∀ a ∈ ({6, 8} : Finset (Fin 9)), x.storagePower a t * x.flow a t ≤ 0)
    (hst : ∀ a ∈ ({0, 1, 3, 4, 6, 8} : Finset (Fin 9)),
      x.startTemp a t = x.nodeTemp (twoPairNet.src a) t * x.bPos a t +
        x.nodeTemp (twoPairNet.tgt a) t * x.bNeg a t)
    (hhst : ∀ a ∈ ({5, 7} : Finset (Fin 9)), x.startTemp a t = x.nodeTemp (twoPairNet.src a) t)
    (hfd : ∀ a ∈ ({2, 5, 7} : Finset (Fin 9)), x.bPos a t = 1 ∧ x.bNeg a t = 0)
    (hds : ∀ a ∈ ({0, 1, 3, 4, 6, 8} : Finset (Fin 9)), x.bPos a t + x.bNeg a t = 1)
    (href : x.pressure 0 t = 10)
    (hfb : ∀ a ∈ ({0, 1, 3, 4, 6, 8} : Finset (Fin 9)),
      -10 * x.bNeg a t ≤ x.flow a t ∧ x.flow a t ≤ 10 * x.bPos a t)
    (hntl : ∀ v, 20 ≤ x.nodeTemp v t) (hetl : ∀ a, 20 ≤ x.endTemp a t)
    (hdet : x.endTemp 2 t = 40)
    (hhetu : ∀ a ∈ ({5, 7} : Finset (Fin 9)), x.endTemp a t ≤ 90)
    (hhpn : ∀ a ∈ ({5, 7} : Finset (Fin 9)), 0 ≤ x.pumpPower a t)
    (hhhn : ∀ a ∈ ({5, 7} : Finset (Fin 9)), x.heatPower a t ≤ 0)
    (hfnn : ∀ a ∈ ({2, 5, 7} : Finset (Fin 9)), 0 ≤ x.flow a t)
    (hdb : ∀ a ∈ ({0, 1, 3, 4, 6, 8} : Finset (Fin 9)),
      (x.bPos a t = 0 ∨ x.bPos a t = 1) ∧ (x.bNeg a t = 0 ∨ x.bNeg a t = 1)) :
    IsStepFeasible twoPairNet twoPairParams x t where
  flowCons v := by
    have hv := hfc v
    fin_cases v <;> rw [twoPair_outArcs_eq, twoPair_inArcs_eq] <;>
      simp only [Finset.sum_pair (by decide : (5 : Fin 9) ≠ 6),
        Finset.sum_pair (by decide : (7 : Fin 9) ≠ 8),
        Finset.sum_pair (by decide : (3 : Fin 9) ≠ 4),
        Finset.sum_pair (by decide : (0 : Fin 9) ≠ 1), Finset.sum_singleton, Fin.isValue] <;>
      exact hv
  tempMix := htm
  pipePressure a ha := by
    fin_cases a <;> first
      | exact absurd ha (by decide)
      | (norm_num [twoPairParams]; exact hpp _ (by decide))
  demandPressure a ha := by fin_cases a <;> first | exact absurd ha (by decide) | exact hdp
  pumpPowerEq a ha := by
    fin_cases a <;> first
      | exact absurd ha (by decide)
      | (norm_num [twoPairParams]; exact hppow _ (by decide))
  pipeTemp a ha := by
    have h := hpt a
    fin_cases a <;> first
      | exact absurd ha (by decide)
      | (rw [show twoPairParams.heatLoss _ t = 0 from rfl]; simp only [zero_mul, zero_div, sub_zero]
         exact h (by decide))
  demandHeat a ha := by fin_cases a <;> first | exact absurd ha (by decide) | exact hdh
  heatingHeat a ha := by
    fin_cases a <;> first | exact absurd ha (by decide) | exact hhh _ (by decide)
  storageHeat a ha := by
    fin_cases a <;> first | exact absurd ha (by decide) | exact hsh _ (by decide)
  storageSign a ha := by
    fin_cases a <;> first | exact absurd ha (by decide) | exact hss _ (by decide)
  startTempEq a ha := by
    fin_cases a <;> first | exact absurd ha (by decide) | exact hst _ (by decide)
  heatingStartTemp a ha := by
    fin_cases a <;> first | exact absurd ha (by decide) | exact hhst _ (by decide)
  fixedDir a ha := by
    fin_cases a <;> first | exact absurd ha (by decide) | exact hfd _ (by decide)
  dirSum a ha := by
    fin_cases a <;> first | exact absurd ha (by decide) | exact hds _ (by decide)
  refPressureEq := href
  flowBounds a ha := by
    have h := hfb a
    fin_cases a <;> first
      | exact absurd ha (by decide)
      | (rw [show twoPairParams.maxFlow _ t = 10 from rfl]; exact h (by decide))
  nodeTempLower := hntl
  endTempLower := hetl
  demandEndTemp a ha := by fin_cases a <;> first | exact absurd ha (by decide) | exact hdet
  heatingEndTempUpper a ha := by
    fin_cases a <;> first | exact absurd ha (by decide) | exact hhetu _ (by decide)
  heatingPumpNonneg a ha := by
    fin_cases a <;> first | exact absurd ha (by decide) | exact hhpn _ (by decide)
  heatingHeatNonpos a ha := by
    fin_cases a <;> first | exact absurd ha (by decide) | exact hhhn _ (by decide)
  fixedArcFlowNonneg a ha := by
    fin_cases a <;> first | exact absurd ha (by decide) | exact hfnn _ (by decide)
  dirBinary a ha := by
    fin_cases a <;> first | exact absurd ha (by decide) | exact hdb _ (by decide)

private lemma fullFeasible_storageEx {m : ℕ} {P : StorageParams storageExNet m}
    {x : StorageState (Fin 4) (Fin 5) m} (hstep : ∀ t, IsStepFeasible storageExNet P x t)
    (hlo : ∀ t, 0 ≤ P.storageCap 4 + cumStoragePower x 4 t)
    (hhi : ∀ t, cumStoragePower x 4 t ≤ 0) :
    IsFullFeasible storageExNet P x where
  step := hstep
  storageCapLower a t ha := by fin_cases a <;> first | exact absurd ha (by decide) | exact hlo t
  storageCapUpper a t ha := by
    fin_cases a <;> first | exact absurd ha (by decide) | exact add_le_of_nonpos_right (hhi t)

private lemma decomp1Feasible_storageEx {m : ℕ} {P : StorageParams storageExNet m}
    {x : StorageState (Fin 4) (Fin 5) m} (hstep : ∀ t, IsStepFeasible storageExNet P x t)
    (hcap : 0 ≤ P.storageCap 4) (hf0 : ∀ t, x.flow 4 t = 0)
    (hs0 : ∀ t, x.storagePower 4 t = 0) (hp0 : ∀ t, x.pumpPower 4 t = 0) :
    IsDecomp1Feasible storageExNet P x where
  full := fullFeasible_storageEx hstep
    (fun t ↦ by rw [cumStoragePower_def, Finset.sum_eq_zero fun l _ ↦ hs0 l, add_zero]; exact hcap)
    (fun t ↦ by rw [cumStoragePower_def, Finset.sum_eq_zero fun l _ ↦ hs0 l])
  storageFlowZero a t ha := by fin_cases a <;> first | exact absurd ha (by decide) | exact hf0 t
  storagePowerZero a t ha := by fin_cases a <;> first | exact absurd ha (by decide) | exact hs0 t
  storagePumpZero a t ha := by fin_cases a <;> first | exact absurd ha (by decide) | exact hp0 t

private lemma fullFeasible_twoPair {x : StorageState (Fin 6) (Fin 9) 2}
    (hstep : ∀ t, IsStepFeasible twoPairNet twoPairParams x t)
    (hlo : ∀ t, 0 ≤ 100 + cumStoragePower x 6 t ∧ 0 ≤ 100 + cumStoragePower x 8 t)
    (hhi : ∀ t, cumStoragePower x 6 t ≤ 0 ∧ cumStoragePower x 8 t ≤ 0) :
    IsFullFeasible twoPairNet twoPairParams x where
  step := hstep
  storageCapLower a t ha := by
    fin_cases a <;> first
      | exact absurd ha (by decide)
      | (norm_num [twoPairParams]; exact (hlo t).1)
      | (norm_num [twoPairParams]; exact (hlo t).2)
  storageCapUpper a t ha := by
    fin_cases a <;> first
      | exact absurd ha (by decide)
      | exact add_le_of_nonpos_right (hhi t).1
      | exact add_le_of_nonpos_right (hhi t).2

private lemma hasPositiveConnectorFlow_twoPair {x : StorageState (Fin 6) (Fin 9) 2}
    (hret : ∀ t, (0 ≤ x.flow 3 t ∧ x.bPos 3 t = 1 ∧ x.bNeg 3 t = 0) ∧
      (0 ≤ x.flow 4 t ∧ x.bPos 4 t = 1 ∧ x.bNeg 4 t = 0))
    (hsup : ∀ t, (0 ≤ x.flow 0 t ∧ x.bPos 0 t = 1 ∧ x.bNeg 0 t = 0) ∧
      (0 ≤ x.flow 1 t ∧ x.bPos 1 t = 1 ∧ x.bNeg 1 t = 0)) :
    HasPositiveConnectorFlow twoPairAssump x where
  retFlow_nonneg a t ha := by
    rw [twoPairAssump_retArc]
    fin_cases a <;> first | exact absurd ha (by decide) | exact (hret t).1.1 | exact (hret t).2.1
  retDir a t ha := by
    rw [twoPairAssump_retArc]
    fin_cases a <;> first | exact absurd ha (by decide) | exact (hret t).1.2 | exact (hret t).2.2
  supFlow_nonneg a t ha := by
    rw [twoPairAssump_supArc]
    fin_cases a <;> first | exact absurd ha (by decide) | exact (hsup t).1.1 | exact (hsup t).2.1
  supDir a t ha := by
    rw [twoPairAssump_supArc]
    fin_cases a <;> first | exact absurd ha (by decide) | exact (hsup t).1.2 | exact (hsup t).2.2

private noncomputable def twoPairWitnessFull : StorageState (Fin 6) (Fin 9) 2 where
  flow a t := match a with
    | 0 | 1 | 3 | 4 | 7 => 1
    | 2 => 2
    | 5 => if t = 1 then 2 else 0
    | 6 => if t = 1 then -1 else 1
    | 8 => 0
  pressure v _ := match v with | 0 | 1 => 10 | 2 | 3 => 14 | 4 => 11 | 5 => 13
  nodeTemp v t := match v with
    | 0 => if t = 1 then 30 else 40
    | 1 | 4 => 40
    | 2 => if t = 1 then 30 else 50
    | 3 => if t = 1 then 90 else 70
    | 5 => 60
  startTemp a t := match a with
    | 0 => if t = 1 then 30 else 50
    | 1 => if t = 1 then 90 else 70
    | 2 => 60
    | 3 | 4 | 7 | 8 => 40
    | 5 => if t = 1 then 30 else 40
    | 6 => if t = 1 then 30 else 40
  endTemp a t := match a with
    | 0 => if t = 1 then 30 else 50
    | 1 => if t = 1 then 90 else 70
    | 2 | 3 | 4 | 8 => 40
    | 5 => if t = 1 then 30 else 50
    | 6 => if t = 1 then 20 else 50
    | 7 => if t = 1 then 90 else 70
  bPos a t := if a = 6 ∧ t = 1 then 0 else 1
  bNeg a t := if a = 6 ∧ t = 1 then 1 else 0
  heatPower a t := if a = 7 then (if t = 1 then -200 else -120) else 0
  storagePower a t := if a = 6 then (if t = 1 then 40 else -40) else 0
  pumpPower a t := match a with
    | 5 => if t = 1 then 8 / 1000 else 0
    | 6 => if t = 1 then -4 / 1000 else 4 / 1000
    | 7 => 4 / 1000
    | _ => 0

private lemma twoPairWitnessFull_feasible :
    IsFullFeasible twoPairNet twoPairParams twoPairWitnessFull ∧
      HasPositiveConnectorFlow twoPairAssump twoPairWitnessFull := by
  have hstep : ∀ t : Fin 2, IsStepFeasible twoPairNet twoPairParams twoPairWitnessFull t :=
    fun t ↦ by
      fin_cases t <;>
        (refine stepFeasible_twoPair
          (fun v ↦ by fin_cases v <;> norm_num [twoPairWitnessFull])
          (fun v ↦ by
            rw [storageTempMixingEq_def]; fin_cases v <;>
              rw [twoPair_outArcs_eq, twoPair_inArcs_eq] <;> norm_num [twoPairWitnessFull])
          ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
          (fun v ↦ by fin_cases v <;> norm_num [twoPairWitnessFull])
          (fun a ↦ by fin_cases a <;> norm_num [twoPairWitnessFull])
          ?_ ?_ ?_ ?_ ?_ ?_ <;>
          first
            | (intro a ha; fin_cases ha <;> norm_num [twoPairNet, twoPairWitnessFull])
            | norm_num [twoPairWitnessFull])
  exact ⟨fullFeasible_twoPair hstep
    (fun t ↦ by
      fin_cases t <;>
        norm_num [cumStoragePower_fin2_0, cumStoragePower_fin2_1, twoPairWitnessFull])
    (fun t ↦ by
      fin_cases t <;>
        norm_num [cumStoragePower_fin2_0, cumStoragePower_fin2_1, twoPairWitnessFull]),
    hasPositiveConnectorFlow_twoPair
      (fun t ↦ by fin_cases t <;> norm_num [twoPairWitnessFull])
      (fun t ↦ by fin_cases t <;> norm_num [twoPairWitnessFull])⟩

/-- Counterexample showing first-stage solution transfer fails without `T^-_{R(a)} ≤ T_{s(a)}`:
on `twoPairNet`, there exists a full feasible state with positive connector flows where
`T^-_{R(a_1),1}^* = 40 > 30 = T_{s(a_1),1}^*`, so `storagePower + heatPower = 40 > 0`, making any
first-stage state satisfying the thermal power transfer equation infeasible. -/
theorem transferD1_no_solution_without_retLeSup :
    ∃ x : StorageState (Fin 6) (Fin 9) 2,
      IsFullFeasible twoPairNet twoPairParams x ∧
      HasPositiveConnectorFlow twoPairAssump x ∧
      ¬ ∃ x' : StorageState (Fin 6) (Fin 9) 2,
        IsDecomp1Feasible twoPairNet twoPairParams x' ∧
        ∀ a t, twoPairNet.kind a = .storage →
          x'.heatPower (twoPairAssump.hArc a) t =
            x.storagePower a t + x.heatPower (twoPairAssump.hArc a) t := by
  refine ⟨twoPairWitnessFull, twoPairWitnessFull_feasible.1, twoPairWitnessFull_feasible.2, ?_⟩
  rintro ⟨x', hx', htr⟩
  have htr6 := htr 6 1 rfl
  have hle := (hx'.full.step 1).heatingHeatNonpos 5 rfl
  rw [twoPairAssump_hArc] at htr6
  norm_num [twoPairWitnessFull] at htr6
  linarith [htr6, hle]

/-- Single-step parameters on `storageExNet` parameterized by node heights `ht` and upper heating
temperature `tMax`. -/
noncomputable def storageExParams1 (ht : Fin 4 → ℝ) (tMax : ℝ) :
    StorageParams storageExNet 1 :=
  { zeta := fun _ ↦ 1, length := fun _ ↦ 1, heatLoss := fun _ _ ↦ 0, maxFlow := fun _ _ ↦ 10
    maxTemp := fun _ ↦ tMax, pumpEff := fun _ ↦ 1, heatDemand := fun a _ ↦ if a = 1 then 80 else 0
    minPressureDrop := 1, height := ht, heatCap := 4, ambientTemp := 20
    waterDensity := 1000, gravity := 10, refNode := 0, refPressure := 10
    fixedReturnTemp := 40, storageCap := fun _ ↦ 80, elecCost := fun _ _ ↦ 1
    heatCost := fun _ _ ↦ 1 }

/-- `storageExParams1 ht tMax` satisfies `StorageParams.IsPhysical`. -/
theorem storageExParams1_isPhysical (ht : Fin 4 → ℝ) (tMax : ℝ) :
    (storageExParams1 ht tMax).IsPhysical :=
  { heatCap_pos := by norm_num [storageExParams1]
    waterDensity_pos := by norm_num [storageExParams1]
    gravity_pos := by norm_num [storageExParams1]
    minPressureDrop_pos := by norm_num [storageExParams1]
    pumpEff_pos := fun _ _ ↦ by norm_num [storageExParams1]
    pumpEff_le_one := fun _ _ ↦ by norm_num [storageExParams1]
    storageCap_pos := fun _ _ ↦ by norm_num [storageExParams1]
    maxFlow_nonneg := fun _ _ _ ↦ by norm_num [storageExParams1] }

/-- Counterexample showing first-stage solution transfer fails without `p_{r(a)} ≤ p_{s(a)}`:
when node `2 = s(a)` sits at elevation `100` m and the storage alone supplies the demand
(`m_{h(a)}^* = 0, m_a^* = 1`), `P_a^* + P_{h(a)}^* < 0`, so no first-stage state can satisfy
`pumpPower h(a) = P_a^* + P_{h(a)}^*` and `pumpPower ≥ 0`. -/
theorem transferD1_no_solution_without_pressRise :
    let P := storageExParams1 (fun v ↦ if v = 2 then 100 else 0) 60
    let H := storageExAssumption P (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    ∃ x : StorageState (Fin 4) (Fin 5) 1,
      IsFullFeasible storageExNet P x ∧ HasPositiveConnectorFlow H x ∧
      ¬ ∃ x' : StorageState (Fin 4) (Fin 5) 1,
        IsDecomp1Feasible storageExNet P x' ∧
        ∀ a t, storageExNet.kind a = .storage →
          x'.pumpPower (H.hArc a) t = x.pumpPower a t + x.pumpPower (H.hArc a) t := by
  intro P H
  let x : StorageState (Fin 4) (Fin 5) 1 :=
    { flow := fun a _ ↦ if a = 3 then 0 else 1
      pressure := fun v _ ↦ match v with | 0 => 10 | 1 => 11 | 2 => 13 - 10 ^ 6 | 3 => 12
      nodeTemp := fun v _ ↦ match v with | 0 | 1 => 40 | 2 | 3 => 60
      startTemp := fun a _ ↦ match a with | 0 | 1 => 60 | 2 | 3 | 4 => 40
      endTemp := fun a _ ↦ match a with | 0 | 3 | 4 => 60 | 1 | 2 => 40
      bPos := fun _ _ ↦ 1, bNeg := fun _ _ ↦ 0, heatPower := fun _ _ ↦ 0
      storagePower := fun a _ ↦ if a = 4 then -80 else 0
      pumpPower := fun a _ ↦ if a = 4 then (3 - 10 ^ 6) / 1000 else 0 }
  have hstep : IsStepFeasible storageExNet P x 0 := by
    refine stepFeasible_storageEx ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun v ↦ by fin_cases v <;> norm_num [P, storageExParams1, x])
      (fun a ↦ by fin_cases a <;> norm_num [P, storageExParams1, x]) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [P, storageExParams1, x]
  refine ⟨x, fullFeasible_storageEx (fun t ↦ by fin_cases t; exact hstep)
    (fun t ↦ by fin_cases t; norm_num [P, storageExParams1, cumStoragePower_def, x])
    (fun t ↦ by fin_cases t; norm_num [cumStoragePower_def, x]),
    hasPositiveConnectorFlow_storageEx P (fun _ _ ↦ rfl) (fun _ ↦ rfl)
      (fun _ ↦ ⟨by norm_num [x], rfl, rfl⟩) (fun _ ↦ ⟨by norm_num [x], rfl, rfl⟩), ?_⟩
  rintro ⟨x', hx', htr⟩
  have htr4 := htr 4 0 rfl
  have hnn := (hx'.full.step 0).heatingPumpNonneg 3 rfl
  rw [show H.hArc 4 = 3 from storageExAssumption_hArc P _ _ 4] at htr4
  norm_num [x] at htr4
  linarith [htr4, hnn]

private noncomputable def storageExHighTempFull : StorageState (Fin 4) (Fin 5) 1 where
  flow a _ := match a with | 0 | 1 | 2 => 2 / 3 | 3 => 0 | 4 => 2 / 3
  pressure v _ := match v with | 0 => 10 | 1 => 94 / 9 | 2 => 107 / 9 | 3 => 103 / 9
  nodeTemp v _ := match v with | 0 | 1 => 40 | 2 | 3 => 70
  startTemp a _ := match a with | 0 | 1 => 70 | 2 | 3 | 4 => 40
  endTemp a _ := match a with | 0 | 4 => 70 | 1 | 2 => 40 | 3 => 60
  bPos _ _ := 1
  bNeg _ _ := 0
  heatPower _ _ := 0
  storagePower a _ := if a = 4 then -80 else 0
  pumpPower a _ := if a = 4 then 34 / 27000 else 0

private lemma storageExHighTempFull_feasible :
    let P := storageExParams1 (fun _ ↦ 0) 60
    let H := storageExAssumption P (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    IsFullFeasible storageExNet P storageExHighTempFull ∧
      HasPositiveConnectorFlow H storageExHighTempFull := by
  intro P H
  have hstep : IsStepFeasible storageExNet P storageExHighTempFull 0 := by
    refine stepFeasible_storageEx ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (fun v ↦ by fin_cases v <;> norm_num [P, storageExParams1, storageExHighTempFull])
      (fun a ↦ by fin_cases a <;> norm_num [P, storageExParams1, storageExHighTempFull])
      ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [P, storageExParams1, storageExHighTempFull]
  exact ⟨fullFeasible_storageEx (fun t ↦ by fin_cases t; exact hstep)
    (fun t ↦ by
      fin_cases t; norm_num [P, storageExParams1, cumStoragePower_def, storageExHighTempFull])
    (fun t ↦ by fin_cases t; norm_num [cumStoragePower_def, storageExHighTempFull]),
    hasPositiveConnectorFlow_storageEx P (fun _ _ ↦ rfl) (fun _ ↦ rfl)
      (fun _ ↦ ⟨by norm_num [storageExHighTempFull], rfl, rfl⟩)
      (fun _ ↦ ⟨by norm_num [storageExHighTempFull], rfl, rfl⟩)⟩

/-- Counterexample showing `transferToDecomp1` violates `heatingEndTempUpper` without
`T_{s(a)}^* ≤ maxTemp (h(a))`: when the storage discharges at `70` °C and `maxTemp (h(a)) = 60`,
`x` is full feasible while `(transferToDecomp1 H x).endTemp (h(a)) 0 = 70 > 60`. -/
theorem transferToDecomp1_fails_without_tempLe :
    let P := storageExParams1 (fun _ ↦ 0) 60
    let H := storageExAssumption P (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    ∃ x : StorageState (Fin 4) (Fin 5) 1,
      IsFullFeasible storageExNet P x ∧ HasPositiveConnectorFlow H x ∧
      ¬ IsDecomp1Feasible storageExNet P (H.transferToDecomp1 x) := by
  intro P H
  refine ⟨storageExHighTempFull, storageExHighTempFull_feasible.1,
    storageExHighTempFull_feasible.2, fun hd1 ↦ ?_⟩
  have hub := (hd1.full.step 0).heatingEndTempUpper 3 rfl
  rw [StorageAssumption.transferToDecomp1_endTemp_heating H storageExHighTempFull rfl] at hub
  norm_num [storageExNet, P, storageExParams1, storageExHighTempFull] at hub

/-- Common-parameter counterexample on `(twoPairNet, twoPairParams)` showing second-stage solution
transfer fails for `IsDecomp2BoundedFeasible` without `Q_{h(a),t}' ≤ S_{a,t}^*` (and simultaneously
refuting `S_a^* = Q_{h(a)}'` when `m_{h(a)}' ≤ m_a^*`): `x` is full feasible with `S_{6,0}^* = -40`
and `m_{6,0}^* = 1`, while `x'` is `(D')`-feasible on the **same** `twoPairParams` with
`m_{5,0}' = 1` and `Q_{5,0}' = -20`, so any state satisfying `Q_{5,0}'' = Q_{5,0}' - S_{6,0}^* = 20`
violates `heatingHeatNonpos`. -/
theorem transferD2_no_bounded_solution_without_discharging_bound :
    ∃ x x' : StorageState (Fin 6) (Fin 9) 2,
      IsFullFeasible twoPairNet twoPairParams x ∧
      HasPositiveConnectorFlow twoPairAssump x ∧
      IsDecomp1Feasible twoPairNet twoPairParams x' ∧
      HasPositiveConnectorFlow twoPairAssump x' ∧
      x'.flow 5 0 ≤ x.flow 6 0 ∧
      x.storagePower 6 0 ≠ x'.heatPower 5 0 ∧
      ¬ ∃ x'' : StorageState (Fin 6) (Fin 9) 2,
        IsDecomp2BoundedFeasible twoPairAssump x' x'' ∧
        ∀ a t, twoPairNet.kind a = .storage →
          x''.heatPower (twoPairAssump.hArc a) t =
            x'.heatPower (twoPairAssump.hArc a) t - x.storagePower a t := by
  let x' : StorageState (Fin 6) (Fin 9) 2 :=
    { flow := fun a _ ↦ match a with
        | 0 | 1 | 3 | 4 | 5 | 7 => 1 | 2 => 2 | 6 | 8 => 0
      pressure := fun v _ ↦ match v with | 0 | 1 => 10 | 2 | 3 => 14 | 4 => 11 | 5 => 13
      nodeTemp := fun v _ ↦ match v with
        | 0 | 1 | 4 => 40 | 2 => 45 | 3 => 75 | 5 => 60
      startTemp := fun a _ ↦ match a with
        | 0 => 45 | 1 => 75 | 2 => 60 | 3 | 4 | 5 | 6 | 7 | 8 => 40
      endTemp := fun a _ ↦ match a with
        | 0 | 5 => 45 | 1 | 7 => 75 | 2 | 3 | 4 | 6 | 8 => 40
      bPos := fun _ _ ↦ 1, bNeg := fun _ _ ↦ 0
      heatPower := fun a _ ↦ if a = 5 then -20 else if a = 7 then -140 else 0
      storagePower := fun _ _ ↦ 0
      pumpPower := fun a _ ↦ if a = 5 ∨ a = 7 then 4 / 1000 else 0 }
  have hstep' : ∀ t : Fin 2, IsStepFeasible twoPairNet twoPairParams x' t :=
    fun t ↦ by
      refine stepFeasible_twoPair
        (fun v ↦ by fin_cases v <;> norm_num [x'])
        (fun v ↦ by
          rw [storageTempMixingEq_def]
          fin_cases v <;> rw [twoPair_outArcs_eq, twoPair_inArcs_eq] <;> norm_num [x'])
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        (fun v ↦ by fin_cases v <;> norm_num [x'])
        (fun a ↦ by fin_cases a <;> norm_num [x'])
        ?_ ?_ ?_ ?_ ?_ ?_ <;>
        first | (intro a ha; fin_cases ha <;> norm_num [twoPairNet, x']) | norm_num [x']
  refine ⟨twoPairWitnessFull, x', twoPairWitnessFull_feasible.1, twoPairWitnessFull_feasible.2,
    ⟨fullFeasible_twoPair hstep'
      (fun t ↦ by fin_cases t <;> norm_num [cumStoragePower_fin2_0, cumStoragePower_fin2_1, x'])
      (fun t ↦ by fin_cases t <;> norm_num [cumStoragePower_fin2_0, cumStoragePower_fin2_1, x']),
      ?_, ?_, ?_⟩,
    hasPositiveConnectorFlow_twoPair (fun _ ↦ by norm_num [x']) (fun _ ↦ by norm_num [x']),
    by norm_num [x', twoPairWitnessFull], by norm_num [x', twoPairWitnessFull], ?_⟩
  · intro a t ha; fin_cases a <;> simp_all [twoPairNet, x']
  · intro a _ _; exact rfl
  · intro a t ha; fin_cases a <;> simp_all [twoPairNet, x']
  · rintro ⟨x'', hx'', htr⟩
    have htr6 := htr 6 0 rfl
    have hle := hx''.heatingHeatNonpos 6 0 rfl
    rw [twoPairAssump_hArc] at htr6 hle
    norm_num [x', twoPairWitnessFull] at htr6 hle
    linarith [htr6, hle]

/-- Common-parameter counterexample on `storageExNet` (`n = 2`) showing second-stage solution
transfer fails for `IsDecomp2BoundedFeasible` without the charging capacity bound
`S_{a,t}^* ≤ c_p * maxFlow a t * (T_{s(a),t}' - τ)`: when `x` charges `+80` at `80` °C with
`maxFlow 4 = 1/2` while `x'` runs at `50` °C on the same parameters, any bound-complete `(D'')`
state has `S_{4,1}'' ≤ 4 * (1/2) * (50 - 20) = 60 < 80`. -/
theorem transferD2_no_bounded_solution_without_charging_bound :
    let P : StorageParams storageExNet 2 :=
      { zeta := fun _ ↦ 1, length := fun _ ↦ 1, heatLoss := fun _ _ ↦ 0
        maxFlow := fun a _ ↦ if a = 4 then 1 / 2 else 10
        maxTemp := fun _ ↦ 80, pumpEff := fun _ ↦ 1
        heatDemand := fun a _ ↦ if a = 1 then 80 else 0
        minPressureDrop := 1, height := fun _ ↦ 0, heatCap := 4, ambientTemp := 20
        waterDensity := 1000, gravity := 10, refNode := 0, refPressure := 10
        fixedReturnTemp := 40, storageCap := fun _ ↦ 80, elecCost := fun _ _ ↦ 1
        heatCost := fun _ _ ↦ 1 }
    let H := storageExAssumption P (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    P.IsPhysical ∧
    ∃ x x' : StorageState (Fin 4) (Fin 5) 2,
      IsFullFeasible storageExNet P x ∧ HasPositiveConnectorFlow H x ∧
      IsDecomp1Feasible storageExNet P x' ∧ HasPositiveConnectorFlow H x' ∧
      ¬ ∃ x'' : StorageState (Fin 4) (Fin 5) 2,
        IsDecomp2BoundedFeasible H x' x'' ∧
        ∀ a t, storageExNet.kind a = .storage → x''.storagePower a t = x.storagePower a t := by
  intro P H
  have hP : P.IsPhysical :=
    { heatCap_pos := by norm_num [P], waterDensity_pos := by norm_num [P]
      gravity_pos := by norm_num [P], minPressureDrop_pos := by norm_num [P]
      pumpEff_pos := fun _ _ ↦ by norm_num [P], pumpEff_le_one := fun _ _ ↦ by norm_num [P]
      storageCap_pos := fun _ _ ↦ by norm_num [P]
      maxFlow_nonneg := fun a _ _ ↦ by fin_cases a <;> norm_num [P] }
  let x : StorageState (Fin 4) (Fin 5) 2 :=
    { flow := fun a t ↦ match a with
        | 0 | 1 | 2 => 1 / 2 | 3 => if t = 1 then 1 else 0 | 4 => if t = 1 then -1 / 2 else 1 / 2
      pressure := fun v _ ↦ match v with | 0 => 10 | 1 => 41 / 4 | 2 => 23 / 2 | 3 => 45 / 4
      nodeTemp := fun v _ ↦ match v with | 0 | 1 => 40 | 2 | 3 => 80
      startTemp := fun a t ↦ match a with
        | 0 | 1 => 80 | 2 | 3 => 40 | 4 => if t = 1 then 80 else 40
      endTemp := fun a t ↦ match a with
        | 0 | 3 => 80 | 1 | 2 => 40 | 4 => if t = 1 then 40 else 80
      bPos := fun a t ↦ if a = 4 ∧ t = 1 then 0 else 1
      bNeg := fun a t ↦ if a = 4 ∧ t = 1 then 1 else 0
      heatPower := fun a t ↦ if a = 3 ∧ t = 1 then -160 else 0
      storagePower := fun a t ↦ if a = 4 then (if t = 1 then 80 else -80) else 0
      pumpPower := fun a t ↦ match a with
        | 3 => if t = 1 then 3 / 2000 else 0
        | 4 => if t = 1 then -3 / 4000 else 3 / 4000 | _ => 0 }
  let x' : StorageState (Fin 4) (Fin 5) 2 :=
    { flow := fun a _ ↦ if a = 4 then 0 else 2
      pressure := fun v _ ↦ match v with | 0 => 10 | 1 => 14 | 2 => 19 | 3 => 15
      nodeTemp := fun v _ ↦ match v with | 0 | 1 => 40 | 2 | 3 => 50
      startTemp := fun a _ ↦ match a with | 0 | 1 => 50 | 2 | 3 | 4 => 40
      endTemp := fun a _ ↦ match a with | 0 | 3 => 50 | 1 | 2 | 4 => 40
      bPos := fun _ _ ↦ 1, bNeg := fun _ _ ↦ 0
      heatPower := fun a _ ↦ if a = 3 then -80 else 0, storagePower := fun _ _ ↦ 0
      pumpPower := fun a _ ↦ if a = 3 then 18 / 1000 else 0 }
  have hstep : ∀ t : Fin 2, IsStepFeasible storageExNet P x t := fun t ↦ by
    fin_cases t <;>
      (refine stepFeasible_storageEx ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun v ↦ by fin_cases v <;> norm_num [P, x])
        (fun a ↦ by fin_cases a <;> norm_num [P, x]) ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [P, x])
  have hstep' : ∀ t : Fin 2, IsStepFeasible storageExNet P x' t := fun t ↦ by
    fin_cases t <;>
      (refine stepFeasible_storageEx ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun v ↦ by fin_cases v <;> norm_num [P, x'])
        (fun a ↦ by fin_cases a <;> norm_num [P, x']) ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [P, x'])
  refine ⟨hP, x, x',
    fullFeasible_storageEx hstep
      (fun t ↦ by fin_cases t <;> norm_num [P, cumStoragePower_fin2_0, cumStoragePower_fin2_1, x])
      (fun t ↦ by fin_cases t <;> norm_num [cumStoragePower_fin2_0, cumStoragePower_fin2_1, x]),
    hasPositiveConnectorFlow_storageEx P (fun _ _ ↦ rfl) (fun _ ↦ rfl)
      (fun t ↦ by fin_cases t <;> norm_num [x]) (fun t ↦ by fin_cases t <;> norm_num [x]),
    decomp1Feasible_storageEx hstep' (by norm_num [P]) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl),
    hasPositiveConnectorFlow_storageEx P (fun _ _ ↦ rfl) (fun _ ↦ rfl)
      (fun _ ↦ ⟨by norm_num [x'], rfl, rfl⟩) (fun _ ↦ ⟨by norm_num [x'], rfl, rfl⟩), ?_⟩
  rintro ⟨x'', hx'', htr⟩
  have htr4 := htr 4 1 rfl
  have hsh := hx''.literal.storageHeat 4 1 rfl
  have hsign := hx''.literal.storageSign 4 1 rfl
  have hst := hx''.literal.startTempEq 4 1 rfl
  have hdsum := hx''.literal.dirSum 4 1 rfl
  have hdb := hx''.literal.dirBinary 4 1 rfl
  have hfb := hx''.literal.flowBounds 4 1 rfl
  have htgt := hx''.tgtTempEq 4 1 rfl
  have hetl := hx''.storageEndTempLower 4 1 rfl
  have hS : x''.storagePower 4 1 = 80 := by norm_num [x] at htr4; exact htr4
  rw [hS] at hsh hsign
  have hf_neg : x''.flow 4 1 < 0 :=
    lt_of_le_of_ne (by linarith [hsign]) fun h0 ↦ by norm_num [h0] at hsh
  have hbp0 : x''.bPos 4 1 = 0 := by
    rcases hdb.1 with h0 | h1
    · exact h0
    · exfalso
      have hbn0 : x''.bNeg 4 1 = 0 := by linarith [hdsum, h1]
      have h0le : 0 ≤ x''.flow 4 1 := by have := hfb.1; norm_num [P, hbn0] at this; exact this
      linarith [hf_neg, h0le]
  have hbn1 : x''.bNeg 4 1 = 1 := by linarith [hdsum, hbp0]
  have hm_ge : -1 / 2 ≤ x''.flow 4 1 := by have := hfb.1; norm_num [P, hbn1] at this; linarith
  have hT2 : x''.nodeTemp 2 1 = 50 := by simpa [storageExNet, x'] using htgt
  have hstart : x''.startTemp 4 1 = 50 := by simpa [storageExNet, hbp0, hbn1, hT2] using hst
  have het20 : 20 ≤ x''.endTemp 4 1 := by simpa [P] using hetl
  rw [abs_of_neg hf_neg, hstart] at hsh
  norm_num [P] at hsh
  nlinarith [hsh, hm_ge, het20, hf_neg]

/-- Common-parameter counterexample on `storageExNet` (`n = 2`) showing second-stage solution
transfer fails for `IsDecomp2BoundedFeasible` without `p_{r(a),t}' ≤ p_{s(a),t}'`: when node `2`
sits at elevation `1/100` m (`ρ g h_2 = 100`) and step `1` has zero demand, `x` charges `+80` at
step `1` using heating flow `1` (`p_2^* = 11 > 10 = p_0^*`), while `x'` has zero flow at step `1`
(`p_2' = -89 < 10 = p_0'`), forcing `m_{3,1}'' > 0` and `P_{3,1}'' < 0`. -/
theorem transferD2_no_bounded_solution_without_pressRise :
    let P : StorageParams storageExNet 2 :=
      { zeta := fun _ ↦ 1, length := fun _ ↦ 1, heatLoss := fun _ _ ↦ 0
        maxFlow := fun _ _ ↦ 20, maxTemp := fun _ ↦ 60, pumpEff := fun _ ↦ 1
        heatDemand := fun a t ↦ if a = 1 then (if t = 0 then 800 else 0) else 0
        minPressureDrop := 1, height := fun v ↦ if v = 2 then 1 / 100 else 0
        heatCap := 4, ambientTemp := 20, waterDensity := 1000, gravity := 10
        refNode := 0, refPressure := 10, fixedReturnTemp := 40
        storageCap := fun _ ↦ 80, elecCost := fun _ _ ↦ 1, heatCost := fun _ _ ↦ 1 }
    let H := storageExAssumption P (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    P.IsPhysical ∧
    ∃ x x' : StorageState (Fin 4) (Fin 5) 2,
      IsFullFeasible storageExNet P x ∧ HasPositiveConnectorFlow H x ∧
      IsDecomp1Feasible storageExNet P x' ∧ HasPositiveConnectorFlow H x' ∧
      ¬ ∃ x'' : StorageState (Fin 4) (Fin 5) 2,
        IsDecomp2BoundedFeasible H x' x'' ∧
        ∀ a t, storageExNet.kind a = .storage → x''.storagePower a t = x.storagePower a t := by
  intro P H
  have hP : P.IsPhysical :=
    { heatCap_pos := by norm_num [P], waterDensity_pos := by norm_num [P]
      gravity_pos := by norm_num [P], minPressureDrop_pos := by norm_num [P]
      pumpEff_pos := fun _ _ ↦ by norm_num [P], pumpEff_le_one := fun _ _ ↦ by norm_num [P]
      storageCap_pos := fun _ _ ↦ by norm_num [P], maxFlow_nonneg := fun _ _ _ ↦ by norm_num [P] }
  let x : StorageState (Fin 4) (Fin 5) 2 :=
    { flow := fun a t ↦ match a with
        | 0 | 1 | 2 => if t = 0 then 10 else 0
        | 3 => if t = 0 then 9 else 1 | 4 => if t = 0 then 1 else -1
      pressure := fun v t ↦ match v with
        | 0 => 10 | 1 => if t = 0 then 110 else 10
        | 2 => if t = 0 then 111 else 11 | 3 => 111
      nodeTemp := fun v _ ↦ match v with | 0 | 1 => 40 | 2 | 3 => 60
      startTemp := fun a t ↦ match a with
        | 0 | 1 => 60 | 2 | 3 => 40 | 4 => if t = 0 then 40 else 60
      endTemp := fun a t ↦ match a with
        | 0 | 3 => 60 | 1 | 2 => 40 | 4 => if t = 0 then 60 else 40
      bPos := fun a t ↦ if a = 4 ∧ t = 1 then 0 else 1
      bNeg := fun a t ↦ if a = 4 ∧ t = 1 then 1 else 0
      heatPower := fun a t ↦ if a = 3 then (if t = 0 then -720 else -80) else 0
      storagePower := fun a t ↦ if a = 4 then (if t = 0 then -80 else 80) else 0
      pumpPower := fun a t ↦ match a with
        | 3 => if t = 0 then 909 / 1000 else 1 / 1000
        | 4 => if t = 0 then 101 / 1000 else -1 / 1000 | _ => 0 }
  let x' : StorageState (Fin 4) (Fin 5) 2 :=
    { flow := fun a t ↦ if a = 4 then 0 else if t = 0 then 10 else 0
      pressure := fun v t ↦ match v with
        | 0 => 10 | 1 => if t = 0 then 110 else 10
        | 2 => if t = 0 then 111 else -89 | 3 => if t = 0 then 111 else 11
      nodeTemp := fun v t ↦ match v with | 0 | 1 => 40 | 2 | 3 => if t = 0 then 60 else 40
      startTemp := fun a t ↦ match a with | 0 | 1 => if t = 0 then 60 else 40 | 2 | 3 | 4 => 40
      endTemp := fun a t ↦ match a with | 0 | 3 => if t = 0 then 60 else 40 | 1 | 2 | 4 => 40
      bPos := fun _ _ ↦ 1, bNeg := fun _ _ ↦ 0
      heatPower := fun a t ↦ if a = 3 ∧ t = 0 then -800 else 0, storagePower := fun _ _ ↦ 0
      pumpPower := fun a t ↦ if a = 3 ∧ t = 0 then 1010 / 1000 else 0 }
  have hstep : ∀ t : Fin 2, IsStepFeasible storageExNet P x t := fun t ↦ by
    fin_cases t <;>
      (refine stepFeasible_storageEx ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun v ↦ by fin_cases v <;> norm_num [P, x])
        (fun a ↦ by fin_cases a <;> norm_num [P, x]) ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [P, x])
  have hstep' : ∀ t : Fin 2, IsStepFeasible storageExNet P x' t := fun t ↦ by
    fin_cases t <;>
      (refine stepFeasible_storageEx ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun v ↦ by fin_cases v <;> norm_num [P, x'])
        (fun a ↦ by fin_cases a <;> norm_num [P, x']) ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [P, x'])
  refine ⟨hP, x, x',
    fullFeasible_storageEx hstep
      (fun t ↦ by fin_cases t <;> norm_num [P, cumStoragePower_fin2_0, cumStoragePower_fin2_1, x])
      (fun t ↦ by fin_cases t <;> norm_num [cumStoragePower_fin2_0, cumStoragePower_fin2_1, x]),
    hasPositiveConnectorFlow_storageEx P (fun _ _ ↦ rfl) (fun _ ↦ rfl)
      (fun t ↦ by fin_cases t <;> norm_num [x]) (fun t ↦ by fin_cases t <;> norm_num [x]),
    decomp1Feasible_storageEx hstep' (by norm_num [P]) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl),
    hasPositiveConnectorFlow_storageEx P (fun _ _ ↦ rfl) (fun _ ↦ rfl)
      (fun t ↦ by fin_cases t <;> norm_num [x']) (fun t ↦ by fin_cases t <;> norm_num [x']), ?_⟩
  rintro ⟨x'', hx'', htr⟩
  have htr4 := htr 4 1 rfl
  have hsh := hx''.literal.storageHeat 4 1 rfl
  have hsign := hx''.literal.storageSign 4 1 rfl
  have hfsum := hx''.literal.flowSum 4 1 rfl
  have hp3 := hx''.heatingPumpEq 4 1 rfl
  have hpnn := hx''.heatingPumpNonneg 4 1 rfl
  have hS : x''.storagePower 4 1 = 80 := by norm_num [x] at htr4; exact htr4
  rw [hS] at hsh hsign
  have hf_neg : x''.flow 4 1 < 0 :=
    lt_of_le_of_ne (by linarith [hsign]) fun h0 ↦ by norm_num [h0] at hsh
  rw [show H.hArc 4 = 3 from storageExAssumption_hArc P _ _ 4] at hfsum hp3 hpnn
  have hf3_pos : 0 < x''.flow 3 1 := by norm_num [x'] at hfsum; linarith [hfsum, hf_neg]
  have hp3_val : x''.pumpPower 3 1 = -(99 / 1000) * x''.flow 3 1 := by
    have hconst : H.constEff = 1 := rfl
    rw [hconst] at hp3; norm_num [storageExNet, P, x'] at hp3; linarith [hp3]
  nlinarith [hpnn, hp3_val, hf3_pos]

/-- Common-parameter counterexample on `storageExNet` (`n = 1`) showing literal second-stage
transfer (`IsDecomp2LiteralFeasible` together with nonnegative heating flow `0 ≤ m_{h(a)}''`) fails
without `0 < m_{h(a)}'`: when demand is `0`, `x` discharges `-80` by circulating flow `1` around
the loop (`T_0^* = T_3^* = 40`, `T_2^* = T^-_4 = 60`, `T^-_0 = 40` under pipe loss `μ_0 = 2`),
whereas `x'` has zero flow (`m_{3,0}' = 0`); any state with `m_4'' + m_3'' = 0` and `0 ≤ m_3''`
has `m_4'' ≤ 0`, incompatible with `S_4'' = -80 < 0` and `S_4'' * m_4'' ≤ 0`. -/
theorem transferD2_no_literal_solution_without_pos_heating_flow :
    let P : StorageParams storageExNet 1 :=
      { storageExParams1 (fun _ ↦ 0) 60 with
        heatLoss := fun a _ ↦ if a = 0 then 2 else 0, heatDemand := fun _ _ ↦ 0 }
    let H := storageExAssumption P (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    P.IsPhysical ∧
    ∃ x x' : StorageState (Fin 4) (Fin 5) 1,
      IsFullFeasible storageExNet P x ∧ HasPositiveConnectorFlow H x ∧
      IsDecomp1Feasible storageExNet P x' ∧ HasPositiveConnectorFlow H x' ∧
      ¬ ∃ x'' : StorageState (Fin 4) (Fin 5) 1,
        IsDecomp2LiteralFeasible H x' x'' ∧
        (∀ a t, storageExNet.kind a = .storage → 0 ≤ x''.flow (H.hArc a) t) ∧
        (∀ a t, storageExNet.kind a = .storage → x''.storagePower a t = x.storagePower a t) := by
  intro P H
  have hP : P.IsPhysical :=
    { heatCap_pos := by norm_num [P, storageExParams1]
      waterDensity_pos := by norm_num [P, storageExParams1]
      gravity_pos := by norm_num [P, storageExParams1]
      minPressureDrop_pos := by norm_num [P, storageExParams1]
      pumpEff_pos := fun _ _ ↦ by norm_num [P, storageExParams1]
      pumpEff_le_one := fun _ _ ↦ by norm_num [P, storageExParams1]
      storageCap_pos := fun _ _ ↦ by norm_num [P, storageExParams1]
      maxFlow_nonneg := fun _ _ _ ↦ by norm_num [P, storageExParams1] }
  let x : StorageState (Fin 4) (Fin 5) 1 :=
    { flow := fun a _ ↦ if a = 3 then 0 else 1
      pressure := fun v _ ↦ match v with | 0 => 10 | 1 => 11 | 2 => 13 | 3 => 12
      nodeTemp := fun v _ ↦ match v with | 0 | 1 | 3 => 40 | 2 => 60
      startTemp := fun a _ ↦ match a with | 0 => 60 | 1 | 2 | 3 | 4 => 40
      endTemp := fun a _ ↦ match a with | 4 => 60 | 0 | 1 | 2 | 3 => 40
      bPos := fun _ _ ↦ 1, bNeg := fun _ _ ↦ 0, heatPower := fun _ _ ↦ 0
      storagePower := fun a _ ↦ if a = 4 then -80 else 0
      pumpPower := fun a _ ↦ if a = 4 then 3 / 1000 else 0 }
  let x' : StorageState (Fin 4) (Fin 5) 1 :=
    { flow := fun _ _ ↦ 0
      pressure := fun v _ ↦ match v with | 0 | 1 => 10 | 2 | 3 => 11
      nodeTemp := fun _ _ ↦ 20, startTemp := fun _ _ ↦ 20
      endTemp := fun a _ ↦ if a = 1 then 40 else 20
      bPos := fun _ _ ↦ 1, bNeg := fun _ _ ↦ 0
      heatPower := fun _ _ ↦ 0, storagePower := fun _ _ ↦ 0, pumpPower := fun _ _ ↦ 0 }
  have hstep : IsStepFeasible storageExNet P x 0 := by
    refine stepFeasible_storageEx ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (fun v ↦ by fin_cases v <;> norm_num [P, storageExParams1, x])
      (fun a ↦ by fin_cases a <;> norm_num [P, storageExParams1, x]) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [P, storageExParams1, x]
  have hstep' : IsStepFeasible storageExNet P x' 0 := by
    refine stepFeasible_storageEx ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (fun v ↦ by fin_cases v <;> norm_num [P, storageExParams1, x'])
      (fun a ↦ by fin_cases a <;> norm_num [P, storageExParams1, x']) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [P, storageExParams1, x']
  refine ⟨hP, x, x',
    fullFeasible_storageEx (fun t ↦ by fin_cases t; exact hstep)
      (fun t ↦ by fin_cases t; norm_num [P, storageExParams1, cumStoragePower_def, x])
      (fun t ↦ by fin_cases t; norm_num [cumStoragePower_def, x]),
    hasPositiveConnectorFlow_storageEx P (fun _ _ ↦ rfl) (fun _ ↦ rfl)
      (fun _ ↦ ⟨by norm_num [x], rfl, rfl⟩) (fun _ ↦ ⟨by norm_num [x], rfl, rfl⟩),
    decomp1Feasible_storageEx (fun t ↦ by fin_cases t; exact hstep')
      (by norm_num [P, storageExParams1]) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl),
    hasPositiveConnectorFlow_storageEx P (fun _ _ ↦ rfl) (fun _ ↦ rfl)
      (fun _ ↦ ⟨by norm_num [x'], rfl, rfl⟩) (fun _ ↦ ⟨by norm_num [x'], rfl, rfl⟩), ?_⟩
  rintro ⟨x'', hx'', hfnn, htr⟩
  have htr4 := htr 4 0 rfl
  have hsh := hx''.storageHeat 4 0 rfl
  have hsign := hx''.storageSign 4 0 rfl
  have hfsum := hx''.flowSum 4 0 rfl
  have hf3 := hfnn 4 0 rfl
  rw [show H.hArc 4 = 3 from storageExAssumption_hArc P _ _ 4] at hfsum hf3
  have hS : x''.storagePower 4 0 = -80 := by norm_num [x] at htr4; exact htr4
  rw [hS] at hsh hsign
  have hf4_le : x''.flow 4 0 ≤ 0 := by norm_num [x'] at hfsum; linarith [hfsum, hf3]
  have hf4_neg : x''.flow 4 0 < 0 :=
    lt_of_le_of_ne hf4_le fun h0 ↦ by norm_num [h0] at hsh
  nlinarith [hsign, hf4_neg]

/-- Counterexample on `storageExNet` (`n = 1`) refuting unguarded second-stage objective
domination and unguarded merged decomposition optimality under `StorageAssumption` alone:
`x = storageExHighTempFull` is full feasible with `fullObjective = 34 / 27000`, `x'` is globally
optimal for `(D')`, yet **every** `z` satisfying `IsDecomp2LiteralFeasible H x' z` (hence also
every `IsDecomp2BoundedFeasible H x' z`) has `3 / 1000 ≤ decomp2Objective storageExNet P z`
(`= fullObjective storageExNet P (mergeSolution H x' z)`), strictly worse than `34 / 27000`. -/
theorem decompOptimal_fails_without_tempLe :
    let P := storageExParams1 (fun _ ↦ 0) 60
    let H := storageExAssumption P (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    P.IsPhysical ∧
    ∃ x x' : StorageState (Fin 4) (Fin 5) 1,
      IsFullFeasible storageExNet P x ∧ HasPositiveConnectorFlow H x ∧
      IsDecomp1Feasible storageExNet P x' ∧ HasPositiveConnectorFlow H x' ∧
      (∀ y, IsDecomp1Feasible storageExNet P y → HasPositiveConnectorFlow H y →
        decomp1Objective storageExNet P x' ≤ decomp1Objective storageExNet P y) ∧
      (∀ z, IsDecomp2LiteralFeasible H x' z →
        fullObjective storageExNet P x < decomp2Objective storageExNet P z) ∧
      (∀ z, IsDecomp2BoundedFeasible H x' z →
        fullObjective storageExNet P x < fullObjective storageExNet P (mergeSolution H x' z)) := by
  intro P H
  let x' : StorageState (Fin 4) (Fin 5) 1 :=
    { flow := fun a _ ↦ if a = 4 then 0 else 1
      pressure := fun v _ ↦ match v with | 0 => 10 | 1 => 11 | 2 => 13 | 3 => 12
      nodeTemp := fun v _ ↦ match v with | 0 | 1 => 40 | 2 | 3 => 60
      startTemp := fun a _ ↦ match a with | 0 | 1 => 60 | 2 | 3 | 4 => 40
      endTemp := fun a _ ↦ match a with | 0 | 3 => 60 | 1 | 2 | 4 => 40
      bPos := fun _ _ ↦ 1, bNeg := fun _ _ ↦ 0
      heatPower := fun a _ ↦ if a = 3 then -80 else 0, storagePower := fun _ _ ↦ 0
      pumpPower := fun a _ ↦ if a = 3 then 3 / 1000 else 0 }
  have hstep' : IsStepFeasible storageExNet P x' 0 := by
    refine stepFeasible_storageEx ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (fun v ↦ by fin_cases v <;> norm_num [P, storageExParams1, x'])
      (fun a ↦ by fin_cases a <;> norm_num [P, storageExParams1, x']) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [P, storageExParams1, x']
  have hx' : IsDecomp1Feasible storageExNet P x' :=
    decomp1Feasible_storageEx (fun t ↦ by fin_cases t; exact hstep')
      (by norm_num [P, storageExParams1]) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hpos' : HasPositiveConnectorFlow H x' :=
    hasPositiveConnectorFlow_storageEx P (fun _ _ ↦ rfl) (fun _ ↦ rfl)
      (fun _ ↦ ⟨by norm_num [x'], rfl, rfl⟩) (fun _ ↦ ⟨by norm_num [x'], rfl, rfl⟩)
  have hopt1 : ∀ y, IsDecomp1Feasible storageExNet P y → HasPositiveConnectorFlow H y →
      decomp1Objective storageExNet P x' ≤ decomp1Objective storageExNet P y := by
    intro y hy hypos
    rw [decomp1Objective_def, decomp1Objective_def, Fin.sum_univ_one, Fin.sum_univ_one,
      decomp1StepObjective_def, decomp1StepObjective_def]
    have hH : storageExNet.heatingArcs = {3} := by
      ext a; rw [storageExNet.mem_heatingArcs]; fin_cases a <;> decide
    rw [hH, Finset.sum_singleton, Finset.sum_singleton]
    obtain ⟨hQ_eq, hdem_le, hpP_ge⟩ := decomp1_step_lb_storageEx hy hypos 0 rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (by norm_num [P, storageExParams1])
    rw [hQ_eq]
    norm_num [P, storageExParams1, x'] at hdem_le hpP_ge ⊢
    nlinarith [hdem_le, hpP_ge, sq_nonneg (y.flow 3 0 - 1)]
  have hdom : ∀ z, IsDecomp2LiteralFeasible H x' z →
      fullObjective storageExNet P storageExHighTempFull < decomp2Objective storageExNet P z := by
    intro z hz
    have hS : storageExNet.storageArcs = {4} := by
      ext a; rw [storageExNet.mem_storageArcs]; fin_cases a <;> decide
    have hx_obj : fullObjective storageExNet P storageExHighTempFull = 34 / 27000 := by
      rw [H.fullObjective_eq_sum_storage, Fin.sum_univ_one, hS, Finset.sum_singleton]
      rw [show H.hArc 4 = 3 from storageExAssumption_hArc P _ _ 4]
      norm_num [P, storageExParams1, storageExHighTempFull]
    have hz_obj : decomp2Objective storageExNet P z =
        3 / 1000 + 80 + z.storagePower 4 0 := by
      rw [decomp2Objective_eq_fullObjective, H.fullObjective_eq_sum_storage, Fin.sum_univ_one,
        hS, Finset.sum_singleton]
      have hcb := hz.costBalance 4 0 rfl
      rw [show H.hArc 4 = 3 from storageExAssumption_hArc P _ _ 4] at hcb ⊢
      norm_num [P, storageExParams1, x'] at hcb ⊢
      linarith [hcb]
    have hcap := hz.storageCapLower 4 0 rfl
    have hcap' : -80 ≤ z.storagePower 4 0 := by
      rw [cumStoragePower_def, show (Finset.univ.filter fun l : Fin 1 ↦ l ≤ 0) = {0} by decide,
        Finset.sum_singleton] at hcap
      norm_num [P, storageExParams1] at hcap
      linarith [hcap]
    rw [hx_obj, hz_obj]
    linarith [hcap']
  refine ⟨storageExParams1_isPhysical (fun _ ↦ 0) 60, storageExHighTempFull, x',
    storageExHighTempFull_feasible.1, storageExHighTempFull_feasible.2, hx', hpos', hopt1,
    hdom, fun z hz ↦ ?_⟩
  rw [fullObjective_mergeSolution H x' z]
  exact hdom z hz.literal

end StorageBenchmarks

end Papers.arxiv_2608_18046.DistrictHeating.Storage
