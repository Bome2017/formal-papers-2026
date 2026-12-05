module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henry Robbins, Connor Lawless, Madeleine
   Udell, Ellen Vitercik, "FLARE: Verifying MILP Reformulations with LLM-Based Theorem Proving",
   arXiv:2608.25220 (v1), https://arxiv.org/abs/2608.25220. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_25220.Reformulations
import Mathlib.Analysis.Real.Cardinality

/-!
# Invalid MILP Reformulation Pairs: Air Traffic Management and UNHDR

This module formalizes the Air Traffic Management (ATM) and UN Humanitarian Disaster Response Hub
(UNHDR) mixed-integer linear programming formulation pairs under standard Lean axioms, and proves
via the attained-objective cardinality obstruction that neither pair admits an algebraic
`MILPReformulation` or polynomial-time `ReformulationConstruction` in either direction under the
identity parameter mapping.

## Main declarations

- `Papers.«arxiv-2608.25220».ATMInstance`,
  `Papers.«arxiv-2608.25220».atmInefficientFormulation`,
  `Papers.«arxiv-2608.25220».atmEfficientFormulation`,
  `Papers.«arxiv-2608.25220».atmSingleInstance`,
  `Papers.«arxiv-2608.25220».not_exists_milpReformulation_atm_ineff_eff`,
  `Papers.«arxiv-2608.25220».not_exists_milpReformulation_atm_eff_ineff`,
  `Papers.«arxiv-2608.25220».atm_not_constructive_either_direction`,
  `Papers.«arxiv-2608.25220».atm_not_reformulationConstruction_either_direction`: ATM formulations
  and bidirectional non-reformulation proofs.
- `Papers.«arxiv-2608.25220».UNHDRInstance`,
  `Papers.«arxiv-2608.25220».unhdrInefficientFormulation`,
  `Papers.«arxiv-2608.25220».unhdrEfficientFormulation`,
  `Papers.«arxiv-2608.25220».unhdrCounterexample`,
  `Papers.«arxiv-2608.25220».not_exists_milpReformulation_unhdr_ineff_eff`,
  `Papers.«arxiv-2608.25220».not_exists_milpReformulation_unhdr_eff_ineff`,
  `Papers.«arxiv-2608.25220».unhdr_not_constructive_either_direction`,
  `Papers.«arxiv-2608.25220».unhdr_not_reformulationConstruction_either_direction`: UNHDR
  formulations and bidirectional non-reformulation proofs via singleton-versus-continuum attained
  value sets.

## Source correspondence

- `appendix/6_invalid_reformulations.tex` (Section F.2): overview of ATM and UNHDR formulation
  discrepancies.
- `formulations/atm.tex` (`\label{eq:atm-inefficient}`, `\label{eq:atm-efficient}`),
  `definitions/formulation.tex` (Footnote 1): `ATMInstance`, `atmInefficientReward`,
  `atmInefficientFormulation`, `atmEfficientReward`, `atmEfficientFormulation`.
- `proofs/atm_not_constructive.tex` (`\label{prop:atm-not-constructive}`): `atmSingleInstance`,
  `attainedValues_atmEfficient_single`, `attainedValues_atmInefficient_single`,
  `not_exists_milpReformulation_atm_ineff_eff`, `not_exists_milpReformulation_atm_eff_ineff`,
  `atm_not_constructive_either_direction`, `atm_not_reformulationConstruction_either_direction`.
- `formulations/unhdr.tex` (`\label{eq:unhdr-inefficient}`, `\label{eq:unhdr-efficient}`):
  `UNHDRInstance`, `unhdrInefficientFormulation`, `unhdrEfficientFormulation`.
- `proofs/unhdr_not_constructive.tex` (`\label{prop:unhdr-not-constructive}`):
  `unhdrCounterexample`, `attainedValues_unhdrInefficient_counterexample`,
  `Icc_subset_attainedValues_unhdrEfficient_counterexample`,
  `not_countable_attainedValues_unhdrEfficient_counterexample`,
  `not_exists_milpReformulation_unhdr_ineff_eff`,
  `not_exists_milpReformulation_unhdr_eff_ineff`,
  `unhdr_not_constructive_either_direction`,
  `unhdr_not_reformulationConstruction_either_direction`.
-/

@[expose] public section

namespace Papers.arxiv_2608_25220

/-! ### Air Traffic Management (ATM) formulations -/

/-- Parameter instance for the Air Traffic Management (ATM) scheduling problem: `numPlanes`
aircraft, `numLocs` locations, discrete time horizon `horizon`, location-time capacities `cap`,
inter-location travel times `travelTime`, and location-time rewards `reward`. -/
structure ATMInstance where
  /-- Number of planes `|P|`. -/
  numPlanes : ℕ
  /-- Number of locations `|A|`. -/
  numLocs : ℕ
  /-- Number of discrete time periods `|T|`. -/
  horizon : ℕ
  /-- Capacity `cap_{a, t}` of location `a` at time `t`. -/
  cap : Fin numLocs → Fin horizon → ℝ
  /-- Travel time `τ_{a, a'}` from location `a` to location `a'`. -/
  travelTime : Fin numLocs → Fin numLocs → ℕ
  /-- Reward `r_{a, t}` accrued at location `a` at time `t`. -/
  reward : Fin numLocs → Fin horizon → ℝ

/-- Total occupancy reward `∑_{p, a, t} r_{a, t} y_{p, a, t}` of an assignment `(y, x)` in the
state-tracking ATM formulation. -/
def atmInefficientReward (p : ATMInstance)
    (v : (Fin p.numPlanes → Fin p.numLocs → Fin p.horizon → ℝ) ×
      (Fin p.numPlanes → Fin p.numLocs → Fin p.numLocs → Fin p.horizon → ℝ)) : ℝ :=
  ∑ plane : Fin p.numPlanes, ∑ a : Fin p.numLocs, ∑ t : Fin p.horizon,
    p.reward a t * v.1 plane a t

/-- State-tracking (inefficient) MILP formulation of ATM with binary occupancy variables `y` and
binary departure variables `x`, minimizing negated occupancy reward `-atmInefficientReward`. -/
def atmInefficientFormulation : MILPFormulation.{0, 0} where
  ParamSpace := ATMInstance
  VarSpace := fun p ↦
    (Fin p.numPlanes → Fin p.numLocs → Fin p.horizon → ℝ) ×
      (Fin p.numPlanes → Fin p.numLocs → Fin p.numLocs → Fin p.horizon → ℝ)
  feasible := fun p ⟨y, x⟩ ↦
    (∀ (plane : Fin p.numPlanes) (t : Fin p.horizon), ∑ a : Fin p.numLocs, y plane a t = 1) ∧
    (∀ (a : Fin p.numLocs) (t : Fin p.horizon),
      ∑ plane : Fin p.numPlanes, y plane a t ≤ p.cap a t) ∧
    (∀ (plane : Fin p.numPlanes) (a : Fin p.numLocs) (t : Fin p.horizon) (_ht : 0 < t.val),
      y plane a t =
        y plane a ⟨t.val - 1, by omega⟩ +
          (∑ a' : Fin p.numLocs,
            ∑ t' ∈ Finset.univ.filter
              (fun t' : Fin p.horizon ↦ t'.val + p.travelTime a' a = t.val),
              x plane a' a t') -
          ∑ a' : Fin p.numLocs, x plane a a' t) ∧
    (∀ (plane : Fin p.numPlanes) (a : Fin p.numLocs) (t : Fin p.horizon),
      y plane a t = 0 ∨ y plane a t = 1) ∧
    (∀ (plane : Fin p.numPlanes) (a a' : Fin p.numLocs) (t : Fin p.horizon),
      x plane a a' t = 0 ∨ x plane a a' t = 1)
  obj := fun p v ↦ -atmInefficientReward p v

/-- Total arrival reward `∑_{p, a, t} r_{a, t} (∑_{a', t' + τ_{a', a} = t} x_{p, a', a, t'})` in
the event-based ATM formulation. -/
def atmEfficientReward (p : ATMInstance)
    (x : Fin p.numPlanes → Fin p.numLocs → Fin p.numLocs → Fin p.horizon → ℝ) : ℝ :=
  ∑ plane : Fin p.numPlanes, ∑ a : Fin p.numLocs, ∑ t : Fin p.horizon,
    p.reward a t *
      ∑ a' : Fin p.numLocs,
        ∑ t' ∈ Finset.univ.filter (fun t' : Fin p.horizon ↦ t'.val + p.travelTime a' a = t.val),
          x plane a' a t'

/-- Event-based (efficient) MILP formulation of ATM using only binary departure variables `x`,
minimizing the negated arrival reward `-atmEfficientReward`. -/
def atmEfficientFormulation : MILPFormulation.{0, 0} where
  ParamSpace := ATMInstance
  VarSpace := fun p ↦ Fin p.numPlanes → Fin p.numLocs → Fin p.numLocs → Fin p.horizon → ℝ
  feasible := fun p x ↦
    (∀ plane : Fin p.numPlanes,
      (1 : ℝ) ≤ ∑ a : Fin p.numLocs, ∑ a' : Fin p.numLocs, ∑ t : Fin p.horizon, x plane a a' t) ∧
    (∀ (a : Fin p.numLocs) (t : Fin p.horizon),
      ∑ plane : Fin p.numPlanes, ∑ a' : Fin p.numLocs, x plane a a' t ≤ p.cap a t) ∧
    (∀ (plane : Fin p.numPlanes) (a a' : Fin p.numLocs) (t : Fin p.horizon),
      x plane a a' t = 0 ∨ x plane a a' t = 1)
  obj := fun p x ↦ -atmEfficientReward p x

/-! ### UN Humanitarian Disaster Response Hub (UNHDR) formulations -/

/-- Parameter instance for the UN Humanitarian Disaster Response Hub (UNHDR) selection problem. -/
structure UNHDRInstance where
  /-- Number of candidate hubs `|H|`. -/
  numHubs : ℕ
  /-- Subset `H^f ⊆ H` of fixed hubs that must be opened. -/
  fixedHubs : Finset (Fin numHubs)
  /-- Number of disaster regions `|C|`. -/
  numRegions : ℕ
  /-- Number of affected individuals `a_c` in each region `c`. -/
  affected : Fin numRegions → ℝ
  /-- Per-person transportation cost `C_{h, c}` from hub `h` to region `c`. -/
  cost : Fin numHubs → Fin numRegions → ℝ
  /-- Travel time `t_{h, c}` from hub `h` to region `c`. -/
  travelTime : Fin numHubs → Fin numRegions → ℝ
  /-- Maximum allowed weighted response travel time `T` per region. -/
  maxTime : ℝ
  /-- Maximum number of hubs `n` that may be opened. -/
  maxHubs : ℕ
  /-- Big-M constant `M` linking demand fractions to hub-region assignment indicators. -/
  bigM : ℝ

/-- Single-hub-assignment (inefficient) MILP formulation of UNHDR with demand fractions `x`,
binary hub-region assignment indicators `z`, and binary hub-opening indicators `y`. -/
def unhdrInefficientFormulation : MILPFormulation.{0, 0} where
  ParamSpace := UNHDRInstance
  VarSpace := fun p ↦
    (Fin p.numHubs → Fin p.numRegions → ℝ) ×
      (Fin p.numHubs → Fin p.numRegions → ℝ) ×
      (Fin p.numHubs → ℝ)
  feasible := fun p ⟨x, z, y⟩ ↦
    (∀ (h : Fin p.numHubs) (c : Fin p.numRegions), x h c ≤ p.bigM * z h c) ∧
    (∀ c : Fin p.numRegions, ∑ h : Fin p.numHubs, z h c = 1) ∧
    (∀ h : Fin p.numHubs, ∑ c : Fin p.numRegions, z h c ≤ (p.numRegions : ℝ) * y h) ∧
    (∀ c : Fin p.numRegions, ∑ h : Fin p.numHubs, x h c = 1) ∧
    (∑ h : Fin p.numHubs, y h ≤ (p.maxHubs : ℝ)) ∧
    (∀ h ∈ p.fixedHubs, y h = 1) ∧
    (∀ c : Fin p.numRegions, ∑ h : Fin p.numHubs, p.travelTime h c * x h c ≤ p.maxTime) ∧
    (∀ (h : Fin p.numHubs) (c : Fin p.numRegions), 0 ≤ x h c) ∧
    (∀ (h : Fin p.numHubs) (c : Fin p.numRegions), z h c = 0 ∨ z h c = 1) ∧
    (∀ h : Fin p.numHubs, y h = 0 ∨ y h = 1)
  obj := fun p ⟨x, _, _⟩ ↦
    ∑ h : Fin p.numHubs, ∑ c : Fin p.numRegions, p.affected c * p.cost h c * x h c

/-- Split-supply (efficient) MILP formulation of UNHDR dropping the assignment indicators `z`. -/
def unhdrEfficientFormulation : MILPFormulation.{0, 0} where
  ParamSpace := UNHDRInstance
  VarSpace := fun p ↦ (Fin p.numHubs → Fin p.numRegions → ℝ) × (Fin p.numHubs → ℝ)
  feasible := fun p ⟨x, y⟩ ↦
    (∀ h : Fin p.numHubs, ∑ c : Fin p.numRegions, x h c ≤ (p.numRegions : ℝ) * y h) ∧
    (∀ c : Fin p.numRegions, ∑ h : Fin p.numHubs, x h c = 1) ∧
    (∑ h : Fin p.numHubs, y h ≤ (p.maxHubs : ℝ)) ∧
    (∀ h ∈ p.fixedHubs, y h = 1) ∧
    (∀ c : Fin p.numRegions, ∑ h : Fin p.numHubs, p.travelTime h c * x h c ≤ p.maxTime) ∧
    (∀ (h : Fin p.numHubs) (c : Fin p.numRegions), 0 ≤ x h c) ∧
    (∀ h : Fin p.numHubs, y h = 0 ∨ y h = 1)
  obj := fun p ⟨x, _⟩ ↦
    ∑ h : Fin p.numHubs, ∑ c : Fin p.numRegions, p.affected c * p.cost h c * x h c

end Papers.arxiv_2608_25220

end

public section

namespace Papers.arxiv_2608_25220

/-! ### Private cardinality and reformulation obstruction helpers -/

private lemma not_exists_milpReformulation_of_card_ne
    {F G : MILPFormulation.{0, 0}} (p : F.ParamSpace) (p' : G.ParamSpace)
    (hne : Cardinal.mk (F.attainedValues p) ≠ Cardinal.mk (G.attainedValues p')) :
    ¬ ∃ R : MILPReformulation F G, R.paramMap p = p' := by
  rintro ⟨R, hp⟩
  have hcard := R.cardinal_attainedValues_eq p
  rw [hp] at hcard
  exact hne hcard

private lemma not_exists_reformulationConstruction_of_card_ne
    {F G : MILPFormulation.{0, 0}} (eF : FormulationEncoding F) (eG : FormulationEncoding G)
    (p : F.ParamSpace) (p' : G.ParamSpace)
    (hne : Cardinal.mk (F.attainedValues p) ≠ Cardinal.mk (G.attainedValues p')) :
    ¬ ∃ Φ : ReformulationConstruction eF eG, Φ.paramMap p = p' ∧ Φ.HoldsAt p := by
  rintro ⟨Φ, hp, hAt⟩
  have hcard := hAt.cardinal_attainedValues_eq
  rw [hp] at hcard
  exact hne hcard

private lemma cardinal_singleton_ne_pair {a b c : ℝ} (hbc : b ≠ c) :
    Cardinal.mk ({a} : Set ℝ) ≠ Cardinal.mk ({b, c} : Set ℝ) := by
  intro hEq
  obtain ⟨e⟩ := Cardinal.eq.mp hEq.symm
  have hb : (⟨b, Set.mem_insert b {c}⟩ : ({b, c} : Set ℝ)) =
      ⟨c, Set.mem_insert_of_mem b (Set.mem_singleton c)⟩ :=
    e.injective (Subsingleton.elim _ _)
  exact hbc (congrArg Subtype.val hb)

private lemma not_countable_of_Icc_subset {S : Set ℝ} {l u : ℝ} (hlu : l < u)
    (hsub : Set.Icc l u ⊆ S) : ¬ S.Countable := by
  intro hcnt
  have hIcc : (Set.Icc l u).Countable := hcnt.mono hsub
  rw [Cardinal.Real.Icc_countable_iff] at hIcc
  linarith

private lemma cardinal_singleton_ne_of_not_countable {a : ℝ} {S : Set ℝ}
    (hunc : ¬ S.Countable) :
    Cardinal.mk ({a} : Set ℝ) ≠ Cardinal.mk S := by
  intro hEq
  obtain ⟨e⟩ := Cardinal.eq.mp hEq
  have hcnt : Countable S := Countable.of_equiv ({a} : Set ℝ) e
  exact hunc (Set.countable_coe_iff.mp hcnt)

/-! ### ATM non-reformulation theorems -/

/-- Single-plane, single-location, two-period ATM instance (`|P| = 1`, `|A| = 1`, `|T| = 2`,
`τ = 1`, `cap = 1`, `r = 1`) separating occupancy-based and arrival-based rewards. -/
abbrev atmSingleInstance : ATMInstance where
  numPlanes := 1
  numLocs := 1
  horizon := 2
  cap := fun _ _ ↦ 1
  travelTime := fun _ _ ↦ 1
  reward := fun _ _ ↦ 1

/-- Definitional unfolding of `atmSingleInstance`. -/
lemma atmSingleInstance_def :
    atmSingleInstance =
      { numPlanes := 1, numLocs := 1, horizon := 2,
        cap := fun _ _ ↦ 1, travelTime := fun _ _ ↦ 1, reward := fun _ _ ↦ 1 } := by
  rfl

/-- On `atmSingleInstance`, the event-based ATM formulation attains objective values `{-1, 0}`
(corresponding to total arrival rewards `{1, 0}`). -/
theorem attainedValues_atmEfficient_single :
    atmEfficientFormulation.attainedValues atmSingleInstance = {-1, 0} := by
  ext v
  refine (MILPFormulation.mem_attainedValues_iff
    (F := atmEfficientFormulation) (p := atmSingleInstance)).trans ⟨?_, ?_⟩
  · rintro ⟨x, ⟨_, _, hbin⟩, rfl⟩
    have hobj : atmEfficientFormulation.obj atmSingleInstance x = -x 0 0 0 0 := by
      simp only [atmEfficientFormulation, atmEfficientReward, atmSingleInstance,
        Finset.sum_filter, Fin.sum_univ_one, Fin.sum_univ_two, Fin.isValue, Fin.val_zero,
        Fin.val_one]
      norm_num
    rw [hobj]
    rcases hbin 0 0 0 0 with h0 | h1
    · right; simp [h0]
    · left; simp [h1]
  · intro hv
    rcases hv with rfl | rfl
    · refine ⟨fun _ _ _ t ↦ if t = 0 then 1 else 0, ⟨?_, ?_, ?_⟩, ?_⟩
      · intro plane; fin_cases plane; simp [atmSingleInstance]
      · intro a t; fin_cases a; fin_cases t <;> simp [atmSingleInstance]
      · intro plane a a' t; fin_cases plane; fin_cases a; fin_cases a'; fin_cases t <;> simp
      · simp only [atmEfficientFormulation, atmEfficientReward, atmSingleInstance,
          Finset.sum_filter, Fin.sum_univ_one, Fin.sum_univ_two, Fin.isValue, Fin.val_zero,
          Fin.val_one]
        norm_num
    · refine ⟨fun _ _ _ t ↦ if t = 0 then 0 else 1, ⟨?_, ?_, ?_⟩, ?_⟩
      · intro plane; fin_cases plane; simp [atmSingleInstance, Fin.sum_univ_two]
      · intro a t; fin_cases a; fin_cases t <;> simp [atmSingleInstance]
      · intro plane a a' t; fin_cases plane; fin_cases a; fin_cases a'; fin_cases t <;> simp
      · simp only [atmEfficientFormulation, atmEfficientReward, atmSingleInstance,
          Finset.sum_filter, Fin.sum_univ_one, Fin.sum_univ_two, Fin.isValue, Fin.val_zero,
          Fin.val_one]
        norm_num

/-- On `atmSingleInstance`, the state-tracking ATM formulation attains the singleton objective set
`{-2}` (corresponding to total occupancy reward `{2}`). -/
theorem attainedValues_atmInefficient_single :
    atmInefficientFormulation.attainedValues atmSingleInstance = {-2} := by
  ext v
  refine (MILPFormulation.mem_attainedValues_iff
    (F := atmInefficientFormulation) (p := atmSingleInstance)).trans ⟨?_, ?_⟩
  · rintro ⟨⟨y, x⟩, ⟨hocc, _, _, _, _⟩, rfl⟩
    have hy0 : y 0 0 0 = 1 := by simpa [atmSingleInstance] using hocc 0 0
    have hy1 : y 0 0 1 = 1 := by simpa [atmSingleInstance] using hocc 0 1
    simp only [Set.mem_singleton_iff, atmInefficientFormulation, atmInefficientReward,
      atmSingleInstance, Fin.sum_univ_one, Fin.sum_univ_two, Fin.isValue, hy0, hy1]
    norm_num
  · intro hv
    rw [Set.mem_singleton_iff] at hv
    subst hv
    refine ⟨(fun _ _ _ ↦ 1, fun _ _ _ _ ↦ 0), ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro plane t; fin_cases plane; fin_cases t <;> simp [atmSingleInstance]
    · intro a t; fin_cases a; fin_cases t <;> simp [atmSingleInstance]
    · intro plane a t ht
      fin_cases plane; fin_cases a; fin_cases t
      · simp at ht
      · simp [atmSingleInstance]
    · intro _ _ _; right; rfl
    · intro _ _ _ _; left; rfl
    · simp only [atmInefficientFormulation, atmInefficientReward, atmSingleInstance,
        Fin.sum_univ_one, Fin.sum_univ_two]
      norm_num

private lemma cardinal_attainedValues_atm_ne :
    Cardinal.mk (atmInefficientFormulation.attainedValues atmSingleInstance) ≠
      Cardinal.mk (atmEfficientFormulation.attainedValues atmSingleInstance) := by
  rw [attainedValues_atmInefficient_single, attainedValues_atmEfficient_single]
  exact cardinal_singleton_ne_pair (by norm_num)

/-- No algebraic `MILPReformulation` exists from `atmInefficientFormulation` to
`atmEfficientFormulation` under the identity parameter mapping. -/
theorem not_exists_milpReformulation_atm_ineff_eff :
    ¬ ∃ R : MILPReformulation atmInefficientFormulation atmEfficientFormulation,
      R.paramMap = id := by
  rintro ⟨R, hId⟩
  exact not_exists_milpReformulation_of_card_ne atmSingleInstance atmSingleInstance
    cardinal_attainedValues_atm_ne ⟨R, congrFun hId atmSingleInstance⟩

/-- No algebraic `MILPReformulation` exists from `atmEfficientFormulation` to
`atmInefficientFormulation` under the identity parameter mapping. -/
theorem not_exists_milpReformulation_atm_eff_ineff :
    ¬ ∃ R : MILPReformulation atmEfficientFormulation atmInefficientFormulation,
      R.paramMap = id := by
  rintro ⟨R, hId⟩
  exact not_exists_milpReformulation_of_card_ne atmSingleInstance atmSingleInstance
    cardinal_attainedValues_atm_ne.symm ⟨R, congrFun hId atmSingleInstance⟩

/-- Neither ATM formulation is an algebraic `MILPReformulation` of the other under the identity
parameter mapping. -/
theorem atm_not_constructive_either_direction :
    (¬ ∃ R : MILPReformulation atmInefficientFormulation atmEfficientFormulation,
      R.paramMap = id) ∧
    (¬ ∃ R : MILPReformulation atmEfficientFormulation atmInefficientFormulation,
      R.paramMap = id) :=
  ⟨not_exists_milpReformulation_atm_ineff_eff, not_exists_milpReformulation_atm_eff_ineff⟩

/-- For any encodings of the two ATM formulations, no polynomial-time `ReformulationConstruction`
with `paramMap = id` holds across all instances in either direction. -/
theorem atm_not_reformulationConstruction_either_direction
    (eIneff : FormulationEncoding atmInefficientFormulation)
    (eEff : FormulationEncoding atmEfficientFormulation) :
    (¬ ∃ Φ : ReformulationConstruction eIneff eEff,
      Φ.paramMap = id ∧ ∀ p, Φ.HoldsAt p) ∧
    (¬ ∃ Φ : ReformulationConstruction eEff eIneff,
      Φ.paramMap = id ∧ ∀ p, Φ.HoldsAt p) :=
  ⟨fun ⟨Φ, hId, hall⟩ ↦
      not_exists_reformulationConstruction_of_card_ne eIneff eEff atmSingleInstance
        atmSingleInstance cardinal_attainedValues_atm_ne
        ⟨Φ, congrFun hId atmSingleInstance, hall atmSingleInstance⟩,
    fun ⟨Φ, hId, hall⟩ ↦
      not_exists_reformulationConstruction_of_card_ne eEff eIneff atmSingleInstance
        atmSingleInstance cardinal_attainedValues_atm_ne.symm
        ⟨Φ, congrFun hId atmSingleInstance, hall atmSingleInstance⟩⟩

/-! ### UNHDR non-reformulation theorems -/

/-- Two-hub, one-region UNHDR instance parameterized by `M : ℝ` (`|H| = 2`, `H^f = ∅`, `|C| = 1`,
`a_0 = 1`, `n = 2`, costs `0` and `1`, travel times `2` and `0`, response limit `T = 1`). -/
abbrev unhdrCounterexample (M : ℝ) : UNHDRInstance where
  numHubs := 2
  fixedHubs := ∅
  numRegions := 1
  affected := fun _ ↦ 1
  cost := fun h _ ↦ if h.val = 0 then 0 else 1
  travelTime := fun h _ ↦ if h.val = 0 then 2 else 0
  maxTime := 1
  maxHubs := 2
  bigM := M

/-- Definitional unfolding of `unhdrCounterexample`. -/
lemma unhdrCounterexample_apply (M : ℝ) :
    unhdrCounterexample M =
      { numHubs := 2, fixedHubs := ∅, numRegions := 1, affected := fun _ ↦ 1,
        cost := fun h _ ↦ if h.val = 0 then 0 else 1,
        travelTime := fun h _ ↦ if h.val = 0 then 2 else 0,
        maxTime := 1, maxHubs := 2, bigM := M } := by
  rfl

/-- For every `M ≥ 1`, `unhdrInefficientFormulation` attains the singleton objective set `{1}` on
`unhdrCounterexample M`. -/
theorem attainedValues_unhdrInefficient_counterexample {M : ℝ} (hM : 1 ≤ M) :
    unhdrInefficientFormulation.attainedValues (unhdrCounterexample M) = {1} := by
  ext v
  refine (MILPFormulation.mem_attainedValues_iff
    (F := unhdrInefficientFormulation) (p := unhdrCounterexample M)).trans ⟨?_, ?_⟩
  · rintro ⟨⟨x, z, y⟩, ⟨hbigM, hzsum, _, hxsum, _, _, htime, hxnn, hzbin, _⟩, rfl⟩
    have hz01 : z 0 0 + z 1 0 = 1 := by
      simpa [unhdrCounterexample, Fin.sum_univ_two] using hzsum 0
    have hx01 : x 0 0 + x 1 0 = 1 := by
      simpa [unhdrCounterexample, Fin.sum_univ_two] using hxsum 0
    have ht : 2 * x 0 0 ≤ 1 := by
      have ht0 := htime 0
      simp only [unhdrCounterexample, Fin.sum_univ_two, Fin.isValue, Fin.val_zero, ↓reduceIte,
        Fin.val_one, one_ne_zero, zero_mul, add_zero] at ht0
      exact ht0
    rcases hzbin 0 0 with hz0 | hz0
    · have hx0_le : x 0 0 ≤ 0 := by
        have hb := hbigM 0 0
        simp only [hz0, mul_zero] at hb
        exact hb
      have hx0 : x 0 0 = 0 := le_antisymm hx0_le (hxnn 0 0)
      have hx1 : x 1 0 = 1 := by linarith
      simp only [Set.mem_singleton_iff, unhdrInefficientFormulation, unhdrCounterexample,
        Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue, Fin.val_zero, ↓reduceIte, Fin.val_one,
        one_ne_zero, hx0, hx1]
      norm_num
    · have hz1 : z 1 0 = 0 := by linarith
      have hx1_le : x 1 0 ≤ 0 := by
        have hb := hbigM 1 0
        simp only [hz1, mul_zero] at hb
        exact hb
      have hx1 : x 1 0 = 0 := le_antisymm hx1_le (hxnn 1 0)
      linarith
  · intro hv
    rw [Set.mem_singleton_iff] at hv
    subst hv
    refine ⟨(fun h _ ↦ if h.val = 0 then 0 else 1,
        fun h _ ↦ if h.val = 0 then 0 else 1,
        fun _ ↦ 1),
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro h c; fin_cases h <;> fin_cases c <;> simp; linarith
    · intro c; fin_cases c; simp [unhdrCounterexample, Fin.sum_univ_two]
    · intro h; fin_cases h <;> simp [unhdrCounterexample]
    · intro c; fin_cases c; simp [unhdrCounterexample, Fin.sum_univ_two]
    · simp [unhdrCounterexample]
    · intro h hh; simp [unhdrCounterexample] at hh
    · intro c; fin_cases c; simp [unhdrCounterexample, Fin.sum_univ_two]
    · intro h c; fin_cases h <;> fin_cases c <;> simp
    · intro h c; fin_cases h <;> fin_cases c <;> simp
    · intro _; right; rfl
    · simp [unhdrInefficientFormulation, unhdrCounterexample, Fin.sum_univ_two]

/-- For every `M : ℝ`, the continuum interval `[1 / 2, 1]` is contained in the attained objective
set of `unhdrEfficientFormulation` on `unhdrCounterexample M`. -/
theorem Icc_subset_attainedValues_unhdrEfficient_counterexample (M : ℝ) :
    Set.Icc (1 / 2 : ℝ) 1 ⊆
      unhdrEfficientFormulation.attainedValues (unhdrCounterexample M) := by
  intro v ⟨hv_lo, hv_hi⟩
  refine (MILPFormulation.mem_attainedValues_iff
    (F := unhdrEfficientFormulation) (p := unhdrCounterexample M)).mpr
    ⟨(fun h _ ↦ if h.val = 0 then 1 - v else v, fun _ ↦ 1),
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro h; fin_cases h <;> simp [unhdrCounterexample] <;> linarith
  · intro c; fin_cases c; simp [unhdrCounterexample, Fin.sum_univ_two]
  · simp [unhdrCounterexample]
  · intro h hh; simp [unhdrCounterexample] at hh
  · intro c; fin_cases c; simp [unhdrCounterexample, Fin.sum_univ_two]; linarith
  · intro h c; fin_cases h <;> fin_cases c <;> simp <;> linarith
  · intro _; right; rfl
  · simp [unhdrEfficientFormulation, unhdrCounterexample, Fin.sum_univ_two]

/-- The attained objective set of `unhdrEfficientFormulation` on `unhdrCounterexample M` is
uncountable. -/
theorem not_countable_attainedValues_unhdrEfficient_counterexample (M : ℝ) :
    ¬ (unhdrEfficientFormulation.attainedValues (unhdrCounterexample M)).Countable :=
  not_countable_of_Icc_subset (by norm_num : (1 / 2 : ℝ) < 1)
    (Icc_subset_attainedValues_unhdrEfficient_counterexample M)

private lemma cardinal_attainedValues_unhdr_ne :
    Cardinal.mk (unhdrInefficientFormulation.attainedValues (unhdrCounterexample 1)) ≠
      Cardinal.mk (unhdrEfficientFormulation.attainedValues (unhdrCounterexample 1)) := by
  rw [attainedValues_unhdrInefficient_counterexample le_rfl]
  exact cardinal_singleton_ne_of_not_countable
    (not_countable_attainedValues_unhdrEfficient_counterexample 1)

/-- No algebraic `MILPReformulation` exists from `unhdrInefficientFormulation` to
`unhdrEfficientFormulation` under the identity parameter mapping. -/
theorem not_exists_milpReformulation_unhdr_ineff_eff :
    ¬ ∃ R : MILPReformulation unhdrInefficientFormulation unhdrEfficientFormulation,
      R.paramMap = id := by
  rintro ⟨R, hId⟩
  exact not_exists_milpReformulation_of_card_ne (unhdrCounterexample 1) (unhdrCounterexample 1)
    cardinal_attainedValues_unhdr_ne ⟨R, congrFun hId (unhdrCounterexample 1)⟩

/-- No algebraic `MILPReformulation` exists from `unhdrEfficientFormulation` to
`unhdrInefficientFormulation` under the identity parameter mapping. -/
theorem not_exists_milpReformulation_unhdr_eff_ineff :
    ¬ ∃ R : MILPReformulation unhdrEfficientFormulation unhdrInefficientFormulation,
      R.paramMap = id := by
  rintro ⟨R, hId⟩
  exact not_exists_milpReformulation_of_card_ne (unhdrCounterexample 1) (unhdrCounterexample 1)
    cardinal_attainedValues_unhdr_ne.symm ⟨R, congrFun hId (unhdrCounterexample 1)⟩

/-- Neither UNHDR formulation is an algebraic `MILPReformulation` of the other under the identity
parameter mapping. -/
theorem unhdr_not_constructive_either_direction :
    (¬ ∃ R : MILPReformulation unhdrInefficientFormulation unhdrEfficientFormulation,
      R.paramMap = id) ∧
    (¬ ∃ R : MILPReformulation unhdrEfficientFormulation unhdrInefficientFormulation,
      R.paramMap = id) :=
  ⟨not_exists_milpReformulation_unhdr_ineff_eff, not_exists_milpReformulation_unhdr_eff_ineff⟩

/-- For any encodings of the two UNHDR formulations, no polynomial-time
`ReformulationConstruction` with `paramMap = id` holds across all instances in either direction. -/
theorem unhdr_not_reformulationConstruction_either_direction
    (eIneff : FormulationEncoding unhdrInefficientFormulation)
    (eEff : FormulationEncoding unhdrEfficientFormulation) :
    (¬ ∃ Φ : ReformulationConstruction eIneff eEff,
      Φ.paramMap = id ∧ ∀ p, Φ.HoldsAt p) ∧
    (¬ ∃ Φ : ReformulationConstruction eEff eIneff,
      Φ.paramMap = id ∧ ∀ p, Φ.HoldsAt p) :=
  ⟨fun ⟨Φ, hId, hall⟩ ↦
      not_exists_reformulationConstruction_of_card_ne eIneff eEff (unhdrCounterexample 1)
        (unhdrCounterexample 1) cardinal_attainedValues_unhdr_ne
        ⟨Φ, congrFun hId (unhdrCounterexample 1), hall (unhdrCounterexample 1)⟩,
    fun ⟨Φ, hId, hall⟩ ↦
      not_exists_reformulationConstruction_of_card_ne eEff eIneff (unhdrCounterexample 1)
        (unhdrCounterexample 1) cardinal_attainedValues_unhdr_ne.symm
        ⟨Φ, congrFun hId (unhdrCounterexample 1), hall (unhdrCounterexample 1)⟩⟩

end Papers.arxiv_2608_25220

end
