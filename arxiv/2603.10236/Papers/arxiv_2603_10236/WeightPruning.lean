module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Spallitta, Moshe Y. Vardi,
   "Extending CDCL-based Model Enumeration with Weights", arXiv:2603.10236,
   https://arxiv.org/abs/2603.10236. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_10236.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Weight Propagation, Pruning, and Greedy Weight-Conflict Learning

Formalizes Sections 3.1 and 3.2 of *Extending CDCL-based Model Enumeration with Weights*
(`arXiv:2603.10236`, Giuseppe Spallitta and Moshe Y. Vardi):

## Main definitions

* `Papers.arxiv_2603_10236.WeightState`, `WeightState.init`, `WeightState.assign`,
  `WeightState.unassign`, `WeightState.weightConflict`: incremental weight-state maintenance
  and pruning (Algorithm 1, `algo:weights`, `main.tex:306-342`).
* `Papers.arxiv_2603_10236.WeightStateStep`: valid incremental assign/unassign transitions.
* `Papers.arxiv_2603_10236.HasWeightConflict`: semantic weight conflict (Definition 2,
  `main.tex:457-468`).
* `Papers.arxiv_2603_10236.sortByWeight`, `Papers.arxiv_2603_10236.greedyConflictLoop`,
  `Papers.arxiv_2603_10236.greedyConflictState`, `Papers.arxiv_2603_10236.greedyConflictSet`,
  `Papers.arxiv_2603_10236.weightConflictClause`,
  `Papers.arxiv_2603_10236.analyzeWeightConflictClause`: greedy weight-conflict set extraction
  and blocking clause construction (Algorithms 2 and 3, `algo:analyze-weight-conflict` and
  `algo:greedyweight`, `main.tex:479-523`).

## Main results

* `Papers.arxiv_2603_10236.WeightState.inv_of_reachable`,
  `Papers.arxiv_2603_10236.weight_pruning_sound`: Proposition 1 (`prop:pruning-sound`,
  `main.tex:344-372`), proving that incremental maintenance preserves `w(μ)` and `I_max(μ)` and
  that pruning whenever `w(μ) · I_max(μ) < θ` is sound.
* `Papers.arxiv_2603_10236.hasWeightConflict_iff_optimisticBound_lt`: exact equivalence between
  semantic weight conflicts and the optimistic bound test (`main.tex:464-467`).
* `Papers.arxiv_2603_10236.greedyConflictState_bound_lt`,
  `Papers.arxiv_2603_10236.greedy_weight_conflict_sound`,
  `Papers.arxiv_2603_10236.learn_weightConflictClause_preserves_models`,
  `Papers.arxiv_2603_10236.thresholdWmeSet_cons_weightConflictClause`: Proposition 2
  (`prop:greedy-sound`, `main.tex:525-570`), proving that `GreedyConflictSet` achieves
  `w(S) · I_max(S) < θ` whenever `WeightConflict(μ)` holds and that learning `C_w = ⋁_{ℓ ∈ S} ¬ℓ`
  eliminates no model of weight at least `θ`.
-/

public section

namespace Papers.arxiv_2603_10236

open Cslib.Logic.PL

variable {V : Type*}

/-! ### Algorithm 1: Weight-State Maintenance and Pruning (`algo:weights`, `main.tex:306-342`) -/

/-- Incremental weight state maintained alongside a partial trail (`algo:weights`,
`main.tex:306-342`). The trail is stored newest-first so that assignment pushes onto the head
and backtracking pops from the head. -/
@[ext]
structure WeightState (V : Type*) where
  /-- Current partial assignment trail (newest literal first). -/
  trail : List (Literal V)
  /-- Incrementally maintained partial assignment weight `w(μ)`. -/
  partialW : ℝ
  /-- Incrementally maintained optimistic residual bound `I_max(μ)`. -/
  residualI : ℝ

namespace WeightState

/-- Initial weight state for the empty trail (`main.tex:312-314`). -/
def init (vars : Finset V) (w : Literal V → ℝ) : WeightState V :=
  ⟨[], 1, ∏ v ∈ vars, bestVarWeight w v⟩

/-- Trail of `init` is empty. -/
@[simp]
theorem init_trail (vars : Finset V) (w : Literal V → ℝ) : (init vars w).trail = [] := by
  rfl

/-- Partial weight of `init` is `1`. -/
@[simp]
theorem init_partialW (vars : Finset V) (w : Literal V → ℝ) : (init vars w).partialW = 1 := by
  rfl

/-- Residual bound of `init` is `∏ v ∈ vars, bestVarWeight w v`. -/
@[simp]
theorem init_residualI (vars : Finset V) (w : Literal V → ℝ) :
    (init vars w).residualI = ∏ v ∈ vars, bestVarWeight w v := by
  rfl

/-- Incremental `Assign(μ, ℓ)` update (`main.tex:318-322`). -/
noncomputable def assign (w : Literal V → ℝ) (st : WeightState V) (l : Literal V) :
    WeightState V :=
  ⟨l :: st.trail, st.partialW * w l, st.residualI / bestLitWeight w l⟩

/-- Trail after `assign`. -/
@[simp]
theorem assign_trail (w : Literal V → ℝ) (st : WeightState V) (l : Literal V) :
    (st.assign w l).trail = l :: st.trail := by
  rfl

/-- Partial weight after `assign`. -/
@[simp]
theorem assign_partialW (w : Literal V → ℝ) (st : WeightState V) (l : Literal V) :
    (st.assign w l).partialW = st.partialW * w l := by
  rfl

/-- Residual bound after `assign`. -/
@[simp]
theorem assign_residualI (w : Literal V → ℝ) (st : WeightState V) (l : Literal V) :
    (st.assign w l).residualI = st.residualI / bestLitWeight w l := by
  rfl

/-- Incremental `Unassign(μ, ℓ)` update (`main.tex:326-330`). -/
noncomputable def unassign [DecidableEq V] (w : Literal V → ℝ) (st : WeightState V)
    (l : Literal V) : WeightState V :=
  ⟨st.trail.erase l, st.partialW / w l, st.residualI * bestLitWeight w l⟩

/-- Trail after `unassign`. -/
@[simp]
theorem unassign_trail [DecidableEq V] (w : Literal V → ℝ) (st : WeightState V) (l : Literal V) :
    (st.unassign w l).trail = st.trail.erase l := by
  rfl

/-- Partial weight after `unassign`. -/
@[simp]
theorem unassign_partialW [DecidableEq V] (w : Literal V → ℝ) (st : WeightState V)
    (l : Literal V) :
    (st.unassign w l).partialW = st.partialW / w l := by
  rfl

/-- Residual bound after `unassign`. -/
@[simp]
theorem unassign_residualI [DecidableEq V] (w : Literal V → ℝ) (st : WeightState V)
    (l : Literal V) :
    (st.unassign w l).residualI = st.residualI * bestLitWeight w l := by
  rfl

/-- The pruning predicate `WeightConflict(μ)` from Algorithm 1 (`main.tex:334-339`):
`w(μ) · I_max(μ) < θ`. -/
def weightConflict (st : WeightState V) (θ : ℝ) : Prop :=
  st.partialW * st.residualI < θ

/-- Characterization of `weightConflict`. -/
theorem weightConflict_iff (st : WeightState V) (θ : ℝ) :
    st.weightConflict θ ↔ st.partialW * st.residualI < θ := by
  rfl

/-- Representation invariant of Algorithm 1 (`main.tex:359-363`): the trail is valid over `vars`,
`partialW = w(μ)`, and `residualI = I_max(μ)`. -/
structure Inv [DecidableEq V] (vars : Finset V) (w : Literal V → ℝ) (st : WeightState V) : Prop
  where
  /-- The trail assigns each variable in `vars` at most once. -/
  valid : IsValidTrail vars st.trail
  /-- `partialW` matches the exact product `w(μ)`. -/
  partialW_eq : st.partialW = partialWeight w st.trail
  /-- `residualI` matches the exact optimistic residual bound `I_max(μ)`. -/
  residualI_eq : st.residualI = residualBound vars w st.trail

section InvLemmas

variable [DecidableEq V]

/-- `WeightState.init` satisfies the representation invariant (`main.tex:357`). -/
theorem inv_init (vars : Finset V) (w : Literal V → ℝ) :
    (init vars w).Inv vars w :=
  ⟨isValidTrail_nil vars, by simp, by simp⟩

/-- `WeightState.assign` preserves the representation invariant (`main.tex:357-363`). -/
theorem Inv.assign {vars : Finset V} {w : Literal V → ℝ} (hw : IsPosWeight vars w)
    {st : WeightState V} (hinv : st.Inv vars w) {l : Literal V}
    (hl : l.1 ∈ vars) (hnot : l.1 ∉ trailVars st.trail) :
    (st.assign w l).Inv vars w := by
  refine ⟨isValidTrail_cons_iff.mpr ⟨hl, hnot, hinv.valid⟩, ?_, ?_⟩
  · rw [assign_partialW, assign_trail, partialWeight_cons, hinv.partialW_eq, mul_comm]
  · rw [assign_residualI, assign_trail, residualBound_cons hw hl hnot, hinv.residualI_eq]

/-- `WeightState.unassign` preserves the representation invariant (`main.tex:297-298`). -/
theorem Inv.unassign {vars : Finset V} {w : Literal V → ℝ} (hw : IsPosWeight vars w)
    {st : WeightState V} (hinv : st.Inv vars w) {l : Literal V} (hl : l ∈ st.trail) :
    (st.unassign w l).Inv vars w := by
  have hlv : l.1 ∈ vars := hinv.valid.mem_vars hl
  refine ⟨hinv.valid.erase l, ?_, ?_⟩
  · rw [unassign_partialW, unassign_trail, partialWeight_erase hl (hw.ne_zero_lit hlv),
      hinv.partialW_eq]
  · rw [unassign_residualI, unassign_trail, residualBound_erase hw hinv.valid hl,
      hinv.residualI_eq]

/-- Under `WeightState.Inv`, `st.partialW * st.residualI` equals `optimisticBound`. -/
theorem Inv.bound_eq_optimisticBound {vars : Finset V} {w : Literal V → ℝ} {st : WeightState V}
    (hinv : st.Inv vars w) :
    st.partialW * st.residualI = optimisticBound vars w st.trail := by
  rw [hinv.partialW_eq, hinv.residualI_eq, optimisticBound_eq]

/-- Under `WeightState.Inv`, `st.weightConflict θ` holds iff `optimisticBound < θ`. -/
theorem Inv.weightConflict_iff_optimisticBound_lt {vars : Finset V} {w : Literal V → ℝ}
    {st : WeightState V} (hinv : st.Inv vars w) (θ : ℝ) :
    st.weightConflict θ ↔ optimisticBound vars w st.trail < θ := by
  rw [weightConflict_iff, hinv.bound_eq_optimisticBound]

end InvLemmas

end WeightState

/-- One valid incremental `Assign` or `Unassign` step of Algorithm 1 (`main.tex:318-330`). -/
inductive WeightStateStep [DecidableEq V] (vars : Finset V) (w : Literal V → ℝ) :
    WeightState V → WeightState V → Prop
  /-- Assigning a literal on an unassigned variable of `vars`. -/
  | assign {st : WeightState V} {l : Literal V} (hl : l.1 ∈ vars)
      (hnot : l.1 ∉ trailVars st.trail) :
      WeightStateStep vars w st (st.assign w l)
  /-- Unassigning a literal currently on the trail. -/
  | unassign {st : WeightState V} {l : Literal V} (hl : l ∈ st.trail) :
      WeightStateStep vars w st (st.unassign w l)

/-! ### Definition 2: Weight Conflict (`main.tex:457-468`) -/

/-- **Definition 2 (Weight conflict, `main.tex:457-468`)**: partial trail `μ` induces a weight
conflict with respect to threshold `θ` when every total extension `η ⊇ μ` satisfies
`w(η) < θ`. -/
def HasWeightConflict (vars : Finset V) (w : Literal V → ℝ) (θ : ℝ)
    (μ : List (Literal V)) : Prop :=
  ∀ η : V → Bool, ExtendsTrail η μ → totalWeight vars w η < θ

/-- Characterization of `HasWeightConflict`. -/
theorem hasWeightConflict_iff {vars : Finset V} {w : Literal V → ℝ} {θ : ℝ}
    {μ : List (Literal V)} :
    HasWeightConflict vars w θ μ ↔
      ∀ η : V → Bool, ExtendsTrail η μ → totalWeight vars w η < θ := by
  rfl

/-! ### Algorithms 2 & 3: Sorting, Greedy Loop, and Weight-Conflict Clauses -/

/-- Sort the literals of trail `μ` by ascending literal weight `w(ℓ)` (Algorithm 3 line 4,
`main.tex:512`). -/
noncomputable def sortByWeight (w : Literal V → ℝ) (μ : List (Literal V)) : List (Literal V) := by
  classical
  exact μ.mergeSort fun a b ↦ decide (w a ≤ w b)

/-- `sortByWeight w μ` is a permutation of `μ`. -/
theorem sortByWeight_perm (w : Literal V → ℝ) (μ : List (Literal V)) :
    (sortByWeight w μ).Perm μ := by
  classical
  exact List.mergeSort_perm μ _

/-- `sortByWeight w μ` is sorted by nondecreasing weight `w(ℓ)`. -/
theorem sortByWeight_pairwise (w : Literal V → ℝ) (μ : List (Literal V)) :
    (sortByWeight w μ).Pairwise fun a b ↦ w a ≤ w b := by
  classical
  have h := List.pairwise_mergeSort (le := fun a b ↦ decide (w a ≤ w b))
    (by
      intro a b c hab hbc
      simp only [decide_eq_true_eq] at hab hbc ⊢
      exact le_trans hab hbc)
    (by
      intro a b
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      exact le_total (w a) (w b))
    μ
  exact h.imp fun hab ↦ decide_eq_true_eq.mp hab

/-- The greedy extraction loop of Algorithm 3 (`algo:greedyweight`, `main.tex:513-521`), adding
literals from `L` one by one and returning as soon as `w(S) · I_max(S) < θ`. -/
noncomputable def greedyConflictLoop (w : Literal V → ℝ) (θ : ℝ) (st : WeightState V) :
    List (Literal V) → WeightState V
  | [] => st
  | l :: rest =>
    let st' := st.assign w l
    @ite _ (st'.weightConflict θ) (Classical.propDecidable _) st'
      (greedyConflictLoop w θ st' rest)

/-- Empty-list base case of `greedyConflictLoop`. -/
@[simp]
theorem greedyConflictLoop_nil (w : Literal V → ℝ) (θ : ℝ) (st : WeightState V) :
    greedyConflictLoop w θ st [] = st := by
  rfl

/-- Cons step of `greedyConflictLoop` when the newly assigned state triggers a weight conflict. -/
theorem greedyConflictLoop_cons_of_conflict (w : Literal V → ℝ) (θ : ℝ) (st : WeightState V)
    (l : Literal V) (rest : List (Literal V)) (h : (st.assign w l).weightConflict θ) :
    greedyConflictLoop w θ st (l :: rest) = st.assign w l := by
  simp only [greedyConflictLoop, h, ↓reduceIte]

/-- Cons step of `greedyConflictLoop` when the newly assigned state does not yet trigger a
weight conflict. -/
theorem greedyConflictLoop_cons_of_not_conflict (w : Literal V → ℝ) (θ : ℝ) (st : WeightState V)
    (l : Literal V) (rest : List (Literal V)) (h : ¬(st.assign w l).weightConflict θ) :
    greedyConflictLoop w θ st (l :: rest) = greedyConflictLoop w θ (st.assign w l) rest := by
  simp only [greedyConflictLoop, h, ↓reduceIte]

/-- Full weight state returned by Algorithm 3 (`GreedyConflictSet(μ, θ)`, `main.tex:504-523`). -/
noncomputable def greedyConflictState (vars : Finset V) (w : Literal V → ℝ) (θ : ℝ)
    (μ : List (Literal V)) : WeightState V :=
  greedyConflictLoop w θ (WeightState.init vars w) (sortByWeight w μ)

/-- Loop characterization of `greedyConflictState`. -/
theorem greedyConflictState_eq_loop (vars : Finset V) (w : Literal V → ℝ) (θ : ℝ)
    (μ : List (Literal V)) :
    greedyConflictState vars w θ μ =
      greedyConflictLoop w θ (WeightState.init vars w) (sortByWeight w μ) := by
  rfl

/-- The conflict literal list `S ⊆ μ` returned by Algorithm 3 (`GreedyConflictSet(μ, θ)`,
`main.tex:504-523`). -/
noncomputable def greedyConflictSet (vars : Finset V) (w : Literal V → ℝ) (θ : ℝ)
    (μ : List (Literal V)) : List (Literal V) :=
  (greedyConflictState vars w θ μ).trail

/-- Trail projection characterization of `greedyConflictSet`. -/
theorem greedyConflictSet_eq_trail (vars : Finset V) (w : Literal V → ℝ) (θ : ℝ)
    (μ : List (Literal V)) :
    greedyConflictSet vars w θ μ = (greedyConflictState vars w θ μ).trail := by
  rfl

/-- The weight-conflict clause `C_w = ⋁_{ℓ ∈ S} ¬ℓ` blocking the simultaneous occurrence of all
literals in `S` (Algorithm 2 line 2, `main.tex:475, 485`). -/
def weightConflictClause (S : List (Literal V)) : Clause V :=
  S.map Std.Sat.Literal.negate

/-- `weightConflictClause` on the empty list. -/
@[simp]
theorem weightConflictClause_nil : weightConflictClause ([] : List (Literal V)) = [] := by
  rfl

/-- `weightConflictClause` on a cons list. -/
@[simp]
theorem weightConflictClause_cons (l : Literal V) (S : List (Literal V)) :
    weightConflictClause (l :: S) = l.negate :: weightConflictClause S := by
  rfl

/-- The learned weight-conflict clause produced by `AnalyzeWeightConflict(μ)` (Algorithm 2,
`main.tex:479-489`). -/
noncomputable def analyzeWeightConflictClause (vars : Finset V) (w : Literal V → ℝ) (θ : ℝ)
    (μ : List (Literal V)) : Clause V :=
  weightConflictClause (greedyConflictSet vars w θ μ)

/-- Clause characterization of `analyzeWeightConflictClause`. -/
theorem analyzeWeightConflictClause_eq (vars : Finset V) (w : Literal V → ℝ) (θ : ℝ)
    (μ : List (Literal V)) :
    analyzeWeightConflictClause vars w θ μ =
      weightConflictClause (greedyConflictSet vars w θ μ) := by
  rfl

/-- A total assignment falsifies `weightConflictClause S` iff it extends `S`
(`main.tex:563-565`). -/
theorem weightConflictClause_eval_eq_false_iff (η : V → Bool) (S : List (Literal V)) :
    (weightConflictClause S).eval η = false ↔ ExtendsTrail η S := by
  rw [Bool.eq_false_iff, ne_eq, Clause.eval_eq_true_iff, extendsTrail_iff]
  simp only [weightConflictClause, List.mem_map, not_exists, not_and, Literal.eval_eq_true_iff]
  constructor
  · intro h l hl
    have hne := h l.negate ⟨l, hl, rfl⟩
    obtain ⟨v, b⟩ := l
    cases b <;> simpa [Std.Sat.Literal.negate] using hne
  · rintro h _ ⟨l, hl, rfl⟩ heq
    have hl' := h l hl
    obtain ⟨v, b⟩ := l
    cases b <;> simp_all [Std.Sat.Literal.negate]

/-- Every literal in `weightConflictClause S` has its negation in `S`. -/
theorem negate_mem_of_mem_weightConflictClause {S : List (Literal V)} {l : Literal V}
    (hl : l ∈ weightConflictClause S) : l.negate ∈ S := by
  obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
  simpa only [negate_negate] using hl'

section PruningAndConflicts

variable [DecidableEq V]

/-- Every single `WeightStateStep` preserves `WeightState.Inv`. -/
theorem WeightState.Inv.step {vars : Finset V} {w : Literal V → ℝ} (hw : IsPosWeight vars w)
    {st st' : WeightState V} (hstep : WeightStateStep vars w st st') (hinv : st.Inv vars w) :
    st'.Inv vars w := by
  cases hstep with
  | assign hl hnot => exact hinv.assign hw hl hnot
  | unassign hl => exact hinv.unassign hw hl

/-- Every `WeightState` reachable from `WeightState.init` via `Assign`/`Unassign` steps satisfies
`WeightState.Inv`. -/
theorem WeightState.inv_of_reachable {vars : Finset V} {w : Literal V → ℝ}
    (hw : IsPosWeight vars w) {st : WeightState V}
    (hreach : Relation.ReflTransGen (WeightStateStep vars w) (WeightState.init vars w) st) :
    st.Inv vars w := by
  induction hreach with
  | refl => exact WeightState.inv_init vars w
  | tail _ hstep ih => exact ih.step hw hstep

/-- **Proposition 1 (Weight pruning soundness, invariant form, `prop:pruning-sound`,
`main.tex:344-372`)**: for any weight state satisfying the Algorithm 1 invariant,
`w(η) ≤ w(μ) · I_max(μ)` holds for every completion `η ⊇ μ`, and if `WeightConflict(μ)` holds
then no completion can satisfy `w(η) ≥ θ`. -/
theorem weight_pruning_sound_of_inv {vars : Finset V} {w : Literal V → ℝ}
    (hw : IsPosWeight vars w) {st : WeightState V} (hinv : st.Inv vars w) (θ : ℝ) :
    (∀ η : V → Bool, ExtendsTrail η st.trail →
        totalWeight vars w η ≤ st.partialW * st.residualI) ∧
      (st.weightConflict θ →
        ∀ η : V → Bool, ExtendsTrail η st.trail → totalWeight vars w η < θ) := by
  have hub : ∀ η : V → Bool, ExtendsTrail η st.trail →
      totalWeight vars w η ≤ st.partialW * st.residualI := by
    intro η hη
    rw [hinv.bound_eq_optimisticBound]
    exact totalWeight_le_optimisticBound hw hinv.valid hη
  refine ⟨hub, fun hconf η hη ↦ lt_of_le_of_lt (hub η hη) hconf⟩

/-- **Proposition 1 (Weight pruning soundness, reachable-state form, `prop:pruning-sound`,
`main.tex:344-372`)**: for any weight state reachable from initialization by Algorithm 1's
incremental `Assign`/`Unassign` steps, `w(μ) · I_max(μ)` upper-bounds every completion `η ⊇ μ`,
and `WeightConflict(μ)` rules out every completion with weight at least `θ`. -/
theorem weight_pruning_sound {vars : Finset V} {w : Literal V → ℝ}
    (hw : IsPosWeight vars w) {st : WeightState V}
    (hreach : Relation.ReflTransGen (WeightStateStep vars w) (WeightState.init vars w) st)
    (θ : ℝ) :
    (∀ η : V → Bool, ExtendsTrail η st.trail →
        totalWeight vars w η ≤ st.partialW * st.residualI) ∧
      (st.weightConflict θ →
        ∀ η : V → Bool, ExtendsTrail η st.trail → totalWeight vars w η < θ) :=
  weight_pruning_sound_of_inv hw (WeightState.inv_of_reachable hw hreach) θ

/-- Sufficient condition noted in Definition 2 (`main.tex:464-467`): if `w(μ) · I_max(μ) < θ`,
then `μ` induces a weight conflict. -/
theorem hasWeightConflict_of_optimisticBound_lt {vars : Finset V} {w : Literal V → ℝ}
    (hw : IsPosWeight vars w) {μ : List (Literal V)} (hμ : IsValidTrail vars μ) {θ : ℝ}
    (hlt : optimisticBound vars w μ < θ) :
    HasWeightConflict vars w θ μ :=
  fun _ hη ↦ lt_of_le_of_lt (totalWeight_le_optimisticBound hw hμ hη) hlt

/-- Exact equivalence: a valid trail `μ` induces a weight conflict if and only if its optimistic
upper bound is strictly below `θ` (necessity follows from `optimisticCompletion`). -/
theorem hasWeightConflict_iff_optimisticBound_lt {vars : Finset V} {w : Literal V → ℝ}
    (hw : IsPosWeight vars w) {μ : List (Literal V)} (hμ : IsValidTrail vars μ) (θ : ℝ) :
    HasWeightConflict vars w θ μ ↔ optimisticBound vars w μ < θ := by
  refine ⟨fun hconf ↦ ?_, hasWeightConflict_of_optimisticBound_lt hw hμ⟩
  rw [← totalWeight_optimisticCompletion w hμ]
  exact hconf _ (optimisticCompletion_extends w hμ)

/-- Core invariant of `greedyConflictLoop`: starting from any valid state disjoint from a valid
list `L`, the loop preserves `WeightState.Inv`, keeps all trail literals inside `st.trail ∪ L`,
and either stops early on a weight conflict or consumes a permutation of `L ++ st.trail`. -/
private theorem greedyConflictLoop_spec {vars : Finset V} {w : Literal V → ℝ}
    (hw : IsPosWeight vars w) (θ : ℝ) :
    ∀ (L : List (Literal V)) (st : WeightState V),
      st.Inv vars w →
      IsValidTrail vars L →
      (∀ v ∈ trailVars st.trail, v ∉ trailVars L) →
      let res := greedyConflictLoop w θ st L
      res.Inv vars w ∧
        (∀ l ∈ res.trail, l ∈ st.trail ∨ l ∈ L) ∧
        (res.weightConflict θ ∨ res.trail.Perm (L ++ st.trail))
  | [], st, hinv, _, _ => by
    refine ⟨hinv, fun _ hl ↦ Or.inl hl, Or.inr (by simp)⟩
  | l :: rest, st, hinv, hL, hdisj => by
    obtain ⟨hlv, hnot_rest, hrest_valid⟩ := isValidTrail_cons_iff.mp hL
    have hnot_st : l.1 ∉ trailVars st.trail := fun hmem ↦
      hdisj l.1 hmem (by rw [trailVars_cons]; exact List.mem_cons_self)
    have hinv' : (st.assign w l).Inv vars w := hinv.assign hw hlv hnot_st
    by_cases hconf : (st.assign w l).weightConflict θ
    · rw [greedyConflictLoop_cons_of_conflict w θ st l rest hconf]
      refine ⟨hinv', fun l' hl' ↦ ?_, Or.inl hconf⟩
      rcases List.mem_cons.mp hl' with rfl | htail
      · exact Or.inr List.mem_cons_self
      · exact Or.inl htail
    · rw [greedyConflictLoop_cons_of_not_conflict w θ st l rest hconf]
      have hdisj' : ∀ v ∈ trailVars (st.assign w l).trail, v ∉ trailVars rest := by
        intro v hv
        rw [WeightState.assign_trail, trailVars_cons] at hv
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact hnot_rest
        · intro hvr
          exact hdisj v hv' (by rw [trailVars_cons]; exact List.mem_cons_of_mem _ hvr)
      obtain ⟨hres_inv, hres_sub, hres_end⟩ :=
        greedyConflictLoop_spec hw θ rest (st.assign w l) hinv' hrest_valid hdisj'
      refine ⟨hres_inv, fun l' hl' ↦ ?_, ?_⟩
      · rcases hres_sub l' hl' with h1 | h2
        · rcases List.mem_cons.mp h1 with rfl | h1'
          · exact Or.inr List.mem_cons_self
          · exact Or.inl h1'
        · exact Or.inr (List.mem_cons_of_mem _ h2)
      · rcases hres_end with hc | hperm
        · exact Or.inl hc
        · refine Or.inr (hperm.trans ?_)
          exact List.perm_middle

/-- `greedyConflictState` satisfies the Algorithm 1 representation invariant
(`main.tex:532-534`). -/
theorem greedyConflictState_inv {vars : Finset V} {w : Literal V → ℝ}
    (hw : IsPosWeight vars w) {μ : List (Literal V)} (hμ : IsValidTrail vars μ) (θ : ℝ) :
    (greedyConflictState vars w θ μ).Inv vars w := by
  have hperm := sortByWeight_perm w μ
  have hspec := greedyConflictLoop_spec hw θ (sortByWeight w μ) (WeightState.init vars w)
    (WeightState.inv_init vars w) (hμ.of_perm hperm.symm) (by simp)
  exact hspec.1

/-- When `WeightConflict(μ)` holds (`w(μ) · I_max(μ) < θ`), the state returned by Algorithm 3
always satisfies `w(S) · I_max(S) < θ` (discharging the return-time assumption of
Proposition 2, `main.tex:530-531`). -/
theorem greedyConflictState_bound_lt {vars : Finset V} {w : Literal V → ℝ}
    (hw : IsPosWeight vars w) {μ : List (Literal V)} (hμ : IsValidTrail vars μ) {θ : ℝ}
    (hconf : optimisticBound vars w μ < θ) :
    (greedyConflictState vars w θ μ).weightConflict θ := by
  have hperm := sortByWeight_perm w μ
  have hspec := greedyConflictLoop_spec hw θ (sortByWeight w μ) (WeightState.init vars w)
    (WeightState.inv_init vars w) (hμ.of_perm hperm.symm) (by simp)
  rcases hspec.2.2 with hc | htrail_perm
  · exact hc
  · rw [greedyConflictState, hspec.1.weightConflict_iff_optimisticBound_lt]
    simp only [WeightState.init_trail, List.append_nil] at htrail_perm
    rw [optimisticBound_perm (htrail_perm.trans hperm)]
    exact hconf

/-- Equivalently, the conflict set `S = GreedyConflictSet(μ, θ)` satisfies
`w(S) · I_max(S) < θ`. -/
theorem greedyConflictSet_optimisticBound_lt {vars : Finset V} {w : Literal V → ℝ}
    (hw : IsPosWeight vars w) {μ : List (Literal V)} (hμ : IsValidTrail vars μ) {θ : ℝ}
    (hconf : optimisticBound vars w μ < θ) :
    optimisticBound vars w (greedyConflictSet vars w θ μ) < θ := by
  have hinv := greedyConflictState_inv hw hμ θ
  exact (hinv.weightConflict_iff_optimisticBound_lt θ).mp
    (greedyConflictState_bound_lt hw hμ hconf)

/-- The conflict set `S = GreedyConflictSet(μ, θ)` induces a weight conflict (`main.tex:560`). -/
theorem greedyConflictSet_hasWeightConflict {vars : Finset V} {w : Literal V → ℝ}
    (hw : IsPosWeight vars w) {μ : List (Literal V)} (hμ : IsValidTrail vars μ) {θ : ℝ}
    (hconf : optimisticBound vars w μ < θ) :
    HasWeightConflict vars w θ (greedyConflictSet vars w θ μ) :=
  hasWeightConflict_of_optimisticBound_lt hw (greedyConflictState_inv hw hμ θ).valid
    (greedyConflictSet_optimisticBound_lt hw hμ hconf)

/-- **Core soundness of any weight-conflict clause**: if `w(S) · I_max(S) < θ`, then every total
assignment `η` with `w(η) ≥ θ` satisfies `C_w = ⋁_{ℓ ∈ S} ¬ℓ` (`main.tex:544-569`). -/
theorem weightConflictClause_eval_of_optimisticBound_lt {vars : Finset V} {w : Literal V → ℝ}
    (hw : IsPosWeight vars w) {S : List (Literal V)} (hS : IsValidTrail vars S) {θ : ℝ}
    (hlt : optimisticBound vars w S < θ) {η : V → Bool} (hη : θ ≤ totalWeight vars w η) :
    (weightConflictClause S).eval η = true := by
  by_contra hnot
  have hfalse : (weightConflictClause S).eval η = false := Bool.eq_false_iff.mpr hnot
  have hext : ExtendsTrail η S := (weightConflictClause_eval_eq_false_iff η S).mp hfalse
  have hlt_eta : totalWeight vars w η < θ :=
    hasWeightConflict_of_optimisticBound_lt hw hS hlt η hext
  exact not_lt_of_ge hη hlt_eta

/-- **Proposition 2 (Soundness of greedy weight-conflict learning, `prop:greedy-sound`,
`main.tex:525-570`)**: if `μ` is a valid trail triggering `WeightConflict(μ)`
(`w(μ) · I_max(μ) < θ`), then every total assignment `η` (and in particular every model of any
CNF formula `F`) with `w(η) ≥ θ` satisfies the learned weight-conflict clause
`C_w = AnalyzeWeightConflict(μ)`. -/
theorem greedy_weight_conflict_sound {vars : Finset V} {w : Literal V → ℝ}
    (hw : IsPosWeight vars w) {μ : List (Literal V)} (hμ : IsValidTrail vars μ) {θ : ℝ}
    (hconf : optimisticBound vars w μ < θ) {η : V → Bool}
    (hη : θ ≤ totalWeight vars w η) :
    (analyzeWeightConflictClause vars w θ μ).eval η = true :=
  weightConflictClause_eval_of_optimisticBound_lt hw
    (greedyConflictState_inv hw hμ θ).valid
    (greedyConflictSet_optimisticBound_lt hw hμ hconf)
    hη

/-- **Consequence of Proposition 2 (`main.tex:536-537`)**: adding the learned weight-conflict
clause `C_w` to `F` preserves every satisfying assignment of weight at least `θ`. -/
theorem learn_weightConflictClause_preserves_models {vars : Finset V} {w : Literal V → ℝ}
    (hw : IsPosWeight vars w) {μ : List (Literal V)} (hμ : IsValidTrail vars μ) {θ : ℝ}
    (hconf : optimisticBound vars w μ < θ) (F : CNF V) (η : V → Bool) :
    (CNF.eval η (analyzeWeightConflictClause vars w θ μ :: F) = true ∧
        θ ≤ totalWeight vars w η) ↔
      (F.eval η = true ∧ θ ≤ totalWeight vars w η) := by
  constructor
  · rintro ⟨hCF, hθ⟩
    rw [CNF.eval_cons, Bool.and_eq_true] at hCF
    exact ⟨hCF.2, hθ⟩
  · rintro ⟨hF, hθ⟩
    refine ⟨?_, hθ⟩
    rw [CNF.eval_cons, Bool.and_eq_true]
    exact ⟨greedy_weight_conflict_sound hw hμ hconf hθ, hF⟩

/-- **Threshold-WME invariance under weight-conflict learning**: learning `C_w` leaves
`thresholdWmeSet F vars w θ` unchanged. -/
theorem thresholdWmeSet_cons_weightConflictClause {vars : Finset V} {w : Literal V → ℝ}
    (hw : IsPosWeight vars w) {μ : List (Literal V)} (hμ : IsValidTrail vars μ) {θ : ℝ}
    (hconf : optimisticBound vars w μ < θ) (F : CNF V) :
    thresholdWmeSet (analyzeWeightConflictClause vars w θ μ :: F) vars w θ =
      thresholdWmeSet F vars w θ := by
  refine thresholdWmeSet_congr fun η hθ ↦ ?_
  have hcw : (analyzeWeightConflictClause vars w θ μ).eval η = true :=
    weightConflictClause_eval_of_optimisticBound_lt hw
      (greedyConflictState_inv hw hμ θ).valid
      (greedyConflictSet_optimisticBound_lt hw hμ hconf)
      hθ
  rw [CNF.eval_cons, hcw, Bool.true_and]

end PruningAndConflicts

/-- Every literal in `greedyConflictSet vars w θ μ` belongs to `μ` (`S ⊆ μ`, `main.tex:528`). -/
theorem greedyConflictSet_subset {vars : Finset V} {w : Literal V → ℝ}
    (hw : IsPosWeight vars w) {μ : List (Literal V)} (hμ : IsValidTrail vars μ) (θ : ℝ)
    {l : Literal V} (hl : l ∈ greedyConflictSet vars w θ μ) : l ∈ μ := by
  classical
  have hperm := sortByWeight_perm w μ
  have hspec := greedyConflictLoop_spec hw θ (sortByWeight w μ) (WeightState.init vars w)
    (WeightState.inv_init vars w) (hμ.of_perm hperm.symm) (by simp)
  rcases hspec.2.1 l hl with hinit | hsort
  · simp at hinit
  · exact hperm.mem_iff.mp hsort

/-- `greedyConflictSet vars w θ μ` is a valid partial trail over `vars`. -/
theorem greedyConflictSet_valid {vars : Finset V} {w : Literal V → ℝ}
    (hw : IsPosWeight vars w) {μ : List (Literal V)} (hμ : IsValidTrail vars μ) (θ : ℝ) :
    IsValidTrail vars (greedyConflictSet vars w θ μ) := by
  classical
  exact (greedyConflictState_inv hw hμ θ).valid

/-- Every literal of the learned weight-conflict clause has its negation on the current trail `μ`,
so `μ` falsifies `analyzeWeightConflictClause`. -/
theorem analyzeWeightConflictClause_falsified {vars : Finset V} {w : Literal V → ℝ}
    (hw : IsPosWeight vars w) {μ : List (Literal V)} (hμ : IsValidTrail vars μ) (θ : ℝ)
    {l : Literal V} (hl : l ∈ analyzeWeightConflictClause vars w θ μ) :
    l.negate ∈ μ :=
  greedyConflictSet_subset hw hμ θ (negate_mem_of_mem_weightConflictClause hl)

end Papers.arxiv_2603_10236
