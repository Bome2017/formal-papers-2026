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

public import CslibFrontier.Algorithms.Lean.CDCL.System
public import Papers.arxiv_2603_10236.WeightPruning
import Mathlib.Tactic.Linarith

/-!
# CDCL Integration, Weight-Aware Transition System, and Residual-Aware Backtracking

Integrates weight propagation, greedy weight-conflict learning, residual-aware backtracking,
and explicit decision-clause blocking directly with the abstract CDCL transition system
`CslibFrontier.Algorithms.Lean.CDCL.System`, formalizing Sections 3.1–3.3 and Section 4.2 of
*Extending CDCL-based Model Enumeration with Weights* (`arXiv:2603.10236`, Giuseppe Spallitta
and Moshe Y. Vardi).

## Main definitions

* `Papers.arxiv_2603_10236.weightStateOfCDCL`: incremental Algorithm 1 weight state maintained
  along any `Cslib.Algorithms.Lean.CDCL.Trail`.
* `Papers.arxiv_2603_10236.ThresholdEntailed`, `Papers.arxiv_2603_10236.ThresholdRunInv`,
  `Papers.arxiv_2603_10236.ThresholdInv`, `Papers.arxiv_2603_10236.WMEBasicStep`,
  `Papers.arxiv_2603_10236.WMELearn`, `Papers.arxiv_2603_10236.WMEStep`: threshold-preserving
  weight-extended CDCL transition system incorporating Algorithm 2/3 weight-conflict learning.
* `Papers.arxiv_2603_10236.ResidualState`,
  `Papers.arxiv_2603_10236.residualAwareBacktrack`: Algorithm 4 (`algo:residualbacktrack`,
  `main.tex:714-729`), popping decision-level `> 0` literals while incrementally reversing weight
  updates until `w(μ) · I_max(μ) > θ` or decision level `0` is reached.

## Main results

* `Papers.arxiv_2603_10236.cdcl_reachable_weight_pruning_sound`: Proposition 1
  (`prop:pruning-sound`, `main.tex:344-372`) instantiated on every partial trail reachable in
  `Cslib.Algorithms.Lean.CDCL.Step`.
* `Papers.arxiv_2603_10236.WMEStep.inv`,
  `Papers.arxiv_2603_10236.thresholdWmeSet_of_wmeReachable`,
  `Papers.arxiv_2603_10236.wellFounded_wmeBasicStep`: threshold-WME soundness and well-founded
  termination of the weight-extended CDCL transition system.
* `Papers.arxiv_2603_10236.residualAwareBacktrack_inv`,
  `Papers.arxiv_2603_10236.residualAwareBacktrack_discarded_bound`,
  `Papers.arxiv_2603_10236.residualAwareBacktrack_stop_spec`,
  `Papers.arxiv_2603_10236.residualAwareBacktrack_termination_sound`: invariant preservation,
  soundness of skipping discarded branches, optimality of the stopping level, and level-0
  termination soundness for Algorithm 4 (`main.tex:696-729`).
* `Papers.arxiv_2603_10236.decisionClause_falsified_of_sat`,
  `Papers.arxiv_2603_10236.decisionClause_eval_of_entailed`: soundness of explicit model
  blocking using `Cslib.Algorithms.Lean.CDCL.Trail.decisionClause` (Section 4.2,
  `main.tex:956-960`).
-/

public section

namespace Papers.arxiv_2603_10236

open Cslib.Logic.PL Cslib.Algorithms.Lean.CDCL

/-! ### Bridging `Cslib.Algorithms.Lean.CDCL.Trail` and Algorithm 1 `WeightState` -/

/-- The variables of `Trail.lits M` coincide with `Trail.vars M`. -/
theorem trailVars_cdclLits (M : Trail) : trailVars (Trail.lits M) = Trail.vars M := by
  induction M with
  | nil => simp [Trail.lits, Trail.vars]
  | cons e M ih =>
    simp only [Trail.lits, Trail.vars, List.map_cons, trailVars_cons] at ih ⊢
    exact congrArg (e.lit.1 :: ·) ih

/-- Extending the literal list of a CDCL trail coincides with `Trail.Sat`. -/
theorem extendsTrail_cdclLits_iff (η : ℕ → Bool) (M : Trail) :
    ExtendsTrail η (Trail.lits M) ↔ Trail.Sat η M := by
  rw [extendsTrail_iff, Trail.Sat]

/-- A CDCL trail satisfying `RunInv φ V M F` is a valid partial trail over `V.toFinset`. -/
theorem isValidTrail_of_cdclRunInv {φ : CNF ℕ} {V : List ℕ} {M : Trail} {F : CNF ℕ}
    (h : RunInv φ V M F) : IsValidTrail V.toFinset (Trail.lits M) := by
  rw [isValidTrail_iff, trailVars_cdclLits]
  refine ⟨h.nodup, fun l hl ↦ ?_⟩
  exact List.mem_toFinset.mpr (h.subset l.1 (Trail.mem_vars_of_mem_lits hl))

/-- The incremental Algorithm 1 `WeightState` built along a CDCL trail `M` (folding `Assign`
from oldest literal to newest). -/
noncomputable def weightStateOfCDCL (V : List ℕ) (w : Literal ℕ → ℝ) (M : Trail) :
    WeightState ℕ :=
  M.foldr (fun e st ↦ st.assign w e.lit) (WeightState.init V.toFinset w)

/-- `weightStateOfCDCL` on the empty trail is `WeightState.init`. -/
@[simp]
theorem weightStateOfCDCL_nil (V : List ℕ) (w : Literal ℕ → ℝ) :
    weightStateOfCDCL V w [] = WeightState.init V.toFinset w := by
  rfl

/-- Pushing an entry onto a CDCL trail applies `WeightState.assign`. -/
@[simp]
theorem weightStateOfCDCL_cons (V : List ℕ) (w : Literal ℕ → ℝ) (e : Entry) (M : Trail) :
    weightStateOfCDCL V w (e :: M) = (weightStateOfCDCL V w M).assign w e.lit := by
  rfl

/-- The trail stored in `weightStateOfCDCL V w M` is `Trail.lits M`. -/
@[simp]
theorem weightStateOfCDCL_trail (V : List ℕ) (w : Literal ℕ → ℝ) (M : Trail) :
    (weightStateOfCDCL V w M).trail = Trail.lits M := by
  induction M with
  | nil => simp [Trail.lits]
  | cons e M ih =>
    simp only [weightStateOfCDCL_cons, WeightState.assign_trail, Trail.lits, List.map_cons, ih]

/-- Any valid CDCL trail's `weightStateOfCDCL` is reachable from `WeightState.init` via
Algorithm 1 `WeightStateStep` transitions. -/
theorem weightStateOfCDCL_reachable {V : List ℕ} {w : Literal ℕ → ℝ} {M : Trail}
    (hvalid : IsValidTrail V.toFinset (Trail.lits M)) :
    Relation.ReflTransGen (WeightStateStep V.toFinset w)
      (WeightState.init V.toFinset w) (weightStateOfCDCL V w M) := by
  induction M with
  | nil => exact Relation.ReflTransGen.refl
  | cons e M ih =>
    have hcons : IsValidTrail V.toFinset (e.lit :: Trail.lits M) := by
      simpa only [Trail.lits, List.map_cons] using hvalid
    obtain ⟨hlv, hnot, htail⟩ := isValidTrail_cons_iff.mp hcons
    refine (ih htail).tail ?_
    rw [weightStateOfCDCL_cons]
    exact WeightStateStep.assign hlv (by simpa only [weightStateOfCDCL_trail] using hnot)

/-- Under `RunInv φ V M F`, `weightStateOfCDCL V w M` satisfies `WeightState.Inv`. -/
theorem weightStateOfCDCL_inv {φ : CNF ℕ} {V : List ℕ} {M : Trail} {F : CNF ℕ}
    {w : Literal ℕ → ℝ} (hw : IsPosWeight V.toFinset w) (h : RunInv φ V M F) :
    (weightStateOfCDCL V w M).Inv V.toFinset w :=
  WeightState.inv_of_reachable hw (weightStateOfCDCL_reachable (isValidTrail_of_cdclRunInv h))

/-- **Proposition 1 on reachable CDCL trails (`prop:pruning-sound`, `main.tex:344-372`)**: for
any partial trail `M` reachable from the initial state `(.run [] φ)` in the abstract CDCL loop
`Cslib.Algorithms.Lean.CDCL.Step`, its incrementally maintained weight state
`st = weightStateOfCDCL φ.vars w M` satisfies the Algorithm 1 invariant, upper-bounds every
completion `η` of `M`, and soundly prunes whenever `st.weightConflict θ` holds. -/
theorem cdcl_reachable_weight_pruning_sound {φ : CNF ℕ} {M : Trail} {F : CNF ℕ}
    {w : Literal ℕ → ℝ} (hw : IsPosWeight φ.vars.toFinset w)
    (hreach : Relation.ReflTransGen Step (.run [] φ) (.run M F)) (θ : ℝ) :
    let st := weightStateOfCDCL φ.vars w M
    st.Inv φ.vars.toFinset w ∧
      (∀ η : ℕ → Bool, Trail.Sat η M →
          totalWeight φ.vars.toFinset w η ≤ st.partialW * st.residualI) ∧
      (st.weightConflict θ →
          ∀ η : ℕ → Bool, Trail.Sat η M → totalWeight φ.vars.toFinset w η < θ) := by
  have hrun : RunInv φ φ.vars M F := inv_of_reachable hreach
  have hinv : (weightStateOfCDCL φ.vars w M).Inv φ.vars.toFinset w :=
    weightStateOfCDCL_inv hw hrun
  obtain ⟨hub, hprune⟩ := weight_pruning_sound_of_inv hw hinv θ
  refine ⟨hinv, fun η hη ↦ ?_, fun hconf η hη ↦ ?_⟩
  · exact hub η (by rw [weightStateOfCDCL_trail]; exact (extendsTrail_cdclLits_iff η M).mpr hη)
  · exact hprune hconf η
      (by rw [weightStateOfCDCL_trail]; exact (extendsTrail_cdclLits_iff η M).mpr hη)

/-! ### Weight-Aware CDCL Transition System (`WMEStep`, Sections 3.1–3.2) -/

/-- Threshold entailment along a CDCL trail: every implied literal holds in every model of `φ`
with weight at least `θ` satisfying the older literals of the trail. -/
inductive ThresholdEntailed (φ : CNF ℕ) (V : List ℕ) (w : Literal ℕ → ℝ) (θ : ℝ) : Trail → Prop
  /-- The empty trail is trivially threshold-entailed. -/
  | nil : ThresholdEntailed φ V w θ []
  /-- A decision entry preserves threshold entailment. -/
  | decision {M : Trail} (l : Literal ℕ) :
      ThresholdEntailed φ V w θ M → ThresholdEntailed φ V w θ (⟨l, true⟩ :: M)
  /-- An implied literal holds in every model of `φ` of weight `≥ θ` satisfying `M`. -/
  | implied {M : Trail} (l : Literal ℕ) :
      ThresholdEntailed φ V w θ M →
      (∀ σ : ℕ → Bool, φ.eval σ = true → θ ≤ totalWeight V.toFinset w σ →
          Trail.Sat σ M → Literal.eval σ l = true) →
      ThresholdEntailed φ V w θ (⟨l, false⟩ :: M)

/-- Suffix preservation for `ThresholdEntailed`. -/
theorem ThresholdEntailed.append_right {φ : CNF ℕ} {V : List ℕ} {w : Literal ℕ → ℝ} {θ : ℝ}
    {N M : Trail} (h : ThresholdEntailed φ V w θ (N ++ M)) : ThresholdEntailed φ V w θ M := by
  induction N with
  | nil => simpa using h
  | cons e N ih =>
    cases h with
    | decision _ h' => exact ih h'
    | implied _ h' _ => exact ih h'

/-- Every model of `φ` of weight at least `θ` satisfying the decisions of a threshold-entailed
trail satisfies the entire trail. -/
theorem ThresholdEntailed.sat {φ : CNF ℕ} {V : List ℕ} {w : Literal ℕ → ℝ} {θ : ℝ} {M : Trail}
    (h : ThresholdEntailed φ V w θ M) {σ : ℕ → Bool}
    (hφ : φ.eval σ = true) (hθ : θ ≤ totalWeight V.toFinset w σ)
    (hdec : ∀ l : Literal ℕ, (⟨l, true⟩ : Entry) ∈ M → Literal.eval σ l = true) :
    Trail.Sat σ M := by
  induction h with
  | nil => simp [Trail.Sat, Trail.lits]
  | decision l _ ih =>
    intro l' hl'
    rcases List.mem_cons.mp hl' with rfl | hl'
    · exact hdec _ List.mem_cons_self
    · exact ih (fun l₀ hl₀ ↦ hdec l₀ (List.mem_cons_of_mem _ hl₀)) l' hl'
  | implied l _ himp ih =>
    have hM := ih fun l₀ hl₀ ↦ hdec l₀ (List.mem_cons_of_mem _ hl₀)
    intro l' hl'
    rcases List.mem_cons.mp hl' with rfl | hl'
    · exact himp σ hφ hθ hM
    · exact hM l' hl'

/-- Running-state invariant for threshold-WME CDCL: the clause database `F` agrees with `φ` on
all assignments of weight at least `θ`, the trail assigns each variable of `V` at most once,
database variables lie in `V`, and implied trail literals are threshold-entailed. -/
structure ThresholdRunInv (φ : CNF ℕ) (V : List ℕ) (w : Literal ℕ → ℝ) (θ : ℝ)
    (M : Trail) (F : CNF ℕ) : Prop where
  /-- `F` and `φ` have identical evaluation on all assignments of weight at least `θ`. -/
  models_above : ∀ σ : ℕ → Bool, θ ≤ totalWeight V.toFinset w σ → F.eval σ = φ.eval σ
  /-- The trail assigns each variable at most once. -/
  nodup : (Trail.vars M).Nodup
  /-- All trail variables lie in `V`. -/
  subset : ∀ x ∈ Trail.vars M, x ∈ V
  /-- All database variables lie in `V`. -/
  db_vars : ∀ c ∈ F, ∀ l ∈ c, l.1 ∈ V
  /-- Implied literals are entailed on all models of `φ` with weight at least `θ`. -/
  entailed : ThresholdEntailed φ V w θ M

/-- State invariant for threshold-WME CDCL: in `fail`, no model of `φ` has weight at least `θ`;
in `run M F`, `ThresholdRunInv` holds. -/
def ThresholdInv (φ : CNF ℕ) (V : List ℕ) (w : Literal ℕ → ℝ) (θ : ℝ) : State → Prop
  | .fail => ∀ σ : ℕ → Bool, φ.eval σ = true → totalWeight V.toFinset w σ < θ
  | .run M F => ThresholdRunInv φ V w θ M F

/-- Basic steps of weight-aware CDCL (Boolean propagation, decision, Boolean fail/backjump
respecting threshold entailment, and level-0 weight-conflict fail). -/
inductive WMEBasicStep (V : List ℕ) (w : Literal ℕ → ℝ) (θ : ℝ) : State → State → Prop
  /-- Unit propagation on a clause of `F`. -/
  | unitPropagate {M : Trail} {F : CNF ℕ} {c : Clause ℕ} {l : Literal ℕ}
      (hc : c ∈ F) (hl : l ∈ c) (hfalse : ∀ l' ∈ c, l' ≠ l → l'.negate ∈ Trail.lits M)
      (hundef : l.1 ∉ Trail.vars M) :
      WMEBasicStep V w θ (.run M F) (.run (⟨l, false⟩ :: M) F)
  /-- Branching on an undefined literal whose variable occurs in `F`. -/
  | decide {M : Trail} {F : CNF ℕ} {l : Literal ℕ}
      (hundef : l.1 ∉ Trail.vars M) (hv : l.1 ∈ F.vars) :
      WMEBasicStep V w θ (.run M F) (.run (⟨l, true⟩ :: M) F)
  /-- Boolean conflict at decision level 0. -/
  | fail {M : Trail} {F : CNF ℕ} {c : Clause ℕ}
      (hc : c ∈ F) (hconf : Trail.Falsifies M c) (hnodec : ∀ e ∈ M, e.decision = false) :
      WMEBasicStep V w θ (.run M F) .fail
  /-- Weight conflict at decision level 0: no model of weight at least `θ` can exist. -/
  | weightFail {M : Trail} {F : CNF ℕ}
      (hconf : optimisticBound V.toFinset w (Trail.lits M) < θ)
      (hnodec : ∀ e ∈ M, e.decision = false) :
      WMEBasicStep V w θ (.run M F) .fail
  /-- Backjump using a clause `C` entailed by `F` on all assignments of weight at least `θ`. -/
  | backjump {N M₀ : Trail} {F : CNF ℕ} {d : Literal ℕ} {c C : Clause ℕ} {l : Literal ℕ}
      (hc : c ∈ F) (hconf : Trail.Falsifies (N ++ ⟨d, true⟩ :: M₀) c)
      (hC : ∀ σ : ℕ → Bool, F.eval σ = true → θ ≤ totalWeight V.toFinset w σ → C.eval σ = true)
      (hl : l ∈ C) (hfalse : ∀ l' ∈ C, l' ≠ l → l'.negate ∈ Trail.lits M₀)
      (hundef : l.1 ∉ Trail.vars M₀)
      (hocc : l.1 ∈ F.vars ∨ l.1 ∈ Trail.vars (N ++ ⟨d, true⟩ :: M₀)) :
      WMEBasicStep V w θ (.run (N ++ ⟨d, true⟩ :: M₀) F) (.run (⟨l, false⟩ :: M₀) F)

/-- Clause-learning steps of weight-aware CDCL: either standard threshold-entailed clause
learning or greedy weight-conflict learning (Algorithms 2 and 3, `main.tex:479-523`). -/
inductive WMELearn (V : List ℕ) (w : Literal ℕ → ℝ) (θ : ℝ) : State → State → Prop
  /-- Learning a clause entailed by `F` on all assignments of weight at least `θ`. -/
  | booleanLearn {M : Trail} {F : CNF ℕ} {C : Clause ℕ}
      (hC : ∀ σ : ℕ → Bool, F.eval σ = true → θ ≤ totalWeight V.toFinset w σ → C.eval σ = true)
      (hCV : ∀ l ∈ C, l.1 ∈ F.vars ∨ l.1 ∈ Trail.vars M) :
      WMELearn V w θ (.run M F) (.run M (C :: F))
  /-- Learning the greedy weight-conflict clause `C_w = AnalyzeWeightConflict(M)` upon detecting
  a weight conflict `w(M) · I_max(M) < θ` (Algorithms 2 and 3). -/
  | weightLearn {M : Trail} {F : CNF ℕ}
      (hconf : optimisticBound V.toFinset w (Trail.lits M) < θ) :
      WMELearn V w θ (.run M F)
        (.run M (analyzeWeightConflictClause V.toFinset w θ (Trail.lits M) :: F))

/-- One transition step of the weight-aware CDCL system. -/
def WMEStep (V : List ℕ) (w : Literal ℕ → ℝ) (θ : ℝ) (S S' : State) : Prop :=
  WMEBasicStep V w θ S S' ∨ WMELearn V w θ S S'

/-- Lift a `WMEBasicStep` into `WMEStep`. -/
theorem WMEStep.of_basic {V : List ℕ} {w : Literal ℕ → ℝ} {θ : ℝ} {S S' : State}
    (h : WMEBasicStep V w θ S S') : WMEStep V w θ S S' :=
  Or.inl h

/-- Lift a `WMELearn` step into `WMEStep`. -/
theorem WMEStep.of_learn {V : List ℕ} {w : Literal ℕ → ℝ} {θ : ℝ} {S S' : State}
    (h : WMELearn V w θ S S') : WMEStep V w θ S S' :=
  Or.inr h

/-- Initial state `(.run [] φ)` satisfies `ThresholdInv`. -/
theorem ThresholdInv.init {φ : CNF ℕ} {V : List ℕ} {w : Literal ℕ → ℝ} {θ : ℝ}
    (hV : ∀ c ∈ φ, ∀ l ∈ c, l.1 ∈ V) :
    ThresholdInv φ V w θ (.run [] φ) :=
  ⟨fun _ _ ↦ rfl, by simp [Trail.vars], by simp [Trail.vars], hV, .nil⟩

private theorem ThresholdRunInv.mem_of_occurs {φ : CNF ℕ} {V : List ℕ} {w : Literal ℕ → ℝ}
    {θ : ℝ} {M : Trail} {F : CNF ℕ} (h : ThresholdRunInv φ V w θ M F) {x : ℕ}
    (hx : x ∈ F.vars ∨ x ∈ Trail.vars M) : x ∈ V := by
  rcases hx with hx | hx
  · obtain ⟨c, hc, b, hb⟩ := CNF.mem_vars.mp hx
    exact h.db_vars c hc (_, b) hb
  · exact h.subset _ hx

private theorem ThresholdRunInv.validTrail {φ : CNF ℕ} {V : List ℕ} {w : Literal ℕ → ℝ}
    {θ : ℝ} {M : Trail} {F : CNF ℕ} (h : ThresholdRunInv φ V w θ M F) :
    IsValidTrail V.toFinset (Trail.lits M) := by
  rw [isValidTrail_iff, trailVars_cdclLits]
  exact ⟨h.nodup, fun l hl ↦ List.mem_toFinset.mpr (h.subset l.1 (Trail.mem_vars_of_mem_lits hl))⟩

/-- Every `WMEStep` (including greedy weight-conflict learning and weight-conflict failure)
preserves `ThresholdInv`. -/
theorem WMEStep.inv {φ : CNF ℕ} {V : List ℕ} {w : Literal ℕ → ℝ} {θ : ℝ}
    (hw : IsPosWeight V.toFinset w) {S S' : State}
    (hstep : WMEStep V w θ S S') (h : ThresholdInv φ V w θ S) :
    ThresholdInv φ V w θ S' := by
  rcases hstep with hbasic | hlearn
  · cases hbasic with
    | @unitPropagate M F c l hc hl hfalse hundef =>
      refine ⟨h.models_above, List.nodup_cons.mpr ⟨hundef, h.nodup⟩, fun x hx ↦ ?_,
        h.db_vars, .implied l h.entailed fun σ hφ hθ hM ↦ ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact h.db_vars c hc l hl
        · exact h.subset x hx
      · have hFσ : F.eval σ = true := (h.models_above σ hθ).trans hφ
        exact Trail.eval_of_forall_ne ((CNF.eval_eq_true_iff σ F).mp hFσ c hc) hM hfalse
    | @decide M F l hundef hv =>
      refine ⟨h.models_above, List.nodup_cons.mpr ⟨hundef, h.nodup⟩, fun x hx ↦ ?_,
        h.db_vars, .decision l h.entailed⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h.mem_of_occurs (.inl hv)
      · exact h.subset x hx
    | @fail M F c hc hconf hnodec =>
      intro σ hφ
      by_contra hge
      push Not at hge
      have hM := h.entailed.sat hφ hge fun l hl ↦ by simpa using hnodec _ hl
      have hFσ : F.eval σ = true := (h.models_above σ hge).trans hφ
      obtain ⟨l, hl, hlσ⟩ := (Clause.eval_eq_true_iff σ c).mp
        ((CNF.eval_eq_true_iff σ F).mp hFσ c hc)
      have := hM _ (hconf l hl)
      simp [Literal.eval, Std.Sat.Literal.negate, hlσ] at this
    | @weightFail M F hconf hnodec =>
      intro σ hφ
      by_contra hge
      push Not at hge
      have hM := h.entailed.sat hφ hge fun l hl ↦ by simpa using hnodec _ hl
      have hext : ExtendsTrail σ (Trail.lits M) := (extendsTrail_cdclLits_iff σ M).mpr hM
      have hlt : totalWeight V.toFinset w σ < θ :=
        (hasWeightConflict_iff.mp
          (hasWeightConflict_of_optimisticBound_lt hw h.validTrail hconf)) σ hext
      exact not_lt_of_ge hge hlt
    | @backjump N M₀ F d c C l _ _ hC _ hfalse hundef hocc =>
      obtain ⟨-, hdM₀, -⟩ := List.nodup_append.mp (by simpa [Trail.vars] using h.nodup)
      refine ⟨h.models_above, List.nodup_cons.mpr ⟨hundef, (List.nodup_cons.mp hdM₀).2⟩,
        fun x hx ↦ ?_, h.db_vars,
        .implied l (ThresholdEntailed.append_right (N := N ++ [⟨d, true⟩])
          (by simpa using h.entailed)) fun σ hφ hθ hM ↦
            Trail.eval_of_forall_ne (hC σ ((h.models_above σ hθ).trans hφ) hθ) hM hfalse⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h.mem_of_occurs hocc
      · exact h.subset x (by simp [Trail.vars] at hx ⊢; tauto)
  · cases hlearn with
    | @booleanLearn M F C hC hCV =>
      refine ⟨fun σ hθ ↦ ?_, h.nodup, h.subset, fun c hc l hl ↦ ?_, h.entailed⟩
      · rw [CNF.eval_cons, h.models_above σ hθ]
        cases hφ : φ.eval σ
        · simp
        · have hFσ : F.eval σ = true := (h.models_above σ hθ).trans hφ
          simp [hC σ hFσ hθ]
      · rcases List.mem_cons.mp hc with rfl | hc'
        · exact h.mem_of_occurs (hCV l hl)
        · exact h.db_vars c hc' l hl
    | @weightLearn M F hconf =>
      refine ⟨fun σ hθ ↦ ?_, h.nodup, h.subset, fun c hc l hl ↦ ?_, h.entailed⟩
      · rw [CNF.eval_cons, h.models_above σ hθ]
        have hcw :
            (analyzeWeightConflictClause V.toFinset w θ (Trail.lits M)).eval σ = true :=
          greedy_weight_conflict_sound hw h.validTrail hconf hθ
        simp [hcw]
      · rcases List.mem_cons.mp hc with rfl | hc'
        · have hneg : l.negate ∈ Trail.lits M :=
            analyzeWeightConflictClause_falsified hw h.validTrail θ hl
          have hv : l.1 ∈ Trail.vars M := by
            simpa [Std.Sat.Literal.negate] using Trail.mem_vars_of_mem_lits hneg
          exact h.subset l.1 hv
        · exact h.db_vars c hc' l hl

/-- Every state reachable from `(.run [] φ)` in `WMEStep` satisfies `ThresholdInv`. -/
theorem thresholdInv_of_wmeReachable {φ : CNF ℕ} {V : List ℕ} {w : Literal ℕ → ℝ} {θ : ℝ}
    (hw : IsPosWeight V.toFinset w) (hV : ∀ c ∈ φ, ∀ l ∈ c, l.1 ∈ V) {S : State}
    (hreach : Relation.ReflTransGen (WMEStep V w θ) (.run [] φ) S) :
    ThresholdInv φ V w θ S := by
  induction hreach with
  | refl => exact ThresholdInv.init hV
  | tail _ hstep ih => exact hstep.inv hw ih

/-- Every running state reachable in `WMEStep` preserves the exact `thresholdWmeSet` of `φ`. -/
theorem thresholdWmeSet_of_wmeReachable {φ : CNF ℕ} {V : List ℕ} {w : Literal ℕ → ℝ} {θ : ℝ}
    (hw : IsPosWeight V.toFinset w) (hV : ∀ c ∈ φ, ∀ l ∈ c, l.1 ∈ V) {M : Trail} {F : CNF ℕ}
    (hreach : Relation.ReflTransGen (WMEStep V w θ) (.run [] φ) (.run M F)) :
    thresholdWmeSet F V.toFinset w θ = thresholdWmeSet φ V.toFinset w θ :=
  thresholdWmeSet_congr (thresholdInv_of_wmeReachable hw hV hreach).models_above

/-- Trail length bound under `ThresholdRunInv`. -/
private theorem ThresholdRunInv.length_le {φ : CNF ℕ} {V : List ℕ} {w : Literal ℕ → ℝ} {θ : ℝ}
    {M : Trail} {F : CNF ℕ} (h : ThresholdRunInv φ V w θ M F) :
    M.length ≤ V.dedup.length := by
  have := List.Nodup.length_le_of_subset h.nodup fun x hx ↦ List.mem_dedup.mpr (h.subset x hx)
  simpa [Trail.vars] using this

/-- Trail measure bound under `ThresholdRunInv`. -/
private theorem ThresholdRunInv.measure_le {φ : CNF ℕ} {V : List ℕ} {w : Literal ℕ → ℝ} {θ : ℝ}
    {M : Trail} {F : CNF ℕ} (h : ThresholdRunInv φ V w θ M F) :
    Trail.measure V.dedup.length M ≤
      V.dedup.length * (V.dedup.length + 1) ^ V.dedup.length :=
  (Trail.measure_le _ M).trans (Nat.mul_le_mul_right _ h.length_le)

/-- Every `WMEBasicStep` strictly lowers `Cslib.Algorithms.Lean.CDCL.rank V`. -/
theorem WMEBasicStep.rank_lt {φ : CNF ℕ} {V : List ℕ} {w : Literal ℕ → ℝ} {θ : ℝ}
    (hw : IsPosWeight V.toFinset w) {S S' : State}
    (hstep : WMEBasicStep V w θ S S') (h : ThresholdInv φ V w θ S) :
    rank V S' < rank V S := by
  have h' := WMEStep.inv hw (.inl hstep) h
  cases hstep with
  | fail =>
    have := ThresholdRunInv.measure_le (show ThresholdRunInv _ _ _ _ _ _ from h)
    simp only [rank]
    omega
  | weightFail =>
    have := ThresholdRunInv.measure_le (show ThresholdRunInv _ _ _ _ _ _ from h)
    simp only [rank]
    omega
  | @unitPropagate M F c l _ _ _ _ =>
    have := ThresholdRunInv.measure_le (show ThresholdRunInv _ _ _ _ _ _ from h')
    have := Trail.measure_lt_cons V.dedup.length ⟨l, false⟩ M
    simp only [rank]
    omega
  | @decide M F l _ _ =>
    have := ThresholdRunInv.measure_le (show ThresholdRunInv _ _ _ _ _ _ from h')
    have := Trail.measure_lt_cons V.dedup.length ⟨l, true⟩ M
    simp only [rank]
    omega
  | @backjump N M₀ F d c C l _ _ _ _ _ _ _ =>
    have hlen := (show ThresholdRunInv _ _ _ _ _ _ from h).length_le
    have hle' := ThresholdRunInv.measure_le (show ThresholdRunInv _ _ _ _ _ _ from h')
    set n := V.dedup.length with hn
    simp only [List.length_append, List.length_cons] at hlen
    have hle := Trail.measure_append_le n N (⟨d, true⟩ :: M₀)
    simp only [Trail.measure, Trail.level_cons, ite_true, Bool.false_eq_true, ite_false,
      Nat.add_zero] at hle hle' ⊢
    have hlev := Trail.level_le_length M₀
    have hpow : (n + 1) ^ (n - Trail.level M₀) =
        (n + 1) * (n + 1) ^ (n - (Trail.level M₀ + 1)) := by
      rw [← pow_succ']
      exact congrArg ((n + 1) ^ ·) (by omega)
    have : (N.length + 1) * (n + 1) ^ (n - (Trail.level M₀ + 1)) <
        (n + 1) * (n + 1) ^ (n - (Trail.level M₀ + 1)) :=
      Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))
    have hlt : Trail.measure n (N ++ ⟨d, true⟩ :: M₀) <
        Trail.measure n M₀ + (n + 1) ^ (n - Trail.level M₀) := by
      nlinarith
    simp only [rank, ← hn, Trail.measure, Bool.false_eq_true, ite_false, Nat.add_zero]
    omega

/-- **Termination of Weight-Aware CDCL basic steps**: there is no infinite sequence of
`WMEBasicStep` moves from the initial state (lifting `Cslib.Algorithms.Lean.CDCL.rank`). -/
theorem wellFounded_wmeBasicStep {φ : CNF ℕ} {V : List ℕ} {w : Literal ℕ → ℝ} {θ : ℝ}
    (hw : IsPosWeight V.toFinset w) (hV : ∀ c ∈ φ, ∀ l ∈ c, l.1 ∈ V) :
    WellFounded fun S' S ↦
      Relation.ReflTransGen (WMEStep V w θ) (.run [] φ) S ∧ WMEBasicStep V w θ S S' :=
  Subrelation.wf (r := InvImage (· < ·) (rank V))
    (fun ⟨hreach, hstep⟩ ↦ hstep.rank_lt hw (thresholdInv_of_wmeReachable hw hV hreach))
    (InvImage.wf _ wellFounded_lt)

/-! ### Algorithm 4: Residual-Aware Backtracking (`algo:residualbacktrack`, `main.tex:696-729`) -/

/-- State maintained by Algorithm 4 (`Residual-Aware Backtrack(μ, θ)`, `main.tex:714-729`): a
decision-leveled CDCL trail paired with its incrementally maintained partial weight `w(μ)` and
optimistic residual bound `I_max(μ)`. -/
@[ext]
structure ResidualState where
  /-- Current decision-leveled CDCL trail (newest literal first). -/
  trail : Trail
  /-- Incrementally maintained partial assignment weight `w(μ)`. -/
  partialW : ℝ
  /-- Incrementally maintained optimistic residual bound `I_max(μ)`. -/
  residualI : ℝ

namespace ResidualState

/-- Project a `ResidualState` to its underlying `WeightState ℕ`. -/
def toWeightState (st : ResidualState) : WeightState ℕ :=
  ⟨Trail.lits st.trail, st.partialW, st.residualI⟩

/-- The trail of `st.toWeightState` is `Trail.lits st.trail`. -/
@[simp]
theorem toWeightState_trail (st : ResidualState) :
    st.toWeightState.trail = Trail.lits st.trail := by
  rfl

/-- The partial weight of `st.toWeightState` is `st.partialW`. -/
@[simp]
theorem toWeightState_partialW (st : ResidualState) :
    st.toWeightState.partialW = st.partialW := by
  rfl

/-- The residual bound of `st.toWeightState` is `st.residualI`. -/
@[simp]
theorem toWeightState_residualI (st : ResidualState) :
    st.toWeightState.residualI = st.residualI := by
  rfl

/-- Representation invariant for `ResidualState`: the underlying `WeightState` satisfies
Algorithm 1's invariant over `V.toFinset`. -/
def Inv (V : List ℕ) (w : Literal ℕ → ℝ) (st : ResidualState) : Prop :=
  st.toWeightState.Inv V.toFinset w

/-- Characterization of `ResidualState.Inv`. -/
theorem inv_iff {V : List ℕ} {w : Literal ℕ → ℝ} {st : ResidualState} :
    st.Inv V w ↔ st.toWeightState.Inv V.toFinset w := by
  rfl

/-- Validity of `Trail.lits st.trail` extracted from `ResidualState.Inv`. -/
theorem Inv.valid_lits {V : List ℕ} {w : Literal ℕ → ℝ} {st : ResidualState}
    (hinv : st.Inv V w) : IsValidTrail V.toFinset (Trail.lits st.trail) :=
  hinv.valid

/-- Construct a `ResidualState` directly from a CDCL trail via `weightStateOfCDCL`. -/
noncomputable def ofCDCL (V : List ℕ) (w : Literal ℕ → ℝ) (M : Trail) : ResidualState :=
  let ws := weightStateOfCDCL V w M
  ⟨M, ws.partialW, ws.residualI⟩

/-- `ResidualState.ofCDCL` has underlying weight state `weightStateOfCDCL`. -/
theorem toWeightState_ofCDCL (V : List ℕ) (w : Literal ℕ → ℝ) (M : Trail) :
    (ofCDCL V w M).toWeightState = weightStateOfCDCL V w M := by
  ext <;> simp [ofCDCL, toWeightState]

/-- `ResidualState.ofCDCL` satisfies `ResidualState.Inv` whenever `M` is valid. -/
theorem inv_ofCDCL {V : List ℕ} {w : Literal ℕ → ℝ} (hw : IsPosWeight V.toFinset w)
    {M : Trail} (hvalid : IsValidTrail V.toFinset (Trail.lits M)) :
    (ofCDCL V w M).Inv V w := by
  rw [Inv, toWeightState_ofCDCL]
  exact WeightState.inv_of_reachable hw (weightStateOfCDCL_reachable hvalid)

/-- Under `ResidualState.Inv`, `st.partialW * st.residualI` equals `optimisticBound`. -/
theorem Inv.bound_eq {V : List ℕ} {w : Literal ℕ → ℝ} {st : ResidualState}
    (hinv : st.Inv V w) :
    st.partialW * st.residualI = optimisticBound V.toFinset w (Trail.lits st.trail) :=
  hinv.bound_eq_optimisticBound

/-- Popping the head entry `e` from `e :: rest` updates `(partialW, residualI)` consistently
with `WeightState.Inv` (`main.tex:720-722`). -/
theorem inv_pop {V : List ℕ} {w : Literal ℕ → ℝ} (hw : IsPosWeight V.toFinset w)
    {e : Entry} {rest : Trail} {pw ri : ℝ}
    (hinv : (⟨e :: rest, pw, ri⟩ : ResidualState).Inv V w) :
    (⟨rest, pw / w e.lit, ri * bestLitWeight w e.lit⟩ : ResidualState).Inv V w := by
  have hun := hinv.unassign hw (l := e.lit)
    (by simp [toWeightState, Trail.lits])
  have heq : (Trail.lits (e :: rest)).erase e.lit = Trail.lits rest := by
    simp [Trail.lits]
  refine ⟨?_, ?_, ?_⟩
  · simpa only [toWeightState, WeightState.unassign_trail, heq] using hun.valid
  · simpa only [toWeightState, WeightState.unassign_partialW, WeightState.unassign_trail, heq]
      using hun.partialW_eq
  · simpa only [toWeightState, WeightState.unassign_residualI, WeightState.unassign_trail, heq]
      using hun.residualI_eq

end ResidualState

/-- Structurally recursive loop implementing Algorithm 4 (`algo:residualbacktrack`,
`main.tex:714-729`). -/
noncomputable def residualAwareBacktrackGo (w : Literal ℕ → ℝ) (θ : ℝ) :
    Trail → ℝ → ℝ → ResidualState
  | [], pw, ri => ⟨[], pw, ri⟩
  | e :: rest, pw, ri =>
    if 0 < Trail.level (e :: rest) then
      let pw' := pw / w e.lit
      let ri' := ri * bestLitWeight w e.lit
      @ite _ (θ < pw' * ri') (Classical.propDecidable _) ⟨rest, pw', ri'⟩
        (residualAwareBacktrackGo w θ rest pw' ri')
    else
      ⟨e :: rest, pw, ri⟩

/-- **Algorithm 4 (`Residual-Aware Backtrack(μ, θ)`, `algo:residualbacktrack`,
`main.tex:714-729`)**: repeatedly pops the newest literal while the trail contains a literal at
decision level `> 0` (`0 < Trail.level`), incrementally updating `w(μ)` and `I_max(μ)`, and stops
as soon as `w(μ) · I_max(μ) > θ` or decision level `0` is reached. -/
noncomputable def residualAwareBacktrack (w : Literal ℕ → ℝ) (θ : ℝ)
    (st : ResidualState) : ResidualState :=
  residualAwareBacktrackGo w θ st.trail st.partialW st.residualI

/-- Base case of `residualAwareBacktrack` on the empty trail. -/
@[simp]
theorem residualAwareBacktrack_nil (w : Literal ℕ → ℝ) (θ : ℝ) (pw ri : ℝ) :
    residualAwareBacktrack w θ ⟨[], pw, ri⟩ = ⟨[], pw, ri⟩ := by
  rfl

/-- `residualAwareBacktrack` stops immediately on any trail at decision level `0`. -/
theorem residualAwareBacktrack_of_level_zero (w : Literal ℕ → ℝ) (θ : ℝ) (st : ResidualState)
    (hlev : Trail.level st.trail = 0) :
    residualAwareBacktrack w θ st = st := by
  rcases st with ⟨M, pw, ri⟩
  cases M with
  | nil => rfl
  | cons e rest =>
    simp only [residualAwareBacktrack, residualAwareBacktrackGo, hlev, lt_self_iff_false,
      ↓reduceIte]

/-- One step of `residualAwareBacktrack` when `0 < Trail.level (e :: rest)` and popping `e`
raises the bound strictly above `θ`. -/
theorem residualAwareBacktrack_cons_stop (w : Literal ℕ → ℝ) (θ : ℝ) (e : Entry) (rest : Trail)
    (pw ri : ℝ) (hlev : 0 < Trail.level (e :: rest))
    (hgt : θ < (pw / w e.lit) * (ri * bestLitWeight w e.lit)) :
    residualAwareBacktrack w θ ⟨e :: rest, pw, ri⟩ =
      ⟨rest, pw / w e.lit, ri * bestLitWeight w e.lit⟩ := by
  simp only [residualAwareBacktrack, residualAwareBacktrackGo, hlev, hgt, ↓reduceIte]

/-- One step of `residualAwareBacktrack` when `0 < Trail.level (e :: rest)` and popping `e`
leaves the bound at or below `θ`. -/
theorem residualAwareBacktrack_cons_step (w : Literal ℕ → ℝ) (θ : ℝ) (e : Entry) (rest : Trail)
    (pw ri : ℝ) (hlev : 0 < Trail.level (e :: rest))
    (hle : ¬(θ < (pw / w e.lit) * (ri * bestLitWeight w e.lit))) :
    residualAwareBacktrack w θ ⟨e :: rest, pw, ri⟩ =
      residualAwareBacktrack w θ ⟨rest, pw / w e.lit, ri * bestLitWeight w e.lit⟩ := by
  simp only [residualAwareBacktrack, residualAwareBacktrackGo, hlev, hle, ↓reduceIte]

/-- Core recursive specification of Algorithm 4 (`residualAwareBacktrack`):
preserves `ResidualState.Inv`, returns a suffix `res.trail` of `st.trail`, every strictly deeper
proper intermediate trail between `st.trail` and `res.trail` has `optimisticBound ≤ θ`, and
either `θ < res.partialW * res.residualI` (with a popped witness immediately above `res`) or
`Trail.level res.trail = 0` (with `res.partialW * res.residualI ≤ θ` whenever the input satisfied
`st.partialW * st.residualI ≤ θ`). -/
private theorem residualAwareBacktrack_core {V : List ℕ} {w : Literal ℕ → ℝ}
    (hw : IsPosWeight V.toFinset w) (θ : ℝ) :
    ∀ (M : Trail) (pw ri : ℝ),
      let st : ResidualState := ⟨M, pw, ri⟩
      st.Inv V w →
      let res := residualAwareBacktrack w θ st
      res.Inv V w ∧
        (∃ dropped : Trail, M = dropped ++ res.trail) ∧
        (∀ pref₁ pref₂ : Trail, pref₂ ≠ [] → M = pref₁ ++ pref₂ ++ res.trail →
            (pref₁ ≠ [] ∨ pw * ri ≤ θ) →
            optimisticBound V.toFinset w (Trail.lits (pref₂ ++ res.trail)) ≤ θ) ∧
        (pw * ri ≤ θ →
          (θ < res.partialW * res.residualI ∧
            ∃ (dropped : Trail) (d : Entry), M = dropped ++ d :: res.trail ∧
              optimisticBound V.toFinset w (Trail.lits (d :: res.trail)) ≤ θ) ∨
          (Trail.level res.trail = 0 ∧ res.partialW * res.residualI ≤ θ))
  | [], pw, ri, hinv => by
    refine ⟨hinv, ⟨[], rfl⟩, ?_, fun hle ↦ Or.inr ⟨rfl, hle⟩⟩
    intro pref₁ pref₂ hne heq _
    have hlen := congrArg List.length heq
    simp only [List.length_nil, List.length_append] at hlen
    exact absurd (List.eq_nil_of_length_eq_zero (by omega)) hne
  | e :: rest, pw, ri, hinv => by
    by_cases hlev : 0 < Trail.level (e :: rest)
    · have hinv' : (⟨rest, pw / w e.lit, ri * bestLitWeight w e.lit⟩ : ResidualState).Inv V w :=
        ResidualState.inv_pop hw hinv
      by_cases hgt : θ < (pw / w e.lit) * (ri * bestLitWeight w e.lit)
      · rw [residualAwareBacktrack_cons_stop w θ e rest pw ri hlev hgt]
        refine ⟨hinv', ⟨[e], rfl⟩, ?_, fun hle ↦ Or.inl ⟨hgt, [], e, rfl, ?_⟩⟩
        · intro pref₁ pref₂ hne heq hcond
          have hlen := congrArg List.length heq
          simp only [List.length_cons, List.length_append] at hlen
          have hpref2_len : 0 < pref₂.length := List.length_pos_of_ne_nil hne
          have hpref1_nil : pref₁ = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hpref1_nil
          simp only [List.nil_append] at heq
          have hle : pw * ri ≤ θ := hcond.resolve_left (by simp)
          rw [← heq, ← hinv.bound_eq]
          exact hle
        · rw [← hinv.bound_eq]
          exact hle
      · have hle' : (pw / w e.lit) * (ri * bestLitWeight w e.lit) ≤ θ := le_of_not_gt hgt
        rw [residualAwareBacktrack_cons_step w θ e rest pw ri hlev hgt]
        obtain ⟨hres_inv, ⟨dropped, hdrop⟩, hdisc, hstop⟩ :=
          residualAwareBacktrack_core hw θ rest (pw / w e.lit) (ri * bestLitWeight w e.lit) hinv'
        refine ⟨hres_inv, ⟨e :: dropped, congrArg (e :: ·) hdrop⟩, ?_, fun _ ↦ ?_⟩
        · intro pref₁ pref₂ hne heq hcond
          cases pref₁ with
          | nil =>
            simp only [List.nil_append] at heq
            have hle : pw * ri ≤ θ := hcond.resolve_left (by simp)
            rw [← heq, ← hinv.bound_eq]
            exact hle
          | cons e' pref₁' =>
            simp only [List.cons_append] at heq
            obtain ⟨rfl, htail⟩ := List.cons.inj heq
            exact hdisc pref₁' pref₂ hne htail (Or.inr hle')
        · rcases hstop hle' with ⟨hgt_res, dpre, d, hd_eq, hd_le⟩ | ⟨hlev0, hle_res⟩
          · exact Or.inl ⟨hgt_res, e :: dpre, d, congrArg (e :: ·) hd_eq, hd_le⟩
          · exact Or.inr ⟨hlev0, hle_res⟩
    · have hlev0 : Trail.level (e :: rest) = 0 := Nat.eq_zero_of_not_pos hlev
      rw [residualAwareBacktrack_of_level_zero w θ ⟨e :: rest, pw, ri⟩ hlev0]
      refine ⟨hinv, ⟨[], rfl⟩, ?_, fun hle ↦ Or.inr ⟨hlev0, hle⟩⟩
      intro pref₁ pref₂ hne heq _
      have hlen := congrArg List.length heq
      simp only [List.length_cons, List.length_append] at hlen
      exact absurd (List.eq_nil_of_length_eq_zero (by omega)) hne

/-- **Invariant and suffix preservation of Algorithm 4 (`main.tex:701`)**: `residualAwareBacktrack`
preserves the Algorithm 1 invariant and returns a suffix of the input trail. -/
theorem residualAwareBacktrack_inv {V : List ℕ} {w : Literal ℕ → ℝ}
    (hw : IsPosWeight V.toFinset w) (θ : ℝ) {st : ResidualState} (hinv : st.Inv V w) :
    (residualAwareBacktrack w θ st).Inv V w ∧
      ∃ dropped : Trail, st.trail = dropped ++ (residualAwareBacktrack w θ st).trail := by
  rcases st with ⟨M, pw, ri⟩
  have h := residualAwareBacktrack_core hw θ M pw ri hinv
  exact ⟨h.1, h.2.1⟩

/-- **Soundness of skipping discarded branches in Algorithm 4 (`main.tex:701-702`)**: every
intermediate trail strictly deeper than the returned trail (including the initial trail when
`st.partialW * st.residualI ≤ θ`) has optimistic bound at most `θ`, so no total completion
extending any discarded branch can have weight strictly greater than `θ`. -/
theorem residualAwareBacktrack_discarded_bound {V : List ℕ} {w : Literal ℕ → ℝ}
    (hw : IsPosWeight V.toFinset w) (θ : ℝ) {st : ResidualState} (hinv : st.Inv V w)
    (hle : st.partialW * st.residualI ≤ θ) {pref₁ pref₂ : Trail} (hne : pref₂ ≠ [])
    (heq : st.trail = pref₁ ++ pref₂ ++ (residualAwareBacktrack w θ st).trail) :
    optimisticBound V.toFinset w (Trail.lits (pref₂ ++ (residualAwareBacktrack w θ st).trail)) ≤
        θ ∧
      ∀ η : ℕ → Bool, Trail.Sat η (pref₂ ++ (residualAwareBacktrack w θ st).trail) →
        totalWeight V.toFinset w η ≤ θ := by
  rcases st with ⟨M, pw, ri⟩
  have hcore := residualAwareBacktrack_core hw θ M pw ri hinv
  have hbound := hcore.2.2.1 pref₁ pref₂ hne heq (Or.inr hle)
  refine ⟨hbound, fun η hη ↦ ?_⟩
  have hsub_valid :
      IsValidTrail V.toFinset
        (Trail.lits (pref₂ ++ (residualAwareBacktrack w θ ⟨M, pw, ri⟩).trail)) := by
    have hsplit : Trail.lits M =
        Trail.lits pref₁ ++
          Trail.lits (pref₂ ++ (residualAwareBacktrack w θ ⟨M, pw, ri⟩).trail) := by
      simpa only [Trail.lits, List.map_append, List.append_assoc] using congrArg Trail.lits heq
    have hM_valid : IsValidTrail V.toFinset (Trail.lits M) := hinv.valid_lits
    rw [hsplit] at hM_valid
    exact hM_valid.of_append_right
  exact (totalWeight_le_optimisticBound hw hsub_valid
    ((extendsTrail_cdclLits_iff η _).mpr hη)).trans hbound

/-- **Stopping characterization of Algorithm 4 (`main.tex:703`)**: starting from a state with
`w(μ) · I_max(μ) ≤ θ`, `residualAwareBacktrack` either stops at a suffix `res` with
`θ < w(res) · I_max(res)` immediately below a popped non-optimal literal `d` (`w(d) < best(d)`),
or backtracks all the way to decision level `0` with `w(res) · I_max(res) ≤ θ`. -/
theorem residualAwareBacktrack_stop_spec {V : List ℕ} {w : Literal ℕ → ℝ}
    (hw : IsPosWeight V.toFinset w) (θ : ℝ) {st : ResidualState} (hinv : st.Inv V w)
    (hle : st.partialW * st.residualI ≤ θ) :
    let res := residualAwareBacktrack w θ st
    (θ < res.partialW * res.residualI ∧
      ∃ (dropped : Trail) (d : Entry), st.trail = dropped ++ d :: res.trail ∧
        optimisticBound V.toFinset w (Trail.lits (d :: res.trail)) ≤ θ ∧
        w d.lit < bestLitWeight w d.lit) ∨
    (Trail.level res.trail = 0 ∧ res.partialW * res.residualI ≤ θ) := by
  rcases st with ⟨M, pw, ri⟩
  have hcore := residualAwareBacktrack_core hw θ M pw ri hinv
  rcases hcore.2.2.2 hle with ⟨hgt, dropped, d, hd_eq, hd_le⟩ | hzero
  · refine Or.inl ⟨hgt, dropped, d, hd_eq, hd_le, ?_⟩
    have hvalid_d :
        IsValidTrail V.toFinset
          (d.lit :: Trail.lits (residualAwareBacktrack w θ ⟨M, pw, ri⟩).trail) := by
      have hsplit : Trail.lits M =
          Trail.lits dropped ++
            (d.lit :: Trail.lits (residualAwareBacktrack w θ ⟨M, pw, ri⟩).trail) := by
        simpa only [Trail.lits, List.map_append, List.map_cons] using congrArg Trail.lits hd_eq
      have hM_valid : IsValidTrail V.toFinset (Trail.lits M) := hinv.valid_lits
      rw [hsplit] at hM_valid
      exact hM_valid.of_append_right
    obtain ⟨hdlv, hdnot, _⟩ := isValidTrail_cons_iff.mp hvalid_d
    have hlt : optimisticBound V.toFinset w
        (d.lit :: Trail.lits (residualAwareBacktrack w θ ⟨M, pw, ri⟩).trail) <
        optimisticBound V.toFinset w
          (Trail.lits (residualAwareBacktrack w θ ⟨M, pw, ri⟩).trail) := by
      rw [← hcore.1.bound_eq]
      exact lt_of_le_of_lt (by simpa only [Trail.lits, List.map_cons] using hd_le) hgt
    exact weight_lt_bestLitWeight_of_optimisticBound_lt hw hdlv hdnot hlt
  · exact Or.inr hzero

/-- **Termination soundness of Algorithm 4 (`main.tex:703`)**: if `st` comes from an entailed CDCL
trail (`Trail.Entailed φ st.trail`) and `residualAwareBacktrack` returns a decision-level-0 trail
whose optimistic bound is still `≤ θ`, then no model of `φ` can achieve weight strictly greater
than `θ`, so top-`k` enumeration may safely terminate. -/
theorem residualAwareBacktrack_termination_sound {φ : CNF ℕ} {V : List ℕ} {w : Literal ℕ → ℝ}
    (hw : IsPosWeight V.toFinset w) (θ : ℝ) {st : ResidualState} (hinv : st.Inv V w)
    (hent : Trail.Entailed φ st.trail)
    (hlev0 : Trail.level (residualAwareBacktrack w θ st).trail = 0)
    (hle : (residualAwareBacktrack w θ st).partialW *
      (residualAwareBacktrack w θ st).residualI ≤ θ) :
    ∀ η : ℕ → Bool, φ.eval η = true → totalWeight V.toFinset w η ≤ θ := by
  obtain ⟨hres_inv, dropped, hdrop⟩ := residualAwareBacktrack_inv hw θ hinv
  have hent_res : Trail.Entailed φ (residualAwareBacktrack w θ st).trail :=
    Trail.entailed_append (hdrop ▸ hent)
  have hnodec : ∀ e ∈ (residualAwareBacktrack w θ st).trail, e.decision = false := by
    intro e he
    by_contra hne
    have htrue : e.decision = true := Bool.eq_true_of_not_eq_false hne
    have hmem : e ∈ (residualAwareBacktrack w θ st).trail.filter Entry.decision :=
      List.mem_filter.mpr ⟨he, htrue⟩
    have hpos : 0 < Trail.level (residualAwareBacktrack w θ st).trail :=
      List.length_pos_of_mem hmem
    omega
  intro η hφ
  have hsat : Trail.Sat η (residualAwareBacktrack w θ st).trail :=
    Trail.sat_of_entailed hent_res hφ fun l hl ↦ by simpa using hnodec _ hl
  have hub := totalWeight_le_optimisticBound hw hres_inv.valid_lits
    ((extendsTrail_cdclLits_iff η _).mpr hsat)
  rw [← hres_inv.bound_eq] at hub
  exact hub.trans hle

/-! ### Section 4.2: Explicit Model Blocking via `Trail.decisionClause` (`main.tex:956-960`) -/

/-- Any assignment satisfying the trail `M` falsifies the explicit blocking clause
`Trail.decisionClause M` (the negation of all decision literals of `M`, `main.tex:958`). -/
theorem decisionClause_falsified_of_sat {M : Trail} {η : ℕ → Bool} (hM : Trail.Sat η M) :
    (Trail.decisionClause M).eval η = false := by
  rw [Bool.eq_false_iff, ne_eq, Clause.eval_eq_true_iff]
  rintro ⟨l, hl, hη⟩
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hl
  have heM : e ∈ M := (List.mem_filter.mp he).1
  have hlM : e.lit ∈ Trail.lits M := List.mem_map.mpr ⟨e, heM, rfl⟩
  have heval : Literal.eval η e.lit = true := hM e.lit hlM
  have hneg : Literal.eval η e.lit.negate = true := (Literal.eval_eq_true_iff η _).mpr hη
  rw [Literal.eval_negate, heval] at hneg
  simp at hneg

/-- For any entailed CDCL trail `M`, every model `η` of `φ` that disagrees with `M` satisfies
the explicit blocking clause `Trail.decisionClause M` (`main.tex:958`). Thus adding
`Trail.decisionClause M` excludes only the models extending `M`. -/
theorem decisionClause_eval_of_entailed {φ : CNF ℕ} {M : Trail} (hent : Trail.Entailed φ M)
    {η : ℕ → Bool} (hφ : φ.eval η = true) (hnot : ¬Trail.Sat η M) :
    (Trail.decisionClause M).eval η = true := by
  by_contra hfalse
  have hdec : ∀ l : Literal ℕ, (⟨l, true⟩ : Entry) ∈ M → Literal.eval η l = true := by
    intro l hl
    by_contra hlfalse
    have hneg_mem : l.negate ∈ Trail.decisionClause M :=
      List.mem_map.mpr ⟨⟨l, true⟩, List.mem_filter.mpr ⟨hl, rfl⟩, rfl⟩
    have hneg_true : Literal.eval η l.negate = true := by
      rw [Literal.eval_negate, Bool.eq_false_iff.mpr hlfalse]
      rfl
    have hclause_true : (Trail.decisionClause M).eval η = true :=
      (Clause.eval_eq_true_iff η _).mpr
        ⟨l.negate, hneg_mem, (Literal.eval_eq_true_iff η _).mp hneg_true⟩
    exact hfalse hclause_true
  exact hnot (Trail.sat_of_entailed hent hφ hdec)

end Papers.arxiv_2603_10236
