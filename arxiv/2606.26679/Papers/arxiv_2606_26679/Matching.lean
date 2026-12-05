module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Berglund, Brink van der Merwe,
   Sicheol Sung, "Efficient Regex Matching with Sparse Counting-Sets", arXiv:2606.26679,
   https://arxiv.org/abs/2606.26679, DOI: https://doi.org/10.4204/EPTCS.446.2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_26679.PositionCAEquiv
public import Papers.arxiv_2606_26679.SparseEquiv

import Mathlib.Tactic.Linarith

/-!
# Counter Configurations and Algorithm 1

This module formalizes Definitions 7–8 (`main.tex:849-870`), Algorithm 1 (`alg:counting-set`,
`main.tex:931-993`) for both standard and sparse counting-sets in `Cslib.Algorithms.Lean.TimeM ℕ`,
and the exact super-configuration representation invariant for standard Algorithm 1 on
`positionCA B r`.

## Main definitions

- `CConfig`, `CConfig.RepresentsSuperConfig`, `CConfig.StepRel`: counter configurations and their
  correspondence with super-configurations (`main.tex:849-870`).
- `stepCConfigM`, `runCConfigM`, `acceptsCConfigM`, `matchCountingSetM`, `matchSparseCountingSetM`:
  computable `TimeM ℕ`-instrumented Algorithm 1 with standard and sparse counting-sets
  (`main.tex:931-993`, `1016-1019`).
- `CConfigInv`: structural well-formedness and sparsity invariant across steps of Algorithm 1.

## Main results

- `runCConfigM_standard_represents`: Algorithm 1 with standard counting-sets faithfully tracks
  `(positionCA B r).superRun w` for every flat c-regex `r` (`main.tex:916`).
- `matchCountingSetM_ret_iff`: `(matchCountingSetM B r w).ret = true ↔ w ∈ r.language B`.
-/

public section

namespace Papers.arxiv_2606_26679

open Cslib Cslib.Automata Cslib.Algorithms.Lean CRegex

universe u v

/-! ### Counter Configurations (Definitions 7–8, `main.tex:849-870`) -/

/-- A *counter configuration* (c-config) mapping each state `q` to an optional counting-set
(`main.tex:849-854`, `872-875`). -/
abbrev CConfig (Q : Type*) := Q → Option CountingSet

namespace CConfig

variable {A : Type u} {P : Type v} {B : EffectiveBooleanAlgebra A P} {Q : Type*} {C : Type*}

/-- Partial super-configuration representation allowing empty counting-set lists before the
end-of-step pruning of Algorithm 1 Line 984. -/
@[expose]
def RepresentsPartial (M : CounterAutomaton B Q C) (f : CConfig Q)
    (S : CounterAutomaton.SuperConfig Q C) : Prop :=
  ∀ q : Q, ∀ α : Assign C,
    (q, α) ∈ S ↔
      ∃ s : CountingSet, f q = some s ∧ s.list ≠ [] ∧
        (∀ c : C, M.InScope c q → α c ∈ s.repSet) ∧
        (∀ c : C, ¬ M.InScope c q → α c = 0)

/-- Full super-configuration representation (**Definition 7**, `main.tex:849-854`): `f` represents
`S` and every defined entry `f q = some s` is non-empty (`s.list ≠ []`). -/
@[expose]
def RepresentsSuperConfig (M : CounterAutomaton B Q C) (f : CConfig Q)
    (S : CounterAutomaton.SuperConfig Q C) : Prop :=
  RepresentsPartial M f S ∧ ∀ q s, f q = some s → s.list ≠ []

/-- Counter-configuration transition relation `f ⇒_w g` (**Definition 8**, `main.tex:866-870`). -/
@[expose]
def StepRel (M : CounterAutomaton B Q C) (f : CConfig Q) (w : List A) (g : CConfig Q) : Prop :=
  ∃ S T : CounterAutomaton.SuperConfig Q C,
    M.superRun w S = T ∧ RepresentsSuperConfig M f S ∧ RepresentsSuperConfig M g T

/-- Drop states whose counting-set list has become empty (Algorithm 1 Line 984). -/
@[expose]
def prune (g : CConfig Q) : CConfig Q :=
  fun q ↦ match g q with
    | none => none
    | some s => if s.list.isEmpty then none else some s

theorem prune_none {g : CConfig Q} {q : Q} (h : g q = none) : prune g q = none := by
  simp [prune, h]

theorem prune_some {g : CConfig Q} {q : Q} {s : CountingSet} (h : g q = some s) :
    prune g q = if s.list.isEmpty then none else some s := by
  simp [prune, h]

theorem prune_representsSuperConfig {M : CounterAutomaton B Q C} {g : CConfig Q}
    {S : CounterAutomaton.SuperConfig Q C}
    (hrep : RepresentsPartial M g S) :
    RepresentsSuperConfig M (prune g) S := by
  refine ⟨fun q α ↦ ?_, fun q s hq ↦ ?_⟩
  · rw [hrep q α]
    constructor
    · rintro ⟨s, hgs, hne, hin, hout⟩
      have hfalse : s.list.isEmpty = false := by
        cases hl : s.list with
        | nil => exact absurd hl hne
        | cons _ _ => rfl
      exact ⟨s, by simp [prune, hgs, hfalse], hne, hin, hout⟩
    · rintro ⟨s, hps, hne, hin, hout⟩
      dsimp only [prune] at hps
      cases hgq : g q with
      | none => simp [hgq] at hps
      | some s' =>
        simp only [hgq] at hps
        split_ifs at hps with hemp
        injection hps with hss'
        subst hss'
        exact ⟨s', rfl, hne, hin, hout⟩
  · dsimp only [prune] at hq
    cases hgq : g q with
    | none => simp [hgq] at hq
    | some s' =>
      simp only [hgq] at hq
      split_ifs at hq with hemp
      injection hq with hss'
      subst hss'
      intro hnil
      simp [hnil] at hemp

end CConfig

/-! ### Computable Algorithm 1 in `TimeM ℕ` (`main.tex:931-993`, `1016-1019`) -/

section Algorithm1

variable {A : Type u} {P : Type v}

/-- Initial counter configuration `{ q_init : (0, ⟨0⟩, 0, 0) }` (Algorithm 1 Line 944). -/
@[expose]
def initCConfig (r : CRegex P) : CConfig (PosState r)
  | none => some (CountingSet.init 0 0)
  | some _ => none

/-- Effective counter operation `θ' = θ(c(q))` if `c(q) ≠ ⊥`, else `inact`
(Algorithm 1 Line 950). -/
@[expose]
def transOp (r : CRegex P) (t : Transition (PosState r) P (CounterVar r)) : CounterOp :=
  match t.dst.bind (owner r) with
  | none => .inact
  | some c => t.action c

theorem transOp_of_none {r : CRegex P} {t : Transition (PosState r) P (CounterVar r)}
    (h : t.dst.bind (owner r) = none) : transOp r t = .inact := by simp [transOp, h]
theorem transOp_of_some {r : CRegex P} {t : Transition (PosState r) P (CounterVar r)}
    {c : CounterVar r} (h : t.dst.bind (owner r) = some c) : transOp r t = t.action c := by
  simp [transOp, h]

/-- Whether a counter operation belongs to `{nop, inc}` (Algorithm 1 Lines 952, 954, 972). -/
@[expose]
def isCopyOp : CounterOp → Bool
  | .nop => true
  | .inc => true
  | _ => false

@[simp] theorem isCopyOp_nop : isCopyOp .nop = true := rfl
@[simp] theorem isCopyOp_inc : isCopyOp .inc = true := rfl
@[simp] theorem isCopyOp_reset : isCopyOp .reset = false := rfl
@[simp] theorem isCopyOp_inact : isCopyOp .inact = false := rfl
theorem isCopyOp_eq_true_iff {op : CounterOp} : isCopyOp op = true ↔ op = .nop ∨ op = .inc := by
  cases op <;> simp [isCopyOp]

/-- Guard and character predicate test of Algorithm 1 Line 952 for transition `t`. -/
@[expose]
def isActiveTrans (B : EffectiveBooleanAlgebra A P) [∀ σ, DecidablePred (· ∈ B.denote σ)]
    (r : CRegex P) (f : CConfig (PosState r)) (a : A)
    (t : Transition (PosState r) P (CounterVar r)) : Bool :=
  match f t.src with
  | none => false
  | some s => decide (a ∈ B.denote t.pred) && (isCopyOp (transOp r t) || s.check)

theorem isActiveTrans_none {B : EffectiveBooleanAlgebra A P}
    [∀ σ, DecidablePred (· ∈ B.denote σ)] {r : CRegex P} {f : CConfig (PosState r)} {a : A}
    {t : Transition (PosState r) P (CounterVar r)} (h : f t.src = none) :
    isActiveTrans B r f a t = false := by simp [isActiveTrans, h]

theorem isActiveTrans_some {B : EffectiveBooleanAlgebra A P}
    [∀ σ, DecidablePred (· ∈ B.denote σ)] {r : CRegex P} {f : CConfig (PosState r)} {a : A}
    {t : Transition (PosState r) P (CounterVar r)} {s : CountingSet} (h : f t.src = some s) :
    isActiveTrans B r f a t =
      (decide (a ∈ B.denote t.pred) && (isCopyOp (transOp r t) || s.check)) := by
  simp [isActiveTrans, h]

theorem isActiveTrans_pred_of_true {B : EffectiveBooleanAlgebra A P}
    [∀ σ, DecidablePred (· ∈ B.denote σ)] {r : CRegex P} {f : CConfig (PosState r)} {a : A}
    {t : Transition (PosState r) P (CounterVar r)} (h : isActiveTrans B r f a t = true) :
    a ∈ B.denote t.pred := by
  dsimp only [isActiveTrans] at h
  cases hfs : f t.src with
  | none => simp [hfs] at h
  | some _ => simp only [hfs, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1

/-- Merge `s` into an existing optional counting-set entry `cur` (Algorithm 1 Line 980). -/
@[expose]
def mergeIntoM (useSparse : Bool) (cur : Option CountingSet) (s : CountingSet) :
    TimeM ℕ CountingSet :=
  match cur with
  | none => pure s
  | some c => if useSparse then c.sparseMergeM s else c.mergeM s

@[simp] theorem mergeIntoM_none (useSparse : Bool) (s : CountingSet) :
    mergeIntoM useSparse none s = pure s := rfl
@[simp] theorem mergeIntoM_some_false (c s : CountingSet) :
    mergeIntoM false (some c) s = c.mergeM s := rfl
@[simp] theorem mergeIntoM_some_true (c s : CountingSet) :
    mergeIntoM true (some c) s = c.sparseMergeM s := rfl

/-- Execute a single active transition update on `g` (Algorithm 1 Lines 963–981), charging
replication cost when `reps t.src > 1`, `O(1)` for `reset`/`nop`/`inc`, and the exact `TimeM ℕ`
cost of `mergeM` or `sparseMergeM`. -/
@[expose]
def applyTransM (useSparse : Bool) (r : CRegex P) (f : CConfig (PosState r))
    (reps : PosState r → ℕ) (g : CConfig (PosState r))
    (t : Transition (PosState r) P (CounterVar r)) : TimeM ℕ (CConfig (PosState r)) :=
  match t.dst.bind (owner r) with
  | none => do
    TimeM.tick 1
    pure (Function.update g t.dst (some (CountingSet.init 0 0)))
  | some c =>
    match t.action c with
    | .reset => do
      TimeM.tick 1
      let next : CountingSet :=
        match g t.dst with
        | none => (CountingSet.init (effLow r c) (effHigh r c)).inc
        | some cur => if useSparse then cur.sparseAddOne else cur.addOne
      pure (Function.update g t.dst (some next))
    | .nop =>
      match f t.src with
      | none => do TimeM.tick 1; pure g
      | some s₀ => do
        TimeM.tick (if reps t.src > 1 then s₀.list.length + 1 else 1)
        TimeM.tick 1
        let merged ← mergeIntoM useSparse (g t.dst) s₀
        pure (Function.update g t.dst (some merged))
    | .inc =>
      match f t.src with
      | none => do TimeM.tick 1; pure g
      | some s₀ => do
        TimeM.tick (if reps t.src > 1 then s₀.list.length + 1 else 1)
        TimeM.tick 1
        let merged ← mergeIntoM useSparse (g t.dst) s₀.inc
        pure (Function.update g t.dst (some merged))
    | .inact => do
      TimeM.tick 1
      pure g

theorem applyTransM_of_none (useSparse : Bool) (r : CRegex P) (f : CConfig (PosState r))
    (reps : PosState r → ℕ) (g : CConfig (PosState r))
    {t : Transition (PosState r) P (CounterVar r)} (hdst : t.dst.bind (owner r) = none) :
    applyTransM useSparse r f reps g t =
      (do TimeM.tick 1; pure (Function.update g t.dst (some (CountingSet.init 0 0)))) := by
  simp [applyTransM, hdst]

theorem applyTransM_of_some_inact (useSparse : Bool) (r : CRegex P) (f : CConfig (PosState r))
    (reps : PosState r → ℕ) (g : CConfig (PosState r))
    {t : Transition (PosState r) P (CounterVar r)} {c : CounterVar r}
    (hdst : t.dst.bind (owner r) = some c) (hact : t.action c = .inact) :
    applyTransM useSparse r f reps g t = (do TimeM.tick 1; pure g) := by
  simp [applyTransM, hdst, hact]

theorem applyTransM_of_some_reset (useSparse : Bool) (r : CRegex P) (f : CConfig (PosState r))
    (reps : PosState r → ℕ) (g : CConfig (PosState r))
    {t : Transition (PosState r) P (CounterVar r)} {c : CounterVar r}
    (hdst : t.dst.bind (owner r) = some c) (hact : t.action c = .reset) :
    applyTransM useSparse r f reps g t =
      (do TimeM.tick 1
          let next : CountingSet := match g t.dst with
            | none => (CountingSet.init (effLow r c) (effHigh r c)).inc
            | some cur => if useSparse then cur.sparseAddOne else cur.addOne
          pure (Function.update g t.dst (some next))) := by
  simp [applyTransM, hdst, hact]

theorem applyTransM_of_some_nop (useSparse : Bool) (r : CRegex P) (f : CConfig (PosState r))
    (reps : PosState r → ℕ) (g : CConfig (PosState r))
    {t : Transition (PosState r) P (CounterVar r)} {c : CounterVar r}
    (hdst : t.dst.bind (owner r) = some c) (hact : t.action c = .nop) :
    applyTransM useSparse r f reps g t =
      (match f t.src with
      | none => (do TimeM.tick 1; pure g)
      | some s₀ => (do
        TimeM.tick (if reps t.src > 1 then s₀.list.length + 1 else 1)
        TimeM.tick 1
        let merged ← mergeIntoM useSparse (g t.dst) s₀
        pure (Function.update g t.dst (some merged)))) := by
  simp [applyTransM, hdst, hact]

theorem applyTransM_of_some_inc (useSparse : Bool) (r : CRegex P) (f : CConfig (PosState r))
    (reps : PosState r → ℕ) (g : CConfig (PosState r))
    {t : Transition (PosState r) P (CounterVar r)} {c : CounterVar r}
    (hdst : t.dst.bind (owner r) = some c) (hact : t.action c = .inc) :
    applyTransM useSparse r f reps g t =
      (match f t.src with
      | none => (do TimeM.tick 1; pure g)
      | some s₀ => (do
        TimeM.tick (if reps t.src > 1 then s₀.list.length + 1 else 1)
        TimeM.tick 1
        let merged ← mergeIntoM useSparse (g t.dst) s₀.inc
        pure (Function.update g t.dst (some merged)))) := by
  simp [applyTransM, hdst, hact]

/-- Fold `applyTransM` over a list of active transitions. -/
@[expose]
def applyTransListM (useSparse : Bool) (r : CRegex P) (f : CConfig (PosState r))
    (reps : PosState r → ℕ) :
    CConfig (PosState r) → List (Transition (PosState r) P (CounterVar r)) →
    TimeM ℕ (CConfig (PosState r))
  | g, [] => pure g
  | g, t :: ts => do
    let g' ← applyTransM useSparse r f reps g t
    applyTransListM useSparse r f reps g' ts

@[simp] theorem applyTransListM_nil (useSparse : Bool) (r : CRegex P) (f : CConfig (PosState r))
    (reps : PosState r → ℕ) (g : CConfig (PosState r)) :
    applyTransListM useSparse r f reps g [] = pure g := rfl
@[simp] theorem applyTransListM_cons (useSparse : Bool) (r : CRegex P) (f : CConfig (PosState r))
    (reps : PosState r → ℕ) (g : CConfig (PosState r))
    (t : Transition (PosState r) P (CounterVar r))
    (ts : List (Transition (PosState r) P (CounterVar r))) :
    applyTransListM useSparse r f reps g (t :: ts) =
      (do let g' ← applyTransM useSparse r f reps g t
          applyTransListM useSparse r f reps g' ts) := rfl

/-- Replication counter `replications(p)` computed during the scan of Algorithm 1 Lines 949–960. -/
@[expose]
def replicationCount (r : CRegex P) (active : List (Transition (PosState r) P (CounterVar r)))
    (p : PosState r) : ℕ :=
  (active.filter (fun t ↦ decide (t.src = p) && isCopyOp (transOp r t))).length

theorem replicationCount_eq_count (r : CRegex P)
    (active : List (Transition (PosState r) P (CounterVar r))) (p : PosState r) :
    replicationCount r active p =
      ((active.filter (fun t ↦ isCopyOp (transOp r t))).map Transition.src).count p := by
  unfold replicationCount
  rw [← List.filter_filter]
  induction active.filter (fun t ↦ isCopyOp (transOp r t)) with
  | nil => simp
  | cons t ts ih =>
    simp only [List.filter_cons, List.map_cons, List.count_cons, beq_iff_eq]
    by_cases h : t.src = p <;> simp [h, ih]

/-- One character iteration of Algorithm 1 (Lines 945–985) in `TimeM ℕ`, parameterized by
`useSparse : Bool` (`false` for standard counting-sets, `true` for sparse counting-sets). -/
@[expose]
def stepCConfigM (useSparse : Bool) (B : EffectiveBooleanAlgebra A P)
    [∀ σ, DecidablePred (· ∈ B.denote σ)] (r : CRegex P)
    (f : CConfig (PosState r)) (a : A) : TimeM ℕ (CConfig (PosState r)) := do
  let M := positionCA B r
  TimeM.tick (allPosStateList r).length
  TimeM.tick M.transitions.length
  let active := M.transitions.filter (isActiveTrans B r f a)
  let reps := replicationCount r active
  let g ← applyTransListM useSparse r f reps (fun _ ↦ none) active
  TimeM.tick (allPosStateList r).length
  pure (CConfig.prune g)

theorem stepCConfigM_time (useSparse : Bool) (B : EffectiveBooleanAlgebra A P)
    [∀ σ, DecidablePred (· ∈ B.denote σ)] (r : CRegex P) (f : CConfig (PosState r)) (a : A) :
    let active := (positionCA B r).transitions.filter (isActiveTrans B r f a)
    (stepCConfigM useSparse B r f a).time =
      (allPosStateList r).length + ((positionCA B r).transitions.length +
        ((applyTransListM useSparse r f (replicationCount r active) (fun _ ↦ none) active).time +
          ((allPosStateList r).length + 0))) := by
  simp [stepCConfigM]

theorem stepCConfigM_ret (useSparse : Bool) (B : EffectiveBooleanAlgebra A P)
    [∀ σ, DecidablePred (· ∈ B.denote σ)] (r : CRegex P) (f : CConfig (PosState r)) (a : A) :
    let active := (positionCA B r).transitions.filter (isActiveTrans B r f a)
    (stepCConfigM useSparse B r f a).ret =
      CConfig.prune
        (applyTransListM useSparse r f (replicationCount r active) (fun _ ↦ none) active).ret := by
  simp [stepCConfigM]

/-- Process a string `w : List A` starting from counter configuration `f`. -/
@[expose]
def runCConfigLoopM (useSparse : Bool) (B : EffectiveBooleanAlgebra A P)
    [∀ σ, DecidablePred (· ∈ B.denote σ)] (r : CRegex P) :
    CConfig (PosState r) → List A → TimeM ℕ (CConfig (PosState r))
  | f, [] => pure f
  | f, a :: w => do
    let f' ← stepCConfigM useSparse B r f a
    runCConfigLoopM useSparse B r f' w

@[simp] theorem runCConfigLoopM_nil (useSparse : Bool) (B : EffectiveBooleanAlgebra A P)
    [∀ σ, DecidablePred (· ∈ B.denote σ)] (r : CRegex P) (f : CConfig (PosState r)) :
    runCConfigLoopM useSparse B r f [] = pure f := rfl
@[simp] theorem runCConfigLoopM_cons (useSparse : Bool) (B : EffectiveBooleanAlgebra A P)
    [∀ σ, DecidablePred (· ∈ B.denote σ)] (r : CRegex P) (f : CConfig (PosState r))
    (a : A) (w : List A) :
    runCConfigLoopM useSparse B r f (a :: w) =
      (do let f' ← stepCConfigM useSparse B r f a; runCConfigLoopM useSparse B r f' w) := rfl

/-- Run Algorithm 1 from `initCConfig r` on input word `w`. -/
@[expose]
def runCConfigM (useSparse : Bool) (B : EffectiveBooleanAlgebra A P)
    [∀ σ, DecidablePred (· ∈ B.denote σ)] (r : CRegex P) (w : List A) :
    TimeM ℕ (CConfig (PosState r)) := do
  TimeM.tick 1
  runCConfigLoopM useSparse B r (initCConfig r) w

theorem runCConfigM_time (useSparse : Bool) (B : EffectiveBooleanAlgebra A P)
    [∀ σ, DecidablePred (· ∈ B.denote σ)] (r : CRegex P) (w : List A) :
    (runCConfigM useSparse B r w).time =
      1 + (runCConfigLoopM useSparse B r (initCConfig r) w).time := by
  simp [runCConfigM]

theorem runCConfigM_ret (useSparse : Bool) (B : EffectiveBooleanAlgebra A P)
    [∀ σ, DecidablePred (· ∈ B.denote σ)] (r : CRegex P) (w : List A) :
    (runCConfigM useSparse B r w).ret =
      (runCConfigLoopM useSparse B r (initCConfig r) w).ret := by
  simp [runCConfigM]

/-- Final acceptance check of Algorithm 1 Lines 986–991. -/
@[expose]
def acceptsCConfigM (B : EffectiveBooleanAlgebra A P) (r : CRegex P)
    (f : CConfig (PosState r)) : TimeM ℕ Bool := do
  TimeM.tick (allPosStateList r).length
  pure ((allPosStateList r).any (fun q ↦
    (positionCA B r).isFinalState q &&
      match f q with
      | none => false
      | some s => s.check))

theorem acceptsCConfigM_time (B : EffectiveBooleanAlgebra A P) (r : CRegex P)
    (f : CConfig (PosState r)) :
    (acceptsCConfigM B r f).time = (allPosStateList r).length := by
  simp [acceptsCConfigM]

theorem acceptsCConfigM_ret (B : EffectiveBooleanAlgebra A P) (r : CRegex P)
    (f : CConfig (PosState r)) :
    (acceptsCConfigM B r f).ret = (allPosStateList r).any (fun q ↦
      (positionCA B r).isFinalState q &&
        match f q with | none => false | some s => s.check) := by
  simp [acceptsCConfigM]

/-- Algorithm 1 with standard counting-sets (`main.tex:931-993`). -/
@[expose]
def matchCountingSetM (B : EffectiveBooleanAlgebra A P) [∀ σ, DecidablePred (· ∈ B.denote σ)]
    (r : CRegex P) (w : List A) : TimeM ℕ Bool := do
  let f ← runCConfigM false B r w
  acceptsCConfigM B r f

theorem matchCountingSetM_ret (B : EffectiveBooleanAlgebra A P)
    [∀ σ, DecidablePred (· ∈ B.denote σ)] (r : CRegex P) (w : List A) :
    (matchCountingSetM B r w).ret = (acceptsCConfigM B r (runCConfigM false B r w).ret).ret := by
  simp [matchCountingSetM]

/-- Algorithm 1 with sparse counting-sets (`main.tex:1016-1019`, `1179-1184`). -/
@[expose]
def matchSparseCountingSetM (B : EffectiveBooleanAlgebra A P) [∀ σ, DecidablePred (· ∈ B.denote σ)]
    (r : CRegex P) (w : List A) : TimeM ℕ Bool := do
  let f ← runCConfigM true B r w
  acceptsCConfigM B r f

theorem matchSparseCountingSetM_ret (B : EffectiveBooleanAlgebra A P)
    [∀ σ, DecidablePred (· ∈ B.denote σ)] (r : CRegex P) (w : List A) :
    (matchSparseCountingSetM B r w).ret =
      (acceptsCConfigM B r (runCConfigM true B r w).ret).ret := by
  simp [matchSparseCountingSetM]

/-! ### Structural Invariants of `positionCA B r` and `mergeIntoM` -/

/-- For a flat c-regex `r`, any transition in `positionCA B r` whose destination lies in counter
scope `c` and whose action on `c` is `nop` or `inc` must originate inside the same scope `c`. -/
theorem trans_src_owner_of_copyOp (B : EffectiveBooleanAlgebra A P) {r : CRegex P} (hf : r.IsFlat)
    {t : Transition (PosState r) P (CounterVar r)} (ht : t ∈ (positionCA B r).transitions)
    {c : CounterVar r} (hdst : t.dst.bind (owner r) = some c)
    (hcopy : t.action c = .nop ∨ t.action c = .inc) :
    t.src.bind (owner r) = some c := by
  have hprop := positionCA_transitionProperty B hf t ht c
  have hdst_sc : (positionCA B r).InScope c t.dst :=
    (positionCA_inScope_iff B hf c t.dst).mpr hdst
  by_contra hne
  have hsrc_nsc : ¬ (positionCA B r).InScope c t.src := by
    rw [positionCA_inScope_iff B hf]; exact hne
  have hact : t.action c = .reset := congrArg Prod.snd (hprop.2.1 ⟨hsrc_nsc, hdst_sc⟩)
  rcases hcopy with h | h <;> rw [hact] at h <;> cases h

/-- For any state `q` owned by counter `c`, `1 ≤ effHigh r c`. -/
theorem one_le_effHigh_of_bind_owner {r : CRegex P} {q : PosState r} {c : CounterVar r}
    (hq : q.bind (owner r) = some c) : (1 : ℕ∞) ≤ effHigh r c := by
  cases q with
  | none => simp at hq
  | some v => exact one_le_effHigh_of_owner hq

/-- Structural invariant on c-configs maintained throughout Algorithm 1 (`main.tex:1061-1065`):
every counter-free state stores `init 0 0`, and every state in counter scope `c` stores a
well-formed, positive-valued counting-set with bounds `(effLow r c, effHigh r c)` (and sparse when
`useSparse = true`). -/
@[expose]
def CConfigInv (useSparse : Bool) (r : CRegex P) (f : CConfig (PosState r)) : Prop :=
  ∀ q s, f q = some s →
    match q.bind (owner r) with
    | none => s = CountingSet.init 0 0
    | some c =>
      s.WellFormed ∧ s.PosValues ∧ s.low = effLow r c ∧ s.high = effHigh r c ∧
      (useSparse = true → s.IsSparse)

private abbrev ScopeEntryInv (useSparse : Bool) (r : CRegex P) (c : CounterVar r)
    (s : CountingSet) : Prop :=
  s.WellFormed ∧ s.PosValues ∧ s.low = effLow r c ∧ s.high = effHigh r c ∧
  (useSparse = true → s.IsSparse)

private theorem mergeIntoM_inv {useSparse : Bool} {r : CRegex P} {c : CounterVar r}
    {cur : Option CountingSet} {s : CountingSet}
    (hcur : ∀ s', cur = some s' → ScopeEntryInv useSparse r c s')
    (hs : ScopeEntryInv useSparse r c s) :
    ScopeEntryInv useSparse r c (mergeIntoM useSparse cur s).ret := by
  cases cur with
  | none => exact hs
  | some s' =>
    obtain ⟨hwfc, hposc, hloc, hhic, hspc⟩ := hcur s' rfl
    obtain ⟨hwf, hpos, hlo, hhi, hsp⟩ := hs
    cases useSparse with
    | false =>
      exact ⟨CountingSet.mergeM_wellFormed hwfc hwf (hhic.trans hhi.symm),
        CountingSet.mergeM_posValues hposc hpos,
        (CountingSet.mergeM_low (hloc.trans hlo.symm)).trans hloc,
        (CountingSet.mergeM_high (hhic.trans hhi.symm)).trans hhic,
        fun h ↦ by cases h⟩
    | true =>
      exact ⟨CountingSet.sparseMergeM_wellFormed hwfc hwf (hspc rfl) (hsp rfl)
          (hhic.trans hhi.symm),
        CountingSet.sparseMergeM_posValues hwfc hwf hposc hpos (hspc rfl) (hsp rfl),
        (CountingSet.sparseMergeM_low (hloc.trans hlo.symm)).trans hloc,
        (CountingSet.sparseMergeM_high (hhic.trans hhi.symm)).trans hhic,
        fun _ ↦ CountingSet.sparseMergeM_isSparse hwfc hwf (hspc rfl) (hsp rfl)
          (hhic.trans hhi.symm)⟩

theorem initCConfig_inv (useSparse : Bool) (r : CRegex P) :
    CConfigInv useSparse r (initCConfig r) := by
  intro q s hq
  cases q with
  | none =>
    simp only [initCConfig, Option.some.injEq] at hq
    subst hq; rfl
  | some _ => simp [initCConfig] at hq

theorem applyTransM_inv (useSparse : Bool) (B : EffectiveBooleanAlgebra A P) {r : CRegex P}
    (hf : r.IsFlat) {f g : CConfig (PosState r)} {reps : PosState r → ℕ}
    {t : Transition (PosState r) P (CounterVar r)}
    (ht : t ∈ (positionCA B r).transitions)
    (hinv_f : CConfigInv useSparse r f) (hinv_g : CConfigInv useSparse r g) :
    CConfigInv useSparse r (applyTransM useSparse r f reps g t).ret := by
  intro q s hq
  unfold applyTransM at hq
  cases hdst : t.dst.bind (owner r) with
  | none =>
    simp only [hdst, TimeM.ret_bind, TimeM.ret_pure] at hq
    by_cases heq : q = t.dst
    · subst heq; rw [Function.update_self] at hq; injection hq with hs; subst hs; simp [hdst]
    · rw [Function.update_of_ne heq] at hq; exact hinv_g q s hq
  | some c =>
    simp only [hdst] at hq
    have h1 : (1 : ℕ∞) ≤ effHigh r c := one_le_effHigh_of_bind_owner hdst
    have hg_entry : ∀ s', g t.dst = some s' → ScopeEntryInv useSparse r c s' := fun s' hs' ↦ by
      have h := hinv_g t.dst s' hs'; simp only [hdst] at h; exact h
    cases hact : t.action c with
    | reset =>
      simp only [hact, TimeM.ret_bind, TimeM.ret_pure] at hq
      by_cases heq : q = t.dst
      · subst heq; rw [Function.update_self] at hq; injection hq with hs; subst hs; simp only [hdst]
        cases hcur : g t.dst with
        | none =>
          have hwf0 := CountingSet.init_wellFormed (effLow_le_effHigh r c)
          exact ⟨CountingSet.inc_wellFormed hwf0, CountingSet.inc_posValues hwf0, rfl, rfl,
            fun _ ↦ CountingSet.inc_isSparse (CountingSet.init_isSparse _ _)⟩
        | some cur =>
          obtain ⟨hwf, hpos, hlo, hhi, hsp⟩ := hg_entry cur hcur
          cases useSparse with
          | false =>
            exact ⟨CountingSet.addOne_wellFormed hwf hpos (hhi ▸ h1),
              CountingSet.addOne_posValues hpos, hlo, hhi, fun h ↦ by cases h⟩
          | true =>
            exact ⟨CountingSet.sparseAddOne_wellFormed hwf hpos (hhi ▸ h1),
              CountingSet.sparseAddOne_posValues hpos, hlo, hhi,
              fun _ ↦ CountingSet.sparseAddOne_isSparse hpos (hsp rfl)⟩
      · rw [Function.update_of_ne heq] at hq; exact hinv_g q s hq
    | inact => simp only [hact, TimeM.ret_bind, TimeM.ret_pure] at hq; exact hinv_g q s hq
    | nop =>
      simp only [hact] at hq
      have hsrc := trans_src_owner_of_copyOp B hf ht hdst (Or.inl hact)
      cases hfsrc : f t.src with
      | none => simp only [hfsrc, TimeM.ret_bind, TimeM.ret_pure] at hq; exact hinv_g q s hq
      | some s₀ =>
        simp only [hfsrc, TimeM.ret_bind, TimeM.ret_pure] at hq
        by_cases heq : q = t.dst
        · subst heq; rw [Function.update_self] at hq; injection hq with hs; subst hs
          have hs₀ : ScopeEntryInv useSparse r c s₀ := by
            have h := hinv_f t.src s₀ hfsrc; simp only [hsrc] at h; exact h
          simp only [hdst]; exact mergeIntoM_inv hg_entry hs₀
        · rw [Function.update_of_ne heq] at hq; exact hinv_g q s hq
    | inc =>
      simp only [hact] at hq
      have hsrc := trans_src_owner_of_copyOp B hf ht hdst (Or.inr hact)
      cases hfsrc : f t.src with
      | none => simp only [hfsrc, TimeM.ret_bind, TimeM.ret_pure] at hq; exact hinv_g q s hq
      | some s₀ =>
        simp only [hfsrc, TimeM.ret_bind, TimeM.ret_pure] at hq
        by_cases heq : q = t.dst
        · subst heq; rw [Function.update_self] at hq; injection hq with hs; subst hs
          have hs₀ : ScopeEntryInv useSparse r c s₀ := by
            have h := hinv_f t.src s₀ hfsrc; simp only [hsrc] at h; exact h
          have hs₁ : ScopeEntryInv useSparse r c s₀.inc :=
            ⟨CountingSet.inc_wellFormed hs₀.1, CountingSet.inc_posValues hs₀.1,
              hs₀.2.2.1, hs₀.2.2.2.1, fun hu ↦ CountingSet.inc_isSparse (hs₀.2.2.2.2 hu)⟩
          simp only [hdst]; exact mergeIntoM_inv hg_entry hs₁
        · rw [Function.update_of_ne heq] at hq; exact hinv_g q s hq

theorem applyTransListM_inv (useSparse : Bool) (B : EffectiveBooleanAlgebra A P) {r : CRegex P}
    (hf : r.IsFlat) {f g : CConfig (PosState r)} {reps : PosState r → ℕ}
    {ts : List (Transition (PosState r) P (CounterVar r))}
    (hts : ∀ t ∈ ts, t ∈ (positionCA B r).transitions)
    (hinv_f : CConfigInv useSparse r f) (hinv_g : CConfigInv useSparse r g) :
    CConfigInv useSparse r (applyTransListM useSparse r f reps g ts).ret := by
  induction ts generalizing g with
  | nil => exact hinv_g
  | cons t ts ih =>
    simp only [applyTransListM, TimeM.ret_bind]
    exact ih (fun t' ht' ↦ hts t' (List.mem_cons_of_mem _ ht'))
      (applyTransM_inv useSparse B hf (hts t List.mem_cons_self) hinv_f hinv_g)

theorem prune_inv (useSparse : Bool) {r : CRegex P} {g : CConfig (PosState r)}
    (hinv : CConfigInv useSparse r g) : CConfigInv useSparse r (CConfig.prune g) := by
  intro q s hq
  dsimp only [CConfig.prune] at hq
  cases hg : g q with
  | none => simp [hg] at hq
  | some s' =>
    simp only [hg] at hq
    split_ifs at hq
    injection hq with hs; subst hs
    exact hinv q s' hg

theorem stepCConfigM_inv (useSparse : Bool) (B : EffectiveBooleanAlgebra A P)
    [∀ σ, DecidablePred (· ∈ B.denote σ)] {r : CRegex P} (hf : r.IsFlat)
    {f : CConfig (PosState r)} (hinv : CConfigInv useSparse r f) (a : A) :
    CConfigInv useSparse r (stepCConfigM useSparse B r f a).ret := by
  simp only [stepCConfigM, TimeM.ret_bind, TimeM.ret_pure]
  refine prune_inv useSparse (applyTransListM_inv useSparse B hf ?_ hinv (fun _ _ h ↦ by cases h))
  intro t ht
  exact (List.mem_filter.mp ht).1

theorem runCConfigLoopM_inv (useSparse : Bool) (B : EffectiveBooleanAlgebra A P)
    [∀ σ, DecidablePred (· ∈ B.denote σ)] {r : CRegex P} (hf : r.IsFlat)
    {f : CConfig (PosState r)} (hinv : CConfigInv useSparse r f) (w : List A) :
    CConfigInv useSparse r (runCConfigLoopM useSparse B r f w).ret := by
  induction w generalizing f with
  | nil => exact hinv
  | cons a w ih =>
    simp only [runCConfigLoopM, TimeM.ret_bind]
    exact ih (stepCConfigM_inv useSparse B hf hinv a)

theorem runCConfigM_inv (useSparse : Bool) (B : EffectiveBooleanAlgebra A P)
    [∀ σ, DecidablePred (· ∈ B.denote σ)] {r : CRegex P} (hf : r.IsFlat) (w : List A) :
    CConfigInv useSparse r (runCConfigM useSparse B r w).ret := by
  simp only [runCConfigM, TimeM.ret_bind]
  exact runCConfigLoopM_inv useSparse B hf (initCConfig_inv useSparse r) w

/-! ### Correctness of Standard Algorithm 1 (`main.tex:916`) -/

/-- Super-configuration contributions from a transition sublist `ts` on character `a`. -/
private def stepSub (B : EffectiveBooleanAlgebra A P) (r : CRegex P) (a : A)
    (S : CounterAutomaton.SuperConfig (PosState r) (CounterVar r))
    (ts : List (Transition (PosState r) P (CounterVar r))) :
    CounterAutomaton.SuperConfig (PosState r) (CounterVar r) :=
  {cfg₂ | ∃ cfg₁ ∈ S, ∃ t ∈ ts,
    t.src = cfg₁.1 ∧ t.dst = cfg₂.1 ∧
    Guard.Satisfies cfg₁.2 t.guard ∧ a ∈ B.denote t.pred ∧
    cfg₂.2 = Action.apply t.action cfg₁.2}

private theorem guard_sat_iff_check (B : EffectiveBooleanAlgebra A P) {r : CRegex P}
    (hf : r.IsFlat) {f : CConfig (PosState r)}
    {S : CounterAutomaton.SuperConfig (PosState r) (CounterVar r)}
    (hinv : CConfigInv false r f) (hrep : CConfig.RepresentsSuperConfig (positionCA B r) f S)
    {t : Transition (PosState r) P (CounterVar r)} (ht : t ∈ (positionCA B r).transitions)
    {s₀ : CountingSet} (hfsrc : f t.src = some s₀)
    (hnotcopy : isCopyOp (transOp r t) = false) :
    s₀.check = true ↔ ∃ α : Assign (CounterVar r), (t.src, α) ∈ S ∧ Guard.Satisfies α t.guard := by
  have hne₀ : s₀.list ≠ [] := hrep.2 t.src s₀ hfsrc
  cases hsrc : t.src.bind (owner r) with
  | none =>
    have hs₀_eq : s₀ = CountingSet.init 0 0 := by simpa [hsrc] using hinv t.src s₀ hfsrc
    have hchk : s₀.check = true := by simp [hs₀_eq, CountingSet.check_init]
    have hgtop : ∀ c, t.guard c = .top := by
      intro c
      have hprop := positionCA_transitionProperty B hf t ht c
      have hns : ¬ (positionCA B r).InScope c t.src := by
        rw [positionCA_inScope_iff B hf]; simp [hsrc]
      by_cases hd : (positionCA B r).InScope c t.dst
      · exact congrArg Prod.fst (hprop.2.1 ⟨hns, hd⟩)
      · exact congrArg Prod.fst (hprop.1 ⟨hns, hd⟩)
    simp only [hchk, true_iff]
    refine ⟨fun _ ↦ 0, ?_, fun c ↦ by simp [hgtop c]⟩
    rw [hrep.1 t.src (fun _ ↦ 0)]
    refine ⟨s₀, hfsrc, hne₀, fun c hc ↦ ?_, fun _ _ ↦ rfl⟩
    rw [positionCA_inScope_iff B hf] at hc
    simp [hsrc] at hc
  | some c₁ =>
    have hs₀ := hinv t.src s₀ hfsrc
    simp only [hsrc] at hs₀
    obtain ⟨hwf₀, _, hlo₀, hhi₀, _⟩ := hs₀
    have hc₁_in : (positionCA B r).InScope c₁ t.src :=
      (positionCA_inScope_iff B hf c₁ t.src).mpr hsrc
    have hg_c₁ : t.guard c₁ = .geLower (effLow r c₁) := by
      have hprop := positionCA_transitionProperty B hf t ht c₁
      by_cases hd : (positionCA B r).InScope c₁ t.dst
      · have hd_own : t.dst.bind (owner r) = some c₁ :=
          (positionCA_inScope_iff B hf c₁ t.dst).mp hd
        rcases hprop.2.2.1 ⟨hc₁_in, hd⟩ with h | h | h
        · have hact : t.action c₁ = .nop := congrArg Prod.snd h
          simp [transOp, hd_own, hact, isCopyOp] at hnotcopy
        · have hact : t.action c₁ = .inc := congrArg Prod.snd h
          simp [transOp, hd_own, hact, isCopyOp] at hnotcopy
        · exact congrArg Prod.fst h
      · exact congrArg Prod.fst (hprop.2.2.2 ⟨hc₁_in, hd⟩)
    have hg_other : ∀ c ≠ c₁, t.guard c = .top := by
      intro c hne
      have hprop := positionCA_transitionProperty B hf t ht c
      have hns : ¬ (positionCA B r).InScope c t.src := by
        rw [positionCA_inScope_iff B hf, hsrc]; exact fun h ↦ hne (Option.some.inj h).symm
      by_cases hd : (positionCA B r).InScope c t.dst
      · exact congrArg Prod.fst (hprop.2.1 ⟨hns, hd⟩)
      · exact congrArg Prod.fst (hprop.1 ⟨hns, hd⟩)
    rw [CountingSet.check_eq_true_iff hwf₀, hlo₀, hhi₀]
    constructor
    · rintro ⟨n, hn, hlo, _⟩
      let α : Assign (CounterVar r) := fun c ↦ if c = c₁ then n else 0
      refine ⟨α, ?_, fun c ↦ ?_⟩
      · rw [hrep.1 t.src α]
        refine ⟨s₀, hfsrc, hne₀, fun c hc ↦ ?_, fun c hc ↦ ?_⟩
        · have hcc : c = c₁ := by
            rw [positionCA_inScope_iff B hf, hsrc] at hc
            exact (Option.some.inj hc).symm
          simp [α, hcc, hn]
        · have hcc : c ≠ c₁ := fun h ↦ hc (h ▸ hc₁_in)
          simp [α, hcc]
      · by_cases hcc : c = c₁
        · subst hcc; simp [α, hg_c₁, hlo]
        · simp [hg_other c hcc]
    · rintro ⟨α, hαS, hsat⟩
      rw [hrep.1 t.src α] at hαS
      obtain ⟨s', hfs', _, hin, _⟩ := hαS
      rw [hfsrc] at hfs'
      injection hfs' with hs'; subst hs'
      have hn : α c₁ ∈ s₀.repSet := hin c₁ hc₁_in
      obtain ⟨x, hx, _, hval⟩ := hn
      refine ⟨α c₁, hin c₁ hc₁_in, ?_, ?_⟩
      · have h := hsat c₁
        rw [hg_c₁, CounterPred.eval_geLower] at h
        exact h
      · rw [hval, ← hhi₀]; exact (hwf₀.2.2 x hx).2

private theorem stepSub_empty_of_not_active (B : EffectiveBooleanAlgebra A P)
    [∀ σ, DecidablePred (· ∈ B.denote σ)] {r : CRegex P} (hf : r.IsFlat)
    {f : CConfig (PosState r)} {S : CounterAutomaton.SuperConfig (PosState r) (CounterVar r)}
    (hinv : CConfigInv false r f) (hrep : CConfig.RepresentsSuperConfig (positionCA B r) f S)
    {a : A} {t : Transition (PosState r) P (CounterVar r)}
    (ht : t ∈ (positionCA B r).transitions)
    (hinact : isActiveTrans B r f a t = false) :
    stepSub B r a S [t] = ∅ := by
  ext ⟨q, β⟩
  change (∃ cfg₁ ∈ S, ∃ t' ∈ [t], t'.src = cfg₁.1 ∧ t'.dst = q ∧
    Guard.Satisfies cfg₁.2 t'.guard ∧ a ∈ B.denote t'.pred ∧
    β = Action.apply t'.action cfg₁.2) ↔ False
  simp only [iff_false, not_exists, not_and]
  rintro ⟨p, α⟩ hS t' ht' hp hq hsat ha hβ
  have htt' : t' = t := List.mem_singleton.mp ht'
  subst t'
  subst hp
  dsimp only [isActiveTrans] at hinact
  cases hfsrc : f t.src with
  | none =>
    rw [hrep.1 t.src α] at hS
    obtain ⟨_, hs, _⟩ := hS
    simp [hfsrc] at hs
  | some s₀ =>
    simp only [hfsrc, ha, decide_true, Bool.true_and, Bool.or_eq_false_iff] at hinact
    have hchk := (guard_sat_iff_check B hf hinv hrep ht hfsrc hinact.1).mpr ⟨α, hS, hsat⟩
    rw [hinact.2] at hchk
    cases hchk

private theorem action_apply_out_of_scope (B : EffectiveBooleanAlgebra A P) {r : CRegex P}
    (hf : r.IsFlat) {t : Transition (PosState r) P (CounterVar r)}
    (ht : t ∈ (positionCA B r).transitions) {α : Assign (CounterVar r)}
    (hα_out : ∀ c, ¬ (positionCA B r).InScope c t.src → α c = 0)
    {c : CounterVar r} (hd : ¬ (positionCA B r).InScope c t.dst) :
    Action.apply t.action α c = 0 := by
  have hprop := positionCA_transitionProperty B hf t ht c
  rw [Action.apply_eval]
  by_cases hs : (positionCA B r).InScope c t.src
  · have hact : t.action c = .inact := congrArg Prod.snd (hprop.2.2.2 ⟨hs, hd⟩)
    simp [hact]
  · have hact : t.action c = .nop := congrArg Prod.snd (hprop.1 ⟨hs, hd⟩)
    simp [hact, hα_out c hs]

private theorem mergeIntoM_standard_iff {cur : Option CountingSet} {s : CountingSet}
    {n : ℕ} :
    ((mergeIntoM false cur s).ret.list ≠ [] ∧ n ∈ (mergeIntoM false cur s).ret.repSet) ↔
      (∃ s', cur = some s' ∧ s'.list ≠ [] ∧ n ∈ s'.repSet) ∨ n ∈ s.repSet := by
  cases cur with
  | none =>
    simp only [mergeIntoM, TimeM.ret_pure, reduceCtorEq, false_and, exists_false, false_or]
    constructor
    · exact And.right
    · intro hn
      refine ⟨fun hemp ↦ ?_, hn⟩
      obtain ⟨x, hx, _⟩ := hn; simp [hemp] at hx
  | some s' =>
    simp only [mergeIntoM, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, exists_eq_left',
      CountingSet.mergeM_repSet, Set.mem_union]
    constructor
    · rintro ⟨_, hn | hn⟩
      · left
        refine ⟨fun hemp ↦ ?_, hn⟩
        obtain ⟨x, hx, _⟩ := hn; simp [hemp] at hx
      · exact Or.inr hn
    · rintro (⟨_, hn⟩ | hn)
      · refine ⟨fun hemp ↦ ?_, Or.inl hn⟩
        have hm : n ∈ (s'.mergeM s).ret.repSet := by
          rw [CountingSet.mergeM_repSet]; exact Or.inl hn
        obtain ⟨x, hx, _⟩ := hm; simp [hemp] at hx
      · refine ⟨fun hemp ↦ ?_, Or.inr hn⟩
        have hm : n ∈ (s'.mergeM s).ret.repSet := by
          rw [CountingSet.mergeM_repSet]; exact Or.inr hn
        obtain ⟨x, hx, _⟩ := hm; simp [hemp] at hx

private theorem applyTransM_standard_representsPartial (B : EffectiveBooleanAlgebra A P)
    [∀ σ, DecidablePred (· ∈ B.denote σ)] {r : CRegex P} (hf : r.IsFlat)
    {f g : CConfig (PosState r)} {reps : PosState r → ℕ}
    {S T : CounterAutomaton.SuperConfig (PosState r) (CounterVar r)}
    (hinv_f : CConfigInv false r f) (hinv_g : CConfigInv false r g)
    (hrep_f : CConfig.RepresentsSuperConfig (positionCA B r) f S)
    (hrep_g : CConfig.RepresentsPartial (positionCA B r) g T)
    {a : A} {t : Transition (PosState r) P (CounterVar r)}
    (ht : t ∈ (positionCA B r).transitions)
    (hact : isActiveTrans B r f a t = true) :
    CConfig.RepresentsPartial (positionCA B r)
      (applyTransM false r f reps g t).ret (T ∪ stepSub B r a S [t]) := by
  dsimp only [isActiveTrans] at hact
  cases hfsrc : f t.src with
  | none => simp [hfsrc] at hact
  | some s₀ =>
    simp only [hfsrc, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hact
    obtain ⟨ha, hcond⟩ := hact
    have hne₀ : s₀.list ≠ [] := hrep_f.2 t.src s₀ hfsrc
    intro q β
    by_cases hqt : q = t.dst
    · subst hqt
      simp only [Set.mem_union, hrep_g t.dst β]
      unfold applyTransM
      cases hdst : t.dst.bind (owner r) with
      | none =>
        dsimp only
        simp only [TimeM.ret_bind, TimeM.ret_pure, Function.update_self]
        have hnotcopy : isCopyOp (transOp r t) = false := by simp [transOp, hdst, isCopyOp]
        have hchk : s₀.check = true := by
          rcases hcond with h | h
          · simp [hnotcopy] at h
          · exact h
        obtain ⟨α, hαS, hsat⟩ :=
          (guard_sat_iff_check B hf hinv_f hrep_f ht hfsrc hnotcopy).mp hchk
        have hα_out : ∀ c, ¬ (positionCA B r).InScope c t.src → α c = 0 := by
          rw [hrep_f.1 t.src α] at hαS; obtain ⟨_, _, _, _, hout⟩ := hαS; exact hout
        have hβ_zero : ∀ c, ¬ (positionCA B r).InScope c t.dst := by
          intro c hc; rw [positionCA_inScope_iff B hf] at hc; simp [hdst] at hc
        constructor
        · rintro (⟨s, _, _, _, hout⟩ | ⟨⟨p, α'⟩, hS', t', ht', hp, _, _, _, hβ⟩)
          · refine ⟨CountingSet.init 0 0, rfl, by simp [CountingSet.init_list],
              fun c hc ↦ absurd hc (hβ_zero c), hout⟩
          · have htt' : t' = t := List.mem_singleton.mp ht'; subst t'; subst hp
            dsimp only at hβ
            have hα'_out : ∀ c, ¬ (positionCA B r).InScope c t.src → α' c = 0 := by
              rw [hrep_f.1 t.src α'] at hS'; obtain ⟨_, _, _, _, hout⟩ := hS'; exact hout
            refine ⟨CountingSet.init 0 0, rfl, by simp [CountingSet.init_list],
              fun c hc ↦ absurd hc (hβ_zero c), fun c hc ↦ ?_⟩
            rw [hβ]
            exact action_apply_out_of_scope B hf ht hα'_out hc
        · rintro ⟨_, _, _, _, hout⟩
          right
          refine ⟨(t.src, α), hαS, t, List.mem_singleton.mpr rfl, rfl, rfl, hsat, ha, ?_⟩
          dsimp only; funext c
          rw [hout c (hβ_zero c), action_apply_out_of_scope B hf ht hα_out (hβ_zero c)]
      | some c =>
        dsimp only
        have hdst_sc : (positionCA B r).InScope c t.dst :=
          (positionCA_inScope_iff B hf c t.dst).mpr hdst
        have hdst_uniq : ∀ c', (positionCA B r).InScope c' t.dst ↔ c' = c := by
          intro c'; rw [positionCA_inScope_iff B hf, hdst]; simp [eq_comm]
        have h1 : (1 : ℕ∞) ≤ effHigh r c := one_le_effHigh_of_bind_owner hdst
        cases hta : t.action c with
        | inact =>
          have hprop := positionCA_transitionProperty B hf t ht c
          by_cases hs : (positionCA B r).InScope c t.src
          · rcases hprop.2.2.1 ⟨hs, hdst_sc⟩ with h | h | h <;>
              (have := congrArg Prod.snd h; rw [hta] at this; cases this)
          · have := congrArg Prod.snd (hprop.2.1 ⟨hs, hdst_sc⟩); rw [hta] at this; cases this
        | reset =>
          dsimp only
          simp only [TimeM.ret_bind, TimeM.ret_pure, Function.update_self]
          have hnotcopy : isCopyOp (transOp r t) = false := by
            simp [transOp, hdst, hta, isCopyOp]
          have hchk : s₀.check = true := by
            rcases hcond with h | h
            · simp [hnotcopy] at h
            · exact h
          obtain ⟨α, hαS, hsat⟩ :=
            (guard_sat_iff_check B hf hinv_f hrep_f ht hfsrc hnotcopy).mp hchk
          have hα_out : ∀ c', ¬ (positionCA B r).InScope c' t.src → α c' = 0 := by
            rw [hrep_f.1 t.src α] at hαS; obtain ⟨_, _, _, _, hout⟩ := hαS; exact hout
          have hstep_iff : (t.dst, β) ∈ stepSub B r a S [t] ↔
              β c = 1 ∧ ∀ c', c' ≠ c → β c' = 0 := by
            constructor
            · rintro ⟨⟨p, α'⟩, hS', t', ht', hp, _, _, _, hβ⟩
              have htt' : t' = t := List.mem_singleton.mp ht'; subst t'; subst hp
              dsimp only at hβ
              have hα'_out : ∀ c', ¬ (positionCA B r).InScope c' t.src → α' c' = 0 := by
                rw [hrep_f.1 t.src α'] at hS'; obtain ⟨_, _, _, _, hout⟩ := hS'; exact hout
              refine ⟨by simp [hβ, hta], fun c' hc' ↦ ?_⟩
              rw [hβ]
              exact action_apply_out_of_scope B hf ht hα'_out
                (fun h ↦ hc' ((hdst_uniq c').mp h))
            · rintro ⟨hβc, hβ0⟩
              refine ⟨(t.src, α), hαS, t, List.mem_singleton.mpr rfl, rfl, rfl, hsat, ha, ?_⟩
              dsimp only; funext c'
              by_cases hcc : c' = c
              · subst hcc; simp [hβc, hta]
              · rw [hβ0 c' hcc, action_apply_out_of_scope B hf ht hα_out
                  (fun h ↦ hcc ((hdst_uniq c').mp h))]
          rw [hstep_iff]
          cases hcur : g t.dst with
          | none =>
            have hwf0 := CountingSet.init_wellFormed (effLow_le_effHigh r c)
            have hrep1 : (CountingSet.init (effLow r c) (effHigh r c)).inc.repSet = {1} := by
              rw [CountingSet.inc_repSet hwf0, CountingSet.init_repSet]
              ext n
              change (∃ m ∈ ({0} : Set ℕ), n = m + 1 ∧ (n : ℕ∞) ≤ effHigh r c) ↔ n = 1
              simp only [Set.mem_singleton_iff, exists_eq_left, zero_add, and_iff_left_iff_imp]
              rintro rfl; exact_mod_cast h1
            have hne1 : (CountingSet.init (effLow r c) (effHigh r c)).inc.list ≠ [] := by
              intro hemp
              have h1m : 1 ∈ (CountingSet.init (effLow r c) (effHigh r c)).inc.repSet := by
                rw [hrep1]; rfl
              obtain ⟨x, hx, _⟩ := h1m; simp [hemp] at hx
            simp only [Option.some.injEq, exists_eq_left', reduceCtorEq, false_and, exists_false,
              false_or, hdst_uniq, forall_eq, hrep1, Set.mem_singleton_iff, hne1, ne_eq,
              not_false_eq_true, true_and]
          | some cur =>
            have hc := hinv_g t.dst cur hcur
            simp only [hdst] at hc
            obtain ⟨_, hposc, _, _, _⟩ := hc
            have hrep_a := CountingSet.addOne_repSet hposc
            have hne_a : cur.addOne.list ≠ [] := by
              intro hemp
              have h1m : 1 ∈ cur.addOne.repSet := by rw [hrep_a]; exact Or.inr rfl
              obtain ⟨x, hx, _⟩ := h1m; simp [hemp] at hx
            simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, exists_eq_left',
              hdst_uniq, forall_eq, hrep_a, Set.mem_union, Set.mem_singleton_iff, hne_a, ne_eq,
              not_false_eq_true, true_and]
            constructor
            · rintro (⟨_, hβc, hβ0⟩ | ⟨hβc, hβ0⟩)
              · exact ⟨Or.inl hβc, hβ0⟩
              · exact ⟨Or.inr hβc, hβ0⟩
            · rintro ⟨hβc | hβc, hβ0⟩
              · left
                refine ⟨fun hemp ↦ ?_, hβc, hβ0⟩
                obtain ⟨x, hx, _⟩ := hβc; simp [hemp] at hx
              · exact Or.inr ⟨hβc, hβ0⟩
        | nop =>
          dsimp only
          simp only [hfsrc, TimeM.ret_bind, TimeM.ret_pure, Function.update_self,
            Option.some.injEq, exists_eq_left', hdst_uniq, forall_eq]
          have hsrc : t.src.bind (owner r) = some c :=
            trans_src_owner_of_copyOp B hf ht hdst (Or.inl hta)
          have hsrc_sc : (positionCA B r).InScope c t.src :=
            (positionCA_inScope_iff B hf c t.src).mpr hsrc
          have hsrc_uniq : ∀ c', (positionCA B r).InScope c' t.src ↔ c' = c := by
            intro c'; rw [positionCA_inScope_iff B hf, hsrc]; simp [eq_comm]
          have hgtop : ∀ c', t.guard c' = .top := by
            intro c'
            have hprop := positionCA_transitionProperty B hf t ht c'
            by_cases hcc : c' = c
            · subst hcc
              rcases hprop.2.2.1 ⟨hsrc_sc, hdst_sc⟩ with h | h | h
              · exact congrArg Prod.fst h
              · have := congrArg Prod.snd h; rw [hta] at this; cases this
              · have := congrArg Prod.snd h; rw [hta] at this; cases this
            · exact congrArg Prod.fst (hprop.1 ⟨fun h ↦ hcc ((hsrc_uniq c').mp h),
                fun h ↦ hcc ((hdst_uniq c').mp h)⟩)
          have hstep_iff : (t.dst, β) ∈ stepSub B r a S [t] ↔
              β c ∈ s₀.repSet ∧ ∀ c', c' ≠ c → β c' = 0 := by
            constructor
            · rintro ⟨⟨p, α'⟩, hS', t', ht', hp, _, _, _, hβ⟩
              have htt' : t' = t := List.mem_singleton.mp ht'; subst t'; subst hp
              dsimp only at hβ
              rw [hrep_f.1 t.src α'] at hS'
              obtain ⟨s', hfs', _, hin', hout'⟩ := hS'
              rw [hfsrc] at hfs'; injection hfs' with hs'; subst hs'
              refine ⟨by simpa [hβ, hta] using hin' c hsrc_sc, fun c' hc' ↦ ?_⟩
              rw [hβ]
              exact action_apply_out_of_scope B hf ht hout' (fun h ↦ hc' ((hdst_uniq c').mp h))
            · rintro ⟨hβc, hβ0⟩
              refine ⟨(t.src, β), ?_, t, List.mem_singleton.mpr rfl, rfl, rfl,
                fun c' ↦ by simp [hgtop c'], ha, ?_⟩
              · rw [hrep_f.1 t.src β]
                refine ⟨s₀, hfsrc, hne₀, fun c' hc' ↦ ?_, fun c' hc' ↦ ?_⟩
                · rw [(hsrc_uniq c').mp hc']; exact hβc
                · exact hβ0 c' (fun h ↦ hc' ((hsrc_uniq c').mpr h))
              · dsimp only; funext c'
                by_cases hcc : c' = c
                · subst hcc; simp [hta]
                · rw [hβ0 c' hcc, action_apply_out_of_scope B hf ht
                    (fun d hd ↦ hβ0 d (fun h ↦ hd ((hsrc_uniq d).mpr h)))
                    (fun h ↦ hcc ((hdst_uniq c').mp h))]
          rw [hstep_iff, ← and_assoc, mergeIntoM_standard_iff]
          constructor
          · rintro (⟨s, hgs, hne, hβc, hβ0⟩ | ⟨hβc, hβ0⟩)
            · exact ⟨Or.inl ⟨s, hgs, hne, hβc⟩, hβ0⟩
            · exact ⟨Or.inr hβc, hβ0⟩
          · rintro ⟨⟨s, hgs, hne, hβc⟩ | hβc, hβ0⟩
            · exact Or.inl ⟨s, hgs, hne, hβc, hβ0⟩
            · exact Or.inr ⟨hβc, hβ0⟩
        | inc =>
          dsimp only
          simp only [hfsrc, TimeM.ret_bind, TimeM.ret_pure, Function.update_self,
            Option.some.injEq, exists_eq_left', hdst_uniq, forall_eq]
          have hsrc : t.src.bind (owner r) = some c :=
            trans_src_owner_of_copyOp B hf ht hdst (Or.inr hta)
          have hsrc_sc : (positionCA B r).InScope c t.src :=
            (positionCA_inScope_iff B hf c t.src).mpr hsrc
          have hsrc_uniq : ∀ c', (positionCA B r).InScope c' t.src ↔ c' = c := by
            intro c'; rw [positionCA_inScope_iff B hf, hsrc]; simp [eq_comm]
          have hs₀ := hinv_f t.src s₀ hfsrc
          simp only [hsrc] at hs₀
          obtain ⟨hwf₀, _, _, hhi₀, _⟩ := hs₀
          have hg_c : t.guard c = .ltUpper (effHigh r c) := by
            have hprop := positionCA_transitionProperty B hf t ht c
            rcases hprop.2.2.1 ⟨hsrc_sc, hdst_sc⟩ with h | h | h
            · have := congrArg Prod.snd h; rw [hta] at this; cases this
            · exact congrArg Prod.fst h
            · have := congrArg Prod.snd h; rw [hta] at this; cases this
          have hg_other : ∀ c' ≠ c, t.guard c' = .top := by
            intro c' hne
            have hprop := positionCA_transitionProperty B hf t ht c'
            exact congrArg Prod.fst (hprop.1 ⟨fun h ↦ hne ((hsrc_uniq c').mp h),
              fun h ↦ hne ((hdst_uniq c').mp h)⟩)
          have hstep_iff : (t.dst, β) ∈ stepSub B r a S [t] ↔
              β c ∈ s₀.inc.repSet ∧ ∀ c', c' ≠ c → β c' = 0 := by
            rw [CountingSet.inc_repSet hwf₀, hhi₀]
            constructor
            · rintro ⟨⟨p, α'⟩, hS', t', ht', hp, _, hsat', _, hβ⟩
              have htt' : t' = t := List.mem_singleton.mp ht'; subst t'; subst hp
              dsimp only at hβ hsat'
              rw [hrep_f.1 t.src α'] at hS'
              obtain ⟨s', hfs', _, hin', hout'⟩ := hS'
              rw [hfsrc] at hfs'; injection hfs' with hs'; subst hs'
              have hlt : (α' c : ℕ∞) < effHigh r c := by
                have := hsat' c; simpa [hg_c] using this
              have hle : ((α' c + 1 : ℕ) : ℕ∞) ≤ effHigh r c := by
                cases hh : effHigh r c with
                | top => exact le_top
                | coe H =>
                  rw [hh] at hlt
                  have hlt' : α' c < H := by exact_mod_cast hlt
                  exact_mod_cast (show α' c + 1 ≤ H by omega)
              refine ⟨⟨α' c, hin' c hsrc_sc, by simp [hβ, hta], ?_⟩, fun c' hc' ↦ ?_⟩
              · simpa [hβ, hta] using hle
              · rw [hβ]
                exact action_apply_out_of_scope B hf ht hout'
                  (fun h ↦ hc' ((hdst_uniq c').mp h))
            · rintro ⟨⟨m, hm, hβc, hle⟩, hβ0⟩
              let α : Assign (CounterVar r) := fun c' ↦ if c' = c then m else 0
              have hlt : (m : ℕ∞) < effHigh r c := by
                cases hh : effHigh r c with
                | top => exact ENat.natCast_lt_top m
                | coe H =>
                  rw [hh, hβc] at hle
                  have hle' : m + 1 ≤ H := by exact_mod_cast hle
                  exact_mod_cast (show m < H by omega)
              refine ⟨(t.src, α), ?_, t, List.mem_singleton.mpr rfl, rfl, rfl, fun c' ↦ ?_, ha, ?_⟩
              · rw [hrep_f.1 t.src α]
                refine ⟨s₀, hfsrc, hne₀, fun c' hc' ↦ ?_, fun c' hc' ↦ ?_⟩
                · rw [(hsrc_uniq c').mp hc']; simp [α, hm]
                · have hne : c' ≠ c := fun h ↦ hc' ((hsrc_uniq c').mpr h)
                  simp [α, hne]
              · by_cases hcc : c' = c
                · subst hcc; simpa [α, hg_c] using hlt
                · simp [hg_other c' hcc]
              · dsimp only; funext c'
                by_cases hcc : c' = c
                · subst hcc; simp [α, hta, hβc]
                · rw [hβ0 c' hcc, action_apply_out_of_scope B hf ht
                    (fun d hd ↦ by simp [α, show d ≠ c from fun h ↦ hd ((hsrc_uniq d).mpr h)])
                    (fun h ↦ hcc ((hdst_uniq c').mp h))]
          rw [hstep_iff, ← and_assoc, mergeIntoM_standard_iff]
          constructor
          · rintro (⟨s, hgs, hne, hβc, hβ0⟩ | ⟨hβc, hβ0⟩)
            · exact ⟨Or.inl ⟨s, hgs, hne, hβc⟩, hβ0⟩
            · exact ⟨Or.inr hβc, hβ0⟩
          · rintro ⟨⟨s, hgs, hne, hβc⟩ | hβc, hβ0⟩
            · exact Or.inl ⟨s, hgs, hne, hβc, hβ0⟩
            · exact Or.inr ⟨hβc, hβ0⟩
    · have hnot : (q, β) ∉ stepSub B r a S [t] := by
        rintro ⟨_, _, t', ht', _, hdst, _⟩
        have htt' : t' = t := List.mem_singleton.mp ht'; subst t'
        exact hqt hdst.symm
      have hupd : (applyTransM false r f reps g t).ret q = g q := by
        unfold applyTransM
        cases t.dst.bind (owner r) with
        | none =>
          simp only [TimeM.ret_bind, TimeM.ret_pure]
          exact Function.update_of_ne hqt _ _
        | some c =>
          dsimp only
          cases t.action c with
          | reset =>
            simp only [TimeM.ret_bind, TimeM.ret_pure]
            exact Function.update_of_ne hqt _ _
          | inact => simp
          | nop | inc =>
            dsimp only
            simp only [hfsrc, TimeM.ret_bind, TimeM.ret_pure]
            exact Function.update_of_ne hqt _ _
      simp only [Set.mem_union, hnot, or_false, hupd]
      exact hrep_g q β

private theorem applyTransListM_standard_representsPartial (B : EffectiveBooleanAlgebra A P)
    [∀ σ, DecidablePred (· ∈ B.denote σ)] {r : CRegex P} (hf : r.IsFlat)
    {f : CConfig (PosState r)} (reps : PosState r → ℕ)
    {S : CounterAutomaton.SuperConfig (PosState r) (CounterVar r)}
    (hinv_f : CConfigInv false r f)
    (hrep_f : CConfig.RepresentsSuperConfig (positionCA B r) f S)
    {a : A} (ts : List (Transition (PosState r) P (CounterVar r)))
    (hts : ∀ t ∈ ts, t ∈ (positionCA B r).transitions)
    {g : CConfig (PosState r)} {T : CounterAutomaton.SuperConfig (PosState r) (CounterVar r)}
    (hinv_g : CConfigInv false r g)
    (hrep_g : CConfig.RepresentsPartial (positionCA B r) g T) :
    CConfig.RepresentsPartial (positionCA B r)
      (applyTransListM false r f reps g (ts.filter (isActiveTrans B r f a))).ret
      (T ∪ stepSub B r a S ts) := by
  induction ts generalizing g T with
  | nil =>
    have hemp : stepSub B r a S [] = ∅ := by ext ⟨_, _⟩; simp [stepSub]
    simp [hemp, hrep_g]
  | cons t ts ih =>
    have hsplit : stepSub B r a S (t :: ts) = stepSub B r a S [t] ∪ stepSub B r a S ts := by
      ext ⟨q, β⟩
      change (∃ cfg₁ ∈ S, ∃ t' ∈ t :: ts, _) ↔
        (∃ cfg₁ ∈ S, ∃ t' ∈ [t], _) ∨ (∃ cfg₁ ∈ S, ∃ t' ∈ ts, _)
      constructor
      · rintro ⟨cfg₁, h₁, t', ht', hrest⟩
        rcases List.mem_cons.mp ht' with rfl | ht'
        · exact Or.inl ⟨cfg₁, h₁, t', List.mem_singleton.mpr rfl, hrest⟩
        · exact Or.inr ⟨cfg₁, h₁, t', ht', hrest⟩
      · rintro (⟨cfg₁, h₁, t', ht', hrest⟩ | ⟨cfg₁, h₁, t', ht', hrest⟩)
        · have htt' : t' = t := List.mem_singleton.mp ht'; subst t'
          exact ⟨cfg₁, h₁, t, List.mem_cons_self, hrest⟩
        · exact ⟨cfg₁, h₁, t', List.mem_cons_of_mem _ ht', hrest⟩
    rw [hsplit, ← Set.union_assoc]
    simp only [List.filter_cons]
    cases hact : isActiveTrans B r f a t with
    | false =>
      have hemp := stepSub_empty_of_not_active B hf hinv_f hrep_f
        (hts t List.mem_cons_self) hact
      rw [hemp, Set.union_empty]
      exact ih (fun t' ht' ↦ hts t' (List.mem_cons_of_mem _ ht')) hinv_g hrep_g
    | true =>
      have hg' := applyTransM_standard_representsPartial B hf hinv_f hinv_g hrep_f hrep_g
        (hts t List.mem_cons_self) hact (reps := reps)
      have hinv_g' := applyTransM_inv false B hf (hts t List.mem_cons_self) hinv_f hinv_g
        (reps := reps)
      exact ih (fun t' ht' ↦ hts t' (List.mem_cons_of_mem _ ht')) hinv_g' hg'

theorem stepCConfigM_standard_represents (B : EffectiveBooleanAlgebra A P)
    [∀ σ, DecidablePred (· ∈ B.denote σ)] {r : CRegex P} (hf : r.IsFlat)
    {f : CConfig (PosState r)} {S : CounterAutomaton.SuperConfig (PosState r) (CounterVar r)}
    (hinv : CConfigInv false r f)
    (hrep : CConfig.RepresentsSuperConfig (positionCA B r) f S) (a : A) :
    CConfig.RepresentsSuperConfig (positionCA B r)
      (stepCConfigM false B r f a).ret ((positionCA B r).superStep a S) := by
  simp only [stepCConfigM, TimeM.ret_bind, TimeM.ret_pure]
  have hpart := applyTransListM_standard_representsPartial B hf
    (replicationCount r ((positionCA B r).transitions.filter (isActiveTrans B r f a)))
    hinv hrep (positionCA B r).transitions (fun _ h ↦ h) (g := fun _ ↦ none) (T := ∅)
    (fun _ _ h ↦ by cases h) (fun _ _ ↦ by simp) (a := a)
  rw [Set.empty_union] at hpart
  have hsub_eq : stepSub B r a S (positionCA B r).transitions = (positionCA B r).superStep a S := by
    ext ⟨q, β⟩
    rw [CounterAutomaton.mem_superStep_iff]
    constructor <;> rintro ⟨cfg₁, h₁, t, ht, h⟩ <;> exact ⟨cfg₁, h₁, t, ht, h⟩
  rw [hsub_eq] at hpart
  exact CConfig.prune_representsSuperConfig hpart

theorem initCConfig_represents (B : EffectiveBooleanAlgebra A P) {r : CRegex P} (hf : r.IsFlat) :
    CConfig.RepresentsSuperConfig (positionCA B r)
      (initCConfig r) (positionCA B r).initSuperConfig := by
  refine ⟨fun q α ↦ ?_, fun q s hq ↦ ?_⟩
  · cases q with
    | none =>
      rw [CounterAutomaton.mem_initSuperConfig_iff, CounterAutomaton.initConfig_eq, positionCA_init]
      simp only [Prod.mk.injEq, true_and, initCConfig, Option.some.injEq, exists_eq_left']
      have hns : ∀ c, ¬ (positionCA B r).InScope c none := by
        intro c hc; rw [positionCA_inScope_iff B hf] at hc; simp at hc
      constructor
      · intro hα
        refine ⟨by simp [CountingSet.init_list], fun c hc ↦ absurd hc (hns c),
          fun c _ ↦ by rw [hα]; rfl⟩
      · rintro ⟨_, _, hout⟩
        funext c; exact hout c (hns c)
    | some p =>
      rw [CounterAutomaton.mem_initSuperConfig_iff, CounterAutomaton.initConfig_eq, positionCA_init]
      simp [initCConfig]
  · cases q with
    | none =>
      simp only [initCConfig, Option.some.injEq] at hq
      subst hq; simp [CountingSet.init_list]
    | some _ => simp [initCConfig] at hq

theorem runCConfigLoopM_standard_represents (B : EffectiveBooleanAlgebra A P)
    [∀ σ, DecidablePred (· ∈ B.denote σ)] {r : CRegex P} (hf : r.IsFlat)
    {f : CConfig (PosState r)} {S : CounterAutomaton.SuperConfig (PosState r) (CounterVar r)}
    (hinv : CConfigInv false r f)
    (hrep : CConfig.RepresentsSuperConfig (positionCA B r) f S) (w : List A) :
    CConfig.RepresentsSuperConfig (positionCA B r)
      (runCConfigLoopM false B r f w).ret ((positionCA B r).superRun w S) := by
  induction w generalizing f S with
  | nil => simpa [runCConfigLoopM] using hrep
  | cons a w ih =>
    simp only [runCConfigLoopM, TimeM.ret_bind, CounterAutomaton.superRun_cons]
    exact ih (stepCConfigM_inv false B hf hinv a)
      (stepCConfigM_standard_represents B hf hinv hrep a)

/-- Algorithm 1 with standard counting-sets computes a c-config representing the exact reachable
super-configuration after reading `w` (`main.tex:916`). -/
theorem runCConfigM_standard_represents (B : EffectiveBooleanAlgebra A P)
    [∀ σ, DecidablePred (· ∈ B.denote σ)] {r : CRegex P} (hf : r.IsFlat) (w : List A) :
    CConfig.RepresentsSuperConfig (positionCA B r)
      (runCConfigM false B r w).ret
      ((positionCA B r).superRun w (positionCA B r).initSuperConfig) := by
  simp only [runCConfigM, TimeM.ret_bind]
  exact runCConfigLoopM_standard_represents B hf (initCConfig_inv false r)
    (initCConfig_represents B hf) w

theorem acceptsCConfigM_iff_exists_final (B : EffectiveBooleanAlgebra A P) {r : CRegex P}
    (hf : r.IsFlat) {f : CConfig (PosState r)}
    {S : CounterAutomaton.SuperConfig (PosState r) (CounterVar r)}
    (hinv : CConfigInv false r f)
    (hrep : CConfig.RepresentsSuperConfig (positionCA B r) f S) :
    (acceptsCConfigM B r f).ret = true ↔ ∃ cfg ∈ S, (positionCA B r).IsFinal cfg := by
  simp only [acceptsCConfigM, TimeM.ret_bind, TimeM.ret_pure, List.any_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨q, _, hfin, hchk⟩
    cases hfq : f q with
    | none => simp [hfq] at hchk
    | some s =>
      simp only [hfq] at hchk
      have hne : s.list ≠ [] := hrep.2 q s hfq
      cases q with
      | none =>
        refine ⟨(none, fun _ ↦ 0), ?_, hfin, ?_⟩
        · rw [hrep.1 none (fun _ ↦ 0)]
          refine ⟨s, hfq, hne, fun c hc ↦ ?_, fun _ _ ↦ rfl⟩
          rw [positionCA_inScope_iff B hf] at hc; simp at hc
        · intro c
          have hnul : nullable r = true := hfin
          simp [positionCA_acceptGuard_none, hnul]
      | some p =>
        have hp_last : p ∈ lastList r := by simpa [positionCA_isFinalState_some] using hfin
        cases ho : owner r p with
        | none =>
          refine ⟨(some p, fun _ ↦ 0), ?_, hfin, ?_⟩
          · rw [hrep.1 (some p) (fun _ ↦ 0)]
            refine ⟨s, hfq, hne, fun c hc ↦ ?_, fun _ _ ↦ rfl⟩
            rw [positionCA_inScope_iff B hf] at hc; simp [ho] at hc
          · intro c; simp [positionCA_acceptGuard_some, hp_last, ho]
        | some c =>
          have hs := hinv (some p) s hfq
          simp only [Option.bind_some, ho] at hs
          obtain ⟨hwf, _, hlo, _, _⟩ := hs
          obtain ⟨n, hn, hge, _⟩ := (CountingSet.check_eq_true_iff hwf).mp hchk
          rw [hlo] at hge
          let α : Assign (CounterVar r) := fun c' ↦ if c' = c then n else 0
          refine ⟨(some p, α), ?_, hfin, fun c' ↦ ?_⟩
          · rw [hrep.1 (some p) α]
            refine ⟨s, hfq, hne, fun c' hc' ↦ ?_, fun c' hc' ↦ ?_⟩
            · rw [positionCA_inScope_iff B hf, Option.bind_some, ho] at hc'
              have hcc : c' = c := (Option.some.inj hc').symm
              simp [α, hcc, hn]
            · have hcc : c' ≠ c := fun h ↦
                hc' ((positionCA_inScope_iff B hf c' (some p)).mpr (by simp [ho, h]))
              simp [α, hcc]
          · simp only [positionCA_acceptGuard_some, hp_last, ↓reduceIte, ho]
            by_cases hcc : c' = c
            · subst hcc; simp [α, hge]
            · simp [show some c ≠ some c' from fun h ↦ hcc (Option.some.inj h).symm]
  · rintro ⟨⟨q, α⟩, hS, hfin, hsat⟩
    rw [hrep.1 q α] at hS
    obtain ⟨s, hfq, _, hin, _⟩ := hS
    refine ⟨q, mem_allPosStateList r q, hfin, ?_⟩
    simp only [hfq]
    cases q with
    | none =>
      have hs := hinv none s hfq
      simp only [Option.bind_none] at hs
      simp [hs, CountingSet.check_init]
    | some p =>
      have hp_last : p ∈ lastList r := by simpa [positionCA_isFinalState_some] using hfin
      cases ho : owner r p with
      | none =>
        have hs := hinv (some p) s hfq
        simp only [Option.bind_some, ho] at hs
        simp [hs, CountingSet.check_init]
      | some c =>
        have hs := hinv (some p) s hfq
        simp only [Option.bind_some, ho] at hs
        obtain ⟨hwf, _, hlo, hhi, _⟩ := hs
        rw [CountingSet.check_eq_true_iff hwf, hlo, hhi]
        have hsc : (positionCA B r).InScope c (some p) :=
          (positionCA_inScope_iff B hf c (some p)).mpr (by simp [ho])
        have hn : α c ∈ s.repSet := hin c hsc
        obtain ⟨x, hx, _, hval⟩ := hn
        have hge : effLow r c ≤ α c := by
          have := hsat c
          simpa [positionCA_acceptGuard_some, hp_last, ho] using this
        refine ⟨α c, hin c hsc, hge, ?_⟩
        rw [hval, ← hhi]
        exact (hwf.2.2 x hx).2

/-- Soundness and completeness of Algorithm 1 with standard counting-sets on every flat c-regex
(`main.tex:916`). -/
theorem matchCountingSetM_ret_iff (B : EffectiveBooleanAlgebra A P)
    [∀ σ, DecidablePred (· ∈ B.denote σ)] {r : CRegex P} (hf : r.IsFlat) (w : List A) :
    (matchCountingSetM B r w).ret = true ↔ w ∈ r.language B := by
  simp only [matchCountingSetM, TimeM.ret_bind]
  rw [acceptsCConfigM_iff_exists_final B hf (runCConfigM_inv false B hf w)
    (runCConfigM_standard_represents B hf w),
    ← CounterAutomaton.mem_language_iff_superRun, positionCA_language B hf]

end Algorithm1

end Papers.arxiv_2606_26679
