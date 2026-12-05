module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ehud Shapiro, "GLP: A Grassroots,
   Multiagent, Concurrent, Logic Programming Language for AI", arXiv:2607.21189,
   https://arxiv.org/abs/2607.21189, DOI: https://doi.org/10.4204/EPTCS.450.11. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.LTS.Basic
public import Cslib.Foundations.Semantics.LTS.Execution
public import Cslib.Foundations.Semantics.LTS.OmegaExecution
public import Mathlib.Data.Finset.Basic
public import Mathlib.Logic.Relation

import Mathlib.Data.Finset.Union
import Mathlib.Tactic.Basic

/-!
# Transition Systems, Multiagent Transition Systems, and Grassroots Protocols

This module formalizes Definition 2.5 (`def:ts`, `main.tex:255-260`), Section 3.1
(`def:transaction`, `def:mts`, `def:closure`, `def:tbmts`, `main.tex:401-438`), and the
general grassroots protocol definitions (obliviousness, interactivity, grassroots) of
Section 5 (`sec:grassroots`, `main.tex:584-596`) of Ehud Shapiro, *GLP: A Grassroots,
Multiagent, Concurrent, Logic Programming Language for AI* (`arXiv:2607.21189`).

## Main definitions

- `Transition`, `TransitionSystem`: transition system `TS = (C, c₀, T, ~)` (`def:ts`),
  bridged to `Cslib.LTS`.
- `Computation`, `Computation.IsRun`, `Computation.IsSafe`, `Computation.IsLive`,
  `Computation.IsCorrect`, `TransitionSystem.Reachable`.
- `AtomicTransaction`, `MultiagentTS`, `TaggedTransaction`, `InClosure`,
  `SetClosureStep`, `EquivClosure`, `TransactionsBasedMTS`
  (`def:transaction`, `def:mts`, `def:closure`, `def:tbmts`).
- `Protocol`, `FairInterleaving`, `IsOblivious`, `IsInteractive`, `IsGrassroots`.

## Main results

- `equivClosure_isEquivalence`: `~↑P` is an equivalence relation whenever distinct
  transactions in `R` have disjoint `P`-closures (in particular when all participants are
  non-stationary, `disjoint_closure_of_all_active`).
- `not_equivClosure_trans_with_stationary`: counterexample showing `~↑P` can fail
  transitivity if transactions with stationary participants over overlapping sets are allowed.
- `tbmtsProtocol_isOblivious_of_no_cross_enabled`: every transactions-based multiagent
  protocol with no cross-group enabled mandatory transitions on interleaved runs is oblivious.
-/

public section

namespace Papers.arxiv_2607_21189

universe u v

/-! ### General Transition Systems (Definition 2.5, `def:ts`) -/

/-- A concrete transition `c → c'` belonging to a transition relation `step`. -/
@[ext]
structure Transition {C : Type u} (step : C → C → Prop) : Type u where
  /-- Source configuration. -/
  src : C
  /-- Destination configuration. -/
  dst : C
  /-- Proof that `(src, dst)` is a valid transition. -/
  valid : step src dst

/-- A transition system `TS = (C, c₀, T, ~)` (Definition 2.5, `def:ts`), where every
transition `c → c'` satisfies `c ≠ c'` and `~` is an equivalence relation on `T`.
An optional `mandatory` predicate (defaulting to `fun _ => True`) distinguishes mandatory
(liveness-enforced) transitions from volitional external actions (cf. Lewis-Pye & Shapiro 2026). -/
structure TransitionSystem (C : Type u) : Type u where
  /-- Designated initial configuration `c₀`. -/
  init : C
  /-- Transition relation `T ⊆ C × C`. -/
  step : C → C → Prop
  /-- Every transition pairs non-identical configurations (`c ≠ c'`). -/
  ne_of_step : ∀ {c c' : C}, step c c' → c ≠ c'
  /-- Equivalence relation `~` on transitions. -/
  equiv : Transition step → Transition step → Prop
  /-- Proof that `~` is an equivalence relation. -/
  isEquivalence : Equivalence equiv
  /-- Predicate selecting transitions subject to fairness/liveness (set to `fun _ => True`
  for verbatim Definition 2.5). -/
  mandatory : Transition step → Prop := fun _ => True
  /-- `mandatory` respects transition equivalence `~`. -/
  mandatory_respects : ∀ {t₁ t₂}, equiv t₁ t₂ → (mandatory t₁ ↔ mandatory t₂)

namespace TransitionSystem

variable {C : Type u} (ts : TransitionSystem C)

/-- Canonical `Cslib.LTS` view of a `TransitionSystem` (unlabelled via `Unit`). -/
@[expose] def toLTS : Cslib.LTS C Unit where
  Tr s _ s' := ts.step s s'

/-- Reflexive-transitive reachability `c ⟶* c'` (Definition 2.5). -/
def ReachableFrom (c c' : C) : Prop :=
  Relation.ReflTransGen ts.step c c'

/-- Reachability from the initial configuration `c₀`. -/
def Reachable (c : C) : Prop :=
  ts.ReachableFrom ts.init c

theorem reachable_init : ts.Reachable ts.init :=
  Relation.ReflTransGen.refl

theorem reachable_step {c c' : C} (h : ts.Reachable c) (hs : ts.step c c') :
    ts.Reachable c' :=
  Relation.ReflTransGen.tail h hs

theorem reachableFrom_refl (c : C) : ts.ReachableFrom c c :=
  Relation.ReflTransGen.refl

theorem reachableFrom_step {c₁ c₂ c₃ : C} (h : ts.ReachableFrom c₁ c₂) (hs : ts.step c₂ c₃) :
    ts.ReachableFrom c₁ c₃ :=
  Relation.ReflTransGen.tail h hs

theorem reachableFrom_trans {c₁ c₂ c₃ : C}
    (h₁ : ts.ReachableFrom c₁ c₂) (h₂ : ts.ReachableFrom c₂ c₃) :
    ts.ReachableFrom c₁ c₃ :=
  Relation.ReflTransGen.trans h₁ h₂

theorem reachable_of_reachableFrom {c₁ c₂ : C}
    (h₁ : ts.Reachable c₁) (h₂ : ts.ReachableFrom c₁ c₂) :
    ts.Reachable c₂ :=
  Relation.ReflTransGen.trans h₁ h₂

/-- Induction principle for `TransitionSystem.Reachable`. -/
theorem reachable_ind {P : C → Prop} (hinit : P ts.init)
    (hstep : ∀ {c c'}, ts.Reachable c → ts.step c c' → P c → P c')
    {c : C} (hc : ts.Reachable c) : P c := by
  induction hc with
  | refl => exact hinit
  | tail h hst ih => exact hstep h hst ih

/-- Equivalence class `[t]` is enabled in configuration `c` if `c → c' ∈ [t]` for some `c'`
(Definition 2.5). -/
def ClassEnabled (t : Transition ts.step) (c : C) : Prop :=
  ∃ (c' : C) (h : ts.step c c'), ts.equiv ⟨c, c', h⟩ t

/-- Characterization of `ClassEnabled`. -/
theorem classEnabled_iff (t : Transition ts.step) (c : C) :
    ts.ClassEnabled t c ↔ ∃ (c' : C) (h : ts.step c c'), ts.equiv ⟨c, c', h⟩ t :=
  Iff.rfl

theorem classEnabled_of_equiv {t₁ t₂ : Transition ts.step} {c : C}
    (heq : ts.equiv t₁ t₂) (hen : ts.ClassEnabled t₁ c) :
    ts.ClassEnabled t₂ c := by
  rcases hen with ⟨c', h, h1⟩
  exact ⟨c', h, ts.isEquivalence.trans h1 heq⟩

end TransitionSystem

/-- A computation is a nonempty finite or infinite sequence of configurations
(Definition 2.5, `def:ts`). -/
inductive Computation (C : Type u) : Type u
  | finite (cfgs : List C) (hne : cfgs ≠ [])
  | infinite (cfgs : ℕ → C)

namespace Computation

variable {C : Type u}

/-- Predicate testing whether index `i` lies in the domain of computation `r`. -/
@[expose] def HasIdx : Computation C → ℕ → Prop
  | finite cfgs _, i => i < cfgs.length
  | infinite _, _ => True

/-- The `i`-th configuration of computation `r` (0-indexed). -/
@[expose] def get : (r : Computation C) → (i : ℕ) → r.HasIdx i → C
  | finite cfgs _, i, hi => cfgs[i]'hi
  | infinite cfgs, i, _ => cfgs i

@[simp] theorem get_finite (cfgs : List C) (hne : cfgs ≠ []) (i : ℕ) (hi : i < cfgs.length) :
    (finite cfgs hne).get i hi = cfgs[i]'hi := rfl

@[simp] theorem get_infinite (cfgs : ℕ → C) (i : ℕ) :
    (infinite cfgs).get i trivial = cfgs i := rfl

/-- The initial (0-th) configuration of a nonempty computation. -/
@[expose] def first : Computation C → C
  | finite cfgs hne => cfgs.head hne
  | infinite cfgs => cfgs 0

theorem hasIdx_zero (r : Computation C) : r.HasIdx 0 := by
  cases r with
  | finite cfgs hne => exact List.length_pos_of_ne_nil hne
  | infinite _ => trivial

theorem get_zero (r : Computation C) : r.get 0 r.hasIdx_zero = r.first := by
  cases r with
  | finite cfgs hne =>
    simp only [get, first, List.head_eq_getElem]
    rfl
  | infinite _ => rfl

/-- A computation is a run of `ts` if it starts at `ts.init` (Definition 2.5). -/
def IsRun (ts : TransitionSystem C) (r : Computation C) : Prop :=
  r.first = ts.init

/-- A computation is safe in `ts` if every two consecutive configurations form a transition
in `ts.step` (Definition 2.5). -/
def IsSafe (ts : TransitionSystem C) (r : Computation C) : Prop :=
  ∀ (i : ℕ) (h₁ : r.HasIdx i) (h₂ : r.HasIdx (i + 1)),
    ts.step (r.get i h₁) (r.get (i + 1) h₂)

/-- A safe computation is live if no mandatory equivalence class `[t]` is enabled in every
configuration of some suffix in which no member of `[t]` occurs (Definition 2.5). -/
def IsLive (ts : TransitionSystem C) (r : Computation C) : Prop :=
  ∀ (k : ℕ) (_hk : r.HasIdx k) (t : Transition ts.step), ts.mandatory t →
    (∀ (i : ℕ) (hi : r.HasIdx i), k ≤ i → ts.ClassEnabled t (r.get i hi)) →
    ∃ (i : ℕ) (h₁ : r.HasIdx i) (h₂ : r.HasIdx (i + 1))
      (hs : ts.step (r.get i h₁) (r.get (i + 1) h₂)),
      k ≤ i ∧ ts.equiv ⟨r.get i h₁, r.get (i + 1) h₂, hs⟩ t

/-- A computation is correct if it is a safe, live run (Definition 2.5). -/
def IsCorrect (ts : TransitionSystem C) (r : Computation C) : Prop :=
  r.IsRun ts ∧ r.IsSafe ts ∧ r.IsLive ts

theorem isRun_iff {ts : TransitionSystem C} {r : Computation C} :
    r.IsRun ts ↔ r.first = ts.init := Iff.rfl

theorem isSafe_iff {ts : TransitionSystem C} {r : Computation C} :
    r.IsSafe ts ↔
      ∀ (i : ℕ) (h₁ : r.HasIdx i) (h₂ : r.HasIdx (i + 1)),
        ts.step (r.get i h₁) (r.get (i + 1) h₂) := Iff.rfl

theorem isCorrect_iff {ts : TransitionSystem C} {r : Computation C} :
    r.IsCorrect ts ↔ r.IsRun ts ∧ r.IsSafe ts ∧ r.IsLive ts := Iff.rfl

/-- Every configuration visited by a safe run is reachable from `ts.init`. -/
theorem get_reachable {ts : TransitionSystem C} {r : Computation C}
    (hrun : r.IsRun ts) (hsafe : r.IsSafe ts) (i : ℕ) (hi : r.HasIdx i) :
    ts.Reachable (r.get i hi) := by
  induction i with
  | zero =>
    rw [Computation.get_zero, hrun]
    exact ts.reachable_init
  | succ k ih =>
    have hk : r.HasIdx k := by
      cases r with
      | finite cfgs _ => exact Nat.lt_of_succ_lt hi
      | infinite _ => trivial
    exact ts.reachable_step (ih hk) (hsafe k hk hi)

/-- For a finite safe run, liveness is equivalent to no mandatory transition being enabled
in its final configuration. -/
theorem isLive_finite_iff {ts : TransitionSystem C} {cfgs : List C} {hne : cfgs ≠ []} :
    (Computation.finite cfgs hne).IsLive ts ↔
      ∀ t : Transition ts.step, ts.mandatory t →
        ¬ ts.ClassEnabled t (cfgs.getLast hne) := by
  have hlen : 0 < cfgs.length := List.length_pos_of_ne_nil hne
  have hlast_idx : cfgs.length - 1 < cfgs.length := Nat.sub_lt hlen Nat.zero_lt_one
  have hlast_eq : cfgs[cfgs.length - 1]'hlast_idx = cfgs.getLast hne :=
    List.getElem_length_sub_one_eq_getLast hlast_idx
  constructor
  · intro hlive t hmand hen
    have hcont : ∀ (i : ℕ) (hi : (Computation.finite cfgs hne).HasIdx i),
        cfgs.length - 1 ≤ i → ts.ClassEnabled t ((Computation.finite cfgs hne).get i hi) := by
      intro i hi hle
      change i < cfgs.length at hi
      have hi_eq : i = cfgs.length - 1 := by omega
      subst hi_eq
      change ts.ClassEnabled t (cfgs[cfgs.length - 1]'hi)
      simpa [hlast_eq] using hen
    obtain ⟨i, h₁, h₂, _, hle, _⟩ := hlive (cfgs.length - 1) hlast_idx t hmand hcont
    change i + 1 < cfgs.length at h₂
    omega
  · intro hno k hk t hmand hall
    have hen := hall (cfgs.length - 1) hlast_idx (by change k < cfgs.length at hk; omega)
    change ts.ClassEnabled t (cfgs[cfgs.length - 1]'hlast_idx) at hen
    rw [hlast_eq] at hen
    exact False.elim (hno t hmand hen)

/-- Bridge to `Cslib.LTS.Execution` for finite safe computations. -/
theorem isSafe_finite_to_cslib_execution {ts : TransitionSystem C} {cfgs : List C}
    {hne : cfgs ≠ []} (hsafe : (Computation.finite cfgs hne).IsSafe ts) :
    ts.toLTS.Execution (cfgs.head hne) (List.replicate (cfgs.length - 1) ())
      (cfgs.getLast hne) cfgs := by
  induction cfgs with
  | nil => exact False.elim (hne rfl)
  | cons c rest ih =>
    cases rest with
    | nil =>
      simpa using Cslib.LTS.Execution.refl (lts := ts.toLTS) c
    | cons c₂ rest₂ =>
      have hne' : c₂ :: rest₂ ≠ [] := List.cons_ne_nil _ _
      have hstep : ts.step c c₂ := hsafe 0 (by simp [HasIdx]) (by simp [HasIdx])
      have hsafe' : (Computation.finite (c₂ :: rest₂) hne').IsSafe ts := by
        intro i h₁ h₂
        exact hsafe (i + 1) (Nat.succ_lt_succ h₁) (Nat.succ_lt_succ h₂)
      have hex := ih (hne := hne') hsafe'
      simpa [List.replicate_succ] using Cslib.LTS.Execution.stepL (lts := ts.toLTS) hstep hex

/-- Bridge to `Cslib.LTS.OmegaExecution` for infinite safe computations. -/
theorem isSafe_infinite_to_cslib_omegaExecution {ts : TransitionSystem C} {cfgs : ℕ → C}
    (hsafe : (Computation.infinite cfgs).IsSafe ts) :
    ts.toLTS.OmegaExecution ⟨cfgs⟩ ⟨fun _ => ()⟩ :=
  fun i => hsafe i trivial trivial

/-- Every configuration appearing in a safe run is reachable from `ts.init`. -/
theorem reachable_of_safe_run {ts : TransitionSystem C} {r : Computation C}
    (hrun : r.IsRun ts) (hsafe : r.IsSafe ts) {i : ℕ} (hi : r.HasIdx i) :
    ts.Reachable (r.get i hi) := by
  induction i with
  | zero =>
    rw [get_zero, hrun]
    exact ts.reachable_init
  | succ k ih =>
    have hk : r.HasIdx k := by
      cases r with
      | finite cfgs _ => exact Nat.lt_of_succ_lt hi
      | infinite _ => trivial
    exact ts.reachable_step (ih hk) (hsafe k hk hi)

/-- Every reachable configuration is the last element of a finite safe run. -/
theorem exists_finite_safe_run_of_reachable {ts : TransitionSystem C} {c : C}
    (h : ts.Reachable c) :
    ∃ (cfgs : List C) (hne : cfgs ≠ []),
      (Computation.finite cfgs hne).IsRun ts ∧
      (Computation.finite cfgs hne).IsSafe ts ∧
      cfgs.getLast hne = c := by
  induction h with
  | refl =>
    refine ⟨[ts.init], List.cons_ne_nil _ _, rfl, ?_, rfl⟩
    intro i h₁ h₂
    change i + 1 < 1 at h₂
    omega
  | @tail b d _ hstep ih =>
    rcases ih with ⟨cfgs, hne, hrun, hsafe, hlast⟩
    refine ⟨cfgs ++ [d], List.append_ne_nil_of_right_ne_nil cfgs (List.cons_ne_nil _ _),
      ?_, ?_, by simp⟩
    · simp only [IsRun, first, List.head_append_of_ne_nil hne]
      exact hrun
    · intro i h₁ h₂
      change i < (cfgs ++ [d]).length at h₁
      change i + 1 < (cfgs ++ [d]).length at h₂
      simp only [List.length_append, List.length_singleton] at h₁ h₂
      by_cases hlt : i + 1 < cfgs.length
      · have hi : i < cfgs.length := Nat.lt_of_succ_lt hlt
        simp only [get, List.getElem_append_left hi, List.getElem_append_left hlt]
        exact hsafe i hi hlt
      · have hi_eq : i = cfgs.length - 1 := by omega
        have hi : i < cfgs.length := by
          have := List.length_pos_of_ne_nil hne
          omega
        have hi1 : i + 1 = cfgs.length := by omega
        simp only [get, List.getElem_append_left hi]
        have hright : (cfgs ++ [d])[i + 1]'(by simp; omega) = d := by
          simp [hi1]
        rw [hright]
        have hleft : cfgs[i]'hi = b := by
          have hlast_idx : cfgs.length - 1 < cfgs.length := by
            have := List.length_pos_of_ne_nil hne
            omega
          rw [← hlast, ← List.getElem_length_sub_one_eq_getLast hlast_idx]
          congr 1
        rw [hleft]
        exact hstep

end Computation

/-! ### Multiagent Transition Systems (Section 3.1, `def:transaction`–`def:tbmts`) -/

/-- A configuration over a finite set of agents `Q` and local state space `S` is a map
`↥Q → S` (Definition 3.1, `def:transaction`). -/
abbrev Config {Ag : Type u} (Q : Finset Ag) (S : Type v) := ↥Q → S

/-- An atomic transaction over participants `Q` and local states `S` is a pair of distinct
configurations `src ≠ dst` in `S^Q` (Definition 3.1, `def:transaction`). -/
@[ext]
structure AtomicTransaction {Ag : Type u} (Q : Finset Ag) (S : Type v) : Type (max u v) where
  /-- Pre-transaction configuration over `Q`. -/
  src : Config Q S
  /-- Post-transaction configuration over `Q`. -/
  dst : Config Q S
  /-- Configurations are non-identical (`c ≠ c'`). -/
  ne : src ≠ dst

/-- A multiagent transition system over agents `P` and local states `(S, initLocal)`
(Definition 3.2, `def:mts`). -/
structure MultiagentTS {Ag : Type u} (P : Finset Ag) (S : Type v) : Type (max u v) where
  /-- Designated uniform initial local state `s₀ ∈ S`. -/
  initLocal : S
  /-- Underlying transition system over configurations `S^P`. -/
  ts : TransitionSystem (Config P S)
  /-- Initial configuration is the uniform tuple `{s₀}^P`. -/
  init_eq : ts.init = fun _ => initLocal

/-- An agent `p ∈ P` is stationary in a pair of configurations `(c, c')` if `c p = c' p`
(Definition 3.3, `def:closure`). -/
@[expose] def IsStationary {Ag : Type u} {P : Finset Ag} {S : Type v}
    (c c' : Config P S) (p : ↥P) : Prop :=
  c p = c' p

theorem isStationary_iff {Ag : Type u} {P : Finset Ag} {S : Type v}
    (c c' : Config P S) (p : ↥P) :
    IsStationary c c' p ↔ c p = c' p := Iff.rfl

/-- A transaction packaged together with its finite nonempty participant set `participants`. -/
@[ext]
structure TaggedTransaction (Ag : Type u) (S : Type v) : Type (max u v) where
  /-- Participating agents `Q ⊂ Π`. -/
  participants : Finset Ag
  /-- Participants are nonempty. -/
  nonempty : participants.Nonempty
  /-- Underlying atomic transaction over `participants`. -/
  tx : AtomicTransaction participants S

/-- A tagged transaction is active on all its participants if no participant is stationary. -/
@[expose] def TaggedTransaction.AllActive {Ag : Type u} {S : Type v}
    (t : TaggedTransaction Ag S) : Prop :=
  ∀ q : ↥t.participants, t.tx.src q ≠ t.tx.dst q

/-- Membership of a `P`-transition `(c, c')` in the `P`-closure `t↑P` of a tagged
transaction `t` over `Q ⊆ P` (Definition 3.3, `def:closure`). -/
@[expose] def InClosure {Ag : Type u} {S : Type v} {P : Finset Ag}
    (t : TaggedTransaction Ag S) (hsub : t.participants ⊆ P)
    (c c' : Config P S) : Prop :=
  (∀ (q : Ag) (hq : q ∈ t.participants),
    c ⟨q, hsub hq⟩ = t.tx.src ⟨q, hq⟩ ∧ c' ⟨q, hsub hq⟩ = t.tx.dst ⟨q, hq⟩) ∧
  (∀ (p : ↥P), p.1 ∉ t.participants → IsStationary c c' p)

theorem ne_of_inClosure {Ag : Type u} {S : Type v} {P : Finset Ag}
    {t : TaggedTransaction Ag S} {hsub : t.participants ⊆ P} {c c' : Config P S}
    (h : InClosure t hsub c c') : c ≠ c' := by
  intro hEq
  apply t.tx.ne
  funext ⟨q, hq⟩
  have hq' := h.1 q hq
  rw [← hq'.1, ← hq'.2, hEq]

/-- Distinct all-active transactions have disjoint `P`-closures. -/
theorem eq_of_inClosure_allActive {Ag : Type u} {S : Type v} {P : Finset Ag}
    {t₁ t₂ : TaggedTransaction Ag S}
    {hsub₁ : t₁.participants ⊆ P} {hsub₂ : t₂.participants ⊆ P}
    {c c' : Config P S}
    (ha₁ : t₁.AllActive) (ha₂ : t₂.AllActive)
    (h₁ : InClosure t₁ hsub₁ c c') (h₂ : InClosure t₂ hsub₂ c c') :
    t₁ = t₂ := by
  have hpart : t₁.participants = t₂.participants := by
    ext q
    constructor
    · intro hq
      by_contra hnot
      have hstat := h₂.2 ⟨q, hsub₁ hq⟩ hnot
      have hm := h₁.1 q hq
      exact ha₁ ⟨q, hq⟩ (hm.1.symm.trans (hstat.trans hm.2))
    · intro hq
      by_contra hnot
      have hstat := h₁.2 ⟨q, hsub₂ hq⟩ hnot
      have hm := h₂.1 q hq
      exact ha₂ ⟨q, hq⟩ (hm.1.symm.trans (hstat.trans hm.2))
  cases t₁ with
  | mk Q₁ hne₁ tx₁ =>
    cases t₂ with
    | mk Q₂ hne₂ tx₂ =>
      simp only at hpart
      subst hpart
      congr 1
      ext ⟨q, hq⟩
      · exact (h₁.1 q hq).1.symm.trans (h₂.1 q hq).1
      · exact (h₁.1 q hq).2.symm.trans (h₂.1 q hq).2

/-- The `P`-closure `R↑P` of a set `R` of tagged transactions (Definition 3.3). -/
@[expose] def SetClosureStep {Ag : Type u} {S : Type v} (R : Set (TaggedTransaction Ag S))
    (P : Finset Ag) (c c' : Config P S) : Prop :=
  ∃ (t : TaggedTransaction Ag S) (_ : t ∈ R) (hsub : t.participants ⊆ P),
    InClosure t hsub c c'

/-- The `P`-closure `~↑P` of an equivalence relation `~` on `R` (Definition 3.3). -/
@[expose] def EquivClosure {Ag : Type u} {S : Type v} (R : Set (TaggedTransaction Ag S))
    (rel : TaggedTransaction Ag S → TaggedTransaction Ag S → Prop)
    (P : Finset Ag)
    (tr₁ tr₂ : Transition (SetClosureStep R P)) : Prop :=
  ∃ (t₁ t₂ : TaggedTransaction Ag S) (_ : t₁ ∈ R) (_ : t₂ ∈ R)
    (hsub₁ : t₁.participants ⊆ P) (hsub₂ : t₂.participants ⊆ P),
    rel t₁ t₂ ∧ InClosure t₁ hsub₁ tr₁.src tr₁.dst ∧ InClosure t₂ hsub₂ tr₂.src tr₂.dst

/-- Whenever distinct transactions in `R` over subsets of `P` have disjoint `P`-closures
(for example when all transactions in `R` are all-active), `~↑P` is an equivalence relation
whenever `~` is (Definition 3.3, `main.tex:433`). -/
theorem equivClosure_isEquivalence {Ag : Type u} {S : Type v}
    (R : Set (TaggedTransaction Ag S))
    (rel : TaggedTransaction Ag S → TaggedTransaction Ag S → Prop)
    (P : Finset Ag)
    (hrel : Equivalence rel)
    (hdisj : ∀ {t₁ t₂ : TaggedTransaction Ag S} {hsub₁ : t₁.participants ⊆ P}
      {hsub₂ : t₂.participants ⊆ P} {c c' : Config P S},
      t₁ ∈ R → t₂ ∈ R → InClosure t₁ hsub₁ c c' → InClosure t₂ hsub₂ c c' → t₁ = t₂) :
    Equivalence (EquivClosure R rel P) := by
  refine ⟨?_, ?_, ?_⟩
  · intro tr
    rcases tr.valid with ⟨t, htR, hsub, hcl⟩
    exact ⟨t, t, htR, htR, hsub, hsub, hrel.refl t, hcl, hcl⟩
  · rintro tr₁ tr₂ ⟨t₁, t₂, ht₁, ht₂, hsub₁, hsub₂, h12, hcl₁, hcl₂⟩
    exact ⟨t₂, t₁, ht₂, ht₁, hsub₂, hsub₁, hrel.symm h12, hcl₂, hcl₁⟩
  · rintro tr₁ tr₂ tr₃
      ⟨t₁, t₂, ht₁, ht₂, hsub₁, hsub₂, h12, hcl₁, hcl₂⟩
      ⟨t₂', t₃, ht₂', ht₃, hsub₂', hsub₃, h23, hcl₂', hcl₃⟩
    have htEq : t₂ = t₂' := hdisj ht₂ ht₂' hcl₂ hcl₂'
    subst htEq
    exact ⟨t₁, t₃, ht₁, ht₃, hsub₁, hsub₃, hrel.trans h12 h23, hcl₁, hcl₃⟩

/-- Formalization-note counterexample (`def:closure`, `main.tex:433`): if `R` includes
transactions with stationary participants over overlapping subsets `Q₁ ⊂ Q₂`, then `~↑P`
need not be transitive even when `~` is an equivalence relation on `R`. -/
theorem not_equivClosure_trans_with_stationary :
    ∃ (R : Set (TaggedTransaction Bool ℕ))
      (rel : TaggedTransaction Bool ℕ → TaggedTransaction Bool ℕ → Prop)
      (P : Finset Bool),
      Equivalence rel ∧ ¬ Equivalence (EquivClosure R rel P) := by
  let P : Finset Bool := {false, true}
  let Q₁ : Finset Bool := {false}
  let t₁ : TaggedTransaction Bool ℕ :=
    ⟨Q₁, ⟨false, by simp [Q₁]⟩,
      ⟨fun _ => 0, fun _ => 1, fun h => by
        have := congrFun h ⟨false, by simp [Q₁]⟩
        simp at this⟩⟩
  let t₂ : TaggedTransaction Bool ℕ :=
    ⟨P, ⟨false, by simp [P]⟩,
      ⟨fun _ => 0, fun x => if x.1 = false then 1 else 0, fun h => by
        have := congrFun h ⟨false, by simp [P]⟩
        simp at this⟩⟩
  let t₄ : TaggedTransaction Bool ℕ :=
    ⟨P, ⟨false, by simp [P]⟩,
      ⟨fun x => if x.1 = false then 2 else 0, fun x => if x.1 = false then 3 else 0, fun h => by
        have := congrFun h ⟨false, by simp [P]⟩
        simp at this⟩⟩
  let R : Set (TaggedTransaction Bool ℕ) := {t₁, t₂, t₄}
  let rel : TaggedTransaction Bool ℕ → TaggedTransaction Bool ℕ → Prop :=
    fun a b => a = b ∨ (a = t₂ ∧ b = t₄) ∨ (a = t₄ ∧ b = t₂)
  have ht₁₂ : t₁ ≠ t₂ := by
    intro h
    have hp : Q₁ = P := congrArg TaggedTransaction.participants h
    have hmem : true ∈ Q₁ := hp ▸ (by simp [P])
    simp [Q₁] at hmem
  have ht₁₄ : t₁ ≠ t₄ := by
    intro h
    have hp : Q₁ = P := congrArg TaggedTransaction.participants h
    have hmem : true ∈ Q₁ := hp ▸ (by simp [P])
    simp [Q₁] at hmem
  have ht₂₄ : t₂ ≠ t₄ := by
    intro h
    let eval0 (t : TaggedTransaction Bool ℕ) : Option ℕ :=
      if hp : false ∈ t.participants then some (t.tx.src ⟨false, hp⟩) else none
    have h0 := congrArg eval0 h
    simp [eval0, t₂, t₄, P] at h0
  have hrel : Equivalence rel := by
    refine ⟨fun _ => Or.inl rfl, ?_, ?_⟩
    · rintro a b (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · rintro a b c hab hbc
      rcases hab with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hbc
      · rcases hbc with rfl | ⟨h1, rfl⟩ | ⟨_, rfl⟩
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact False.elim (ht₂₄ h1.symm)
        · exact Or.inl rfl
      · rcases hbc with rfl | ⟨_, rfl⟩ | ⟨h1, rfl⟩
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        · exact Or.inl rfl
        · exact False.elim (ht₂₄ h1)
  refine ⟨R, rel, P, hrel, fun heq => ?_⟩
  let cA : Config P ℕ := fun x => if x.1 = false then 0 else 1
  let cA' : Config P ℕ := fun x => if x.1 = false then 1 else 1
  let cB : Config P ℕ := fun _ => 0
  let cB' : Config P ℕ := fun x => if x.1 = false then 1 else 0
  let cC : Config P ℕ := fun x => if x.1 = false then 2 else 0
  let cC' : Config P ℕ := fun x => if x.1 = false then 3 else 0
  have hsub₁ : t₁.participants ⊆ P := by intro x hx; simp [t₁, Q₁] at hx; simp [P, hx]
  have hsub₂ : t₂.participants ⊆ P := Finset.Subset.refl P
  have hsub₄ : t₄.participants ⊆ P := Finset.Subset.refl P
  have hclA₁ : InClosure t₁ hsub₁ cA cA' := by
    refine ⟨fun q hq => ?_, fun ⟨p, hp⟩ hnot => ?_⟩
    · simp only [t₁, Q₁, Finset.mem_singleton] at hq
      subst hq
      simp [cA, cA', t₁]
    · simp only [t₁, Q₁, Finset.mem_singleton] at hnot
      simp [IsStationary, cA, cA', hnot]
  have hclB₁ : InClosure t₁ hsub₁ cB cB' := by
    refine ⟨fun q hq => ?_, fun ⟨p, hp⟩ hnot => ?_⟩
    · simp only [t₁, Q₁, Finset.mem_singleton] at hq
      subst hq
      simp [cB, cB', t₁]
    · simp only [t₁, Q₁, Finset.mem_singleton] at hnot
      simp [IsStationary, cB, cB', hnot]
  have hclB₂ : InClosure t₂ hsub₂ cB cB' :=
    ⟨fun q hq => by simp [cB, cB', t₂], fun p hp => False.elim (hp p.2)⟩
  have hclC₄ : InClosure t₄ hsub₄ cC cC' :=
    ⟨fun q hq => by simp [cC, cC', t₄], fun p hp => False.elim (hp p.2)⟩
  let trA : Transition (SetClosureStep R P) := ⟨cA, cA', ⟨t₁, Or.inl rfl, hsub₁, hclA₁⟩⟩
  let trB : Transition (SetClosureStep R P) := ⟨cB, cB', ⟨t₁, Or.inl rfl, hsub₁, hclB₁⟩⟩
  let trC : Transition (SetClosureStep R P) :=
    ⟨cC, cC', ⟨t₄, Or.inr (Or.inr rfl), hsub₄, hclC₄⟩⟩
  have hAB : EquivClosure R rel P trA trB :=
    ⟨t₁, t₁, Or.inl rfl, Or.inl rfl, hsub₁, hsub₁, Or.inl rfl, hclA₁, hclB₁⟩
  have hBC : EquivClosure R rel P trB trC :=
    ⟨t₂, t₄, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), hsub₂, hsub₄,
      Or.inr (Or.inl ⟨rfl, rfl⟩), hclB₂, hclC₄⟩
  have hAC : EquivClosure R rel P trA trC := heq.trans hAB hBC
  rcases hAC with ⟨u, v, huR, hvR, hsubu, hsubv, huv, hclu, hclv⟩
  have hu_eq : u = t₁ := by
    rcases huR with rfl | rfl | rfl
    · rfl
    · have := (hclu.1 true (by simp [t₂, P])).1
      simp [trA, cA, t₂] at this
    · have := (hclu.1 false (by simp [t₄, P])).1
      simp [trA, cA, t₄] at this
  have hv_eq : v = t₄ := by
    rcases hvR with rfl | rfl | rfl
    · have := (hclv.1 false (by simp [t₁, Q₁])).1
      simp [trC, cC, t₁] at this
    · have := (hclv.1 false (by simp [t₂, P])).1
      simp [trC, cC, t₂] at this
    · rfl
  subst hu_eq; subst hv_eq
  rcases huv with h | ⟨h, _⟩ | ⟨h, _⟩
  · exact ht₁₄ h
  · exact ht₁₂ h
  · exact ht₁₄ h

/-- Transactions-Based Multiagent Transition System (Definition 3.4, `def:tbmts`). -/
@[expose] def TransactionsBasedMTS {Ag : Type u} {S : Type v}
    (P : Finset Ag) (initLocal : S)
    (R : Set (TaggedTransaction Ag S))
    (rel : TaggedTransaction Ag S → TaggedTransaction Ag S → Prop)
    (hrel : Equivalence rel)
    (hdisj : ∀ {t₁ t₂ : TaggedTransaction Ag S} {hsub₁ : t₁.participants ⊆ P}
      {hsub₂ : t₂.participants ⊆ P} {c c' : Config P S},
      t₁ ∈ R → t₂ ∈ R → InClosure t₁ hsub₁ c c' → InClosure t₂ hsub₂ c c' → t₁ = t₂)
    (mandatoryTx : TaggedTransaction Ag S → Prop)
    (hmand : ∀ {t₁ t₂}, rel t₁ t₂ → (mandatoryTx t₁ ↔ mandatoryTx t₂)) :
    MultiagentTS P S where
  initLocal := initLocal
  ts :=
    { init := fun _ => initLocal
      step := SetClosureStep R P
      ne_of_step := fun ⟨_, _, _, hcl⟩ => ne_of_inClosure hcl
      equiv := EquivClosure R rel P
      isEquivalence := equivClosure_isEquivalence R rel P hrel hdisj
      mandatory := fun tr => ∃ (t : TaggedTransaction Ag S) (_ : t ∈ R)
        (hsub : t.participants ⊆ P), InClosure t hsub tr.src tr.dst ∧ mandatoryTx t
      mandatory_respects := by
        rintro tr₁ tr₂ ⟨t₁, t₂, ht₁, ht₂, hsub₁, hsub₂, h12, hcl₁, hcl₂⟩
        constructor
        · rintro ⟨u, huR, hsubu, hclu, hmu⟩
          have hu : u = t₁ := hdisj huR ht₁ hclu hcl₁
          subst hu
          exact ⟨t₂, ht₂, hsub₂, hcl₂, (hmand h12).mp hmu⟩
        · rintro ⟨u, huR, hsubu, hclu, hmu⟩
          have hu : u = t₂ := hdisj huR ht₂ hclu hcl₂
          subst hu
          exact ⟨t₁, ht₁, hsub₁, hcl₁, (hmand h12).mpr hmu⟩ }
  init_eq := rfl

/-! ### Multiagent Protocols, Interleaving, Obliviousness, Interactivity, Grassroots -/

/-- A multiagent protocol assigns a `MultiagentTS P S` with a uniform initial local state
`initLocal : S` to every nonempty finite subset `P ⊂ Π`. -/
structure Protocol (Ag : Type u) (S : Type v) : Type (max u v) where
  /-- Uniform initial local state `s₀ ∈ S`. -/
  initLocal : S
  /-- Multiagent transition system for each nonempty finite set of agents `P`. -/
  mts : (P : Finset Ag) → P.Nonempty → MultiagentTS P S
  /-- Uniformity of `initLocal` across all agent sets `P`. -/
  initLocal_eq : ∀ P hP, (mts P hP).initLocal = initLocal

/-- Merge two configurations on disjoint finite agent sets `P₁` and `P₂` into a
configuration on `P₁ ∪ P₂`. -/
@[expose] def mergeConfig {Ag : Type u} {S : Type v} [DecidableEq Ag]
    {P₁ P₂ : Finset Ag} (c₁ : Config P₁ S) (c₂ : Config P₂ S) : Config (P₁ ∪ P₂) S :=
  fun ⟨p, hp⟩ =>
    if h₁ : p ∈ P₁ then c₁ ⟨p, h₁⟩
    else c₂ ⟨p, (Finset.mem_union.mp hp).resolve_left h₁⟩

theorem mergeConfig_of_mem_left {Ag : Type u} {S : Type v} [DecidableEq Ag]
    {P₁ P₂ : Finset Ag} (c₁ : Config P₁ S) (c₂ : Config P₂ S) {p : Ag} (hp₁ : p ∈ P₁)
    (hpU : p ∈ P₁ ∪ P₂) :
    mergeConfig c₁ c₂ ⟨p, hpU⟩ = c₁ ⟨p, hp₁⟩ := by
  simp [mergeConfig, hp₁]

theorem mergeConfig_of_not_mem_left {Ag : Type u} {S : Type v} [DecidableEq Ag]
    {P₁ P₂ : Finset Ag} (c₁ : Config P₁ S) (c₂ : Config P₂ S) {p : Ag} (hp₁ : p ∉ P₁)
    (hp₂ : p ∈ P₂) (hpU : p ∈ P₁ ∪ P₂) :
    mergeConfig c₁ c₂ ⟨p, hpU⟩ = c₂ ⟨p, hp₂⟩ := by
  simp [mergeConfig, hp₁]

/-- Project a configuration on `P'` onto a subset `P ⊆ P'`. -/
@[expose] def restrictConfig {Ag : Type u} {S : Type v}
    {P P' : Finset Ag} (hsub : P ⊆ P') (c : Config P' S) : Config P S :=
  fun ⟨p, hp⟩ => c ⟨p, hsub hp⟩

@[simp] theorem restrictConfig_apply {Ag : Type u} {S : Type v}
    {P P' : Finset Ag} (hsub : P ⊆ P') (c : Config P' S) (p : ↥P) :
    restrictConfig hsub c p = c ⟨p.1, hsub p.2⟩ := rfl

theorem restrictConfig_merge_left {Ag : Type u} {S : Type v} [DecidableEq Ag]
    {P₁ P₂ : Finset Ag} (c₁ : Config P₁ S) (c₂ : Config P₂ S) :
    restrictConfig Finset.subset_union_left (mergeConfig c₁ c₂) = c₁ := by
  funext ⟨p, hp⟩
  simp [restrictConfig, mergeConfig, hp]

theorem restrictConfig_merge_right {Ag : Type u} {S : Type v} [DecidableEq Ag]
    {P₁ P₂ : Finset Ag} (hdisj : Disjoint P₁ P₂) (c₁ : Config P₁ S) (c₂ : Config P₂ S) :
    restrictConfig Finset.subset_union_right (mergeConfig c₁ c₂) = c₂ := by
  funext ⟨p, hp⟩
  have hnot : p ∉ P₁ := Finset.disjoint_right.mp hdisj hp
  simp [restrictConfig, mergeConfig, hnot]

/-- A fair interleaving of computations `r₁` (over `P₁`) and `r₂` (over `P₂`) into a
computation `r` over `P₁ ∪ P₂`: each step advances either `r₁` (keeping `P₂` stationary)
or `r₂` (keeping `P₁` stationary), and every valid index of both `r₁` and `r₂` is reached. -/
structure FairInterleaving {Ag : Type u} {S : Type v} [DecidableEq Ag]
    {P₁ P₂ : Finset Ag}
    (r₁ : Computation (Config P₁ S))
    (r₂ : Computation (Config P₂ S))
    (r : Computation (Config (P₁ ∪ P₂) S)) : Type where
  /-- Index in `r₁` at each step of `r`. -/
  idx₁ : ℕ → ℕ
  /-- Index in `r₂` at each step of `r`. -/
  idx₂ : ℕ → ℕ
  /-- Both start at 0. -/
  zero₁ : idx₁ 0 = 0
  zero₂ : idx₂ 0 = 0
  /-- Valid indices in `r₁` and `r₂`. -/
  valid₁ : ∀ i, r.HasIdx i → r₁.HasIdx (idx₁ i)
  valid₂ : ∀ i, r.HasIdx i → r₂.HasIdx (idx₂ i)
  /-- Each configuration of `r` is the merge of the corresponding configurations of `r₁`, `r₂`. -/
  cfg_eq : ∀ i (hi : r.HasIdx i),
    r.get i hi = mergeConfig (r₁.get (idx₁ i) (valid₁ i hi)) (r₂.get (idx₂ i) (valid₂ i hi))
  /-- At every step of `r`, exactly one of `idx₁`, `idx₂` increments by 1 and the other stays
  constant. -/
  step_adv : ∀ i, r.HasIdx (i + 1) →
    (idx₁ (i + 1) = idx₁ i + 1 ∧ idx₂ (i + 1) = idx₂ i) ∨
    (idx₁ (i + 1) = idx₁ i ∧ idx₂ (i + 1) = idx₂ i + 1)
  /-- Exhaustiveness/fairness for `r₁`: every index of `r₁` is reached in `r`. -/
  cover₁ : ∀ u, r₁.HasIdx u → ∃ i, r.HasIdx i ∧ idx₁ i = u
  /-- Exhaustiveness/fairness for `r₂`: every index of `r₂` is reached in `r`. -/
  cover₂ : ∀ v, r₂.HasIdx v → ∃ i, r.HasIdx i ∧ idx₂ i = v

theorem FairInterleaving.idx₁_mono {Ag : Type u} {S : Type v} [DecidableEq Ag]
    {P₁ P₂ : Finset Ag} {r₁ : Computation (Config P₁ S)} {r₂ : Computation (Config P₂ S)}
    {r : Computation (Config (P₁ ∪ P₂) S)} (hint : FairInterleaving r₁ r₂ r)
    {i j : ℕ} (hij : i ≤ j) (hj : r.HasIdx j) :
    hint.idx₁ i ≤ hint.idx₁ j := by
  induction j with
  | zero =>
    have hi : i = 0 := Nat.le_zero.mp hij
    subst hi; exact le_rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · have hk : r.HasIdx k := by
        cases r with
        | finite cfgs _ => exact Nat.lt_of_succ_lt hj
        | infinite _ => trivial
      have h1 := ih (Nat.le_of_lt_succ hlt) hk
      rcases hint.step_adv k hj with ⟨hstep, _⟩ | ⟨hstep, _⟩ <;> omega

theorem FairInterleaving.idx₂_mono {Ag : Type u} {S : Type v} [DecidableEq Ag]
    {P₁ P₂ : Finset Ag} {r₁ : Computation (Config P₁ S)} {r₂ : Computation (Config P₂ S)}
    {r : Computation (Config (P₁ ∪ P₂) S)} (hint : FairInterleaving r₁ r₂ r)
    {i j : ℕ} (hij : i ≤ j) (hj : r.HasIdx j) :
    hint.idx₂ i ≤ hint.idx₂ j := by
  induction j with
  | zero =>
    have hi : i = 0 := Nat.le_zero.mp hij
    subst hi; exact le_rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · have hk : r.HasIdx k := by
        cases r with
        | finite cfgs _ => exact Nat.lt_of_succ_lt hj
        | infinite _ => trivial
      have h1 := ih (Nat.le_of_lt_succ hlt) hk
      rcases hint.step_adv k hj with ⟨_, hstep⟩ | ⟨_, hstep⟩ <;> omega

/-- A protocol is oblivious if for any two disjoint nonempty finite groups `P₁, P₂`, every
fair interleaving of a correct run of `P₁` and a correct run of `P₂` is a correct run of
`P₁ ∪ P₂` (Section 5, `main.tex:589`). -/
@[expose] def IsOblivious {Ag : Type u} {S : Type v} [DecidableEq Ag]
    (prot : Protocol Ag S) : Prop :=
  ∀ (P₁ P₂ : Finset Ag) (h₁ : P₁.Nonempty) (h₂ : P₂.Nonempty) (_hdisj : Disjoint P₁ P₂)
    (r₁ : Computation (Config P₁ S)) (r₂ : Computation (Config P₂ S))
    (r : Computation (Config (P₁ ∪ P₂) S)),
    r₁.IsCorrect (prot.mts P₁ h₁).ts →
    r₂.IsCorrect (prot.mts P₂ h₂).ts →
    FairInterleaving r₁ r₂ r →
    r.IsCorrect (prot.mts (P₁ ∪ P₂) (h₁.mono Finset.subset_union_left)).ts

/-- A protocol is interactive if for any two disjoint nonempty finite groups `P₁, P₂` and any
configuration `c₁` reachable in `P₁`, the combined system `P₁ ∪ P₂` can reach from
`mergeConfig c₁ s₀` a configuration `c'` whose `P₁`-projection is NOT reachable in `P₁`
(so no interleaving of independent runs of `P₁` and `P₂` can produce `c'`,
Section 5, `main.tex:589-591`). -/
@[expose] def IsInteractive {Ag : Type u} {S : Type v} [DecidableEq Ag]
    (prot : Protocol Ag S) : Prop :=
  ∀ (P₁ P₂ : Finset Ag) (h₁ : P₁.Nonempty) (_h₂ : P₂.Nonempty) (_hdisj : Disjoint P₁ P₂)
    (c₁ : Config P₁ S),
    (prot.mts P₁ h₁).ts.Reachable c₁ →
    ∃ c' : Config (P₁ ∪ P₂) S,
      (prot.mts (P₁ ∪ P₂) (h₁.mono Finset.subset_union_left)).ts.ReachableFrom
        (mergeConfig c₁ (fun _ => prot.initLocal)) c' ∧
      ¬ (prot.mts P₁ h₁).ts.Reachable (restrictConfig Finset.subset_union_left c')

/-- A protocol is grassroots if it is both oblivious and interactive
(Section 5, `main.tex:589`). -/
@[expose] def IsGrassroots {Ag : Type u} {S : Type v} [DecidableEq Ag]
    (prot : Protocol Ag S) : Prop :=
  IsOblivious prot ∧ IsInteractive prot

/-! ### General Transactions-Based Protocol Obliviousness Theorem -/

/-- Lift a `P₁`-closure membership to `(P₁ ∪ P₂)`-closure keeping `P₂` stationary. -/
theorem inClosure_merge_left {Ag : Type u} {S : Type v} [DecidableEq Ag]
    {P₁ P₂ : Finset Ag}
    {t : TaggedTransaction Ag S} {hsub : t.participants ⊆ P₁}
    {c₁ c₁' : Config P₁ S} {c₂ : Config P₂ S}
    (hcl : InClosure t hsub c₁ c₁') :
    InClosure t (hsub.trans Finset.subset_union_left)
      (mergeConfig c₁ c₂) (mergeConfig c₁' c₂) := by
  refine ⟨fun q hq => ?_, fun ⟨p, hp⟩ hnot => ?_⟩
  · have hp₁ : q ∈ P₁ := hsub hq
    simp [mergeConfig, hp₁, hcl.1 q hq]
  · by_cases hp₁ : p ∈ P₁
    · simp only [IsStationary, mergeConfig, hp₁, ↓reduceDIte]
      exact hcl.2 ⟨p, hp₁⟩ hnot
    · simp [IsStationary, mergeConfig, hp₁]

/-- Lift a `P₂`-closure membership to `(P₁ ∪ P₂)`-closure keeping `P₁` stationary. -/
theorem inClosure_merge_right {Ag : Type u} {S : Type v} [DecidableEq Ag]
    {P₁ P₂ : Finset Ag} (hdisj : Disjoint P₁ P₂)
    {t : TaggedTransaction Ag S} {hsub : t.participants ⊆ P₂}
    {c₁ : Config P₁ S} {c₂ c₂' : Config P₂ S}
    (hcl : InClosure t hsub c₂ c₂') :
    InClosure t (hsub.trans Finset.subset_union_right)
      (mergeConfig c₁ c₂) (mergeConfig c₁ c₂') := by
  refine ⟨fun q hq => ?_, fun ⟨p, hp⟩ hnot => ?_⟩
  · have hp₂ : q ∈ P₂ := hsub hq
    have hnot₁ : q ∉ P₁ := Finset.disjoint_right.mp hdisj hp₂
    simp [mergeConfig, hnot₁, hcl.1 q hq]
  · by_cases hp₁ : p ∈ P₁
    · simp [IsStationary, mergeConfig, hp₁]
    · have hp₂ : p ∈ P₂ := (Finset.mem_union.mp hp).resolve_left hp₁
      simp only [IsStationary, mergeConfig, hp₁, ↓reduceDIte]
      exact hcl.2 ⟨p, hp₂⟩ hnot

/-- Project a `P₁`-participant transition in `(P₁ ∪ P₂)`-closure back to `P₁`-closure. -/
theorem inClosure_restrict_left {Ag : Type u} {S : Type v} [DecidableEq Ag]
    {P₁ P₂ : Finset Ag}
    {t : TaggedTransaction Ag S} (hsub₁ : t.participants ⊆ P₁)
    {c c' : Config (P₁ ∪ P₂) S}
    (hcl : InClosure t (hsub₁.trans Finset.subset_union_left) c c') :
    InClosure t hsub₁
      (restrictConfig Finset.subset_union_left c)
      (restrictConfig Finset.subset_union_left c') :=
  ⟨fun q hq => hcl.1 q hq, fun ⟨p, hp⟩ hnot => hcl.2 ⟨p, Finset.subset_union_left hp⟩ hnot⟩

/-- Project a `P₂`-participant transition in `(P₁ ∪ P₂)`-closure back to `P₂`-closure. -/
theorem inClosure_restrict_right {Ag : Type u} {S : Type v} [DecidableEq Ag]
    {P₁ P₂ : Finset Ag}
    {t : TaggedTransaction Ag S} (hsub₂ : t.participants ⊆ P₂)
    {c c' : Config (P₁ ∪ P₂) S}
    (hcl : InClosure t (hsub₂.trans Finset.subset_union_right) c c') :
    InClosure t hsub₂
      (restrictConfig Finset.subset_union_right c)
      (restrictConfig Finset.subset_union_right c') :=
  ⟨fun q hq => hcl.1 q hq, fun ⟨p, hp⟩ hnot => hcl.2 ⟨p, Finset.subset_union_right hp⟩ hnot⟩

/-- Helper: given a transactions-based protocol `prot` induced by transaction families `R_P`
that are monotone in `P` (`P ⊆ P' → R_P ⊆ R_P'`), every fair interleaving of a correct run of
`P₁` and a correct run of `P₂` is a safe run of `P₁ ∪ P₂`, and is live (hence correct)
whenever no mandatory transaction enabled in the interleaved run crosses between `P₁` and `P₂`
or lies outside `R_{P₁} ∪ R_{P₂}`. -/
theorem tbmts_interleaving_isCorrect {Ag : Type u} {S : Type v} [DecidableEq Ag]
    (initLocal : S)
    (R : Finset Ag → Set (TaggedTransaction Ag S))
    (rel : TaggedTransaction Ag S → TaggedTransaction Ag S → Prop)
    (hrel : Equivalence rel)
    (hdisjAll : ∀ (P : Finset Ag) {t₁ t₂ : TaggedTransaction Ag S}
      {hsub₁ : t₁.participants ⊆ P} {hsub₂ : t₂.participants ⊆ P} {c c' : Config P S},
      t₁ ∈ R P → t₂ ∈ R P → InClosure t₁ hsub₁ c c' → InClosure t₂ hsub₂ c c' → t₁ = t₂)
    (mandatoryTx : TaggedTransaction Ag S → Prop)
    (hmand : ∀ {t₁ t₂}, rel t₁ t₂ → (mandatoryTx t₁ ↔ mandatoryTx t₂))
    (hR_mono : ∀ {P P' : Finset Ag}, P ⊆ P' → R P ⊆ R P')
    (hrel_parts : ∀ {t₁ t₂}, rel t₁ t₂ → t₁.participants = t₂.participants)
    (P₁ P₂ : Finset Ag) (hdisj : Disjoint P₁ P₂)
    (r₁ : Computation (Config P₁ S)) (r₂ : Computation (Config P₂ S))
    (r : Computation (Config (P₁ ∪ P₂) S))
    (hc₁ : r₁.IsCorrect (TransactionsBasedMTS P₁ initLocal (R P₁) rel hrel
      (hdisjAll P₁) mandatoryTx hmand).ts)
    (hc₂ : r₂.IsCorrect (TransactionsBasedMTS P₂ initLocal (R P₂) rel hrel
      (hdisjAll P₂) mandatoryTx hmand).ts)
    (hint : FairInterleaving r₁ r₂ r)
    (hno_cross : ∀ (i : ℕ) (hi : r.HasIdx i) (t : TaggedTransaction Ag S)
      (_htR : t ∈ R (P₁ ∪ P₂)) (hsub : t.participants ⊆ P₁ ∪ P₂) (c' : Config (P₁ ∪ P₂) S),
      mandatoryTx t → InClosure t hsub (r.get i hi) c' →
      (t ∈ R P₁ ∧ t.participants ⊆ P₁) ∨ (t ∈ R P₂ ∧ t.participants ⊆ P₂)) :
    r.IsCorrect (TransactionsBasedMTS (P₁ ∪ P₂) initLocal (R (P₁ ∪ P₂)) rel hrel
      (hdisjAll (P₁ ∪ P₂)) mandatoryTx hmand).ts := by
  let ts₁ := (TransactionsBasedMTS P₁ initLocal (R P₁) rel hrel
    (hdisjAll P₁) mandatoryTx hmand).ts
  let ts₂ := (TransactionsBasedMTS P₂ initLocal (R P₂) rel hrel
    (hdisjAll P₂) mandatoryTx hmand).ts
  let tsU := (TransactionsBasedMTS (P₁ ∪ P₂) initLocal (R (P₁ ∪ P₂)) rel hrel
    (hdisjAll (P₁ ∪ P₂)) mandatoryTx hmand).ts
  refine ⟨?_, ?_, ?_⟩
  -- 1. IsRun
  · rw [Computation.IsRun, ← Computation.get_zero r, hint.cfg_eq 0 r.hasIdx_zero]
    funext ⟨p, hp⟩
    have h0₁ : r₁.get (hint.idx₁ 0) (hint.valid₁ 0 r.hasIdx_zero) = fun _ => initLocal := by
      have : r₁.get (hint.idx₁ 0) (hint.valid₁ 0 r.hasIdx_zero) = r₁.first := by
        simp [hint.zero₁, Computation.get_zero]
      rw [this, hc₁.1]
      rfl
    have h0₂ : r₂.get (hint.idx₂ 0) (hint.valid₂ 0 r.hasIdx_zero) = fun _ => initLocal := by
      have : r₂.get (hint.idx₂ 0) (hint.valid₂ 0 r.hasIdx_zero) = r₂.first := by
        simp [hint.zero₂, Computation.get_zero]
      rw [this, hc₂.1]
      rfl
    simp [TransactionsBasedMTS, mergeConfig, h0₁, h0₂]
  -- 2. IsSafe
  · intro i h₁ h₂
    rw [hint.cfg_eq i h₁, hint.cfg_eq (i + 1) h₂]
    rcases hint.step_adv i h₂ with ⟨hadv₁, hadv₂⟩ | ⟨hadv₁, hadv₂⟩
    · have hv₁ : r₁.HasIdx (hint.idx₁ i + 1) := hadv₁ ▸ hint.valid₁ (i + 1) h₂
      have hstep₁ : ts₁.step (r₁.get (hint.idx₁ i) (hint.valid₁ i h₁))
          (r₁.get (hint.idx₁ i + 1) hv₁) :=
        hc₁.2.1 (hint.idx₁ i) (hint.valid₁ i h₁) hv₁
      rcases hstep₁ with ⟨t, htR₁, hsub₁, hcl₁⟩
      have hget₁ : r₁.get (hint.idx₁ (i + 1)) (hint.valid₁ (i + 1) h₂) =
          r₁.get (hint.idx₁ i + 1) hv₁ := by
        congr 1
      have hget₂ : r₂.get (hint.idx₂ (i + 1)) (hint.valid₂ (i + 1) h₂) =
          r₂.get (hint.idx₂ i) (hint.valid₂ i h₁) := by
        congr 1
      rw [hget₁, hget₂]
      exact ⟨t, hR_mono Finset.subset_union_left htR₁, hsub₁.trans Finset.subset_union_left,
        inClosure_merge_left hcl₁⟩
    · have hv₂ : r₂.HasIdx (hint.idx₂ i + 1) := hadv₂ ▸ hint.valid₂ (i + 1) h₂
      have hstep₂ : ts₂.step (r₂.get (hint.idx₂ i) (hint.valid₂ i h₁))
          (r₂.get (hint.idx₂ i + 1) hv₂) :=
        hc₂.2.1 (hint.idx₂ i) (hint.valid₂ i h₁) hv₂
      rcases hstep₂ with ⟨t, htR₂, hsub₂, hcl₂⟩
      have hget₁ : r₁.get (hint.idx₁ (i + 1)) (hint.valid₁ (i + 1) h₂) =
          r₁.get (hint.idx₁ i) (hint.valid₁ i h₁) := by
        congr 1
      have hget₂ : r₂.get (hint.idx₂ (i + 1)) (hint.valid₂ (i + 1) h₂) =
          r₂.get (hint.idx₂ i + 1) hv₂ := by
        congr 1
      rw [hget₁, hget₂]
      exact ⟨t, hR_mono Finset.subset_union_right htR₂, hsub₂.trans Finset.subset_union_right,
        inClosure_merge_right hdisj hcl₂⟩
  -- 3. IsLive
  · intro k hk tr hmand_tr hall
    -- Inspect the transaction enabled at step `k` in `[tr]`
    obtain ⟨c'k, hstepk, heqk⟩ := hall k hk (le_refl k)
    rcases heqk with ⟨tk, ttr, htkR, httrR, hsubk, hsubtr, hrelk, hclk, hcltr⟩
    dsimp only at hclk
    rcases hmand_tr with ⟨u, huR, hsubu, hclu, hmu⟩
    have hut : u = ttr := hdisjAll (P₁ ∪ P₂) huR httrR hclu hcltr
    subst hut
    have hmk : mandatoryTx tk := (hmand hrelk).mpr hmu
    rcases hno_cross k hk tk htkR hsubk c'k hmk hclk with ⟨htkR₁, hsubk₁⟩ | ⟨htkR₂, hsubk₂⟩
    · -- Case 1: The class `[tr]` belongs to `P₁`.
      let c₁k := r₁.get (hint.idx₁ k) (hint.valid₁ k hk)
      let c₁k' := restrictConfig Finset.subset_union_left c'k
      have hclk₁ : InClosure tk hsubk₁ c₁k c₁k' := by
        have h' := inClosure_restrict_left hsubk₁ hclk
        rw [hint.cfg_eq k hk, restrictConfig_merge_left] at h'
        exact h'
      let tr₁ : Transition ts₁.step := ⟨c₁k, c₁k', ⟨tk, htkR₁, hsubk₁, hclk₁⟩⟩
      have hmand₁ : ts₁.mandatory tr₁ := ⟨tk, htkR₁, hsubk₁, hclk₁, hmk⟩
      have hall₁ : ∀ (v : ℕ) (hv : r₁.HasIdx v), hint.idx₁ k ≤ v →
          ts₁.ClassEnabled tr₁ (r₁.get v hv) := by
        intro v hv hkv
        obtain ⟨i, hi, hiv⟩ := hint.cover₁ v hv
        have hj_ex : ∃ j, r.HasIdx j ∧ k ≤ j ∧ hint.idx₁ j = v := by
          by_cases hki : k ≤ i
          · exact ⟨i, hi, hki, hiv⟩
          · have hik : i ≤ k := Nat.le_of_not_ge hki
            have hle : hint.idx₁ i ≤ hint.idx₁ k := hint.idx₁_mono hik hk
            have heq : hint.idx₁ k = v := le_antisymm hkv (hiv ▸ hle)
            exact ⟨k, hk, le_refl k, heq⟩
        obtain ⟨j, hj, hkj, hjv⟩ := hj_ex
        obtain ⟨c'j, hstepj, heqj⟩ := hall j hj hkj
        rcases heqj with ⟨tj, ttr', htjR, httr'R, hsubj, hsubtr', hrelj, hclj, hcltr'⟩
        dsimp only at hclj
        have httrEq : ttr' = u := hdisjAll (P₁ ∪ P₂) httr'R httrR hcltr' hcltr
        subst httrEq
        have hreljk : rel tj tk := hrel.trans hrelj (hrel.symm hrelk)
        have hmj : mandatoryTx tj := (hmand hreljk).mpr hmk
        rcases hno_cross j hj tj htjR hsubj c'j hmj hclj with ⟨htjR₁, hsubj₁⟩ | ⟨_, hsubj₂⟩
        · have hclj₁ : InClosure tj hsubj₁ (r₁.get v hv)
              (restrictConfig Finset.subset_union_left c'j) := by
            have h' := inClosure_restrict_left hsubj₁ hclj
            rw [hint.cfg_eq j hj, restrictConfig_merge_left] at h'
            simpa [hjv] using h'
          exact ⟨restrictConfig Finset.subset_union_left c'j,
            ⟨tj, htjR₁, hsubj₁, hclj₁⟩,
            ⟨tj, tk, htjR₁, htkR₁, hsubj₁, hsubk₁, hreljk, hclj₁, hclk₁⟩⟩
        · have hpeq : tj.participants = tk.participants := hrel_parts hreljk
          obtain ⟨q, hq⟩ := tj.nonempty
          exact False.elim (Finset.disjoint_left.mp hdisj (hsubk₁ (hpeq ▸ hq)) (hsubj₂ hq))
      obtain ⟨v, hv₁, hv₂, hstepv, hkv, heqv⟩ := hc₁.2.2 (hint.idx₁ k)
        (hint.valid₁ k hk) tr₁ hmand₁ hall₁
      obtain ⟨j₂, hj₂, hj₂v⟩ := hint.cover₁ (v + 1) hv₂
      have hpred : ∃ m, r.HasIdx m ∧ hint.idx₁ m = v + 1 := ⟨j₂, hj₂, hj₂v⟩
      classical
      let m := Nat.find hpred
      have hm_spec : r.HasIdx m ∧ hint.idx₁ m = v + 1 := Nat.find_spec hpred
      have hm_pos : 0 < m := by
        by_contra h0
        have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
        have := hm_spec.2
        rw [hm0, hint.zero₁] at this
        exact Nat.noConfusion this
      let i := m - 1
      have hi_succ : i + 1 = m := Nat.sub_add_cancel hm_pos
      have hi₂ : r.HasIdx (i + 1) := hi_succ ▸ hm_spec.1
      have hi₁ : r.HasIdx i := by
        cases r with
        | finite cfgs _ => exact Nat.lt_of_succ_lt hi₂
        | infinite _ => trivial
      have hi_lt : hint.idx₁ i < v + 1 := by
        have hle := hint.idx₁_mono (Nat.le_add_right i 1) hi₂
        rw [hi_succ, hm_spec.2] at hle
        have hne : hint.idx₁ i ≠ v + 1 := by
          intro hEq
          have hmin := Nat.find_min hpred (m := i) (by omega)
          exact hmin ⟨hi₁, hEq⟩
        omega
      have hi_eq : hint.idx₁ i = v ∧ hint.idx₂ (i + 1) = hint.idx₂ i := by
        rcases hint.step_adv i hi₂ with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [hi_succ, hm_spec.2] at h1
          exact ⟨by omega, h2⟩
        · rw [hi_succ, hm_spec.2] at h1
          omega
      have hki : k ≤ i := by
        by_contra hlt
        have hik : i + 1 ≤ k := by omega
        have hmono := hint.idx₁_mono hik hk
        rw [hi_succ, hm_spec.2] at hmono
        omega
      rcases heqv with ⟨tv, tk', htvR₁, htk'R₁, hsubv₁, hsubk'₁, hrelv, hclv₁, hclk'₁⟩
      dsimp only at hclv₁ hclk'₁
      have htkEq : tk' = tk := hdisjAll P₁ htk'R₁ htkR₁ hclk'₁ hclk₁
      subst htkEq
      have hclvU : InClosure tv (hsubv₁.trans Finset.subset_union_left)
          (r.get i hi₁) (r.get (i + 1) hi₂) := by
        rw [hint.cfg_eq i hi₁, hint.cfg_eq (i + 1) hi₂]
        have hget₁ : r₁.get (hint.idx₁ i) (hint.valid₁ i hi₁) = r₁.get v hv₁ := by
          congr 1; exact hi_eq.1
        have hget₁' : r₁.get (hint.idx₁ (i + 1)) (hint.valid₁ (i + 1) hi₂) =
            r₁.get (v + 1) hv₂ := by
          congr 1; rw [hi_succ]; exact hm_spec.2
        have hget₂' : r₂.get (hint.idx₂ (i + 1)) (hint.valid₂ (i + 1) hi₂) =
            r₂.get (hint.idx₂ i) (hint.valid₂ i hi₁) := by
          congr 1; exact hi_eq.2
        rw [hget₁, hget₁', hget₂']
        exact inClosure_merge_left hclv₁
      have hstepi : tsU.step (r.get i hi₁) (r.get (i + 1) hi₂) :=
        ⟨tv, hR_mono Finset.subset_union_left htvR₁, hsubv₁.trans Finset.subset_union_left, hclvU⟩
      exact ⟨i, hi₁, hi₂, hstepi, hki,
        ⟨tv, u, hR_mono Finset.subset_union_left htvR₁, httrR,
          hsubv₁.trans Finset.subset_union_left, hsubtr,
          hrel.trans hrelv hrelk, hclvU, hcltr⟩⟩
    · -- Case 2: The class `[tr]` belongs to `P₂` (symmetric).
      let c₂k := r₂.get (hint.idx₂ k) (hint.valid₂ k hk)
      let c₂k' := restrictConfig Finset.subset_union_right c'k
      have hclk₂ : InClosure tk hsubk₂ c₂k c₂k' := by
        have h' := inClosure_restrict_right hsubk₂ hclk
        rw [hint.cfg_eq k hk, restrictConfig_merge_right hdisj] at h'
        exact h'
      let tr₂ : Transition ts₂.step := ⟨c₂k, c₂k', ⟨tk, htkR₂, hsubk₂, hclk₂⟩⟩
      have hmand₂ : ts₂.mandatory tr₂ := ⟨tk, htkR₂, hsubk₂, hclk₂, hmk⟩
      have hall₂ : ∀ (v : ℕ) (hv : r₂.HasIdx v), hint.idx₂ k ≤ v →
          ts₂.ClassEnabled tr₂ (r₂.get v hv) := by
        intro v hv hkv
        obtain ⟨i, hi, hiv⟩ := hint.cover₂ v hv
        have hj_ex : ∃ j, r.HasIdx j ∧ k ≤ j ∧ hint.idx₂ j = v := by
          by_cases hki : k ≤ i
          · exact ⟨i, hi, hki, hiv⟩
          · have hik : i ≤ k := Nat.le_of_not_ge hki
            have hle : hint.idx₂ i ≤ hint.idx₂ k := hint.idx₂_mono hik hk
            have heq : hint.idx₂ k = v := le_antisymm hkv (hiv ▸ hle)
            exact ⟨k, hk, le_refl k, heq⟩
        obtain ⟨j, hj, hkj, hjv⟩ := hj_ex
        obtain ⟨c'j, hstepj, heqj⟩ := hall j hj hkj
        rcases heqj with ⟨tj, ttr', htjR, httr'R, hsubj, hsubtr', hrelj, hclj, hcltr'⟩
        dsimp only at hclj
        have httrEq : ttr' = u := hdisjAll (P₁ ∪ P₂) httr'R httrR hcltr' hcltr
        subst httrEq
        have hreljk : rel tj tk := hrel.trans hrelj (hrel.symm hrelk)
        have hmj : mandatoryTx tj := (hmand hreljk).mpr hmk
        rcases hno_cross j hj tj htjR hsubj c'j hmj hclj with ⟨_, hsubj₁⟩ | ⟨htjR₂, hsubj₂⟩
        · have hpeq : tj.participants = tk.participants := hrel_parts hreljk
          obtain ⟨q, hq⟩ := tj.nonempty
          exact False.elim (Finset.disjoint_left.mp hdisj (hsubj₁ hq) (hsubk₂ (hpeq ▸ hq)))
        · have hclj₂ : InClosure tj hsubj₂ (r₂.get v hv)
              (restrictConfig Finset.subset_union_right c'j) := by
            have h' := inClosure_restrict_right hsubj₂ hclj
            rw [hint.cfg_eq j hj, restrictConfig_merge_right hdisj] at h'
            simpa [hjv] using h'
          exact ⟨restrictConfig Finset.subset_union_right c'j,
            ⟨tj, htjR₂, hsubj₂, hclj₂⟩,
            ⟨tj, tk, htjR₂, htkR₂, hsubj₂, hsubk₂, hreljk, hclj₂, hclk₂⟩⟩
      obtain ⟨v, hv₁, hv₂, hstepv, hkv, heqv⟩ := hc₂.2.2 (hint.idx₂ k)
        (hint.valid₂ k hk) tr₂ hmand₂ hall₂
      obtain ⟨j₂, hj₂, hj₂v⟩ := hint.cover₂ (v + 1) hv₂
      have hpred : ∃ m, r.HasIdx m ∧ hint.idx₂ m = v + 1 := ⟨j₂, hj₂, hj₂v⟩
      classical
      let m := Nat.find hpred
      have hm_spec : r.HasIdx m ∧ hint.idx₂ m = v + 1 := Nat.find_spec hpred
      have hm_pos : 0 < m := by
        by_contra h0
        have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
        have := hm_spec.2
        rw [hm0, hint.zero₂] at this
        exact Nat.noConfusion this
      let i := m - 1
      have hi_succ : i + 1 = m := Nat.sub_add_cancel hm_pos
      have hi₂ : r.HasIdx (i + 1) := hi_succ ▸ hm_spec.1
      have hi₁ : r.HasIdx i := by
        cases r with
        | finite cfgs _ => exact Nat.lt_of_succ_lt hi₂
        | infinite _ => trivial
      have hi_lt : hint.idx₂ i < v + 1 := by
        have hle := hint.idx₂_mono (Nat.le_add_right i 1) hi₂
        rw [hi_succ, hm_spec.2] at hle
        have hne : hint.idx₂ i ≠ v + 1 := by
          intro hEq
          have hmin := Nat.find_min hpred (m := i) (by omega)
          exact hmin ⟨hi₁, hEq⟩
        omega
      have hi_eq : hint.idx₂ i = v ∧ hint.idx₁ (i + 1) = hint.idx₁ i := by
        rcases hint.step_adv i hi₂ with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [hi_succ, hm_spec.2] at h2
          omega
        · rw [hi_succ, hm_spec.2] at h2
          exact ⟨by omega, h1⟩
      have hki : k ≤ i := by
        by_contra hlt
        have hik : i + 1 ≤ k := by omega
        have hmono := hint.idx₂_mono hik hk
        rw [hi_succ, hm_spec.2] at hmono
        omega
      rcases heqv with ⟨tv, tk', htvR₂, htk'R₂, hsubv₂, hsubk'₂, hrelv, hclv₂, hclk'₂⟩
      dsimp only at hclv₂ hclk'₂
      have htkEq : tk' = tk := hdisjAll P₂ htk'R₂ htkR₂ hclk'₂ hclk₂
      subst htkEq
      have hclvU : InClosure tv (hsubv₂.trans Finset.subset_union_right)
          (r.get i hi₁) (r.get (i + 1) hi₂) := by
        rw [hint.cfg_eq i hi₁, hint.cfg_eq (i + 1) hi₂]
        have hget₂ : r₂.get (hint.idx₂ i) (hint.valid₂ i hi₁) = r₂.get v hv₁ := by
          congr 1; exact hi_eq.1
        have hget₂' : r₂.get (hint.idx₂ (i + 1)) (hint.valid₂ (i + 1) hi₂) =
            r₂.get (v + 1) hv₂ := by
          congr 1; rw [hi_succ]; exact hm_spec.2
        have hget₁' : r₁.get (hint.idx₁ (i + 1)) (hint.valid₁ (i + 1) hi₂) =
            r₁.get (hint.idx₁ i) (hint.valid₁ i hi₁) := by
          congr 1; exact hi_eq.2
        rw [hget₁', hget₂, hget₂']
        exact inClosure_merge_right hdisj hclv₂
      have hstepi : tsU.step (r.get i hi₁) (r.get (i + 1) hi₂) :=
        ⟨tv, hR_mono Finset.subset_union_right htvR₂, hsubv₂.trans Finset.subset_union_right, hclvU⟩
      exact ⟨i, hi₁, hi₂, hstepi, hki,
        ⟨tv, u, hR_mono Finset.subset_union_right htvR₂, httrR,
          hsubv₂.trans Finset.subset_union_right, hsubtr,
          hrel.trans hrelv hrelk, hclvU, hcltr⟩⟩

end Papers.arxiv_2607_21189
