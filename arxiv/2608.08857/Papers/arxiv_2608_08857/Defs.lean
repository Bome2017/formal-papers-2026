module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Britikov, Martin Blicha, Grigory
   Fedyukovich, Natasha Sharygina, "Termination analysis with interpolation-based transition
   invariant generation", arXiv:2608.08857v1, https://arxiv.org/abs/2608.08857. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Relation.Defs
public import Cslib.Foundations.Relation.RelatesInSteps
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Logic.Relation
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Int.Order.Basic
import Mathlib.Order.WellFounded

/-!
# Preliminaries for Interpolation-Based Transition Invariant Generation

This module formalizes the foundational definitions from Section 2 (`Sec:Preliminaries`) and
Section 3.1 of Britikov, Blicha, Fedyukovich, and Sharygina, *Termination analysis with
interpolation-based transition invariant generation* (`arXiv:2608.08857v1`):

- Transition systems `⟨Init, Tr, X⟩`, finite traces `Trⁿ`, reachability `R`, and safety problems
  `⟨Init, Tr, Bad, X⟩` with inductive invariants (`main.tex:404-423`).
- Infinite-execution termination and nontermination (standard Podelski–Rybalchenko semantics)
  alongside the bounded-length / unbounded-length characterizations (`main.tex:426-445`) and
  their equivalence via König's lemma for finitely branching systems.
- Recurrent sets (Definition 1, `main.tex:430-434`), transition invariants (Definition 2,
  `main.tex:448-451`), well-founded relations and ranking functions (Definition 3,
  `main.tex:453-460`), disjunctively well-founded relations (Definition 4, `main.tex:465-467`),
  Craig interpolants (`main.tex:470-474`), sink states (Definition 5, `main.tex:482-486`), and
  coverage formulas (Definition 6, `main.tex:803-811`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2608_08857

universe u v

/-! ## Transition Systems and Safety Problems -/

/-- A transition system `⟨Init, Tr, X⟩` over state space `State` (`main.tex:404-406`). -/
@[ext]
structure TransitionSystem (State : Type u) where
  /-- Set encoding the initial states `Init(X)`. -/
  init : Set State
  /-- Set of pairs encoding the binary transition relation `Tr(X, X')`. -/
  tr : Set (State × State)

/-- A safety problem `P = ⟨Init, Tr, Bad, X⟩` (`main.tex:410-411`). -/
@[ext]
structure SafetyProblem (State : Type u) extends TransitionSystem State where
  /-- Set encoding the unsafe (bad) states `Bad(X)`. -/
  bad : Set State

namespace TransitionSystem

variable {State : Type u} (ts : TransitionSystem State)

/-- Curried transition relation `Tr(s, s')`, i.e. `(s, s') ∈ ts.tr`. -/
abbrev step (s s' : State) : Prop :=
  (s, s') ∈ ts.tr

/-- Characterization of `step`. -/
theorem step_iff (s s' : State) : ts.step s s' ↔ (s, s') ∈ ts.tr :=
  Iff.rfl

/-- A finite transition trace `Trⁿ(X⁽⁰⁾, ..., X⁽ⁿ⁾)` of length `n` (`main.tex:407-408`). -/
def Trace (n : ℕ) (xs : Fin (n + 1) → State) : Prop :=
  ∀ i : Fin n, ts.step (xs i.castSucc) (xs i.succ)

/-- Characterization of `Trace`. -/
theorem trace_iff {n : ℕ} {xs : Fin (n + 1) → State} :
    ts.Trace n xs ↔ ∀ i : Fin n, ts.step (xs i.castSucc) (xs i.succ) :=
  Iff.rfl

/-- Reachable states `R(X)` of `ts`: states reachable in zero or more steps from `Init`
(`main.tex:450`). -/
def Reachable (s : State) : Prop :=
  ∃ s₀, s₀ ∈ ts.init ∧ Relation.ReflTransGen ts.step s₀ s

/-- Characterization of `Reachable`. -/
theorem reachable_iff {s : State} :
    ts.Reachable s ↔ ∃ s₀, s₀ ∈ ts.init ∧ Relation.ReflTransGen ts.step s₀ s :=
  Iff.rfl

/-- Sink states `Sink(X) ↔ ¬ ∃ X', Tr(X, X')` (Definition 5, `main.tex:482-486`), matching
`Relation.Normal ts.step`. -/
def sink (s : State) : Prop :=
  Relation.Normal ts.step s

/-- Every state in `sink` has no outgoing transition. -/
theorem sink_iff {s : State} : ts.sink s ↔ ¬ ∃ s', ts.step s s' :=
  Iff.rfl

/-- An infinite execution `s₀ → s₁ → s₂ → ...` starting from an initial state. -/
structure InfiniteRun (f : ℕ → State) : Prop where
  /-- The starting state `f 0` is initial. -/
  init_zero : f 0 ∈ ts.init
  /-- Every consecutive pair `(f i, f (i + 1))` is a valid transition. -/
  step : ∀ i, ts.step (f i) (f (i + 1))

/-- Standard nontermination: there exists an infinite execution starting from an initial state. -/
def Nonterminating : Prop :=
  ∃ f : ℕ → State, ts.InfiniteRun f

/-- Characterization of `Nonterminating`. -/
theorem nonterminating_iff : ts.Nonterminating ↔ ∃ f : ℕ → State, ts.InfiniteRun f :=
  Iff.rfl

/-- Standard termination (Podelski–Rybalchenko 2004): there is no infinite execution starting
from an initial state. -/
def Terminating : Prop :=
  ¬ ts.Nonterminating

/-- Characterization of `Terminating`. -/
theorem terminating_iff : ts.Terminating ↔ ¬ ts.Nonterminating :=
  Iff.rfl

/-- The literal unbounded-trace-length formulation of nontermination from `main.tex:426-428`:
`∃ x, Init(x) ∧ ∀ n, ∃ x₁ ... xₙ, Trⁿ(x, x₁, ..., xₙ)`. -/
def UnboundedNonterminating : Prop :=
  ∃ s₀, s₀ ∈ ts.init ∧ ∀ n, ∃ sₙ, Relation.RelatesInSteps ts.step s₀ sₙ n

/-- Characterization of `UnboundedNonterminating`. -/
theorem unboundedNonterminating_iff :
    ts.UnboundedNonterminating ↔
      ∃ s₀, s₀ ∈ ts.init ∧ ∀ n, ∃ sₙ, Relation.RelatesInSteps ts.step s₀ sₙ n :=
  Iff.rfl

/-- The literal bounded-trace-length formulation of termination from `main.tex:443-445`:
`∀ x, Init(x) → ∃ n, ¬ ∃ x₁ ... xₙ, Trⁿ(x, x₁, ..., xₙ)`. -/
def BoundedTerminating : Prop :=
  ∀ s₀, s₀ ∈ ts.init → ∃ n, ¬ ∃ sₙ, Relation.RelatesInSteps ts.step s₀ sₙ n

/-- Characterization of `BoundedTerminating`. -/
theorem boundedTerminating_iff :
    ts.BoundedTerminating ↔
      ∀ s₀, s₀ ∈ ts.init → ∃ n, ¬ ∃ sₙ, Relation.RelatesInSteps ts.step s₀ sₙ n :=
  Iff.rfl

/-- A transition system is finitely branching if every state has finitely many successors. -/
def FinitelyBranching : Prop :=
  ∀ s, {s' | ts.step s s'}.Finite

/-- Characterization of `FinitelyBranching`. -/
theorem finitelyBranching_iff : ts.FinitelyBranching ↔ ∀ s, {s' | ts.step s s'}.Finite :=
  Iff.rfl

/-- The initial safety problem `⟨Init, Tr, Sink, X⟩` associated with `ts` (`main.tex:496`). -/
def toSinkSafetyProblem : SafetyProblem State where
  init := ts.init
  tr := ts.tr
  bad := { s | ts.sink s }

/-- The initial states of `ts.toSinkSafetyProblem` coincide with `ts.init`. -/
theorem toSinkSafetyProblem_init : ts.toSinkSafetyProblem.init = ts.init := by
  rfl

/-- The transition relation of `ts.toSinkSafetyProblem` coincides with `ts.tr`. -/
theorem toSinkSafetyProblem_tr : ts.toSinkSafetyProblem.tr = ts.tr := by
  rfl

/-- The bad states of `ts.toSinkSafetyProblem` are the sink states `{ s | ts.sink s }`. -/
@[simp]
theorem toSinkSafetyProblem_bad : ts.toSinkSafetyProblem.bad = { s | ts.sink s } := by
  rfl

/-- The underlying transition system of `ts.toSinkSafetyProblem` is `ts`. -/
@[simp]
theorem toSinkSafetyProblem_toTransitionSystem :
    ts.toSinkSafetyProblem.toTransitionSystem = ts := by
  rfl

/-- A state `s` terminates if no infinite `ts.step`-run starts at `s`. -/
def StateTerminates (s : State) : Prop :=
  ¬ ∃ f : ℕ → State, f 0 = s ∧ ∀ i, ts.step (f i) (f (i + 1))

/-- Characterization of `StateTerminates`. -/
theorem stateTerminates_iff {s : State} :
    ts.StateTerminates s ↔ ¬ ∃ f : ℕ → State, f 0 = s ∧ ∀ i, ts.step (f i) (f (i + 1)) :=
  Iff.rfl

/-- Initial states are reachable. -/
theorem reachable_of_init {s : State} (h : s ∈ ts.init) : ts.Reachable s :=
  ⟨s, h, Relation.ReflTransGen.refl⟩

/-- Reachability is preserved by single transitions. -/
theorem reachable_step {s s' : State} (hr : ts.Reachable s) (ht : ts.step s s') :
    ts.Reachable s' := by
  obtain ⟨s₀, hinit, hrtc⟩ := hr
  exact ⟨s₀, hinit, Relation.ReflTransGen.tail hrtc ht⟩

/-- Reachability is preserved by multi-step transitions. -/
theorem reachable_of_reflTransGen {s s' : State} (hr : ts.Reachable s)
    (ht : Relation.ReflTransGen ts.step s s') : ts.Reachable s' := by
  obtain ⟨s₀, hinit, hrtc⟩ := hr
  exact ⟨s₀, hinit, hrtc.trans ht⟩

/-- Reachability is equivalent to `RelatesInSteps` from some initial state. -/
theorem reachable_iff_exists_relatesInSteps {s : State} :
    ts.Reachable s ↔ ∃ n s₀, s₀ ∈ ts.init ∧ Relation.RelatesInSteps ts.step s₀ s n := by
  constructor
  · rintro ⟨s₀, hinit, hrtc⟩
    obtain ⟨n, hsteps⟩ := hrtc.relatesInSteps
    exact ⟨n, s₀, hinit, hsteps⟩
  · rintro ⟨n, s₀, hinit, hsteps⟩
    exact ⟨s₀, hinit, hsteps.reflTransGen⟩

/-- Existence of an explicit `n`-step trace `xs : Fin (n + 1) → State` from `a` to `b` is
equivalent to `Relation.RelatesInSteps ts.step a b n`. -/
theorem exists_trace_iff_relatesInSteps {n : ℕ} {a b : State} :
    (∃ xs : Fin (n + 1) → State, xs 0 = a ∧ xs (Fin.last n) = b ∧ ts.Trace n xs) ↔
      Relation.RelatesInSteps ts.step a b n := by
  induction n generalizing b with
  | zero =>
    constructor
    · rintro ⟨xs, h0, hlast, _⟩
      have hEq : a = b := by rw [← h0, ← hlast]; rfl
      rw [hEq]
      exact Relation.RelatesInSteps.refl b
    · intro h
      have hEq : a = b := h.zero
      subst hEq
      exact ⟨fun _ ↦ a, rfl, rfl, fun i ↦ Fin.elim0 i⟩
  | succ n ih =>
    constructor
    · rintro ⟨xs, h0, hlast, htr⟩
      let xs' : Fin (n + 1) → State := fun i ↦ xs i.castSucc
      have hprev : Relation.RelatesInSteps ts.step a (xs (Fin.last n).castSucc) n := by
        apply (ih (b := xs (Fin.last n).castSucc)).mp
        refine ⟨xs', h0, rfl, fun i ↦ ?_⟩
        exact htr i.castSucc
      have hstep : ts.step (xs (Fin.last n).castSucc) b := by
        rw [← hlast]
        exact htr (Fin.last n)
      exact Relation.RelatesInSteps.tail a _ b n hprev hstep
    · intro h
      obtain ⟨mid, hprev, hstep⟩ := h.succ
      obtain ⟨xs', h0, hlast', htr'⟩ := (ih (b := mid)).mpr hprev
      refine ⟨Fin.snoc xs' b, ?_, ?_, ?_⟩
      · simp [Fin.snoc, h0]
      · simp [Fin.snoc]
      · intro i
        by_cases hi : i.val < n
        · let j : Fin n := ⟨i.val, hi⟩
          have h1 : i.castSucc = j.castSucc.castSucc := by ext; rfl
          have h2 : i.succ = j.succ.castSucc := by ext; rfl
          rw [h1, h2, Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact htr' j
        · have hval : i.val = n := by omega
          have h1 : i.castSucc = (Fin.last n).castSucc := by ext; exact hval
          have h2 : i.succ = Fin.last (n + 1) := by ext; simp [hval]
          rw [h1, h2, Fin.snoc_castSucc, Fin.snoc_last, hlast']
          exact hstep

/-- Every initial state of an infinite run does not terminate, and conversely. -/
theorem terminating_iff_forall_init_stateTerminates :
    ts.Terminating ↔ ∀ s, s ∈ ts.init → ts.StateTerminates s := by
  constructor
  · intro hterm s hinit ⟨f, hf0, hftr⟩
    exact hterm ⟨f, ⟨hf0 ▸ hinit, hftr⟩⟩
  · intro hall ⟨f, hrun⟩
    exact hall (f 0) hrun.init_zero ⟨f, rfl, hrun.step⟩

/-- Nontermination is the negation of termination. -/
theorem nonterminating_iff_not_terminating : ts.Nonterminating ↔ ¬ ts.Terminating := by
  classical
  simp [Terminating]

/-- Any infinite run witnesses arbitrarily long finite traces (`main.tex:428`). -/
theorem unboundedNonterminating_of_nonterminating (h : ts.Nonterminating) :
    ts.UnboundedNonterminating := by
  obtain ⟨f, hrun⟩ := h
  refine ⟨f 0, hrun.init_zero, fun n ↦ ⟨f n, ?_⟩⟩
  induction n with
  | zero => exact Relation.RelatesInSteps.refl (f 0)
  | succ k ih => exact Relation.RelatesInSteps.tail (f 0) (f k) (f (k + 1)) k ih (hrun.step k)

/-- Uniformly bounded trace length from every initial state implies standard termination. -/
theorem terminating_of_boundedTerminating (h : ts.BoundedTerminating) : ts.Terminating := by
  intro hnt
  obtain ⟨s₀, hinit, hall⟩ := ts.unboundedNonterminating_of_nonterminating hnt
  obtain ⟨n, hn⟩ := h s₀ hinit
  exact hn (hall n)

/-- Bounded termination is the exact negation of unbounded nontermination. -/
theorem boundedTerminating_iff_not_unboundedNonterminating :
    ts.BoundedTerminating ↔ ¬ ts.UnboundedNonterminating := by
  classical
  simp [BoundedTerminating, UnboundedNonterminating]

/-- König's lemma for finitely branching transition systems: a state admitting arbitrarily long
finite traces admits an infinite execution. -/
theorem exists_infinite_run_of_unbounded_of_finitelyBranching
    (hfb : ts.FinitelyBranching) {s₀ : State}
    (hunb : ∀ n, ∃ sₙ, Relation.RelatesInSteps ts.step s₀ sₙ n) :
    ∃ f : ℕ → State, f 0 = s₀ ∧ ∀ i, ts.step (f i) (f (i + 1)) := by
  classical
  let Unb (s : State) : Prop := ∀ n, ∃ t, Relation.RelatesInSteps ts.step s t n
  have hstep : ∀ s, Unb s → ∃ s', ts.step s s' ∧ Unb s' := by
    intro s hs
    by_contra hnone
    push Not at hnone
    have hbound : ∀ s' ∈ {t | ts.step s t}, ∃ m, ¬ ∃ u, Relation.RelatesInSteps ts.step s' u m :=
      by
      intro s' hs'
      have hnu : ¬ Unb s' := hnone s' hs'
      simpa [Unb] using hnu
    let finSucc : Finset State := (hfb s).toFinset
    let b : State → ℕ := fun s' ↦
      if h : s' ∈ {t | ts.step s t} then Classical.choose (hbound s' h) else 0
    let M : ℕ := finSucc.sup b
    obtain ⟨t, ht⟩ := hs (M + 1)
    obtain ⟨s', hss', hsteps⟩ := ht.succ'
    have hs'_mem : s' ∈ {u | ts.step s u} := hss'
    have hs'_fin : s' ∈ finSucc := (hfb s).mem_toFinset.mpr hs'_mem
    have hle : b s' ≤ M := Finset.le_sup (f := b) hs'_fin
    have hspec : ¬ ∃ u, Relation.RelatesInSteps ts.step s' u (b s') := by
      simp only [b, dite_eq_left hs'_mem]
      exact Classical.choose_spec (hbound s' hs'_mem)
    obtain ⟨xs, hxs0, _, htrxs⟩ := (ts.exists_trace_iff_relatesInSteps).mpr hsteps
    have hsub : Relation.RelatesInSteps ts.step s' (xs ⟨b s', by omega⟩) (b s') := by
      apply (ts.exists_trace_iff_relatesInSteps).mp
      refine ⟨fun i ↦ xs ⟨i.val, by omega⟩, hxs0, rfl, fun i ↦ ?_⟩
      exact htrxs ⟨i.val, by omega⟩
    exact hspec ⟨xs ⟨b s', by omega⟩, hsub⟩
  let seq : ℕ → {s : State // Unb s} :=
    Nat.rec ⟨s₀, hunb⟩ (fun _ prev ↦
      let h := hstep prev.1 prev.2
      ⟨Classical.choose h, (Classical.choose_spec h).2⟩)
  refine ⟨fun n ↦ (seq n).1, rfl, fun i ↦ ?_⟩
  exact (Classical.choose_spec (hstep (seq i).1 (seq i).2)).1

/-- On finitely branching transition systems, unbounded nontermination (`main.tex:428`) coincides
with existence of an infinite execution. -/
theorem nonterminating_iff_unboundedNonterminating_of_finitelyBranching
    (hfb : ts.FinitelyBranching) :
    ts.Nonterminating ↔ ts.UnboundedNonterminating := by
  constructor
  · exact ts.unboundedNonterminating_of_nonterminating
  · rintro ⟨s₀, hinit, hunb⟩
    obtain ⟨f, hf0, hftr⟩ := ts.exists_infinite_run_of_unbounded_of_finitelyBranching hfb hunb
    exact ⟨f, ⟨hf0 ▸ hinit, hftr⟩⟩

/-- On finitely branching transition systems, standard termination coincides with the bounded-length
definition (`main.tex:445`). -/
theorem terminating_iff_boundedTerminating_of_finitelyBranching
    (hfb : ts.FinitelyBranching) :
    ts.Terminating ↔ ts.BoundedTerminating := by
  rw [boundedTerminating_iff_not_unboundedNonterminating, Terminating,
    ts.nonterminating_iff_unboundedNonterminating_of_finitelyBranching hfb]

end TransitionSystem

/-! ## Safety Verification and Inductive Invariants -/

namespace SafetyProblem

variable {State : Type u} (P : SafetyProblem State)

/-- `P` is safe iff no bad state is reachable from an initial state (`main.tex:415`). -/
def IsSafe : Prop :=
  ∀ s, P.Reachable s → s ∉ P.bad

/-- Characterization of `IsSafe`. -/
theorem isSafe_iff : P.IsSafe ↔ ∀ s, P.Reachable s → s ∉ P.bad :=
  Iff.rfl

/-- `inv` is an inductive invariant for `P` (`main.tex:416-417`). -/
structure IsInductiveInvariant (inv : State → Prop) : Prop where
  /-- Initial states satisfy the invariant: `∀ s, Init s → Inv s`. -/
  init_imp : ∀ s, s ∈ P.init → inv s
  /-- Transitions preserve the invariant: `∀ s s', Inv s → Tr s s' → Inv s'`. -/
  step_closed : ∀ s s', inv s → P.step s s' → inv s'
  /-- The invariant excludes bad states: `∀ s, Inv s → ¬ Bad s`. -/
  disjoint_bad : ∀ s, inv s → s ∉ P.bad

/-- `P` has sound sink states if every state in `P.bad` has no outgoing `P.step`-transition. -/
def SinkSound : Prop :=
  ∀ s, s ∈ P.bad → ¬ ∃ s', P.step s s'

/-- Characterization of `SinkSound`. -/
theorem sinkSound_iff : P.SinkSound ↔ ∀ s, s ∈ P.bad → ¬ ∃ s', P.step s s' :=
  Iff.rfl

/-- `P` is unsafe with a witnessing `n`-step trace from `Init` to `Bad` (`main.tex:421-423`). -/
def HasBadTrace (n : ℕ) : Prop :=
  ∃ s₀ sₙ, s₀ ∈ P.init ∧ Relation.RelatesInSteps P.step s₀ sₙ n ∧ sₙ ∈ P.bad

/-- Characterization of `HasBadTrace`. -/
theorem hasBadTrace_iff {n : ℕ} :
    P.HasBadTrace n ↔ ∃ s₀ sₙ, s₀ ∈ P.init ∧ Relation.RelatesInSteps P.step s₀ sₙ n ∧ sₙ ∈ P.bad :=
  Iff.rfl

/-- Safety is equivalent to the nonexistence of any finite trace reaching `Bad`. -/
theorem isSafe_iff_not_exists_hasBadTrace : P.IsSafe ↔ ¬ ∃ n, P.HasBadTrace n := by
  constructor
  · rintro hsafe ⟨n, s₀, sₙ, hinit, hsteps, hbad⟩
    exact hsafe sₙ ⟨s₀, hinit, hsteps.reflTransGen⟩ hbad
  · intro hnot s ⟨s₀, hinit, hrtc⟩ hbad
    obtain ⟨n, hsteps⟩ := hrtc.relatesInSteps
    exact hnot ⟨n, s₀, s, hinit, hsteps, hbad⟩

/-- An inductive invariant witnesses safety. -/
theorem isSafe_of_isInductiveInvariant {inv : State → Prop} (hinv : P.IsInductiveInvariant inv) :
    P.IsSafe := by
  intro s ⟨s₀, hs₀, hrtc⟩
  have hinv_s : inv s := by
    induction hrtc with
    | refl => exact hinv.init_imp s₀ hs₀
    | tail _ hstep ih => exact hinv.step_closed _ _ ih hstep
  exact hinv.disjoint_bad s hinv_s

/-- `P` is safe if and only if it admits an inductive invariant. -/
theorem isSafe_iff_exists_isInductiveInvariant :
    P.IsSafe ↔ ∃ inv, P.IsInductiveInvariant inv := by
  constructor
  · intro hsafe
    exact ⟨P.Reachable, ⟨fun _ h ↦ P.reachable_of_init h,
      fun _ _ hr ht ↦ P.reachable_step hr ht, hsafe⟩⟩
  · rintro ⟨inv, hinv⟩
    exact P.isSafe_of_isInductiveInvariant hinv

/-- The canonical sink safety problem `ts.toSinkSafetyProblem` satisfies `SinkSound`. -/
theorem sinkSound_toSinkSafetyProblem (ts : TransitionSystem State) :
    ts.toSinkSafetyProblem.SinkSound := by
  intro s hs ⟨s', htr⟩
  exact (ts.sink_iff.mp hs) ⟨s', (ts.toSinkSafetyProblem_tr ▸ htr : (s, s') ∈ ts.tr)⟩

end SafetyProblem

/-! ## Recurrent Sets, Transition Invariants, Well-Foundedness, and Coverage -/

/-- Definition 1 (Recurrent Set, `main.tex:430-434`): `N` is a recurrent set for `ts` if
(1) `∀ s, N s → ∃ s', ts.step s s' ∧ N s'`, and (2) `∃ s, N s ∧ s ∈ ts.init`. -/
structure IsRecurrentSet {State : Type u} (ts : TransitionSystem State)
    (N : State → Prop) : Prop where
  /-- Every state in `N` has a successor in `N`. -/
  closed : ∀ s, N s → ∃ s', ts.step s s' ∧ N s'
  /-- `N` contains at least one initial state. -/
  nonempty_init : ∃ s, N s ∧ s ∈ ts.init

/-- Existence of a recurrent set implies nontermination (`main.tex:436`). -/
theorem nonterminating_of_isRecurrentSet {State : Type u} {ts : TransitionSystem State}
    {N : State → Prop} (hN : IsRecurrentSet ts N) : ts.Nonterminating := by
  classical
  obtain ⟨s₀, hs₀N, hs₀Init⟩ := hN.nonempty_init
  let seq : ℕ → {s : State // N s} :=
    Nat.rec ⟨s₀, hs₀N⟩ (fun _ prev ↦
      let h := hN.closed prev.1 prev.2
      ⟨Classical.choose h, (Classical.choose_spec h).2⟩)
  refine ⟨fun n ↦ (seq n).1, ⟨hs₀Init, fun i ↦ ?_⟩⟩
  exact (Classical.choose_spec (hN.closed (seq i).1 (seq i).2)).1

/-- Definition 2 (Transition Invariant, `main.tex:448-451`): `trInv` is a transition invariant
for `ts` if `∀ s s', ts.Reachable s → Relation.TransGen ts.step s s' → trInv s s'`. -/
def IsTransitionInvariant {State : Type u} (ts : TransitionSystem State)
    (trInv : State → State → Prop) : Prop :=
  ∀ s s', ts.Reachable s → Relation.TransGen ts.step s s' → trInv s s'

/-- Characterization of `IsTransitionInvariant`. -/
theorem isTransitionInvariant_iff {State : Type u} {ts : TransitionSystem State}
    {trInv : State → State → Prop} :
    IsTransitionInvariant ts trInv ↔
      ∀ s s', ts.Reachable s → Relation.TransGen ts.step s s' → trInv s s' :=
  Iff.rfl

/-- Definition 3 (Well-founded Relation, `main.tex:453-457`): a binary relation `W` over `State`
is well-founded (has no infinite forward chain `W (d i) (d (i + 1))`), matching
`Relation.Terminating W = WellFounded (fun a b ↦ W b a)`. -/
def IsWellFoundedRel {State : Type u} (W : State → State → Prop) : Prop :=
  Relation.Terminating W

/-- `IsWellFoundedRel W` holds if and only if there is no infinite chain
`d₀, d₁, d₂, ...` with `W (d i) (d (i + 1))` for all `i` (`main.tex:454-456`). -/
theorem isWellFoundedRel_iff_no_infinite_chain {State : Type u} {W : State → State → Prop} :
    IsWellFoundedRel W ↔ ¬ ∃ d : ℕ → State, ∀ i, W (d i) (d (i + 1)) := by
  constructor
  · rintro hwf ⟨d, hd⟩
    have hnot : ¬ Acc (fun a b ↦ W b a) (d 0) :=
      not_acc_iff_exists_descending_chain.mpr ⟨d, rfl, hd⟩
    exact hnot (hwf.apply (d 0))
  · intro hno
    refine WellFounded.intro fun x ↦ ?_
    by_contra hnot
    obtain ⟨d, _, hd⟩ := not_acc_iff_exists_descending_chain.mp hnot
    exact hno ⟨d, hd⟩

/-- The empty relation is well-founded. -/
theorem isWellFoundedRel_bot {State : Type u} :
    IsWellFoundedRel (fun (_ _ : State) ↦ False) := by
  rw [isWellFoundedRel_iff_no_infinite_chain]
  rintro ⟨d, hd⟩
  exact hd 0

/-- A subrelation of a well-founded relation is well-founded. -/
theorem isWellFoundedRel_mono {State : Type u} {W₁ W₂ : State → State → Prop}
    (hle : ∀ x y, W₁ x y → W₂ x y) (hwf : IsWellFoundedRel W₂) : IsWellFoundedRel W₁ := by
  rw [isWellFoundedRel_iff_no_infinite_chain] at hwf ⊢
  rintro ⟨d, hd⟩
  exact hwf ⟨d, fun i ↦ hle _ _ (hd i)⟩

/-- Ranking function witnessing well-foundedness of `W` (`main.tex:459-460`): a map `f : State → α`
into a well-founded relation `(α, r)` strictly decreasing along `W`. -/
def HasRankingFunction {State : Type u} {α : Type v} (r : α → α → Prop)
    (W : State → State → Prop) : Prop :=
  WellFounded r ∧ ∃ f : State → α, ∀ x x', W x x' → r (f x') (f x)

/-- Any relation admitting a ranking function into a well-founded domain is well-founded
(`main.tex:459-460`). -/
theorem isWellFoundedRel_of_hasRankingFunction {State : Type u} {α : Type v}
    {r : α → α → Prop} {W : State → State → Prop} (h : HasRankingFunction r W) :
    IsWellFoundedRel W := by
  obtain ⟨hwf, f, hf⟩ := h
  exact Subrelation.wf (fun hxy ↦ hf _ _ hxy) (InvImage.wf f hwf)

/-- A Podelski–Rybalchenko bounded integer ranking function (`main.tex:459-460`, `main.tex:794`):
`f : State → ℤ` bounded below by `b` on the domain of `W` and strictly decreasing along `W`. -/
def HasBoundedIntRankingFunction {State : Type u} (W : State → State → Prop) : Prop :=
  ∃ (f : State → ℤ) (b : ℤ), ∀ x x', W x x' → b ≤ f x ∧ f x' < f x

/-- A linear integer ranking function on `Fin d → ℤ` (Podelski–Rybalchenko VMCAI 2004,
`main.tex:794`): `f(x) = c₀ + ∑ᵢ cᵢ xᵢ` bounded below by `b` and strictly decreasing along `W`. -/
def HasLinearRankingFunction {d : ℕ} (W : (Fin d → ℤ) → (Fin d → ℤ) → Prop) : Prop :=
  ∃ (c : Fin d → ℤ) (c₀ b : ℤ),
    ∀ x x', W x x' →
      b ≤ c₀ + ∑ i, c i * x i ∧ c₀ + ∑ i, c i * x' i < c₀ + ∑ i, c i * x i

/-- Characterization of `HasBoundedIntRankingFunction`. -/
theorem hasBoundedIntRankingFunction_iff {State : Type u} {W : State → State → Prop} :
    HasBoundedIntRankingFunction W ↔
      ∃ (f : State → ℤ) (b : ℤ), ∀ x x', W x x' → b ≤ f x ∧ f x' < f x :=
  Iff.rfl

/-- Characterization of `HasLinearRankingFunction`. -/
theorem hasLinearRankingFunction_iff {d : ℕ} {W : (Fin d → ℤ) → (Fin d → ℤ) → Prop} :
    HasLinearRankingFunction W ↔
      ∃ (c : Fin d → ℤ) (c₀ b : ℤ),
        ∀ x x', W x x' →
          b ≤ c₀ + ∑ i, c i * x i ∧ c₀ + ∑ i, c i * x' i < c₀ + ∑ i, c i * x i :=
  Iff.rfl

/-- A bounded integer ranking function implies well-foundedness. -/
theorem isWellFoundedRel_of_hasBoundedIntRankingFunction {State : Type u}
    {W : State → State → Prop} (h : HasBoundedIntRankingFunction W) :
    IsWellFoundedRel W := by
  obtain ⟨f, b, hf⟩ := h
  refine isWellFoundedRel_of_hasRankingFunction (r := (· < · : ℕ → ℕ → Prop))
    ⟨Nat.lt_wfRel.wf, fun x ↦ (f x - b + 1).toNat, ?_⟩
  intro x x' hW
  obtain ⟨hbx, hlt⟩ := hf x x' hW
  dsimp only
  omega

/-- A linear integer ranking function implies well-foundedness. -/
theorem isWellFoundedRel_of_hasLinearRankingFunction {d : ℕ}
    {W : (Fin d → ℤ) → (Fin d → ℤ) → Prop} (h : HasLinearRankingFunction W) :
    IsWellFoundedRel W := by
  obtain ⟨c, c₀, b, hf⟩ := h
  exact isWellFoundedRel_of_hasBoundedIntRankingFunction ⟨fun x ↦ c₀ + ∑ i, c i * x i, b, hf⟩

/-- Disjunction (union) of a finite list of binary relations. -/
def unionRel {State : Type u} (ds : List (State → State → Prop)) (x x' : State) : Prop :=
  ∃ d ∈ ds, d x x'

/-- Characterization of `unionRel`. -/
theorem unionRel_iff {State : Type u} {ds : List (State → State → Prop)} {x x' : State} :
    unionRel ds x x' ↔ ∃ d ∈ ds, d x x' :=
  Iff.rfl

/-- Membership characterization of `unionRel` for the empty list. -/
@[simp]
theorem unionRel_nil {State : Type u} (x x' : State) :
    unionRel ([] : List (State → State → Prop)) x x' ↔ False := by
  simp [unionRel]

/-- Membership characterization of `unionRel` for `cons`. -/
@[simp]
theorem unionRel_cons {State : Type u} (d : State → State → Prop)
    (ds : List (State → State → Prop)) (x x' : State) :
    unionRel (d :: ds) x x' ↔ d x x' ∨ unionRel ds x x' := by
  simp [unionRel]

/-- Membership characterization of `unionRel` for `append`. -/
@[simp]
theorem unionRel_append {State : Type u} (ds₁ ds₂ : List (State → State → Prop))
    (x x' : State) :
    unionRel (ds₁ ++ ds₂) x x' ↔ unionRel ds₁ x x' ∨ unionRel ds₂ x x' := by
  simp [unionRel, or_and_right, exists_or]

/-- Definition 4 (Disjunctively well-founded relation, `main.tex:465-467`): `K` is a finite union
`⋃_{i=0}^{n} W_i` of well-founded relations `W_i`. -/
def IsDisjunctivelyWellFounded {State : Type u} (K : State → State → Prop) : Prop :=
  ∃ (n : ℕ) (W : Fin (n + 1) → State → State → Prop),
    (∀ i, IsWellFoundedRel (W i)) ∧ ∀ x x', K x x' ↔ ∃ i, W i x x'

/-- Characterization of `IsDisjunctivelyWellFounded`. -/
theorem isDisjunctivelyWellFounded_iff {State : Type u} {K : State → State → Prop} :
    IsDisjunctivelyWellFounded K ↔
      ∃ (n : ℕ) (W : Fin (n + 1) → State → State → Prop),
        (∀ i, IsWellFoundedRel (W i)) ∧ ∀ x x', K x x' ↔ ∃ i, W i x x' :=
  Iff.rfl

/-- The empty relation is disjunctively well-founded. -/
theorem isDisjunctivelyWellFounded_bot {State : Type u} :
    IsDisjunctivelyWellFounded (fun (_ _ : State) ↦ False) := by
  refine ⟨0, fun _ _ _ ↦ False, fun _ ↦ isWellFoundedRel_bot, fun _ _ ↦ ?_⟩
  simp

/-- Every well-founded relation is disjunctively well-founded. -/
theorem isDisjunctivelyWellFounded_of_isWellFoundedRel {State : Type u}
    {W : State → State → Prop} (h : IsWellFoundedRel W) :
    IsDisjunctivelyWellFounded W := by
  refine ⟨0, fun _ ↦ W, fun _ ↦ h, fun x x' ↦ ?_⟩
  constructor
  · intro hW; exact ⟨0, hW⟩
  · rintro ⟨_, hW⟩; exact hW

/-- The disjunction of two disjunctively well-founded relations is disjunctively well-founded. -/
theorem isDisjunctivelyWellFounded_or {State : Type u} {K₁ K₂ : State → State → Prop}
    (h₁ : IsDisjunctivelyWellFounded K₁) (h₂ : IsDisjunctivelyWellFounded K₂) :
    IsDisjunctivelyWellFounded (fun x x' ↦ K₁ x x' ∨ K₂ x x') := by
  obtain ⟨n₁, W₁, hwf₁, heq₁⟩ := h₁
  obtain ⟨n₂, W₂, hwf₂, heq₂⟩ := h₂
  refine ⟨n₁ + n₂ + 1, fun i ↦
    if hi : i.val < n₁ + 1 then W₁ ⟨i.val, hi⟩ else W₂ ⟨i.val - (n₁ + 1), by omega⟩, ?_, ?_⟩
  · intro i
    by_cases hi : i.val < n₁ + 1
    · simp only [dite_eq_left hi]; exact hwf₁ _
    · simp only [dite_eq_right hi]; exact hwf₂ _
  · intro x x'
    dsimp only
    rw [heq₁, heq₂]
    constructor
    · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
      · refine ⟨⟨i.val, by omega⟩, ?_⟩
        simp [i.isLt, hi]
      · refine ⟨⟨n₁ + 1 + j.val, by omega⟩, ?_⟩
        have hnot : ¬ (n₁ + 1 + j.val < n₁ + 1) := by omega
        simp [hnot, hj]
    · rintro ⟨i, hi⟩
      by_cases hlt : i.val < n₁ + 1
      · simp only [dite_eq_left hlt] at hi
        exact Or.inl ⟨⟨i.val, hlt⟩, hi⟩
      · simp only [dite_eq_right hlt] at hi
        exact Or.inr ⟨⟨i.val - (n₁ + 1), by omega⟩, hi⟩

/-- The union of a finite list of well-founded relations is disjunctively well-founded. -/
theorem isDisjunctivelyWellFounded_unionRel {State : Type u}
    {ds : List (State → State → Prop)} (h : ∀ d ∈ ds, IsWellFoundedRel d) :
    IsDisjunctivelyWellFounded (unionRel ds) := by
  induction ds with
  | nil =>
    have heq : unionRel ([] : List (State → State → Prop)) = fun _ _ ↦ False := by
      ext x x'; simp
    rw [heq]
    exact isDisjunctivelyWellFounded_bot
  | cons d ds ih =>
    have hd : IsDisjunctivelyWellFounded d :=
      isDisjunctivelyWellFounded_of_isWellFoundedRel (h d List.mem_cons_self)
    have hds : IsDisjunctivelyWellFounded (unionRel ds) :=
      ih fun e he ↦ h e (List.mem_cons_of_mem d he)
    have heq : unionRel (d :: ds) = fun x x' ↦ d x x' ∨ unionRel ds x x' := by
      ext x x'; exact unionRel_cons d ds x x'
    rw [heq]
    exact isDisjunctivelyWellFounded_or hd hds

/-- Craig interpolant specification over a shared state-pair domain `(X, X')` (`main.tex:470-474`):
`A → I` and `I ∧ B` is unsatisfiable. (The common-symbol condition holds automatically for
relations over the shared variables `(X, X')`.) -/
structure IsCraigInterpolant {State : Type u} (A B I : State → State → Prop) : Prop where
  /-- Over-approximation: `A → I`. -/
  left_imp : ∀ x x', A x x' → I x x'
  /-- Disjointness from `B`: `I ∧ B` is unsatisfiable. -/
  unsat : ∀ x x', ¬ (I x x' ∧ B x x')

/-- Definition 6 (Coverage formula, `main.tex:803-811`): `C` is a coverage formula for
`(ts, trInv)` if `∀ x x' x''`:
(1) `C x ∧ ts.step x x' → trInv x x'`, and
(2) `C x ∧ ts.step x x' ∧ trInv x' x'' → trInv x x''`. -/
structure IsCoverageFormula {State : Type u} (ts : TransitionSystem State)
    (trInv : State → State → Prop) (C : State → Prop) : Prop where
  /-- Single-step coverage: `C(X) ∧ Tr(X, X') → TrInv(X, X')`. -/
  step_cov : ∀ x x', C x → ts.step x x' → trInv x x'
  /-- Inductive step coverage: `C(X) ∧ Tr(X, X') ∧ TrInv(X', X'') → TrInv(X, X'')`. -/
  trans_cov : ∀ x x' x'', C x → ts.step x x' → trInv x' x'' → trInv x x''

end Papers.arxiv_2608_08857
