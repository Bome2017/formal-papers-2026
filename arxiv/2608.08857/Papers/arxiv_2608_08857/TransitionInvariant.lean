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

public import Papers.arxiv_2608_08857.Defs
import Cslib.Foundations.Combinatorics.InfiniteGraphRamsey
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Nth

/-!
# Transition Invariants, `TrInvGen` (Algorithm 3), and Lemma 2 (`Lem:Term`)

This module formalizes:
- The Podelski–Rybalchenko (LICS 2004) transition invariant theorem (`main.tex:462-464`), proved
  unconditionally under standard Lean axioms via `Cslib.infinite_graph_ramsey`, together with its
  converse characterization.
- The 5-step procedure `TrInvGen` (Algorithm 3, `Alg:SNA_TrInv`, `main.tex:687-708`):
  1. `ntSet` (`NTⁿ`, line 699) and its interpolation unsatisfiability lemma (`main.tex:743-745`).
  2. Craig interpolation (`main.tex:702`).
  3. Underapproximating DNF (`IsUnderApproxDNF`, `main.tex:752-777`).
  4. Well-founded disjunct filtering (`main.tex:704`).
  5. Coverage formula construction (`coverageFormula`, `main.tex:705-706`) and proof that it is
     the weakest coverage formula (`main.tex:803-814`).
- Lemma 2 (`Lem:Term`, `main.tex:829-883`), proving termination from an unreachable complement of
  a coverage formula for a disjunctively well-founded transition invariant, plus the
  finitely-branching specialization recovering bounded termination (`main.tex:445`).
-/

public section

namespace Papers.arxiv_2608_08857

universe u

/-! ## Podelski–Rybalchenko Transition Invariant Theorem -/

/-- Along any infinite run `f`, every state `f i` is reachable. -/
private theorem reachable_of_infiniteRun {State : Type u} {ts : TransitionSystem State}
    {f : ℕ → State} (hf : ts.InfiniteRun f) (i : ℕ) : ts.Reachable (f i) := by
  induction i with
  | zero => exact ts.reachable_of_init hf.init_zero
  | succ k ih => exact ts.reachable_step ih (hf.step k)

/-- Along any infinite run `f`, `i < j` implies `Relation.TransGen ts.step (f i) (f j)`. -/
private theorem transGen_of_infiniteRun {State : Type u} {ts : TransitionSystem State}
    {f : ℕ → State} (hf : ts.InfiniteRun f) {i j : ℕ} (hij : i < j) :
    Relation.TransGen ts.step (f i) (f j) := by
  induction j with
  | zero => omega
  | succ k ih =>
    by_cases hEq : i = k
    · subst hEq
      exact Relation.TransGen.single (hf.step i)
    · exact Relation.TransGen.tail (ih (by omega)) (hf.step k)

/-- Podelski–Rybalchenko theorem (`main.tex:462-464`, LICS 2004): if a transition system admits
a disjunctively well-founded transition invariant, then it is terminating. Proved via
`Cslib.infinite_graph_ramsey`. -/
theorem podelski_rybalchenko_terminating {State : Type u} {ts : TransitionSystem State}
    {K : State → State → Prop}
    (hdwf : IsDisjunctivelyWellFounded K)
    (hinv : IsTransitionInvariant ts K) :
    ts.Terminating := by
  classical
  obtain ⟨n, W, hwf, hK⟩ := isDisjunctivelyWellFounded_iff.mp hdwf
  rw [TransitionSystem.terminating_iff, TransitionSystem.nonterminating_iff]
  rintro ⟨f, hf⟩
  have hpair : ∀ i j, i < j → ∃ c : Fin (n + 1), W c (f i) (f j) := by
    intro i j hij
    exact (hK (f i) (f j)).mp
      ((isTransitionInvariant_iff.mp hinv) (f i) (f j)
        (reachable_of_infiniteRun hf i) (transGen_of_infiniteRun hf hij))
  let color : Finset ℕ → Fin (n + 1) := fun e ↦
    if h : e.card = 2 then
      have hne : e.Nonempty := Finset.card_pos.mp (by omega)
      have hlt : e.min' hne < e.max' hne := by
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h
        rcases lt_or_gt_of_ne hab with h1 | h2
        · have hmin : ({a, b} : Finset ℕ).min' hne = a := by
            apply le_antisymm
            · exact Finset.min'_le _ _ (by simp)
            · refine Finset.le_min' _ _ _ fun x hx ↦ ?_
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> omega
          have hmax : ({a, b} : Finset ℕ).max' hne = b := by
            apply le_antisymm
            · refine Finset.max'_le _ _ _ fun x hx ↦ ?_
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> omega
            · exact Finset.le_max' _ _ (by simp)
          omega
        · have hmin : ({a, b} : Finset ℕ).min' hne = b := by
            apply le_antisymm
            · exact Finset.min'_le _ _ (by simp)
            · refine Finset.le_min' _ _ _ fun x hx ↦ ?_
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> omega
          have hmax : ({a, b} : Finset ℕ).max' hne = a := by
            apply le_antisymm
            · refine Finset.max'_le _ _ _ fun x hx ↦ ?_
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> omega
            · exact Finset.le_max' _ _ (by simp)
          omega
      Classical.choose (hpair (e.min' hne) (e.max' hne) hlt)
    else 0
  obtain ⟨c, s, hsInf, hmono⟩ := Cslib.infinite_graph_ramsey color
  let g : ℕ → ℕ := Nat.nth (· ∈ s)
  have hgStrict : StrictMono g := Nat.nth_strictMono hsInf
  have hgMem : ∀ k, g k ∈ s := fun k ↦ Nat.nth_mem_of_infinite hsInf k
  have hchain : ∀ k, W c (f (g k)) (f (g (k + 1))) := by
    intro k
    have hlt : g k < g (k + 1) := hgStrict (Nat.lt_succ_self k)
    let e : Finset ℕ := {g k, g (k + 1)}
    have hcard : e.card = 2 := Finset.card_pair (ne_of_lt hlt)
    have hsub : (e : Set ℕ) ⊆ s := by
      intro x hx
      simp only [e, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact hgMem k
      · exact hgMem (k + 1)
    have hcol : color e = c := hmono e hcard hsub
    have hne : e.Nonempty := Finset.card_pos.mp (by omega)
    have hmin : e.min' hne = g k := by
      apply le_antisymm
      · exact Finset.min'_le _ _ (by simp [e])
      · refine Finset.le_min' _ _ _ fun x hx ↦ ?_
        simp only [e, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> omega
    have hmax : e.max' hne = g (k + 1) := by
      apply le_antisymm
      · refine Finset.max'_le _ _ _ fun x hx ↦ ?_
        simp only [e, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> omega
      · exact Finset.le_max' _ _ (by simp [e])
    have hlt' : e.min' hne < e.max' hne := by omega
    have hspec : W (Classical.choose (hpair (e.min' hne) (e.max' hne) hlt'))
        (f (e.min' hne)) (f (e.max' hne)) :=
      Classical.choose_spec (hpair (e.min' hne) (e.max' hne) hlt')
    have hchoose : Classical.choose (hpair (e.min' hne) (e.max' hne) hlt') = c := by
      simpa only [color, dite_eq_left hcard] using hcol
    rw [hchoose, hmin, hmax] at hspec
    exact hspec
  exact (isWellFoundedRel_iff_no_infinite_chain.mp (hwf c)) ⟨fun k ↦ f (g k), hchain⟩

/-- Complete Podelski–Rybalchenko characterization: a transition system is terminating if and
only if it admits a disjunctively well-founded transition invariant. -/
theorem terminating_iff_exists_disjunctivelyWellFounded_transitionInvariant
    {State : Type u} {ts : TransitionSystem State} :
    ts.Terminating ↔
      ∃ K, IsDisjunctivelyWellFounded K ∧ IsTransitionInvariant ts K := by
  constructor
  · intro hterm
    let K : State → State → Prop := fun x x' ↦ ts.Reachable x ∧ Relation.TransGen ts.step x x'
    refine ⟨K, isDisjunctivelyWellFounded_of_isWellFoundedRel ?_,
      isTransitionInvariant_iff.mpr fun _ _ hr ht ↦ ⟨hr, ht⟩⟩
    rw [isWellFoundedRel_iff_no_infinite_chain]
    rintro ⟨d, hd⟩
    obtain ⟨s₀, hs₀init, hrtc0⟩ := ts.reachable_iff.mp (hd 0).1
    let CanStep (x : State) : Prop :=
      ∃ y, Relation.ReflTransGen ts.step x y ∧
        ∃ seq : ℕ → State, seq 0 = y ∧ ∀ i, Relation.TransGen ts.step (seq i) (seq (i + 1))
    have hcanStep : ∀ x, CanStep x → ∃ x', ts.step x x' ∧ CanStep x' := by
      rintro x ⟨y, hxy, seq, hseq0, hseq⟩
      cases hxy using Relation.ReflTransGen.head_induction_on with
      | refl =>
        have h01 : Relation.TransGen ts.step x (seq 1) := by
          rw [← hseq0]; exact hseq 0
        cases h01 using Relation.TransGen.head_induction_on with
        | single hstep =>
          exact ⟨seq 1, hstep, seq 1, .refl, fun k ↦ seq (k + 1), rfl, fun k ↦ hseq (k + 1)⟩
        | @head a c hac hcy _ =>
          exact ⟨c, hac, seq 1, hcy.to_reflTransGen,
            fun k ↦ seq (k + 1), rfl, fun k ↦ hseq (k + 1)⟩
      | @head a c hac hcy _ =>
        exact ⟨c, hac, y, hcy, seq, hseq0, hseq⟩
    have hcan0 : CanStep s₀ := ⟨d 0, hrtc0, d, rfl, fun i ↦ (hd i).2⟩
    classical
    let run : ℕ → {x : State // CanStep x} :=
      Nat.rec ⟨s₀, hcan0⟩ (fun _ prev ↦
        let h := hcanStep prev.1 prev.2
        ⟨Classical.choose h, (Classical.choose_spec h).2⟩)
    exact (ts.terminating_iff.mp hterm)
      (ts.nonterminating_iff.mpr
        ⟨fun k ↦ (run k).1, ⟨hs₀init,
          fun i ↦ (Classical.choose_spec (hcanStep (run i).1 (run i).2)).1⟩⟩)
  · rintro ⟨K, hdwf, hinv⟩
    exact podelski_rybalchenko_terminating hdwf hinv

/-! ## Algorithm 3 (`TrInvGen`) Components -/

/-- Step 1 of `TrInvGen` (`main.tex:699`, `main.tex:717-725`): `NTⁿ(X)` encodes all states from
which a non-`bad` (non-sink) state is reachable in `n` transitions. -/
def ntSet {State : Type u} (P : SafetyProblem State) (n : ℕ) (x : State) : Prop :=
  ∃ y, Relation.RelatesInSteps P.step x y n ∧ y ∉ P.bad

/-- Characterization of `ntSet`. -/
theorem ntSet_iff {State : Type u} {P : SafetyProblem State} {n : ℕ} {x : State} :
    ntSet P n x ↔ ∃ y, Relation.RelatesInSteps P.step x y n ∧ y ∉ P.bad :=
  Iff.rfl

/-- Equivalence between `ntSet P n x` and existence of an explicit `n`-step trace ending outside
`P.bad` (`main.tex:722`). -/
theorem ntSet_iff_exists_trace {State : Type u} {P : SafetyProblem State} {n : ℕ} {x : State} :
    ntSet P n x ↔
      ∃ xs : Fin (n + 1) → State, xs 0 = x ∧ P.Trace n xs ∧ xs (Fin.last n) ∉ P.bad := by
  constructor
  · rintro ⟨y, hsteps, hnbad⟩
    obtain ⟨xs, h0, hlast, htr⟩ := (P.toTransitionSystem.exists_trace_iff_relatesInSteps).mpr hsteps
    exact ⟨xs, h0, htr, hlast ▸ hnbad⟩
  · rintro ⟨xs, h0, htr, hnbad⟩
    refine ⟨xs (Fin.last n), ?_, hnbad⟩
    exact (P.toTransitionSystem.exists_trace_iff_relatesInSteps).mp ⟨xs, h0, rfl, htr⟩

/-- Step 2 of `TrInvGen` (`main.tex:743-745`): the interpolation query
`¬ NTⁿ(X⁽⁰⁾) ∧ Trⁿ(X⁽⁰⁾, ..., X⁽ⁿ⁾) ∧ ¬ Sink(X⁽ⁿ⁾)` is unsatisfiable by construction. -/
theorem ntSet_interpolation_unsat {State : Type u} (P : SafetyProblem State) (n : ℕ) :
    ∀ x x', ¬ (Relation.RelatesInSteps P.step x x' n ∧ (¬ ntSet P n x ∧ x' ∉ P.bad)) := by
  rintro x x' ⟨hsteps, hnotNT, hnotBad⟩
  exact hnotNT ⟨x', hsteps, hnotBad⟩

/-- Step 3 of `TrInvGen` (`main.tex:752-777`): `ds` is a finite under-approximating DNF of `itp`
if every disjunct in `ds` implies `itp`. -/
def IsUnderApproxDNF {State : Type u} (itp : State → State → Prop)
    (ds : List (State → State → Prop)) : Prop :=
  ∀ d ∈ ds, ∀ x x', d x x' → itp x x'

/-- Characterization of `IsUnderApproxDNF`. -/
theorem isUnderApproxDNF_iff {State : Type u} {itp : State → State → Prop}
    {ds : List (State → State → Prop)} :
    IsUnderApproxDNF itp ds ↔ ∀ d ∈ ds, ∀ x x', d x x' → itp x x' :=
  Iff.rfl

/-- Under `IsUnderApproxDNF itp ds`, the union `unionRel ds` implies `itp` (`main.tex:773`). -/
theorem unionRel_le_of_isUnderApproxDNF {State : Type u} {itp : State → State → Prop}
    {ds : List (State → State → Prop)} (hdnf : IsUnderApproxDNF itp ds) :
    ∀ x x', unionRel ds x x' → itp x x' := by
  intro x x' h
  obtain ⟨d, hd, hdx⟩ := unionRel_iff.mp h
  exact hdnf d hd x x' hdx

/-- Step 5 of `TrInvGen` (`main.tex:705-706`): the synthesized coverage formula
`C(X) := Sink(X) ∨ ¬ ∃ X' X'', Tr(X, X') ∧ (Id(X', X'') ∨ TrInv(X', X'')) ∧ ¬ TrInv(X, X'')`. -/
def coverageFormula {State : Type u} (P : SafetyProblem State)
    (trInv : State → State → Prop) (x : State) : Prop :=
  x ∈ P.bad ∨ ¬ ∃ x' x'', P.step x x' ∧ (x' = x'' ∨ trInv x' x'') ∧ ¬ trInv x x''

/-- Characterization of `coverageFormula`. -/
theorem coverageFormula_iff {State : Type u} {P : SafetyProblem State}
    {trInv : State → State → Prop} {x : State} :
    coverageFormula P trInv x ↔
      x ∈ P.bad ∨ ¬ ∃ x' x'', P.step x x' ∧ (x' = x'' ∨ trInv x' x'') ∧ ¬ trInv x x'' :=
  Iff.rfl

/-- When `P.bad` consists only of sink states (`P.SinkSound`), `coverageFormula P trInv` is a
valid coverage formula for `(P.toTransitionSystem, trInv)` (`main.tex:814`). -/
theorem coverageFormula_isCoverageFormula {State : Type u} {P : SafetyProblem State}
    (hsink : P.SinkSound) (trInv : State → State → Prop) :
    IsCoverageFormula P.toTransitionSystem trInv (coverageFormula P trInv) := by
  refine ⟨?_, ?_⟩
  · intro x x' hC htr
    rcases hC with hbad | hnot
    · exact False.elim ((P.sinkSound_iff.mp hsink) x hbad ⟨x', htr⟩)
    · by_contra hnotInv
      exact hnot ⟨x', x', htr, Or.inl rfl, hnotInv⟩
  · intro x x' x'' hC htr hinv
    rcases hC with hbad | hnot
    · exact False.elim ((P.sinkSound_iff.mp hsink) x hbad ⟨x', htr⟩)
    · by_contra hnotInv
      exact hnot ⟨x', x'', htr, Or.inr hinv, hnotInv⟩

/-- `coverageFormula P trInv` is the weakest (pointwise largest) coverage formula: every
coverage formula `C` for `(P.toTransitionSystem, trInv)` implies `coverageFormula P trInv`. -/
theorem isCoverageFormula_le_coverageFormula {State : Type u} {P : SafetyProblem State}
    {trInv : State → State → Prop} {C : State → Prop}
    (hC : IsCoverageFormula P.toTransitionSystem trInv C) :
    ∀ x, C x → coverageFormula P trInv x := by
  intro x hx
  refine Or.inr ?_
  rintro ⟨x', x'', htr, rfl | hinv, hnotInv⟩
  · exact hnotInv (hC.step_cov x x' hx htr)
  · exact hnotInv (hC.trans_cov x x' x'' hx htr hinv)

/-- Relational specification of Algorithm 3 (`TrInvGen`, `Alg:SNA_TrInv`, `main.tex:687-708`):
given safety problem `P`, trace length `n`, and current list of well-founded disjuncts `trInv`,
it computes a Craig interpolant `itp` of `Trⁿ` and `¬ NTⁿ ∧ ¬ Sink`, an underapproximating DNF
`ds`, filters to well-founded disjuncts `wfDs`, appends them to `trInv'`, and computes the
coverage formula `C = coverageFormula P (unionRel trInv')`. -/
def TrInvGenStep {State : Type u} (P : SafetyProblem State) (n : ℕ)
    (trInv trInv' : List (State → State → Prop)) (C : State → Prop) : Prop :=
  ∃ (itp : State → State → Prop) (ds wfDs : List (State → State → Prop)),
    IsCraigInterpolant (fun x x' ↦ Relation.RelatesInSteps P.step x x' n)
      (fun x x' ↦ ¬ ntSet P n x ∧ x' ∉ P.bad) itp ∧
    IsUnderApproxDNF itp ds ∧
    (∀ d ∈ wfDs, d ∈ ds ∧ IsWellFoundedRel d) ∧
    trInv' = trInv ++ wfDs ∧
    C = coverageFormula P (unionRel trInv')

/-- Characterization of `TrInvGenStep`. -/
theorem trInvGenStep_iff {State : Type u} {P : SafetyProblem State} {n : ℕ}
    {trInv trInv' : List (State → State → Prop)} {C : State → Prop} :
    TrInvGenStep P n trInv trInv' C ↔
      ∃ (itp : State → State → Prop) (ds wfDs : List (State → State → Prop)),
        IsCraigInterpolant (fun x x' ↦ Relation.RelatesInSteps P.step x x' n)
          (fun x x' ↦ ¬ ntSet P n x ∧ x' ∉ P.bad) itp ∧
        IsUnderApproxDNF itp ds ∧
        (∀ d ∈ wfDs, d ∈ ds ∧ IsWellFoundedRel d) ∧
        trInv' = trInv ++ wfDs ∧
        C = coverageFormula P (unionRel trInv') :=
  Iff.rfl

/-- `TrInvGenStep` preserves the invariant that every disjunct in `trInv` is well-founded. -/
theorem TrInvGenStep.all_wf {State : Type u} {P : SafetyProblem State} {n : ℕ}
    {trInv trInv' : List (State → State → Prop)} {C : State → Prop}
    (hstep : TrInvGenStep P n trInv trInv' C)
    (hwf : ∀ d ∈ trInv, IsWellFoundedRel d) :
    ∀ d ∈ trInv', IsWellFoundedRel d := by
  obtain ⟨_, _, wfDs, _, _, hwfDs, rfl, _⟩ := hstep
  intro d hd
  rcases List.mem_append.mp hd with h1 | h2
  · exact hwf d h1
  · exact (hwfDs d h2).2

/-- The relation `unionRel trInv'` produced by `TrInvGenStep` is disjunctively well-founded. -/
theorem TrInvGenStep.isDisjunctivelyWellFounded {State : Type u} {P : SafetyProblem State}
    {n : ℕ} {trInv trInv' : List (State → State → Prop)} {C : State → Prop}
    (hstep : TrInvGenStep P n trInv trInv' C)
    (hwf : ∀ d ∈ trInv, IsWellFoundedRel d) :
    IsDisjunctivelyWellFounded (unionRel trInv') :=
  isDisjunctivelyWellFounded_unionRel (hstep.all_wf hwf)

/-- Under `P.SinkSound`, the formula `C` produced by `TrInvGenStep` is a coverage formula for
`(P.toTransitionSystem, unionRel trInv')`. -/
theorem TrInvGenStep.isCoverageFormula {State : Type u} {P : SafetyProblem State} {n : ℕ}
    {trInv trInv' : List (State → State → Prop)} {C : State → Prop}
    (hstep : TrInvGenStep P n trInv trInv' C) (hsink : P.SinkSound) :
    IsCoverageFormula P.toTransitionSystem (unionRel trInv') C := by
  obtain ⟨_, _, _, _, _, _, _, rfl⟩ := hstep
  exact coverageFormula_isCoverageFormula hsink (unionRel trInv')

/-! ## Lemma 2 (`Lem:Term`, `main.tex:829-883`) -/

/-- Inductive core of Lemma 2 (`main.tex:851-879`): if `¬ C` is unreachable in `ts` and `C` is a
coverage formula for `(ts, trInv)`, then `trInv` is a transition invariant of `ts`. -/
theorem isTransitionInvariant_of_coverage {State : Type u} {ts : TransitionSystem State}
    {trInv : State → State → Prop} {C : State → Prop}
    (hC_reach : ∀ x, ts.Reachable x → C x)
    (hcov : IsCoverageFormula ts trInv C) :
    IsTransitionInvariant ts trInv := by
  rw [isTransitionInvariant_iff]
  intro x x' hreach htrans
  induction htrans using Relation.TransGen.head_induction_on with
  | @single a hab =>
    exact hcov.step_cov a x' (hC_reach a hreach) hab
  | @head a b hab hbc ih =>
    have hreach_b : ts.Reachable b := ts.reachable_step hreach hab
    exact hcov.trans_cov a b x' (hC_reach a hreach) hab (ih hreach_b)

/-- **Lemma 2 (`Lem:Term`, `main.tex:829-839`)**: let `ts` be a transition system and `C` a formula
such that `¬ C` is unreachable in `ts`. If `trInv` is disjunctively well-founded and satisfies
the two coverage implications with respect to `C`, then `ts` is terminating. -/
theorem lemma_term {State : Type u} {ts : TransitionSystem State}
    {trInv : State → State → Prop} {C : State → Prop}
    (hnotC_unreach : ∀ x, ts.Reachable x → C x)
    (hdwf : IsDisjunctivelyWellFounded trInv)
    (hcov₁ : ∀ x x', C x → ts.step x x' → trInv x x')
    (hcov₂ : ∀ x x' x'', C x → ts.step x x' → trInv x' x'' → trInv x x'') :
    ts.Terminating :=
  podelski_rybalchenko_terminating hdwf
    (isTransitionInvariant_of_coverage hnotC_unreach ⟨hcov₁, hcov₂⟩)

/-- Sharp finitely-branching strengthening of Lemma 2 (`Lem:Term`): when `ts` is finitely
branching, the hypotheses of Lemma 2 also yield the bounded-length termination property
(`main.tex:445`) via König's lemma. -/
theorem lemma_term_bounded_of_finitelyBranching {State : Type u} {ts : TransitionSystem State}
    (hfb : ts.FinitelyBranching)
    {trInv : State → State → Prop} {C : State → Prop}
    (hnotC_unreach : ∀ x, ts.Reachable x → C x)
    (hdwf : IsDisjunctivelyWellFounded trInv)
    (hcov₁ : ∀ x x', C x → ts.step x x' → trInv x x')
    (hcov₂ : ∀ x x' x'', C x → ts.step x x' → trInv x' x'' → trInv x x'') :
    ts.BoundedTerminating :=
  (ts.terminating_iff_boundedTerminating_of_finitelyBranching hfb).mp
    (lemma_term hnotC_unreach hdwf hcov₁ hcov₂)

end Papers.arxiv_2608_08857
