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

public import Papers.arxiv_2608_08857.BlockTerm
public import Papers.arxiv_2608_08857.TransitionInvariant

/-!
# Algorithms 1, 4, and 5 and Soundness Lemmas 1, 3, 4, 5, and 6

This module formalizes the operational semantics and soundness proofs of all three main analysis
procedures of Britikov, Blicha, Fedyukovich, and Sharygina (`arXiv:2608.08857v1`):

- **Algorithm 1 (`Alg:SNA`, `main.tex:501-530`)** and **Lemma 1 (`Lem:NONTERM`,
  `main.tex:598-600`)**: `SNAExec`, `SNAReturns`, and `lemma_nonterm`.
- **Algorithm 4 (`Alg:SNA_Term`, `main.tex:905-936`)**, **Lemma 3 (`Lem:TERM_N`,
  `main.tex:1021-1037`)**, and **Lemma 4 (`main.tex:1040-1047`)**: `SNATermExec`,
  `SNATermReturns`, `lemma_term_n`, and `lemma_snaTerm_nonterm`.
- **Algorithm 5 (`Alg:SNA_Refined`, `main.tex:1090-1135`)**, **Lemma 5 (`Lem:FinalTermination`,
  `main.tex:1179-1197`)**, and **Lemma 6 (`Lem:FinalNontermination`, `main.tex:1199-1207`)**:
  `SNARefinedExec`, `SNARefinedReturns`, `lemma_final_termination`, and
  `lemma_final_nontermination`.

Alongside the repaired operational semantics (`blockTerm` scanning `i ≥ 0` and full Definition 1
recurrent-set checks including `∃ x, φ x ∧ x ∈ P.init`), we also define the literal pseudocode
variants (`SNAReturnsLiteral`, `SNATermReturnsLiteral`, `SNARefinedReturnsLiteral`) used to
prove the counterexamples in `Counterexamples.lean`.
-/

public section

namespace Papers.arxiv_2608_08857

universe u

/-! ## Result Types and Helper Lemmas -/

/-- Output of Algorithm 1 (`Alg:SNA`, `main.tex:511`). -/
inductive SNAResult : Type
  | nonterm
  | unknown
  deriving DecidableEq, Repr

/-- Output of Algorithm 4 (`Alg:SNA_Term`, `main.tex:916`). -/
inductive TermResult : Type
  | term
  | nonterm
  | unknown
  deriving DecidableEq, Repr

/-- Output of Algorithm 5 (`Alg:SNA_Refined`, `main.tex:1101`). -/
inductive RefinedResult : Type
  | term
  | nonterm
  deriving DecidableEq, Repr

/-- Prepending a finite `ts.step`-trace from an initial state to an infinite `ts.step`-run starting
at a reachable state yields an infinite run of `ts`. -/
private theorem nonterminating_of_reachable_infinite_run {State : Type u}
    {ts : TransitionSystem State} {s : State} (hreach : ts.Reachable s)
    {f : ℕ → State} (hf0 : f 0 = s) (hfstep : ∀ i, ts.step (f i) (f (i + 1))) :
    ts.Nonterminating := by
  obtain ⟨k, s₀, hs₀init, hsteps⟩ := ts.reachable_iff_exists_relatesInSteps.mp hreach
  obtain ⟨xs, hxs0, hxslast, hxstr⟩ := ts.exists_trace_iff_relatesInSteps.mpr hsteps
  have hxstr' := ts.trace_iff.mp hxstr
  let run : ℕ → State := fun i ↦ if hi : i < k then xs ⟨i, by omega⟩ else f (i - k)
  refine ts.nonterminating_iff.mpr ⟨run, ⟨?_, ?_⟩⟩
  · by_cases hk : 0 < k
    · simp only [run, dite_eq_left hk]
      exact hxs0.symm ▸ hs₀init
    · have hk0 : k = 0 := by omega
      simp only [run, dite_eq_right hk, Nat.zero_sub, hf0]
      subst hk0
      have hEq : s₀ = s := hsteps.zero
      exact hEq ▸ hs₀init
  · intro i
    by_cases hi1 : i + 1 < k
    · have hi0 : i < k := by omega
      simp only [run, dite_eq_left hi0, dite_eq_left hi1]
      exact hxstr' ⟨i, hi0⟩
    · by_cases hi0 : i < k
      · have hik : i + 1 = k := by omega
        have hnotlt : ¬ (k < k) := Nat.lt_irrefl k
        simp only [run, dite_eq_left hi0, hik, dite_eq_right hnotlt, Nat.sub_self, hf0]
        rw [← hxslast]
        have hstep := hxstr' ⟨i, hi0⟩
        have hsucc : (⟨i, hi0⟩ : Fin k).succ = Fin.last k := by ext; simp [hik]
        rw [hsucc] at hstep
        exact hstep
      · simp only [run, dite_eq_right hi0, dite_eq_right hi1]
        have hsub : i + 1 - k = (i - k) + 1 := by omega
        rw [hsub]
        exact hfstep (i - k)

/-- Lifting a recurrent set from a sub-problem whose initial states are reachable in `ts₀` and
whose transitions are a subset of `ts₀.step` to nontermination of `ts₀`. -/
private theorem nonterminating_of_subproblem_recurrentSet {State : Type u}
    {ts₀ : TransitionSystem State} {P : SafetyProblem State}
    (hinit_reach : ∀ x, x ∈ P.init → ts₀.Reachable x)
    (htr_sub : ∀ x x', P.step x x' → ts₀.step x x')
    {φ : State → Prop} (hrec : IsRecurrentSet P.toTransitionSystem φ) :
    ts₀.Nonterminating := by
  obtain ⟨f, hf⟩ :=
    P.toTransitionSystem.nonterminating_iff.mp (nonterminating_of_isRecurrentSet hrec)
  exact nonterminating_of_reachable_infinite_run
    (hinit_reach (f 0) hf.init_zero) rfl (fun i ↦ htr_sub _ _ (hf.step i))

/-! ## Algorithm 1 (`Alg:SNA`) and Lemma 1 (`Lem:NONTERM`) -/

/-- Operational semantics of Algorithm 1 (`Alg:SNA`, `main.tex:501-530`) using repaired `blockTerm`
and the full Definition 1 recurrent-set check (`main.tex:545`). -/
inductive SNAExec {State : Type u} : SafetyProblem State → SNAResult → Prop
  | unsafe_step {P : SafetyProblem State} {n : ℕ} {res : SNAResult}
      (hbad : P.HasBadTrace n)
      (hnext : SNAExec (blockTerm P n) res) :
      SNAExec P res
  | safe_nonterm {P : SafetyProblem State} {φ : State → Prop}
      (hinv : P.IsInductiveInvariant φ)
      (hstep : ∀ x, φ x → ∃ x', P.step x x')
      (hne : ∃ x, φ x ∧ x ∈ P.init) :
      SNAExec P .nonterm
  | safe_unknown {P : SafetyProblem State} {φ : State → Prop}
      (hinv : P.IsInductiveInvariant φ)
      (hnot : ¬ ((∀ x, φ x → ∃ x', P.step x x') ∧ (∃ x, φ x ∧ x ∈ P.init))) :
      SNAExec P .unknown

/-- Algorithm 1 (`Alg:SNA`) invoked on `ts.toSinkSafetyProblem` returns `res`. -/
def SNAReturns {State : Type u} (ts : TransitionSystem State) (res : SNAResult) : Prop :=
  SNAExec ts.toSinkSafetyProblem res

/-- Characterization of `SNAReturns`. -/
theorem snaReturns_iff {State : Type u} {ts : TransitionSystem State} {res : SNAResult} :
    SNAReturns ts res ↔ SNAExec ts.toSinkSafetyProblem res :=
  Iff.rfl

/-- Soundness of `SNAExec`: if `SNAExec P .nonterm`, then `P.toTransitionSystem` is
nonterminating. -/
theorem snaExec_sound_nonterm {State : Type u} {P : SafetyProblem State}
    (h : SNAExec P .nonterm) : P.toTransitionSystem.Nonterminating := by
  generalize hres : SNAResult.nonterm = res at h
  induction h with
  | unsafe_step _ _ ih =>
    exact blockTerm_nonterminating_imp _ (ih hres)
  | safe_nonterm hinv hstep hne =>
    refine nonterminating_of_isRecurrentSet ⟨?_, hne⟩
    intro x hx
    obtain ⟨x', htr⟩ := hstep x hx
    exact ⟨x', htr, hinv.step_closed x x' hx htr⟩
  | safe_unknown _ _ =>
    cases hres

/-- **Lemma 1 (`Lem:NONTERM`, `main.tex:598-600`)**: if Algorithm 1 (`Alg:SNA`) returns `NONTERM`,
then the transition system is nonterminating. -/
theorem lemma_nonterm {State : Type u} {ts : TransitionSystem State}
    (h : SNAReturns ts .nonterm) : ts.Nonterminating := by
  simpa using snaExec_sound_nonterm h

/-- Corollary of Lemma 1 for the unbounded-trace-length formulation (`main.tex:428`). -/
theorem lemma_nonterm_unbounded {State : Type u} {ts : TransitionSystem State}
    (h : SNAReturns ts .nonterm) : ts.UnboundedNonterminating :=
  ts.unboundedNonterminating_of_nonterminating (lemma_nonterm h)

/-- Literal operational semantics of Algorithm 1 (`main.tex:501-530`) using `blockTermLiteral` and
the literal line-521 check omitting `∃ x, φ x ∧ x ∈ P.init`. -/
inductive SNAExecLiteral {State : Type u} : SafetyProblem State → SNAResult → Prop
  | unsafe_step {P : SafetyProblem State} {n : ℕ} {res : SNAResult}
      (hbad : P.HasBadTrace n)
      (hnext : SNAExecLiteral (blockTermLiteral P n) res) :
      SNAExecLiteral P res
  | safe_nonterm {P : SafetyProblem State} {φ : State → Prop}
      (hinv : P.IsInductiveInvariant φ)
      (hstep : ∀ x, φ x → ∃ x', P.step x x') :
      SNAExecLiteral P .nonterm
  | safe_unknown {P : SafetyProblem State} {φ : State → Prop}
      (hinv : P.IsInductiveInvariant φ)
      (hnot : ¬ ∀ x, φ x → ∃ x', P.step x x') :
      SNAExecLiteral P .unknown

/-- Literal Algorithm 1 (`Alg:SNA`) invoked on `ts.toSinkSafetyProblem` returns `res`. -/
def SNAReturnsLiteral {State : Type u} (ts : TransitionSystem State) (res : SNAResult) : Prop :=
  SNAExecLiteral ts.toSinkSafetyProblem res

/-- Characterization of `SNAReturnsLiteral`. -/
theorem snaReturnsLiteral_iff {State : Type u} {ts : TransitionSystem State} {res : SNAResult} :
    SNAReturnsLiteral ts res ↔ SNAExecLiteral ts.toSinkSafetyProblem res :=
  Iff.rfl

/-! ## Algorithm 4 (`Alg:SNA_Term`) and Lemmas 3 (`Lem:TERM_N`) & 4 -/

/-- Operational semantics of Algorithm 4 (`Alg:SNA_Term`, `main.tex:905-936`) with repaired
`blockTerm` and the full Definition 1 recurrent-set check (`main.tex:961`). -/
inductive SNATermExec {State : Type u} :
    SafetyProblem State → List (State → State → Prop) → TermResult → Prop
  | unsafe_continue {P : SafetyProblem State} {trInv trInv' : List (State → State → Prop)}
      {C : State → Prop} {n m : ℕ} {res : TermResult}
      (hbad : P.HasBadTrace n)
      (hsynth : TrInvGenStep P n trInv trInv' C)
      (hnotC : ({ P with bad := { x | ¬ C x } } : SafetyProblem State).HasBadTrace m)
      (hnext : SNATermExec (blockTerm P n) trInv' res) :
      SNATermExec P trInv res
  | unsafe_term {P : SafetyProblem State} {trInv trInv' : List (State → State → Prop)}
      {C invC : State → Prop} {n : ℕ}
      (hbad : P.HasBadTrace n)
      (hsynth : TrInvGenStep P n trInv trInv' C)
      (hsafeC :
        ({ P with bad := { x | ¬ C x } } : SafetyProblem State).IsInductiveInvariant invC) :
      SNATermExec P trInv .term
  | safe_nonterm {P : SafetyProblem State} {trInv : List (State → State → Prop)}
      {φ : State → Prop}
      (hinv : P.IsInductiveInvariant φ)
      (hstep : ∀ x, φ x → ∃ x', P.step x x' ∧ φ x')
      (hne : ∃ x, φ x ∧ x ∈ P.init) :
      SNATermExec P trInv .nonterm
  | safe_unknown {P : SafetyProblem State} {trInv : List (State → State → Prop)}
      {φ : State → Prop}
      (hinv : P.IsInductiveInvariant φ)
      (hnot : ¬ ((∀ x, φ x → ∃ x', P.step x x' ∧ φ x') ∧ (∃ x, φ x ∧ x ∈ P.init))) :
      SNATermExec P trInv .unknown

/-- Algorithm 4 (`Alg:SNA_Term`) invoked on `ts.toSinkSafetyProblem` with `TrInv = ⊥` (`[]`)
returns `res`. -/
def SNATermReturns {State : Type u} (ts : TransitionSystem State) (res : TermResult) : Prop :=
  SNATermExec ts.toSinkSafetyProblem [] res

/-- Characterization of `SNATermReturns`. -/
theorem snaTermReturns_iff {State : Type u} {ts : TransitionSystem State} {res : TermResult} :
    SNATermReturns ts res ↔ SNATermExec ts.toSinkSafetyProblem [] res :=
  Iff.rfl

/-- Termination soundness of `SNATermExec` under `P.SinkSound` and well-foundedness of all
disjuncts in `trInv`. -/
private theorem snaTermExec_sound_term {State : Type u} {P : SafetyProblem State}
    {trInv : List (State → State → Prop)}
    (h : SNATermExec P trInv .term)
    (hsink : P.SinkSound)
    (hwf : ∀ d ∈ trInv, IsWellFoundedRel d) :
    P.toTransitionSystem.Terminating := by
  generalize hres : TermResult.term = res at h
  induction h with
  | unsafe_continue _ hsynth _ _ ih =>
    exact blockTerm_terminating_imp hsink _
      (ih (blockTerm_sinkSound hsink _) (hsynth.all_wf hwf) hres)
  | @unsafe_term P trInv trInv' C invC n _ hsynth hsafeC =>
    have hsafe : ({ P with bad := { x | ¬ C x } } : SafetyProblem State).IsSafe :=
      SafetyProblem.isSafe_of_isInductiveInvariant _ hsafeC
    have hC_reach : ∀ x, P.Reachable x → C x := by
      intro x hx
      by_contra hnot
      exact (SafetyProblem.isSafe_iff _).mp hsafe x hx hnot
    have hcov := hsynth.isCoverageFormula hsink
    exact lemma_term hC_reach (hsynth.isDisjunctivelyWellFounded hwf) hcov.step_cov hcov.trans_cov
  | safe_nonterm _ _ _ => cases hres
  | safe_unknown _ _ => cases hres

/-- Nontermination soundness of `SNATermExec`. -/
private theorem snaTermExec_sound_nonterm {State : Type u} {P : SafetyProblem State}
    {trInv : List (State → State → Prop)}
    (h : SNATermExec P trInv .nonterm) :
    P.toTransitionSystem.Nonterminating := by
  generalize hres : TermResult.nonterm = res at h
  induction h with
  | unsafe_continue _ _ _ _ ih =>
    exact blockTerm_nonterminating_imp _ (ih hres)
  | unsafe_term _ _ _ => cases hres
  | safe_nonterm _ hstep hne =>
    exact nonterminating_of_isRecurrentSet ⟨hstep, hne⟩
  | safe_unknown _ _ => cases hres

/-- **Lemma 3 (`Lem:TERM_N`, `main.tex:1021-1037`)**: if Algorithm 4 (`Alg:SNA_Term`) returns
`TERM`, then the transition system `ts` is terminating. -/
theorem lemma_term_n {State : Type u} {ts : TransitionSystem State}
    (h : SNATermReturns ts .term) : ts.Terminating := by
  simpa using snaTermExec_sound_term h (SafetyProblem.sinkSound_toSinkSafetyProblem ts)
    (fun _ hd ↦ by cases hd)

/-- Sharp finitely-branching strengthening of Lemma 3 (`Lem:TERM_N`): when `ts` is finitely
branching, Algorithm 4 returning `TERM` also yields `ts.BoundedTerminating` (`main.tex:445`) via
König's lemma. -/
theorem lemma_term_n_bounded_of_finitelyBranching {State : Type u} {ts : TransitionSystem State}
    (hfb : ts.FinitelyBranching) (h : SNATermReturns ts .term) : ts.BoundedTerminating :=
  (ts.terminating_iff_boundedTerminating_of_finitelyBranching hfb).mp (lemma_term_n h)

/-- **Lemma 4 (unlabeled, `main.tex:1040-1047`)**: if Algorithm 4 (`Alg:SNA_Term`) returns
`NONTERM`, then the transition system `ts` is nonterminating. -/
theorem lemma_snaTerm_nonterm {State : Type u} {ts : TransitionSystem State}
    (h : SNATermReturns ts .nonterm) : ts.Nonterminating := by
  simpa using snaTermExec_sound_nonterm h

/-- Corollary of Lemma 4 for the unbounded-trace-length formulation (`main.tex:428`). -/
theorem lemma_snaTerm_nonterm_unbounded {State : Type u} {ts : TransitionSystem State}
    (h : SNATermReturns ts .nonterm) : ts.UnboundedNonterminating :=
  ts.unboundedNonterminating_of_nonterminating (lemma_snaTerm_nonterm h)

/-- Literal operational semantics of Algorithm 4 (`main.tex:905-936`) using `blockTermLiteral`
(line 571 `while i > 0`) and literal line 929 (omitting `∃ x, φ x ∧ x ∈ P.init`). -/
inductive SNATermExecLiteral {State : Type u} :
    SafetyProblem State → List (State → State → Prop) → TermResult → Prop
  | unsafe_continue {P : SafetyProblem State} {trInv trInv' : List (State → State → Prop)}
      {C : State → Prop} {n m : ℕ} {res : TermResult}
      (hbad : P.HasBadTrace n)
      (hsynth : TrInvGenStep P n trInv trInv' C)
      (hnotC : ({ P with bad := { x | ¬ C x } } : SafetyProblem State).HasBadTrace m)
      (hnext : SNATermExecLiteral (blockTermLiteral P n) trInv' res) :
      SNATermExecLiteral P trInv res
  | unsafe_term {P : SafetyProblem State} {trInv trInv' : List (State → State → Prop)}
      {C invC : State → Prop} {n : ℕ}
      (hbad : P.HasBadTrace n)
      (hsynth : TrInvGenStep P n trInv trInv' C)
      (hsafeC :
        ({ P with bad := { x | ¬ C x } } : SafetyProblem State).IsInductiveInvariant invC) :
      SNATermExecLiteral P trInv .term
  | safe_nonterm {P : SafetyProblem State} {trInv : List (State → State → Prop)}
      {φ : State → Prop}
      (hinv : P.IsInductiveInvariant φ)
      (hstep : ∀ x, φ x → ∃ x', P.step x x' ∧ φ x') :
      SNATermExecLiteral P trInv .nonterm
  | safe_unknown {P : SafetyProblem State} {trInv : List (State → State → Prop)}
      {φ : State → Prop}
      (hinv : P.IsInductiveInvariant φ)
      (hnot : ¬ ∀ x, φ x → ∃ x', P.step x x' ∧ φ x') :
      SNATermExecLiteral P trInv .unknown

/-- Literal Algorithm 4 (`Alg:SNA_Term`) invoked on `ts.toSinkSafetyProblem` with `TrInv = ⊥`. -/
def SNATermReturnsLiteral {State : Type u} (ts : TransitionSystem State)
    (res : TermResult) : Prop :=
  SNATermExecLiteral ts.toSinkSafetyProblem [] res

/-- Characterization of `SNATermReturnsLiteral`. -/
theorem snaTermReturnsLiteral_iff {State : Type u} {ts : TransitionSystem State}
    {res : TermResult} :
    SNATermReturnsLiteral ts res ↔ SNATermExecLiteral ts.toSinkSafetyProblem [] res :=
  Iff.rfl

/-! ## Algorithm 5 (`Alg:SNA_Refined`) and Lemmas 5 & 6 -/

/-- Line 1114 of Algorithm 5 (`main.tex:1114`): reachable states `S_m(X)` in `¬ C(X)` at the end of
an `m`-step trace from `P.init`. -/
def uncoveredSlice {State : Type u} (P : SafetyProblem State) (C : State → Prop) (m : ℕ)
    (x : State) : Prop :=
  ∃ x₀, x₀ ∈ P.init ∧ Relation.RelatesInSteps P.step x₀ x m ∧ ¬ C x

/-- Characterization of `uncoveredSlice`. -/
theorem uncoveredSlice_iff {State : Type u} {P : SafetyProblem State} {C : State → Prop}
    {m : ℕ} {x : State} :
    uncoveredSlice P C m x ↔
      ∃ x₀, x₀ ∈ P.init ∧ Relation.RelatesInSteps P.step x₀ x m ∧ ¬ C x :=
  Iff.rfl

/-- Equivalence between `uncoveredSlice P C m x` and the explicit quantifier-elimination formula
in line 1114 of Algorithm 5 (`main.tex:1114`). -/
theorem uncoveredSlice_iff_exists_trace {State : Type u} {P : SafetyProblem State}
    {C : State → Prop} {m : ℕ} {x : State} :
    uncoveredSlice P C m x ↔
      ∃ xs : Fin (m + 1) → State,
        xs 0 ∈ P.init ∧ P.Trace m xs ∧ ¬ C (xs (Fin.last m)) ∧ xs (Fin.last m) = x := by
  constructor
  · rintro ⟨x₀, hinit, hsteps, hnotC⟩
    obtain ⟨xs, h0, hlast, htr⟩ := (P.toTransitionSystem.exists_trace_iff_relatesInSteps).mpr hsteps
    exact ⟨xs, h0.symm ▸ hinit, htr, hlast.symm ▸ hnotC, hlast⟩
  · rintro ⟨xs, hinit, htr, hnotC, hlast⟩
    refine ⟨xs 0, hinit, ?_, hlast ▸ hnotC⟩
    exact (P.toTransitionSystem.exists_trace_iff_relatesInSteps).mp ⟨xs, rfl, hlast, htr⟩

/-- Operational semantics of Algorithm 5 (`Alg:SNA_Refined`, `main.tex:1090-1135`) with repaired
`blockTerm` and the full Definition 1 recurrent-set check (`main.tex:1159`, `main.tex:1204`). -/
inductive SNARefinedExec {State : Type u} :
    List (SafetyProblem State) → List (State → State → Prop) → RefinedResult → Prop
  | unsafe_push {P : SafetyProblem State} {rest : List (SafetyProblem State)}
      {trInv trInv' : List (State → State → Prop)} {C : State → Prop} {n m : ℕ}
      {res : RefinedResult}
      (hbad : P.HasBadTrace n)
      (hsynth : TrInvGenStep P n trInv trInv' C)
      (hnotC : ({ P with bad := { x | ¬ C x } } : SafetyProblem State).HasBadTrace m)
      (hnext : SNARefinedExec
        ({ init := { x | uncoveredSlice P C m x }, tr := P.tr, bad := { x | C x } } ::
          blockTerm P n :: rest)
        trInv' res) :
      SNARefinedExec (P :: rest) trInv res
  | unsafe_term {P : SafetyProblem State} {trInv trInv' : List (State → State → Prop)}
      {C invC : State → Prop} {n : ℕ}
      (hbad : P.HasBadTrace n)
      (hsynth : TrInvGenStep P n trInv trInv' C)
      (hsafeC :
        ({ P with bad := { x | ¬ C x } } : SafetyProblem State).IsInductiveInvariant invC) :
      SNARefinedExec [P] trInv .term
  | unsafe_pop_continue {P Q : SafetyProblem State} {rest : List (SafetyProblem State)}
      {trInv trInv' : List (State → State → Prop)} {C invC : State → Prop} {n : ℕ}
      {res : RefinedResult}
      (hbad : P.HasBadTrace n)
      (hsynth : TrInvGenStep P n trInv trInv' C)
      (hsafeC :
        ({ P with bad := { x | ¬ C x } } : SafetyProblem State).IsInductiveInvariant invC)
      (hnext : SNARefinedExec (Q :: rest) trInv' res) :
      SNARefinedExec (P :: Q :: rest) trInv res
  | safe_nonterm {P : SafetyProblem State} {rest : List (SafetyProblem State)}
      {trInv : List (State → State → Prop)} {φ : State → Prop}
      (hinv : P.IsInductiveInvariant φ)
      (hstep : ∀ x, φ x → ∃ x', P.step x x' ∧ φ x')
      (hne : ∃ x, φ x ∧ x ∈ P.init) :
      SNARefinedExec (P :: rest) trInv .nonterm
  | safe_trivial_term {P : SafetyProblem State} {trInv : List (State → State → Prop)}
      {φ : State → Prop}
      (hinv : P.IsInductiveInvariant φ)
      (hnotRec : ¬ ((∀ x, φ x → ∃ x', P.step x x' ∧ φ x') ∧ (∃ x, φ x ∧ x ∈ P.init)))
      (hunsat : ∀ x x', ¬ (x ∈ P.init ∧ P.step x x')) :
      SNARefinedExec [P] trInv .term
  | safe_trivial_continue {P Q : SafetyProblem State} {rest : List (SafetyProblem State)}
      {trInv : List (State → State → Prop)} {φ : State → Prop} {res : RefinedResult}
      (hinv : P.IsInductiveInvariant φ)
      (hnotRec : ¬ ((∀ x, φ x → ∃ x', P.step x x' ∧ φ x') ∧ (∃ x, φ x ∧ x ∈ P.init)))
      (hunsat : ∀ x x', ¬ (x ∈ P.init ∧ P.step x x'))
      (hnext : SNARefinedExec (Q :: rest) trInv res) :
      SNARefinedExec (P :: Q :: rest) trInv res
  | safe_refine_sink {P : SafetyProblem State} {rest : List (SafetyProblem State)}
      {trInv : List (State → State → Prop)} {φ : State → Prop} {res : RefinedResult}
      (hinv : P.IsInductiveInvariant φ)
      (hnotRec : ¬ ((∀ x, φ x → ∃ x', P.step x x' ∧ φ x') ∧ (∃ x, φ x ∧ x ∈ P.init)))
      (hsat : ∃ x x', x ∈ P.init ∧ P.step x x')
      (hnext : SNARefinedExec
        ({ P with bad := { s | P.toTransitionSystem.sink s } } :: rest) trInv res) :
      SNARefinedExec (P :: rest) trInv res

/-- Algorithm 5 (`Alg:SNA_Refined`) invoked with stack `[ts.toSinkSafetyProblem]` and
`TrInv = ⊥` (`[]`) returns `res`. -/
def SNARefinedReturns {State : Type u} (ts : TransitionSystem State) (res : RefinedResult) : Prop :=
  SNARefinedExec [ts.toSinkSafetyProblem] [] res

/-- Characterization of `SNARefinedReturns`. -/
theorem snaRefinedReturns_iff {State : Type u} {ts : TransitionSystem State}
    {res : RefinedResult} :
    SNARefinedReturns ts res ↔ SNARefinedExec [ts.toSinkSafetyProblem] [] res :=
  Iff.rfl

/-- Stack invariant for Algorithm 5 (`Alg:SNA_Refined`): every problem on the stack has reachable
initial states and a sub-relation of `ts₀.step`, and the bottom element has sound sink states and
controls termination of `ts₀`. -/
private structure RefinedStackInv {State : Type u} (ts₀ : TransitionSystem State)
    (prs : List (SafetyProblem State)) : Prop where
  all_sub : ∀ Q ∈ prs,
    (∀ x, x ∈ Q.init → ts₀.Reachable x) ∧ (∀ x x', Q.step x x' → ts₀.step x x')
  bottom_sound : ∀ (hne : prs ≠ []),
    (prs.getLast hne).SinkSound ∧
    ((prs.getLast hne).toTransitionSystem.Terminating → ts₀.Terminating)

/-- Combined soundness of `SNARefinedExec` under `RefinedStackInv` and well-foundedness of
`trInv`. -/
private theorem snaRefinedExec_sound {State : Type u} {ts₀ : TransitionSystem State}
    {prs : List (SafetyProblem State)} {trInv : List (State → State → Prop)} {res : RefinedResult}
    (h : SNARefinedExec prs trInv res)
    (hinvStack : RefinedStackInv ts₀ prs)
    (hwf : ∀ d ∈ trInv, IsWellFoundedRel d) :
    (res = .term → ts₀.Terminating) ∧ (res = .nonterm → ts₀.Nonterminating) := by
  induction h with
  | @unsafe_push P rest trInv trInv' C n m res _ hsynth _ _ ih =>
    have hPsub := hinvStack.all_sub P List.mem_cons_self
    refine ih ⟨?_, ?_⟩ (hsynth.all_wf hwf)
    · intro Q hQ
      simp only [List.mem_cons] at hQ
      rcases hQ with rfl | rfl | hrest
      · refine ⟨?_, hPsub.2⟩
        intro x hx
        obtain ⟨x₀, hx₀, hsteps, _⟩ := uncoveredSlice_iff.mp hx
        have hrtc : Relation.ReflTransGen ts₀.step x₀ x :=
          (hsteps.map id (fun a b hab ↦ hPsub.2 a b hab)).reflTransGen
        exact ts₀.reachable_of_reflTransGen (hPsub.1 x₀ hx₀) hrtc
      · exact ⟨fun x hx ↦ hPsub.1 x (blockTerm_init_subset P n x hx),
          fun x x' htr ↦ hPsub.2 x x' (blockTerm_tr_subset P n x x' htr)⟩
      · exact hinvStack.all_sub Q (List.mem_cons_of_mem P hrest)
    · intro hne
      cases rest with
      | nil =>
        have hbot := hinvStack.bottom_sound (List.cons_ne_nil P [])
        simp only [List.getLast_cons_cons, List.getLast_singleton] at hbot ⊢
        exact ⟨blockTerm_sinkSound hbot.1 n,
          fun ht ↦ hbot.2 (blockTerm_terminating_imp hbot.1 n ht)⟩
      | cons Q rs =>
        have hbot := hinvStack.bottom_sound (List.cons_ne_nil P (Q :: rs))
        simpa only [List.getLast_cons_cons] using hbot
  | @unsafe_term P trInv trInv' C invC n _ hsynth hsafeC =>
    refine ⟨fun _ ↦ ?_, fun hc ↦ by cases hc⟩
    have hbot := hinvStack.bottom_sound (List.cons_ne_nil P [])
    simp only [List.getLast_singleton] at hbot
    have hsafe : ({ P with bad := { x | ¬ C x } } : SafetyProblem State).IsSafe :=
      SafetyProblem.isSafe_of_isInductiveInvariant _ hsafeC
    have hC_reach : ∀ x, P.Reachable x → C x := by
      intro x hx
      by_contra hnot
      exact (SafetyProblem.isSafe_iff _).mp hsafe x hx hnot
    have hcov := hsynth.isCoverageFormula hbot.1
    exact hbot.2
      (lemma_term hC_reach (hsynth.isDisjunctivelyWellFounded hwf) hcov.step_cov hcov.trans_cov)
  | @unsafe_pop_continue P Q rest trInv trInv' C invC n res _ hsynth _ _ ih =>
    refine ih ⟨?_, ?_⟩ (hsynth.all_wf hwf)
    · intro R hR
      exact hinvStack.all_sub R (List.mem_cons_of_mem P hR)
    · intro hne
      have hbot := hinvStack.bottom_sound (List.cons_ne_nil P (Q :: rest))
      simpa only [List.getLast_cons_cons] using hbot
  | @safe_nonterm P rest trInv φ _ hstep hne =>
    refine ⟨fun hc ↦ ?_, fun _ ↦ ?_⟩
    · cases hc
    · have hPsub := hinvStack.all_sub P List.mem_cons_self
      exact nonterminating_of_subproblem_recurrentSet hPsub.1 hPsub.2 ⟨hstep, hne⟩
  | @safe_trivial_term P trInv φ _ _ hunsat =>
    refine ⟨fun _ ↦ ?_, fun hc ↦ by cases hc⟩
    have hbot := hinvStack.bottom_sound (List.cons_ne_nil P [])
    simp only [List.getLast_singleton] at hbot
    apply hbot.2
    rw [TransitionSystem.terminating_iff, TransitionSystem.nonterminating_iff]
    rintro ⟨f, hf⟩
    exact hunsat (f 0) (f 1) ⟨hf.init_zero, hf.step 0⟩
  | @safe_trivial_continue P Q rest trInv φ res _ _ _ _ ih =>
    refine ih ⟨?_, ?_⟩ hwf
    · intro R hR
      exact hinvStack.all_sub R (List.mem_cons_of_mem P hR)
    · intro hne
      have hbot := hinvStack.bottom_sound (List.cons_ne_nil P (Q :: rest))
      simpa only [List.getLast_cons_cons] using hbot
  | @safe_refine_sink P rest trInv φ res _ _ _ _ ih =>
    have hPsub := hinvStack.all_sub P List.mem_cons_self
    refine ih ⟨?_, ?_⟩ hwf
    · intro R hR
      simp only [List.mem_cons] at hR
      rcases hR with rfl | hrest
      · exact hPsub
      · exact hinvStack.all_sub R (List.mem_cons_of_mem P hrest)
    · intro hne
      cases rest with
      | nil =>
        have hbot := hinvStack.bottom_sound (List.cons_ne_nil P [])
        simp only [List.getLast_singleton] at hbot ⊢
        refine ⟨(SafetyProblem.sinkSound_iff _).mpr fun s hs ↦ ?_, hbot.2⟩
        exact (P.toTransitionSystem.sink_iff).mp hs
      | cons Q rs =>
        have hbot := hinvStack.bottom_sound (List.cons_ne_nil P (Q :: rs))
        simpa only [List.getLast_cons_cons] using hbot

/-- Initial stack `[ts.toSinkSafetyProblem]` satisfies `RefinedStackInv ts`. -/
private theorem refinedStackInv_init {State : Type u} (ts : TransitionSystem State) :
    RefinedStackInv ts [ts.toSinkSafetyProblem] := by
  refine ⟨?_, ?_⟩
  · intro Q hQ
    simp only [List.mem_singleton] at hQ
    subst hQ
    exact ⟨fun _ h ↦ ts.reachable_of_init (by simpa using h), fun _ _ h ↦ by simpa using h⟩
  · intro _
    simp only [List.getLast_singleton]
    exact ⟨SafetyProblem.sinkSound_toSinkSafetyProblem ts, fun h ↦ by simpa using h⟩

/-- **Lemma 5 (`Lem:FinalTermination`, `main.tex:1179-1197`)**: if Algorithm 5
(`Alg:SNA_Refined`) returns `TERM`, then the original transition system `ts` is terminating. -/
theorem lemma_final_termination {State : Type u} {ts : TransitionSystem State}
    (h : SNARefinedReturns ts .term) : ts.Terminating :=
  (snaRefinedExec_sound h (refinedStackInv_init ts) (fun _ hd ↦ by cases hd)).1 rfl

/-- Sharp finitely-branching strengthening of Lemma 5 (`Lem:FinalTermination`): when `ts` is
finitely branching, Algorithm 5 returning `TERM` also yields `ts.BoundedTerminating`
(`main.tex:445`) via König's lemma. -/
theorem lemma_final_termination_bounded_of_finitelyBranching {State : Type u}
    {ts : TransitionSystem State} (hfb : ts.FinitelyBranching)
    (h : SNARefinedReturns ts .term) : ts.BoundedTerminating :=
  (ts.terminating_iff_boundedTerminating_of_finitelyBranching hfb).mp
    (lemma_final_termination h)

/-- **Lemma 6 (`Lem:FinalNontermination`, `main.tex:1199-1207`)**: if Algorithm 5
(`Alg:SNA_Refined`) returns `NONTERM`, then the original transition system `ts` is
nonterminating. -/
theorem lemma_final_nontermination {State : Type u} {ts : TransitionSystem State}
    (h : SNARefinedReturns ts .nonterm) : ts.Nonterminating :=
  (snaRefinedExec_sound h (refinedStackInv_init ts) (fun _ hd ↦ by cases hd)).2 rfl

/-- Corollary of Lemma 6 for the unbounded-trace-length formulation (`main.tex:428`). -/
theorem lemma_final_nontermination_unbounded {State : Type u} {ts : TransitionSystem State}
    (h : SNARefinedReturns ts .nonterm) : ts.UnboundedNonterminating :=
  ts.unboundedNonterminating_of_nonterminating (lemma_final_nontermination h)

/-- Literal operational semantics of Algorithm 5 (`main.tex:1090-1135`) using `blockTermLiteral`
(line 571 `while i > 0`) and literal line 1122 (omitting `∃ x, φ x ∧ x ∈ P.init`). -/
inductive SNARefinedExecLiteral {State : Type u} :
    List (SafetyProblem State) → List (State → State → Prop) → RefinedResult → Prop
  | unsafe_push {P : SafetyProblem State} {rest : List (SafetyProblem State)}
      {trInv trInv' : List (State → State → Prop)} {C : State → Prop} {n m : ℕ}
      {res : RefinedResult}
      (hbad : P.HasBadTrace n)
      (hsynth : TrInvGenStep P n trInv trInv' C)
      (hnotC : ({ P with bad := { x | ¬ C x } } : SafetyProblem State).HasBadTrace m)
      (hnext : SNARefinedExecLiteral
        ({ init := { x | uncoveredSlice P C m x }, tr := P.tr, bad := { x | C x } } ::
          blockTermLiteral P n :: rest)
        trInv' res) :
      SNARefinedExecLiteral (P :: rest) trInv res
  | unsafe_term {P : SafetyProblem State} {trInv trInv' : List (State → State → Prop)}
      {C invC : State → Prop} {n : ℕ}
      (hbad : P.HasBadTrace n)
      (hsynth : TrInvGenStep P n trInv trInv' C)
      (hsafeC :
        ({ P with bad := { x | ¬ C x } } : SafetyProblem State).IsInductiveInvariant invC) :
      SNARefinedExecLiteral [P] trInv .term
  | unsafe_pop_continue {P Q : SafetyProblem State} {rest : List (SafetyProblem State)}
      {trInv trInv' : List (State → State → Prop)} {C invC : State → Prop} {n : ℕ}
      {res : RefinedResult}
      (hbad : P.HasBadTrace n)
      (hsynth : TrInvGenStep P n trInv trInv' C)
      (hsafeC :
        ({ P with bad := { x | ¬ C x } } : SafetyProblem State).IsInductiveInvariant invC)
      (hnext : SNARefinedExecLiteral (Q :: rest) trInv' res) :
      SNARefinedExecLiteral (P :: Q :: rest) trInv res
  | safe_nonterm {P : SafetyProblem State} {rest : List (SafetyProblem State)}
      {trInv : List (State → State → Prop)} {φ : State → Prop}
      (hinv : P.IsInductiveInvariant φ)
      (hstep : ∀ x, φ x → ∃ x', P.step x x' ∧ φ x') :
      SNARefinedExecLiteral (P :: rest) trInv .nonterm
  | safe_trivial_term {P : SafetyProblem State} {trInv : List (State → State → Prop)}
      {φ : State → Prop}
      (hinv : P.IsInductiveInvariant φ)
      (hnotRec : ¬ ∀ x, φ x → ∃ x', P.step x x' ∧ φ x')
      (hunsat : ∀ x x', ¬ (x ∈ P.init ∧ P.step x x')) :
      SNARefinedExecLiteral [P] trInv .term
  | safe_trivial_continue {P Q : SafetyProblem State} {rest : List (SafetyProblem State)}
      {trInv : List (State → State → Prop)} {φ : State → Prop} {res : RefinedResult}
      (hinv : P.IsInductiveInvariant φ)
      (hnotRec : ¬ ∀ x, φ x → ∃ x', P.step x x' ∧ φ x')
      (hunsat : ∀ x x', ¬ (x ∈ P.init ∧ P.step x x'))
      (hnext : SNARefinedExecLiteral (Q :: rest) trInv res) :
      SNARefinedExecLiteral (P :: Q :: rest) trInv res
  | safe_refine_sink {P : SafetyProblem State} {rest : List (SafetyProblem State)}
      {trInv : List (State → State → Prop)} {φ : State → Prop} {res : RefinedResult}
      (hinv : P.IsInductiveInvariant φ)
      (hnotRec : ¬ ∀ x, φ x → ∃ x', P.step x x' ∧ φ x')
      (hsat : ∃ x x', x ∈ P.init ∧ P.step x x')
      (hnext : SNARefinedExecLiteral
        ({ P with bad := { s | P.toTransitionSystem.sink s } } :: rest) trInv res) :
      SNARefinedExecLiteral (P :: rest) trInv res

/-- Literal Algorithm 5 (`Alg:SNA_Refined`) invoked on `[ts.toSinkSafetyProblem]` with
`TrInv = ⊥`. -/
def SNARefinedReturnsLiteral {State : Type u} (ts : TransitionSystem State)
    (res : RefinedResult) : Prop :=
  SNARefinedExecLiteral [ts.toSinkSafetyProblem] [] res

/-- Characterization of `SNARefinedReturnsLiteral`. -/
theorem snaRefinedReturnsLiteral_iff {State : Type u} {ts : TransitionSystem State}
    {res : RefinedResult} :
    SNARefinedReturnsLiteral ts res ↔ SNARefinedExecLiteral [ts.toSinkSafetyProblem] [] res :=
  Iff.rfl

end Papers.arxiv_2608_08857
