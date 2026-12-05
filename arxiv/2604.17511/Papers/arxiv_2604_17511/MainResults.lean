module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcelo Fernandez, "Atomic Decision
   Boundaries: A Structural Requirement for Guaranteeing Execution-Time Admissibility in
   Autonomous Systems", arXiv:2604.17511, https://arxiv.org/abs/2604.17511, DOI:
   https://doi.org/10.5281/zenodo.19670649. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_17511.DecisionBoundary

/-!
# Main Results: Non-Equivalence, Corollaries, Escalation Closure & Partial Atomicity
(`arXiv:2604.17511`, §5 & §6)

This module proves Theorem 5.1 (`thm:main`), Corollaries 5.2–5.5 (`cor:impossibility`,
`cor:extstate`, `cor:execprop`, `cor:escalate`), and the formal characterization of partially
atomic systems in Remark 6.1 (`rem:partial-atomic`) from Marcelo Fernandez, *Atomic Decision
Boundaries: A Structural Requirement for Guaranteeing Execution-Time Admissibility in Autonomous
Systems* (`arXiv:2604.17511`).

## Main definitions

- `AtomicEscalationLabel`, `AtomicEscalationSystem`, `canonicalAtomicEscalationSystem`: atomic
  primary boundary paired with atomic supervisor resolution (`def:resolve`, `cor:escalate`).
- `SplitEscalationLabel`, `SplitEscalationSystem`, `CanonicalSplitEscalationState`,
  `canonicalSplitEscalationSystem`: atomic primary boundary paired with split supervisor
  resolution (`cor:escalate`).
- `EscalationNonTrivial`: coupled non-triviality assumption for escalated supervisor resolution.
- `ResolutionBoundaryMode`, `canonicalEscalationPreservesAdmissibility`: architectural selector
  for the biconditional statement of Corollary 5.5 (`cor:escalate`).
- `localProtectingEnvLTS`: environment LTS over `S_local × S_global` that mutates only the
  global component (`rem:partial-atomic`).

## Main results

- `split_witness_trace` & `non_equivalence_split_atomic`: Theorem 5.1 (`thm:main`).
- `impossibility_split_admissibility`: Corollary 5.2 (`cor:impossibility`).
- `external_state_does_not_restore_atomicity`,
  `external_state_does_not_restore_atomicity_of_extOf`, and
  `external_state_atomic_restores_admissibility`: Corollary 5.3 (`cor:extstate`).
- `admissibility_is_property_of_execution`: Corollary 5.4 (`cor:execprop`).
- `atomicEscalation_preservesAdmissibility`, `splitEscalation_not_preservesAdmissibility`,
  `splitEscalation_exists_violating_trace_from_clean`, and `escalation_closure_iff`:
  Corollary 5.5 (`cor:escalate`), with necessity reduced directly to Theorem 5.1.
- `partiallyAtomic_preservesAdmissibility_of_local_adm` and
  `partiallyAtomic_not_preservesAdmissibility_of_global_dep`: Remark 6.1 (`rem:partial-atomic`).
-/

public section

namespace Papers.arxiv_2604_17511

universe u v w u' u'' uE

/-! ### Theorem 5.1: Non-Equivalence of Split and Atomic Systems (`thm:main`) -/

section NonEquivalence

variable {S : Type u} {A : Type v} {E : Type w} {Qs : Type u'} {Qa : Type u''}
variable {envLTS : Cslib.LTS S E} {adm : S → A → Bool}
variable {D : S → A → Disposition} {T : S → A → S}

/-- Constructive three-step violating trace `σ*` in any split evaluation system under
`CoupledNonTrivial` (`main.tex:730-755`):
`embed s —dec(a)→ qD —env(e)→ q* —exec(a)→ qEnd`, where `adm s a = true` at evaluation time
and `adm s* a = false` at execution time. -/
theorem split_witness_trace (M_split : SplitSystem envLTS D T Qs)
    (hnt : CoupledNonTrivial envLTS adm D) :
    ∃ (σ : ExecutionTrace M_split.lts) (qEval qD qStar qEnd : Qs) (a : A) (e : E),
      σ.start = qEval ∧
      σ.finish = qEnd ∧
      σ.labels = [.dec a, .env e, .exec a] ∧
      σ.states = [qEval, qD, qStar, qEnd] ∧
      σ.OccursIn qEval (.dec a) qD ∧
      σ.OccursIn qD (.env e) qStar ∧
      σ.OccursIn qStar (.exec a) qEnd ∧
      adm (M_split.sysState qEval) a = true ∧
      M_split.recorded qD = some (a, .allow) ∧
      M_split.sysState qEnd = T (M_split.sysState qStar) a ∧
      adm (M_split.sysState qStar) a = false := by
  rcases coupledNonTrivial_iff.mp hnt with ⟨s, a, e, sStar, hadm, hallow, hEnv, hnot⟩
  -- Step 1: decision transition `dec(a)` fires in `embed s`, recording `(a, Allow)`.
  obtain ⟨qD, hDec, hsD, hRecD⟩ := M_split.dec_exists s a
  rw [hallow] at hRecD
  -- Step 2: uncontrollable environment transition `e` interleaves, reaching `s*`.
  have hEnvD : envLTS.Tr (M_split.sysState qD) e sStar := hsD.symm ▸ hEnv
  obtain ⟨qStar, hEnvStep, hsStar, hRecStar⟩ := M_split.env_interleave qD e sStar hEnvD
  rw [hRecD] at hRecStar
  -- Step 3: execution transition `exec(a)` fires in `q*` based on recorded `Allow`.
  obtain ⟨qEnd, hExecStep, hsEnd⟩ := M_split.exec_exists qStar a hRecStar
  -- Assemble the 3-step trace `σ*`.
  let σ₃ : ExecutionTrace M_split.lts := ExecutionTrace.ofTr hExecStep
  let σ₂ : ExecutionTrace M_split.lts := σ₃.cons hEnvStep
  let σ : ExecutionTrace M_split.lts := σ₂.cons hDec
  refine ⟨σ, M_split.embed s, qD, qStar, qEnd, a, e, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ExecutionTrace.occursIn_cons_head hDec
  · exact ExecutionTrace.occursIn_cons_of_occursIn hDec (ExecutionTrace.occursIn_cons_head hEnvStep)
  · exact ExecutionTrace.occursIn_cons_of_occursIn hDec
      (ExecutionTrace.occursIn_cons_of_occursIn hEnvStep (ExecutionTrace.occursIn_ofTr hExecStep))
  · simpa [M_split.sysState_embed s] using hadm
  · exact hRecD
  · exact hsEnd
  · simpa [hsStar] using hnot

/-- **Theorem 5.1 (Non-Equivalence of Split and Atomic Systems, `thm:main`)**:
Under `CoupledNonTrivial` (coupled Assumption 2.1), Assumption 2.2 (captured by `SplitSystem`),
and `DecisionConsistent adm D`:
1. There exists an execution trace `σ*` of `M_split` containing an `exec(a)` transition committing
   `T(s*, a)` from a state `s*` with `adm s* a = false`.
2. No execution trace of `M_atom` commits `T(·, a)` in any state where `adm` is `false`.
3. Consequently, `M_split` does not preserve admissibility, while `M_atom` does. -/
theorem non_equivalence_split_atomic
    (M_split : SplitSystem envLTS D T Qs)
    (M_atom : AtomicSystem envLTS D T Qa)
    (hcons : DecisionConsistent adm D)
    (hnt : CoupledNonTrivial envLTS adm D) :
    (∃ (σ : ExecutionTrace M_split.lts) (qStar qEnd : Qs) (a : A),
      σ.OccursIn qStar (.exec a) qEnd ∧
      M_split.sysState qEnd = T (M_split.sysState qStar) a ∧
      adm (M_split.sysState qStar) a = false) ∧
    (∀ (σ : ExecutionTrace M_atom.lts) (q q' : Qa) (a : A),
      σ.OccursIn q (.agent a .allow) q' → adm (M_atom.sysState q) a = true) ∧
    (¬ M_split.PreservesAdmissibility adm ∧ M_atom.PreservesAdmissibility adm) := by
  obtain ⟨σ, _, _, qStar, qEnd, a, _, _, _, _, _, _, _, hOccExec, _, _, hEnd, hNot⟩ :=
    split_witness_trace M_split hnt
  have hAtomPres : M_atom.PreservesAdmissibility adm :=
    M_atom.preservesAdmissibility_of_consistent hcons
  have hSplitNotPres : ¬ M_split.PreservesAdmissibility adm := by
    intro hPres
    have hTrue := hPres.apply hOccExec
    rw [hNot] at hTrue
    exact Bool.noConfusion hTrue
  refine ⟨⟨σ, qStar, qEnd, a, hOccExec, hEnd, hNot⟩, ?_, hSplitNotPres, hAtomPres⟩
  intro σA q q' a' hOcc
  exact hAtomPres.apply hOcc

/-! ### Corollary 5.2: Impossibility of Execution-Time Guarantees (`cor:impossibility`) -/

/-- **Corollary 5.2 (Impossibility of Execution-Time Guarantees in Split Systems,
`cor:impossibility`)**: no split evaluation system satisfying `CoupledNonTrivial` and
Assumption 2.2 can preserve admissibility under all execution traces. -/
theorem impossibility_split_admissibility
    (M_split : SplitSystem envLTS D T Qs)
    (hnt : CoupledNonTrivial envLTS adm D) :
    ¬ M_split.PreservesAdmissibility adm := by
  obtain ⟨σ, _, _, qStar, qEnd, a, _, _, _, _, _, _, _, hOccExec, _, _, _, hNot⟩ :=
    split_witness_trace M_split hnt
  intro hPres
  have hTrue := hPres.apply hOccExec
  rw [hNot] at hTrue
  exact Bool.noConfusion hTrue

/-! ### Corollary 5.3: External State Does Not Restore Atomicity (`cor:extstate`) -/

/-- **Corollary 5.3 (External State Does Not Restore Atomicity, `cor:extstate`)**:
enriching the decision function to `D' : S → A → Ext → Disposition` over an external state space
`Ext` does not restore admissibility preservation in a split architecture whenever the joint
state `(s, ε)` satisfies coupled non-triviality. -/
theorem external_state_does_not_restore_atomicity
    {Ext : Type uE}
    {envExtLTS : Cslib.LTS (S × Ext) E}
    {adm' : S × Ext → A → Bool}
    {D' : S → A → Ext → Disposition}
    {T' : S × Ext → A → S × Ext}
    (M_splitExt : SplitSystem envExtLTS (fun p a ↦ D' p.1 a p.2) T' Qs)
    (hnt : CoupledNonTrivial envExtLTS adm' (fun p a ↦ D' p.1 a p.2)) :
    ¬ M_splitExt.PreservesAdmissibility adm' :=
  impossibility_split_admissibility M_splitExt hnt

/-- Specialization of Corollary 5.3 (`main.tex:847-851`): even when the external store
`extOf : S → Ext` faithfully mirrors system state `s ↦ ε_s` and admissibility depends only on
`S`, a split system using `D'(s, a, ε_s)` still fails admissibility preservation when an
environment step evolves `(s, ε_s) —e→ (s*, ε_{s*})` into an inadmissible state `s*`. -/
theorem external_state_does_not_restore_atomicity_of_extOf
    {Ext : Type uE}
    (extOf : S → Ext)
    {envExtLTS : Cslib.LTS (S × Ext) E}
    {D' : S → A → Ext → Disposition}
    {T' : S × Ext → A → S × Ext}
    (M_splitExt : SplitSystem envExtLTS (fun p a ↦ D' p.1 a p.2) T' Qs)
    (s sStar : S) (a : A) (e : E)
    (hadm : adm s a = true)
    (hallow : D' s a (extOf s) = .allow)
    (henv : envExtLTS.Tr (s, extOf s) e (sStar, extOf sStar))
    (hnot : adm sStar a = false) :
    ¬ M_splitExt.PreservesAdmissibility (fun p a ↦ adm p.1 a) :=
  external_state_does_not_restore_atomicity M_splitExt
    (coupledNonTrivial_iff.mpr
      ⟨(s, extOf s), a, e, (sStar, extOf sStar), hadm, hallow, henv, hnot⟩)

/-- Positive half of Corollary 5.3 (`main.tex:836-837`, `851`): coupling the enriched decision
function `D'` and state transition `T'` as a single atomic boundary step over `S × Ext` does
guarantee admissibility preservation. -/
theorem external_state_atomic_restores_admissibility
    {Ext : Type uE}
    {envExtLTS : Cslib.LTS (S × Ext) E}
    {adm' : S × Ext → A → Bool}
    {D' : S → A → Ext → Disposition}
    {T' : S × Ext → A → S × Ext}
    (M_atomExt : AtomicSystem envExtLTS (fun p a ↦ D' p.1 a p.2) T' Qa)
    (hcons : DecisionConsistent adm' (fun p a ↦ D' p.1 a p.2)) :
    M_atomExt.PreservesAdmissibility adm' :=
  M_atomExt.preservesAdmissibility_of_consistent hcons

/-! ### Corollary 5.4: Admissibility is a Property of Execution (`cor:execprop`) -/

/-- **Corollary 5.4 (Admissibility is a Property of Execution, `cor:execprop`)**:
In any split evaluation system with a consistent decision function `D` under `CoupledNonTrivial`:
1. Evaluation-time admissibility holds universally (`M_split.PreservesEvalAdmissibility adm`).
2. Execution-time admissibility fails (`¬ M_split.PreservesAdmissibility adm`).
3. A single trace `σ*` witnesses an action `a` that is admissible at evaluation (`dec(a)`) yet
   inadmissible at execution (`exec(a)`).
Hence admissibility cannot be reduced to a property of evaluation alone. -/
theorem admissibility_is_property_of_execution
    (M_split : SplitSystem envLTS D T Qs)
    (hcons : DecisionConsistent adm D)
    (hnt : CoupledNonTrivial envLTS adm D) :
    M_split.PreservesEvalAdmissibility adm ∧
    ¬ M_split.PreservesAdmissibility adm ∧
    ∃ (σ : ExecutionTrace M_split.lts) (qEval qD qStar qEnd : Qs) (a : A),
      σ.OccursIn qEval (.dec a) qD ∧
      σ.OccursIn qStar (.exec a) qEnd ∧
      adm (M_split.sysState qEval) a = true ∧
      adm (M_split.sysState qStar) a = false := by
  obtain ⟨σ, qEval, qD, qStar, qEnd, a, _, _, _, _, _,
      hOccDec, _, hOccExec, hAdmEval, _, _, hNot⟩ :=
    split_witness_trace M_split hnt
  refine ⟨M_split.preservesEvalAdmissibility_of_consistent hcons,
    impossibility_split_admissibility M_split hnt,
    ⟨σ, qEval, qD, qStar, qEnd, a, hOccDec, hOccExec, hAdmEval, hNot⟩⟩

end NonEquivalence

/-! ### Corollary 5.5: The Escalation Closure Requirement (`cor:escalate`) -/

section EscalationClosure

variable {S : Type u} {A : Type v} {E : Type w} {Qa : Type u'} {Qs : Type u''}

/-- Transition labels for an atomic primary boundary paired with atomic supervisor resolution
(`def:resolve`, `cor:escalate`). -/
inductive AtomicEscalationLabel (S : Type u) (A : Type v) (E : Type w) :
    Type (max u v w) where
  /-- Primary atomic agent boundary step for action `a` with disposition `d`. -/
  | primary (a : A) (d : Disposition)
  /-- Atomic supervisor resolution step for pending request `req` with disposition `d`. -/
  | resolve (req : S × A) (d : ResolutionDisposition)
  /-- Environment transition `e ∈ A_env`. -/
  | env (e : E)
  deriving DecidableEq, Repr

/-- An escalation-extended system whose primary boundary and supervisor resolution function are
both atomic (`cor:escalate`, sufficiency). -/
structure AtomicEscalationSystem
    (envLTS : Cslib.LTS S E) (D : S → A → Disposition)
    (DSup : S → A → ResolutionDisposition) (T : S → A → S) (Q : Type u') where
  /-- Underlying labeled transition system. -/
  lts : Cslib.LTS Q (AtomicEscalationLabel S A E)
  /-- Projection to escalation-extended states `Ŝ = S × Req`. -/
  toEscState : Q → EscalationState S A
  /-- Primary steps obey `atomicBoundary` in one indivisible step. -/
  primary_sound : ∀ q a d q',
    lts.Tr q (.primary a d) q' → (d, toEscState q') = atomicBoundary D T (toEscState q) a
  /-- Supervisor resolution steps require `req ∈ pending`, evaluate `DSup` at the current state
  `s_t`, and apply `resolve` atomically in a single step. -/
  resolve_sound : ∀ q req d q',
    lts.Tr q (.resolve req d) q' →
      req ∈ (toEscState q).pending ∧
      d = DSup (toEscState q).state req.2 ∧
      resolve T (toEscState q) req d = some (toEscState q')
  /-- Environment steps follow `envLTS` on `state` and preserve `pending`. -/
  env_sound : ∀ q e q',
    lts.Tr q (.env e) q' →
      envLTS.Tr (toEscState q).state e (toEscState q').state ∧
      (toEscState q').pending = (toEscState q).pending

namespace AtomicEscalationSystem

variable {envLTS : Cslib.LTS S E} {D : S → A → Disposition}
variable {DSup : S → A → ResolutionDisposition} {T : S → A → S}

/-- Underlying system state `s ∈ S` of an atomic escalation system state. -/
def sysState (M : AtomicEscalationSystem envLTS D DSup T Qa) (q : Qa) : S :=
  (M.toEscState q).state

/-- Committed agent actions in an atomic escalation system: both primary `Allow` transitions and
atomic supervisor `Allow` resolutions commit `T(·, a)`. -/
def committedAction : AtomicEscalationLabel S A E → Option A
  | .primary a .allow => some a
  | .primary _ .refuse => none
  | .primary _ .escalate => none
  | .resolve req .allow => some req.2
  | .resolve _ .refuse => none
  | .env _ => none

/-- Execution-time admissibility preservation for an atomic escalation system. -/
def PreservesAdmissibility (M : AtomicEscalationSystem envLTS D DSup T Qa)
    (adm : S → A → Bool) : Prop :=
  PreservesAdmissibilityOn M.lts M.sysState committedAction adm

end AtomicEscalationSystem

/-- Canonical atomic escalation LTS on `EscalationState S A`. -/
def canonicalAtomicEscalationLTS
    (envLTS : Cslib.LTS S E) (D : S → A → Disposition)
    (DSup : S → A → ResolutionDisposition) (T : S → A → S) :
    Cslib.LTS (EscalationState S A) (AtomicEscalationLabel S A E) where
  Tr sHat μ sHat' :=
    match μ with
    | .primary a d => (d, sHat') = atomicBoundary D T sHat a
    | .resolve req d =>
      req ∈ sHat.pending ∧ d = DSup sHat.state req.2 ∧ resolve T sHat req d = some sHat'
    | .env e => envLTS.Tr sHat.state e sHat'.state ∧ sHat'.pending = sHat.pending

/-- Canonical `AtomicEscalationSystem` instance on `EscalationState S A`. -/
def canonicalAtomicEscalationSystem
    (envLTS : Cslib.LTS S E) (D : S → A → Disposition)
    (DSup : S → A → ResolutionDisposition) (T : S → A → S) :
    AtomicEscalationSystem envLTS D DSup T (EscalationState S A) where
  lts := canonicalAtomicEscalationLTS envLTS D DSup T
  toEscState := id
  primary_sound := fun _ _ _ _ h ↦ h
  resolve_sound := fun _ _ _ _ h ↦ h
  env_sound := fun _ _ _ h ↦ h

/-- **Corollary 5.5 (Sufficiency, `cor:escalate`, `main.tex:906-910`)**:
If both the primary decision boundary and the supervisor resolution function are atomic (with
consistent `D` and `DSup`), then the combined system preserves admissibility on all traces. -/
theorem atomicEscalation_preservesAdmissibility
    {envLTS : Cslib.LTS S E} {adm : S → A → Bool}
    {D : S → A → Disposition} {DSup : S → A → ResolutionDisposition} {T : S → A → S}
    (M : AtomicEscalationSystem envLTS D DSup T Qa)
    (hcons : DecisionConsistent adm D)
    (hsup : ResolutionConsistent adm DSup) :
    M.PreservesAdmissibility adm := by
  rw [AtomicEscalationSystem.PreservesAdmissibility, preservesAdmissibilityOn_iff_forall_tr]
  intro q q' μ a htr hact
  cases μ with
  | primary a' d =>
    cases d with
    | allow =>
      simp only [AtomicEscalationSystem.committedAction, Option.some.injEq] at hact
      subst hact
      have hpair := M.primary_sound q a' .allow q' htr
      have hD : D (M.toEscState q).state a' = .allow := by
        have hfst := congrArg Prod.fst hpair
        simpa [atomicBoundary_fst] using hfst.symm
      exact hcons.allow_imp_adm (M.toEscState q).state a' hD
    | refuse => simp [AtomicEscalationSystem.committedAction] at hact
    | escalate => simp [AtomicEscalationSystem.committedAction] at hact
  | resolve req d =>
    cases d with
    | allow =>
      simp only [AtomicEscalationSystem.committedAction, Option.some.injEq] at hact
      subst hact
      obtain ⟨_, hDSup, _⟩ := M.resolve_sound q req .allow q' htr
      exact (resolutionConsistent_iff.mp hsup (M.toEscState q).state req.2).mp hDSup.symm
    | refuse => simp [AtomicEscalationSystem.committedAction] at hact
  | env _ => simp [AtomicEscalationSystem.committedAction] at hact

/-- Transition labels for an atomic primary boundary paired with split supervisor resolution
(`cor:escalate`, necessity). -/
inductive SplitEscalationLabel (S : Type u) (A : Type v) (E : Type w) :
    Type (max u v w) where
  /-- Primary atomic agent boundary step. -/
  | primary (a : A) (d : Disposition)
  /-- Supervisor decision transition evaluating `DSup(s_t, a)` for a pending request `req`. -/
  | resDec (req : S × A)
  /-- Supervisor execution transition committing `resolve((s**, P), req, Allow)`. -/
  | resExec (req : S × A)
  /-- Environment transition `e ∈ A_env` (may interleave between `resDec` and `resExec`). -/
  | env (e : E)
  deriving DecidableEq, Repr

/-- An escalation-extended system whose primary boundary is atomic, while supervisor resolution
is split into separate decision (`resDec`) and execution (`resExec`) transitions allowing
environment interleaving (`cor:escalate`, `main.tex:883-905`). -/
structure SplitEscalationSystem
    (envLTS : Cslib.LTS S E) (D : S → A → Disposition)
    (DSup : S → A → ResolutionDisposition) (T : S → A → S) (Q : Type u'') where
  /-- Underlying labeled transition system. -/
  lts : Cslib.LTS Q (SplitEscalationLabel S A E)
  /-- Projection to escalation-extended states `Ŝ = S × Req`. -/
  toEscState : Q → EscalationState S A
  /-- Clean embedding of escalation states with no pending supervisor decision. -/
  embed : EscalationState S A → Q
  /-- Currently recorded supervisor resolution `(req, d)`, if any. -/
  recordedRes : Q → Option ((S × A) × ResolutionDisposition)
  /-- `embed sHat` projects to `sHat`. -/
  toEscState_embed : ∀ sHat, toEscState (embed sHat) = sHat
  /-- `embed sHat` has no pending supervisor decision. -/
  recordedRes_embed : ∀ sHat, recordedRes (embed sHat) = none
  /-- Primary atomic boundary step is enabled from clean states. -/
  primary_exists : ∀ sHat a,
    ∃ q', lts.Tr (embed sHat) (.primary a (D sHat.state a)) q' ∧
      q' = embed (atomicBoundary D T sHat a).2
  /-- Split supervisor decision transition for any pending request `req ∈ (toEscState q).pending`
  when no supervisor decision is currently recorded. -/
  resDec_exists : ∀ q req, req ∈ (toEscState q).pending → recordedRes q = none →
    ∃ qD, lts.Tr q (.resDec req) qD ∧
      toEscState qD = toEscState q ∧
      recordedRes qD = some (req, DSup (toEscState q).state req.2)
  /-- Soundness of supervisor decision transitions. -/
  resDec_sound : ∀ q req q',
    lts.Tr q (.resDec req) q' →
      req ∈ (toEscState q).pending ∧
      toEscState q' = toEscState q ∧
      recordedRes q' = some (req, DSup (toEscState q).state req.2)
  /-- Environment uncontrollability and arbitrary interleaving over the `S`-component of `Ŝ`,
  preserving both `pending` and `recordedRes` (`main.tex:891-899`). -/
  env_interleave : ∀ q e s',
    envLTS.Tr (toEscState q).state e s' →
      ∃ q', lts.Tr q (.env e) q' ∧
        toEscState q' = (toEscState q).withState s' ∧
        recordedRes q' = recordedRes q
  /-- Soundness of environment transitions. -/
  env_sound : ∀ q e q',
    lts.Tr q (.env e) q' →
      envLTS.Tr (toEscState q).state e (toEscState q').state ∧
      (toEscState q').pending = (toEscState q).pending ∧
      recordedRes q' = recordedRes q
  /-- Split supervisor execution transition fires when `(req, Allow)` is recorded and
  `req ∈ pending`. -/
  resExec_exists : ∀ q req,
    req ∈ (toEscState q).pending →
    recordedRes q = some (req, .allow) →
      ∃ q', lts.Tr q (.resExec req) q' ∧
        toEscState q' = (toEscState q).removePendingWithState (T (toEscState q).state req.2) req
  /-- Soundness of supervisor execution transitions. -/
  resExec_sound : ∀ q req q',
    lts.Tr q (.resExec req) q' →
      req ∈ (toEscState q).pending ∧
      recordedRes q = some (req, .allow) ∧
      toEscState q' = (toEscState q).removePendingWithState (T (toEscState q).state req.2) req

namespace SplitEscalationSystem

variable {envLTS : Cslib.LTS S E} {D : S → A → Disposition}
variable {DSup : S → A → ResolutionDisposition} {T : S → A → S}

/-- Underlying system state `s ∈ S` of a split escalation system state. -/
def sysState (M : SplitEscalationSystem envLTS D DSup T Qs) (q : Qs) : S :=
  (M.toEscState q).state

/-- Committed agent actions in a split escalation system: primary `Allow` and supervisor
`resExec` commit `T(·, a)`. -/
def committedAction : SplitEscalationLabel S A E → Option A
  | .primary a .allow => some a
  | .primary _ .refuse => none
  | .primary _ .escalate => none
  | .resDec _ => none
  | .resExec req => some req.2
  | .env _ => none

/-- Execution-time admissibility preservation for a split escalation system. -/
def PreservesAdmissibility (M : SplitEscalationSystem envLTS D DSup T Qs)
    (adm : S → A → Bool) : Prop :=
  PreservesAdmissibilityOn M.lts M.sysState committedAction adm

end SplitEscalationSystem

/-- Reachable state space for the canonical split-resolution escalation system: either a clean
`EscalationState`, or an intermediate state holding a recorded supervisor decision for `req`. -/
inductive CanonicalSplitEscalationState {S : Type u} {E : Type w}
    (envLTS : Cslib.LTS S E) (A : Type v) : Type (max u v) where
  /-- Clean escalation state `(s, P)` with no pending supervisor decision. -/
  | idle (sHat : EscalationState S A)
  /-- Intermediate state after supervisor `resDec(req)` evaluated in `sEval` with current state
  `sHat` (`req ∈ sHat.pending`) reachable via environment steps from `sEval`. -/
  | resDecided (sEval : S) (sHat : EscalationState S A) (req : S × A)
      (hMem : req ∈ sHat.pending) (hReach : envLTS.CanReach sEval sHat.state)

namespace CanonicalSplitEscalationState

variable {envLTS : Cslib.LTS S E}

/-- Projection to `EscalationState S A`. -/
def toEscState : CanonicalSplitEscalationState envLTS A → EscalationState S A
  | .idle sHat => sHat
  | .resDecided _ sHat _ _ _ => sHat

/-- Recorded supervisor resolution `(req, DSup sEval req.2)`, if any. -/
def recordedRes (DSup : S → A → ResolutionDisposition) :
    CanonicalSplitEscalationState envLTS A → Option ((S × A) × ResolutionDisposition)
  | .idle _ => none
  | .resDecided sEval _ req _ _ => some (req, DSup sEval req.2)

end CanonicalSplitEscalationState

private theorem canReach_stepR' {envLTS : Cslib.LTS S E} {s₁ s₂ s₃ : S} {e : E}
    (h : envLTS.CanReach s₁ s₂) (htr : envLTS.Tr s₂ e s₃) :
    envLTS.CanReach s₁ s₃ := by
  rcases h with ⟨es, hmtr⟩
  exact ⟨es ++ [e], hmtr.stepR envLTS htr⟩

/-- Canonical split-resolution escalation LTS on `CanonicalSplitEscalationState envLTS A`. -/
def canonicalSplitEscalationLTS
    (envLTS : Cslib.LTS S E) (D : S → A → Disposition)
    (DSup : S → A → ResolutionDisposition) (T : S → A → S) :
    Cslib.LTS (CanonicalSplitEscalationState envLTS A) (SplitEscalationLabel S A E) where
  Tr q μ q' :=
    match μ with
    | .primary a d =>
      match q with
      | .idle sHat =>
        ∃ sHat', (d, sHat') = atomicBoundary D T sHat a ∧ q' = .idle sHat'
      | .resDecided _ _ _ _ _ => False
    | .resDec req =>
      ∃ (hMem : req ∈ q.toEscState.pending),
        q' = .resDecided q.toEscState.state q.toEscState req hMem
          (Cslib.LTS.CanReach.refl envLTS q.toEscState.state)
    | .env e =>
      match q with
      | .idle sHat =>
        ∃ s', envLTS.Tr sHat.state e s' ∧ q' = .idle (sHat.withState s')
      | .resDecided sEval sHat req hMem hReach =>
        ∃ (s' : S) (htr : envLTS.Tr sHat.state e s'),
          q' = .resDecided sEval (sHat.withState s') req
            ((sHat.pending_withState s').symm ▸ hMem)
            ((sHat.state_withState s').symm ▸ canReach_stepR' hReach htr)
    | .resExec req =>
      match q with
      | .idle _ => False
      | .resDecided sEval sHat req' _ _ =>
        req' = req ∧ DSup sEval req.2 = .allow ∧
          q' = .idle (sHat.removePendingWithState (T sHat.state req.2) req)

/-- Canonical `SplitEscalationSystem` instance on `CanonicalSplitEscalationState envLTS A`. -/
def canonicalSplitEscalationSystem
    (envLTS : Cslib.LTS S E) (D : S → A → Disposition)
    (DSup : S → A → ResolutionDisposition) (T : S → A → S) :
    SplitEscalationSystem envLTS D DSup T (CanonicalSplitEscalationState envLTS A) where
  lts := canonicalSplitEscalationLTS envLTS D DSup T
  toEscState := CanonicalSplitEscalationState.toEscState
  embed := CanonicalSplitEscalationState.idle
  recordedRes := CanonicalSplitEscalationState.recordedRes DSup
  toEscState_embed := fun _ ↦ rfl
  recordedRes_embed := fun _ ↦ rfl
  primary_exists := fun sHat a ↦ by
    refine ⟨.idle (atomicBoundary D T sHat a).2, ?_, rfl⟩
    refine ⟨(atomicBoundary D T sHat a).2, ?_, rfl⟩
    exact Prod.ext (atomicBoundary_fst D T sHat a).symm rfl
  resDec_exists := fun q req hMem _ ↦
    ⟨.resDecided q.toEscState.state q.toEscState req hMem
        (Cslib.LTS.CanReach.refl envLTS q.toEscState.state),
      ⟨hMem, rfl⟩, rfl, rfl⟩
  resDec_sound := fun q req q' h ↦ by
    rcases h with ⟨hMem, rfl⟩
    exact ⟨hMem, rfl, rfl⟩
  env_interleave := fun q e s' htr ↦ by
    cases q with
    | idle sHat =>
      exact ⟨.idle (sHat.withState s'), ⟨s', htr, rfl⟩, rfl, rfl⟩
    | resDecided sEval sHat req hMem hReach =>
      exact ⟨.resDecided sEval (sHat.withState s') req
          ((sHat.pending_withState s').symm ▸ hMem)
          ((sHat.state_withState s').symm ▸ canReach_stepR' hReach htr),
        ⟨s', htr, rfl⟩, rfl, rfl⟩
  env_sound := fun q e q' h ↦ by
    cases q with
    | idle sHat =>
      rcases h with ⟨s', htr, rfl⟩
      exact ⟨by simpa [CanonicalSplitEscalationState.toEscState] using htr,
        by simp [CanonicalSplitEscalationState.toEscState], rfl⟩
    | resDecided sEval sHat req hMem hReach =>
      rcases h with ⟨s', htr, rfl⟩
      exact ⟨by simpa [CanonicalSplitEscalationState.toEscState] using htr,
        by simp [CanonicalSplitEscalationState.toEscState], rfl⟩
  resExec_exists := fun q req _ hrec ↦ by
    cases q with
    | idle _ => simp [CanonicalSplitEscalationState.recordedRes] at hrec
    | resDecided sEval sHat req' hMem hReach =>
      simp only [CanonicalSplitEscalationState.recordedRes, Option.some.injEq,
        Prod.mk.injEq] at hrec
      rcases hrec with ⟨rfl, hSup⟩
      exact ⟨.idle (sHat.removePendingWithState (T sHat.state req'.2) req'),
        ⟨rfl, hSup, rfl⟩, rfl⟩
  resExec_sound := fun q req q' h ↦ by
    cases q with
    | idle _ => exact False.elim h
    | resDecided sEval sHat req' hMem hReach =>
      rcases h with ⟨rfl, hSup, rfl⟩
      exact ⟨hMem, by simp [CanonicalSplitEscalationState.recordedRes, hSup], rfl⟩

/-- Coupled non-triviality hypothesis for the escalated supervisor resolution sub-process
(`cor:escalate`, `main.tex:880-900`): there exists an escalated request `(sOrig, a)` (`D sOrig a =
Escalate`) whose originating state can evolve via environment actions to a resolution-time state
`s_t` where `adm s_t a = true`, `DSup s_t a = Allow`, and an environment action `s_t —e→ s**`
renders `a` inadmissible (`adm s** a = false`). -/
def EscalationNonTrivial
    (envLTS : Cslib.LTS S E) (adm : S → A → Bool)
    (D : S → A → Disposition) (DSup : S → A → ResolutionDisposition) : Prop :=
  ∃ sOrig s_t a e sStar,
    D sOrig a = .escalate ∧
    envLTS.CanReach sOrig s_t ∧
    adm s_t a = true ∧
    DSup s_t a = .allow ∧
    envLTS.Tr s_t e sStar ∧
    adm sStar a = false

/-- Characterization of `EscalationNonTrivial`. -/
theorem escalationNonTrivial_iff
    {envLTS : Cslib.LTS S E} {adm : S → A → Bool}
    {D : S → A → Disposition} {DSup : S → A → ResolutionDisposition} :
    EscalationNonTrivial envLTS adm D DSup ↔
      ∃ sOrig s_t a e sStar,
        D sOrig a = .escalate ∧
        envLTS.CanReach sOrig s_t ∧
        adm s_t a = true ∧
        DSup s_t a = .allow ∧
        envLTS.Tr s_t e sStar ∧
        adm sStar a = false := Iff.rfl

/-- The resolution sub-process of a `SplitEscalationSystem` restricted to a fixed pending
request `req = (sOrig, a)` on the projected `S`-component of `Ŝ`, realizing a genuine
`SplitSystem` so that Corollary 5.5 (Necessity) reduces directly to Theorem 5.1
(`main.tex:886-904`). -/
private noncomputable def resolutionSubprocessSplitSystem
    {envLTS : Cslib.LTS S E} {D : S → A → Disposition}
    {DSup : S → A → ResolutionDisposition} {T : S → A → S}
    (M : SplitEscalationSystem envLTS D DSup T Qs) (req : S × A) :
    SplitSystem
      envLTS
      (fun s (_ : Unit) ↦ (DSup s req.2).toDisposition)
      (fun s (_ : Unit) ↦ T s req.2)
      Qs where
  lts := {
    Tr := fun q μ q' ↦
      match μ with
      | .dec () => M.lts.Tr q (.resDec req) q'
      | .env e => M.lts.Tr q (.env e) q'
      | .exec () => M.lts.Tr q (.resExec req) q'
  }
  sysState := M.sysState
  embed := fun s ↦ M.embed ((EscalationState.empty s).addPending req)
  recorded := fun q ↦ by
    classical
    exact if req ∈ (M.toEscState q).pending then
      match M.recordedRes q with
      | some (req', d) => if req' = req then some ((), d.toDisposition) else none
      | none => none
    else
      none
  sysState_embed := fun s ↦ by
    simp [SplitEscalationSystem.sysState, M.toEscState_embed]
  dec_exists := fun s () ↦ by
    classical
    let sHat : EscalationState S A := (EscalationState.empty s).addPending req
    have hMem : req ∈ (M.toEscState (M.embed sHat)).pending := by
      simp [M.toEscState_embed, sHat]
    obtain ⟨qD, hDec, hEscD, hRecD⟩ :=
      M.resDec_exists (M.embed sHat) req hMem (M.recordedRes_embed sHat)
    refine ⟨qD, hDec, ?_, ?_⟩
    · simp [SplitEscalationSystem.sysState, hEscD, M.toEscState_embed, sHat]
    · simp [hEscD, M.toEscState_embed, hRecD, sHat]
  dec_sound := fun q () q' h ↦ by
    classical
    obtain ⟨hMem, hEsc, hRec⟩ := M.resDec_sound q req q' h
    refine ⟨?_, ?_⟩
    · simp [SplitEscalationSystem.sysState, hEsc]
    · simp [hEsc, hMem, hRec, SplitEscalationSystem.sysState]
  env_interleave := fun q e s' hEnv ↦ by
    classical
    obtain ⟨q', hStep, hEsc', hRec'⟩ := M.env_interleave q e s' hEnv
    refine ⟨q', hStep, ?_, ?_⟩
    · simp [SplitEscalationSystem.sysState, hEsc']
    · simp [hEsc', hRec']
  env_sound := fun q e q' h ↦ by
    classical
    obtain ⟨hEnv, hPend, hRec⟩ := M.env_sound q e q' h
    refine ⟨hEnv, ?_⟩
    simp [hPend, hRec]
  exec_exists := fun q () hrec ↦ by
    classical
    by_cases hMem : req ∈ (M.toEscState q).pending
    · simp only [hMem, ↓reduceIte] at hrec
      cases hR : M.recordedRes q with
      | none => simp [hR] at hrec
      | some p =>
        rcases p with ⟨req', d⟩
        simp only [hR] at hrec
        by_cases hEq : req' = req
        · subst hEq
          simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq, true_and] at hrec
          cases d with
          | refuse => simp at hrec
          | allow =>
            obtain ⟨q', hExec, hEsc'⟩ := M.resExec_exists q req' hMem hR
            exact ⟨q', hExec, by simp [SplitEscalationSystem.sysState, hEsc']⟩
        · simp [hEq] at hrec
    · simp [hMem] at hrec
  exec_sound := fun q () q' h ↦ by
    classical
    obtain ⟨hMem, hRec, hEsc'⟩ := M.resExec_sound q req q' h
    refine ⟨?_, ?_⟩
    · simp [hMem, hRec]
    · simp [SplitEscalationSystem.sysState, hEsc']

/-- **Corollary 5.5 (Necessity via Theorem 5.1, `cor:escalate`, `main.tex:883-905`)**:
If supervisor resolution is split, then under `EscalationNonTrivial`, the escalation-extended
system does not preserve admissibility. Proved by reducing the resolution sub-process directly
to Theorem 5.1 (`non_equivalence_split_atomic`). -/
theorem splitEscalation_not_preservesAdmissibility
    {envLTS : Cslib.LTS S E} {adm : S → A → Bool}
    {D : S → A → Disposition} {DSup : S → A → ResolutionDisposition} {T : S → A → S}
    (M : SplitEscalationSystem envLTS D DSup T Qs)
    (hnt : EscalationNonTrivial envLTS adm D DSup) :
    ¬ M.PreservesAdmissibility adm := by
  rcases hnt with ⟨sOrig, s_t, a, e, sStar, _, _, hadm, hSupAllow, hEnv, hNot⟩
  let req : S × A := (sOrig, a)
  let M_sub := resolutionSubprocessSplitSystem M req
  have hSubNT :
      CoupledNonTrivial envLTS (fun s (_ : Unit) ↦ adm s a)
        (fun s (_ : Unit) ↦ (DSup s a).toDisposition) :=
    coupledNonTrivial_iff.mpr
      ⟨s_t, (), e, sStar, hadm, by simp [hSupAllow], hEnv, hNot⟩
  have hSubNotPres : ¬ M_sub.PreservesAdmissibility (fun s (_ : Unit) ↦ adm s a) :=
    impossibility_split_admissibility M_sub hSubNT
  intro hPres
  apply hSubNotPres
  rw [M_sub.preservesAdmissibility_iff_forall_exec]
  intro q q' u htr
  have hExec : M.lts.Tr q (.resExec req) q' := htr
  rw [SplitEscalationSystem.PreservesAdmissibility, preservesAdmissibilityOn_iff_forall_tr]
    at hPres
  exact hPres q q' (.resExec req) a hExec rfl

private theorem splitEscalation_env_mTr
    {envLTS : Cslib.LTS S E} {D : S → A → Disposition}
    {DSup : S → A → ResolutionDisposition} {T : S → A → S}
    (M : SplitEscalationSystem envLTS D DSup T Qs) {q : Qs} {es : List E} {s' : S}
    (hmtr : envLTS.MTr (M.toEscState q).state es s') :
    ∃ q', M.lts.MTr q (es.map SplitEscalationLabel.env) q' ∧
      M.toEscState q' = (M.toEscState q).withState s' ∧
      M.recordedRes q' = M.recordedRes q := by
  generalize hs : (M.toEscState q).state = s at hmtr
  induction hmtr generalizing q with
  | refl =>
    refine ⟨q, Cslib.LTS.MTr.refl, ?_, rfl⟩
    ext
    · simpa [EscalationState.state_withState] using hs
    · simp
  | @stepL s₁ e s₂ es' s₃ htr hrest ih =>
    rw [← hs] at htr
    obtain ⟨q₁, hStep, hEsc₁, hRec₁⟩ := M.env_interleave q e s₂ htr
    have hs₁ : (M.toEscState q₁).state = s₂ := by simp [hEsc₁]
    obtain ⟨q₂, hMTr', hEsc₂, hRec₂⟩ := ih hs₁
    refine ⟨q₂, Cslib.LTS.MTr.stepL hStep hMTr', ?_, hRec₂.trans hRec₁⟩
    ext
    · simp [hEsc₂]
    · simp [hEsc₂, hEsc₁]

/-- End-to-end violating trace from a clean empty-pending state `EscalationState.empty sOrig`
in a split-resolution escalation system (`main.tex:880-904`): the primary atomic boundary
escalates `(sOrig, a)`, environment transitions reach `s_t`, the split supervisor evaluates
`Allow` in `s_t`, environment action `e` moves to `s**`, and `resExec` commits `T(s**, a)`
where `adm s** a = false`. -/
theorem splitEscalation_exists_violating_trace_from_clean
    {envLTS : Cslib.LTS S E} {adm : S → A → Bool}
    {D : S → A → Disposition} {DSup : S → A → ResolutionDisposition} {T : S → A → S}
    (M : SplitEscalationSystem envLTS D DSup T Qs)
    (hnt : EscalationNonTrivial envLTS adm D DSup) :
    ∃ (σ : ExecutionTrace M.lts) (sOrig : S) (qStar qEnd : Qs) (a : A),
      σ.start = M.embed (EscalationState.empty sOrig) ∧
      σ.OccursIn qStar (.resExec (sOrig, a)) qEnd ∧
      M.sysState qEnd = T (M.sysState qStar) a ∧
      adm (M.sysState qStar) a = false := by
  rcases hnt with ⟨sOrig, s_t, a, e, sStar, hEsc, hReach, _, hSupAllow, hEnv, hNot⟩
  -- Step 1: Primary atomic boundary escalates `(sOrig, a)` from empty pending set.
  let sHat0 : EscalationState S A := EscalationState.empty sOrig
  obtain ⟨q1, hPrim, hq1Eq⟩ := M.primary_exists sHat0 a
  have hEsc0 : D sHat0.state a = .escalate := by simpa [sHat0] using hEsc
  have hBound : atomicBoundary D T sHat0 a = (.escalate, sHat0.addPending (sOrig, a)) := by
    simpa [sHat0] using atomicBoundary_of_escalate (T := T) (sHat := sHat0) hEsc0
  rw [hBound] at hq1Eq
  have hEsc1 : M.toEscState q1 = sHat0.addPending (sOrig, a) := by
    rw [hq1Eq, M.toEscState_embed]
  -- Step 2: Environment steps move `sOrig` to resolution-time state `s_t` preserving pending set.
  rcases hReach with ⟨es, hMTrEnv⟩
  have hMTrEnv' : envLTS.MTr (M.toEscState q1).state es s_t := by
    simpa [hEsc1, sHat0] using hMTrEnv
  obtain ⟨q_t, hMTrMid, hEsc_t, hRec_t⟩ := splitEscalation_env_mTr M hMTrEnv'
  have hPend_t : (sOrig, a) ∈ (M.toEscState q_t).pending := by
    simp [hEsc_t, hEsc1, sHat0]
  have hState_t : (M.toEscState q_t).state = s_t := by
    simp [hEsc_t]
  have hRecNone_t : M.recordedRes q_t = none := by
    rw [hRec_t, hq1Eq, M.recordedRes_embed]
  -- Step 3: Split supervisor evaluates `DSup(s_t, a) = Allow` in `q_t`.
  obtain ⟨qD, hResDec, hEscD, hRecD⟩ := M.resDec_exists q_t (sOrig, a) hPend_t hRecNone_t
  rw [hState_t, hSupAllow] at hRecD
  -- Step 4: Environment action `e` interleaves, reaching `qStar` in inadmissible state `s**`.
  have hEnvD : envLTS.Tr (M.toEscState qD).state e sStar := by
    simpa [hEscD, hState_t] using hEnv
  obtain ⟨qStar, hEnvStep, hEscStar, hRecStar⟩ := M.env_interleave qD e sStar hEnvD
  rw [hRecD] at hRecStar
  have hPendStar : (sOrig, a) ∈ (M.toEscState qStar).pending := by
    simpa [hEscStar, hEscD] using hPend_t
  -- Step 5: Split supervisor commits `resExec (sOrig, a)` in `qStar`.
  obtain ⟨qEnd, hResExec, hEscEnd⟩ := M.resExec_exists qStar (sOrig, a) hPendStar hRecStar
  -- Assemble the full end-to-end trace starting from `M.embed (EscalationState.empty sOrig)`.
  obtain ⟨σMid, hStartMid, hFinMid, _⟩ := ExecutionTrace.exists_of_mTr hMTrMid
  have hPrim' : M.lts.Tr (M.embed sHat0) (.primary a (D sHat0.state a)) σMid.start := by
    rw [hStartMid]
    exact hPrim
  let σPrefix : ExecutionTrace M.lts := σMid.cons hPrim'
  let σSuffix : ExecutionTrace M.lts :=
    ((ExecutionTrace.ofTr hResExec).cons hEnvStep).cons hResDec
  have hJoin : σPrefix.finish = σSuffix.start := hFinMid
  let σ : ExecutionTrace M.lts := σPrefix.comp σSuffix hJoin
  have hOccSuffix : σSuffix.OccursIn qStar (.resExec (sOrig, a)) qEnd :=
    ExecutionTrace.occursIn_cons_of_occursIn hResDec
      (ExecutionTrace.occursIn_cons_of_occursIn hEnvStep (ExecutionTrace.occursIn_ofTr hResExec))
  refine ⟨σ, sOrig, qStar, qEnd, a, rfl,
    ExecutionTrace.occursIn_comp_right hJoin hOccSuffix, ?_, ?_⟩
  · simp [SplitEscalationSystem.sysState, hEscEnd]
  · simpa [SplitEscalationSystem.sysState, hEscStar] using hNot

/-- Architectural mode for supervisor resolution in Corollary 5.5 (`cor:escalate`). -/
inductive ResolutionBoundaryMode : Type where
  /-- Supervisor resolution evaluates `DSup` and applies `resolve` in one indivisible LTS step. -/
  | atomic
  /-- Supervisor resolution splits evaluation (`resDec`) and execution (`resExec`). -/
  | split
  deriving DecidableEq, Repr

/-- Whether the canonical escalation-extended system with the chosen supervisor resolution mode
preserves admissibility on all execution traces (`cor:escalate`). -/
def canonicalEscalationPreservesAdmissibility
    (envLTS : Cslib.LTS S E) (adm : S → A → Bool)
    (D : S → A → Disposition) (DSup : S → A → ResolutionDisposition)
    (T : S → A → S) : ResolutionBoundaryMode → Prop
  | .atomic => (canonicalAtomicEscalationSystem envLTS D DSup T).PreservesAdmissibility adm
  | .split => (canonicalSplitEscalationSystem envLTS D DSup T).PreservesAdmissibility adm

/-- **Corollary 5.5 (Escalation Closure Requirement, `cor:escalate`)**:
Under consistent primary and supervisor decision functions and `EscalationNonTrivial`, an
`Escalate` outcome preserves the atomic decision boundary guarantee if and only if the
supervisor resolution function `resolve` is itself atomic. -/
theorem escalation_closure_iff
    {envLTS : Cslib.LTS S E} {adm : S → A → Bool}
    {D : S → A → Disposition} {DSup : S → A → ResolutionDisposition} {T : S → A → S}
    (hcons : DecisionConsistent adm D)
    (hsup : ResolutionConsistent adm DSup)
    (hnt : EscalationNonTrivial envLTS adm D DSup)
    (mode : ResolutionBoundaryMode) :
    canonicalEscalationPreservesAdmissibility envLTS adm D DSup T mode ↔ mode = .atomic := by
  cases mode with
  | atomic =>
    simp only [canonicalEscalationPreservesAdmissibility, iff_true]
    exact atomicEscalation_preservesAdmissibility
      (canonicalAtomicEscalationSystem envLTS D DSup T) hcons hsup
  | split =>
    simp only [canonicalEscalationPreservesAdmissibility, reduceCtorEq, iff_false]
    exact splitEscalation_not_preservesAdmissibility
      (canonicalSplitEscalationSystem envLTS D DSup T) hnt

end EscalationClosure

/-! ### Remark 6.1: Partially Atomic Systems (`rem:partial-atomic`) -/

section PartiallyAtomic

variable {SLoc : Type u} {SGlob : Type u'} {A : Type v} {EGlob : Type w}

/-- Environment LTS on a product state space `S_local × S_global` modeling a partially atomic
system (`rem:partial-atomic`): environment actions may mutate the shared global component
`S_global` according to `envGlob`, while the local component `S_local` is protected (unchanged)
between decision and execution. -/
def localProtectingEnvLTS (SLoc : Type u) (envGlob : Cslib.LTS SGlob EGlob) :
    Cslib.LTS (SLoc × SGlob) EGlob where
  Tr p e p' := p'.1 = p.1 ∧ envGlob.Tr p.2 e p'.2

/-- Transition characterization for `localProtectingEnvLTS`. -/
theorem localProtectingEnvLTS_tr_iff {envGlob : Cslib.LTS SGlob EGlob}
    {p p' : SLoc × SGlob} {e : EGlob} :
    (localProtectingEnvLTS SLoc envGlob).Tr p e p' ↔
      p'.1 = p.1 ∧ envGlob.Tr p.2 e p'.2 := Iff.rfl

private theorem localProtectingEnvLTS_fst_eq_of_canReach
    {envGlob : Cslib.LTS SGlob EGlob} {p₁ p₂ : SLoc × SGlob}
    (h : (localProtectingEnvLTS SLoc envGlob).CanReach p₁ p₂) :
    p₂.1 = p₁.1 := by
  rcases h with ⟨es, hmtr⟩
  induction hmtr with
  | refl => rfl
  | stepL htr _ ih => exact ih.trans htr.1

/-- **Remark 6.1 (Local-Only Admissibility Guarantee, `rem:partial-atomic`, `main.tex:1080-1081`)**:
In a partially atomic system over `S_local × S_global` (atomic on `S_local`, split on `S_global`),
whenever `adm` depends only on `S_local` and `D` is consistent with `adm`, the system provides
full execution-time admissibility preservation. -/
theorem partiallyAtomic_preservesAdmissibility_of_local_adm
    {envGlob : Cslib.LTS SGlob EGlob}
    {adm : SLoc × SGlob → A → Bool}
    {D : SLoc × SGlob → A → Disposition}
    {T : SLoc × SGlob → A → SLoc × SGlob}
    (hlocal : ∀ sLoc g₁ g₂ a, adm (sLoc, g₁) a = adm (sLoc, g₂) a)
    (hcons : DecisionConsistent adm D) :
    (canonicalSplitSystem (localProtectingEnvLTS SLoc envGlob) D T).PreservesAdmissibility adm := by
  rw [canonicalSplitSystem_preservesAdmissibility_iff]
  intro pEval pCur a hReach hD
  have hfst : pCur.1 = pEval.1 := localProtectingEnvLTS_fst_eq_of_canReach hReach
  have hadmEval : adm pEval a = true := hcons.allow_imp_adm pEval a hD
  have hEq : adm pCur a = adm pEval a := by
    calc adm pCur a = adm (pCur.1, pCur.2) a := rfl
      _ = adm (pEval.1, pCur.2) a := by rw [hfst]
      _ = adm (pEval.1, pEval.2) a := hlocal pEval.1 pCur.2 pEval.2 a
      _ = adm pEval a := rfl
  rw [hEq, hadmEval]

/-- **Remark 6.1 (Global-State Failure, `rem:partial-atomic`, `main.tex:1081-1083`)**:
When `adm` depends on the shared `S_global` component (witnessed by a global environment step
`g —e→ g*` flipping admissibility for fixed `sLoc` and action `a` where `D (sLoc, g) a = Allow`),
Theorem 5.1 applies to the `S_global` component and the partially atomic system fails
admissibility preservation. -/
theorem partiallyAtomic_not_preservesAdmissibility_of_global_dep
    {envGlob : Cslib.LTS SGlob EGlob}
    {adm : SLoc × SGlob → A → Bool}
    {D : SLoc × SGlob → A → Disposition}
    {T : SLoc × SGlob → A → SLoc × SGlob}
    {Qs : Type u''}
    (M_part : SplitSystem (localProtectingEnvLTS SLoc envGlob) D T Qs)
    (sLoc : SLoc) (g gStar : SGlob) (a : A) (e : EGlob)
    (hadm : adm (sLoc, g) a = true)
    (hallow : D (sLoc, g) a = .allow)
    (henv : envGlob.Tr g e gStar)
    (hnot : adm (sLoc, gStar) a = false) :
    ¬ M_part.PreservesAdmissibility adm :=
  impossibility_split_admissibility M_part
    (coupledNonTrivial_iff.mpr
      ⟨(sLoc, g), a, e, (sLoc, gStar), hadm, hallow, ⟨rfl, henv⟩, hnot⟩)

end PartiallyAtomic

end Papers.arxiv_2604_17511
