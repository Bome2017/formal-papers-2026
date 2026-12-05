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

public import Papers.arxiv_2604_17511.MainResults

/-!
# Concrete Examples, Joint Non-Vacuity Witnesses & Source-Note Counterexamples
(`arXiv:2604.17511`, Examples 2.7 & 4.1, §5 & §6)

This module formalizes:
1. **Running Example & Admissibility Violation** (Examples 2.7 and 4.1, `ex:running`,
   `ex:violation`): shared-resource file writes subject to locks and quota bounds, exhibiting
   both the concrete three-step violating trace in the split system and refusal in the atomic
   system.
2. **Concrete Joint Non-Vacuity Witnesses** for Theorem 5.1, Corollaries 5.3–5.6 (including
   external-state OPA+Redis enrichment and escalation closure on file writes), and Remark 6.1
   (partially atomic Kubernetes-style local/global state).
3. **Counterexamples to Decoupled Assumption 2.5 (`asm:nontrivial`)**: two concrete split
   systems satisfying the literal decoupled statement of Assumption 2.5 (`main.tex:304-314`),
   Assumption 2.6, and `DecisionConsistent adm D` that nevertheless preserve admissibility on
   every execution trace — demonstrating why coupling the existential witness (`CoupledNonTrivial`,
   matching the proof at `main.tex:725-728`) is necessary for Theorem 5.1.

## Main definitions

- `FileState`, `FileAction`, `FileEnvAction`, `fileAdm`, `fileD`, `fileT`, `fileEnvLTS`:
  the shared-resource file-locking system of Example 2.7 (`ex:running`).
- `fileEscD`, `fileSupD`: escalation-enabled policy and supervisor for the running example.

## Main results

- `file_coupledNonTrivial`, `file_split_violation_trace`, `file_atomic_refuses_locked`,
  `file_non_equivalence_witness`: Examples 2.7 and 4.1 (`ex:running`, `ex:violation`) and
  concrete non-degenerate instantiation of Theorem 5.1.
- `file_escalation_closure_witness`: concrete non-degenerate instantiation of Corollary 5.6
  (`cor:escalate`).
- `file_external_state_witness`: concrete instantiation of Corollary 5.4 (`cor:extstate`).
- `kubernetes_partially_atomic_witness`: concrete instantiation of Remark 6.1
  (`rem:partial-atomic`).
- `literal_nontrivial_counterexample_two_actions` and
  `literal_nontrivial_counterexample_single_action`: counterexamples to the literal decoupled
  form of Assumption 2.5 (`main.tex:304-314`).
-/

public section

namespace Papers.arxiv_2604_17511

universe u

/-! ### Examples 2.7 & 4.1: Shared-Resource File System (`ex:running`, `ex:violation`) -/

section RunningExample

/-- System state for the shared-resource file-operations running example (`ex:running`):
the set of currently locked files and current quota usage. -/
@[ext]
structure FileState (File : Type u) : Type u where
  /-- Set of currently locked files `locked(s) ⊆ F`. -/
  locked : Set File
  /-- Current quota usage `quota(s) ∈ ℕ`. -/
  quota : ℕ

/-- Agent actions in Example 2.7: writing to a file `write(f)`. -/
inductive FileAction (File : Type u) : Type u where
  /-- Write operation targeting file `f`. -/
  | write (f : File)
  deriving DecidableEq, Repr

/-- Environment actions in Example 2.7: external process acquiring a lock `lock(f)`. -/
inductive FileEnvAction (File : Type u) : Type u where
  /-- External lock acquisition on file `f`. -/
  | lock (f : File)
  deriving DecidableEq, Repr

/-- Admissibility predicate of Example 2.7 (`main.tex:360-361`): `write(f)` is admissible iff
`f ∉ locked(s)` and `quota(s) < quotaMax`. -/
noncomputable def fileAdm {File : Type u} (quotaMax : ℕ)
    (s : FileState File) (a : FileAction File) : Bool := by
  classical
  exact match a with
  | .write f => decide (f ∉ s.locked ∧ s.quota < quotaMax)

/-- Decision function of Example 2.7 consistent with `fileAdm` (returning `Allow` on admissible
writes and `Refuse` otherwise). -/
noncomputable def fileD {File : Type u} (quotaMax : ℕ)
    (s : FileState File) (a : FileAction File) : Disposition :=
  if fileAdm quotaMax s a then .allow else .refuse

/-- Transition function of Example 2.7: executing `write(f)` increments quota usage by 1. -/
def fileT {File : Type u} (s : FileState File) (_ : FileAction File) : FileState File :=
  { s with quota := s.quota + 1 }

/-- Environment LTS of Example 2.7 (`main.tex:361-363`): `lock(f)` inserts `f` into `locked(s)`
without modifying `quota(s)`. -/
def fileEnvLTS (File : Type u) : Cslib.LTS (FileState File) (FileEnvAction File) where
  Tr s e s' :=
    match e with
    | .lock f => s' = { s with locked := insert f s.locked }

/-- `fileAdm` returns `true` iff `f ∉ s.locked ∧ s.quota < quotaMax`. -/
theorem fileAdm_eq_true_iff {File : Type u} (quotaMax : ℕ) (s : FileState File) (f : File) :
    fileAdm quotaMax s (.write f) = true ↔ f ∉ s.locked ∧ s.quota < quotaMax := by
  unfold fileAdm
  simp

/-- `fileAdm` returns `false` iff `f ∈ s.locked ∨ quotaMax ≤ s.quota`. -/
theorem fileAdm_eq_false_iff {File : Type u} (quotaMax : ℕ) (s : FileState File) (f : File) :
    fileAdm quotaMax s (.write f) = false ↔ f ∈ s.locked ∨ quotaMax ≤ s.quota := by
  unfold fileAdm
  by_cases h : f ∈ s.locked <;> simp [h]

/-- `fileD` is consistent with `fileAdm` (`def:decfun`). -/
theorem fileD_consistent {File : Type u} (quotaMax : ℕ) :
    DecisionConsistent (fileAdm (File := File) quotaMax) (fileD quotaMax) := by
  refine DecisionConsistent.of_allow_refuse ?_ ?_
  · intro s a hD
    unfold fileD at hD
    cases hAdm : fileAdm quotaMax s a
    · simp [hAdm] at hD
    · rfl
  · intro s a hD
    unfold fileD at hD
    cases hAdm : fileAdm quotaMax s a
    · rfl
    · simp [hAdm] at hD

/-- Example 2.7 (`ex:running`): for any file `f` and positive quota cap `0 < quotaMax`, the
shared-resource file system satisfies `CoupledNonTrivial` (and hence Assumption 2.5). -/
theorem file_coupledNonTrivial {File : Type u} (f : File) {quotaMax : ℕ} (hq : 0 < quotaMax) :
    CoupledNonTrivial (fileEnvLTS File) (fileAdm quotaMax) (fileD quotaMax) := by
  rw [coupledNonTrivial_iff]
  let s : FileState File := ⟨∅, 0⟩
  let sStar : FileState File := ⟨{f}, 0⟩
  have hadm : fileAdm quotaMax s (.write f) = true := by
    rw [fileAdm_eq_true_iff]
    exact ⟨Set.notMem_empty f, hq⟩
  have hallow : fileD quotaMax s (.write f) = .allow := by
    unfold fileD
    simp [hadm]
  have hEnv : (fileEnvLTS File).Tr s (.lock f) sStar := by
    change sStar = { s with locked := insert f s.locked }
    ext <;> simp [s, sStar]
  have hnot : fileAdm quotaMax sStar (.write f) = false := by
    rw [fileAdm_eq_false_iff]
    exact Or.inl (Set.mem_singleton f)
  exact ⟨s, .write f, .lock f, sStar, hadm, hallow, hEnv, hnot⟩

/-- Example 4.1 (`ex:violation`, `main.tex:649-666`): explicit three-step admissibility-violating
trace in the canonical split system for the running example. -/
theorem file_split_violation_trace {File : Type u} (f : File) {quotaMax : ℕ} (hq : 0 < quotaMax) :
    ∃ (σ : ExecutionTrace
        (canonicalSplitSystem (fileEnvLTS File) (fileD quotaMax) (fileT (File := File))).lts)
      (qEval qD qStar qEnd : CanonicalSplitState (fileEnvLTS File) (FileAction File)),
      σ.labels = [.dec (.write f), .env (.lock f), .exec (.write f)] ∧
      σ.OccursIn qEval (.dec (.write f)) qD ∧
      σ.OccursIn qD (.env (.lock f)) qStar ∧
      σ.OccursIn qStar (.exec (.write f)) qEnd ∧
      fileAdm quotaMax
        ((canonicalSplitSystem (fileEnvLTS File) (fileD quotaMax) fileT).sysState qEval)
        (.write f) = true ∧
      fileAdm quotaMax
        ((canonicalSplitSystem (fileEnvLTS File) (fileD quotaMax) fileT).sysState qStar)
        (.write f) = false ∧
      ¬ (canonicalSplitSystem (fileEnvLTS File) (fileD quotaMax) fileT).PreservesAdmissibility
          (fileAdm quotaMax) := by
  let M_split := canonicalSplitSystem (fileEnvLTS File) (fileD quotaMax) (fileT (File := File))
  let s : FileState File := ⟨∅, 0⟩
  let sStar : FileState File := ⟨{f}, 0⟩
  have hadm : fileAdm quotaMax s (.write f) = true :=
    (fileAdm_eq_true_iff quotaMax s f).mpr ⟨Set.notMem_empty f, hq⟩
  have hallow : fileD quotaMax s (.write f) = .allow := by
    unfold fileD; simp [hadm]
  have hEnv : (fileEnvLTS File).Tr s (.lock f) sStar := by
    change sStar = { s with locked := insert f s.locked }
    ext <;> simp [s, sStar]
  have hnot : fileAdm quotaMax sStar (.write f) = false :=
    (fileAdm_eq_false_iff quotaMax sStar f).mpr (Or.inl (Set.mem_singleton f))
  obtain ⟨qD, hDec, hsD, hRecD⟩ := M_split.dec_exists s (.write f)
  rw [hallow] at hRecD
  obtain ⟨qStar, hEnvStep, hsStar, hRecStar⟩ :=
    M_split.env_interleave qD (.lock f) sStar (hsD.symm ▸ hEnv)
  rw [hRecD] at hRecStar
  obtain ⟨qEnd, hExecStep, _⟩ := M_split.exec_exists qStar (.write f) hRecStar
  let σ : ExecutionTrace M_split.lts :=
    ((ExecutionTrace.ofTr hExecStep).cons hEnvStep).cons hDec
  have hOccDec : σ.OccursIn (M_split.embed s) (.dec (.write f)) qD :=
    ExecutionTrace.occursIn_cons_head hDec
  have hOccEnv : σ.OccursIn qD (.env (.lock f)) qStar :=
    ExecutionTrace.occursIn_cons_of_occursIn hDec (ExecutionTrace.occursIn_cons_head hEnvStep)
  have hOccExec : σ.OccursIn qStar (.exec (.write f)) qEnd :=
    ExecutionTrace.occursIn_cons_of_occursIn hDec
      (ExecutionTrace.occursIn_cons_of_occursIn hEnvStep (ExecutionTrace.occursIn_ofTr hExecStep))
  refine ⟨σ, M_split.embed s, qD, qStar, qEnd, rfl, hOccDec, hOccEnv, hOccExec, ?_, ?_, ?_⟩
  · simpa [M_split, M_split.sysState_embed s] using hadm
  · simpa [M_split, hsStar] using hnot
  · exact impossibility_split_admissibility M_split (file_coupledNonTrivial f hq)

/-- Example 4.1 (`ex:violation`, `main.tex:667-669`): in the locked state `s*`, the atomic
decision boundary evaluates `F(s*, write(f)) = (Refuse, s*)`, preventing the inadmissible
execution. -/
theorem file_atomic_refuses_locked {File : Type u} (quotaMax : ℕ)
    (sHat : EscalationState (FileState File) (FileAction File)) (f : File)
    (hlocked : f ∈ sHat.state.locked) :
    atomicBoundary (fileD quotaMax) (fileT (File := File)) sHat (.write f) = (.refuse, sHat) := by
  have hnot : fileAdm quotaMax sHat.state (.write f) = false :=
    (fileAdm_eq_false_iff quotaMax sHat.state f).mpr (Or.inl hlocked)
  have href : fileD quotaMax sHat.state (.write f) = .refuse := by
    unfold fileD
    simp [hnot]
  exact atomicBoundary_of_refuse href

/-- Concrete non-degenerate joint non-vacuity witness for Theorem 5.1 (`thm:main`) and
Corollaries 5.3 and 5.5 on `File = Fin 2` with `quotaMax = 10`. -/
theorem file_non_equivalence_witness :
    DecisionConsistent (fileAdm (File := Fin 2) 10) (fileD 10) ∧
    CoupledNonTrivial (fileEnvLTS (Fin 2)) (fileAdm 10) (fileD 10) ∧
    (canonicalSplitSystem (fileEnvLTS (Fin 2)) (fileD 10) fileT).PreservesEvalAdmissibility
      (fileAdm 10) ∧
    ¬ (canonicalSplitSystem (fileEnvLTS (Fin 2)) (fileD 10) fileT).PreservesAdmissibility
      (fileAdm 10) ∧
    (canonicalAtomicSystem (fileEnvLTS (Fin 2)) (fileD 10) fileT).PreservesAdmissibility
      (fileAdm 10) := by
  have hcons : DecisionConsistent (fileAdm (File := Fin 2) 10) (fileD 10) := fileD_consistent 10
  have hnt : CoupledNonTrivial (fileEnvLTS (Fin 2)) (fileAdm 10) (fileD 10) :=
    file_coupledNonTrivial (0 : Fin 2) (by omega)
  have hMain := non_equivalence_split_atomic
    (canonicalSplitSystem (fileEnvLTS (Fin 2)) (fileD 10) fileT)
    (canonicalAtomicSystem (fileEnvLTS (Fin 2)) (fileD 10) fileT) hcons hnt
  have hCor4 := admissibility_is_property_of_execution
    (canonicalSplitSystem (fileEnvLTS (Fin 2)) (fileD 10) fileT) hcons hnt
  exact ⟨hcons, hnt, hCor4.1, hMain.2.2.1, hMain.2.2.2⟩

/-! ### Concrete Joint Witness for Corollary 5.6 (Escalation Closure) -/

/-- Escalation-enabled primary policy on `FileState`: allows writes strictly below `quotaMax - 1`,
escalates writes at the final quota slot `quota = quotaMax - 1` when unlocked, and refuses
inadmissible writes. -/
noncomputable def fileEscD {File : Type u} (quotaMax : ℕ)
    (s : FileState File) (a : FileAction File) : Disposition :=
  if fileAdm quotaMax s a then
    if s.quota + 1 = quotaMax then .escalate else .allow
  else
    .refuse

/-- Binary supervisor resolution policy for `FileState`: allows iff `fileAdm quotaMax s a`. -/
noncomputable def fileSupD {File : Type u} (quotaMax : ℕ)
    (s : FileState File) (a : FileAction File) : ResolutionDisposition :=
  if fileAdm quotaMax s a then .allow else .refuse

/-- Concrete non-degenerate joint witness for Corollary 5.6 (`cor:escalate`) on `File = Fin 2`
with `quotaMax = 2`: atomic resolution preserves admissibility whereas split resolution fails. -/
theorem file_escalation_closure_witness :
    DecisionConsistent (fileAdm (File := Fin 2) 2) (fileEscD 2) ∧
    ResolutionConsistent (fileAdm (File := Fin 2) 2) (fileSupD 2) ∧
    EscalationNonTrivial (fileEnvLTS (Fin 2)) (fileAdm 2) (fileEscD 2) (fileSupD 2) ∧
    canonicalEscalationPreservesAdmissibility
      (fileEnvLTS (Fin 2)) (fileAdm 2) (fileEscD 2) (fileSupD 2) fileT .atomic ∧
    ¬ canonicalEscalationPreservesAdmissibility
        (fileEnvLTS (Fin 2)) (fileAdm 2) (fileEscD 2) (fileSupD 2) fileT .split := by
  have hcons : DecisionConsistent (fileAdm (File := Fin 2) 2) (fileEscD 2) := by
    refine DecisionConsistent.of_allow_refuse ?_ ?_
    · intro s a hD
      unfold fileEscD at hD
      cases hAdm : fileAdm 2 s a
      · simp [hAdm] at hD
      · rfl
    · intro s a hD
      unfold fileEscD at hD
      cases hAdm : fileAdm 2 s a
      · rfl
      · simp only [hAdm, ↓reduceIte] at hD
        split_ifs at hD
  have hsup : ResolutionConsistent (fileAdm (File := Fin 2) 2) (fileSupD 2) := by
    rw [resolutionConsistent_iff]
    intro s a
    unfold fileSupD
    cases fileAdm 2 s a <;> simp
  have hnt : EscalationNonTrivial (fileEnvLTS (Fin 2)) (fileAdm 2) (fileEscD 2) (fileSupD 2) := by
    rw [escalationNonTrivial_iff]
    let sOrig : FileState (Fin 2) := ⟨∅, 1⟩
    let sStar : FileState (Fin 2) := ⟨{(0 : Fin 2)}, 1⟩
    have hadm : fileAdm 2 sOrig (.write 0) = true :=
      (fileAdm_eq_true_iff 2 sOrig 0).mpr ⟨Set.notMem_empty 0, by simp [sOrig]⟩
    have hEsc : fileEscD 2 sOrig (.write 0) = .escalate := by
      unfold fileEscD
      simp [hadm, sOrig]
    have hSupAllow : fileSupD 2 sOrig (.write 0) = .allow := by
      unfold fileSupD
      simp [hadm]
    have hEnv : (fileEnvLTS (Fin 2)).Tr sOrig (.lock 0) sStar := by
      change sStar = { sOrig with locked := insert (0 : Fin 2) sOrig.locked }
      ext <;> simp [sOrig, sStar]
    have hNot : fileAdm 2 sStar (.write 0) = false :=
      (fileAdm_eq_false_iff 2 sStar 0).mpr (Or.inl (Set.mem_singleton (0 : Fin 2)))
    exact ⟨sOrig, sOrig, .write 0, .lock 0, sStar,
      hEsc, Cslib.LTS.CanReach.refl (fileEnvLTS (Fin 2)) sOrig, hadm, hSupAllow, hEnv, hNot⟩
  have hIff := escalation_closure_iff (T := fileT) hcons hsup hnt
  exact ⟨hcons, hsup, hnt, (hIff .atomic).mpr rfl, fun h ↦ by simp [hIff .split] at h⟩

/-! ### Concrete Joint Witness for Corollary 5.4 (External State: OPA + Redis) -/

/-- Joint environment LTS for the OPA+Redis external-lock-cache witness of Corollary 5.4. -/
def fileExtEnvLTS :
    Cslib.LTS (FileState (Fin 2) × Set (Fin 2)) (FileEnvAction (Fin 2)) where
  Tr p e p' := (fileEnvLTS (Fin 2)).Tr p.1 e p'.1 ∧ p'.2 = p'.1.locked

/-- Enriched decision function reading the external lock cache `ext : Set (Fin 2)`. -/
noncomputable def fileExtD (s : FileState (Fin 2)) (a : FileAction (Fin 2))
    (ext : Set (Fin 2)) : Disposition := by
  classical
  exact match a with
  | .write f => if f ∉ ext ∧ s.quota < 10 then .allow else .refuse

/-- Admissibility predicate over the joint `(FileState, external lock cache)` state. -/
noncomputable def fileExtAdm (p : FileState (Fin 2) × Set (Fin 2))
    (a : FileAction (Fin 2)) : Bool := by
  classical
  exact match a with
  | .write f => decide (f ∉ p.2 ∧ p.1.quota < 10)

/-- Transition function on the joint `(FileState, external lock cache)` state. -/
def fileExtT (p : FileState (Fin 2) × Set (Fin 2))
    (a : FileAction (Fin 2)) : FileState (Fin 2) × Set (Fin 2) :=
  (fileT p.1 a, p.2)

/-- Concrete non-degenerate joint witness for Corollary 5.4 (`cor:extstate`): augmenting the
file-system decision function with an external lock cache `Ext = Set (Fin 2)` mirroring
`s.locked` still fails admissibility in a split architecture, whereas atomic coupling restores
admissibility preservation. -/
theorem file_external_state_witness :
    ¬ (canonicalSplitSystem fileExtEnvLTS (fun p a ↦ fileExtD p.1 a p.2)
          fileExtT).PreservesAdmissibility (fun p a ↦ fileAdm 10 p.1 a) ∧
      (canonicalAtomicSystem fileExtEnvLTS (fun p a ↦ fileExtD p.1 a p.2)
          fileExtT).PreservesAdmissibility fileExtAdm := by
  constructor
  · let s : FileState (Fin 2) := ⟨∅, 0⟩
    let sStar : FileState (Fin 2) := ⟨{(0 : Fin 2)}, 0⟩
    have hadm : fileAdm 10 s (.write 0) = true :=
      (fileAdm_eq_true_iff 10 s 0).mpr ⟨Set.notMem_empty 0, by simp [s]⟩
    have hallow : fileExtD s (.write 0) s.locked = .allow := by
      unfold fileExtD
      simp [s]
    have henv : fileExtEnvLTS.Tr (s, s.locked) (.lock 0) (sStar, sStar.locked) := by
      refine ⟨?_, rfl⟩
      change sStar = { s with locked := insert (0 : Fin 2) s.locked }
      ext <;> simp [s, sStar]
    have hnot : fileAdm 10 sStar (.write 0) = false :=
      (fileAdm_eq_false_iff 10 sStar 0).mpr (Or.inl (Set.mem_singleton (0 : Fin 2)))
    exact external_state_does_not_restore_atomicity_of_extOf FileState.locked
      (canonicalSplitSystem fileExtEnvLTS (fun p a ↦ fileExtD p.1 a p.2) fileExtT)
      s sStar (.write 0) (.lock 0) hadm hallow henv hnot
  · refine external_state_atomic_restores_admissibility
      (canonicalAtomicSystem fileExtEnvLTS (fun p a ↦ fileExtD p.1 a p.2) fileExtT) ?_
    refine DecisionConsistent.of_allow_refuse ?_ ?_
    · intro p a hD
      cases a with
      | write f =>
        unfold fileExtD at hD
        unfold fileExtAdm
        dsimp only at hD ⊢
        split_ifs at hD with hcond
        simp [hcond]
    · intro p a hD
      cases a with
      | write f =>
        unfold fileExtD at hD
        unfold fileExtAdm
        dsimp only at hD ⊢
        split_ifs at hD with hcond
        simp [hcond]

/-! ### Concrete Joint Witness for Remark 6.1 (Partially Atomic System) -/

/-- Global quota environment LTS for the Kubernetes partially atomic witness (Remark 6.1). -/
def k8sQuotaEnvLTS : Cslib.LTS ℕ Unit where
  Tr q _ q' := q' = q + 1

/-- Local-only admissibility predicate on `(localValid, quota)` for Remark 6.1. -/
def k8sAdmLocal (p : Bool × ℕ) (_ : Unit) : Bool := p.1

/-- Local-only decision function on `(localValid, quota)` for Remark 6.1. -/
def k8sDLocal (p : Bool × ℕ) (_ : Unit) : Disposition := if p.1 then .allow else .refuse

/-- Global-quota-dependent admissibility predicate on `(localValid, quota)` for Remark 6.1. -/
def k8sAdmGlobal (p : Bool × ℕ) (_ : Unit) : Bool := p.1 && decide (p.2 < 5)

/-- Global-quota-dependent decision function on `(localValid, quota)` for Remark 6.1. -/
def k8sDGlobal (p : Bool × ℕ) (a : Unit) : Disposition :=
  if k8sAdmGlobal p a then .allow else .refuse

/-- Transition function incrementing the shared quota counter in Remark 6.1. -/
def k8sT (p : Bool × ℕ) (_ : Unit) : Bool × ℕ := (p.1, p.2 + 1)

/-- Concrete witness for Remark 6.1 (`rem:partial-atomic`, Kubernetes-style local schema vs.
shared cluster `ResourceQuota`): local-only admissibility is preserved, while quota-dependent
admissibility is violated. -/
theorem kubernetes_partially_atomic_witness :
    (canonicalSplitSystem (localProtectingEnvLTS Bool k8sQuotaEnvLTS) k8sDLocal
      k8sT).PreservesAdmissibility k8sAdmLocal ∧
    ¬ (canonicalSplitSystem (localProtectingEnvLTS Bool k8sQuotaEnvLTS) k8sDGlobal
      k8sT).PreservesAdmissibility k8sAdmGlobal := by
  constructor
  · refine partiallyAtomic_preservesAdmissibility_of_local_adm (fun _ _ _ _ ↦ rfl) ?_
    refine DecisionConsistent.of_allow_refuse ?_ ?_
    · intro p _ hD
      cases hb : p.1 <;> simp [k8sDLocal, k8sAdmLocal, hb] at hD ⊢
    · intro p _ hD
      cases hb : p.1 <;> simp [k8sDLocal, k8sAdmLocal, hb] at hD ⊢
  · exact partiallyAtomic_not_preservesAdmissibility_of_global_dep
      (canonicalSplitSystem (localProtectingEnvLTS Bool k8sQuotaEnvLTS) k8sDGlobal k8sT)
      true 4 5 () () rfl rfl rfl rfl

end RunningExample

/-! ### Case-1 Counterexamples to Decoupled Assumption 2.5 (`asm:nontrivial`) -/

section LiteralAssumptionCounterexamples

/-- Total state-flipping environment LTS `s —()→ !s` on `Bool` for Counterexample 1. -/
def flipEnvLTS : Cslib.LTS Bool Unit where
  Tr s _ s' := s' = !s

/-- Action-only admissibility predicate on `Bool × Bool` (`true` always admissible, `false`
never admissible) for Counterexample 1. -/
def twoActionAdm (_ : Bool) (a : Bool) : Bool := a

/-- Consistent decision function matching `twoActionAdm` for Counterexample 1. -/
def twoActionD (_ : Bool) (a : Bool) : Disposition := if a then .allow else .refuse

/-- Identity transition function for Counterexample 1. -/
def twoActionT (s : Bool) (_ : Bool) : Bool := s

/-- **Counterexample 1 to literal decoupled Assumption 2.5 (`main.tex:304-314`)**:
With `S = Bool`, two actions `A = Bool` (`true` always admissible, `false` never admissible),
and a total state-flipping environment action `s —()→ !s`, the canonical split system satisfies:
1. `DecisionConsistent twoActionAdm twoActionD` (Definition 3.2),
2. `LiteralNonTrivial flipEnvLTS twoActionAdm twoActionD` (literal decoupled Assumption 2.5,
   even sharing the same state `s = false` across clauses (i) and (ii)), and
3. Assumption 2.6 (captured by `canonicalSplitSystem`),
yet **preserves admissibility on every execution trace**. Thus coupling the existential action
`a` between clauses (i) and (ii) is strictly necessary for Theorem 5.1. -/
theorem literal_nontrivial_counterexample_two_actions :
    DecisionConsistent twoActionAdm twoActionD ∧
    LiteralNonTrivial flipEnvLTS twoActionAdm twoActionD ∧
    (canonicalSplitSystem flipEnvLTS twoActionD twoActionT).PreservesAdmissibility
      twoActionAdm := by
  refine ⟨?_, ?_, ?_⟩
  · refine DecisionConsistent.of_allow_refuse ?_ ?_
    · intro _ a hD; cases a <;> simp [twoActionD, twoActionAdm] at hD ⊢
    · intro _ a hD; cases a <;> simp [twoActionD, twoActionAdm] at hD ⊢
  · rw [literalNonTrivial_iff]
    exact ⟨⟨false, true, rfl, rfl⟩, ⟨false, false, (), true, rfl, rfl⟩⟩
  · rw [canonicalSplitSystem_preservesAdmissibility_iff]
    intro _ _ a _ hD
    cases a
    · simp [twoActionD] at hD
    · rfl

/-- Environment LTS on `Bool` with a self-loop only on the inadmissible state `false` for
Counterexample 2. -/
def falseLoopEnvLTS : Cslib.LTS Bool Unit where
  Tr s _ s' := s = false ∧ s' = false

/-- State-dependent admissibility predicate for the single-action Counterexample 2. -/
def singleActionAdm (s : Bool) (_ : Unit) : Bool := s

/-- Consistent decision function matching `singleActionAdm` for Counterexample 2. -/
def singleActionD (s : Bool) (_ : Unit) : Disposition := if s then .allow else .refuse

/-- Identity transition function for Counterexample 2. -/
def singleActionT (s : Bool) (_ : Unit) : Bool := s

/-- **Counterexample 2 to literal decoupled Assumption 2.5 (`main.tex:304-314`)**:
Even with a single action `A = Unit`, taking `S = Bool`, `singleActionAdm s () = s`, and an
environment transition only on the inadmissible state `false —()→ false` (so `true` has no
outgoing environment transitions), the canonical split system satisfies `DecisionConsistent`,
`LiteralNonTrivial`, and Assumption 2.6, yet **preserves admissibility on every execution trace**.
Thus coupling the existential state `s` between clauses (i) and (ii) is also strictly necessary
for Theorem 5.1. -/
theorem literal_nontrivial_counterexample_single_action :
    DecisionConsistent singleActionAdm singleActionD ∧
    LiteralNonTrivial falseLoopEnvLTS singleActionAdm singleActionD ∧
    (canonicalSplitSystem falseLoopEnvLTS singleActionD singleActionT).PreservesAdmissibility
      singleActionAdm := by
  refine ⟨?_, ?_, ?_⟩
  · refine DecisionConsistent.of_allow_refuse ?_ ?_
    · intro s _ hD; cases s <;> simp [singleActionD, singleActionAdm] at hD ⊢
    · intro s _ hD; cases s <;> simp [singleActionD, singleActionAdm] at hD ⊢
  · rw [literalNonTrivial_iff]
    exact ⟨⟨true, (), rfl, rfl⟩, ⟨false, (), (), false, ⟨rfl, rfl⟩, rfl⟩⟩
  · rw [canonicalSplitSystem_preservesAdmissibility_iff]
    intro sEval sCur _ hReach hD
    have hsEval : sEval = true := by
      cases sEval
      · simp [singleActionD] at hD
      · rfl
    subst hsEval
    rcases hReach with ⟨es, hmtr⟩
    cases hmtr with
    | refl => rfl
    | stepL htr _ => exact Bool.noConfusion htr.1

end LiteralAssumptionCounterexamples

end Papers.arxiv_2604_17511
