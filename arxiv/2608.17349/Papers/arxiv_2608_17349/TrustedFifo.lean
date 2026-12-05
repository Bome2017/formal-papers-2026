module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnab Mallick, Indraveni Chebolu, "Brief
   Announcement: Fair Binding for Hidden-State Authorization in Byzantine SMR",
   arXiv:2608.17349, https://arxiv.org/abs/2608.17349, DOI:
   https://doi.org/10.4230/LIPIcs.DISC.2026.58. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_17349.Defs

/-!
# Trusted-FIFO Baseline

Formalization of Proposition 1 (, `main.tex:236-239`) of `arXiv:2608.17349`:
under trusted FIFO admission, admission and execution are atomic, so the first authorized request
accepted by the trusted path is ordered and executed before any later conflicting request, and
fair ordering and consensus-resident binding collapse rather than forming separate obligations.

## Main definitions

- `FifoRequest`, `FifoState`, `fifoStep`, `fifoRun`: operational semantics of atomic trusted-FIFO
  admission and execution for a one-shot hidden consumable resource.
- `trustedFifoExecution`: canonical atomic execution lifting the winning trusted-FIFO request into
  the `Execution` model.

## Main results

- `trustedFifo_trace_eq`: exact trace characterization showing the first authorized request in
  the FIFO queue executes atomically at its arrival index and every subsequent request is rejected.
- `trustedFifo_baseline`: Proposition 1 establishing atomic first-accepted
  execution, exclusion of all later conflicts, and authorization safety.
- `trustedFifo_realizes_fair_and_binding`: under atomic trusted-FIFO execution, authorization
  safety, fair commit order, binding validity, and first-arrival liveness all hold simultaneously.
-/

public section

namespace Papers.arxiv_2608_17349

/-! ### Operational model of trusted FIFO admission -/

/-- A request arriving along a trusted FIFO admission path (`main.tex:236-239`). -/
@[ext]
structure FifoRequest (R A E : Type*) where
  /-- Target hidden consumable resource. -/
  resource : R
  /-- Requested consuming action. -/
  action : A
  /-- Authorization witness supplied with the request. -/
  witness : E
  deriving DecidableEq, Repr

/-- State of the trusted FIFO admission and execution path. -/
@[ext]
structure FifoState (S C R A E : Type*) where
  /-- Current hidden policy state maintained atomically by the trusted path. -/
  curState : S
  /-- Authenticated commitment corresponding to `curState`. -/
  curCommit : C
  /-- Atomic execution trace: `some req` when `req` was atomically admitted and executed,
  `none` when rejected. -/
  trace : List (Option (FifoRequest R A E))

/-- One atomic trusted-FIFO step: if the hidden resource is still `free` and `req`'s witness
passes `VAuth`, atomically admit and execute `req`, transitioning to `(sUsed, cUsed)`; otherwise
reject `req`. -/
def fifoStep {S C R A E : Type*} (obj : AuthObject S C R A E) (sUsed : S) (cUsed : C)
    (st : FifoState S C R A E) (req : FifoRequest R A E) : FifoState S C R A E :=
  if obj.resourceState st.curState = .free ∧
      obj.vAuth st.curCommit req.resource req.action req.witness = true then
    ⟨sUsed, cUsed, st.trace ++ [some req]⟩
  else
    ⟨st.curState, st.curCommit, st.trace ++ [none]⟩

/-- Run the trusted FIFO path over an arrival-ordered list of requests `q`. -/
def fifoRun {S C R A E : Type*} (obj : AuthObject S C R A E) (sUsed : S) (cUsed : C)
    (st : FifoState S C R A E) (q : List (FifoRequest R A E)) : FifoState S C R A E :=
  q.foldl (fifoStep obj sUsed cUsed) st

/-- Running on an empty queue leaves the state unchanged. -/
@[simp]
theorem fifoRun_nil {S C R A E : Type*} (obj : AuthObject S C R A E) (sUsed : S) (cUsed : C)
    (st : FifoState S C R A E) :
    fifoRun obj sUsed cUsed st [] = st := by
  simp [fifoRun]

/-- Running on `req :: q` performs one `fifoStep` and continues on `q`. -/
@[simp]
theorem fifoRun_cons {S C R A E : Type*} (obj : AuthObject S C R A E) (sUsed : S) (cUsed : C)
    (st : FifoState S C R A E) (req : FifoRequest R A E) (q : List (FifoRequest R A E)) :
    fifoRun obj sUsed cUsed st (req :: q) =
      fifoRun obj sUsed cUsed (fifoStep obj sUsed cUsed st req) q := by
  simp [fifoRun]

/-- Running on concatenated queues composes sequentially. -/
theorem fifoRun_append {S C R A E : Type*} (obj : AuthObject S C R A E) (sUsed : S) (cUsed : C)
    (st : FifoState S C R A E) (q₁ q₂ : List (FifoRequest R A E)) :
    fifoRun obj sUsed cUsed st (q₁ ++ q₂) =
      fifoRun obj sUsed cUsed (fifoRun obj sUsed cUsed st q₁) q₂ := by
  simp [fifoRun, List.foldl_append]

/-- Once the trusted path is in a `used` state, every subsequent request is rejected and the
state remains unchanged. -/
theorem fifoRun_of_used {S C R A E : Type*} (obj : AuthObject S C R A E) (sUsed : S) (cUsed : C)
    (st : FifoState S C R A E) (hused : obj.resourceState st.curState = .used)
    (q : List (FifoRequest R A E)) :
    fifoRun obj sUsed cUsed st q =
      ⟨st.curState, st.curCommit, st.trace ++ List.replicate q.length none⟩ := by
  induction q generalizing st with
  | nil =>
    simp [fifoRun]
  | cons req qs ih =>
    have hstep :
        fifoStep obj sUsed cUsed st req = ⟨st.curState, st.curCommit, st.trace ++ [none]⟩ := by
      simp [fifoStep, hused]
    rw [fifoRun_cons, hstep, ih ⟨st.curState, st.curCommit, st.trace ++ [none]⟩ hused]
    simp [List.replicate_succ, List.append_assoc]

/-- If every request in `q` fails `vAuth` at `st.curCommit`, all requests in `q` are rejected
and `curState`/`curCommit` remain unchanged. -/
theorem fifoRun_of_all_invalid {S C R A E : Type*} (obj : AuthObject S C R A E)
    (sUsed : S) (cUsed : C) (st : FifoState S C R A E) (q : List (FifoRequest R A E))
    (hinv : ∀ req ∈ q, obj.vAuth st.curCommit req.resource req.action req.witness = false) :
    fifoRun obj sUsed cUsed st q =
      ⟨st.curState, st.curCommit, st.trace ++ List.replicate q.length none⟩ := by
  induction q generalizing st with
  | nil =>
    simp [fifoRun]
  | cons req qs ih =>
    have hreq : obj.vAuth st.curCommit req.resource req.action req.witness = false :=
      hinv req (List.mem_cons_self ..)
    have hstep :
        fifoStep obj sUsed cUsed st req = ⟨st.curState, st.curCommit, st.trace ++ [none]⟩ := by
      simp [fifoStep, hreq]
    rw [fifoRun_cons, hstep,
      ih ⟨st.curState, st.curCommit, st.trace ++ [none]⟩
        (fun r hr ↦ hinv r (List.mem_cons_of_mem _ hr))]
    simp [List.replicate_succ, List.append_assoc]

/-- Action `a` executes on `r` in a trusted FIFO trace `T` if some queue position executes a
request for `(r, a)`. -/
def fifoExecutes {R A E : Type*} (T : List (Option (FifoRequest R A E))) (r : R) (a : A) : Prop :=
  ∃ (i : ℕ) (e : E), T[i]? = some (some (⟨r, a, e⟩ : FifoRequest R A E))

/-- Characterization of `fifoExecutes`. -/
theorem fifoExecutes_iff {R A E : Type*} (T : List (Option (FifoRequest R A E))) (r : R) (a : A) :
    fifoExecutes T r a ↔
      ∃ (i : ℕ) (e : E), T[i]? = some (some (⟨r, a, e⟩ : FifoRequest R A E)) := Iff.rfl

/-- Exact trace characterization under trusted FIFO admission:
if `req` is the first request in `qPrefix ++ req :: qSuffix` passing `VAuth` against `c₀`
from a `free` state `s₀`, then `req` executes atomically at index `qPrefix.length` and every
other queue position is rejected. -/
theorem trustedFifo_trace_eq {S C R A E : Type*} {obj : AuthObject S C R A E}
    {s₀ sUsed : S} {c₀ cUsed : C}
    (hfree : obj.resourceState s₀ = .free)
    (hused : obj.resourceState sUsed = .used)
    (qPrefix qSuffix : List (FifoRequest R A E)) (req : FifoRequest R A E)
    (hpref : ∀ req' ∈ qPrefix,
      obj.vAuth c₀ req'.resource req'.action req'.witness = false)
    (hvalid : obj.vAuth c₀ req.resource req.action req.witness = true) :
    fifoRun obj sUsed cUsed ⟨s₀, c₀, []⟩ (qPrefix ++ req :: qSuffix) =
      ⟨sUsed, cUsed,
        List.replicate qPrefix.length none ++ [some req] ++
          List.replicate qSuffix.length none⟩ := by
  rw [fifoRun_append, fifoRun_of_all_invalid obj sUsed cUsed ⟨s₀, c₀, []⟩ qPrefix hpref]
  rw [fifoRun_cons]
  have hstep :
      fifoStep obj sUsed cUsed ⟨s₀, c₀, [] ++ List.replicate qPrefix.length none⟩ req =
        ⟨sUsed, cUsed, ([] ++ List.replicate qPrefix.length none) ++ [some req]⟩ := by
    simp [fifoStep, hfree, hvalid]
  rw [hstep, fifoRun_of_used obj sUsed cUsed _ hused qSuffix]
  simp

/-- **Proposition 1 (Trusted-FIFO baseline, , `main.tex:236-239`)**:
under trusted FIFO admission from a `free` state `s₀`, the first authorized request `req`
accepted by the trusted path is ordered and executed atomically at its arrival index before any
later conflict, every later request is rejected, and no two conflicting actions both execute. -/
theorem trustedFifo_baseline {S C R A E : Type*} {obj : AuthObject S C R A E}
    (hobj : IsOneShotHiddenStateAuth obj)
    {s₀ sUsed : S} {c₀ cUsed : C}
    (hfree : obj.resourceState s₀ = .free)
    (hused : obj.resourceState sUsed = .used)
    (qPrefix qSuffix : List (FifoRequest R A E)) (req : FifoRequest R A E)
    (hpref : ∀ req' ∈ qPrefix,
      obj.vAuth c₀ req'.resource req'.action req'.witness = false)
    (hvalid : obj.vAuth c₀ req.resource req.action req.witness = true) :
    let T := (fifoRun obj sUsed cUsed ⟨s₀, c₀, []⟩ (qPrefix ++ req :: qSuffix)).trace
    T[qPrefix.length]? = some (some req) ∧
    (∀ i req', T[i]? = some (some req') → i = qPrefix.length ∧ req' = req) ∧
    (∀ j req', qPrefix.length < j → T[j]? ≠ some (some req')) ∧
    (∀ r a b, obj.conflict r a b → ¬ (fifoExecutes T r a ∧ fifoExecutes T r b)) := by
  have hT :
      (fifoRun obj sUsed cUsed ⟨s₀, c₀, []⟩ (qPrefix ++ req :: qSuffix)).trace =
        List.replicate qPrefix.length none ++ [some req] ++
          List.replicate qSuffix.length none := by
    rw [trustedFifo_trace_eq hfree hused qPrefix qSuffix req hpref hvalid]
  dsimp only
  rw [hT]
  have hAt :
      (List.replicate qPrefix.length (none : Option (FifoRequest R A E)) ++
        [some req] ++ List.replicate qSuffix.length none)[qPrefix.length]? = some (some req) := by
    rw [List.append_assoc, List.getElem?_append_right (by simp)]
    simp
  have hUnique :
      ∀ i req',
        (List.replicate qPrefix.length (none : Option (FifoRequest R A E)) ++
          [some req] ++ List.replicate qSuffix.length none)[i]? = some (some req') →
        i = qPrefix.length ∧ req' = req := by
    intro i req' hi
    rw [List.append_assoc] at hi
    by_cases hlt : i < qPrefix.length
    · rw [List.getElem?_append_left (by simpa using hlt)] at hi
      simp [hlt] at hi
    · rw [List.getElem?_append_right (by simpa using Nat.le_of_not_lt hlt)] at hi
      cases hdiff : i - qPrefix.length with
      | zero =>
        have heq : i = qPrefix.length := by omega
        subst heq
        simp at hi
        exact ⟨rfl, hi.symm⟩
      | succ k =>
        simp only [List.length_replicate] at hi
        rw [hdiff] at hi
        simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ] at hi
        by_cases hk : k < qSuffix.length <;> simp [hk] at hi
  refine ⟨hAt, hUnique, ?_, ?_⟩
  · intro j req' hgt hj
    have ⟨heq, _⟩ := hUnique j req' hj
    omega
  · intro r a b hconf ⟨hA, hB⟩
    rw [fifoExecutes_iff] at hA hB
    rcases hA with ⟨i₁, e₁, hi₁⟩
    rcases hB with ⟨i₂, e₂, hi₂⟩
    have ⟨_, hreq₁⟩ := hUnique i₁ ⟨r, a, e₁⟩ hi₁
    have ⟨_, hreq₂⟩ := hUnique i₂ ⟨r, b, e₂⟩ hi₂
    have heq : (⟨r, a, e₁⟩ : FifoRequest R A E) = ⟨r, b, e₂⟩ := hreq₁.trans hreq₂.symm
    have hab : a = b := congrArg FifoRequest.action heq
    subst hab
    exact hobj.conflict_irrefl r a hconf

/-! ### Collapse of fair ordering and binding under atomic trusted-FIFO admission -/

/-- Canonical atomic execution produced by trusted FIFO admission for a winning request
`req = ⟨r, a, e⟩`: the winning request commits at slot `0` and atomically executes at slot `1`
with no intervening conflicting slot, reflecting that admission and execution are atomic
(`main.tex:236-239`). -/
noncomputable def trustedFifoExecution {S C R A E Replica : Type*} [Fintype Replica]
    (cfg : ByzantineCluster Replica) (s₀ sUsed : S) (c₀ cUsed : C)
    (req : FifoRequest R A E) : Execution S C R A E Replica := by
  classical
  exact
    { cluster := cfg
      gst := 0
      recvTime := fun _ cmd ↦
        if cmd = .reserve req.resource req.action req.witness then some 0
        else if cmd = .use req.resource req.action then some 1
        else none
      policyState := fun j ↦ if j < 2 then s₀ else sUsed
      currentCommit := fun j ↦ if j < 2 then c₀ else cUsed
      knownCommits := fun j ↦ if j < 2 then {c₀} else {c₀, cUsed}
      log := fun j ↦
        if j = 0 then some (.committedReserve req.resource req.action req.witness)
        else if j = 1 then some (.executedUse req.resource req.action)
        else none }

/-- Under trusted FIFO admission, the atomic execution of the winning request simultaneously
satisfies well-formedness, `reserveUseValidator`, authorization safety, fair commit order,
first-arrival liveness, and post-GST BFT liveness (, `main.tex:236-239`). -/
theorem trustedFifo_realizes_fair_and_binding {S C R A E Replica : Type*} [Fintype Replica]
    {obj : AuthObject S C R A E} (hobj : IsOneShotHiddenStateAuth obj)
    (cfg : ByzantineCluster Replica) {s₀ sUsed : S} {c₀ cUsed : C}
    (hbind₀ : obj.binds c₀ s₀) (hbind₁ : obj.binds cUsed sUsed)
    (hused : obj.resourceState sUsed = .used)
    (req : FifoRequest R A E)
    (hvalid : obj.vAuth c₀ req.resource req.action req.witness = true) :
    let exec := trustedFifoExecution cfg s₀ sUsed c₀ cUsed req
    exec.WellFormed obj ∧
    RespectsValidator (reserveUseValidator obj) exec ∧
    AuthorizationSafety obj exec ∧
    FairCommitOrder obj .reserve exec ∧
    FirstArrivalLiveness obj .reserve exec ∧
    PostGSTBFTLiveness (reserveUseValidator obj) exec := by
  classical
  dsimp only
  set exec := trustedFifoExecution cfg s₀ sUsed c₀ cUsed req
  have hlog0 : exec.log 0 = some (.committedReserve req.resource req.action req.witness) := by
    simp [exec, trustedFifoExecution]
  have hlog1 : exec.log 1 = some (.executedUse req.resource req.action) := by
    simp [exec, trustedFifoExecution]
  have hlogGe2 : ∀ j, 2 ≤ j → exec.log j = none := by
    intro j hj
    have h0 : j ≠ 0 := by omega
    have h1 : j ≠ 1 := by omega
    simp [exec, trustedFifoExecution, h0, h1]
  have hwf : exec.WellFormed obj := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j
      simp only [exec, trustedFifoExecution]
      split_ifs <;> assumption
    · intro j
      simp only [exec, trustedFifoExecution]
      split_ifs <;> simp
    · intro i j hij c hc
      simp only [exec, trustedFifoExecution] at hc ⊢
      by_cases hi : i < 2
      · simp only [hi, ↓reduceIte, Set.mem_singleton_iff] at hc
        by_cases hj : j < 2
        · simp [hj, hc]
        · simp [hj, hc]
      · have hj : ¬ j < 2 := by omega
        simp only [hi, hj, ↓reduceIte] at hc ⊢
        exact hc
    · intro j hj
      simp only [exec, trustedFifoExecution] at hj ⊢
      split_ifs with h1
      · by_cases h0 : j < 2
        · simp only [h0, ↓reduceIte] at hj
          have hfree : obj.resourceState s₀ = .free :=
            hobj.policy_requires_free s₀ req.resource req.action
              (hobj.vAuth_sound c₀ s₀ req.resource req.action req.witness hbind₀ hvalid)
          rw [hfree] at hj
          cases hj
        · omega
      · exact hused
    · intro j c r a e hclaim
      by_cases h0 : j = 0
      · subst h0; rw [hlog0] at hclaim; cases hclaim
      · by_cases h1 : j = 1
        · subst h1; rw [hlog1] at hclaim; cases hclaim
        · rw [hlogGe2 j (by omega)] at hclaim; cases hclaim
    · intro j r a huse
      by_cases h0 : j = 0
      · subst h0; rw [hlog0] at huse; cases huse
      · by_cases h1 : j = 1
        · subst h1; simp [exec, trustedFifoExecution, hused]
        · rw [hlogGe2 j (by omega)] at huse; cases huse
  have hresp : RespectsValidator (reserveUseValidator obj) exec := by
    rw [respectsValidator_iff]
    intro j entry hj
    by_cases h0 : j = 0
    · subst h0
      rw [hlog0] at hj
      cases hj
      rw [LogEntry.toCommand_committedReserve, reserveUseValidator_reserve_iff]
      refine ⟨by simpa [exec, trustedFifoExecution] using hvalid, ?_⟩
      simp
    · by_cases h1 : j = 1
      · subst h1
        rw [hlog1] at hj
        cases hj
        rw [LogEntry.toCommand_executedUse, reserveUseValidator_use_iff,
          Execution.hasReservedFact_prefixLog_iff]
        exact ⟨0, by omega, req.witness, hlog0⟩
      · rw [hlogGe2 j (by omega)] at hj
        cases hj
  have hsafe : AuthorizationSafety obj exec := by
    refine ⟨?_, ?_⟩
    · intro r a b hconf ⟨hA, hB⟩
      rw [Execution.executes_iff] at hA hB
      rcases hA with ⟨j₁, hj₁⟩
      rcases hB with ⟨j₂, hj₂⟩
      have hEq1 : j₁ = 1 := by
        by_contra hne
        by_cases h0 : j₁ = 0
        · subst h0; rw [hlog0] at hj₁; cases hj₁
        · rw [hlogGe2 j₁ (by omega)] at hj₁; cases hj₁
      have hEq2 : j₂ = 1 := by
        by_contra hne
        by_cases h0 : j₂ = 0
        · subst h0; rw [hlog0] at hj₂; cases hj₂
        · rw [hlogGe2 j₂ (by omega)] at hj₂; cases hj₂
      subst hEq1 hEq2
      rw [hlog1] at hj₁ hj₂
      cases hj₁
      cases hj₂
      exact hobj.conflict_irrefl _ _ hconf
    · intro j r a huse
      have h1 : j = 1 := by
        by_contra hne
        by_cases h0 : j = 0
        · subst h0; rw [hlog0] at huse; cases huse
        · rw [hlogGe2 j (by omega)] at huse; cases huse
      subst h1
      rw [hlog1] at huse
      cases huse
      rw [Execution.hasReservedFact_prefixLog_iff]
      exact ⟨0, by omega, req.witness, hlog0⟩
  have hfair : FairCommitOrder obj .reserve exec := by
    rw [fairCommitOrder_iff]
    intro r a b cmdA hconf hprioA hbefore jB entryB hlogB hprioB
    by_cases h0 : jB = 0
    · subst h0
      rw [hlog0] at hlogB
      cases hlogB
      rw [LogEntry.isPriorityCommitFor_reserve_iff] at hprioB
      rcases hprioB with ⟨_, rfl, rfl⟩
      obtain ⟨p, hp⟩ := cfg.exists_correct
      have hsb := hbefore (.reserve req.resource req.action req.witness)
        ((Command.isPriorityFor_reserve_iff).mpr ⟨rfl, rfl, rfl⟩)
      rw [strictlyReceivedBefore_iff] at hsb
      obtain ⟨t, ht, _⟩ := hsb p hp
      simp only [exec, trustedFifoExecution] at ht
      split_ifs at ht with hcmd1 hcmd2
      · subst hcmd1
        rw [Command.isPriorityFor_reserve_iff] at hprioA
        rcases hprioA with ⟨_, _, hEq⟩
        subst hEq
        exact absurd hconf (hobj.conflict_irrefl _ _)
      · subst hcmd2
        exact False.elim (Command.not_isPriorityFor_use .reserve _ _ _ _ hprioA)
    · by_cases h1 : jB = 1
      · subst h1
        rw [hlog1] at hlogB
        cases hlogB
        exact False.elim (LogEntry.not_isPriorityCommitFor_use .reserve _ _ _ _ hprioB)
      · rw [hlogGe2 jB (by omega)] at hlogB
        cases hlogB
  have hlive : FirstArrivalLiveness obj .reserve exec := by
    rw [firstArrivalLiveness_iff]
    intro r a hfirst _
    rw [isFirstArrivingPriority_iff] at hfirst
    rcases hfirst with ⟨cmd, hprio, hrecv, _⟩
    rw [receivedByAllCorrect_iff] at hrecv
    obtain ⟨p, hp⟩ := cfg.exists_correct
    obtain ⟨t, ht⟩ := hrecv p hp
    simp only [exec, trustedFifoExecution] at ht
    split_ifs at ht with hcmd1 hcmd2
    · subst hcmd1
      rw [Command.isPriorityFor_reserve_iff] at hprio
      rcases hprio with ⟨_, rfl, rfl⟩
      rw [Execution.executes_iff]
      exact ⟨1, hlog1⟩
    · subst hcmd2
      exact False.elim (Command.not_isPriorityFor_use .reserve _ _ _ _ hprio)
  have hbft : PostGSTBFTLiveness (reserveUseValidator obj) exec := by
    rw [postGSTBFTLiveness_iff]
    intro target j₀ _ hcond
    by_cases hdone : ∃ i < max j₀ 2, ∃ entry, exec.log i = some entry ∧ target entry.toCommand
    · rcases hdone with ⟨i, _, entry, hi, htgt⟩
      exact ⟨i, entry, hi, htgt⟩
    · push Not at hdone
      obtain ⟨cmd, htgt, hrecv, _⟩ := hcond (max j₀ 2) (Nat.le_max_left _ _) hdone
      rw [receivedByAllCorrect_iff] at hrecv
      obtain ⟨p, hp⟩ := cfg.exists_correct
      obtain ⟨t, ht⟩ := hrecv p hp
      simp only [exec, trustedFifoExecution] at ht
      split_ifs at ht with hcmd1 hcmd2
      · subst hcmd1
        exact False.elim (hdone 0 (by omega) _ hlog0 htgt)
      · subst hcmd2
        exact False.elim (hdone 1 (by omega) _ hlog1 htgt)
  exact ⟨hwf, hresp, hsafe, hfair, hlive, hbft⟩

end Papers.arxiv_2608_17349
