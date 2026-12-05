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
# Necessity of Fair Commit Order and Binding Validity

Formalization of Section 3 (`main.tex:241-267`) of `arXiv:2608.17349`:

## Main results

- `authorizationSafety_of_reservationRule`: any execution respecting a reservation-admissible
  validator satisfies authorization safety (used by both necessity constructions and sufficiency).
- `bindingValidity_reserveUseValidator`: `reserveUseValidator` satisfies binding validity for
  reservation-priority commands.
- `fairOrder_necessary_for_firstArrivalLiveness`, `protocol_requires_fairCommitOrder`:
  Lemma 1 (, `main.tex:245-252`) — fair commit order is necessary for
  first-arrival liveness in authorization-safe reservation protocols.
- `unfairBindingExec`, `unfairBindingReserveProtocol`: Byzantine-leader counterexample execution
  matching Figure 1(a) (binding validity without fair commit order).
- `historical_attestations_dilemma`, `historical_attestations_insufficient`:
  Lemma 2 (, `main.tex:256-263`) — fair ordering of non-binding
  historical `claim` attestations does not imply authorization safety plus first-arrival liveness.
- `fairClaimAttackExec`, `fairClaimDoubleSpendExec`, `fairClaimBaselineProtocol`: executions
  witnessing both horns of the Lemma 2 dilemma and Figure 1(b).
- `fairOrder_bindingValidity_independent`: Observation (`main.tex:265-267`) — fair commit order
  and binding validity are logically independent obligations.
-/

public section

namespace Papers.arxiv_2608_17349

/-! ### Shared safety and binding properties of the reservation rule -/

/-- Any execution respecting a validator that satisfies `HasReservationRule` is authorization-safe
(`main.tex:285`, slot comparison / induction). -/
theorem authorizationSafety_of_reservationRule {S C R A E Replica : Type*} [Fintype Replica]
    {obj : AuthObject S C R A E} (hobj : IsOneShotHiddenStateAuth obj)
    {val : EvidenceLocalValidator C R A E} (hrule : HasReservationRule obj val)
    {exec : Execution S C R A E Replica} (hresp : RespectsValidator val exec) :
    AuthorizationSafety obj exec := by
  rw [respectsValidator_iff] at hresp
  have huse : ∀ j r a, exec.log j = some (.executedUse r a) →
      hasReservedFact (exec.prefixLog j) r a := by
    intro j r a hj
    exact hrule.use_requires_reservation _ _ _ _ _ (hresp j (.executedUse r a) hj)
  refine ⟨?_, huse⟩
  intro r a b hconf ⟨hA, hB⟩
  rw [Execution.executes_iff] at hA hB
  rcases hA with ⟨jA, hjA⟩
  rcases hB with ⟨jB, hjB⟩
  have hresA := huse jA r a hjA
  have hresB := huse jB r b hjB
  rw [Execution.hasReservedFact_prefixLog_iff] at hresA hresB
  rcases hresA with ⟨iA, _, eA, hiA⟩
  rcases hresB with ⟨iB, _, eB, hiB⟩
  rcases lt_trichotomy iA iB with hlt | heq | hgt
  · have hvalB := (hrule.reserve_valid_iff _ _ _ _ _ _).mp
      (hresp iB (.committedReserve r b eB) hiB)
    apply hvalB.2
    rw [Execution.hasConflictingReservedFact_prefixLog_iff]
    exact ⟨iA, hlt, a, eA, hconf, hiA⟩
  · subst heq
    rw [hiA] at hiB
    cases hiB
    exact hobj.conflict_irrefl r a hconf
  · have hvalA := (hrule.reserve_valid_iff _ _ _ _ _ _).mp
      (hresp iA (.committedReserve r a eA) hiA)
    apply hvalA.2
    rw [Execution.hasConflictingReservedFact_prefixLog_iff]
    exact ⟨iB, hgt, b, eB, hobj.conflict_symm r a b hconf, hiB⟩

/-- `reserveUseValidator` satisfies binding validity for reservation-priority commands
(`Definition 2`, , `main.tex:223`). -/
theorem bindingValidity_reserveUseValidator {S C R A E : Type*}
    {obj : AuthObject S C R A E} :
    BindingValidity obj .reserve (reserveUseValidator obj) := by
  refine ⟨?_, ?_⟩
  · intro pref r a entry hmem hprio
    cases entry with
    | committedClaim _ _ _ _ =>
      rw [LogEntry.isPriorityCommitFor_claim_iff] at hprio
      cases hprio.1
    | executedUse _ _ =>
      exact False.elim (LogEntry.not_isPriorityCommitFor_use .reserve _ _ _ _ hprio)
    | committedReserve r' a' e =>
      rw [LogEntry.isPriorityCommitFor_reserve_iff] at hprio
      rcases hprio with ⟨_, rfl, rfl⟩
      rw [hasReservedFact_iff]
      exact ⟨.committedReserve r' a' e, hmem, rfl⟩
  · intro pref K cCur r a b e entry hmem hprio hconf hval
    rw [reserveUseValidator_reserve_iff] at hval
    apply hval.2
    cases entry with
    | committedClaim _ _ _ _ =>
      rw [LogEntry.isPriorityCommitFor_claim_iff] at hprio
      cases hprio.1
    | executedUse _ _ =>
      exact False.elim (LogEntry.not_isPriorityCommitFor_use .reserve _ _ _ _ hprio)
    | committedReserve r' a' e' =>
      rw [LogEntry.isPriorityCommitFor_reserve_iff] at hprio
      rcases hprio with ⟨_, rfl, rfl⟩
      rw [hasConflictingReservedFact_iff]
      refine ⟨a', hconf, ?_⟩
      rw [hasReservedFact_iff]
      exact ⟨.committedReserve r' a' e', hmem, rfl⟩

/-! ### Lemma 1: Fair order is necessary for first-arrival liveness -/

/-- Once a conflicting reservation `reserved(r, b)` commits at slot `jB`, the reservation rule
forbids committing `reserve(r, a, _)` at any strictly later slot `j > jB`. -/
theorem no_reserve_after_conflicting_reserve {S C R A E Replica : Type*} [Fintype Replica]
    {obj : AuthObject S C R A E} (hobj : IsOneShotHiddenStateAuth obj)
    {val : EvidenceLocalValidator C R A E} (hrule : HasReservationRule obj val)
    {exec : Execution S C R A E Replica} (hresp : RespectsValidator val exec)
    {r : R} {a b : A} (hconf : obj.conflict r a b)
    {jB : ℕ} {eB : E} (hlogB : exec.log jB = some (.committedReserve r b eB))
    {j : ℕ} (hgt : jB < j) (eA : E) :
    exec.log j ≠ some (.committedReserve r a eA) := by
  rw [respectsValidator_iff] at hresp
  intro hlogA
  have hvalA := (hrule.reserve_valid_iff _ _ _ _ _ _).mp
    (hresp j (.committedReserve r a eA) hlogA)
  apply hvalA.2
  rw [Execution.hasConflictingReservedFact_prefixLog_iff]
  exact ⟨jB, hgt, b, eB, hobj.conflict_symm r a b hconf, hlogB⟩

/-- Under authorization safety and the reservation rule, if a conflicting reservation for `b`
commits at slot `jB` with no prior reservation for `a` at any slot `< jB`, then `a` never
executes in `exec` (`main.tex:251`). -/
theorem not_executes_of_conflicting_reserve_before {S C R A E Replica : Type*} [Fintype Replica]
    {obj : AuthObject S C R A E} (hobj : IsOneShotHiddenStateAuth obj)
    {val : EvidenceLocalValidator C R A E} (hrule : HasReservationRule obj val)
    {exec : Execution S C R A E Replica} (hresp : RespectsValidator val exec)
    (hsafe : AuthorizationSafety obj exec)
    {r : R} {a b : A} (hconf : obj.conflict r a b)
    {jB : ℕ} {eB : E} (hlogB : exec.log jB = some (.committedReserve r b eB))
    (hnoBefore : ∀ i < jB, ∀ eA, exec.log i ≠ some (.committedReserve r a eA)) :
    ¬ exec.executes r a := by
  rw [Execution.executes_iff]
  rintro ⟨jUse, hjUse⟩
  have hresA := hsafe.use_has_prior_reservation jUse r a hjUse
  rw [Execution.hasReservedFact_prefixLog_iff] at hresA
  rcases hresA with ⟨iA, _, eA, hiA⟩
  rcases lt_trichotomy iA jB with hlt | heq | hgt
  · exact hnoBefore iA hlt eA hiA
  · subst heq
    rw [hlogB] at hiA
    cases hiA
    exact hobj.conflict_irrefl r a hconf
  · exact no_reserve_after_conflicting_reserve hobj hrule hresp hconf hlogB hgt eA hiA

/-- **Lemma 1 (Fair order is necessary for first-arrival liveness, ,
`main.tex:245-252`)**: in an authorization-safe execution respecting the reservation rule, if a
later conflicting reservation for `b` commits before a first-arriving honest reservation for `a`,
then first-arrival liveness is violated. -/
theorem fairOrder_necessary_for_firstArrivalLiveness {S C R A E Replica : Type*} [Fintype Replica]
    {obj : AuthObject S C R A E} (hobj : IsOneShotHiddenStateAuth obj)
    {val : EvidenceLocalValidator C R A E} (hrule : HasReservationRule obj val)
    {exec : Execution S C R A E Replica} (hresp : RespectsValidator val exec)
    (hsafe : AuthorizationSafety obj exec)
    {r : R} {a b : A} (hconf : obj.conflict r a b)
    (hfirst : IsFirstArrivingPriority obj .reserve exec r a)
    (hready : HonestClientReady obj exec r a)
    {jB : ℕ} {eB : E} (hlogB : exec.log jB = some (.committedReserve r b eB))
    (hnoBefore : ∀ i < jB, ∀ eA, exec.log i ≠ some (.committedReserve r a eA)) :
    ¬ FirstArrivalLiveness obj .reserve exec := by
  rw [firstArrivalLiveness_iff]
  intro hlive
  exact not_executes_of_conflicting_reserve_before hobj hrule hresp hsafe hconf hlogB hnoBefore
    (hlive r a hfirst hready)

/-- Protocol-level contrapositive of Lemma 1 (, `main.tex:251, 295`):
any sound, authorization-safe, reservation-priority protocol obeying the reservation rule and
first-arrival liveness must enforce fair commit order for conflicting reservations whenever an
honest client is first-arriving and ready. -/
theorem protocol_requires_fairCommitOrder {S C R A E Replica : Type*} [Fintype Replica]
    {obj : AuthObject S C R A E} (hobj : IsOneShotHiddenStateAuth obj)
    {proto : ValidatedSMRProtocol S C R A E Replica}
    (hkind : proto.priorityKind = .reserve)
    (hsound : proto.IsSound obj)
    (hrule : HasReservationRule obj proto.validator)
    (hsafe : proto.HasAuthorizationSafety obj)
    (hlive : proto.HasFirstArrivalLiveness obj) :
    ∀ exec, proto.Admissible exec →
      ∀ r a b, obj.conflict r a b →
        IsFirstArrivingPriority obj .reserve exec r a →
        HonestClientReady obj exec r a →
        ∀ jB eB, exec.log jB = some (.committedReserve r b eB) →
          ∃ jA < jB, ∃ eA, exec.log jA = some (.committedReserve r a eA) := by
  rw [ValidatedSMRProtocol.isSound_iff] at hsound
  rw [ValidatedSMRProtocol.hasAuthorizationSafety_iff] at hsafe
  rw [ValidatedSMRProtocol.hasFirstArrivalLiveness_iff] at hlive
  intro exec hadm r a b hconf hfirst hready jB eB hlogB
  by_contra hno
  push Not at hno
  have hliveExec : FirstArrivalLiveness obj .reserve exec := by
    simpa [hkind] using hlive exec hadm
  exact fairOrder_necessary_for_firstArrivalLiveness hobj hrule (hsound exec hadm).2
    (hsafe exec hadm) hconf hfirst hready hlogB hno hliveExec

/-! ### Concrete Byzantine-leader execution without fair order (Figure 1(a)) -/

/-- Concrete Byzantine-leader execution illustrating Figure 1(a) (`main.tex:135-143`):
honest `reserve(r, a, eA)` arrives before `reserve(r, b, eB)`, yet the Byzantine leader commits
`reserve(r, b, eB)` at slot `0` and `use(r, b)` at slot `1`, binding the prefix and permanently
locking out `a`. -/
noncomputable def unfairBindingExec {S C R A E Replica : Type*} [Fintype Replica]
    (cfg : ByzantineCluster Replica) (s₀ s₁ : S) (c₀ c₁ : C) (r : R) (a b : A) (eA eB : E) :
    Execution S C R A E Replica := by
  classical
  exact
    { cluster := cfg
      gst := 0
      recvTime := fun _ cmd ↦
        if cmd = .reserve r a eA then some 0
        else if cmd = .reserve r b eB then some 1
        else if cmd = .use r a then some 2
        else if cmd = .use r b then some 3
        else none
      policyState := fun j ↦ if j < 2 then s₀ else s₁
      currentCommit := fun j ↦ if j < 2 then c₀ else c₁
      knownCommits := fun j ↦ if j < 2 then {c₀} else {c₀, c₁}
      log := fun j ↦
        if j = 0 then some (.committedReserve r b eB)
        else if j = 1 then some (.executedUse r b)
        else none }

/-- Reservation protocol with binding validity (`reserveUseValidator`) and ordinary post-GST BFT
liveness, but without fair commit order (`main.tex:265-267`, Figure 1(a)). -/
def unfairBindingReserveProtocol {S C R A E Replica : Type*} [Fintype Replica]
    (obj : AuthObject S C R A E) : ValidatedSMRProtocol S C R A E Replica where
  priorityKind := .reserve
  validator := reserveUseValidator obj
  Admissible exec :=
    exec.WellFormed obj ∧
    RespectsValidator (reserveUseValidator obj) exec ∧
    PostGSTBFTLiveness (reserveUseValidator obj) exec

/-- Priority command class of `unfairBindingReserveProtocol`. -/
@[simp]
theorem unfairBindingReserveProtocol_priorityKind {S C R A E Replica : Type*} [Fintype Replica]
    (obj : AuthObject S C R A E) :
    (unfairBindingReserveProtocol (Replica := Replica) obj).priorityKind = .reserve := by
  simp [unfairBindingReserveProtocol]

/-- Validator of `unfairBindingReserveProtocol`. -/
@[simp]
theorem unfairBindingReserveProtocol_validator {S C R A E Replica : Type*} [Fintype Replica]
    (obj : AuthObject S C R A E) :
    (unfairBindingReserveProtocol (Replica := Replica) obj).validator =
      reserveUseValidator obj := by
  simp [unfairBindingReserveProtocol]

/-- Characterization of admissibility in `unfairBindingReserveProtocol`. -/
theorem unfairBindingReserveProtocol_admissible_iff {S C R A E Replica : Type*} [Fintype Replica]
    (obj : AuthObject S C R A E) (exec : Execution S C R A E Replica) :
    (unfairBindingReserveProtocol obj).Admissible exec ↔
      exec.WellFormed obj ∧
      RespectsValidator (reserveUseValidator obj) exec ∧
      PostGSTBFTLiveness (reserveUseValidator obj) exec := Iff.rfl

/-- All properties of the Figure 1(a) execution `unfairBindingExec`: it is admissible in
`unfairBindingReserveProtocol` (well-formed, respects `reserveUseValidator`, satisfies
authorization safety and post-GST BFT liveness), yet violates both fair commit order and
first-arrival liveness. -/
theorem unfairBindingExec_properties {S C R A E Replica : Type*} [Fintype Replica]
    {obj : AuthObject S C R A E} (hobj : IsOneShotHiddenStateAuth obj)
    (cfg : ByzantineCluster Replica) {s₀ s₁ : S} {c₀ c₁ : C} {r : R} {a b : A} {eA eB : E}
    (hbind₀ : obj.binds c₀ s₀) (hfree₀ : obj.resourceState s₀ = .free)
    (hbind₁ : obj.binds c₁ s₁) (hused₁ : obj.resourceState s₁ = .used)
    (hconf : obj.conflict r a b)
    (hvA : obj.vAuth c₀ r a eA = true) (hvB : obj.vAuth c₀ r b eB = true) :
    let exec := unfairBindingExec cfg s₀ s₁ c₀ c₁ r a b eA eB
    (unfairBindingReserveProtocol obj).Admissible exec ∧
    AuthorizationSafety obj exec ∧
    IsFirstArrivingPriority obj .reserve exec r a ∧
    HonestClientReady obj exec r a ∧
    ¬ FairCommitOrder obj .reserve exec ∧
    ¬ FirstArrivalLiveness obj .reserve exec := by
  classical
  dsimp only
  set exec := unfairBindingExec cfg s₀ s₁ c₀ c₁ r a b eA eB
  have hab : a ≠ b := fun h ↦ by subst h; exact hobj.conflict_irrefl r a hconf
  have hlog0 : exec.log 0 = some (.committedReserve r b eB) := by
    simp [exec, unfairBindingExec]
  have hlog1 : exec.log 1 = some (.executedUse r b) := by
    simp [exec, unfairBindingExec]
  have hlogGe2 : ∀ j, 2 ≤ j → exec.log j = none := by
    intro j hj
    have h0 : j ≠ 0 := by omega
    have h1 : j ≠ 1 := by omega
    simp [exec, unfairBindingExec, h0, h1]
  have hrecvRA : ∀ p, exec.recvTime p (.reserve r a eA) = some 0 := by
    intro p; simp [exec, unfairBindingExec]
  have hrecvUA : ∀ p, exec.recvTime p (.use r a) = some 2 := by
    intro p; simp [exec, unfairBindingExec]
  have hwf : exec.WellFormed obj := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j; simp only [exec, unfairBindingExec]; split_ifs <;> assumption
    · intro j; simp only [exec, unfairBindingExec]; split_ifs <;> simp
    · intro i j hij c hc
      simp only [exec, unfairBindingExec] at hc ⊢
      by_cases hi : i < 2
      · simp only [hi, ↓reduceIte, Set.mem_singleton_iff] at hc
        by_cases hj : j < 2 <;> simp [hj, hc]
      · have hj : ¬ j < 2 := by omega
        simp only [hi, hj, ↓reduceIte] at hc ⊢
        exact hc
    · intro j hj
      simp only [exec, unfairBindingExec] at hj ⊢
      split_ifs with h1
      · by_cases h0 : j < 2
        · simp only [h0, ↓reduceIte] at hj; rw [hfree₀] at hj; cases hj
        · omega
      · exact hused₁
    · intro j c r' a' e' hcl
      by_cases h0 : j = 0
      · subst h0; rw [hlog0] at hcl; cases hcl
      · by_cases h1 : j = 1
        · subst h1; rw [hlog1] at hcl; cases hcl
        · rw [hlogGe2 j (by omega)] at hcl; cases hcl
    · intro j r' a' hu
      by_cases h0 : j = 0
      · subst h0; rw [hlog0] at hu; cases hu
      · by_cases h1 : j = 1
        · subst h1; simp [exec, unfairBindingExec, hused₁]
        · rw [hlogGe2 j (by omega)] at hu; cases hu
  have hresp : RespectsValidator (reserveUseValidator obj) exec := by
    rw [respectsValidator_iff]
    intro j entry hj
    by_cases h0 : j = 0
    · subst h0; rw [hlog0] at hj; cases hj
      rw [LogEntry.toCommand_committedReserve, reserveUseValidator_reserve_iff]
      exact ⟨by simpa [exec, unfairBindingExec] using hvB, by simp⟩
    · by_cases h1 : j = 1
      · subst h1; rw [hlog1] at hj; cases hj
        rw [LogEntry.toCommand_executedUse, reserveUseValidator_use_iff,
          Execution.hasReservedFact_prefixLog_iff]
        exact ⟨0, by omega, eB, hlog0⟩
      · rw [hlogGe2 j (by omega)] at hj; cases hj
  have hsafe : AuthorizationSafety obj exec :=
    authorizationSafety_of_reservationRule hobj (hasReservationRule_reserveUseValidator obj) hresp
  have hbft : PostGSTBFTLiveness (reserveUseValidator obj) exec := by
    rw [postGSTBFTLiveness_iff]
    intro target j₀ _ hcond
    by_cases hdone : ∃ i < max j₀ 2, ∃ entry, exec.log i = some entry ∧ target entry.toCommand
    · rcases hdone with ⟨i, _, entry, hi, htgt⟩
      exact ⟨i, entry, hi, htgt⟩
    · push Not at hdone
      obtain ⟨cmd, htgt, hrecv, hval⟩ := hcond (max j₀ 2) (Nat.le_max_left _ _) hdone
      rw [receivedByAllCorrect_iff] at hrecv
      obtain ⟨p, hp⟩ := cfg.exists_correct
      obtain ⟨t, ht⟩ := hrecv p hp
      simp only [exec, unfairBindingExec] at ht
      split_ifs at ht with hc1 hc2 hc3 hc4
      · subst hc1
        rw [reserveUseValidator_reserve_iff] at hval
        exfalso; apply hval.2
        rw [Execution.hasConflictingReservedFact_prefixLog_iff]
        exact ⟨0, by omega, b, eB, hobj.conflict_symm r a b hconf, hlog0⟩
      · subst hc2
        exact False.elim (hdone 0 (by omega) _ hlog0 htgt)
      · subst hc3
        rw [reserveUseValidator_use_iff, Execution.hasReservedFact_prefixLog_iff] at hval
        rcases hval with ⟨i, _, e', hi⟩
        by_cases h0 : i = 0
        · subst h0; rw [hlog0] at hi; cases hi; exact False.elim (hab rfl)
        · by_cases h1 : i = 1
          · subst h1; rw [hlog1] at hi; cases hi
          · rw [hlogGe2 i (by omega)] at hi; cases hi
      · subst hc4
        exact False.elim (hdone 1 (by omega) _ hlog1 htgt)
  have hfirst : IsFirstArrivingPriority obj .reserve exec r a := by
    rw [isFirstArrivingPriority_iff]
    refine ⟨.reserve r a eA, (Command.isPriorityFor_reserve_iff).mpr ⟨rfl, rfl, rfl⟩,
      (receivedByAllCorrect_iff _ _).mpr fun p _ ↦ ⟨0, hrecvRA p⟩, ?_⟩
    intro y hcy cmdB hprioB
    rw [strictlyReceivedBefore_iff]
    intro p _
    refine ⟨0, hrecvRA p, fun q _ t₂ ht₂ ↦ ?_⟩
    simp only [exec, unfairBindingExec] at ht₂
    split_ifs at ht₂ with hc1 hc2 hc3 hc4
    · subst hc1
      rw [Command.isPriorityFor_reserve_iff] at hprioB
      rcases hprioB with ⟨_, _, hya⟩
      subst hya
      exact False.elim (hobj.conflict_irrefl r a hcy)
    · cases ht₂; omega
    · subst hc3
      exact False.elim (Command.not_isPriorityFor_use .reserve _ _ _ _ hprioB)
    · subst hc4
      exact False.elim (Command.not_isPriorityFor_use .reserve _ _ _ _ hprioB)
  have hready : HonestClientReady obj exec r a := by
    refine ⟨?_, (receivedByAllCorrect_iff _ _).mpr fun p _ ↦ ⟨2, hrecvUA p⟩⟩
    intro j _ _ hnoConf
    by_cases h0 : j = 0
    · subst h0
      exact ⟨eA, (receivedByAllCorrect_iff _ _).mpr fun p _ ↦ ⟨0, hrecvRA p⟩,
        by simpa [exec, unfairBindingExec] using hvA⟩
    · exfalso; apply hnoConf
      rw [Execution.hasConflictingReservedFact_prefixLog_iff]
      exact ⟨0, by omega, b, eB, hobj.conflict_symm r a b hconf, hlog0⟩
  have hnotFair : ¬ FairCommitOrder obj .reserve exec := by
    rw [fairCommitOrder_iff]
    intro hfair
    have hfirst' := hfirst
    rw [isFirstArrivingPriority_iff] at hfirst'
    rcases hfirst' with ⟨cmdA, hprioA, _, hbef⟩
    obtain ⟨jA, hjA, _⟩ :=
      hfair r a b cmdA hconf hprioA (hbef b hconf) 0 (.committedReserve r b eB) hlog0
        ((LogEntry.isPriorityCommitFor_reserve_iff).mpr ⟨rfl, rfl, rfl⟩)
    omega
  have hnotLive : ¬ FirstArrivalLiveness obj .reserve exec :=
    fairOrder_necessary_for_firstArrivalLiveness hobj (hasReservationRule_reserveUseValidator obj)
      hresp hsafe hconf hfirst hready hlog0 (fun i hi ↦ by omega)
  exact ⟨(unfairBindingReserveProtocol_admissible_iff obj exec).mpr ⟨hwf, hresp, hbft⟩,
    hsafe, hfirst, hready, hnotFair, hnotLive⟩

/-! ### Lemma 2: Historical attestations are insufficient -/

/-- Evidence-locality prefix invariance for historical claims (`main.tex:228, 262`):
a prefix containing only `committedClaim` entries leaves `reserve(r, b, eB)` valid under
`reserveUseValidator` whenever `eB` is current-valid against `cCur`. -/
theorem claim_prefix_preserves_reserve_validity {S C R A E : Type*}
    (obj : AuthObject S C R A E) (K : Set C) (cCur c₁ c₂ : C) (r r₁ r₂ : R)
    (a₁ a₂ b : A) (e₁ e₂ eB : E) (hvB : obj.vAuth cCur r b eB = true) :
    reserveUseValidator obj
      [some (.committedClaim c₁ r₁ a₁ e₁), some (.committedClaim c₂ r₂ a₂ e₂)]
      K cCur (.reserve r b eB) := by
  rw [reserveUseValidator_reserve_iff]
  refine ⟨hvB, ?_⟩
  apply not_hasConflictingReservedFact_of_claims_only
  intro entry hmem
  simp only [List.mem_cons, Option.some.injEq, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl <;> rfl

/-- Core dilemma of Lemma 2 (, `main.tex:262`):
in any claim-priority execution where `a` is first-arriving and ready, `a #_r b`, and `b`
executes (e.g., via a Byzantine leader ordering `reserve(r, b, eB)` and `use(r, b)` after the
fairly ordered historical claims), NO continuation can satisfy both authorization safety and
first-arrival liveness. -/
theorem historical_attestations_dilemma {S C R A E Replica : Type*} [Fintype Replica]
    {obj : AuthObject S C R A E} {exec : Execution S C R A E Replica}
    {r : R} {a b : A} (hconf : obj.conflict r a b)
    (hfirst : IsFirstArrivingPriority obj .claim exec r a)
    (hready : HonestClientReady obj exec r a)
    (hexecB : exec.executes r b) :
    ¬ (AuthorizationSafety obj exec ∧ FirstArrivalLiveness obj .claim exec) := by
  rintro ⟨hsafe, hlive⟩
  rw [firstArrivalLiveness_iff] at hlive
  exact hsafe.no_conflicting_uses r a b hconf ⟨hlive r a hfirst hready, hexecB⟩

/-- Concrete claim-priority execution matching Figure 1(b) (`main.tex:144-156, 261-263`):
`claim(c₀, r, a, eA)` commits fairly before `claim(c₀, r, b, eB)` at slots `0, 1`, yet because
historical claims add no public conflict fact and do not advance `c₀`, a Byzantine leader validly
orders `reserve(r, b, eB)` at slot `2` and `use(r, b)` at slot `3`. -/
noncomputable def fairClaimAttackExec {S C R A E Replica : Type*} [Fintype Replica]
    (cfg : ByzantineCluster Replica) (s₀ s₁ : S) (c₀ c₁ : C) (r : R) (a b : A) (eA eB : E) :
    Execution S C R A E Replica := by
  classical
  exact
    { cluster := cfg
      gst := 0
      recvTime := fun _ cmd ↦
        if cmd = .claim c₀ r a eA then some 0
        else if cmd = .claim c₀ r b eB then some 1
        else if cmd = .reserve r a eA then some 2
        else if cmd = .reserve r b eB then some 3
        else if cmd = .use r a then some 4
        else if cmd = .use r b then some 5
        else none
      policyState := fun j ↦ if j < 4 then s₀ else s₁
      currentCommit := fun j ↦ if j < 4 then c₀ else c₁
      knownCommits := fun j ↦ if j < 4 then {c₀} else {c₀, c₁}
      log := fun j ↦
        if j = 0 then some (.committedClaim c₀ r a eA)
        else if j = 1 then some (.committedClaim c₀ r b eB)
        else if j = 2 then some (.committedReserve r b eB)
        else if j = 3 then some (.executedUse r b)
        else none }

/-- Concrete double-spend horn of Lemma 2 (`main.tex:262`):
if `a` is also accepted after `[claim(a), claim(b), reserve(b), use(b)]`, first-arrival liveness
holds for `a` but authorization safety is violated (`a #_r b` both execute). -/
noncomputable def fairClaimDoubleSpendExec {S C R A E Replica : Type*} [Fintype Replica]
    (cfg : ByzantineCluster Replica) (s₀ s₁ : S) (c₀ c₁ : C) (r : R) (a b : A) (eA eB : E) :
    Execution S C R A E Replica := by
  classical
  exact
    { cluster := cfg
      gst := 0
      recvTime := fun _ cmd ↦
        if cmd = .claim c₀ r a eA then some 0
        else if cmd = .claim c₀ r b eB then some 1
        else if cmd = .reserve r a eA then some 2
        else if cmd = .reserve r b eB then some 3
        else if cmd = .use r a then some 4
        else if cmd = .use r b then some 5
        else none
      policyState := fun j ↦ if j < 4 then s₀ else s₁
      currentCommit := fun j ↦ if j < 4 then c₀ else c₁
      knownCommits := fun j ↦ if j < 4 then {c₀} else {c₀, c₁}
      log := fun j ↦
        if j = 0 then some (.committedClaim c₀ r a eA)
        else if j = 1 then some (.committedClaim c₀ r b eB)
        else if j = 2 then some (.committedReserve r b eB)
        else if j = 3 then some (.executedUse r b)
        else if j = 4 then some (.committedReserve r a eA)
        else if j = 5 then some (.executedUse r a)
        else none }

/-- Claim-priority baseline protocol (`main.tex:219, 256-263`): fair commit order is enforced on
historical `claim` commands, while committed claims neither record a public conflict fact nor
constrain the order of later conflicting reservations. -/
def fairClaimBaselineProtocol {S C R A E Replica : Type*} [Fintype Replica]
    (obj : AuthObject S C R A E) : ValidatedSMRProtocol S C R A E Replica where
  priorityKind := .claim
  validator := reserveUseValidator obj
  Admissible exec :=
    exec.WellFormed obj ∧
    RespectsValidator (reserveUseValidator obj) exec ∧
    FairCommitOrder obj .claim exec ∧
    PostGSTBFTLiveness (reserveUseValidator obj) exec

/-- Priority command class of `fairClaimBaselineProtocol`. -/
@[simp]
theorem fairClaimBaselineProtocol_priorityKind {S C R A E Replica : Type*} [Fintype Replica]
    (obj : AuthObject S C R A E) :
    (fairClaimBaselineProtocol (Replica := Replica) obj).priorityKind = .claim := by
  simp [fairClaimBaselineProtocol]

/-- Validator of `fairClaimBaselineProtocol`. -/
@[simp]
theorem fairClaimBaselineProtocol_validator {S C R A E Replica : Type*} [Fintype Replica]
    (obj : AuthObject S C R A E) :
    (fairClaimBaselineProtocol (Replica := Replica) obj).validator = reserveUseValidator obj := by
  simp [fairClaimBaselineProtocol]

/-- Characterization of admissibility in `fairClaimBaselineProtocol`. -/
theorem fairClaimBaselineProtocol_admissible_iff {S C R A E Replica : Type*} [Fintype Replica]
    (obj : AuthObject S C R A E) (exec : Execution S C R A E Replica) :
    (fairClaimBaselineProtocol obj).Admissible exec ↔
      exec.WellFormed obj ∧
      RespectsValidator (reserveUseValidator obj) exec ∧
      FairCommitOrder obj .claim exec ∧
      PostGSTBFTLiveness (reserveUseValidator obj) exec := Iff.rfl

/-- All properties of the Figure 1(b) execution `fairClaimAttackExec`: it is admissible in
`fairClaimBaselineProtocol` (well-formed, respects `reserveUseValidator`, satisfies fair commit
order on `claim`, post-GST BFT liveness, and authorization safety), yet fails first-arrival
liveness for `a`. -/
theorem fairClaimAttackExec_properties {S C R A E Replica : Type*} [Fintype Replica]
    {obj : AuthObject S C R A E} (hobj : IsOneShotHiddenStateAuth obj)
    (cfg : ByzantineCluster Replica) {s₀ s₁ : S} {c₀ c₁ : C} {r : R} {a b : A} {eA eB : E}
    (hbind₀ : obj.binds c₀ s₀) (hfree₀ : obj.resourceState s₀ = .free)
    (hbind₁ : obj.binds c₁ s₁) (hused₁ : obj.resourceState s₁ = .used)
    (hconf : obj.conflict r a b)
    (hvA : obj.vAuth c₀ r a eA = true) (hvB : obj.vAuth c₀ r b eB = true) :
    let exec := fairClaimAttackExec cfg s₀ s₁ c₀ c₁ r a b eA eB
    (fairClaimBaselineProtocol obj).Admissible exec ∧
    AuthorizationSafety obj exec ∧
    IsFirstArrivingPriority obj .claim exec r a ∧
    HonestClientReady obj exec r a ∧
    exec.executes r b ∧
    ¬ FirstArrivalLiveness obj .claim exec := by
  classical
  dsimp only
  set exec := fairClaimAttackExec cfg s₀ s₁ c₀ c₁ r a b eA eB
  have hab : a ≠ b := fun h ↦ by subst h; exact hobj.conflict_irrefl r a hconf
  have hlog0 : exec.log 0 = some (.committedClaim c₀ r a eA) := by
    simp [exec, fairClaimAttackExec]
  have hlog1 : exec.log 1 = some (.committedClaim c₀ r b eB) := by
    simp [exec, fairClaimAttackExec]
  have hlog2 : exec.log 2 = some (.committedReserve r b eB) := by
    simp [exec, fairClaimAttackExec]
  have hlog3 : exec.log 3 = some (.executedUse r b) := by
    simp [exec, fairClaimAttackExec]
  have hlogGe4 : ∀ j, 4 ≤ j → exec.log j = none := by
    intro j hj
    have h0 : j ≠ 0 := by omega
    have h1 : j ≠ 1 := by omega
    have h2 : j ≠ 2 := by omega
    have h3 : j ≠ 3 := by omega
    simp [exec, fairClaimAttackExec, h0, h1, h2, h3]
  have hrecvCA : ∀ p, exec.recvTime p (.claim c₀ r a eA) = some 0 := by
    intro p; simp [exec, fairClaimAttackExec]
  have hrecvCB : ∀ p, exec.recvTime p (.claim c₀ r b eB) = some 1 := by
    intro p
    have hne : (Command.claim c₀ r b eB) ≠ .claim c₀ r a eA := by
      intro h; exact hab (Command.claim.inj h).2.2.1.symm
    simp [exec, fairClaimAttackExec, hne]
  have hrecvRA : ∀ p, exec.recvTime p (.reserve r a eA) = some 2 := by
    intro p; simp [exec, fairClaimAttackExec]
  have hrecvUA : ∀ p, exec.recvTime p (.use r a) = some 4 := by
    intro p; simp [exec, fairClaimAttackExec]
  have hwf : exec.WellFormed obj := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j; simp only [exec, fairClaimAttackExec]; split_ifs <;> assumption
    · intro j; simp only [exec, fairClaimAttackExec]; split_ifs <;> simp
    · intro i j hij c hc
      simp only [exec, fairClaimAttackExec] at hc ⊢
      by_cases hi : i < 4
      · simp only [hi, ↓reduceIte, Set.mem_singleton_iff] at hc
        by_cases hj : j < 4 <;> simp [hj, hc]
      · have hj : ¬ j < 4 := by omega
        simp only [hi, hj, ↓reduceIte] at hc ⊢
        exact hc
    · intro j hj
      simp only [exec, fairClaimAttackExec] at hj ⊢
      split_ifs with h1
      · by_cases h0 : j < 4
        · simp only [h0, ↓reduceIte] at hj; rw [hfree₀] at hj; cases hj
        · omega
      · exact hused₁
    · intro j c r' a' e' hcl
      by_cases h0 : j = 0
      · subst h0; simp [exec, fairClaimAttackExec]
      · by_cases h1 : j = 1
        · subst h1; simp [exec, fairClaimAttackExec]
        · by_cases h2 : j = 2
          · subst h2; rw [hlog2] at hcl; cases hcl
          · by_cases h3 : j = 3
            · subst h3; rw [hlog3] at hcl; cases hcl
            · rw [hlogGe4 j (by omega)] at hcl; cases hcl
    · intro j r' a' hu
      by_cases h0 : j = 0
      · subst h0; rw [hlog0] at hu; cases hu
      · by_cases h1 : j = 1
        · subst h1; rw [hlog1] at hu; cases hu
        · by_cases h2 : j = 2
          · subst h2; rw [hlog2] at hu; cases hu
          · by_cases h3 : j = 3
            · subst h3; simp [exec, fairClaimAttackExec, hused₁]
            · rw [hlogGe4 j (by omega)] at hu; cases hu
  have hresp : RespectsValidator (reserveUseValidator obj) exec := by
    rw [respectsValidator_iff]
    intro j entry hj
    by_cases h0 : j = 0
    · subst h0; rw [hlog0] at hj; cases hj
      rw [LogEntry.toCommand_committedClaim, reserveUseValidator_claim_iff]
      exact ⟨by simp [exec, fairClaimAttackExec], hvA⟩
    · by_cases h1 : j = 1
      · subst h1; rw [hlog1] at hj; cases hj
        rw [LogEntry.toCommand_committedClaim, reserveUseValidator_claim_iff]
        exact ⟨by simp [exec, fairClaimAttackExec], hvB⟩
      · by_cases h2 : j = 2
        · subst h2; rw [hlog2] at hj; cases hj
          rw [LogEntry.toCommand_committedReserve, reserveUseValidator_reserve_iff]
          refine ⟨by simpa [exec, fairClaimAttackExec] using hvB, ?_⟩
          rw [Execution.hasConflictingReservedFact_prefixLog_iff]
          rintro ⟨i, hi, x, e', _, hli⟩
          have hi01 : i = 0 ∨ i = 1 := by omega
          rcases hi01 with rfl | rfl
          · rw [hlog0] at hli; cases hli
          · rw [hlog1] at hli; cases hli
        · by_cases h3 : j = 3
          · subst h3; rw [hlog3] at hj; cases hj
            rw [LogEntry.toCommand_executedUse, reserveUseValidator_use_iff,
              Execution.hasReservedFact_prefixLog_iff]
            exact ⟨2, by omega, eB, hlog2⟩
          · rw [hlogGe4 j (by omega)] at hj; cases hj
  have hfair : FairCommitOrder obj .claim exec := by
    rw [fairCommitOrder_iff]
    intro r' x y cmdX _ hprioX hbef jY entryY hlogY hprioY
    by_cases h0 : jY = 0
    · subst h0; rw [hlog0] at hlogY; cases hlogY
      rw [LogEntry.isPriorityCommitFor_claim_iff] at hprioY
      rcases hprioY with ⟨_, rfl, rfl⟩
      obtain ⟨p, hp⟩ := cfg.exists_correct
      have hsb := hbef (.claim c₀ r a eA) ((Command.isPriorityFor_claim_iff).mpr ⟨rfl, rfl, rfl⟩)
      rw [strictlyReceivedBefore_iff] at hsb
      obtain ⟨tX, _, hlt⟩ := hsb p hp
      have hlt0 := hlt p hp 0 (hrecvCA p)
      omega
    · by_cases h1 : jY = 1
      · subst h1; rw [hlog1] at hlogY; cases hlogY
        rw [LogEntry.isPriorityCommitFor_claim_iff] at hprioY
        rcases hprioY with ⟨_, rfl, rfl⟩
        obtain ⟨p, hp⟩ := cfg.exists_correct
        have hsb := hbef (.claim c₀ r b eB)
          ((Command.isPriorityFor_claim_iff).mpr ⟨rfl, rfl, rfl⟩)
        rw [strictlyReceivedBefore_iff] at hsb
        obtain ⟨tX, htX, hlt⟩ := hsb p hp
        have hlt1 := hlt p hp 1 (hrecvCB p)
        have htX0 : tX = 0 := by omega
        subst htX0
        simp only [exec, fairClaimAttackExec] at htX
        split_ifs at htX with hc1 hc2 hc3 hc4 hc5 hc6
        · subst hc1
          rw [Command.isPriorityFor_claim_iff] at hprioX
          rcases hprioX with ⟨_, _, rfl⟩
          exact ⟨0, by omega, .committedClaim c₀ r a eA, hlog0,
            (LogEntry.isPriorityCommitFor_claim_iff).mpr ⟨rfl, rfl, rfl⟩⟩
        · cases htX
        · cases htX
        · cases htX
        · cases htX
        · cases htX
      · by_cases h2 : jY = 2
        · subst h2; rw [hlog2] at hlogY; cases hlogY
          rw [LogEntry.isPriorityCommitFor_reserve_iff] at hprioY
          cases hprioY.1
        · by_cases h3 : jY = 3
          · subst h3; rw [hlog3] at hlogY; cases hlogY
            exact False.elim (LogEntry.not_isPriorityCommitFor_use .claim _ _ _ _ hprioY)
          · rw [hlogGe4 jY (by omega)] at hlogY; cases hlogY
  have hbft : PostGSTBFTLiveness (reserveUseValidator obj) exec := by
    rw [postGSTBFTLiveness_iff]
    intro target j₀ _ hcond
    by_cases hdone : ∃ i < max j₀ 4, ∃ entry, exec.log i = some entry ∧ target entry.toCommand
    · rcases hdone with ⟨i, _, entry, hi, htgt⟩
      exact ⟨i, entry, hi, htgt⟩
    · push Not at hdone
      obtain ⟨cmd, htgt, hrecv, hval⟩ := hcond (max j₀ 4) (Nat.le_max_left _ _) hdone
      rw [receivedByAllCorrect_iff] at hrecv
      obtain ⟨p, hp⟩ := cfg.exists_correct
      obtain ⟨t, ht⟩ := hrecv p hp
      simp only [exec, fairClaimAttackExec] at ht
      split_ifs at ht with hc1 hc2 hc3 hc4 hc5 hc6
      · subst hc1; exact False.elim (hdone 0 (by omega) _ hlog0 htgt)
      · subst hc2; exact False.elim (hdone 1 (by omega) _ hlog1 htgt)
      · subst hc3
        rw [reserveUseValidator_reserve_iff] at hval
        exfalso; apply hval.2
        rw [Execution.hasConflictingReservedFact_prefixLog_iff]
        exact ⟨2, by omega, b, eB, hobj.conflict_symm r a b hconf, hlog2⟩
      · subst hc4; exact False.elim (hdone 2 (by omega) _ hlog2 htgt)
      · subst hc5
        rw [reserveUseValidator_use_iff, Execution.hasReservedFact_prefixLog_iff] at hval
        rcases hval with ⟨i, _, e', hi⟩
        by_cases h0 : i = 0
        · subst h0; rw [hlog0] at hi; cases hi
        · by_cases h1 : i = 1
          · subst h1; rw [hlog1] at hi; cases hi
          · by_cases h2 : i = 2
            · subst h2; rw [hlog2] at hi; cases hi; exact False.elim (hab rfl)
            · by_cases h3 : i = 3
              · subst h3; rw [hlog3] at hi; cases hi
              · rw [hlogGe4 i (by omega)] at hi; cases hi
      · subst hc6; exact False.elim (hdone 3 (by omega) _ hlog3 htgt)
  have hsafe : AuthorizationSafety obj exec :=
    authorizationSafety_of_reservationRule hobj (hasReservationRule_reserveUseValidator obj) hresp
  have hfirst : IsFirstArrivingPriority obj .claim exec r a := by
    rw [isFirstArrivingPriority_iff]
    refine ⟨.claim c₀ r a eA, (Command.isPriorityFor_claim_iff).mpr ⟨rfl, rfl, rfl⟩,
      (receivedByAllCorrect_iff _ _).mpr fun p _ ↦ ⟨0, hrecvCA p⟩, ?_⟩
    intro y hcy cmdB hprioB
    rw [strictlyReceivedBefore_iff]
    intro p _
    refine ⟨0, hrecvCA p, fun q _ t₂ ht₂ ↦ ?_⟩
    simp only [exec, fairClaimAttackExec] at ht₂
    split_ifs at ht₂ with hc1 hc2 hc3 hc4 hc5 hc6
    · subst hc1
      rw [Command.isPriorityFor_claim_iff] at hprioB
      rcases hprioB with ⟨_, _, hya⟩
      subst hya
      exact False.elim (hobj.conflict_irrefl r a hcy)
    · cases ht₂; omega
    · subst hc3
      rw [Command.isPriorityFor_reserve_iff] at hprioB
      cases hprioB.1
    · subst hc4
      rw [Command.isPriorityFor_reserve_iff] at hprioB
      cases hprioB.1
    · subst hc5
      exact False.elim (Command.not_isPriorityFor_use .claim _ _ _ _ hprioB)
    · subst hc6
      exact False.elim (Command.not_isPriorityFor_use .claim _ _ _ _ hprioB)
  have hready : HonestClientReady obj exec r a := by
    refine ⟨?_, (receivedByAllCorrect_iff _ _).mpr fun p _ ↦ ⟨4, hrecvUA p⟩⟩
    intro j _ _ hnoConf
    by_cases hlt : j ≤ 2
    · exact ⟨eA, (receivedByAllCorrect_iff _ _).mpr fun p _ ↦ ⟨2, hrecvRA p⟩, by
        have hlt4 : j < 4 := by omega
        simpa [exec, fairClaimAttackExec, hlt4] using hvA⟩
    · exfalso; apply hnoConf
      rw [Execution.hasConflictingReservedFact_prefixLog_iff]
      exact ⟨2, by omega, b, eB, hobj.conflict_symm r a b hconf, hlog2⟩
  have hexecB : exec.executes r b := (Execution.executes_iff exec r b).mpr ⟨3, hlog3⟩
  have hnotLive : ¬ FirstArrivalLiveness obj .claim exec := fun hlive ↦
    historical_attestations_dilemma hconf hfirst hready hexecB ⟨hsafe, hlive⟩
  exact ⟨(fairClaimBaselineProtocol_admissible_iff obj exec).mpr ⟨hwf, hresp, hfair, hbft⟩,
    hsafe, hfirst, hready, hexecB, hnotLive⟩

/-- Double-spend horn of Lemma 2 (`main.tex:262`): if `a` also executes after `b` in
`fairClaimDoubleSpendExec`, both `a` and `b` execute and authorization safety is violated. -/
theorem fairClaimDoubleSpendExec_violates_safety {S C R A E Replica : Type*} [Fintype Replica]
    (cfg : ByzantineCluster Replica) {obj : AuthObject S C R A E}
    {s₀ s₁ : S} {c₀ c₁ : C} {r : R} {a b : A} {eA eB : E}
    (hconf : obj.conflict r a b) :
    let exec := fairClaimDoubleSpendExec cfg s₀ s₁ c₀ c₁ r a b eA eB
    exec.executes r a ∧ exec.executes r b ∧ ¬ AuthorizationSafety obj exec := by
  dsimp only
  set exec := fairClaimDoubleSpendExec cfg s₀ s₁ c₀ c₁ r a b eA eB
  have hA : exec.executes r a :=
    (Execution.executes_iff exec r a).mpr ⟨5, by simp [exec, fairClaimDoubleSpendExec]⟩
  have hB : exec.executes r b :=
    (Execution.executes_iff exec r b).mpr ⟨3, by simp [exec, fairClaimDoubleSpendExec]⟩
  exact ⟨hA, hB, fun hsafe ↦ hsafe.no_conflicting_uses r a b hconf ⟨hA, hB⟩⟩

/-- **Lemma 2 (Historical attestations are insufficient, ,
`main.tex:256-263`)**:
(1) The claim-priority baseline `fairClaimBaselineProtocol` enforces fair commit order on
historical `claim` commands and obeys `reserveUseValidator` and post-GST BFT liveness on every
admissible execution, yet violates binding validity and cannot simultaneously satisfy
authorization safety and first-arrival liveness on any contended resource.
(2) More generally, any claim-priority protocol admitting an execution in which a Byzantine leader
orders a conflicting `use(r, b)` after `a`'s first-arriving ready `claim` cannot satisfy both
authorization safety and first-arrival liveness. -/
theorem historical_attestations_insufficient {S C R A E Replica : Type*} [Fintype Replica]
    {obj : AuthObject S C R A E} (hobj : IsOneShotHiddenStateAuth obj)
    (cfg : ByzantineCluster Replica) {r : R} (hcont : HasContendedUnit obj r) :
    (fairClaimBaselineProtocol (Replica := Replica) obj).IsSound obj ∧
    HasReservationRule obj (fairClaimBaselineProtocol (Replica := Replica) obj).validator ∧
    (fairClaimBaselineProtocol (Replica := Replica) obj).HasFairCommitOrder obj ∧
    ¬ (fairClaimBaselineProtocol (Replica := Replica) obj).HasBindingValidity obj ∧
    ¬ ((fairClaimBaselineProtocol (Replica := Replica) obj).HasAuthorizationSafety obj ∧
        (fairClaimBaselineProtocol (Replica := Replica) obj).HasFirstArrivalLiveness obj) ∧
    (∀ proto : ValidatedSMRProtocol S C R A E Replica,
      proto.priorityKind = .claim →
      (∃ exec a b, proto.Admissible exec ∧ obj.conflict r a b ∧
        IsFirstArrivingPriority obj .claim exec r a ∧
        HonestClientReady obj exec r a ∧
        exec.executes r b) →
      ¬ (proto.HasAuthorizationSafety obj ∧ proto.HasFirstArrivalLiveness obj)) := by
  rw [hasContendedUnit_iff] at hcont
  rcases hcont with ⟨s₀, c₀, s₁, c₁, a, b, hbind₀, hfree₀, hbind₁, hused₁, hconf, hpolA, hpolB⟩
  obtain ⟨eA, hvA⟩ := hobj.vAuth_complete c₀ s₀ r a hbind₀ hpolA
  obtain ⟨eB, hvB⟩ := hobj.vAuth_complete c₀ s₀ r b hbind₀ hpolB
  have hattack := fairClaimAttackExec_properties hobj cfg hbind₀ hfree₀ hbind₁ hused₁ hconf hvA hvB
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ValidatedSMRProtocol.isSound_iff]
    intro exec hadm
    rw [fairClaimBaselineProtocol_admissible_iff] at hadm
    exact ⟨hadm.1, hadm.2.1⟩
  · simpa [fairClaimBaselineProtocol_validator] using hasReservationRule_reserveUseValidator obj
  · rw [ValidatedSMRProtocol.hasFairCommitOrder_iff]
    intro exec hadm
    rw [fairClaimBaselineProtocol_admissible_iff] at hadm
    simpa [fairClaimBaselineProtocol_priorityKind] using hadm.2.2.1
  · rw [ValidatedSMRProtocol.hasBindingValidity_iff]
    intro hbind
    have hfact := hbind.records_conflict_fact [some (.committedClaim c₀ r a eA)] r a
      (.committedClaim c₀ r a eA) (by simp)
      (by simpa [fairClaimBaselineProtocol_priorityKind] using
        (LogEntry.isPriorityCommitFor_claim_iff (C := C) (R := R) (A := A) (E := E)
          (kind := .claim)).mpr ⟨rfl, rfl, rfl⟩)
    exact not_hasReservedFact_of_claims_only (fun entry hmem ↦ by
      simp only [List.mem_singleton, Option.some.injEq] at hmem
      subst hmem; rfl) r a hfact
  · rintro ⟨hsafe, hlive⟩
    rw [ValidatedSMRProtocol.hasFirstArrivalLiveness_iff] at hlive
    have hliveExec : FirstArrivalLiveness obj .claim
        (fairClaimAttackExec cfg s₀ s₁ c₀ c₁ r a b eA eB) := by
      simpa [fairClaimBaselineProtocol_priorityKind] using hlive _ hattack.1
    exact hattack.2.2.2.2.2 hliveExec
  · intro proto hkind ⟨exec, a', b', hadm, hconf', hfirst', hready', hexecB'⟩ ⟨hsafe, hlive⟩
    rw [ValidatedSMRProtocol.hasAuthorizationSafety_iff] at hsafe
    rw [ValidatedSMRProtocol.hasFirstArrivalLiveness_iff] at hlive
    have hliveExec : FirstArrivalLiveness obj .claim exec := by
      simpa [hkind] using hlive exec hadm
    exact historical_attestations_dilemma hconf' hfirst' hready' hexecB'
      ⟨hsafe exec hadm, hliveExec⟩

/-! ### Observation: Orthogonality (`main.tex:265-267`) -/

/-- **Observation (Orthogonality, `main.tex:265-267`)**:
Fair commit order and binding validity are logically independent obligations:
1. `unfairBindingReserveProtocol` satisfies binding validity and authorization safety but fails
   fair commit order and first-arrival liveness (a later-arriving reservation can bind first).
2. `fairClaimBaselineProtocol` satisfies fair commit order on its priority command (`claim`) but
   fails binding validity and cannot simultaneously achieve authorization safety and first-arrival
   liveness. -/
theorem fairOrder_bindingValidity_independent {S C R A E Replica : Type*} [Fintype Replica]
    {obj : AuthObject S C R A E} (hobj : IsOneShotHiddenStateAuth obj)
    (cfg : ByzantineCluster Replica) {r : R} (hcont : HasContendedUnit obj r) :
    (∃ P₁ : ValidatedSMRProtocol S C R A E Replica,
      P₁.IsSound obj ∧
      HasReservationRule obj P₁.validator ∧
      P₁.HasBindingValidity obj ∧
      P₁.HasAuthorizationSafety obj ∧
      ¬ P₁.HasFairCommitOrder obj ∧
      ¬ P₁.HasFirstArrivalLiveness obj) ∧
    (∃ P₂ : ValidatedSMRProtocol S C R A E Replica,
      P₂.IsSound obj ∧
      HasReservationRule obj P₂.validator ∧
      P₂.HasFairCommitOrder obj ∧
      ¬ P₂.HasBindingValidity obj ∧
      ¬ (P₂.HasAuthorizationSafety obj ∧ P₂.HasFirstArrivalLiveness obj)) := by
  have hlem2 := historical_attestations_insufficient hobj cfg hcont
  rw [hasContendedUnit_iff] at hcont
  rcases hcont with ⟨s₀, c₀, s₁, c₁, a, b, hbind₀, hfree₀, hbind₁, hused₁, hconf, hpolA, hpolB⟩
  obtain ⟨eA, hvA⟩ := hobj.vAuth_complete c₀ s₀ r a hbind₀ hpolA
  obtain ⟨eB, hvB⟩ := hobj.vAuth_complete c₀ s₀ r b hbind₀ hpolB
  have hunfair := unfairBindingExec_properties hobj cfg hbind₀ hfree₀ hbind₁ hused₁ hconf hvA hvB
  constructor
  · refine ⟨unfairBindingReserveProtocol obj, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [ValidatedSMRProtocol.isSound_iff]
      intro exec hadm
      rw [unfairBindingReserveProtocol_admissible_iff] at hadm
      exact ⟨hadm.1, hadm.2.1⟩
    · simpa [unfairBindingReserveProtocol_validator] using
        hasReservationRule_reserveUseValidator obj
    · rw [ValidatedSMRProtocol.hasBindingValidity_iff]
      simpa [unfairBindingReserveProtocol_priorityKind,
        unfairBindingReserveProtocol_validator] using
        bindingValidity_reserveUseValidator (obj := obj)
    · rw [ValidatedSMRProtocol.hasAuthorizationSafety_iff]
      intro exec hadm
      rw [unfairBindingReserveProtocol_admissible_iff] at hadm
      exact authorizationSafety_of_reservationRule hobj
        (hasReservationRule_reserveUseValidator obj) hadm.2.1
    · rw [ValidatedSMRProtocol.hasFairCommitOrder_iff]
      intro hfair
      have hfairExec := hfair _ hunfair.1
      rw [unfairBindingReserveProtocol_priorityKind] at hfairExec
      exact hunfair.2.2.2.2.1 hfairExec
    · rw [ValidatedSMRProtocol.hasFirstArrivalLiveness_iff]
      intro hlive
      have hliveExec := hlive _ hunfair.1
      rw [unfairBindingReserveProtocol_priorityKind] at hliveExec
      exact hunfair.2.2.2.2.2 hliveExec
  · exact ⟨fairClaimBaselineProtocol obj, hlem2.1, hlem2.2.1, hlem2.2.2.1,
      hlem2.2.2.2.1, hlem2.2.2.2.2.1⟩

end Papers.arxiv_2608_17349
