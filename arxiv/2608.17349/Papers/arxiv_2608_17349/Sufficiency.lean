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
public import Papers.arxiv_2608_17349.Necessity

/-!
# Sufficiency Construction and One-Resource Characterization

Formalization of Section 4 (`main.tex:269-303`) of `arXiv:2608.17349`:

## Main definitions

- `fairReserveUseProtocol`: the two-phase fair reserve/use protocol composing a fair-ordering
  consensus layer for `reserve` commands with the binding evidence-local predicate
  `reserveUseValidator`.

## Main results

- `fairReserveUse_authorizationSafety`: slot-induction authorization safety of the reserve/use
  construction (, `main.tex:285`).
- `fairReserveUse_firstArrivalLiveness`: two-phase first-arrival liveness combining fair commit
  order, refreshed current-valid evidence, irrevocable prefix binding, and ordinary post-GST BFT
  liveness (, `main.tex:285`).
- `fairReserveUse_protocol_safe_and_live`: Proposition 2 (,
  `main.tex:271-286`).
- `oneResource_characterization`: Theorem 1 (, `main.tex:291-303`),
  combining Clauses (i), (ii), and (iii) from Lemma 1, Lemma 2, and Proposition 2.
-/

public section

namespace Papers.arxiv_2608_17349

/-! ### Proposition 2: Fair reserve/use -/

/-- The two-phase fair reserve/use protocol (`main.tex:271-289`): reservation commands establish
priority (`priorityKind = .reserve`), external validity is `reserveUseValidator obj`, and
admissible executions satisfy well-formedness, validator soundness, fair commit order for
reservations, and ordinary post-GST BFT liveness. -/
def fairReserveUseProtocol {S C R A E Replica : Type*} [Fintype Replica]
    (obj : AuthObject S C R A E) : ValidatedSMRProtocol S C R A E Replica where
  priorityKind := .reserve
  validator := reserveUseValidator obj
  Admissible exec :=
    exec.WellFormed obj ∧
    RespectsValidator (reserveUseValidator obj) exec ∧
    FairCommitOrder obj .reserve exec ∧
    PostGSTBFTLiveness (reserveUseValidator obj) exec

/-- Priority command class of `fairReserveUseProtocol`. -/
@[simp]
theorem fairReserveUseProtocol_priorityKind {S C R A E Replica : Type*} [Fintype Replica]
    (obj : AuthObject S C R A E) :
    (fairReserveUseProtocol (Replica := Replica) obj).priorityKind = .reserve := by
  simp [fairReserveUseProtocol]

/-- Validator of `fairReserveUseProtocol`. -/
@[simp]
theorem fairReserveUseProtocol_validator {S C R A E Replica : Type*} [Fintype Replica]
    (obj : AuthObject S C R A E) :
    (fairReserveUseProtocol (Replica := Replica) obj).validator = reserveUseValidator obj := by
  simp [fairReserveUseProtocol]

/-- Characterization of admissibility in `fairReserveUseProtocol`. -/
theorem fairReserveUseProtocol_admissible_iff {S C R A E Replica : Type*} [Fintype Replica]
    (obj : AuthObject S C R A E) (exec : Execution S C R A E Replica) :
    (fairReserveUseProtocol obj).Admissible exec ↔
      exec.WellFormed obj ∧
      RespectsValidator (reserveUseValidator obj) exec ∧
      FairCommitOrder obj .reserve exec ∧
      PostGSTBFTLiveness (reserveUseValidator obj) exec := Iff.rfl

/-- *Safety* part of Proposition 2 (, `main.tex:285`):
every execution respecting `reserveUseValidator` satisfies authorization safety (even under
interleaved arrivals without fair commit order). -/
theorem fairReserveUse_authorizationSafety {S C R A E Replica : Type*} [Fintype Replica]
    {obj : AuthObject S C R A E} (hobj : IsOneShotHiddenStateAuth obj)
    {exec : Execution S C R A E Replica}
    (hresp : RespectsValidator (reserveUseValidator obj) exec) :
    AuthorizationSafety obj exec :=
  authorizationSafety_of_reservationRule hobj (hasReservationRule_reserveUseValidator obj) hresp

/-- Under fair commit order for reservations, before a first-arriving reservation for `(r, a)`
commits, no conflicting reservation can appear in the committed prefix `L_{<j}`. -/
theorem fairReserveUse_no_conflicting_before_reserve {S C R A E Replica : Type*} [Fintype Replica]
    {obj : AuthObject S C R A E} (hobj : IsOneShotHiddenStateAuth obj)
    {exec : Execution S C R A E Replica}
    (hfair : FairCommitOrder obj .reserve exec)
    {r : R} {a : A}
    (hfirst : IsFirstArrivingPriority obj .reserve exec r a)
    {j : ℕ}
    (hnoA : ∀ i < j, ∀ e, exec.log i ≠ some (.committedReserve r a e)) :
    ¬ hasConflictingReservedFact obj (exec.prefixLog j) r a := by
  rw [Execution.hasConflictingReservedFact_prefixLog_iff]
  rintro ⟨i, hi, x, eX, hconfXA, hlogX⟩
  rw [isFirstArrivingPriority_iff] at hfirst
  rcases hfirst with ⟨cmdA, hprioA, _, hbef⟩
  rw [fairCommitOrder_iff] at hfair
  have hconfAX : obj.conflict r a x := hobj.conflict_symm r x a hconfXA
  obtain ⟨jA, hjA, entryA, hlogA, hprioEntryA⟩ :=
    hfair r a x cmdA hconfAX hprioA (hbef x hconfAX) i (.committedReserve r x eX) hlogX
      ((LogEntry.isPriorityCommitFor_reserve_iff).mpr ⟨rfl, rfl, rfl⟩)
  cases entryA with
  | committedClaim _ _ _ _ =>
    rw [LogEntry.isPriorityCommitFor_claim_iff] at hprioEntryA
    cases hprioEntryA.1
  | executedUse _ _ =>
    exact False.elim (LogEntry.not_isPriorityCommitFor_use .reserve _ _ _ _ hprioEntryA)
  | committedReserve r' a' eA =>
    rw [LogEntry.isPriorityCommitFor_reserve_iff] at hprioEntryA
    rcases hprioEntryA with ⟨_, rfl, rfl⟩
    exact hnoA jA (Nat.lt_trans hjA hi) eA hlogA

/-- *Liveness* part of Proposition 2 (, `main.tex:285`):
if the reservation-ordering layer satisfies fair commit order and ordinary post-GST BFT liveness
under `reserveUseValidator`, then first-arrival liveness holds. -/
theorem fairReserveUse_firstArrivalLiveness {S C R A E Replica : Type*} [Fintype Replica]
    {obj : AuthObject S C R A E} (hobj : IsOneShotHiddenStateAuth obj)
    {exec : Execution S C R A E Replica}
    (hfair : FairCommitOrder obj .reserve exec)
    (hbft : PostGSTBFTLiveness (reserveUseValidator obj) exec) :
    FirstArrivalLiveness obj .reserve exec := by
  rw [firstArrivalLiveness_iff]
  intro r a hfirst hready
  rw [postGSTBFTLiveness_iff] at hbft
  -- Phase 1: Fair commit order keeps `reserve(r, a, _)` unblocked, so post-GST BFT liveness
  -- commits a reservation for `(r, a)` at some slot `jRes`.
  have hresExists : ∃ jRes entryRes, exec.log jRes = some entryRes ∧
      (∃ e, entryRes.toCommand = .reserve r a e) := by
    apply hbft (fun cmd ↦ ∃ e, cmd = .reserve r a e) exec.gst (le_refl _)
    intro j hj hnoPrev
    have hnoA : ∀ i < j, ∀ e, exec.log i ≠ some (.committedReserve r a e) := by
      intro i hi e hlogi
      exact hnoPrev i hi (.committedReserve r a e) hlogi ⟨e, rfl⟩
    have hnoConf : ¬ hasConflictingReservedFact obj (exec.prefixLog j) r a :=
      fairReserveUse_no_conflicting_before_reserve hobj hfair hfirst hnoA
    obtain ⟨e, hrecv, hv⟩ := hready.refreshed_reserve j hj hnoA hnoConf
    refine ⟨.reserve r a e, ⟨e, rfl⟩, hrecv, ?_⟩
    rw [reserveUseValidator_reserve_iff]
    exact ⟨hv, hnoConf⟩
  rcases hresExists with ⟨jRes, entryRes, hlogRes, eRes, hcmdRes⟩
  have hcommitRes : exec.log jRes = some (.committedReserve r a eRes) := by
    cases entryRes with
    | committedClaim _ _ _ _ => cases hcmdRes
    | executedUse _ _ => cases hcmdRes
    | committedReserve r' a' e' =>
      cases hcmdRes
      exact hlogRes
  -- Phase 2: Once `reserved(r, a)` is in the prefix, it is irrevocable for all slots `> jRes`,
  -- so post-GST BFT liveness orders the follow-up `use(r, a)`.
  have huseExists : ∃ jUse entryUse, exec.log jUse = some entryUse ∧
      entryUse.toCommand = .use r a := by
    apply hbft (fun cmd ↦ cmd = .use r a) (max exec.gst (jRes + 1)) (Nat.le_max_left _ _)
    intro j hj _
    refine ⟨.use r a, rfl, hready.follow_up_use, ?_⟩
    rw [reserveUseValidator_use_iff, Execution.hasReservedFact_prefixLog_iff]
    have hlt : jRes < j := by
      have : jRes + 1 ≤ max exec.gst (jRes + 1) := Nat.le_max_right _ _
      omega
    exact ⟨jRes, hlt, eRes, hcommitRes⟩
  rcases huseExists with ⟨jUse, entryUse, hlogUse, hcmdUse⟩
  rw [Execution.executes_iff]
  cases entryUse with
  | committedClaim _ _ _ _ => cases hcmdUse
  | committedReserve _ _ _ => cases hcmdUse
  | executedUse r' a' =>
    cases hcmdUse
    exact ⟨jUse, hlogUse⟩

/-- **Proposition 2 (Fair reserve/use, , `main.tex:271-286`)**:
Assuming a reservation-ordering layer satisfying fair commit order (and ordinary post-GST BFT
liveness), the reserve/use protocol `fairReserveUseProtocol` is sound, obeys the reservation rule,
enforces fair commit order and binding validity, and satisfies both authorization safety and
first-arrival liveness for the one-shot hidden resource. -/
theorem fairReserveUse_protocol_safe_and_live {S C R A E Replica : Type*} [Fintype Replica]
    {obj : AuthObject S C R A E} (hobj : IsOneShotHiddenStateAuth obj) :
    (fairReserveUseProtocol (Replica := Replica) obj).IsSound obj ∧
    HasReservationRule obj (fairReserveUseProtocol (Replica := Replica) obj).validator ∧
    (fairReserveUseProtocol (Replica := Replica) obj).HasFairCommitOrder obj ∧
    (fairReserveUseProtocol (Replica := Replica) obj).HasBindingValidity obj ∧
    (fairReserveUseProtocol (Replica := Replica) obj).HasAuthorizationSafety obj ∧
    (fairReserveUseProtocol (Replica := Replica) obj).HasFirstArrivalLiveness obj := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ValidatedSMRProtocol.isSound_iff]
    intro exec hadm
    rw [fairReserveUseProtocol_admissible_iff] at hadm
    exact ⟨hadm.1, hadm.2.1⟩
  · simpa [fairReserveUseProtocol_validator] using hasReservationRule_reserveUseValidator obj
  · rw [ValidatedSMRProtocol.hasFairCommitOrder_iff]
    intro exec hadm
    rw [fairReserveUseProtocol_admissible_iff] at hadm
    simpa [fairReserveUseProtocol_priorityKind] using hadm.2.2.1
  · rw [ValidatedSMRProtocol.hasBindingValidity_iff]
    simpa [fairReserveUseProtocol_priorityKind, fairReserveUseProtocol_validator] using
      bindingValidity_reserveUseValidator (obj := obj)
  · rw [ValidatedSMRProtocol.hasAuthorizationSafety_iff]
    intro exec hadm
    rw [fairReserveUseProtocol_admissible_iff] at hadm
    exact fairReserveUse_authorizationSafety hobj hadm.2.1
  · rw [ValidatedSMRProtocol.hasFirstArrivalLiveness_iff]
    intro exec hadm
    rw [fairReserveUseProtocol_admissible_iff] at hadm
    simpa [fairReserveUseProtocol_priorityKind] using
      fairReserveUse_firstArrivalLiveness hobj hadm.2.2.1 hadm.2.2.2

/-! ### Theorem 1: One-resource characterization -/

/-- **Theorem 1 (One-resource characterization, ,
`main.tex:291-303`)**:
For evidence-local Byzantine SMR implementing Definition 1 for one
indivisible, non-replenishing contended resource under the reservation-admissibility rule:
1. **(Clause i — Lemma 1)** Any sound, authorization-safe, reservation-priority implementation
   satisfying first-arrival liveness requires fair commit order for conflicting reservations;
2. **(Clause ii — Lemma 2)** In the claim-priority baseline (`fairClaimBaselineProtocol`), fair
   ordering of historical claims without a prefix-visible binding fact or another ordering
   constraint on later conflicting reservations is insufficient for authorization safety plus
   first-arrival liveness;
3. **(Clause iii — Proposition 2)** The fair reserve/use protocol (`fairReserveUseProtocol`)
   satisfies authorization safety and first-arrival liveness (as well as fair commit order and
   binding validity). -/
theorem oneResource_characterization {S C R A E Replica : Type*} [Fintype Replica]
    {obj : AuthObject S C R A E} (hobj : IsOneShotHiddenStateAuth obj)
    (cfg : ByzantineCluster Replica) {r : R} (hcont : HasContendedUnit obj r) :
    -- Clause (i): Lemma 1
    (∀ proto : ValidatedSMRProtocol S C R A E Replica,
      proto.priorityKind = .reserve →
      proto.IsSound obj →
      HasReservationRule obj proto.validator →
      proto.HasAuthorizationSafety obj →
      proto.HasFirstArrivalLiveness obj →
      ∀ exec, proto.Admissible exec →
        ∀ r' a b, obj.conflict r' a b →
          IsFirstArrivingPriority obj .reserve exec r' a →
          HonestClientReady obj exec r' a →
          ∀ jB eB, exec.log jB = some (.committedReserve r' b eB) →
            ∃ jA < jB, ∃ eA, exec.log jA = some (.committedReserve r' a eA)) ∧
    -- Clause (ii): Lemma 2
    ((fairClaimBaselineProtocol (Replica := Replica) obj).HasFairCommitOrder obj ∧
      ¬ (fairClaimBaselineProtocol (Replica := Replica) obj).HasBindingValidity obj ∧
      ¬ ((fairClaimBaselineProtocol (Replica := Replica) obj).HasAuthorizationSafety obj ∧
          (fairClaimBaselineProtocol (Replica := Replica) obj).HasFirstArrivalLiveness obj) ∧
      (∀ proto : ValidatedSMRProtocol S C R A E Replica,
        proto.priorityKind = .claim →
        (∃ exec a b, proto.Admissible exec ∧ obj.conflict r a b ∧
          IsFirstArrivingPriority obj .claim exec r a ∧
          HonestClientReady obj exec r a ∧
          exec.executes r b) →
        ¬ (proto.HasAuthorizationSafety obj ∧ proto.HasFirstArrivalLiveness obj))) ∧
    -- Clause (iii): Proposition 2
    ((fairReserveUseProtocol (Replica := Replica) obj).IsSound obj ∧
      HasReservationRule obj (fairReserveUseProtocol (Replica := Replica) obj).validator ∧
      (fairReserveUseProtocol (Replica := Replica) obj).HasFairCommitOrder obj ∧
      (fairReserveUseProtocol (Replica := Replica) obj).HasBindingValidity obj ∧
      (fairReserveUseProtocol (Replica := Replica) obj).HasAuthorizationSafety obj ∧
      (fairReserveUseProtocol (Replica := Replica) obj).HasFirstArrivalLiveness obj) := by
  have hlem2 := historical_attestations_insufficient hobj cfg hcont
  have hprop2 := fairReserveUse_protocol_safe_and_live (Replica := Replica) hobj
  refine ⟨?_, ?_, hprop2⟩
  · intro proto hkind hsound hrule hsafe hlive
    exact protocol_requires_fairCommitOrder hobj hkind hsound hrule hsafe hlive
  · exact ⟨hlem2.2.2.1, hlem2.2.2.2.1, hlem2.2.2.2.2.1, hlem2.2.2.2.2.2⟩

end Papers.arxiv_2608_17349
