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
public import Papers.arxiv_2608_17349.TrustedFifo
public import Papers.arxiv_2608_17349.Necessity
public import Papers.arxiv_2608_17349.Sufficiency

/-!
# Concrete One-Shot API Invocation Instance and Joint Non-Vacuity

Concrete non-degenerate intended-domain instantiation matching the paper's "One-shot example"
(`main.tex:122-123`) and Figure 1(c) (`main.tex:158-169`):

- A `4`-replica (`n = 3f + 1`, `f = 1`) Byzantine cluster (`Fin 4`) with `1` Byzantine replica
  (`0`) and `3` correct replicas (`1, 2, 3`).
- A confidential API-quota policy object (`apiAuthObject`) whose hidden state pairs the
  consumable unit projection (`free`/`used`) with a confidential `secretAuditNonce : ℕ` hidden by
  epoch-tagged commitments (`ℕ × Bool`), with commitment-relative witnesses (`ℕ`) and `3` distinct
  competing agents (`alice`, `bob`, `charlie`).
- Unconditional joint non-vacuity proofs instantiating Proposition 1 (`trustedFifo_baseline`),
  Lemma 1 (`fairOrder_necessary_for_firstArrivalLiveness`), Lemma 2
  (`historical_attestations_insufficient`), Observation (`fairOrder_bindingValidity_independent`),
  Proposition 2 (`fairReserveUse_protocol_safe_and_live`, including a concrete Figure 1(c)
  admissible execution), and Theorem 1 (`oneResource_characterization`).
-/

public section

namespace Papers.arxiv_2608_17349

/-! ### Non-degenerate `n = 4, f = 1` Byzantine cluster -/

/-- A concrete `n = 4, f = 1` Byzantine replica cluster (`Fin 4`, replica `0` Byzantine,
replicas `1, 2, 3` correct). -/
def fourReplicaCluster : ByzantineCluster (Fin 4) where
  faultBound := 1
  card_eq := by decide
  byzantine := {0}
  byzantine_card_le := by decide

/-! ### Confidential one-shot API-invocation object (`main.tex:122-123`) -/

/-- Resource domain for the one-shot API invocation example (`2` distinct resources). -/
inductive ApiResource where
  /-- Contended one-shot API invocation quota unit. -/
  | quotaUnit
  /-- Auxiliary secondary quota resource (ensuring non-singleton resource domain). -/
  | secondaryQuota
  deriving DecidableEq, Repr

/-- Competing agent actions (`3` distinct actions). -/
inductive ApiAction where
  /-- Agent `a` invoking the API. -/
  | alice
  /-- Agent `b` invoking the API. -/
  | bob
  /-- Agent `c` invoking the API. -/
  | charlie
  deriving DecidableEq, Repr

/-- Confidential hidden policy state combining the consumable unit status (`free`/`used`) with a
confidential policy nonce that validators cannot reconstruct from commitments. -/
@[ext]
structure ApiPolicyState where
  /-- Consumable resource projection (`free` or `used`). -/
  unitStatus : ResourceState
  /-- Confidential policy metadata hidden behind commitments. -/
  secretNonce : ℕ
  deriving DecidableEq, Repr

/-- Authenticated policy commitment `(epoch, isFree)` binding any hidden policy state whose
consumable unit status matches `isFree`, while hiding `secretNonce`. -/
abbrev ApiCommit := ℕ × Bool

/-- Concrete one-shot hidden-state authorization object (`main.tex:122-123`):
- `policy s r a = true` iff `s.unitStatus = .free`;
- `vAuth (epoch, isFree) r a e = true` iff `isFree = true` and `e = epoch` (commitment-relative);
- `conflict _ a b` holds iff `a ≠ b`;
- `binds (epoch, isFree) s` holds iff `s.unitStatus = .free ↔ isFree = true`. -/
def apiAuthObject : AuthObject ApiPolicyState ApiCommit ApiResource ApiAction ℕ where
  policy s _ _ := decide (s.unitStatus = .free)
  vAuth c _ _ e := c.2 && decide (e = c.1)
  conflict _ a b := a ≠ b
  binds c s := s.unitStatus = .free ↔ c.2 = true
  resourceState s := s.unitStatus

/-- `apiAuthObject` satisfies all semantic laws of `IsOneShotHiddenStateAuth`. -/
theorem apiAuthObject_isOneShot : IsOneShotHiddenStateAuth apiAuthObject := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro c s r a e hbind hv
    simp only [apiAuthObject, Bool.and_eq_true, decide_eq_true_eq] at hbind hv ⊢
    exact hbind.mpr hv.1
  · intro c s r a hbind hpol
    simp only [apiAuthObject, decide_eq_true_eq] at hbind hpol
    exact ⟨c.1, by simp [apiAuthObject, hbind.mp hpol]⟩
  · intro s r a hpol
    simp only [apiAuthObject, decide_eq_true_eq] at hpol
    exact hpol
  · intro _ _ _ hne
    exact hne.symm
  · intro _ _ hne
    exact hne rfl

/-- `apiAuthObject` genuinely hides internal policy state: two distinct hidden states with
different `secretNonce` values bind the exact same commitment `(0, true)`. -/
theorem apiAuthObject_hides_policyState :
    ∃ s₁ s₂ : ApiPolicyState, s₁ ≠ s₂ ∧
      apiAuthObject.binds (0, true) s₁ ∧ apiAuthObject.binds (0, true) s₂ := by
  refine ⟨⟨.free, 10⟩, ⟨.free, 20⟩, ?_, ?_, ?_⟩
  · decide
  · simp [apiAuthObject]
  · simp [apiAuthObject]

/-- `apiAuthObject` has genuinely commitment-relative witnesses (`main.tex:211`): witness `0` is
accepted against epoch-`0` commitment `(0, true)` but rejected against epoch-`1` commitment
`(1, true)`. -/
theorem apiAuthObject_evidence_commitment_relative :
    apiAuthObject.vAuth (0, true) .quotaUnit .alice 0 = true ∧
    apiAuthObject.vAuth (1, true) .quotaUnit .alice 0 = false := by
  decide

/-- `apiAuthObject` has a contended one-shot unit on `.quotaUnit` (with distinct agents
`.alice ≠ .bob`, committed `free` state `⟨.free, 10⟩`, and committed `used` state
`⟨.used, 10⟩`). -/
theorem apiAuthObject_hasContendedUnit :
    HasContendedUnit apiAuthObject .quotaUnit := by
  rw [hasContendedUnit_iff]
  refine ⟨⟨.free, 10⟩, (0, true), ⟨.used, 10⟩, (1, false), .alice, .bob, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · simp [apiAuthObject]
  · rfl
  · simp [apiAuthObject]
  · rfl
  · simp [apiAuthObject]
  · decide
  · decide

/-! ### Concrete Figure 1(c) execution inhabiting `fairReserveUseProtocol` -/

/-- Concrete fair reserve/use execution matching Figure 1(c) (`main.tex:158-169`) on the
`n = 4, f = 1` cluster: `reserve(quotaUnit, alice, 0)` arrives at time `0`,
`reserve(quotaUnit, bob, 0)` arrives at time `1`; fair commit order commits `alice`'s
reservation at slot `0` (making `bob`'s conflicting reservation invalid) and executes `alice`'s
use at slot `1`. -/
def fairReserveUseExampleExec :
    Execution ApiPolicyState ApiCommit ApiResource ApiAction ℕ (Fin 4) where
  cluster := fourReplicaCluster
  gst := 0
  recvTime _ cmd :=
    if cmd = .reserve .quotaUnit .alice 0 then some 0
    else if cmd = .reserve .quotaUnit .bob 0 then some 1
    else if cmd = .use .quotaUnit .alice then some 2
    else if cmd = .use .quotaUnit .bob then some 3
    else none
  policyState j := if j < 2 then ⟨.free, 10⟩ else ⟨.used, 10⟩
  currentCommit j := if j < 2 then (0, true) else (1, false)
  knownCommits j := if j < 2 then {(0, true)} else {(0, true), (1, false)}
  log j :=
    if j = 0 then some (.committedReserve .quotaUnit .alice 0)
    else if j = 1 then some (.executedUse .quotaUnit .alice)
    else none

/-- The Figure 1(c) execution `fairReserveUseExampleExec` is admissible in
`fairReserveUseProtocol apiAuthObject`, and executes `.alice` while excluding `.bob`. -/
theorem fairReserveUseExampleExec_admissible :
    (fairReserveUseProtocol apiAuthObject).Admissible fairReserveUseExampleExec ∧
    fairReserveUseExampleExec.executes .quotaUnit .alice ∧
    ¬ fairReserveUseExampleExec.executes .quotaUnit .bob := by
  have hlog0 : fairReserveUseExampleExec.log 0 = some (.committedReserve .quotaUnit .alice 0) := rfl
  have hlog1 : fairReserveUseExampleExec.log 1 = some (.executedUse .quotaUnit .alice) := rfl
  have hlogGe2 : ∀ j, 2 ≤ j → fairReserveUseExampleExec.log j = none := by
    intro j hj
    have h0 : j ≠ 0 := by omega
    have h1 : j ≠ 1 := by omega
    simp [fairReserveUseExampleExec, h0, h1]
  have hwf : fairReserveUseExampleExec.WellFormed apiAuthObject := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j; simp only [fairReserveUseExampleExec]; split_ifs <;> simp [apiAuthObject]
    · intro j; simp only [fairReserveUseExampleExec]; split_ifs <;> simp
    · intro i j hij c hc
      simp only [fairReserveUseExampleExec] at hc ⊢
      by_cases hi : i < 2
      · simp only [hi, ↓reduceIte, Set.mem_singleton_iff] at hc
        by_cases hj : j < 2 <;> simp [hj, hc]
      · have hj : ¬ j < 2 := by omega
        simp only [hi, hj, ↓reduceIte] at hc ⊢
        exact hc
    · intro j hj
      simp only [fairReserveUseExampleExec] at hj ⊢
      split_ifs with h1
      · by_cases h0 : j < 2
        · simp only [h0, ↓reduceIte, apiAuthObject] at hj; cases hj
        · omega
      · rfl
    · intro j c r a e hcl
      by_cases h0 : j = 0
      · subst h0; rw [hlog0] at hcl; cases hcl
      · by_cases h1 : j = 1
        · subst h1; rw [hlog1] at hcl; cases hcl
        · rw [hlogGe2 j (by omega)] at hcl; cases hcl
    · intro j r a hu
      by_cases h0 : j = 0
      · subst h0; rw [hlog0] at hu; cases hu
      · by_cases h1 : j = 1
        · subst h1; rfl
        · rw [hlogGe2 j (by omega)] at hu; cases hu
  have hresp : RespectsValidator (reserveUseValidator apiAuthObject) fairReserveUseExampleExec := by
    rw [respectsValidator_iff]
    intro j entry hj
    by_cases h0 : j = 0
    · subst h0; rw [hlog0] at hj; cases hj
      rw [LogEntry.toCommand_committedReserve, reserveUseValidator_reserve_iff]
      exact ⟨by decide, by simp⟩
    · by_cases h1 : j = 1
      · subst h1; rw [hlog1] at hj; cases hj
        rw [LogEntry.toCommand_executedUse, reserveUseValidator_use_iff,
          Execution.hasReservedFact_prefixLog_iff]
        exact ⟨0, by omega, 0, hlog0⟩
      · rw [hlogGe2 j (by omega)] at hj; cases hj
  have hfair : FairCommitOrder apiAuthObject .reserve fairReserveUseExampleExec := by
    rw [fairCommitOrder_iff]
    intro r a b cmdA _ hprioA hbef jB entryB hlogB hprioB
    by_cases h0 : jB = 0
    · subst h0; rw [hlog0] at hlogB; cases hlogB
      rw [LogEntry.isPriorityCommitFor_reserve_iff] at hprioB
      rcases hprioB with ⟨_, rfl, rfl⟩
      have hsb := hbef (.reserve .quotaUnit .alice 0)
        ((Command.isPriorityFor_reserve_iff).mpr ⟨rfl, rfl, rfl⟩)
      rw [strictlyReceivedBefore_iff] at hsb
      have h1corr : fourReplicaCluster.correct (1 : Fin 4) := by
        rw [ByzantineCluster.correct_iff]; decide
      obtain ⟨tA, _, hlt⟩ := hsb 1 h1corr
      have hlt0 := hlt 1 h1corr 0 (by simp [fairReserveUseExampleExec])
      omega
    · by_cases h1 : jB = 1
      · subst h1; rw [hlog1] at hlogB; cases hlogB
        exact False.elim (LogEntry.not_isPriorityCommitFor_use .reserve _ _ _ _ hprioB)
      · rw [hlogGe2 jB (by omega)] at hlogB; cases hlogB
  have hbft : PostGSTBFTLiveness (reserveUseValidator apiAuthObject) fairReserveUseExampleExec := by
    rw [postGSTBFTLiveness_iff]
    intro target j₀ _ hcond
    by_cases hdone : ∃ i < max j₀ 2, ∃ entry,
        fairReserveUseExampleExec.log i = some entry ∧ target entry.toCommand
    · rcases hdone with ⟨i, _, entry, hi, htgt⟩
      exact ⟨i, entry, hi, htgt⟩
    · push Not at hdone
      obtain ⟨cmd, htgt, hrecv, hval⟩ := hcond (max j₀ 2) (Nat.le_max_left _ _) hdone
      rw [receivedByAllCorrect_iff] at hrecv
      have h1corr : fourReplicaCluster.correct (1 : Fin 4) := by
        rw [ByzantineCluster.correct_iff]; decide
      obtain ⟨t, ht⟩ := hrecv 1 h1corr
      simp only [fairReserveUseExampleExec] at ht
      split_ifs at ht with hc1 hc2 hc3 hc4
      · subst hc1; exact False.elim (hdone 0 (by omega) _ hlog0 htgt)
      · subst hc2
        rw [reserveUseValidator_reserve_iff] at hval
        exfalso; apply hval.2
        rw [Execution.hasConflictingReservedFact_prefixLog_iff]
        exact ⟨0, by omega, .alice, 0, by simp [apiAuthObject], hlog0⟩
      · subst hc3; exact False.elim (hdone 1 (by omega) _ hlog1 htgt)
      · subst hc4
        rw [reserveUseValidator_use_iff, Execution.hasReservedFact_prefixLog_iff] at hval
        rcases hval with ⟨i, _, e', hi⟩
        by_cases h0 : i = 0
        · subst h0; rw [hlog0] at hi; cases hi
        · by_cases h1 : i = 1
          · subst h1; rw [hlog1] at hi; cases hi
          · rw [hlogGe2 i (by omega)] at hi; cases hi
  have hexecA : fairReserveUseExampleExec.executes .quotaUnit .alice :=
    (Execution.executes_iff _ _ _).mpr ⟨1, hlog1⟩
  have hnotExecB : ¬ fairReserveUseExampleExec.executes .quotaUnit .bob := by
    rw [Execution.executes_iff]
    rintro ⟨j, hj⟩
    by_cases h0 : j = 0
    · subst h0; rw [hlog0] at hj; cases hj
    · by_cases h1 : j = 1
      · subst h1; rw [hlog1] at hj; cases hj
      · rw [hlogGe2 j (by omega)] at hj; cases hj
  exact ⟨(fairReserveUseProtocol_admissible_iff _ _).mpr ⟨hwf, hresp, hfair, hbft⟩,
    hexecA, hnotExecB⟩

/-! ### Unconditional joint non-vacuity of all headline theorems -/

/-- Unconditional joint non-vacuity of Theorem 1 (`oneResource_characterization`), Observation
(`fairOrder_bindingValidity_independent`), and Proposition 2
(`fairReserveUse_protocol_safe_and_live`) on the concrete `n = 4, f = 1` confidential API
authorization object (`apiAuthObject`, `fourReplicaCluster`). -/
theorem joint_nonvacuity_characterization :
    ((fairClaimBaselineProtocol (Replica := Fin 4) apiAuthObject).HasFairCommitOrder apiAuthObject ∧
      ¬ (fairClaimBaselineProtocol (Replica := Fin 4) apiAuthObject).HasBindingValidity
          apiAuthObject ∧
      ¬ ((fairClaimBaselineProtocol (Replica := Fin 4) apiAuthObject).HasAuthorizationSafety
            apiAuthObject ∧
          (fairClaimBaselineProtocol (Replica := Fin 4) apiAuthObject).HasFirstArrivalLiveness
            apiAuthObject)) ∧
    ((fairReserveUseProtocol (Replica := Fin 4) apiAuthObject).HasFairCommitOrder apiAuthObject ∧
      (fairReserveUseProtocol (Replica := Fin 4) apiAuthObject).HasBindingValidity apiAuthObject ∧
      (fairReserveUseProtocol (Replica := Fin 4) apiAuthObject).HasAuthorizationSafety
        apiAuthObject ∧
      (fairReserveUseProtocol (Replica := Fin 4) apiAuthObject).HasFirstArrivalLiveness
        apiAuthObject ∧
      (fairReserveUseProtocol apiAuthObject).Admissible fairReserveUseExampleExec) := by
  have hchar := oneResource_characterization apiAuthObject_isOneShot fourReplicaCluster
    apiAuthObject_hasContendedUnit
  have hex := fairReserveUseExampleExec_admissible
  exact ⟨⟨hchar.2.1.1, hchar.2.1.2.1, hchar.2.1.2.2.1⟩,
    ⟨hchar.2.2.2.2.1, hchar.2.2.2.2.2.1, hchar.2.2.2.2.2.2.1, hchar.2.2.2.2.2.2.2, hex.1⟩⟩

/-- Unconditional joint non-vacuity of Proposition 1 (`trustedFifo_baseline`) on the concrete
API authorization object with an invalid request followed by Alice's and Bob's valid requests. -/
theorem joint_nonvacuity_trustedFifo :
    let reqInvalid : FifoRequest ApiResource ApiAction ℕ := ⟨.quotaUnit, .charlie, 99⟩
    let reqAlice : FifoRequest ApiResource ApiAction ℕ := ⟨.quotaUnit, .alice, 0⟩
    let reqBob : FifoRequest ApiResource ApiAction ℕ := ⟨.quotaUnit, .bob, 0⟩
    let T := (fifoRun apiAuthObject ⟨.used, 10⟩ (1, false) ⟨⟨.free, 10⟩, (0, true), []⟩
      ([reqInvalid] ++ reqAlice :: [reqBob])).trace
    T[1]? = some (some reqAlice) ∧
    T[2]? ≠ some (some reqBob) := by
  have hbase := trustedFifo_baseline apiAuthObject_isOneShot
    (s₀ := ⟨.free, 10⟩) (sUsed := ⟨.used, 10⟩) (c₀ := (0, true)) (cUsed := (1, false))
    rfl rfl [⟨.quotaUnit, .charlie, 99⟩] [⟨.quotaUnit, .bob, 0⟩] ⟨.quotaUnit, .alice, 0⟩
    (by intro req hmem; simp only [List.mem_singleton] at hmem; subst hmem; decide)
    (by decide)
  exact ⟨hbase.1, hbase.2.2.1 2 ⟨.quotaUnit, .bob, 0⟩ (by decide)⟩

end Papers.arxiv_2608_17349
