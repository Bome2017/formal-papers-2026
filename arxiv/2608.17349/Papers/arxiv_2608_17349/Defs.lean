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

public import CslibFrontier.Computability.Distributed.ByzantineQuorum.QuorumSystems
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Set.Basic

/-!
# Model of Hidden-State Authorization in Validated Byzantine SMR

Core definitions for `arXiv:2608.17349` ("Brief Announcement: Fair Binding for Hidden-State
Authorization in Byzantine SMR", Section 2, ):

## Main definitions

- `ByzantineCluster`: `n = 3f + 1` replica cluster with at most `f` Byzantine replicas, linked to
  `Cslib.Distributed.ByzantineQuorum.disseminationThresholdQuorums`.
- `AuthObject`, `IsOneShotHiddenStateAuth`: one-resource hidden-state authorization object
  (`Definition 1`, ), with policy predicate `P`, public verifier `VAuth`,
  commitment binding relation, non-replenishing resource projection (`free`/`used`), and conflict
  relation `#_r`.
- `Command`, `LogEntry`, `Execution`, `Execution.WellFormed`: validated Byzantine SMR slots,
  prefixes `L_{<j}`, hidden policy states `S_j`, authenticated commitments `c_j`, and known
  commitments `K_j`.
- `FairCommitOrder`, `BindingValidity`: the two orthogonal obligations (`Definition 2`,
  ).
- `StateAwareValidator`, `IsEvidenceLocal`, `EvidenceLocalValidator`, `reserveUseValidator`:
  evidence-local validation (`Definition 3`, ).
- `AuthorizationSafety`, `FirstArrivalLiveness`: safety and liveness specifications
  (`Definition 4`, ).
- `ValidatedSMRProtocol`: validated Byzantine SMR protocol model combining a priority command
  class, evidence-local validator, and admissible execution set.
-/

public section

namespace Papers.arxiv_2608_17349

open Cslib.Distributed.ByzantineQuorum

/-! ### Byzantine replica cluster (`n = 3f + 1`) -/

/-- A Byzantine SMR replica cluster with `n = 3f + 1` replicas and at most `f` Byzantine replicas
(Section 2, `main.tex:191`). -/
@[ext]
structure ByzantineCluster (Replica : Type*) [Fintype Replica] where
  /-- Byzantine fault threshold `f` satisfying `n = 3f + 1`. -/
  faultBound : ℕ
  /-- Total replica count equals `3f + 1`. -/
  card_eq : Fintype.card Replica = 3 * faultBound + 1
  /-- Subset of Byzantine replicas. -/
  byzantine : Finset Replica
  /-- At most `f` replicas are Byzantine. -/
  byzantine_card_le : byzantine.card ≤ faultBound

namespace ByzantineCluster

variable {Replica : Type*} [Fintype Replica]

/-- A replica is correct if it is not in the Byzantine fault set. -/
def correct (cfg : ByzantineCluster Replica) (p : Replica) : Prop :=
  p ∉ cfg.byzantine

/-- Equivalence expanding `cfg.correct p`. -/
theorem correct_iff (cfg : ByzantineCluster Replica) (p : Replica) :
    cfg.correct p ↔ p ∉ cfg.byzantine := Iff.rfl

/-- Every `n = 3f + 1` Byzantine cluster has at least one correct replica. -/
theorem exists_correct (cfg : ByzantineCluster Replica) : ∃ p : Replica, cfg.correct p := by
  by_contra h
  push Not at h
  have hsub : (Finset.univ : Finset Replica) ⊆ cfg.byzantine := by
    intro p _
    exact of_not_not (h p)
  have hle : Fintype.card Replica ≤ cfg.byzantine.card := by
    simpa [Finset.card_univ] using Finset.card_le_card hsub
  have := cfg.card_eq
  have := cfg.byzantine_card_le
  omega

/-- The Byzantine fault set belongs to `Cslib`'s `f`-threshold adversary family. -/
theorem byzantine_mem_thresholdAdversary (cfg : ByzantineCluster Replica) :
    cfg.byzantine ∈ thresholdAdversary Replica cfg.faultBound := by
  rw [mem_thresholdAdversary_iff]
  exact cfg.byzantine_card_le

/-- In an `n = 3f + 1` cluster, threshold quorums of size `n - f = 2f + 1` form a Byzantine
dissemination quorum system (via `Cslib.Distributed.ByzantineQuorum`). -/
theorem isThresholdDisseminationQuorumSystem [DecidableEq Replica]
    (cfg : ByzantineCluster Replica) :
    (disseminationThresholdQuorums Replica cfg.faultBound).IsThresholdDisseminationQuorumSystem
      cfg.faultBound := by
  apply isThresholdDisseminationQuorumSystem_disseminationThresholdQuorums
  have := cfg.card_eq
  omega

/-- Every two dissemination quorums of size at least `2f + 1` intersect in a correct replica. -/
theorem exists_correct_mem_inter [DecidableEq Replica] (cfg : ByzantineCluster Replica)
    {Q₁ Q₂ : Finset Replica}
    (hQ₁ : Q₁ ∈ (disseminationThresholdQuorums Replica cfg.faultBound).quorums)
    (hQ₂ : Q₂ ∈ (disseminationThresholdQuorums Replica cfg.faultBound).quorums) :
    ∃ p ∈ Q₁ ∩ Q₂, cfg.correct p := by
  have hqs := cfg.isThresholdDisseminationQuorumSystem
  obtain ⟨_, hinter⟩ := hqs
  obtain ⟨p, hp⟩ := hinter Q₁ hQ₁ Q₂ hQ₂ cfg.byzantine cfg.byzantine_mem_thresholdAdversary
  rw [Finset.mem_sdiff] at hp
  exact ⟨p, hp.1, hp.2⟩

/-- The set of correct replicas has cardinality at least `2f + 1`. -/
theorem card_correct_ge [DecidableEq Replica] (cfg : ByzantineCluster Replica) :
    2 * cfg.faultBound + 1 ≤ (Finset.univ \ cfg.byzantine).card := by
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, cfg.card_eq]
  have := cfg.byzantine_card_le
  omega

end ByzantineCluster

/-! ### Definition 1: One-resource hidden-state authorization object -/

/-- Hidden projection of an indivisible, non-replenishing consumable resource
(Section 2, `main.tex:214`). -/
inductive ResourceState where
  /-- The single unit of the hidden resource is still available. -/
  | free
  /-- The single unit of the hidden resource has been consumed. -/
  | used
  deriving DecidableEq, Repr

/-- Return outcome of a reservation command `reserve(r, a, e)` (`main.tex:201`). -/
inductive ReserveOutcome where
  /-- The reservation commits and appends `reserved(r, a)` to the log. -/
  | commit
  /-- The reservation is rejected by validators. -/
  | reject
  deriving DecidableEq, Repr

/-- Return outcome of a use command `use(r, a)` (`main.tex:201`). -/
inductive UseOutcome where
  /-- The use executes and consumes the hidden resource unit. -/
  | execute
  /-- The use is rejected by validators. -/
  | reject
  deriving DecidableEq, Repr

/-- Return outcome of an auxiliary historical claim command `claim(c, r, a, e)`
(`main.tex:201`). -/
inductive ClaimOutcome where
  /-- The historical attestation commits without recording a public conflict fact. -/
  | commit
  /-- The historical attestation is rejected by validators. -/
  | reject
  deriving DecidableEq, Repr

/-- Commands exported by the one-resource hidden-state authorization object (`main.tex:201`). -/
inductive Command (C R A E : Type*) where
  /-- Auxiliary historical attestation `claim(c, r, a, e)`. -/
  | claim (commit : C) (resource : R) (action : A) (witness : E)
  /-- Reservation request `reserve(r, a, e)`. -/
  | reserve (resource : R) (action : A) (witness : E)
  /-- Execution request `use(r, a)`. -/
  | use (resource : R) (action : A)
  deriving DecidableEq, Repr

/-- Which command class serves as a protocol's priority command (`main.tex:219`). -/
inductive PriorityKind where
  /-- Reservation commands establish first-arrival precedence (reserve/use protocol). -/
  | reserve
  /-- Historical claim commands establish first-arrival precedence (claim-priority baseline). -/
  | claim
  deriving DecidableEq, Repr

/-- Committed log entries produced by accepted commands (`main.tex:201, 217`). -/
inductive LogEntry (C R A E : Type*) where
  /-- A committed historical attestation `claim(c, r, a, e)`; records no conflict fact. -/
  | committedClaim (commit : C) (resource : R) (action : A) (witness : E)
  /-- A committed reservation `reserve(r, a, e)`; records the public fact `reserved(r, a)`. -/
  | committedReserve (resource : R) (action : A) (witness : E)
  /-- An executed `use(r, a)` consuming the hidden resource unit. -/
  | executedUse (resource : R) (action : A)
  deriving DecidableEq, Repr

/-- Underlying command of a committed log entry. -/
@[expose]
def LogEntry.toCommand {C R A E : Type*} : LogEntry C R A E → Command C R A E
  | .committedClaim c r a e => .claim c r a e
  | .committedReserve r a e => .reserve r a e
  | .executedUse r a => .use r a

/-- Underlying command of a committed claim entry. -/
@[simp]
theorem LogEntry.toCommand_committedClaim {C R A E : Type*} (c : C) (r : R) (a : A) (e : E) :
    (LogEntry.committedClaim c r a e).toCommand = .claim c r a e := rfl

/-- Underlying command of a committed reservation entry. -/
@[simp]
theorem LogEntry.toCommand_committedReserve {C R A E : Type*} (r : R) (a : A) (e : E) :
    (LogEntry.committedReserve (C := C) r a e).toCommand = .reserve r a e := rfl

/-- Underlying command of an executed use entry. -/
@[simp]
theorem LogEntry.toCommand_executedUse {C R A E : Type*} (r : R) (a : A) :
    (LogEntry.executedUse (C := C) (E := E) r a).toCommand = .use r a := rfl

/-- Public reservation conflict fact `reserved(r, a)` emitted by a log entry, if any.
Committed claims and uses emit `none`; committed reservations emit `some (r, a)`
(`main.tex:217`). -/
@[expose]
def LogEntry.reservedFact {C R A E : Type*} : LogEntry C R A E → Option (R × A)
  | .committedClaim _ _ _ _ => none
  | .committedReserve r a _ => some (r, a)
  | .executedUse _ _ => none

/-- Predicate asserting that `cmd` is a priority command for `(r, a)` under `kind`
(`main.tex:219`). -/
def Command.isPriorityFor {C R A E : Type*} (kind : PriorityKind) (r : R) (a : A) :
    Command C R A E → Prop
  | .reserve r' a' _ => kind = .reserve ∧ r' = r ∧ a' = a
  | .claim _ r' a' _ => kind = .claim ∧ r' = r ∧ a' = a
  | .use _ _ => False

/-- Predicate asserting that `entry` commits a priority command for `(r, a)` under `kind`
(`main.tex:219`). -/
def LogEntry.isPriorityCommitFor {C R A E : Type*} (kind : PriorityKind) (r : R) (a : A) :
    LogEntry C R A E → Prop
  | .committedReserve r' a' _ => kind = .reserve ∧ r' = r ∧ a' = a
  | .committedClaim _ r' a' _ => kind = .claim ∧ r' = r ∧ a' = a
  | .executedUse _ _ => False

/-- Characterization of `Command.isPriorityFor` on `reserve`. -/
theorem Command.isPriorityFor_reserve_iff {C R A E : Type*} {kind : PriorityKind}
    {r r' : R} {a a' : A} {e : E} :
    (Command.reserve (C := C) r' a' e).isPriorityFor kind r a ↔
      kind = .reserve ∧ r' = r ∧ a' = a := Iff.rfl

/-- Characterization of `Command.isPriorityFor` on `claim`. -/
theorem Command.isPriorityFor_claim_iff {C R A E : Type*} {kind : PriorityKind}
    {c : C} {r r' : R} {a a' : A} {e : E} :
    (Command.claim c r' a' e).isPriorityFor kind r a ↔
      kind = .claim ∧ r' = r ∧ a' = a := Iff.rfl

/-- A `use` command is never a priority command. -/
@[simp]
theorem Command.not_isPriorityFor_use {C R A E : Type*} (kind : PriorityKind)
    (r r' : R) (a a' : A) :
    ¬ (Command.use (C := C) (E := E) r' a').isPriorityFor kind r a := id

/-- Characterization of `LogEntry.isPriorityCommitFor` on `committedReserve`. -/
theorem LogEntry.isPriorityCommitFor_reserve_iff {C R A E : Type*} {kind : PriorityKind}
    {r r' : R} {a a' : A} {e : E} :
    (LogEntry.committedReserve (C := C) r' a' e).isPriorityCommitFor kind r a ↔
      kind = .reserve ∧ r' = r ∧ a' = a := Iff.rfl

/-- Characterization of `LogEntry.isPriorityCommitFor` on `committedClaim`. -/
theorem LogEntry.isPriorityCommitFor_claim_iff {C R A E : Type*} {kind : PriorityKind}
    {c : C} {r r' : R} {a a' : A} {e : E} :
    (LogEntry.committedClaim c r' a' e).isPriorityCommitFor kind r a ↔
      kind = .claim ∧ r' = r ∧ a' = a := Iff.rfl

/-- An `executedUse` entry is never a priority commit. -/
@[simp]
theorem LogEntry.not_isPriorityCommitFor_use {C R A E : Type*} (kind : PriorityKind)
    (r r' : R) (a a' : A) :
    ¬ (LogEntry.executedUse (C := C) (E := E) r' a').isPriorityCommitFor kind r a := id

/-- A log entry commits a priority command for `(r, a)` iff its underlying command is a
priority command for `(r, a)`. -/
theorem LogEntry.isPriorityCommitFor_iff_toCommand {C R A E : Type*}
    {kind : PriorityKind} {r : R} {a : A} (entry : LogEntry C R A E) :
    entry.isPriorityCommitFor kind r a ↔ entry.toCommand.isPriorityFor kind r a := by
  cases entry <;> rfl

/-- One-resource hidden-state authorization object interface (`Definition 1`,
, `main.tex:193-214`). -/
@[ext]
structure AuthObject (S C R A E : Type*) where
  /-- Hidden policy predicate `P : S × R × A → {0, 1}`. -/
  policy : S → R → A → Bool
  /-- Public witness verifier `VAuth : C × R × A × E → {0, 1}`. -/
  vAuth : C → R → A → E → Bool
  /-- Resource-indexed conflict relation `a #_r b` between actions competing for `r`. -/
  conflict : R → A → A → Prop
  /-- Commitment binding relation: `binds c s` means commitment `c` binds policy state `s`. -/
  binds : C → S → Prop
  /-- Hidden projection of the indivisible, non-replenishing resource into `{free, used}`. -/
  resourceState : S → ResourceState

/-- Semantic laws for a one-shot hidden-state authorization object (`main.tex:207-214`):
witness soundness and completeness relative to commitment binding, authorization enablement
only when the resource is `free`, and symmetry and irreflexivity of the conflict relation `#_r`. -/
structure IsOneShotHiddenStateAuth {S C R A E : Type*} (obj : AuthObject S C R A E) : Prop where
  /-- Witness soundness: accepting evidence against a commitment to `s` implies authorization
  under `s`. -/
  vAuth_sound : ∀ c s r a e, obj.binds c s → obj.vAuth c r a e = true → obj.policy s r a = true
  /-- Witness completeness: every authorized action at a committed state admits a valid
  witness. -/
  vAuth_complete : ∀ c s r a, obj.binds c s → obj.policy s r a = true →
    ∃ e, obj.vAuth c r a e = true
  /-- A consuming action is authorized only while the hidden resource projection is `free`. -/
  policy_requires_free : ∀ s r a, obj.policy s r a = true → obj.resourceState s = .free
  /-- Conflict `#_r` is symmetric. -/
  conflict_symm : ∀ r a b, obj.conflict r a b → obj.conflict r b a
  /-- Conflict `#_r` is irreflexive (distinct actions compete for the unit). -/
  conflict_irrefl : ∀ r a, ¬ obj.conflict r a a

/-- Contention condition for a one-shot consumable resource `r`: there exists a committed `free`
policy state `s₀` at which two conflicting actions `a #_r b` are both authorized, together with
a committed `used` post-consumption policy state `s₁` (`main.tex:120, 214, 262`). -/
def HasContendedUnit {S C R A E : Type*} (obj : AuthObject S C R A E) (r : R) : Prop :=
  ∃ s₀ c₀ s₁ c₁ a b,
    obj.binds c₀ s₀ ∧
    obj.resourceState s₀ = .free ∧
    obj.binds c₁ s₁ ∧
    obj.resourceState s₁ = .used ∧
    obj.conflict r a b ∧
    obj.policy s₀ r a = true ∧
    obj.policy s₀ r b = true

/-- Characterization of `HasContendedUnit`. -/
theorem hasContendedUnit_iff {S C R A E : Type*} (obj : AuthObject S C R A E) (r : R) :
    HasContendedUnit obj r ↔
      ∃ s₀ c₀ s₁ c₁ a b,
        obj.binds c₀ s₀ ∧
        obj.resourceState s₀ = .free ∧
        obj.binds c₁ s₁ ∧
        obj.resourceState s₁ = .used ∧
        obj.conflict r a b ∧
        obj.policy s₀ r a = true ∧
        obj.policy s₀ r b = true := Iff.rfl

/-! ### Prefix predicates (`L_{<j}`), reservations, and current-valid evidence -/

/-- A committed log prefix contains a matching reservation fact `reserved(r, a)`
(`main.tex:205`). -/
def hasReservedFact {C R A E : Type*} (pref : List (Option (LogEntry C R A E)))
    (r : R) (a : A) : Prop :=
  ∃ entry, some entry ∈ pref ∧ entry.reservedFact = some (r, a)

/-- Characterization of `hasReservedFact`. -/
theorem hasReservedFact_iff {C R A E : Type*} (pref : List (Option (LogEntry C R A E)))
    (r : R) (a : A) :
    hasReservedFact pref r a ↔
      ∃ entry, some entry ∈ pref ∧ entry.reservedFact = some (r, a) := Iff.rfl

/-- A committed log prefix contains a conflicting reservation `reserved(r, x)` with `x #_r a`
(`main.tex:205`). -/
def hasConflictingReservedFact {S C R A E : Type*} (obj : AuthObject S C R A E)
    (pref : List (Option (LogEntry C R A E))) (r : R) (a : A) : Prop :=
  ∃ x, obj.conflict r x a ∧ hasReservedFact pref r x

/-- Characterization of `hasConflictingReservedFact`. -/
theorem hasConflictingReservedFact_iff {S C R A E : Type*} (obj : AuthObject S C R A E)
    (pref : List (Option (LogEntry C R A E))) (r : R) (a : A) :
    hasConflictingReservedFact obj pref r a ↔
      ∃ x, obj.conflict r x a ∧ hasReservedFact pref r x := Iff.rfl

/-- The empty log prefix contains no reservation facts. -/
@[simp]
theorem not_hasReservedFact_nil {C R A E : Type*} (r : R) (a : A) :
    ¬ hasReservedFact ([] : List (Option (LogEntry C R A E))) r a := by
  rintro ⟨entry, hmem, _⟩
  exact List.not_mem_nil hmem

/-- The empty log prefix contains no conflicting reservation facts. -/
@[simp]
theorem not_hasConflictingReservedFact_nil {S C R A E : Type*} (obj : AuthObject S C R A E)
    (r : R) (a : A) :
    ¬ hasConflictingReservedFact obj ([] : List (Option (LogEntry C R A E))) r a := by
  rintro ⟨x, _, hx⟩
  exact not_hasReservedFact_nil r x hx

/-- `hasReservedFact` is monotone under prefix inclusion. -/
theorem hasReservedFact_mono {C R A E : Type*} {pref₁ pref₂ : List (Option (LogEntry C R A E))}
    (hsub : ∀ e, some e ∈ pref₁ → some e ∈ pref₂) {r : R} {a : A}
    (h : hasReservedFact pref₁ r a) : hasReservedFact pref₂ r a := by
  rcases h with ⟨entry, hmem, hfact⟩
  exact ⟨entry, hsub entry hmem, hfact⟩

/-- `hasConflictingReservedFact` is monotone under prefix inclusion. -/
theorem hasConflictingReservedFact_mono {S C R A E : Type*} {obj : AuthObject S C R A E}
    {pref₁ pref₂ : List (Option (LogEntry C R A E))}
    (hsub : ∀ e, some e ∈ pref₁ → some e ∈ pref₂) {r : R} {a : A}
    (h : hasConflictingReservedFact obj pref₁ r a) :
    hasConflictingReservedFact obj pref₂ r a := by
  rcases h with ⟨x, hconf, hx⟩
  exact ⟨x, hconf, hasReservedFact_mono hsub hx⟩

/-- Appending an entry with `reservedFact = none` (such as a `committedClaim` or `executedUse`)
leaves `hasReservedFact` unchanged. -/
theorem hasReservedFact_append_of_reservedFact_eq_none {C R A E : Type*}
    {pref : List (Option (LogEntry C R A E))} {opt : Option (LogEntry C R A E)}
    (hnone : ∀ entry, opt = some entry → entry.reservedFact = none) (r : R) (a : A) :
    hasReservedFact (pref ++ [opt]) r a ↔ hasReservedFact pref r a := by
  constructor
  · rintro ⟨entry, hmem, hfact⟩
    rw [List.mem_append, List.mem_singleton] at hmem
    rcases hmem with hmem | hEq
    · exact ⟨entry, hmem, hfact⟩
    · have hne := hnone entry hEq.symm
      rw [hne] at hfact
      cases hfact
  · exact hasReservedFact_mono fun _ hmem ↦ List.mem_append_left _ hmem

/-- Appending an entry with `reservedFact = none` leaves `hasConflictingReservedFact` unchanged. -/
theorem hasConflictingReservedFact_append_of_reservedFact_eq_none {S C R A E : Type*}
    {obj : AuthObject S C R A E} {pref : List (Option (LogEntry C R A E))}
    {opt : Option (LogEntry C R A E)}
    (hnone : ∀ entry, opt = some entry → entry.reservedFact = none) (r : R) (a : A) :
    hasConflictingReservedFact obj (pref ++ [opt]) r a ↔
      hasConflictingReservedFact obj pref r a := by
  constructor <;> rintro ⟨x, hconf, hx⟩
  · exact ⟨x, hconf, (hasReservedFact_append_of_reservedFact_eq_none hnone r x).mp hx⟩
  · exact ⟨x, hconf, (hasReservedFact_append_of_reservedFact_eq_none hnone r x).mpr hx⟩

/-- Appending a `committedClaim` leaves `hasReservedFact` unchanged (`main.tex:217`). -/
theorem hasReservedFact_append_claim {C R A E : Type*}
    (pref : List (Option (LogEntry C R A E))) (c : C) (r' r : R) (a' a : A) (e : E) :
    hasReservedFact (pref ++ [some (.committedClaim c r' a' e)]) r a ↔
      hasReservedFact pref r a := by
  apply hasReservedFact_append_of_reservedFact_eq_none
  intro entry hEq
  cases hEq
  rfl

/-- Appending a `committedClaim` leaves `hasConflictingReservedFact` unchanged
(`main.tex:217, 262`). -/
theorem hasConflictingReservedFact_append_claim {S C R A E : Type*}
    (obj : AuthObject S C R A E) (pref : List (Option (LogEntry C R A E)))
    (c : C) (r' r : R) (a' a : A) (e : E) :
    hasConflictingReservedFact obj (pref ++ [some (.committedClaim c r' a' e)]) r a ↔
      hasConflictingReservedFact obj pref r a := by
  apply hasConflictingReservedFact_append_of_reservedFact_eq_none
  intro entry hEq
  cases hEq
  rfl

/-- A prefix consisting solely of `committedClaim` and `none` entries has no reservation facts. -/
theorem not_hasReservedFact_of_claims_only {C R A E : Type*}
    {pref : List (Option (LogEntry C R A E))}
    (honly : ∀ entry, some entry ∈ pref → entry.reservedFact = none) (r : R) (a : A) :
    ¬ hasReservedFact pref r a := by
  rintro ⟨entry, hmem, hfact⟩
  have hnone := honly entry hmem
  rw [hnone] at hfact
  cases hfact

/-- A prefix consisting solely of entries without reservation facts has no conflicting
reservations. -/
theorem not_hasConflictingReservedFact_of_claims_only {S C R A E : Type*}
    (obj : AuthObject S C R A E) {pref : List (Option (LogEntry C R A E))}
    (honly : ∀ entry, some entry ∈ pref → entry.reservedFact = none) (r : R) (a : A) :
    ¬ hasConflictingReservedFact obj pref r a := by
  rintro ⟨x, _, hx⟩
  exact not_hasReservedFact_of_claims_only honly r x hx

/-- Witness `e` is current-valid for `(r, a)` at commitment `c` when `VAuth(c, r, a, e) = 1`
(`main.tex:205`). -/
def isCurrentValid {S C R A E : Type*} (obj : AuthObject S C R A E)
    (c : C) (r : R) (a : A) (e : E) : Prop :=
  obj.vAuth c r a e = true

/-! ### Executions of validated Byzantine SMR -/

/-- A slot-indexed execution of validated Byzantine SMR over an `n = 3f + 1` replica cluster
(Section 2, `main.tex:191-234`). -/
@[ext]
structure Execution (S C R A E Replica : Type*) [Fintype Replica] where
  /-- Replica cluster with `n = 3f + 1` and at most `f` Byzantine replicas. -/
  cluster : ByzantineCluster Replica
  /-- Unknown Global Stabilization Time (slot index) after which ordinary BFT liveness holds. -/
  gst : ℕ
  /-- Arrival timestamp `recvTime p cmd = some t` when replica `p` receives `cmd` at time `t`,
  or `none` if `p` never receives `cmd`. -/
  recvTime : Replica → Command C R A E → Option ℕ
  /-- Hidden policy state `S_j` at log height `j`. -/
  policyState : ℕ → S
  /-- Authenticated current policy commitment `c_j` at slot `j` (common to all correct
  validators). -/
  currentCommit : ℕ → C
  /-- Set `K_j` of authenticated commitments known to validators at slot `j`. -/
  knownCommits : ℕ → Set C
  /-- Committed log entry at slot `j` (`none` for an empty/no-op slot). -/
  log : ℕ → Option (LogEntry C R A E)

namespace Execution

variable {S C R A E Replica : Type*} [Fintype Replica]

/-- Committed log prefix `L_{<j}` strictly before slot `j` (`main.tex:205`). -/
def prefixLog (exec : Execution S C R A E Replica) (j : ℕ) :
    List (Option (LogEntry C R A E)) :=
  (List.range j).map exec.log

/-- The prefix before slot `0` is empty. -/
@[simp]
theorem prefixLog_zero (exec : Execution S C R A E Replica) :
    exec.prefixLog 0 = [] := by
  simp [prefixLog]

/-- Extending a prefix from slot `j` to `j + 1` appends `exec.log j`. -/
theorem prefixLog_succ (exec : Execution S C R A E Replica) (j : ℕ) :
    exec.prefixLog (j + 1) = exec.prefixLog j ++ [exec.log j] := by
  simp [prefixLog, List.range_succ]

/-- Membership characterization for `exec.prefixLog j`. -/
theorem mem_prefixLog_iff (exec : Execution S C R A E Replica) (j : ℕ)
    (opt : Option (LogEntry C R A E)) :
    opt ∈ exec.prefixLog j ↔ ∃ i < j, exec.log i = opt := by
  simp [prefixLog]

/-- A prefix `L_{<j}` contains `reserved(r, a)` iff some earlier slot `i < j` committed a
reservation for `(r, a)`. -/
theorem hasReservedFact_prefixLog_iff (exec : Execution S C R A E Replica) (j : ℕ)
    (r : R) (a : A) :
    hasReservedFact (exec.prefixLog j) r a ↔
      ∃ i < j, ∃ e, exec.log i = some (.committedReserve r a e) := by
  constructor
  · rintro ⟨entry, hmem, hfact⟩
    rw [mem_prefixLog_iff] at hmem
    rcases hmem with ⟨i, hi, hlog⟩
    cases entry with
    | committedClaim _ _ _ _ => cases hfact
    | executedUse _ _ => cases hfact
    | committedReserve r' a' e =>
      simp only [LogEntry.reservedFact, Option.some.injEq, Prod.mk.injEq] at hfact
      rcases hfact with ⟨rfl, rfl⟩
      exact ⟨i, hi, e, hlog⟩
  · rintro ⟨i, hi, e, hlog⟩
    refine ⟨.committedReserve r a e, ?_, rfl⟩
    rw [mem_prefixLog_iff]
    exact ⟨i, hi, hlog⟩

/-- A prefix `L_{<j}` contains a conflicting reservation for `(r, a)` iff some earlier slot
`i < j` committed `reserve(r, x, e)` with `x #_r a`. -/
theorem hasConflictingReservedFact_prefixLog_iff (obj : AuthObject S C R A E)
    (exec : Execution S C R A E Replica) (j : ℕ) (r : R) (a : A) :
    hasConflictingReservedFact obj (exec.prefixLog j) r a ↔
      ∃ i < j, ∃ x e, obj.conflict r x a ∧ exec.log i = some (.committedReserve r x e) := by
  constructor
  · rintro ⟨x, hconf, hx⟩
    rw [hasReservedFact_prefixLog_iff] at hx
    rcases hx with ⟨i, hi, e, hlog⟩
    exact ⟨i, hi, x, e, hconf, hlog⟩
  · rintro ⟨i, hi, x, e, hconf, hlog⟩
    refine ⟨x, hconf, ?_⟩
    rw [hasReservedFact_prefixLog_iff]
    exact ⟨i, hi, e, hlog⟩

/-- Monotonicity of `hasReservedFact` along slots (`Reservations are irrevocable`,
`main.tex:217`). -/
theorem hasReservedFact_prefixLog_mono (exec : Execution S C R A E Replica)
    {j₁ j₂ : ℕ} (hj : j₁ ≤ j₂) {r : R} {a : A}
    (h : hasReservedFact (exec.prefixLog j₁) r a) :
    hasReservedFact (exec.prefixLog j₂) r a := by
  rw [hasReservedFact_prefixLog_iff] at h ⊢
  rcases h with ⟨i, hi, e, hlog⟩
  exact ⟨i, Nat.lt_of_lt_of_le hi hj, e, hlog⟩

/-- Action `a` executes on resource `r` in `exec` if some slot records `executedUse r a`. -/
def executes (exec : Execution S C R A E Replica) (r : R) (a : A) : Prop :=
  ∃ j, exec.log j = some (.executedUse r a)

/-- Characterization of `Execution.executes`. -/
theorem executes_iff (exec : Execution S C R A E Replica) (r : R) (a : A) :
    exec.executes r a ↔ ∃ j, exec.log j = some (.executedUse r a) := Iff.rfl

/-- Action `a` has a committed reservation for `r` at some slot in `exec`. -/
def reserved (exec : Execution S C R A E Replica) (r : R) (a : A) : Prop :=
  ∃ i e, exec.log i = some (.committedReserve r a e)

/-- Characterization of `Execution.reserved`. -/
theorem reserved_iff (exec : Execution S C R A E Replica) (r : R) (a : A) :
    exec.reserved r a ↔ ∃ i e, exec.log i = some (.committedReserve r a e) := Iff.rfl

/-- Structural well-formedness of an execution relative to a hidden-state authorization object
(`main.tex:205-217`): commitment binding, monotonicity of known commitments, non-replenishing
hidden resource, commitment invariance on `claim`, and hidden-unit consumption on `use`. -/
structure WellFormed (obj : AuthObject S C R A E)
    (exec : Execution S C R A E Replica) : Prop where
  /-- Current commitment `c_j` binds the hidden policy state `S_j` at every slot `j`. -/
  binds_current : ∀ j, obj.binds (exec.currentCommit j) (exec.policyState j)
  /-- Current commitment `c_j` is known to validators at slot `j`. -/
  current_mem_known : ∀ j, exec.currentCommit j ∈ exec.knownCommits j
  /-- Known commitment sets grow monotonically with slot height. -/
  known_mono : ∀ {i j}, i ≤ j → exec.knownCommits i ⊆ exec.knownCommits j
  /-- The hidden resource is non-replenishing: once `used`, no transition restores `free`. -/
  non_replenishing : ∀ j,
    obj.resourceState (exec.policyState j) = .used →
      obj.resourceState (exec.policyState (j + 1)) = .used
  /-- Committing a historical `claim` does not advance the hidden commitment. -/
  claim_preserves_commit : ∀ j c r a e,
    exec.log j = some (.committedClaim c r a e) →
      exec.currentCommit (j + 1) = exec.currentCommit j
  /-- Executing a `use` command consumes the hidden resource unit. -/
  use_consumes_resource : ∀ j r a,
    exec.log j = some (.executedUse r a) →
      obj.resourceState (exec.policyState (j + 1)) = .used

/-- Once the hidden resource projection reaches `used` at slot `i`, it stays `used` at every
later slot `j ≥ i`. -/
theorem WellFormed.resourceState_used_of_le {obj : AuthObject S C R A E}
    {exec : Execution S C R A E Replica} (hwf : exec.WellFormed obj)
    {i j : ℕ} (hij : i ≤ j) (hused : obj.resourceState (exec.policyState i) = .used) :
    obj.resourceState (exec.policyState j) = .used := by
  induction j, hij using Nat.le_induction with
  | base => exact hused
  | succ k _ ih => exact hwf.non_replenishing k ih

/-- Ideal hidden-state execution legality (`main.tex:214`): every executed `use` runs only
while the hidden resource projection is `free`. (Note: Byzantine SMR validators cannot observe
`policyState`, so arbitrary SMR executions do not automatically satisfy this condition.) -/
def LegalHiddenExecution (obj : AuthObject S C R A E)
    (exec : Execution S C R A E Replica) : Prop :=
  ∀ j r a, exec.log j = some (.executedUse r a) →
    obj.resourceState (exec.policyState j) = .free

/-- In any legal hidden execution of a non-replenishing one-shot resource, at most one `use`
slot can execute (`main.tex:214`: no legal execution from the available-resource state executes
two conflicting actions). -/
theorem LegalHiddenExecution.unique_use_slot {obj : AuthObject S C R A E}
    {exec : Execution S C R A E Replica} (hwf : exec.WellFormed obj)
    (hlegal : exec.LegalHiddenExecution obj) {j₁ j₂ : ℕ} {r₁ r₂ : R} {a₁ a₂ : A}
    (h₁ : exec.log j₁ = some (.executedUse r₁ a₁))
    (h₂ : exec.log j₂ = some (.executedUse r₂ a₂)) :
    j₁ = j₂ := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hused : obj.resourceState (exec.policyState (j₁ + 1)) = .used :=
      hwf.use_consumes_resource j₁ r₁ a₁ h₁
    have hused₂ : obj.resourceState (exec.policyState j₂) = .used :=
      hwf.resourceState_used_of_le (Nat.succ_le_of_lt hlt) hused
    have hfree₂ : obj.resourceState (exec.policyState j₂) = .free :=
      hlegal j₂ r₂ a₂ h₂
    rw [hfree₂] at hused₂
    exact ResourceState.noConfusion hused₂
  · have hused : obj.resourceState (exec.policyState (j₂ + 1)) = .used :=
      hwf.use_consumes_resource j₂ r₂ a₂ h₂
    have hused₁ : obj.resourceState (exec.policyState j₁) = .used :=
      hwf.resourceState_used_of_le (Nat.succ_le_of_lt hgt) hused
    have hfree₁ : obj.resourceState (exec.policyState j₁) = .free :=
      hlegal j₁ r₁ a₁ h₁
    rw [hfree₁] at hused₁
    exact ResourceState.noConfusion hused₁

end Execution

/-! ### Definition 3: Evidence-local validation -/

/-- A general (possibly state-aware) slot validator that may inspect the committed prefix,
known commitment set, current commitment, hidden policy state, and candidate command. -/
abbrev StateAwareValidator (S C R A E : Type*) :=
  List (Option (LogEntry C R A E)) → Set C → C → S → Command C R A E → Prop

/-- A validator is *evidence-local* if its decision does not query or reconstruct the hidden
policy state `S_j` (`Definition 3`, , `main.tex:226-229`). -/
def IsEvidenceLocal {S C R A E : Type*} (V : StateAwareValidator S C R A E) : Prop :=
  ∀ pref K c s₁ s₂ cmd, V pref K c s₁ cmd ↔ V pref K c s₂ cmd

/-- Type of evidence-local validators depending strictly on the committed prefix `L_{<j}`,
known commitments `K_j`, current commitment `c_j`, and candidate command (`main.tex:228`). -/
abbrev EvidenceLocalValidator (C R A E : Type*) :=
  List (Option (LogEntry C R A E)) → Set C → C → Command C R A E → Prop

/-- Lift an `EvidenceLocalValidator` to a `StateAwareValidator` that ignores the hidden
policy state. -/
@[expose]
def liftEvidenceLocal {S C R A E : Type*} (V : EvidenceLocalValidator C R A E) :
    StateAwareValidator S C R A E :=
  fun pref K c _ cmd ↦ V pref K c cmd

/-- Every lifted `EvidenceLocalValidator` satisfies `IsEvidenceLocal`. -/
theorem isEvidenceLocal_liftEvidenceLocal {S C R A E : Type*}
    (V : EvidenceLocalValidator C R A E) :
    IsEvidenceLocal (liftEvidenceLocal (S := S) V) :=
  fun _ _ _ _ _ _ ↦ Iff.rfl

/-- Canonical evidence-local validator for the command classes of Section 2 (`main.tex:217`,
`277-284`):
- `claim(c, r, a, e)` is valid iff `c ∈ K` and `VAuth(c, r, a, e) = 1`;
- `reserve(r, a, e)` is valid iff `VAuth(c_j, r, a, e) = 1` and `L_{<j}` contains no
  conflicting reservation;
- `use(r, a)` is valid iff `L_{<j}` contains a prior matching reservation `reserved(r, a)`. -/
def reserveUseValidator {S C R A E : Type*} (obj : AuthObject S C R A E) :
    EvidenceLocalValidator C R A E
  | _, K, _, .claim c r a e => c ∈ K ∧ obj.vAuth c r a e = true
  | pref, _, cCur, .reserve r a e =>
      obj.vAuth cCur r a e = true ∧ ¬ hasConflictingReservedFact obj pref r a
  | pref, _, _, .use r a => hasReservedFact pref r a

/-- Validity characterization of `reserveUseValidator` on `claim`. -/
theorem reserveUseValidator_claim_iff {S C R A E : Type*} (obj : AuthObject S C R A E)
    (pref : List (Option (LogEntry C R A E))) (K : Set C) (cCur c : C) (r : R) (a : A) (e : E) :
    reserveUseValidator obj pref K cCur (.claim c r a e) ↔
      c ∈ K ∧ obj.vAuth c r a e = true := Iff.rfl

/-- Validity characterization of `reserveUseValidator` on `reserve`. -/
theorem reserveUseValidator_reserve_iff {S C R A E : Type*} (obj : AuthObject S C R A E)
    (pref : List (Option (LogEntry C R A E))) (K : Set C) (cCur : C) (r : R) (a : A) (e : E) :
    reserveUseValidator obj pref K cCur (.reserve r a e) ↔
      obj.vAuth cCur r a e = true ∧ ¬ hasConflictingReservedFact obj pref r a := Iff.rfl

/-- Validity characterization of `reserveUseValidator` on `use`. -/
theorem reserveUseValidator_use_iff {S C R A E : Type*} (obj : AuthObject S C R A E)
    (pref : List (Option (LogEntry C R A E))) (K : Set C) (cCur : C) (r : R) (a : A) :
    reserveUseValidator obj pref K cCur (.use r a) ↔ hasReservedFact pref r a := Iff.rfl

/-- Appending a `committedClaim` leaves reservation validity under `reserveUseValidator`
unchanged when the current commitment does not change (`main.tex:228, 262`). -/
theorem reserveUseValidator_reserve_append_claim {S C R A E : Type*}
    (obj : AuthObject S C R A E) (pref : List (Option (LogEntry C R A E)))
    (K : Set C) (cCur c : C) (r' r : R) (a' a : A) (e' e : E) :
    reserveUseValidator obj (pref ++ [some (.committedClaim c r' a' e')]) K cCur (.reserve r a e) ↔
      reserveUseValidator obj pref K cCur (.reserve r a e) := by
  simp only [reserveUseValidator_reserve_iff, hasConflictingReservedFact_append_claim]

/-- Reservation-admissibility rule of Section 2 (`main.tex:217, 247, 293`): a reservation is
valid iff its witness is current-valid and no conflicting reservation appears in `L_{<j}`,
and a use requires a prior matching reservation in `L_{<j}`. -/
structure HasReservationRule {S C R A E : Type*} (obj : AuthObject S C R A E)
    (val : EvidenceLocalValidator C R A E) : Prop where
  /-- Exact reservation admissibility rule. -/
  reserve_valid_iff : ∀ pref K cCur r a e,
    val pref K cCur (.reserve r a e) ↔
      obj.vAuth cCur r a e = true ∧ ¬ hasConflictingReservedFact obj pref r a
  /-- Use requires a prior matching reservation in `L_{<j}`. -/
  use_requires_reservation : ∀ pref K cCur r a,
    val pref K cCur (.use r a) → hasReservedFact pref r a

/-- `reserveUseValidator` satisfies `HasReservationRule`. -/
theorem hasReservationRule_reserveUseValidator {S C R A E : Type*}
    (obj : AuthObject S C R A E) :
    HasReservationRule obj (reserveUseValidator obj) where
  reserve_valid_iff := fun pref K cCur r a e ↦ reserveUseValidator_reserve_iff obj pref K cCur r a e
  use_requires_reservation := fun pref K cCur r a h ↦
    (reserveUseValidator_use_iff obj pref K cCur r a).mp h

/-- Every committed slot of `exec` satisfies the external-validity predicate `val`. -/
def RespectsValidator {S C R A E Replica : Type*} [Fintype Replica]
    (val : EvidenceLocalValidator C R A E) (exec : Execution S C R A E Replica) : Prop :=
  ∀ j entry, exec.log j = some entry →
    val (exec.prefixLog j) (exec.knownCommits j) (exec.currentCommit j) entry.toCommand

/-- Characterization of `RespectsValidator`. -/
theorem respectsValidator_iff {S C R A E Replica : Type*} [Fintype Replica]
    (val : EvidenceLocalValidator C R A E) (exec : Execution S C R A E Replica) :
    RespectsValidator val exec ↔
      ∀ j entry, exec.log j = some entry →
        val (exec.prefixLog j) (exec.knownCommits j) (exec.currentCommit j) entry.toCommand :=
  Iff.rfl

/-! ### Arrival order, Definition 2 (Fair commit order & Binding validity), and Definition 4 -/

/-- Every correct replica receives `cmd` at some timestamp. -/
def ReceivedByAllCorrect {S C R A E Replica : Type*} [Fintype Replica]
    (exec : Execution S C R A E Replica) (cmd : Command C R A E) : Prop :=
  ∀ p, exec.cluster.correct p → ∃ t, exec.recvTime p cmd = some t

/-- Characterization of `ReceivedByAllCorrect`. -/
theorem receivedByAllCorrect_iff {S C R A E Replica : Type*} [Fintype Replica]
    (exec : Execution S C R A E Replica) (cmd : Command C R A E) :
    ReceivedByAllCorrect exec cmd ↔
      ∀ p, exec.cluster.correct p → ∃ t, exec.recvTime p cmd = some t := Iff.rfl

/-- Every correct replica receives `cmd₁` strictly before any correct replica receives `cmd₂`
(`main.tex:181, 223, 233`). -/
def StrictlyReceivedBefore {C R A E Replica : Type*} [Fintype Replica]
    (cluster : ByzantineCluster Replica)
    (recvTime : Replica → Command C R A E → Option ℕ)
    (cmd₁ cmd₂ : Command C R A E) : Prop :=
  ∀ p, cluster.correct p → ∃ t₁, recvTime p cmd₁ = some t₁ ∧
    ∀ q, cluster.correct q → ∀ t₂, recvTime q cmd₂ = some t₂ → t₁ < t₂

/-- Characterization of `StrictlyReceivedBefore`. -/
theorem strictlyReceivedBefore_iff {C R A E Replica : Type*} [Fintype Replica]
    (cluster : ByzantineCluster Replica)
    (recvTime : Replica → Command C R A E → Option ℕ)
    (cmd₁ cmd₂ : Command C R A E) :
    StrictlyReceivedBefore cluster recvTime cmd₁ cmd₂ ↔
      ∀ p, cluster.correct p → ∃ t₁, recvTime p cmd₁ = some t₁ ∧
        ∀ q, cluster.correct q → ∀ t₂, recvTime q cmd₂ = some t₂ → t₁ < t₂ := Iff.rfl

/-- `StrictlyReceivedBefore` implies `cmd₁` is received by all correct replicas. -/
theorem StrictlyReceivedBefore.receivedByAllCorrect {S C R A E Replica : Type*} [Fintype Replica]
    {exec : Execution S C R A E Replica} {cmd₁ cmd₂ : Command C R A E}
    (h : StrictlyReceivedBefore exec.cluster exec.recvTime cmd₁ cmd₂) :
    ReceivedByAllCorrect exec cmd₁ := fun p hp ↦
  let ⟨t₁, ht₁, _⟩ := h p hp
  ⟨t₁, ht₁⟩

/-- Action `a` has a priority command for resource `r` that is received by every correct replica
strictly before any correct replica receives any conflicting priority command (`main.tex:233`). -/
def IsFirstArrivingPriority {S C R A E Replica : Type*} [Fintype Replica]
    (obj : AuthObject S C R A E) (kind : PriorityKind)
    (exec : Execution S C R A E Replica) (r : R) (a : A) : Prop :=
  ∃ cmd, cmd.isPriorityFor kind r a ∧
    ReceivedByAllCorrect exec cmd ∧
    ∀ b, obj.conflict r a b → ∀ cmdB, cmdB.isPriorityFor kind r b →
      StrictlyReceivedBefore exec.cluster exec.recvTime cmd cmdB

/-- Characterization of `IsFirstArrivingPriority`. -/
theorem isFirstArrivingPriority_iff {S C R A E Replica : Type*} [Fintype Replica]
    (obj : AuthObject S C R A E) (kind : PriorityKind)
    (exec : Execution S C R A E Replica) (r : R) (a : A) :
    IsFirstArrivingPriority obj kind exec r a ↔
      ∃ cmd, cmd.isPriorityFor kind r a ∧
        ReceivedByAllCorrect exec cmd ∧
        ∀ b, obj.conflict r a b → ∀ cmdB, cmdB.isPriorityFor kind r b →
          StrictlyReceivedBefore exec.cluster exec.recvTime cmd cmdB := Iff.rfl

/-- Honest client liveness and evidence freshness assumptions for `(r, a)` (`Definition 4`,
`main.tex:233`): while `(r, a)` has not yet been reserved and no conflicting reservation has
already bound the prefix, the client supplies current-valid reservation evidence (refreshing it
as needed) and submits the follow-up `use(r, a)` command. -/
structure HonestClientReady {S C R A E Replica : Type*} [Fintype Replica]
    (obj : AuthObject S C R A E) (exec : Execution S C R A E Replica)
    (r : R) (a : A) : Prop where
  /-- At every post-GST slot `j` where `(r, a)` has not yet been reserved and no conflicting
  reservation is in `L_{<j}`, the honest client supplies a current-valid reservation command
  received by all correct replicas. -/
  refreshed_reserve : ∀ j, exec.gst ≤ j →
    (∀ i < j, ∀ e, exec.log i ≠ some (.committedReserve r a e)) →
    ¬ hasConflictingReservedFact obj (exec.prefixLog j) r a →
    ∃ e, ReceivedByAllCorrect exec (.reserve r a e) ∧ obj.vAuth (exec.currentCommit j) r a e = true
  /-- The honest client submits the follow-up `use(r, a)` to all correct replicas. -/
  follow_up_use : ReceivedByAllCorrect exec (.use r a)

/-- Ordinary post-GST validated BFT liveness (`main.tex:191, 233, 285`): if from some slot
`j₀ ≥ gst` onward, whenever no command satisfying `target` has committed before `j`, some
command satisfying `target` is received by all correct replicas and valid under `val` at slot `j`,
then some command satisfying `target` eventually commits. -/
def PostGSTBFTLiveness {S C R A E Replica : Type*} [Fintype Replica]
    (val : EvidenceLocalValidator C R A E) (exec : Execution S C R A E Replica) : Prop :=
  ∀ (target : Command C R A E → Prop) (j₀ : ℕ),
    exec.gst ≤ j₀ →
    (∀ j, j₀ ≤ j →
      (∀ i < j, ∀ entry, exec.log i = some entry → ¬ target entry.toCommand) →
      ∃ cmd, target cmd ∧ ReceivedByAllCorrect exec cmd ∧
        val (exec.prefixLog j) (exec.knownCommits j) (exec.currentCommit j) cmd) →
    ∃ j entry, exec.log j = some entry ∧ target entry.toCommand

/-- Characterization of `PostGSTBFTLiveness`. -/
theorem postGSTBFTLiveness_iff {S C R A E Replica : Type*} [Fintype Replica]
    (val : EvidenceLocalValidator C R A E) (exec : Execution S C R A E Replica) :
    PostGSTBFTLiveness val exec ↔
      ∀ (target : Command C R A E → Prop) (j₀ : ℕ),
        exec.gst ≤ j₀ →
        (∀ j, j₀ ≤ j →
          (∀ i < j, ∀ entry, exec.log i = some entry → ¬ target entry.toCommand) →
          ∃ cmd, target cmd ∧ ReceivedByAllCorrect exec cmd ∧
            val (exec.prefixLog j) (exec.knownCommits j) (exec.currentCommit j) cmd) →
        ∃ j entry, exec.log j = some entry ∧ target entry.toCommand := Iff.rfl

/-- *Fair commit order* (`Definition 2`, , `main.tex:221-224`): if every
correct replica receives the priority command for `a` before any correct replica receives a
conflicting priority command for `b`, then `b`'s priority command does not commit before `a`'s. -/
def FairCommitOrder {S C R A E Replica : Type*} [Fintype Replica]
    (obj : AuthObject S C R A E) (kind : PriorityKind)
    (exec : Execution S C R A E Replica) : Prop :=
  ∀ r a b cmdA,
    obj.conflict r a b →
    cmdA.isPriorityFor kind r a →
    (∀ cmdB, cmdB.isPriorityFor kind r b →
      StrictlyReceivedBefore exec.cluster exec.recvTime cmdA cmdB) →
    ∀ jB entryB, exec.log jB = some entryB →
      entryB.isPriorityCommitFor kind r b →
      ∃ jA < jB, ∃ entryA, exec.log jA = some entryA ∧
        entryA.isPriorityCommitFor kind r a

/-- Characterization of `FairCommitOrder`. -/
theorem fairCommitOrder_iff {S C R A E Replica : Type*} [Fintype Replica]
    (obj : AuthObject S C R A E) (kind : PriorityKind)
    (exec : Execution S C R A E Replica) :
    FairCommitOrder obj kind exec ↔
      ∀ r a b cmdA,
        obj.conflict r a b →
        cmdA.isPriorityFor kind r a →
        (∀ cmdB, cmdB.isPriorityFor kind r b →
          StrictlyReceivedBefore exec.cluster exec.recvTime cmdA cmdB) →
        ∀ jB entryB, exec.log jB = some entryB →
          entryB.isPriorityCommitFor kind r b →
          ∃ jA < jB, ∃ entryA, exec.log jA = some entryA ∧
            entryA.isPriorityCommitFor kind r a := Iff.rfl

/-- *Binding validity* (`Definition 2`, , `main.tex:221-224`): once the
winning priority command for `(r, a)` commits into the prefix, the prefix contains the public
conflict fact `reserved(r, a)` and the validator rejects every later conflicting reservation. -/
structure BindingValidity {S C R A E : Type*} (obj : AuthObject S C R A E)
    (kind : PriorityKind) (val : EvidenceLocalValidator C R A E) : Prop where
  /-- Committing a priority command for `(r, a)` places the public fact `reserved(r, a)` into
  the prefix. -/
  records_conflict_fact :
    ∀ (pref : List (Option (LogEntry C R A E))) (r : R) (a : A) (entry : LogEntry C R A E),
      some entry ∈ pref → entry.isPriorityCommitFor kind r a → hasReservedFact pref r a
  /-- Any prefix containing a committed priority command for `(r, a)` makes every conflicting
  reservation invalid under `val`. -/
  invalidates_conflicting_reserve :
    ∀ (pref : List (Option (LogEntry C R A E))) (K : Set C) (cCur : C)
      (r : R) (a b : A) (e : E) (entry : LogEntry C R A E),
      some entry ∈ pref → entry.isPriorityCommitFor kind r a → obj.conflict r a b →
      ¬ val pref K cCur (.reserve r b e)

/-- *Authorization safety* (`Definition 4`, , `main.tex:231-234`):
no two conflicting actions `a #_r b` both execute, and every executed `use(r, a)` has a prior
matching reservation in `L_{<j}`. -/
structure AuthorizationSafety {S C R A E Replica : Type*} [Fintype Replica]
    (obj : AuthObject S C R A E) (exec : Execution S C R A E Replica) : Prop where
  /-- No two conflicting actions `a #_r b` both execute on resource `r`. -/
  no_conflicting_uses : ∀ r a b, obj.conflict r a b → ¬ (exec.executes r a ∧ exec.executes r b)
  /-- Every executed `use(r, a)` at slot `j` has a prior matching reservation in `L_{<j}`. -/
  use_has_prior_reservation : ∀ j r a, exec.log j = some (.executedUse r a) →
    hasReservedFact (exec.prefixLog j) r a

/-- *First-arrival liveness* (`Definition 4`, , `main.tex:231-234`):
if an honest priority command for `(r, a)` is received by every correct replica strictly before
any correct replica receives a conflicting priority command, and the honest client remains live
with refreshed evidence and follow-up commands, then `a` eventually executes. -/
def FirstArrivalLiveness {S C R A E Replica : Type*} [Fintype Replica]
    (obj : AuthObject S C R A E) (kind : PriorityKind)
    (exec : Execution S C R A E Replica) : Prop :=
  ∀ r a,
    IsFirstArrivingPriority obj kind exec r a →
    HonestClientReady obj exec r a →
    exec.executes r a

/-- Characterization of `FirstArrivalLiveness`. -/
theorem firstArrivalLiveness_iff {S C R A E Replica : Type*} [Fintype Replica]
    (obj : AuthObject S C R A E) (kind : PriorityKind)
    (exec : Execution S C R A E Replica) :
    FirstArrivalLiveness obj kind exec ↔
      ∀ r a,
        IsFirstArrivingPriority obj kind exec r a →
        HonestClientReady obj exec r a →
        exec.executes r a := Iff.rfl

/-! ### Validated Byzantine SMR protocol container -/

/-- A validated Byzantine SMR protocol with a designated priority command class, an
evidence-local validator, and a family of admissible executions. -/
@[ext]
structure ValidatedSMRProtocol (S C R A E Replica : Type*) [Fintype Replica] where
  /-- Priority command class establishing first-arrival precedence (`reserve` or `claim`). -/
  priorityKind : PriorityKind
  /-- Evidence-local validator checked before ordering commands. -/
  validator : EvidenceLocalValidator C R A E
  /-- Executions admitted by the protocol's consensus and ordering layer. -/
  Admissible : Execution S C R A E Replica → Prop

namespace ValidatedSMRProtocol

variable {S C R A E Replica : Type*} [Fintype Replica]

/-- Every admissible execution is well-formed and respects the protocol's evidence-local
validator. -/
def IsSound (obj : AuthObject S C R A E)
    (proto : ValidatedSMRProtocol S C R A E Replica) : Prop :=
  ∀ exec, proto.Admissible exec →
    exec.WellFormed obj ∧ RespectsValidator proto.validator exec

/-- Characterization of `ValidatedSMRProtocol.IsSound`. -/
theorem isSound_iff (obj : AuthObject S C R A E)
    (proto : ValidatedSMRProtocol S C R A E Replica) :
    proto.IsSound obj ↔
      ∀ exec, proto.Admissible exec →
        exec.WellFormed obj ∧ RespectsValidator proto.validator exec := Iff.rfl

/-- The protocol satisfies authorization safety on all admissible executions. -/
def HasAuthorizationSafety (obj : AuthObject S C R A E)
    (proto : ValidatedSMRProtocol S C R A E Replica) : Prop :=
  ∀ exec, proto.Admissible exec → AuthorizationSafety obj exec

/-- Characterization of `ValidatedSMRProtocol.HasAuthorizationSafety`. -/
theorem hasAuthorizationSafety_iff (obj : AuthObject S C R A E)
    (proto : ValidatedSMRProtocol S C R A E Replica) :
    proto.HasAuthorizationSafety obj ↔
      ∀ exec, proto.Admissible exec → AuthorizationSafety obj exec := Iff.rfl

/-- The protocol satisfies first-arrival liveness on all admissible executions. -/
def HasFirstArrivalLiveness (obj : AuthObject S C R A E)
    (proto : ValidatedSMRProtocol S C R A E Replica) : Prop :=
  ∀ exec, proto.Admissible exec → FirstArrivalLiveness obj proto.priorityKind exec

/-- Characterization of `ValidatedSMRProtocol.HasFirstArrivalLiveness`. -/
theorem hasFirstArrivalLiveness_iff (obj : AuthObject S C R A E)
    (proto : ValidatedSMRProtocol S C R A E Replica) :
    proto.HasFirstArrivalLiveness obj ↔
      ∀ exec, proto.Admissible exec → FirstArrivalLiveness obj proto.priorityKind exec := Iff.rfl

/-- The protocol satisfies fair commit order on all admissible executions. -/
def HasFairCommitOrder (obj : AuthObject S C R A E)
    (proto : ValidatedSMRProtocol S C R A E Replica) : Prop :=
  ∀ exec, proto.Admissible exec → FairCommitOrder obj proto.priorityKind exec

/-- Characterization of `ValidatedSMRProtocol.HasFairCommitOrder`. -/
theorem hasFairCommitOrder_iff (obj : AuthObject S C R A E)
    (proto : ValidatedSMRProtocol S C R A E Replica) :
    proto.HasFairCommitOrder obj ↔
      ∀ exec, proto.Admissible exec → FairCommitOrder obj proto.priorityKind exec := Iff.rfl

/-- The protocol's validator satisfies binding validity for its priority command class. -/
def HasBindingValidity (obj : AuthObject S C R A E)
    (proto : ValidatedSMRProtocol S C R A E Replica) : Prop :=
  BindingValidity obj proto.priorityKind proto.validator

/-- Characterization of `ValidatedSMRProtocol.HasBindingValidity`. -/
theorem hasBindingValidity_iff (obj : AuthObject S C R A E)
    (proto : ValidatedSMRProtocol S C R A E Replica) :
    proto.HasBindingValidity obj ↔
      BindingValidity obj proto.priorityKind proto.validator := Iff.rfl

end ValidatedSMRProtocol

end Papers.arxiv_2608_17349
