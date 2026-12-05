module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Wang-Maścianica, "You may implement
   this later: Cofunctors as partial implementations", arXiv:2608.27180,
   https://arxiv.org/abs/2608.27180. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_27180.Defs
public import Papers.arxiv_2608_27180.CofunctorEquivalence
public import Papers.arxiv_2608_27180.SpanFactorization

/-!
# Running Store Migration Example

This module formalizes Section 4 (*Procrastinating with cofunctors*) of Vincent Wang-Maścianica,
*You may implement this later: Cofunctors as partial implementations* (`arXiv:2608.27180`,
`main.tex`, lines 126–210), together with non-vacuity and
non-fullness witnesses.

## Main definitions

- `Papers.arxiv_2608_27180.StoreSpec` and `Papers.arxiv_2608_27180.StoreChange`: the
  3-object storage specification category `Store ⟶ PersistentStore ⟶ ReplicatedStore`.
- `Papers.arxiv_2608_27180.StoreChoice` and `Papers.arxiv_2608_27180.storeTransport`: the
  dependent choice family over `StoreSpec` with optional fields and explicit `Conflict` states.
- `Papers.arxiv_2608_27180.Effects`, `Papers.arxiv_2608_27180.StorePartialObj`, and
  `Papers.arxiv_2608_27180.Migration`: the partial-implementation category `P` of typed
  migration plans.
- `Papers.arxiv_2608_27180.storePartialImpl`: the partial implementation (cofunctor) mapping
  specification changes to typed migration plans.
- `Papers.arxiv_2608_27180.refineDistributed` and `Papers.arxiv_2608_27180.storeRefine`:
  in-fibre refinement arrows committing open serialiser and protocol holes.

## Main results

- `Papers.arxiv_2608_27180.storeImplement_comp`: exact agreement between staged and one-pass
  migration plans across every choice state (`main.tex:159–189`).
- `Papers.arxiv_2608_27180.bad_onePass_rejected`: a one-pass plan that rejects `FlatFile`
  without creating the durable store violates equation (4) (`main.tex:166`).
- `Papers.arxiv_2608_27180.storeRefine_not_in_comparisonFunctor_range` and
  `Papers.arxiv_2608_27180.storeComparisonFunctor_not_full`: the refinement arrow `refine` in
  `P` is unreachable from the comparison functor `q : ∫_S StoreChoice ⥤ P` (`main.tex:190–198`).
- `Papers.arxiv_2608_27180.full_migration_plan_effects`: composing the staged migration plan
  from `c₀` with `storeRefine` yields the exact 7-step migration plan (`main.tex:200–209`).
-/

public section

namespace Papers.arxiv_2608_27180

open CategoryTheory

section StoreSpecCategory

/-- Objects of the storage specification category (`main.tex`, Sections 1 and 4):
`Store`, `PersistentStore`, and `ReplicatedStore`. -/
inductive StoreSpec : Type where
  /-- Base store specification (`Store`). -/
  | plain
  /-- Persistent store specification (`PersistentStore` / `Durable`). -/
  | durable
  /-- Replicated store specification (`ReplicatedStore` / `Distributed`). -/
  | distributed
  deriving DecidableEq, Repr

/-- Specification morphisms in the storage specification category (`main.tex`, lines 29–34 and
169–177). -/
inductive StoreChange : StoreSpec → StoreSpec → Type where
  /-- Identity specification change (`Stay`). -/
  | stay (s : StoreSpec) : StoreChange s s
  /-- Persistence upgrade `Store ⟶ PersistentStore` (`Persist`). -/
  | persist : StoreChange .plain .durable
  /-- Replication upgrade `PersistentStore ⟶ ReplicatedStore` (`Replicate`). -/
  | replicate : StoreChange .durable .distributed
  /-- Composite upgrade `Store ⟶ ReplicatedStore` (`PersistAndReplicate`). -/
  | persistAndReplicate : StoreChange .plain .distributed
  deriving DecidableEq, Repr

/-- Composition of specification morphisms in `StoreSpec`. -/
@[expose]
def StoreChange.comp : ∀ {a b c : StoreSpec},
    StoreChange a b → StoreChange b c → StoreChange a c
  | _, _, _, .stay _, g => g
  | _, _, _, f, .stay _ => f
  | _, _, _, .persist, .replicate => .persistAndReplicate

/-- Category structure on `StoreSpec`. -/
instance instCategoryStoreSpec : Category.{0} StoreSpec where
  Hom := StoreChange
  id := StoreChange.stay
  comp := StoreChange.comp
  id_comp {_ _} f := by cases f <;> rfl
  comp_id {_ _} f := by cases f <;> rfl
  assoc {_ _ _ _} f g h := by
    cases f <;> cases g <;> cases h <;> rfl

@[simp]
lemma storeSpec_id (s : StoreSpec) : (𝟙 s : StoreChange s s) = StoreChange.stay s :=
  rfl

/-- The `persist` morphism typed as an arrow `StoreSpec.plain ⟶ StoreSpec.durable`. -/
@[expose]
def StoreSpec.persistHom : StoreSpec.plain ⟶ StoreSpec.durable :=
  StoreChange.persist

/-- The `replicate` morphism typed as an arrow `StoreSpec.durable ⟶ StoreSpec.distributed`. -/
@[expose]
def StoreSpec.replicateHom : StoreSpec.durable ⟶ StoreSpec.distributed :=
  StoreChange.replicate

/-- The `persistAndReplicate` morphism typed as `StoreSpec.plain ⟶ StoreSpec.distributed`. -/
@[expose]
def StoreSpec.persistAndReplicateHom : StoreSpec.plain ⟶ StoreSpec.distributed :=
  StoreChange.persistAndReplicate

@[simp]
lemma storeSpec_persist_comp_replicate :
    StoreSpec.persistHom ≫ StoreSpec.replicateHom = StoreSpec.persistAndReplicateHom :=
  rfl

/-- The only specification morphism from `StoreSpec.distributed` to itself is the identity
(`main.tex`, line 198). -/
theorem storeChange_distributed_end_eq_id (f : StoreSpec.distributed ⟶ StoreSpec.distributed) :
    f = 𝟙 StoreSpec.distributed := by
  cases f
  rfl

end StoreSpecCategory

section StoreChoices

/-- Storage backend choices (`main.tex`, lines 144–147, 179–188). -/
inductive Backend : Type where
  /-- Transactional SQLite backend. -/
  | sqlite
  /-- Non-transactional flat-file backend. -/
  | flatFile
  deriving DecidableEq, Repr

/-- Serialisation formats (`main.tex`, lines 35, 194, 207). -/
inductive Serialiser : Type where
  /-- JSON serialisation. -/
  | json
  /-- CBOR serialisation. -/
  | cbor
  /-- Binary serialisation. -/
  | binary
  deriving DecidableEq, Repr

/-- Caching policies (`main.tex`, lines 134, 195). -/
inductive Cache : Type where
  /-- Least-recently-used cache. -/
  | lru
  /-- Uncached configuration. -/
  | noCache
  deriving DecidableEq, Repr

/-- Replication protocols (`main.tex`, lines 196, 208). -/
inductive Protocol : Type where
  /-- Raft consensus protocol. -/
  | raft
  /-- Paxos consensus protocol. -/
  | paxos
  deriving DecidableEq, Repr

/-- Conflict diagnostic recorded when replication is requested for a non-transactional backend
(`main.tex`, lines 147, 184). -/
def replicationConflictMsg : String :=
  "replication requires a transactional backend"

/-- Dependent family of partial configuration states over `StoreSpec` (`main.tex`, lines 130–149).

Notice that the `protocol` field exists only in the `distributed` fibre, and that every fibre can
record an explicit `conflict` obligation state so that transport remains total. -/
inductive StoreChoice : StoreSpec → Type where
  /-- Partial configuration over `Store` (`Plain`). -/
  | plainChoice (backend : Backend) (serialiser : Option Serialiser) (cache : Cache) :
      StoreChoice .plain
  /-- Partial configuration over `PersistentStore` (`Durable`). -/
  | durableChoice (backend : Backend) (serialiser : Option Serialiser) (cache : Cache) :
      StoreChoice .durable
  /-- Partial configuration over `ReplicatedStore` (`Distributed`), introducing `protocol`. -/
  | distributedChoice (backend : Backend) (serialiser : Option Serialiser) (cache : Cache)
      (protocol : Option Protocol) : StoreChoice .distributed
  /-- Explicit conflict state carrying a reason string. -/
  | conflict {s : StoreSpec} (reason : String) : StoreChoice s
  deriving DecidableEq, Repr

/-- Pushforward of choices along `persist` (`main.tex`, line 136). -/
@[expose]
def persistChoice : StoreChoice .plain → StoreChoice .durable
  | .plainChoice b ser cache => .durableChoice b ser cache
  | .conflict reason => .conflict reason

/-- Pushforward of choices along `replicate` (`main.tex`, lines 143–148). -/
@[expose]
def replicateChoice : StoreChoice .durable → StoreChoice .distributed
  | .durableChoice .sqlite ser cache => .distributedChoice .sqlite ser cache none
  | .durableChoice .flatFile _ _ => .conflict replicationConflictMsg
  | .conflict reason => .conflict reason

/-- Transport of choices along any specification morphism in `StoreSpec`. -/
@[expose]
def storeTransport : ∀ {s t : StoreSpec}, StoreChange s t → StoreChoice s → StoreChoice t
  | _, _, .stay _, c => c
  | _, _, .persist, c => persistChoice c
  | _, _, .replicate, c => replicateChoice c
  | _, _, .persistAndReplicate, c => replicateChoice (persistChoice c)

theorem storeTransport_id (s : StoreSpec) (c : StoreChoice s) :
    storeTransport (𝟙 s) c = c :=
  rfl

@[simp]
theorem storeTransport_comp {a b c : StoreSpec} (f : a ⟶ b) (g : b ⟶ c) (x : StoreChoice a) :
    storeTransport (f ≫ g) x = storeTransport g (storeTransport f x) := by
  cases f <;> cases g <;> rfl

/-- Initial running-store choice state `c₀` from `main.tex`, lines 131–135. -/
@[expose]
def storeC₀ : StoreChoice .plain :=
  .plainChoice .sqlite none .lru

/-- Intermediate choice state `c₁ = persist_* c₀` from `main.tex`, lines 138–140. -/
@[expose]
def storeC₁ : StoreChoice .durable :=
  .durableChoice .sqlite none .lru

/-- Replicated choice state `c₂ = replicate_* c₁` with two open holes (`main.tex`,
lines 138–140). -/
@[expose]
def storeC₂ : StoreChoice .distributed :=
  .distributedChoice .sqlite none .lru none

/-- Completed choice state `c̄₂` after committing `CBOR` and `Raft` (`main.tex`, lines 192–197). -/
@[expose]
def storeC₂Bar : StoreChoice .distributed :=
  .distributedChoice .sqlite (some .cbor) .lru (some .raft)

theorem transport_persist_c₀ : storeTransport StoreChange.persist storeC₀ = storeC₁ :=
  rfl

theorem transport_replicate_c₁ : storeTransport StoreChange.replicate storeC₁ = storeC₂ :=
  rfl

theorem transport_persistAndReplicate_c₀ :
    storeTransport StoreChange.persistAndReplicate storeC₀ = storeC₂ :=
  rfl

/-- Transporting a non-transactional `FlatFile` store through `persist ≫ replicate` produces the
explicit `Conflict` state (`main.tex`, lines 146–147). -/
theorem transport_flatFile_conflict (ser : Option Serialiser) (cache : Cache) :
    storeTransport (StoreSpec.persistHom ≫ StoreSpec.replicateHom)
        (StoreChoice.plainChoice .flatFile ser cache) =
      StoreChoice.conflict replicationConflictMsg :=
  rfl

end StoreChoices

section MigrationCategory

/-- Record of observable effects produced by a migration plan on a deployed store
(`main.tex`, lines 166–209). -/
@[ext]
structure Effects : Type where
  /-- Whether an open serialiser obligation has been recorded. -/
  serialiserOpen : Bool := false
  /-- Whether the durable store has been created. -/
  durableStore : Bool := false
  /-- Whether a transaction log has been opened. -/
  transactionLog : Bool := false
  /-- Whether the first replica has been seeded. -/
  firstReplica : Bool := false
  /-- Whether an open replication protocol obligation has been recorded. -/
  protocolOpen : Bool := false
  /-- First blocking conflict diagnostic, if any. -/
  blocked : Option String := none
  /-- Committed serialiser choice, if refined. -/
  committedSerialiser : Option Serialiser := none
  /-- Committed replication protocol choice, if refined. -/
  committedProtocol : Option Protocol := none
  deriving DecidableEq, Repr

/-- The empty effect record (`noEffects`, `main.tex`, lines 181, 185). -/
def noEffects : Effects := {}

/-- Sequential composition of migration effect records. -/
def combineEffects (e₁ e₂ : Effects) : Effects where
  serialiserOpen := e₁.serialiserOpen || e₂.serialiserOpen
  durableStore := e₁.durableStore || e₂.durableStore
  transactionLog := e₁.transactionLog || e₂.transactionLog
  firstReplica := e₁.firstReplica || e₂.firstReplica
  protocolOpen := e₁.protocolOpen || e₂.protocolOpen
  blocked := match e₁.blocked with
    | some reason => some reason
    | none => e₂.blocked
  committedSerialiser := match e₂.committedSerialiser with
    | some ser => some ser
    | none => e₁.committedSerialiser
  committedProtocol := match e₂.committedProtocol with
    | some proto => some proto
    | none => e₁.committedProtocol

@[simp]
theorem combineEffects_noEffects_left (e : Effects) : combineEffects noEffects e = e := by
  cases e with
  | mk sO dS tL fR pO bl cS cP =>
    cases cS <;> cases cP <;> rfl

@[simp]
theorem combineEffects_noEffects_right (e : Effects) : combineEffects e noEffects = e := by
  cases e with
  | mk sO dS tL fR pO bl cS cP =>
    cases bl <;> simp [combineEffects, noEffects]

theorem combineEffects_assoc (e₁ e₂ e₃ : Effects) :
    combineEffects (combineEffects e₁ e₂) e₃ = combineEffects e₁ (combineEffects e₂ e₃) := by
  cases e₁ with
  | mk sO₁ dS₁ tL₁ fR₁ pO₁ bl₁ cS₁ cP₁ =>
    cases e₂ with
    | mk sO₂ dS₂ tL₂ fR₂ pO₂ bl₂ cS₂ cP₂ =>
      cases e₃ with
      | mk sO₃ dS₃ tL₃ fR₃ pO₃ bl₃ cS₃ cP₃ =>
        ext <;> simp [combineEffects, Bool.or_assoc]
        · cases bl₁ <;> cases bl₂ <;> rfl
        · cases cS₃ <;> cases cS₂ <;> rfl
        · cases cP₃ <;> cases cP₂ <;> rfl

/-- Objects of the partial-implementation category `P` for the running store example:
specification states paired with their dependent obligation states (`main.tex`, lines 152–173). -/
structure StorePartialObj : Type where
  /-- The underlying specification object. -/
  spec : StoreSpec
  /-- The dependent choice / obligation state over `spec`. -/
  choice : StoreChoice spec
  deriving DecidableEq, Repr

/-- Typed migration plans forming the morphisms of the partial-implementation category `P`
(`main.tex`, lines 166–177). -/
inductive Migration : StorePartialObj → StorePartialObj → Type where
  /-- Empty identity migration (`NoMigration`). -/
  | noMigration {x : StorePartialObj} : Migration x x
  /-- A migration plan carrying its accumulated effect record (`Steps`). -/
  | steps {x y : StorePartialObj} (effects : Effects) : Migration x y
  deriving DecidableEq, Repr

/-- Composition of typed migration plans. -/
@[expose]
def Migration.comp : ∀ {x y z : StorePartialObj},
    Migration x y → Migration y z → Migration x z
  | _, _, _, .noMigration, m => m
  | _, _, _, m, .noMigration => m
  | _, _, _, .steps e₁, .steps e₂ => .steps (combineEffects e₁ e₂)

/-- Category structure on `StorePartialObj` with typed migration plans as morphisms. -/
instance instCategoryStorePartialObj : Category.{0} StorePartialObj where
  Hom := Migration
  id _ := Migration.noMigration
  comp := Migration.comp
  id_comp {_ _} m := rfl
  comp_id {_ _} m := by cases m <;> rfl
  assoc {_ _ _ _} m₁ m₂ m₃ := by
    cases m₁ <;> cases m₂ <;> cases m₃ <;> simp [Migration.comp, combineEffects_assoc]

/-- Effects of the persistence stage (`persistEffects`, `main.tex`, line 175). -/
def persistEffects : StoreChoice .plain → Effects
  | .plainChoice _ none _ => { serialiserOpen := true, durableStore := true }
  | .plainChoice _ (some _) _ => { durableStore := true }
  | .conflict reason => { blocked := some reason }

/-- Effects of the replication stage (`replicateEffects`, `main.tex`, line 176). -/
def replicateEffects : StoreChoice .durable → Effects
  | .durableChoice .sqlite _ _ =>
      { transactionLog := true, firstReplica := true, protocolOpen := true }
  | .durableChoice .flatFile _ _ =>
      { blocked := some replicationConflictMsg }
  | .conflict reason => { blocked := some reason }

/-- Direct single-pass plan for persisting and replicating at once (`onePass`,
`main.tex`, lines 177–185). -/
def onePass : StoreChoice .plain → Effects
  | .plainChoice .sqlite none _ =>
      { serialiserOpen := true, durableStore := true, transactionLog := true,
        firstReplica := true, protocolOpen := true }
  | .plainChoice .sqlite (some _) _ =>
      { durableStore := true, transactionLog := true, firstReplica := true, protocolOpen := true }
  | .plainChoice .flatFile none _ =>
      { serialiserOpen := true, durableStore := true, blocked := some replicationConflictMsg }
  | .plainChoice .flatFile (some _) _ =>
      { durableStore := true, blocked := some replicationConflictMsg }
  | .conflict reason => { blocked := some reason }

/-- Morphism implementation map `storeImplement` (`main.tex`, lines 168–177). -/
def storeImplement : ∀ {s t : StoreSpec} (change : StoreChange s t) (c : StoreChoice s),
    (⟨s, c⟩ : StorePartialObj) ⟶ ⟨t, storeTransport change c⟩
  | _, _, .stay _, _ => Migration.noMigration
  | _, _, .persist, c => Migration.steps (persistEffects c)
  | _, _, .replicate, c => Migration.steps (replicateEffects c)
  | _, _, .persistAndReplicate, c => Migration.steps (onePass c)

/-- Every case of staged vs. one-pass effect composition holds definitionally (`main.tex`, lines
166 and 187–188). -/
theorem combineEffects_persist_replicate (c : StoreChoice .plain) :
    combineEffects (persistEffects c) (replicateEffects (persistChoice c)) = onePass c := by
  cases c with
  | plainChoice b ser cache =>
    cases b <;> cases ser <;> rfl
  | conflict reason =>
    rfl

/-- Equation (3) for `storeImplement`. -/
theorem storeImplement_id (s : StoreSpec) (c : StoreChoice s) :
    storeImplement (𝟙 s) c = 𝟙 (⟨s, c⟩ : StorePartialObj) := by
  rfl

/-- Equation (4) (`storeImplementComp`) for `storeImplement` (`main.tex`, lines 159–189). -/
theorem storeImplement_comp {a b c : StoreSpec} (f : a ⟶ b) (g : b ⟶ c) (x : StoreChoice a) :
    storeImplement (f ≫ g) x =
      storeImplement f x ≫ storeImplement g (storeTransport f x) ≫
        eqToHom (congrArg (fun ch ↦ (⟨c, ch⟩ : StorePartialObj))
          (storeTransport_comp f g x).symm) := by
  cases f <;> cases g
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · cases x with
    | plainChoice bk ser cache =>
      cases bk <;> cases ser <;> rfl
    | conflict reason =>
      rfl
  · rfl
  · rfl

/-- The running store migration cofunctor packaged as a `PartialImplementation`
(`main.tex`, Section 4). -/
@[expose]
def storePartialImpl : PartialImplementation.{0} StoreSpec StorePartialObj where
  choice := StoreChoice
  transport := storeTransport
  transport_id := storeTransport_id
  transport_comp := storeTransport_comp
  implObj s c := ⟨s, c⟩
  implObj_bijective := by
    refine ⟨?_, ?_⟩
    · rintro ⟨s₁, c₁⟩ ⟨s₂, c₂⟩ h
      cases h
      rfl
    · rintro ⟨s, c⟩
      exact ⟨⟨s, c⟩, rfl⟩
  implement := storeImplement
  implement_id _ _ := by rfl
  implement_comp := storeImplement_comp

/-- The running store migration example as a Clarke pointwise cofunctor. -/
def storeCofunctor : Cofunctor StoreSpec StorePartialObj where
  obj x := x.spec
  cod x {_} f := ⟨_, storeTransport f x.choice⟩
  hom x {_} f := storeImplement f x.choice
  obj_cod _ {_} _ := rfl
  cod_id _ := rfl
  hom_id x := by
    cases x
    rfl
  cod_comp x {_ _} f g := by
    cases x with
    | mk s ch =>
      simp only [eqToHom_refl, Category.id_comp, storeTransport_comp]
  hom_comp x {_ _} f g := by
    cases x with
    | mk s ch =>
      change storeImplement (f ≫ g) ch =
        storeImplement f ch ≫ storeImplement g (storeTransport f ch) ≫ eqToHom _
      exact storeImplement_comp f g ch

/-- Staged-vs-one-pass equality on `c₀` (`main.tex`, lines 160–165). -/
theorem staged_eq_onePass_c₀ :
    storeImplement StoreChange.persistAndReplicate storeC₀ =
      storeImplement StoreChange.persist storeC₀ ≫
        storeImplement StoreChange.replicate storeC₁ := by
  rfl

/-- Rejection of a broken one-pass flat-file plan (`main.tex`, line 166): a one-pass plan that
refuses a flat-file backend without creating the durable store disagrees with the staged composite
`persist ≫ replicate`, so it violates the cofunctor composition law (4). -/
theorem bad_onePass_rejected (cache : Cache) :
    let badPlan : Effects := { serialiserOpen := true, blocked := some replicationConflictMsg }
    (Migration.steps badPlan :
        (⟨.plain, StoreChoice.plainChoice .flatFile none cache⟩ : StorePartialObj) ⟶
          ⟨.distributed, StoreChoice.conflict replicationConflictMsg⟩) ≠
      storeImplement StoreChange.persist (StoreChoice.plainChoice .flatFile none cache) ≫
        storeImplement StoreChange.replicate
          (storeTransport StoreChange.persist (StoreChoice.plainChoice .flatFile none cache)) := by
  intro badPlan h
  have h1 : badPlan = combineEffects
      (persistEffects (StoreChoice.plainChoice .flatFile none cache))
      (replicateEffects (persistChoice (StoreChoice.plainChoice .flatFile none cache))) := by
    exact Migration.steps.inj h
  rw [combineEffects_persist_replicate] at h1
  have hdur : badPlan.durableStore = true := congrArg Effects.durableStore h1
  exact Bool.false_ne_true hdur

end MigrationCategory

section RefinementArrows

/-- General in-fibre refinement arrow committing open `serialiser` and `protocol` holes over
`ReplicatedStore` (`main.tex`, lines 190–198). -/
def refineDistributed (b : Backend) (cache : Cache) (ser : Serialiser) (proto : Protocol) :
    (⟨.distributed, StoreChoice.distributedChoice b none cache none⟩ : StorePartialObj) ⟶
      ⟨.distributed, StoreChoice.distributedChoice b (some ser) cache (some proto)⟩ :=
  Migration.steps { committedSerialiser := some ser, committedProtocol := some proto }

/-- The specific refinement arrow `refine : I(ReplicatedStore, c₂) ⟶ I(ReplicatedStore, c̄₂)`
committing `serialiser := CBOR` and `protocol := Raft` (`main.tex`, lines 192–198). -/
def storeRefine :
    (⟨.distributed, storeC₂⟩ : StorePartialObj) ⟶ ⟨.distributed, storeC₂Bar⟩ :=
  refineDistributed .sqlite .lru .cbor .raft

/-- There is no morphism in the category of elements `∫_S StoreChoice` from `(Distributed, c₂)` to
`(Distributed, c̄₂)`, because `𝟙 Distributed` is the unique endomorphism of `Distributed` in
`StoreSpec` and its transport fixes `c₂ ≠ c̄₂` (`main.tex`, line 198). -/
theorem no_elements_hom_c₂_to_c₂Bar :
    IsEmpty ((storePartialImpl.choiceFunctor.elementsMk .distributed storeC₂) ⟶
      (storePartialImpl.choiceFunctor.elementsMk .distributed storeC₂Bar)) := by
  refine ⟨fun f ↦ ?_⟩
  have hid : f.hom = 𝟙 StoreSpec.distributed := storeChange_distributed_end_eq_id f.hom
  have hval : storeC₂ = storeC₂Bar := by
    have h := f.map_val
    rw [hid] at h
    exact h
  exact (by decide : storeC₂ ≠ storeC₂Bar) hval

/-- The refinement arrow `storeRefine` is never in the image of the comparison functor
`q : ∫_S StoreChoice ⥤ P` (`main.tex`, line 198). -/
theorem storeRefine_not_in_comparisonFunctor_range :
    ¬ ∃ (f : (storePartialImpl.choiceFunctor.elementsMk .distributed storeC₂) ⟶
        (storePartialImpl.choiceFunctor.elementsMk .distributed storeC₂Bar)),
        storePartialImpl.comparisonFunctor.map f = storeRefine := by
  rintro ⟨f, _⟩
  exact no_elements_hom_c₂_to_c₂Bar.false f

/-- Consequently, the comparison functor `q : ∫_S StoreChoice ⥤ P` for the running store
cofunctor is strictly bijective on objects and not full (`main.tex`, lines 55 and 198). -/
theorem storeComparisonFunctor_not_full :
    ¬ storePartialImpl.comparisonFunctor.Full := by
  intro hfull
  have := hfull.map_surjective
    (X := storePartialImpl.choiceFunctor.elementsMk .distributed storeC₂)
    (Y := storePartialImpl.choiceFunctor.elementsMk .distributed storeC₂Bar)
    storeRefine
  exact storeRefine_not_in_comparisonFunctor_range this

/-- Full end-to-end migration plan from `c₀` through `persist`, `replicate`, and `storeRefine`
(`main.tex`, lines 200–209): both the staged plan and the one-pass plan composed with `storeRefine`
produce the exact 7-step effect record. -/
theorem full_migration_plan_effects :
    (storeImplement StoreChange.persist storeC₀ ≫
        storeImplement StoreChange.replicate storeC₁) ≫ storeRefine =
      Migration.steps
        { serialiserOpen := true
          durableStore := true
          transactionLog := true
          firstReplica := true
          protocolOpen := true
          blocked := none
          committedSerialiser := some .cbor
          committedProtocol := some .raft } := by
  rfl

/-- Equivalent one-pass-plus-refinement migration plan equality (`main.tex`, lines 198–209). -/
theorem full_onePass_plan_effects :
    storeImplement StoreChange.persistAndReplicate storeC₀ ≫ storeRefine =
      (storeImplement StoreChange.persist storeC₀ ≫
        storeImplement StoreChange.replicate storeC₁) ≫ storeRefine := by
  rfl

end RefinementArrows

/-! ### Intended-Domain Non-Vacuity Witnesses Across Sections 2–4 -/

section IntendedDomainWitnesses

/-- The pointwise cofunctor obtained from `storePartialImpl` via the general equivalence
`PartialImplementation.toCofunctor` agrees literally with `storeCofunctor`. -/
theorem storePartialImpl_toCofunctor_eq :
    storePartialImpl.toCofunctor = storeCofunctor := by
  refine Cofunctor.ext ?_ (fun x {B} f ↦ ?_)
  · funext x
    cases x with
    | mk s ch =>
      exact storePartialImpl.toCofunctor_obj_implObj s ch
  · cases x with
    | mk s ch =>
      let hobj : storePartialImpl.toCofunctor.obj ⟨s, ch⟩ = s :=
        storePartialImpl.toCofunctor_obj_implObj s ch
      have hf : f = eqToHom hobj ≫ (eqToHom hobj.symm ≫ f) := by
        rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      exact (congrArg (storePartialImpl.toCofunctor.lift ⟨s, ch⟩) hf).trans
        (storePartialImpl.toCofunctor_lift_implObj s ch (eqToHom hobj.symm ≫ f))

/-- Concrete intended-domain witness for Clarke's span and identity-on-objects span presentations
on the non-trivial 3-object specification category `StoreSpec`. -/
theorem storeSpan_nondegenerate :
    storeC₂ ≠ storeC₂Bar ∧
      storeCofunctor.toSpan.toCofunctor = storeCofunctor ∧
      storeCofunctor.toIdentityOnObjectsSpan.toCofunctor = storeCofunctor ∧
      IsDiscreteOpfibration (Functor.Elements.π storePartialImpl.choiceFunctor) :=
  ⟨by decide, storeCofunctor.toSpan_toCofunctor,
    storeCofunctor.toIdentityOnObjectsSpan_toCofunctor,
    isDiscreteOpfibration_elements_π storePartialImpl.choiceFunctor⟩

/-- Concrete non-degenerate witness for the constant-parameter specialization (`main.tex:92`)
on `StoreSpec` with global parameter `Backend` (`sqlite ≠ flatFile`). -/
theorem constParam_nondegenerate_witness :
    ∃ (I : PartialImplementation.{0} StoreSpec (StoreSpec × Discrete Backend))
      (e : ∀ A, I.choice A ≃ Backend)
      (he : ∀ {A B : StoreSpec} (f : A ⟶ B) (c : I.choice A), e B (I.transport f c) = e A c),
      Backend.sqlite ≠ Backend.flatFile ∧
      Function.Bijective (I.toProdDiscreteFunctor Backend e he).obj ∧
      I.toProdDiscreteFunctor Backend e he = 𝟭 (StoreSpec × Discrete Backend) := by
  let I := PartialImplementation.ofBijectiveProdDiscreteFunctor
    (S := StoreSpec) (Q := Backend) (P := StoreSpec × Discrete Backend)
    (𝟭 (StoreSpec × Discrete Backend)) Function.bijective_id
  refine ⟨I, fun _ ↦ _root_.Equiv.refl Backend, fun _ _ ↦ rfl, by decide,
    I.toProdDiscreteFunctor_obj_bijective Backend (fun _ ↦ _root_.Equiv.refl Backend)
      (fun _ _ ↦ rfl),
    PartialImplementation.ofBijectiveProdDiscreteFunctor_toProdDiscreteFunctor
      (𝟭 (StoreSpec × Discrete Backend)) Function.bijective_id⟩

/-- Concrete non-degenerate witness for the singleton-choice specialization (`main.tex:92–96`)
on the 3-object category `StoreSpec` (`plain ≠ distributed`). -/
theorem singletonChoice_nondegenerate_witness :
    ∃ (I : PartialImplementation.{0} StoreSpec StoreSpec) (_ : ∀ A, Unique (I.choice A)),
      StoreSpec.plain ≠ StoreSpec.distributed ∧
      Function.Bijective I.toFunctorOfUnique.obj ∧
      I.toFunctorOfUnique = 𝟭 StoreSpec := by
  let I := PartialImplementation.ofBijectiveFunctor.{0}
    (S := StoreSpec) (P := StoreSpec) (𝟭 StoreSpec) Function.bijective_id
  have huniq : ∀ A, Unique (I.choice A) := fun _ ↦
    { default := PUnit.unit
      uniq := fun a ↦ by cases a; rfl }
  refine ⟨I, huniq, by decide,
    @PartialImplementation.toFunctorOfUnique_obj_bijective _ _ _ _ I huniq,
    PartialImplementation.ofBijectiveFunctor_toFunctorOfUnique.{0}
      (𝟭 StoreSpec) Function.bijective_id⟩

/-- Concrete intended-domain witness for the Peanut Gallery factorization (`main.tex:114–116`):
factoring the forgetful projection `G = π : ∫_S StoreChoice ⥤ StoreSpec` through
`InducedPartialCat G` keeps `(Distributed, c₂)` and `(Distributed, c̄₂)` distinct even though they
share identical image `StoreSpec.distributed` under `G`, yielding a non-full comparison functor. -/
theorem peanutGallery_sameBehaviour_witness :
    let G := Functor.Elements.π storePartialImpl.choiceFunctor
    let x := storePartialImpl.choiceFunctor.elementsMk .distributed storeC₂
    let y := storePartialImpl.choiceFunctor.elementsMk .distributed storeC₂Bar
    InducedPartialCat.mk (G := G) x ≠ InducedPartialCat.mk (G := G) y ∧
      (InducedPartialCat.semanticsFunctor G).obj ⟨x⟩ =
        (InducedPartialCat.semanticsFunctor G).obj ⟨y⟩ ∧
      Nonempty (InducedPartialCat.mk (G := G) x ≅ InducedPartialCat.mk (G := G) y) ∧
      ¬ (PartialImplementation.ofElementsFunctor G).comparisonFunctor.Full ∧
      PartialImplementation.ofElementsFunctorToElements G ⋙
          (PartialImplementation.ofElementsFunctor G).comparisonFunctor ⋙
          InducedPartialCat.semanticsFunctor G = G := by
  intro G x y
  have hne : x ≠ y := by
    intro h
    have hobj := congrArg storePartialImpl.objEquiv h
    rw [storePartialImpl.objEquiv_apply, storePartialImpl.objEquiv_apply] at hobj
    exact (by decide : (⟨.distributed, storeC₂⟩ : StorePartialObj) ≠ ⟨.distributed, storeC₂Bar⟩)
      hobj
  have hdist := PartialImplementation.ofElementsFunctor_distinguishes_same_behaviour G hne rfl
  exact ⟨hdist.1, hdist.2.1, hdist.2.2,
    PartialImplementation.ofElementsFunctor_comparison_not_full G no_elements_hom_c₂_to_c₂Bar rfl,
    PartialImplementation.ofElementsFunctor_factorization G⟩

end IntendedDomainWitnesses

end Papers.arxiv_2608_27180
