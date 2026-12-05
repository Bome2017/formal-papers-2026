module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Marmsoler, "Isabelle/STARK: A
   Formalization of zk-STARK in Isabelle/HOL", arXiv:2608.01965,
   https://arxiv.org/abs/2608.01965. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Languages.Probabilistic.RandomOracle.Programming
public import CslibFrontier.Probability.PMF.Uniform
public import Papers.arxiv_2608_01965.ProbMonad
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup

/-!
# Channel, Transcript, Random Oracle, and Prefix-Target Accounting

Formalizes the channel state, transcript send/read operations, sponge-chained random-oracle
interface, freshness/collision predicates, causal precedence, unique sponge-chain decoding,
and single-call WP probability bounds corresponding to `Core/Hash_Monad.thy`,
`Core/Channel_Core.thy`, `Core/Channel_Transcript.thy`, and `Soundness/Soundness_Oracle_*.thy`
of `arXiv:2608.01965` (Sections 3.3, 6.1, 7.2, and Appendix C).

## Main definitions

* `Papers.arxiv_2608_01965.HashKey`, `OracleEvent`, `OracleLog`, `ChannelState`:
  domain-separated random-oracle keys, chronological oracle log, and channel state.
* `Papers.arxiv_2608_01965.hashOracle`, `queryBatchOracle`, `send`, `sendList`, `read`,
  `readList`, `absorb`, `challenge`, `getQueryBatch`: channel and Fiat–Shamir monad operations.
* `Papers.arxiv_2608_01965.FreshHitsKnownLog`, `PrefixTargetHitField`, `PrefixTargetHitQuery`,
  `AbsorbChain`: random-oracle freshness, prefix-fixed target events, and sponge chain decoding.

## Main results

* `not_hasOutputCollision_of_not_freshHitsKnown`: freshness implies zero
  `Cslib.RandomOracle.HasOutputCollision`.
* `causal_precedence_of_not_freshHitsKnown`, `absorbChain_unique`, `absorbChain_of_prefix`:
  strict causal ordering and unique sponge-chain decoding under `¬ FreshHitsKnownLog`.
* `wpSuccess_hashOracle_freshHitsKnown_le`, `wpSuccess_hashOracle_prefixTarget_le`,
  `wpSuccess_queryBatchOracle_prefixTarget_le`: single-call WP bounds.
-/

public section

namespace Papers.arxiv_2608_01965

open scoped ENNReal
open Finset Cslib.RandomOracle Cslib.Probability

/-! ### Random-oracle keys, chronological oracle log, and freshness predicates -/

/-- Domain-separated random-oracle keys for Merkle leaves, Merkle internal nodes, sponge
absorption, and Fiat–Shamir challenges. -/
inductive HashKey (F : Type*) where
  /-- Leaf hash key for a table element. -/
  | leaf (v : F)
  /-- Internal Merkle node hash key for child digests `(l, r)`. -/
  | node (l r : F)
  /-- Fiat–Shamir sponge absorption key for `(state, msg)`. -/
  | absorb (st msg : F)
  /-- Fiat–Shamir scalar challenge key for `(tag, state)`. -/
  | challenge (tag : ℕ) (st : F)
  deriving DecidableEq

/-- A single fresh query recorded in the chronological random-oracle log. -/
inductive OracleEvent (F : Type*) (numQueries : ℕ) where
  /-- A fresh field-valued oracle query `(key, val)`. -/
  | field (key : HashKey F) (val : F)
  /-- A fresh query-batch oracle call `(state, vals)`. -/
  | queryBatch (state : F) (vals : Fin numQueries → F)

/-- Chronological random-oracle log with the most recent fresh query at the head. -/
abbrev OracleLog (F : Type*) (numQueries : ℕ) : Type _ :=
  List (OracleEvent F numQueries)

section OracleLogDefs

variable {F : Type*} {numQueries : ℕ}

/-- Look up the value recorded for a field oracle key `k` in `log`. -/
@[expose] def fieldLookup [DecidableEq F] : OracleLog F numQueries → HashKey F → Option F
  | [], _ => none
  | .field k' v :: rest, k => if k' = k then some v else fieldLookup rest k
  | .queryBatch _ _ :: rest, k => fieldLookup rest k

/-- Look up the query-batch vector recorded for sponge state `st` in `log`. -/
@[expose] def queryLookup [DecidableEq F] :
    OracleLog F numQueries → F → Option (Fin numQueries → F)
  | [], _ => none
  | .field _ _ :: rest, st => queryLookup rest st
  | .queryBatch st' vs :: rest, st => if st' = st then some vs else queryLookup rest st

/-- Extract the association list of `(key, val)` pairs for field oracle queries, compatible with
`Cslib.RandomOracle.HasOutputCollision`. -/
@[expose] def fieldPairs : OracleLog F numQueries → List (HashKey F × F)
  | [] => []
  | .field k v :: rest => (k, v) :: fieldPairs rest
  | .queryBatch _ _ :: rest => fieldPairs rest

/-- Number of fresh field-oracle queries recorded in `log`. -/
@[expose] def fieldQueryCount (log : OracleLog F numQueries) : ℕ :=
  (fieldPairs log).length

/-- Number of fresh query-batch oracle calls recorded in `log`. -/
@[expose] def batchQueryCount : OracleLog F numQueries → ℕ
  | [] => 0
  | .field _ _ :: rest => batchQueryCount rest
  | .queryBatch _ _ :: rest => batchQueryCount rest + 1

theorem fieldQueryCount_add_batchQueryCount (log : OracleLog F numQueries) :
    fieldQueryCount log + batchQueryCount log = log.length := by
  induction log with
  | nil => rfl
  | cons ev rest ih =>
      cases ev with
      | field _ _ =>
          simp only [fieldQueryCount, fieldPairs, List.length_cons, batchQueryCount] at ih ⊢
          omega
      | queryBatch _ _ =>
          simp only [fieldQueryCount, fieldPairs, batchQueryCount, List.length_cons] at ih ⊢
          omega

/-- Well-formedness of an oracle log: every freshly prepended key was absent from the prior log. -/
inductive OracleLogWellFormed [DecidableEq F] : OracleLog F numQueries → Prop where
  /-- The empty log is well-formed. -/
  | nil : OracleLogWellFormed []
  /-- Prepending a fresh field entry preserves well-formedness. -/
  | consField {log : OracleLog F numQueries} {k : HashKey F} {v : F} :
      OracleLogWellFormed log → fieldLookup log k = none →
      OracleLogWellFormed (.field k v :: log)
  /-- Prepending a fresh query-batch entry preserves well-formedness. -/
  | consBatch {log : OracleLog F numQueries} {st : F} {vs : Fin numQueries → F} :
      OracleLogWellFormed log → queryLookup log st = none →
      OracleLogWellFormed (.queryBatch st vs :: log)

/-- `log₂` extends `log₁` monotonically by prepending new fresh events. -/
@[expose] def OracleLogExtends (log₁ log₂ : OracleLog F numQueries) : Prop :=
  ∃ newer, log₂ = newer ++ log₁

theorem oracleLogExtends_refl (log : OracleLog F numQueries) :
    OracleLogExtends log log :=
  ⟨[], rfl⟩

theorem oracleLogExtends_trans {l₁ l₂ l₃ : OracleLog F numQueries}
    (h₁₂ : OracleLogExtends l₁ l₂) (h₂₃ : OracleLogExtends l₂ l₃) :
    OracleLogExtends l₁ l₃ := by
  rcases h₁₂ with ⟨p₁, rfl⟩
  rcases h₂₃ with ⟨p₂, rfl⟩
  exact ⟨p₂ ++ p₁, by simp [List.append_assoc]⟩

theorem oracleLogExtends_cons (ev : OracleEvent F numQueries) (log : OracleLog F numQueries) :
    OracleLogExtends log (ev :: log) :=
  ⟨[ev], rfl⟩

theorem oracleLogWellFormed_of_append [DecidableEq F] {newer rest : OracleLog F numQueries}
    (hwf : OracleLogWellFormed (newer ++ rest)) :
    OracleLogWellFormed rest := by
  induction newer with
  | nil => exact hwf
  | cons ev tl ih =>
      cases hwf with
      | consField h _ => exact ih h
      | consBatch h _ => exact ih h

theorem mem_of_fieldLookup_eq_some [DecidableEq F] {log : OracleLog F numQueries}
    {k : HashKey F} {v : F} (h : fieldLookup log k = some v) :
    OracleEvent.field k v ∈ log := by
  induction log with
  | nil => simp [fieldLookup] at h
  | cons ev rest ih =>
      cases ev with
      | field k' v' =>
          simp only [fieldLookup] at h
          split_ifs at h with hk
          · subst hk
            cases h
            exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih h)
      | queryBatch _ _ =>
          exact List.mem_cons_of_mem _ (ih h)

theorem mem_of_queryLookup_eq_some [DecidableEq F] {log : OracleLog F numQueries}
    {st : F} {vs : Fin numQueries → F} (h : queryLookup log st = some vs) :
    OracleEvent.queryBatch st vs ∈ log := by
  induction log with
  | nil => simp [queryLookup] at h
  | cons ev rest ih =>
      cases ev with
      | field _ _ => exact List.mem_cons_of_mem _ (ih h)
      | queryBatch st' vs' =>
          simp only [queryLookup] at h
          split_ifs at h with hst
          · subst hst
            cases h
            exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih h)

theorem fieldLookup_eq_some_of_mem [DecidableEq F] {log : OracleLog F numQueries}
    (hwf : OracleLogWellFormed log) {k : HashKey F} {v : F}
    (hmem : OracleEvent.field k v ∈ log) :
    fieldLookup log k = some v := by
  induction hwf with
  | nil => cases hmem
  | @consField rest k' v' hwf' hnone ih =>
      rcases List.mem_cons.mp hmem with heq | hmem'
      · cases heq
        simp [fieldLookup]
      · simp only [fieldLookup]
        split_ifs with hk
        · subst hk
          have hsome := ih hmem'
          rw [hnone] at hsome
          cases hsome
        · exact ih hmem'
  | consBatch _ _ ih =>
      rcases List.mem_cons.mp hmem with heq | hmem'
      · cases heq
      · exact ih hmem'

theorem queryLookup_eq_some_of_mem [DecidableEq F] {log : OracleLog F numQueries}
    (hwf : OracleLogWellFormed log) {st : F} {vs : Fin numQueries → F}
    (hmem : OracleEvent.queryBatch st vs ∈ log) :
    queryLookup log st = some vs := by
  induction hwf with
  | nil => cases hmem
  | consField _ _ ih =>
      rcases List.mem_cons.mp hmem with heq | hmem'
      · cases heq
      · exact ih hmem'
  | @consBatch rest st' vs' hwf' hnone ih =>
      rcases List.mem_cons.mp hmem with heq | hmem'
      · cases heq
        simp [queryLookup]
      · simp only [queryLookup]
        split_ifs with hst
        · subst hst
          have hsome := ih hmem'
          rw [hnone] at hsome
          cases hsome
        · exact ih hmem'

theorem fieldLookup_mono [DecidableEq F] {l₁ l₂ : OracleLog F numQueries}
    (hwf : OracleLogWellFormed l₂) (hext : OracleLogExtends l₁ l₂)
    {k : HashKey F} {v : F} (h : fieldLookup l₁ k = some v) :
    fieldLookup l₂ k = some v := by
  rcases hext with ⟨newer, rfl⟩
  exact fieldLookup_eq_some_of_mem hwf (List.mem_append_right newer (mem_of_fieldLookup_eq_some h))

theorem queryLookup_mono [DecidableEq F] {l₁ l₂ : OracleLog F numQueries}
    (hwf : OracleLogWellFormed l₂) (hext : OracleLogExtends l₁ l₂)
    {st : F} {vs : Fin numQueries → F} (h : queryLookup l₁ st = some vs) :
    queryLookup l₂ st = some vs := by
  rcases hext with ⟨newer, rfl⟩
  exact queryLookup_eq_some_of_mem hwf (List.mem_append_right newer (mem_of_queryLookup_eq_some h))

theorem mem_fieldPairs_iff {log : OracleLog F numQueries} {k : HashKey F} {v : F} :
    (k, v) ∈ fieldPairs log ↔ OracleEvent.field k v ∈ log := by
  induction log with
  | nil => simp [fieldPairs]
  | cons ev rest ih =>
      cases ev with
      | field k' v' => simp [fieldPairs, ih]
      | queryBatch _ _ => simp [fieldPairs, ih]

/-- Field digests appearing inside a `HashKey`. -/
@[expose] def hashKeyDigests [DecidableEq F] : HashKey F → Finset F
  | .leaf _ => ∅
  | .node l r => {l, r}
  | .absorb st msg => {st, msg}
  | .challenge _ st => {st}

theorem card_hashKeyDigests_le [DecidableEq F] (k : HashKey F) :
    (hashKeyDigests k).card ≤ 2 := by
  cases k with
  | leaf _ => simp [hashKeyDigests]
  | node l r =>
      simpa [hashKeyDigests] using (Finset.card_insert_le l ({r} : Finset F))
  | absorb st msg =>
      simpa [hashKeyDigests] using (Finset.card_insert_le st ({msg} : Finset F))
  | challenge _ st => simp [hashKeyDigests]

/-- Input digests referenced by an oracle event (excluding its freshly sampled output). -/
@[expose] def eventInputDigests [DecidableEq F] : OracleEvent F numQueries → Finset F
  | .field k _ => hashKeyDigests k
  | .queryBatch st _ => {st}

/-- All digests referenced or produced by an oracle event. -/
@[expose] def eventDigests [DecidableEq F] : OracleEvent F numQueries → Finset F
  | .field k v => insert v (hashKeyDigests k)
  | .queryBatch st _ => {st}

theorem eventInputDigests_subset_eventDigests [DecidableEq F] (ev : OracleEvent F numQueries) :
    eventInputDigests ev ⊆ eventDigests ev := by
  cases ev with
  | field k v => exact Finset.subset_insert v (hashKeyDigests k)
  | queryBatch st _ => exact Finset.Subset.rfl

theorem card_eventDigests_le [DecidableEq F] (ev : OracleEvent F numQueries) :
    (eventDigests ev).card ≤ 3 := by
  cases ev with
  | field k v =>
      exact (Finset.card_insert_le v (hashKeyDigests k)).trans
        (Nat.add_le_add_right (card_hashKeyDigests_le k) 1)
  | queryBatch st _ => simp [eventDigests]

/-- Set of all digests known from prior oracle events in `log`. -/
@[expose] def knownDigestsLog [DecidableEq F] : OracleLog F numQueries → Finset F
  | [] => ∅
  | ev :: rest => eventDigests ev ∪ knownDigestsLog rest

theorem eventDigests_subset_knownDigestsLog [DecidableEq F] {ev : OracleEvent F numQueries}
    {log : OracleLog F numQueries} (hmem : ev ∈ log) :
    eventDigests ev ⊆ knownDigestsLog log := by
  induction log with
  | nil => cases hmem
  | cons hd tl ih =>
      rcases List.mem_cons.mp hmem with rfl | htl
      · exact Finset.subset_union_left
      · exact (ih htl).trans Finset.subset_union_right

theorem knownDigestsLog_subset_of_extends [DecidableEq F] {l₁ l₂ : OracleLog F numQueries}
    (hext : OracleLogExtends l₁ l₂) :
    knownDigestsLog l₁ ⊆ knownDigestsLog l₂ := by
  rcases hext with ⟨newer, rfl⟩
  induction newer with
  | nil => exact Finset.Subset.rfl
  | cons ev tl ih => exact ih.trans Finset.subset_union_right

theorem card_knownDigestsLog_le [DecidableEq F] (log : OracleLog F numQueries) :
    (knownDigestsLog log).card ≤ 3 * log.length := by
  induction log with
  | nil => simp [knownDigestsLog]
  | cons ev rest ih =>
      calc (knownDigestsLog (ev :: rest)).card
          ≤ (eventDigests ev).card + (knownDigestsLog rest).card := Finset.card_union_le _ _
        _ ≤ 3 + 3 * rest.length := Nat.add_le_add (card_eventDigests_le ev) ih
        _ = 3 * (ev :: rest).length := by simp [Nat.mul_add]; omega

/-- Forbidden field outputs when sampling a fresh answer for key `k` on log `log`:
zero, any previously known digest, or any input digest inside `k`. -/
@[expose] def forbiddenFieldSet [Zero F] [DecidableEq F]
    (log : OracleLog F numQueries) (k : HashKey F) : Finset F :=
  insert 0 (knownDigestsLog log ∪ hashKeyDigests k)

theorem card_forbiddenFieldSet_le [Zero F] [DecidableEq F]
    (log : OracleLog F numQueries) (k : HashKey F) :
    (forbiddenFieldSet log k).card ≤ 3 * log.length + 3 := by
  have h1 : (forbiddenFieldSet log k).card ≤ (knownDigestsLog log ∪ hashKeyDigests k).card + 1 :=
    Finset.card_insert_le _ _
  have h2 : (knownDigestsLog log ∪ hashKeyDigests k).card ≤
      (knownDigestsLog log).card + (hashKeyDigests k).card :=
    Finset.card_union_le _ _
  have h3 := card_knownDigestsLog_le log
  have h4 := card_hashKeyDigests_le k
  omega

/-- Bad random-oracle freshness event: some fresh field-oracle query in `log` returned `0`,
collided with a previously known digest, or hit one of its own input digests. -/
@[expose] def FreshHitsKnownLog [Zero F] [DecidableEq F] (log : OracleLog F numQueries) : Prop :=
  ∃ newer k v rest,
    log = newer ++ (OracleEvent.field k v :: rest) ∧ v ∈ forbiddenFieldSet rest k

theorem freshHitsKnownLog_nil [Zero F] [DecidableEq F] :
    ¬ FreshHitsKnownLog ([] : OracleLog F numQueries) := by
  rintro ⟨newer, k, v, rest, h, _⟩
  cases newer <;> simp at h

theorem freshHitsKnownLog_cons_field_iff [Zero F] [DecidableEq F]
    (k : HashKey F) (v : F) (log : OracleLog F numQueries) :
    FreshHitsKnownLog (OracleEvent.field k v :: log) ↔
      v ∈ forbiddenFieldSet log k ∨ FreshHitsKnownLog log := by
  constructor
  · rintro ⟨newer, k', v', rest, heq, hforb⟩
    cases newer with
    | nil =>
        simp only [List.nil_append, List.cons.injEq] at heq
        rcases heq with ⟨hev, rfl⟩
        cases hev
        exact Or.inl hforb
    | cons hd tl =>
        simp only [List.cons_append, List.cons.injEq] at heq
        exact Or.inr ⟨tl, k', v', rest, heq.2, hforb⟩
  · rintro (hforb | ⟨newer, k', v', rest, heq, hforb⟩)
    · exact ⟨[], k, v, log, rfl, hforb⟩
    · exact ⟨OracleEvent.field k v :: newer, k', v', rest, by simp [heq], hforb⟩

theorem freshHitsKnownLog_cons_batch_iff [Zero F] [DecidableEq F]
    (st : F) (vs : Fin numQueries → F) (log : OracleLog F numQueries) :
    FreshHitsKnownLog (OracleEvent.queryBatch st vs :: log) ↔ FreshHitsKnownLog log := by
  constructor
  · rintro ⟨newer, k', v', rest, heq, hforb⟩
    cases newer with
    | nil =>
        simp only [List.nil_append, List.cons.injEq] at heq
        cases heq.1
    | cons hd tl =>
        simp only [List.cons_append, List.cons.injEq] at heq
        exact ⟨tl, k', v', rest, heq.2, hforb⟩
  · rintro ⟨newer, k', v', rest, heq, hforb⟩
    exact ⟨OracleEvent.queryBatch st vs :: newer, k', v', rest, by simp [heq], hforb⟩

theorem freshHitsKnownLog_mono [Zero F] [DecidableEq F] {l₁ l₂ : OracleLog F numQueries}
    (hext : OracleLogExtends l₁ l₂) (h : FreshHitsKnownLog l₁) :
    FreshHitsKnownLog l₂ := by
  rcases hext with ⟨newer, rfl⟩
  rcases h with ⟨n', k, v, rest, rfl, hforb⟩
  exact ⟨newer ++ n', k, v, rest, by simp [List.append_assoc], hforb⟩

/-- Under `¬ FreshHitsKnownLog`, no field-oracle query outputs `0`. -/
theorem field_val_ne_zero_of_not_freshHitsKnown [Zero F] [DecidableEq F]
    {log : OracleLog F numQueries} (hclean : ¬ FreshHitsKnownLog log)
    {k : HashKey F} {v : F} (hmem : OracleEvent.field k v ∈ log) :
    v ≠ 0 := by
  intro hv0
  subst hv0
  obtain ⟨newer, rest, rfl⟩ := List.append_of_mem hmem
  exact hclean ⟨newer, k, 0, rest, rfl, Finset.mem_insert_self 0 _⟩

/-- Under `¬ FreshHitsKnownLog` and well-formedness, `fieldPairs log` has no output collision
(`Cslib.RandomOracle.HasOutputCollision`). -/
theorem not_hasOutputCollision_of_not_freshHitsKnown [Zero F] [DecidableEq F]
    {log : OracleLog F numQueries} (hwf : OracleLogWellFormed log)
    (hclean : ¬ FreshHitsKnownLog log) :
    ¬ HasOutputCollision (fieldPairs log) := by
  intro ⟨e₁, he₁, e₂, he₂, hkne, hveq⟩
  induction hwf with
  | nil => cases he₁
  | @consField rest k v hwf' hnone ih =>
      rw [freshHitsKnownLog_cons_field_iff] at hclean
      push Not at hclean
      simp only [fieldPairs, List.mem_cons] at he₁ he₂
      rcases he₁ with rfl | he₁' <;> rcases he₂ with rfl | he₂'
      · exact hkne rfl
      · have hmem₂ : OracleEvent.field e₂.1 e₂.2 ∈ rest := mem_fieldPairs_iff.mp he₂'
        have hv_in : v ∈ knownDigestsLog rest := by
          have hself : e₂.2 ∈ eventDigests (numQueries := numQueries)
              (OracleEvent.field e₂.1 e₂.2) :=
            Finset.mem_insert_self _ _
          exact eventDigests_subset_knownDigestsLog hmem₂ (hveq ▸ hself)
        exact hclean.1 (Finset.mem_insert_of_mem (Finset.mem_union_left _ hv_in))
      · have hmem₁ : OracleEvent.field e₁.1 e₁.2 ∈ rest := mem_fieldPairs_iff.mp he₁'
        have hv_in : v ∈ knownDigestsLog rest := by
          have hself : e₁.2 ∈ eventDigests (numQueries := numQueries)
              (OracleEvent.field e₁.1 e₁.2) :=
            Finset.mem_insert_self _ _
          exact eventDigests_subset_knownDigestsLog hmem₁ (hveq.symm ▸ hself)
        exact hclean.1 (Finset.mem_insert_of_mem (Finset.mem_union_left _ hv_in))
      · exact ih hclean.2 he₁' he₂'
  | consBatch _ _ ih =>
      rw [freshHitsKnownLog_cons_batch_iff] at hclean
      exact ih hclean he₁ he₂

/-- Unique preimage key for any field digest in a collision-free log. -/
theorem eq_key_of_fieldLookup_eq_some [Zero F] [DecidableEq F]
    {log : OracleLog F numQueries} (hwf : OracleLogWellFormed log)
    (hclean : ¬ FreshHitsKnownLog log) {k₁ k₂ : HashKey F} {v : F}
    (h₁ : fieldLookup log k₁ = some v) (h₂ : fieldLookup log k₂ = some v) :
    k₁ = k₂ := by
  by_contra hne
  exact not_hasOutputCollision_of_not_freshHitsKnown hwf hclean
    ⟨(k₁, v), mem_fieldPairs_iff.mpr (mem_of_fieldLookup_eq_some h₁),
     (k₂, v), mem_fieldPairs_iff.mpr (mem_of_fieldLookup_eq_some h₂), hne, rfl⟩

/-- **Causal Precedence Lemma**: under `¬ FreshHitsKnownLog`, if `ev` appears at the split
`log = newer ++ (ev :: rest)` and a field query `(k₁, v₁)` in `log` has `v₁` among `ev`'s input
digests or already known in `rest`, then `(k₁, v₁)` must already lie strictly in `rest`. -/
theorem causal_precedence_of_not_freshHitsKnown [Zero F] [DecidableEq F]
    {newer rest : OracleLog F numQueries} {ev : OracleEvent F numQueries}
    (hclean : ¬ FreshHitsKnownLog (newer ++ ev :: rest))
    {k₁ : HashKey F} {v₁ : F}
    (hmem : OracleEvent.field k₁ v₁ ∈ newer ++ ev :: rest)
    (hdep : v₁ ∈ eventInputDigests ev ∨ v₁ ∈ knownDigestsLog rest) :
    OracleEvent.field k₁ v₁ ∈ rest := by
  rcases List.mem_append.mp hmem with hnewer | htail
  · exfalso
    obtain ⟨n₁, n₂, rfl⟩ := List.append_of_mem hnewer
    have hsplit : (n₁ ++ OracleEvent.field k₁ v₁ :: n₂) ++ ev :: rest =
        n₁ ++ OracleEvent.field k₁ v₁ :: (n₂ ++ ev :: rest) := by
      simp [List.append_assoc]
    have hv_known : v₁ ∈ knownDigestsLog (n₂ ++ ev :: rest) := by
      rcases hdep with hin | hrest
      · exact eventDigests_subset_knownDigestsLog (List.mem_append_right n₂ List.mem_cons_self)
          (eventInputDigests_subset_eventDigests ev hin)
      · exact knownDigestsLog_subset_of_extends ⟨n₂ ++ [ev], by simp [List.append_assoc]⟩ hrest
    exact hclean ⟨n₁, k₁, v₁, n₂ ++ ev :: rest, hsplit,
      Finset.mem_insert_of_mem (Finset.mem_union_left _ hv_known)⟩
  · rcases List.mem_cons.mp htail with heq | hrest
    · exfalso
      subst heq
      rcases hdep with hin | hrest
      · exact hclean ⟨newer, k₁, v₁, rest, rfl,
          Finset.mem_insert_of_mem (Finset.mem_union_right _ hin)⟩
      · exact hclean ⟨newer, k₁, v₁, rest, rfl,
          Finset.mem_insert_of_mem (Finset.mem_union_left _ hrest)⟩
    · exact hrest

/-- Prefix-local target-hit event for field-oracle calls: some fresh field call `(k, v)` landed in
the prefix-determined target set `Pred rest k`. -/
@[expose] def PrefixTargetHitField
    (Pred : OracleLog F numQueries → HashKey F → F → Prop)
    (log : OracleLog F numQueries) : Prop :=
  ∃ newer k v rest, log = newer ++ (OracleEvent.field k v :: rest) ∧ Pred rest k v

/-- Prefix-local target-hit event for query-batch oracle calls: some fresh batch call `(st, vs)`
landed in the prefix-determined target set `Pred rest st`. -/
@[expose] def PrefixTargetHitQuery
    (Pred : OracleLog F numQueries → F → (Fin numQueries → F) → Prop)
    (log : OracleLog F numQueries) : Prop :=
  ∃ newer st vs rest, log = newer ++ (OracleEvent.queryBatch st vs :: rest) ∧ Pred rest st vs

theorem prefixTargetHitField_cons_field_iff
    (Pred : OracleLog F numQueries → HashKey F → F → Prop)
    (k : HashKey F) (v : F) (log : OracleLog F numQueries) :
    PrefixTargetHitField Pred (OracleEvent.field k v :: log) ↔
      Pred log k v ∨ PrefixTargetHitField Pred log := by
  constructor
  · rintro ⟨newer, k', v', rest, heq, hp⟩
    cases newer with
    | nil =>
        simp only [List.nil_append, List.cons.injEq] at heq
        rcases heq with ⟨hev, rfl⟩
        cases hev
        exact Or.inl hp
    | cons hd tl =>
        simp only [List.cons_append, List.cons.injEq] at heq
        exact Or.inr ⟨tl, k', v', rest, heq.2, hp⟩
  · rintro (hp | ⟨newer, k', v', rest, heq, hp⟩)
    · exact ⟨[], k, v, log, rfl, hp⟩
    · exact ⟨OracleEvent.field k v :: newer, k', v', rest, by simp [heq], hp⟩

theorem prefixTargetHitField_cons_batch_iff
    (Pred : OracleLog F numQueries → HashKey F → F → Prop)
    (st : F) (vs : Fin numQueries → F) (log : OracleLog F numQueries) :
    PrefixTargetHitField Pred (OracleEvent.queryBatch st vs :: log) ↔
      PrefixTargetHitField Pred log := by
  constructor
  · rintro ⟨newer, k', v', rest, heq, hp⟩
    cases newer with
    | nil =>
        simp only [List.nil_append, List.cons.injEq] at heq
        cases heq.1
    | cons hd tl =>
        simp only [List.cons_append, List.cons.injEq] at heq
        exact ⟨tl, k', v', rest, heq.2, hp⟩
  · rintro ⟨newer, k', v', rest, heq, hp⟩
    exact ⟨OracleEvent.queryBatch st vs :: newer, k', v', rest, by simp [heq], hp⟩

theorem prefixTargetHitQuery_cons_field_iff
    (Pred : OracleLog F numQueries → F → (Fin numQueries → F) → Prop)
    (k : HashKey F) (v : F) (log : OracleLog F numQueries) :
    PrefixTargetHitQuery Pred (OracleEvent.field k v :: log) ↔
      PrefixTargetHitQuery Pred log := by
  constructor
  · rintro ⟨newer, st', vs', rest, heq, hp⟩
    cases newer with
    | nil =>
        simp only [List.nil_append, List.cons.injEq] at heq
        cases heq.1
    | cons hd tl =>
        simp only [List.cons_append, List.cons.injEq] at heq
        exact ⟨tl, st', vs', rest, heq.2, hp⟩
  · rintro ⟨newer, st', vs', rest, heq, hp⟩
    exact ⟨OracleEvent.field k v :: newer, st', vs', rest, by simp [heq], hp⟩

theorem prefixTargetHitQuery_cons_batch_iff
    (Pred : OracleLog F numQueries → F → (Fin numQueries → F) → Prop)
    (st : F) (vs : Fin numQueries → F) (log : OracleLog F numQueries) :
    PrefixTargetHitQuery Pred (OracleEvent.queryBatch st vs :: log) ↔
      Pred log st vs ∨ PrefixTargetHitQuery Pred log := by
  constructor
  · rintro ⟨newer, st', vs', rest, heq, hp⟩
    cases newer with
    | nil =>
        simp only [List.nil_append, List.cons.injEq] at heq
        rcases heq with ⟨hev, rfl⟩
        cases hev
        exact Or.inl hp
    | cons hd tl =>
        simp only [List.cons_append, List.cons.injEq] at heq
        exact Or.inr ⟨tl, st', vs', rest, heq.2, hp⟩
  · rintro (hp | ⟨newer, st', vs', rest, heq, hp⟩)
    · exact ⟨[], st, vs, log, rfl, hp⟩
    · exact ⟨OracleEvent.queryBatch st vs :: newer, st', vs', rest, by simp [heq], hp⟩

theorem prefixTargetHitField_mono
    {Pred : OracleLog F numQueries → HashKey F → F → Prop}
    {l₁ l₂ : OracleLog F numQueries} (hext : OracleLogExtends l₁ l₂)
    (h : PrefixTargetHitField Pred l₁) :
    PrefixTargetHitField Pred l₂ := by
  rcases hext with ⟨newer, rfl⟩
  rcases h with ⟨n', k, v, rest, rfl, hp⟩
  exact ⟨newer ++ n', k, v, rest, by simp [List.append_assoc], hp⟩

theorem prefixTargetHitQuery_mono
    {Pred : OracleLog F numQueries → F → (Fin numQueries → F) → Prop}
    {l₁ l₂ : OracleLog F numQueries} (hext : OracleLogExtends l₁ l₂)
    (h : PrefixTargetHitQuery Pred l₁) :
    PrefixTargetHitQuery Pred l₂ := by
  rcases hext with ⟨newer, rfl⟩
  rcases h with ⟨n', st, vs, rest, rfl, hp⟩
  exact ⟨newer ++ n', st, vs, rest, by simp [List.append_assoc], hp⟩

/-- Sponge absorption chain: `AbsorbChain log msgs st` witnesses that `st` was obtained from `0`
by absorbing the messages in `msgs` (stored with the most recently absorbed message at the head)
via `.absorb` entries in `log`. -/
inductive AbsorbChain [Zero F] [DecidableEq F] (log : OracleLog F numQueries) :
    List F → F → Prop where
  /-- Empty absorption chain starts at sponge state `0`. -/
  | nil : AbsorbChain log [] 0
  /-- Absorbing `msg` into `stPrev` produces `st`. -/
  | cons {msgs : List F} {stPrev msg st : F} :
      AbsorbChain log msgs stPrev →
      fieldLookup log (.absorb stPrev msg) = some st →
      AbsorbChain log (msg :: msgs) st

theorem absorbChain_mono [Zero F] [DecidableEq F] {l₁ l₂ : OracleLog F numQueries}
    (hwf : OracleLogWellFormed l₂) (hext : OracleLogExtends l₁ l₂)
    {msgs : List F} {st : F} (hc : AbsorbChain l₁ msgs st) :
    AbsorbChain l₂ msgs st := by
  induction hc with
  | nil => exact .nil
  | cons _ hstep ih => exact .cons ih (fieldLookup_mono hwf hext hstep)

/-- Unique decoding of sponge absorption chains under `¬ FreshHitsKnownLog`. -/
theorem absorbChain_unique [Zero F] [DecidableEq F] {log : OracleLog F numQueries}
    (hwf : OracleLogWellFormed log) (hclean : ¬ FreshHitsKnownLog log)
    {msgs₁ msgs₂ : List F} {st : F}
    (h₁ : AbsorbChain log msgs₁ st) (h₂ : AbsorbChain log msgs₂ st) :
    msgs₁ = msgs₂ := by
  induction h₁ generalizing msgs₂ with
  | nil =>
      cases h₂ with
      | nil => rfl
      | cons _ hstep =>
          exact absurd rfl (field_val_ne_zero_of_not_freshHitsKnown hclean
            (mem_of_fieldLookup_eq_some hstep))
  | @cons ms₁ stPrev₁ m₁ st₁ hc₁ hstep₁ ih =>
      cases h₂ with
      | nil =>
          exact absurd rfl (field_val_ne_zero_of_not_freshHitsKnown hclean
            (mem_of_fieldLookup_eq_some hstep₁))
      | @cons ms₂ stPrev₂ m₂ _ hc₂ hstep₂ =>
          have hkey := eq_key_of_fieldLookup_eq_some hwf hclean hstep₁ hstep₂
          cases hkey
          exact congrArg (m₁ :: ·) (ih hc₂)

/-- Every sponge absorption chain ending at `st` referenced by `ev` at `log = newer ++ ev :: rest`
already lives strictly inside `rest`, and every absorbed message lies in `knownDigestsLog rest`. -/
theorem absorbChain_of_prefix [Zero F] [DecidableEq F]
    {newer rest : OracleLog F numQueries} {ev : OracleEvent F numQueries}
    (hwf : OracleLogWellFormed (newer ++ ev :: rest))
    (hclean : ¬ FreshHitsKnownLog (newer ++ ev :: rest))
    {msgs : List F} {st : F}
    (hc : AbsorbChain (newer ++ ev :: rest) msgs st)
    (hdep : st ∈ eventInputDigests ev ∨ st ∈ knownDigestsLog rest) :
    AbsorbChain rest msgs st ∧ ∀ m ∈ msgs, m ∈ knownDigestsLog rest := by
  have hwf_rest : OracleLogWellFormed rest :=
    oracleLogWellFormed_of_append (newer := newer ++ [ev]) (by simpa [List.append_assoc] using hwf)
  induction hc with
  | nil => exact ⟨.nil, by simp⟩
  | @cons ms stPrev m stCur _ hstep ih =>
      have hmem_rest : OracleEvent.field (.absorb stPrev m) stCur ∈ rest :=
        causal_precedence_of_not_freshHitsKnown hclean (mem_of_fieldLookup_eq_some hstep) hdep
      have hstep_rest : fieldLookup rest (.absorb stPrev m) = some stCur :=
        fieldLookup_eq_some_of_mem hwf_rest hmem_rest
      have hprev_known : stPrev ∈ knownDigestsLog rest :=
        eventDigests_subset_knownDigestsLog hmem_rest
          (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      have hm_known : m ∈ knownDigestsLog rest :=
        eventDigests_subset_knownDigestsLog hmem_rest
          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      obtain ⟨hrest_ms, hall⟩ := ih (Or.inr hprev_known)
      refine ⟨.cons hrest_ms hstep_rest, fun x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hms
      · exact hm_known
      · exact hall x hms

end OracleLogDefs

/-! ### Channel state and monadic channel / random-oracle operations -/

/-- State of the Fiat–Shamir channel and shared random oracle (`Core/Channel_Core.thy`). -/
@[ext]
structure ChannelState (F : Type*) (numQueries : ℕ) where
  /-- Messages sent by the prover (or supplied by an adversary). -/
  transcript : List F
  /-- Current verifier read position in `transcript`. -/
  readPos : ℕ
  /-- Current Fiat–Shamir sponge state. -/
  fsState : F
  /-- Current Fiat–Shamir challenge tag counter. -/
  challengeCounter : ℕ
  /-- Shared chronological random-oracle log. -/
  oracleLog : OracleLog F numQueries

section ChannelOps

variable {F : Type*} {numQueries : ℕ}

/-- Initial channel state with empty transcript, zero sponge state/counters, and empty oracle. -/
@[expose] def initChannelState [Zero F] : ChannelState F numQueries where
  transcript := []
  readPos := 0
  fsState := 0
  challengeCounter := 0
  oracleLog := []

/-- Reset verifier-local counters while preserving the transcript and shared random-oracle log
(`Soundness/Staged_Security_Experiment_Core.thy`, Section 3.3 and Section 6). -/
@[expose] def resetVerifierState [Zero F] (s : ChannelState F numQueries) :
    ChannelState F numQueries where
  transcript := s.transcript
  readPos := 0
  fsState := 0
  challengeCounter := 0
  oracleLog := s.oracleLog

/-- Query the shared lazy field random oracle at key `k`. -/
@[expose] noncomputable def hashOracle [Fintype F] [Nonempty F] [DecidableEq F]
    (k : HashKey F) : ProbStateM (ChannelState F numQueries) F :=
  fun s ↦
    match fieldLookup s.oracleLog k with
    | some v => PMF.pure (some (v, s))
    | none =>
        (PMF.uniformOfFintype F).map fun v ↦
          some (v, { s with oracleLog := OracleEvent.field k v :: s.oracleLog })

/-- Query the shared lazy query-batch random oracle at sponge state `st`. -/
@[expose] noncomputable def queryBatchOracle [Fintype F] [Nonempty F] [DecidableEq F]
    (st : F) : ProbStateM (ChannelState F numQueries) (Fin numQueries → F) :=
  fun s ↦
    match queryLookup s.oracleLog st with
    | some vs => PMF.pure (some (vs, s))
    | none =>
        (PMF.uniformOfFintype (Fin numQueries → F)).map fun vs ↦
          some (vs, { s with oracleLog := OracleEvent.queryBatch st vs :: s.oracleLog })

/-- Append a field element to the channel transcript (`Core/Channel_Transcript.thy: send`). -/
@[expose] noncomputable def send (x : F) : ProbStateM (ChannelState F numQueries) Unit :=
  ProbStateM.modify fun s ↦ { s with transcript := s.transcript ++ [x] }

/-- Append a list of field elements to the channel transcript. -/
@[expose] noncomputable def sendList (xs : List F) : ProbStateM (ChannelState F numQueries) Unit :=
  ProbStateM.modify fun s ↦ { s with transcript := s.transcript ++ xs }

/-- Read the next field element from the transcript, failing if past the end
(`Core/Channel_Transcript.thy: read`). -/
@[expose] noncomputable def read : ProbStateM (ChannelState F numQueries) F :=
  fun s ↦
    if h : s.readPos < s.transcript.length then
      PMF.pure (some (s.transcript[s.readPos], { s with readPos := s.readPos + 1 }))
    else
      PMF.pure none

/-- Read `n` consecutive field elements from the transcript. -/
@[expose] noncomputable def readList (n : ℕ) : ProbStateM (ChannelState F numQueries) (List F) :=
  ProbStateM.repeatM n read

/-- Absorb a field element `msg` into the Fiat–Shamir sponge state via `hashOracle`. -/
@[expose] noncomputable def absorb [Fintype F] [Nonempty F] [DecidableEq F]
    (msg : F) : ProbStateM (ChannelState F numQueries) Unit :=
  ProbStateM.bind ProbStateM.get fun s ↦
    ProbStateM.bind (hashOracle (.absorb s.fsState msg)) fun st' ↦
      ProbStateM.modify fun s' ↦ { s' with fsState := st' }

/-- Derive a Fiat–Shamir scalar challenge from the current sponge state and increment the tag. -/
@[expose] noncomputable def challenge [Fintype F] [Nonempty F] [DecidableEq F] :
    ProbStateM (ChannelState F numQueries) F :=
  ProbStateM.bind ProbStateM.get fun s ↦
    ProbStateM.bind (hashOracle (.challenge s.challengeCounter s.fsState)) fun c ↦
      ProbStateM.bind (ProbStateM.modify fun s' ↦
        { s' with challengeCounter := s'.challengeCounter + 1 }) fun _ ↦
        ProbStateM.ret c

/-- Derive the batch of `numQueries` raw query seeds from the current sponge state. -/
@[expose] noncomputable def getQueryBatch [Fintype F] [Nonempty F] [DecidableEq F] :
    ProbStateM (ChannelState F numQueries) (Fin numQueries → F) :=
  ProbStateM.bind ProbStateM.get fun s ↦ queryBatchOracle s.fsState

/-! ### Support & invariant lemmas for channel operations -/

theorem mem_support_hashOracle_iff [Fintype F] [Nonempty F] [DecidableEq F]
    (k : HashKey F) (s : ChannelState F numQueries) (o : Option (F × ChannelState F numQueries)) :
    o ∈ (hashOracle k s).support ↔
      (∃ v, fieldLookup s.oracleLog k = some v ∧ o = some (v, s)) ∨
        (fieldLookup s.oracleLog k = none ∧
          ∃ v : F, o = some (v, { s with oracleLog := OracleEvent.field k v :: s.oracleLog })) := by
  unfold hashOracle
  cases h : fieldLookup s.oracleLog k with
  | some v => simp [eq_comm]
  | none =>
      simp [PMF.mem_support_iff, PMF.uniformOfFintype_apply, eq_comm]

theorem none_not_mem_support_hashOracle [Fintype F] [Nonempty F] [DecidableEq F]
    (k : HashKey F) (s : ChannelState F numQueries) :
    none ∉ (hashOracle k s).support := by
  rw [mem_support_hashOracle_iff]
  rintro (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> cases h

theorem hashOracle_preserves_wf [Fintype F] [Nonempty F] [DecidableEq F]
    {k : HashKey F} {s s' : ChannelState F numQueries} {v : F}
    (hwf : OracleLogWellFormed s.oracleLog)
    (hmem : some (v, s') ∈ (hashOracle k s).support) :
    OracleLogWellFormed s'.oracleLog ∧ OracleLogExtends s.oracleLog s'.oracleLog ∧
      fieldLookup s'.oracleLog k = some v ∧
      s'.transcript = s.transcript ∧ s'.readPos = s.readPos ∧
      s'.fsState = s.fsState ∧ s'.challengeCounter = s.challengeCounter ∧
      fieldQueryCount s'.oracleLog ≤ fieldQueryCount s.oracleLog + 1 ∧
      batchQueryCount s'.oracleLog = batchQueryCount s.oracleLog := by
  rw [mem_support_hashOracle_iff] at hmem
  rcases hmem with ⟨v₀, hlu, heq⟩ | ⟨hnone, v₀, heq⟩
  · simp only [Option.some.injEq, Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    exact ⟨hwf, oracleLogExtends_refl _, hlu, rfl, rfl, rfl, rfl, Nat.le_succ _, rfl⟩
  · simp only [Option.some.injEq, Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    refine ⟨.consField hwf hnone, oracleLogExtends_cons _ _, ?_, rfl, rfl, rfl, rfl,
      le_rfl, rfl⟩
    simp [fieldLookup]

theorem mem_support_queryBatchOracle_iff [Fintype F] [Nonempty F] [DecidableEq F]
    (st : F) (s : ChannelState F numQueries)
    (o : Option ((Fin numQueries → F) × ChannelState F numQueries)) :
    o ∈ (queryBatchOracle st s).support ↔
      (∃ vs, queryLookup s.oracleLog st = some vs ∧ o = some (vs, s)) ∨
        (queryLookup s.oracleLog st = none ∧
          ∃ vs : Fin numQueries → F,
            o = some (vs,
              { s with oracleLog := OracleEvent.queryBatch st vs :: s.oracleLog })) := by
  unfold queryBatchOracle
  cases h : queryLookup s.oracleLog st with
  | some vs => simp [eq_comm]
  | none =>
      simp [PMF.mem_support_iff, PMF.uniformOfFintype_apply, eq_comm]

theorem none_not_mem_support_queryBatchOracle [Fintype F] [Nonempty F] [DecidableEq F]
    (st : F) (s : ChannelState F numQueries) :
    none ∉ (queryBatchOracle st s).support := by
  rw [mem_support_queryBatchOracle_iff]
  rintro (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> cases h

theorem queryBatchOracle_preserves_wf [Fintype F] [Nonempty F] [DecidableEq F]
    {st : F} {s s' : ChannelState F numQueries} {vs : Fin numQueries → F}
    (hwf : OracleLogWellFormed s.oracleLog)
    (hmem : some (vs, s') ∈ (queryBatchOracle st s).support) :
    OracleLogWellFormed s'.oracleLog ∧ OracleLogExtends s.oracleLog s'.oracleLog ∧
      queryLookup s'.oracleLog st = some vs ∧
      s'.transcript = s.transcript ∧ s'.readPos = s.readPos ∧
      s'.fsState = s.fsState ∧ s'.challengeCounter = s.challengeCounter ∧
      fieldQueryCount s'.oracleLog = fieldQueryCount s.oracleLog ∧
      batchQueryCount s'.oracleLog ≤ batchQueryCount s.oracleLog + 1 := by
  rw [mem_support_queryBatchOracle_iff] at hmem
  rcases hmem with ⟨vs₀, hlu, heq⟩ | ⟨hnone, vs₀, heq⟩
  · simp only [Option.some.injEq, Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    exact ⟨hwf, oracleLogExtends_refl _, hlu, rfl, rfl, rfl, rfl, rfl, Nat.le_succ _⟩
  · simp only [Option.some.injEq, Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    refine ⟨.consBatch hwf hnone, oracleLogExtends_cons _ _, ?_, rfl, rfl, rfl, rfl,
      rfl, le_rfl⟩
    simp [queryLookup]

theorem read_of_prefix {s : ChannelState F numQueries} {x : F} {rest : List F}
    (htr : s.transcript.drop s.readPos = x :: rest) :
    read s = PMF.pure (some (x, { s with readPos := s.readPos + 1 })) := by
  have hlt : s.readPos < s.transcript.length := by
    by_contra hge
    push Not at hge
    rw [List.drop_eq_nil_iff.mpr hge] at htr
    cases htr
  have hget : s.transcript[s.readPos] = x := by
    have h0 := congrArg (fun l ↦ l[0]?) htr
    simp only [List.getElem?_drop, add_zero, List.getElem?_cons_zero,
      List.getElem?_eq_getElem hlt, Option.some.injEq] at h0
    exact h0
  simp [read, hlt, hget]

theorem readList_of_prefix :
    ∀ (xs rest : List F) (s : ChannelState F numQueries),
      s.transcript.drop s.readPos = xs ++ rest →
      readList xs.length s =
        PMF.pure (some (xs, { s with readPos := s.readPos + xs.length }))
  | [], rest, s, _ => by
      simp [readList, ProbStateM.repeatM, ProbStateM.ret_apply]
  | x :: xs, rest, s, htr => by
      have hread := read_of_prefix (rest := xs ++ rest) (by simpa using htr)
      have hlt : s.readPos < s.transcript.length := by
        by_contra hge
        push Not at hge
        rw [List.drop_eq_nil_iff.mpr hge] at htr
        cases htr
      have hdrop' : s.transcript.drop (s.readPos + 1) = xs ++ rest := by
        have hcons : s.transcript.drop s.readPos =
            s.transcript[s.readPos] :: s.transcript.drop (s.readPos + 1) :=
          List.drop_eq_getElem_cons hlt
        rw [hcons] at htr
        exact (List.cons.inj htr).2
      have hih := readList_of_prefix xs rest { s with readPos := s.readPos + 1 } hdrop'
      change ProbStateM.bind read (fun y ↦ ProbStateM.bind (readList xs.length)
        (fun ys ↦ ProbStateM.ret (y :: ys))) s = _
      simp only [ProbStateM.bind_apply, hread, PMF.pure_bind, hih, ProbStateM.ret_apply]
      congr 2
      ext <;> simp
      omega

/-! ### Semantic evaluation and WP API for channel / sponge operations -/

theorem initChannelState_transcript [Zero F] :
    (initChannelState (F := F) (numQueries := numQueries)).transcript = [] := rfl

theorem initChannelState_readPos [Zero F] :
    (initChannelState (F := F) (numQueries := numQueries)).readPos = 0 := rfl

theorem initChannelState_fsState [Zero F] :
    (initChannelState (F := F) (numQueries := numQueries)).fsState = 0 := rfl

theorem initChannelState_challengeCounter [Zero F] :
    (initChannelState (F := F) (numQueries := numQueries)).challengeCounter = 0 := rfl

theorem initChannelState_oracleLog [Zero F] :
    (initChannelState (F := F) (numQueries := numQueries)).oracleLog = [] := rfl

theorem send_apply (x : F) (s : ChannelState F numQueries) :
    send x s = PMF.pure (some ((), { s with transcript := s.transcript ++ [x] })) := rfl

theorem sendList_apply (xs : List F) (s : ChannelState F numQueries) :
    sendList xs s = PMF.pure (some ((), { s with transcript := s.transcript ++ xs })) := rfl

theorem mem_support_send_iff (x : F) (s : ChannelState F numQueries)
    (o : Option (Unit × ChannelState F numQueries)) :
    o ∈ (send x s).support ↔ o = some ((), { s with transcript := s.transcript ++ [x] }) := by
  simp [send_apply]

theorem read_apply_of_lt {s : ChannelState F numQueries} (h : s.readPos < s.transcript.length) :
    read s = PMF.pure (some (s.transcript[s.readPos], { s with readPos := s.readPos + 1 })) := by
  simp [read, h]

theorem read_apply_of_not_lt {s : ChannelState F numQueries}
    (h : ¬ s.readPos < s.transcript.length) :
    read s = PMF.pure none := by
  simp [read, h]

theorem hashOracle_of_lookup [Fintype F] [Nonempty F] [DecidableEq F]
    {k : HashKey F} {s : ChannelState F numQueries} {v : F}
    (hlu : fieldLookup s.oracleLog k = some v) :
    hashOracle k s = PMF.pure (some (v, s)) := by
  simp [hashOracle, hlu]

theorem queryBatchOracle_of_lookup [Fintype F] [Nonempty F] [DecidableEq F]
    {st : F} {s : ChannelState F numQueries} {vs : Fin numQueries → F}
    (hlu : queryLookup s.oracleLog st = some vs) :
    queryBatchOracle st s = PMF.pure (some (vs, s)) := by
  simp [queryBatchOracle, hlu]

theorem absorb_eq_bind [Fintype F] [Nonempty F] [DecidableEq F] (msg : F) :
    absorb (F := F) (numQueries := numQueries) msg =
      ProbStateM.bind ProbStateM.get fun s ↦
        ProbStateM.bind (hashOracle (.absorb s.fsState msg)) fun st' ↦
          ProbStateM.modify fun s' ↦ { s' with fsState := st' } := rfl

theorem challenge_eq_bind [Fintype F] [Nonempty F] [DecidableEq F] :
    challenge (F := F) (numQueries := numQueries) =
      ProbStateM.bind ProbStateM.get fun s ↦
        ProbStateM.bind (hashOracle (.challenge s.challengeCounter s.fsState)) fun c ↦
          ProbStateM.bind (ProbStateM.modify fun s' ↦
            { s' with challengeCounter := s'.challengeCounter + 1 }) fun _ ↦
            ProbStateM.ret c := rfl

theorem getQueryBatch_eq_bind [Fintype F] [Nonempty F] [DecidableEq F] :
    getQueryBatch (F := F) (numQueries := numQueries) =
      ProbStateM.bind ProbStateM.get fun s ↦ queryBatchOracle s.fsState := rfl

theorem absorb_of_lookup [Fintype F] [Nonempty F] [DecidableEq F]
    {msg st' : F} {s : ChannelState F numQueries}
    (hlu : fieldLookup s.oracleLog (.absorb s.fsState msg) = some st') :
    absorb msg s = PMF.pure (some ((), { s with fsState := st' })) := by
  simp [absorb, ProbStateM.bind_apply, ProbStateM.get_apply, hashOracle_of_lookup hlu,
    ProbStateM.modify_apply]

theorem challenge_of_lookup [Fintype F] [Nonempty F] [DecidableEq F]
    {c : F} {s : ChannelState F numQueries}
    (hlu : fieldLookup s.oracleLog (.challenge s.challengeCounter s.fsState) = some c) :
    challenge s = PMF.pure (some (c, { s with challengeCounter := s.challengeCounter + 1 })) := by
  simp [challenge, ProbStateM.bind_apply, ProbStateM.get_apply, hashOracle_of_lookup hlu,
    ProbStateM.modify_apply, ProbStateM.ret_apply]

theorem getQueryBatch_of_lookup [Fintype F] [Nonempty F] [DecidableEq F]
    {vs : Fin numQueries → F} {s : ChannelState F numQueries}
    (hlu : queryLookup s.oracleLog s.fsState = some vs) :
    getQueryBatch s = PMF.pure (some (vs, s)) := by
  simp [getQueryBatch, ProbStateM.bind_apply, ProbStateM.get_apply, queryBatchOracle_of_lookup hlu]

private theorem wpSuccess_get_bind_le {α : Type*} {P : OracleLog F numQueries → Prop}
    (f : ChannelState F numQueries → ProbStateM (ChannelState F numQueries) α)
    (s : ChannelState F numQueries) {ε : ℝ≥0∞}
    (hcl : ¬ P s.oracleLog)
    (hf : wpSuccess (f s) (fun _ s' ↦ P s'.oracleLog) s ≤ ε) :
    wpSuccess (ProbStateM.bind ProbStateM.get f) (fun _ s' ↦ P s'.oracleLog) s ≤ ε := by
  have hg : wpSuccess ProbStateM.get (fun _ s₁ ↦ P s₁.oracleLog) s = 0 :=
    wpEvent_eq_zero_of_support fun o ho hP ↦ by
      cases o with
      | none => exact hP
      | some p =>
          rcases p with ⟨a, s₁⟩
          simp only [ProbStateM.mem_support_get_iff, Option.some.injEq, Prod.mk.injEq] at ho
          rw [ho.2] at hP
          exact hcl hP
  refine (wpSuccess_bind_split_le ProbStateM.get f (fun _ s₁ ↦ ¬ P s₁.oracleLog)
    (fun _ s' ↦ P s'.oracleLog) s (ε := ε) fun st s₁ hget _ ↦ ?_).trans (by simp [hg])
  simp only [ProbStateM.mem_support_get_iff, Option.some.injEq, Prod.mk.injEq] at hget
  rw [hget.1, hget.2]
  exact hf

theorem wpSuccess_absorb_le [Fintype F] [Nonempty F] [DecidableEq F]
    {P : OracleLog F numQueries → Prop} (msg : F) (s : ChannelState F numQueries) {ε : ℝ≥0∞}
    (hcl : ¬ P s.oracleLog)
    (hhash : wpSuccess (hashOracle (.absorb s.fsState msg)) (fun _ s' ↦ P s'.oracleLog) s ≤ ε) :
    wpSuccess (absorb msg) (fun _ s' ↦ P s'.oracleLog) s ≤ ε := by
  unfold absorb
  refine wpSuccess_get_bind_le _ s hcl ?_
  refine (wpSuccess_bind_split_le (hashOracle (.absorb s.fsState msg)) _
    (fun _ s₂ ↦ ¬ P s₂.oracleLog) (fun _ s' ↦ P s'.oracleLog) s (ε := 0)
    fun _ s₂ _ hcl₂ ↦ le_of_eq (wpEvent_eq_zero_of_support fun o ho hP ↦ by
      cases o with
      | none => exact hP
      | some p =>
          rcases p with ⟨_, s'⟩
          simp only [ProbStateM.mem_support_modify_iff, Option.some.injEq, Prod.mk.injEq] at ho
          rw [ho.2] at hP
          exact hcl₂ hP)).trans ?_
  simpa only [not_not, add_zero] using hhash

theorem wpSuccess_challenge_le [Fintype F] [Nonempty F] [DecidableEq F]
    {P : OracleLog F numQueries → Prop} (s : ChannelState F numQueries) {ε : ℝ≥0∞}
    (hcl : ¬ P s.oracleLog)
    (hhash : wpSuccess (hashOracle (.challenge s.challengeCounter s.fsState))
      (fun _ s' ↦ P s'.oracleLog) s ≤ ε) :
    wpSuccess challenge (fun _ s' ↦ P s'.oracleLog) s ≤ ε := by
  unfold challenge
  refine wpSuccess_get_bind_le _ s hcl ?_
  refine (wpSuccess_bind_split_le (hashOracle (.challenge s.challengeCounter s.fsState)) _
    (fun _ s₂ ↦ ¬ P s₂.oracleLog) (fun _ s' ↦ P s'.oracleLog) s (ε := 0)
    fun c s₂ _ hcl₂ ↦ ?_).trans ?_
  · refine (wpSuccess_bind_split_le (ProbStateM.modify _) (fun _ ↦ ProbStateM.ret c)
      (fun _ s₃ ↦ ¬ P s₃.oracleLog) (fun _ s' ↦ P s'.oracleLog) s₂ (ε := 0) fun _ s₃ _ hcl₃ ↦
      le_of_eq (wpEvent_eq_zero_of_support fun o ho hP ↦ by
        cases o with
        | none => exact hP
        | some p =>
            rcases p with ⟨_, s'⟩
            simp only [ProbStateM.mem_support_ret_iff, Option.some.injEq, Prod.mk.injEq] at ho
            rw [ho.2] at hP
            exact hcl₃ hP)).trans ?_
    have hm : wpSuccess (ProbStateM.modify fun s' : ChannelState F numQueries ↦
          { s' with challengeCounter := s'.challengeCounter + 1 })
        (fun _ s₃ ↦ P s₃.oracleLog) s₂ = 0 :=
      wpEvent_eq_zero_of_support fun o ho hP ↦ by
        cases o with
        | none => exact hP
        | some p =>
            rcases p with ⟨_, s₃⟩
            simp only [ProbStateM.mem_support_modify_iff, Option.some.injEq, Prod.mk.injEq] at ho
            rw [ho.2] at hP
            exact hcl₂ hP
    simp [hm]
  · simpa only [not_not, add_zero] using hhash

theorem wpSuccess_getQueryBatch_le [Fintype F] [Nonempty F] [DecidableEq F]
    {P : OracleLog F numQueries → Prop} (s : ChannelState F numQueries) {ε : ℝ≥0∞}
    (hcl : ¬ P s.oracleLog)
    (hq : wpSuccess (queryBatchOracle s.fsState) (fun _ s' ↦ P s'.oracleLog) s ≤ ε) :
    wpSuccess getQueryBatch (fun _ s' ↦ P s'.oracleLog) s ≤ ε := by
  unfold getQueryBatch
  exact wpSuccess_get_bind_le _ s hcl hq

/-! ### Single-call WP probability bounds for oracle operations -/

/-- Single `hashOracle` call bound for `FreshHitsKnownLog`: starting from a clean log of length
`L`, one `hashOracle` call triggers `FreshHitsKnownLog` with probability at most
`(3 * L + 3) / |F|`. -/
theorem wpSuccess_hashOracle_freshHitsKnown_le [Zero F] [Fintype F] [Nonempty F] [DecidableEq F]
    (k : HashKey F) (s : ChannelState F numQueries)
    (hclean : ¬ FreshHitsKnownLog s.oracleLog) :
    wpSuccess (hashOracle k) (fun _ s' ↦ FreshHitsKnownLog s'.oracleLog) s ≤
      ((3 * s.oracleLog.length + 3 : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by
  rw [wpSuccess_eq_toOuterMeasure]
  unfold hashOracle
  cases hlu : fieldLookup s.oracleLog k with
  | some v =>
      rw [PMF.toOuterMeasure_pure_apply]
      simp [hclean]
  | none =>
      rw [PMF.toOuterMeasure_map_apply]
      refine le_trans (le_of_eq (congrArg (PMF.uniformOfFintype F).toOuterMeasure (a₂ :=
          {v : F | v ∈ forbiddenFieldSet s.oracleLog k}) ?_)) ?_
      · ext v
        simp [freshHitsKnownLog_cons_field_iff, hclean]
      · rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype, ← div_eq_mul_inv]
        refine ENNReal.div_le_div_right (Nat.cast_le.mpr ?_) _
        have hcard_eq :
            (Finset.univ.filter fun x : F ↦
              x ∈ {v : F | v ∈ forbiddenFieldSet s.oracleLog k}).card =
            (forbiddenFieldSet s.oracleLog k).card := by
          congr 1
          ext v
          simp
        rw [hcard_eq]
        exact card_forbiddenFieldSet_le s.oracleLog k

/-- Single `hashOracle` call bound for `PrefixTargetHitField`: starting from a log not yet hitting
`Pred`, one `hashOracle` call triggers `PrefixTargetHitField Pred` with probability at most
`B / |F|`. -/
theorem wpSuccess_hashOracle_prefixTarget_le [Fintype F] [Nonempty F] [DecidableEq F]
    (Pred : OracleLog F numQueries → HashKey F → F → Prop) [∀ l k, DecidablePred (Pred l k)]
    {B : ℕ} (hB : ∀ l k, (Finset.univ.filter (Pred l k)).card ≤ B)
    (k : HashKey F) (s : ChannelState F numQueries)
    (hclean : ¬ PrefixTargetHitField Pred s.oracleLog) :
    wpSuccess (hashOracle k) (fun _ s' ↦ PrefixTargetHitField Pred s'.oracleLog) s ≤
      (B : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by
  rw [wpSuccess_eq_toOuterMeasure]
  unfold hashOracle
  cases hlu : fieldLookup s.oracleLog k with
  | some v =>
      rw [PMF.toOuterMeasure_pure_apply]
      simp [hclean]
  | none =>
      rw [PMF.toOuterMeasure_map_apply]
      refine le_trans (le_of_eq (congrArg (PMF.uniformOfFintype F).toOuterMeasure (a₂ :=
          {v : F | Pred s.oracleLog k v}) ?_)) ?_
      · ext v
        simp [prefixTargetHitField_cons_field_iff, hclean]
      · classical
        rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype, ← div_eq_mul_inv]
        refine ENNReal.div_le_div_right (Nat.cast_le.mpr ?_) _
        convert hB s.oracleLog k using 2

/-- Single `queryBatchOracle` call bound for `PrefixTargetHitQuery`. -/
theorem wpSuccess_queryBatchOracle_prefixTarget_le [Fintype F] [Nonempty F] [DecidableEq F]
    (Pred : OracleLog F numQueries → F → (Fin numQueries → F) → Prop)
    {ε : ℝ≥0∞}
    (hε : ∀ l st,
      (PMF.uniformOfFintype (Fin numQueries → F)).toOuterMeasure {vs | Pred l st vs} ≤ ε)
    (st : F) (s : ChannelState F numQueries)
    (hclean : ¬ PrefixTargetHitQuery Pred s.oracleLog) :
    wpSuccess (queryBatchOracle st) (fun _ s' ↦ PrefixTargetHitQuery Pred s'.oracleLog) s ≤ ε := by
  rw [wpSuccess_eq_toOuterMeasure]
  unfold queryBatchOracle
  cases hlu : queryLookup s.oracleLog st with
  | some vs =>
      rw [PMF.toOuterMeasure_pure_apply]
      simp [hclean]
  | none =>
      rw [PMF.toOuterMeasure_map_apply]
      refine le_trans (le_of_eq (congrArg
          (PMF.uniformOfFintype (Fin numQueries → F)).toOuterMeasure (a₂ :=
          {vs : Fin numQueries → F | Pred s.oracleLog st vs}) ?_)) (hε s.oracleLog st)
      ext vs
      simp [prefixTargetHitQuery_cons_batch_iff, hclean]

end ChannelOps

end Papers.arxiv_2608_01965
