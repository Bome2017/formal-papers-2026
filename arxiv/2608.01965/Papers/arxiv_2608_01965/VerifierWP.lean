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

public import Papers.arxiv_2608_01965.SoundnessFRI

/-!
# Verifier Support Extraction and Weakest-Precondition Probability Bounds

Establishes verifier-stage support-extraction lemmas (`getQueryBatch_support_extract`,
`readTraceStepsVerifier_support`, `verifierQueryLoop_support`) and weakest-precondition (WP)
probability upper bounds for `verifyMonad` against freshness/collision (`FreshHitsKnownLog`),
challenge-tag-specific field-oracle prefix targets (`PrefixTargetHitField`), and query-batch
prefix targets (`PrefixTargetHitQuery`), corresponding to `Soundness/Soundness_Oracle_Verifier.thy`
and `Soundness/Soundness_Execution_Query.thy` in `arXiv:2608.01965`.

## Main results

* `verifierQueryLoop_support`: extracts authenticated trace/composition openings and FRI query
  evidence from any accepting run of `verifierQueryLoop`.
* `wpSuccess_verifyMonad_freshHitsKnown_le`: verifier-stage freshness/collision WP bound
  `vQ * (3 * (qA + vQ + 1) + 3) / |F|`.
* `wpSuccess_verifyMonad_challenge_pred_le`: factor-`1` verifier-stage WP bound `B / |F|` for any
  field-oracle prefix target restricted to a single Fiat–Shamir challenge counter `targetCtr`.
* `wpSuccess_verifyMonad_prefixTargetQuery_le`: factor-`1` verifier-stage WP bound `ε` for any
  query-batch prefix target.
-/

public section

namespace Papers.arxiv_2608_01965

open scoped BigOperators ENNReal
open Cslib.Crypto.Protocols.FRI Cslib.Probability

/-! ### Verifier support extraction for query sampling and query loop -/

section VerifierSupport

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {numQueries : ℕ}

/-- Support extraction for `getQueryBatch`. -/
theorem getQueryBatch_support_extract {s s' : ChannelState F numQueries}
    {vs : Fin numQueries → F} (hwf : OracleLogWellFormed s.oracleLog)
    (hmem : some (vs, s') ∈ (getQueryBatch s).support) :
    OracleLogWellFormed s'.oracleLog ∧ OracleLogExtends s.oracleLog s'.oracleLog ∧
      queryLookup s'.oracleLog s.fsState = some vs ∧
      s'.fsState = s.fsState ∧ s'.challengeCounter = s.challengeCounter ∧
      s'.oracleLog.length ≤ s.oracleLog.length + 1 := by
  rw [getQueryBatch_eq_bind, ProbStateM.mem_support_bind_some_iff] at hmem
  rcases hmem with ⟨st, s₁, hget, hq⟩
  simp only [ProbStateM.mem_support_get_iff, Option.some.injEq, Prod.mk.injEq] at hget
  rcases hget with ⟨hst, hs₁⟩
  rw [hst, hs₁] at hq
  obtain ⟨hwf', hext', hlu', -, -, hfs', hcc', -, -⟩ := queryBatchOracle_preserves_wf hwf hq
  have hlen : s'.oracleLog.length ≤ s.oracleLog.length + 1 := by
    rw [mem_support_queryBatchOracle_iff] at hq
    rcases hq with ⟨_, _, heq⟩ | ⟨_, _, heq⟩
    · simp only [Option.some.injEq, Prod.mk.injEq] at heq
      rw [heq.2]; omega
    · simp only [Option.some.injEq, Prod.mk.injEq] at heq
      rw [heq.2]; simp
  exact ⟨hwf', hext', hlu', hfs', hcc', hlen⟩

/-- Support extraction for `readTraceStepsVerifier`. -/
theorem readTraceStepsVerifier_support (dom : StarkDomain F) (traceRoot : F)
    (q : Fin dom.evalLen) :
    ∀ (k : ℕ) (s s' : ChannelState F numQueries) (vals : Fin k → F),
      OracleLogWellFormed s.oracleLog →
      some (vals, s') ∈ (readTraceStepsVerifier dom numQueries traceRoot q k s).support →
      OracleLogWellFormed s'.oracleLog ∧ OracleLogExtends s.oracleLog s'.oracleLog ∧
        s'.fsState = s.fsState ∧ s'.challengeCounter = s.challengeCounter ∧
        s'.oracleLog.length ≤ s.oracleLog.length + k * (dom.logEvalLen + 1) ∧
        ∀ i : Fin k, ∃ path : List F,
          AuthenticatedOpening s'.oracleLog traceRoot dom.logEvalLen
            (dom.shiftedIdx q i.val).val (vals i) path
  | 0, s, s', vals, hwf, hmem => by
      simp only [readTraceStepsVerifier_zero, ProbStateM.mem_support_ret_iff, Option.some.injEq,
        Prod.mk.injEq] at hmem
      rcases hmem with ⟨-, rfl⟩
      exact ⟨hwf, oracleLogExtends_refl _, rfl, rfl, by simp, fun i ↦ Fin.elim0 i⟩
  | k + 1, s, s', vals, hwf, hmem => by
      rw [readTraceStepsVerifier_succ, ProbStateM.mem_support_bind_some_iff] at hmem
      rcases hmem with ⟨prev, s₁, hprev, hmem⟩
      rw [ProbStateM.mem_support_bind_some_iff] at hmem
      rcases hmem with ⟨v, s₂, ho, hret⟩
      simp only [ProbStateM.mem_support_ret_iff, Option.some.injEq, Prod.mk.injEq] at hret
      rcases hret with ⟨hvals, hs'⟩
      rw [← hs'] at ho
      rw [hvals]
      obtain ⟨hwf₁, hext₁, hfs₁, hcc₁, hlen₁, hauth₁⟩ :=
        readTraceStepsVerifier_support dom traceRoot q k s s₁ prev hwf hprev
      obtain ⟨hwf₂, hext₂, hfs₂, hcc₂, hlen₂, p, hauth₂⟩ :=
        readAndCheckOpening_support _ _ _ s₁ s' v hwf₁ ho
      refine ⟨hwf₂, oracleLogExtends_trans hext₁ hext₂, hfs₂.trans hfs₁, hcc₂.trans hcc₁,
        by rw [Nat.succ_mul]; omega, fun i ↦ ?_⟩
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · have hL : snocFin prev v (Fin.last k) = v := Fin.lastCases_last
        rw [hL, Fin.val_last]
        exact ⟨p, hauth₂⟩
      · obtain ⟨p', hp'⟩ := hauth₁ i'
        have hC : snocFin prev v i'.castSucc = prev i' := Fin.lastCases_castSucc i'
        rw [hC, Fin.val_castSucc]
        exact ⟨p', authenticatedOpening_mono hwf₂ hext₂ hp'⟩

/-- Support extraction for `verifierQueryLoop`: every accepting run yields authenticated trace
openings, authenticated composition openings, verified AIR equations, and FRI query evidence for
both Trace FRI and Composition FRI at every sampled query index. -/
theorem verifierQueryLoop_support (dom : StarkDomain F) {numSteps : ℕ}
    (spec : StarkSpec F dom numSteps) (sampler : QuerySampler F)
    (traceRoot compRoot α : F)
    (tHdr : FRIVerifierHeader F dom.logTraceLen) (tFinal : F)
    (cHdr : FRIVerifierHeader F spec.compDegLog) (cFinal : F)
    (rawQs : Fin numQueries → F) :
    ∀ (k : ℕ) (hk : k ≤ numQueries) (s s' : ChannelState F numQueries),
      OracleLogWellFormed s.oracleLog →
      some ((), s') ∈ (verifierQueryLoop dom spec sampler numQueries traceRoot compRoot α
        tHdr tFinal cHdr cFinal rawQs k hk s).support →
      OracleLogWellFormed s'.oracleLog ∧ OracleLogExtends s.oracleLog s'.oracleLog ∧
        s'.oracleLog.length ≤ s.oracleLog.length +
          k * ((numSteps + 1) * (dom.logEvalLen + 1) +
            friQueryFieldQueries dom.logEvalLen dom.logTraceLen +
            friQueryFieldQueries dom.logEvalLen spec.compDegLog) ∧
        ∀ a : Fin numQueries, a.val < k →
          let q := sampler.projectQuery dom.evalLen_pos (rawQs a)
          (∃ (tVals : Fin numSteps → F) (cVal : F),
            (∀ i : Fin numSteps, ∃ pT,
              AuthenticatedOpening s'.oracleLog traceRoot dom.logEvalLen
                (dom.shiftedIdx q i.val).val (tVals i) pT) ∧
            (∃ pC, AuthenticatedOpening s'.oracleLog compRoot dom.logEvalLen q.val cVal pC) ∧
            cVal = verifierAirRhs spec α q tVals) ∧
          FRIQueryEvidence dom.shift dom.h dom.hLogLe s'.oracleLog tHdr tFinal q ∧
          FRIQueryEvidence dom.shift dom.h spec.hCompLogLe s'.oracleLog cHdr cFinal q
  | 0, _, s, s', hwf, hmem => by
      simp only [verifierQueryLoop_zero, ProbStateM.mem_support_ret_iff, Option.some.injEq,
        Prod.mk.injEq] at hmem
      rcases hmem with ⟨-, rfl⟩
      exact ⟨hwf, oracleLogExtends_refl _, by simp, fun _ hlt ↦ (Nat.not_lt_zero _ hlt).elim⟩
  | k + 1, hk, s, s', hwf, hmem => by
      rw [verifierQueryLoop_succ, ProbStateM.mem_support_bind_some_iff] at hmem
      rcases hmem with ⟨_, s₁, hprev, hmem⟩
      rw [ProbStateM.mem_support_bind_some_iff] at hmem
      rcases hmem with ⟨tVals, s₂, htrace, hmem⟩
      rw [ProbStateM.mem_support_bind_some_iff] at hmem
      rcases hmem with ⟨cVal, s₃, hcomp, hmem⟩
      rw [ProbStateM.mem_support_bind_some_iff] at hmem
      rcases hmem with ⟨_, s₄, hass, hmem⟩
      rw [ProbStateM.mem_support_assert_iff] at hass
      rcases hass with ⟨hair, heq⟩ | ⟨_, hne⟩
      · simp only [Option.some.injEq, Prod.mk.injEq] at heq
        rw [heq.2] at hmem
        rw [ProbStateM.mem_support_bind_some_iff] at hmem
        rcases hmem with ⟨_, s₅, hfriT, hfriC⟩
        obtain ⟨hwf₁, hext₁, hlen₁, hev₁⟩ := verifierQueryLoop_support dom spec sampler
          traceRoot compRoot α tHdr tFinal cHdr cFinal rawQs k (Nat.le_of_succ_le hk) s s₁ hwf hprev
        obtain ⟨hwf₂, hext₂, -, -, hlen₂, hauthT⟩ :=
          readTraceStepsVerifier_support dom traceRoot _ numSteps s₁ s₂ tVals hwf₁ htrace
        obtain ⟨hwf₃, hext₃, -, -, hlen₃, pC, hauthC⟩ :=
          readAndCheckOpening_support _ _ _ s₂ s₃ cVal hwf₂ hcomp
        obtain ⟨hwf₅, hext₅, -, -, hlen₅, hevT⟩ :=
          friQueryVerifier_support dom.shift dom.h dom.hLogLe tHdr tFinal _ s₃ s₅ hwf₃ hfriT
        obtain ⟨hwf₆, hext₆, -, -, hlen₆, hevC⟩ :=
          friQueryVerifier_support dom.shift dom.h spec.hCompLogLe cHdr cFinal _ s₅ s' hwf₅ hfriC
        have hext₁₆ : OracleLogExtends s₁.oracleLog s'.oracleLog :=
          oracleLogExtends_trans hext₂ (oracleLogExtends_trans hext₃
            (oracleLogExtends_trans hext₅ hext₆))
        have hext₂₆ : OracleLogExtends s₂.oracleLog s'.oracleLog :=
          oracleLogExtends_trans hext₃ (oracleLogExtends_trans hext₅ hext₆)
        have hext₃₆ : OracleLogExtends s₃.oracleLog s'.oracleLog :=
          oracleLogExtends_trans hext₅ hext₆
        have hlen_tot : s'.oracleLog.length ≤ s.oracleLog.length +
            (k + 1) * ((numSteps + 1) * (dom.logEvalLen + 1) +
              friQueryFieldQueries dom.logEvalLen dom.logTraceLen +
              friQueryFieldQueries dom.logEvalLen spec.compDegLog) := by
          have h1 : (numSteps + 1) * (dom.logEvalLen + 1) =
              numSteps * (dom.logEvalLen + 1) + (dom.logEvalLen + 1) := by ring
          rw [Nat.succ_mul]
          omega
        refine ⟨hwf₆, oracleLogExtends_trans hext₁ hext₁₆, hlen_tot, fun a ha ↦ ?_⟩
        by_cases hak : a.val < k
        · rcases hev₁ a hak with ⟨⟨tv, cv, hta, ⟨pc, hca⟩, hEq⟩, htF, hcF⟩
          refine ⟨⟨tv, cv, fun i ↦ ?_, ⟨pc, authenticatedOpening_mono hwf₆ hext₁₆ hca⟩, hEq⟩,
            friQueryEvidence_mono hwf₆ hext₁₆ htF, friQueryEvidence_mono hwf₆ hext₁₆ hcF⟩
          obtain ⟨pt, hpt⟩ := hta i
          exact ⟨pt, authenticatedOpening_mono hwf₆ hext₁₆ hpt⟩
        · have haeq : a = ⟨k, hk⟩ := Fin.ext (by dsimp; omega)
          subst haeq
          refine ⟨⟨tVals, cVal, fun i ↦ ?_, ⟨pC, authenticatedOpening_mono hwf₆ hext₃₆ hauthC⟩,
            hair⟩, friQueryEvidence_mono hwf₆ hext₆ hevT, hevC⟩
          obtain ⟨pt, hpt⟩ := hauthT i
          exact ⟨pt, authenticatedOpening_mono hwf₆ hext₂₆ hpt⟩
      · cases hne

end VerifierSupport

/-! ### Generic WP composition helpers for oracle-log bad events -/

section GenericWPHelpers

variable {F : Type} {numQueries : ℕ}

/-- Generic WP split helper for sequencing two monadic steps against an oracle-log bad event. -/
theorem wpSuccess_bind_bad_le {α β : Type*} {Bad : OracleLog F numQueries → Prop}
    (m₁ : ProbStateM (ChannelState F numQueries) α)
    (m₂ : α → ProbStateM (ChannelState F numQueries) β)
    (s : ChannelState F numQueries) {ε₁ ε₂ : ℝ≥0∞}
    (h₁ : wpSuccess m₁ (fun _ s₁ ↦ Bad s₁.oracleLog) s ≤ ε₁)
    (h₂ : ∀ a s₁, some (a, s₁) ∈ (m₁ s).support → ¬ Bad s₁.oracleLog →
      wpSuccess (m₂ a) (fun _ s₂ ↦ Bad s₂.oracleLog) s₁ ≤ ε₂) :
    wpSuccess (ProbStateM.bind m₁ m₂) (fun _ s₂ ↦ Bad s₂.oracleLog) s ≤ ε₁ + ε₂ := by
  refine (wpSuccess_bind_split_le m₁ m₂ (fun _ s₁ ↦ ¬ Bad s₁.oracleLog)
    (fun _ s₂ ↦ Bad s₂.oracleLog) s h₂).trans ?_
  simp only [not_not]
  exact add_le_add h₁ le_rfl

/-- Sequence a zero-WP first step with a bounded continuation. -/
theorem wpSuccess_bind_zero_left {α β : Type*} {Bad : OracleLog F numQueries → Prop}
    (m₁ : ProbStateM (ChannelState F numQueries) α)
    (m₂ : α → ProbStateM (ChannelState F numQueries) β)
    (s : ChannelState F numQueries) {ε : ℝ≥0∞}
    (h₁ : wpSuccess m₁ (fun _ s₁ ↦ Bad s₁.oracleLog) s = 0)
    (h₂ : ∀ a s₁, some (a, s₁) ∈ (m₁ s).support → ¬ Bad s₁.oracleLog →
      wpSuccess (m₂ a) (fun _ s₂ ↦ Bad s₂.oracleLog) s₁ ≤ ε) :
    wpSuccess (ProbStateM.bind m₁ m₂) (fun _ s₂ ↦ Bad s₂.oracleLog) s ≤ ε := by
  simpa using wpSuccess_bind_bad_le m₁ m₂ s (le_of_eq h₁) h₂

/-- Sequence a bounded first step with a zero-WP continuation. -/
theorem wpSuccess_bind_zero_right {α β : Type*} {Bad : OracleLog F numQueries → Prop}
    (m₁ : ProbStateM (ChannelState F numQueries) α)
    (m₂ : α → ProbStateM (ChannelState F numQueries) β)
    (s : ChannelState F numQueries) {ε : ℝ≥0∞}
    (h₁ : wpSuccess m₁ (fun _ s₁ ↦ Bad s₁.oracleLog) s ≤ ε)
    (h₂ : ∀ a s₁, some (a, s₁) ∈ (m₁ s).support → ¬ Bad s₁.oracleLog →
      wpSuccess (m₂ a) (fun _ s₂ ↦ Bad s₂.oracleLog) s₁ = 0) :
    wpSuccess (ProbStateM.bind m₁ m₂) (fun _ s₂ ↦ Bad s₂.oracleLog) s ≤ ε := by
  simpa using wpSuccess_bind_bad_le m₁ m₂ s h₁ (fun a s₁ hm hc ↦ le_of_eq (h₂ a s₁ hm hc))

/-- Sequence two zero-WP steps to obtain a zero-WP composite. -/
theorem wpSuccess_bind_zero_eq {α β : Type*} {Bad : OracleLog F numQueries → Prop}
    (m₁ : ProbStateM (ChannelState F numQueries) α)
    (m₂ : α → ProbStateM (ChannelState F numQueries) β)
    (s : ChannelState F numQueries)
    (h₁ : wpSuccess m₁ (fun _ s₁ ↦ Bad s₁.oracleLog) s = 0)
    (h₂ : ∀ a s₁, some (a, s₁) ∈ (m₁ s).support → ¬ Bad s₁.oracleLog →
      wpSuccess (m₂ a) (fun _ s₂ ↦ Bad s₂.oracleLog) s₁ = 0) :
    wpSuccess (ProbStateM.bind m₁ m₂) (fun _ s₂ ↦ Bad s₂.oracleLog) s = 0 :=
  le_antisymm (wpSuccess_bind_zero_left m₁ m₂ s h₁ (fun a s₁ hm hc ↦ le_of_eq (h₂ a s₁ hm hc)))
    zero_le

/-- Any monadic step preserving `oracleLog` has zero probability of triggering `P` from a clean
state. -/
theorem wpSuccess_of_oracleLog_eq {α : Type*} {P : OracleLog F numQueries → Prop}
    {m : ProbStateM (ChannelState F numQueries) α} {s : ChannelState F numQueries}
    (hpres : ∀ a s', some (a, s') ∈ (m s).support → s'.oracleLog = s.oracleLog)
    (hnot : ¬ P s.oracleLog) :
    wpSuccess m (fun _ s' ↦ P s'.oracleLog) s = 0 :=
  wpEvent_eq_zero_of_support fun o ho hP ↦ by
    cases o with
    | none => exact hP
    | some p => exact hnot (hpres p.1 p.2 ho ▸ hP)

private theorem wpSuccess_ret_zero {α : Type*} {P : OracleLog F numQueries → Prop} (a : α)
    (s : ChannelState F numQueries) (hnot : ¬ P s.oracleLog) :
    wpSuccess (ProbStateM.ret a) (fun _ s' ↦ P s'.oracleLog) s = 0 :=
  wpSuccess_of_oracleLog_eq (fun _ _ ho ↦ by
    simp only [ProbStateM.mem_support_ret_iff, Option.some.injEq, Prod.mk.injEq] at ho
    rw [ho.2]) hnot

private theorem wpSuccess_read_zero {P : OracleLog F numQueries → Prop}
    (s : ChannelState F numQueries) (hnot : ¬ P s.oracleLog) :
    wpSuccess read (fun _ s' ↦ P s'.oracleLog) s = 0 :=
  wpSuccess_of_oracleLog_eq (fun _ _ ho ↦ (read_support ho).2.2.2) hnot

private theorem wpSuccess_readList_zero {P : OracleLog F numQueries → Prop}
    (n : ℕ) (s : ChannelState F numQueries) (hnot : ¬ P s.oracleLog) :
    wpSuccess (readList n) (fun _ s' ↦ P s'.oracleLog) s = 0 :=
  wpSuccess_of_oracleLog_eq (fun _ _ ho ↦ (readList_support ho).2.2.2) hnot

private theorem wpSuccess_assert_zero {P : OracleLog F numQueries → Prop}
    (prop : Prop) [Decidable prop] (s : ChannelState F numQueries) (hnot : ¬ P s.oracleLog) :
    wpSuccess (ProbStateM.assert prop) (fun _ s' ↦ P s'.oracleLog) s = 0 :=
  wpSuccess_of_oracleLog_eq (fun _ _ ho ↦ by
    rw [ProbStateM.mem_support_assert_iff] at ho
    rcases ho with ⟨_, heq⟩ | ⟨_, hne⟩
    · simp only [Option.some.injEq, Prod.mk.injEq] at heq; rw [heq.2]
    · cases hne) hnot

end GenericWPHelpers

section FieldWPHelpers

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {numQueries : ℕ}

/-- Generic zero-WP lifting across `merkleVerifyHash` and `readAndCheckOpening` for any oracle-log
event never triggered by leaf/node `hashOracle` calls. -/
private theorem wpSuccess_readAndCheckOpening_zero_of_merkle_hash_zero
    {P : OracleLog F numQueries → Prop}
    (hleaf : ∀ x (u : ChannelState F numQueries), ¬ P u.oracleLog →
      wpSuccess (hashOracle (.leaf x)) (fun _ s' ↦ P s'.oracleLog) u = 0)
    (hnode : ∀ x y (u : ChannelState F numQueries), ¬ P u.oracleLog →
      wpSuccess (hashOracle (.node x y)) (fun _ s' ↦ P s'.oracleLog) u = 0)
    (root : F) (d idx : ℕ) (s : ChannelState F numQueries) (hcl : ¬ P s.oracleLog) :
    wpSuccess (readAndCheckOpening root d idx) (fun _ s' ↦ P s'.oracleLog) s = 0 := by
  rw [readAndCheckOpening_eq]
  refine wpSuccess_bind_zero_eq read _ s (wpSuccess_read_zero s hcl) fun val s₁ _ hcl₁ ↦ ?_
  refine wpSuccess_bind_zero_eq (readList d) _ s₁ (wpSuccess_readList_zero d s₁ hcl₁)
    fun path s₂ _ hcl₂ ↦ ?_
  exact wpSuccess_bind_zero_eq (merkleCheck root d idx val path) _ s₂
    (wpSuccess_merkleCheck_zero_of_hash_zero hleaf hnode root d idx val path s₂ hcl₂)
    fun _ s₃ _ hcl₃ ↦ wpSuccess_ret_zero val s₃ hcl₃

/-- Generic zero-WP lifting across `verifierQueryLoop` whenever `readAndCheckOpening` has zero WP
for `P`. -/
private theorem wpSuccess_verifierQueryLoop_zero_of_open_zero
    {P : OracleLog F numQueries → Prop}
    (hOpen : ∀ root d idx (u : ChannelState F numQueries), ¬ P u.oracleLog →
      wpSuccess (readAndCheckOpening root d idx) (fun _ s' ↦ P s'.oracleLog) u = 0)
    (dom : StarkDomain F) {numSteps : ℕ} (spec : StarkSpec F dom numSteps)
    (sampler : QuerySampler F) (tr cr α : F)
    (tHdr : FRIVerifierHeader F dom.logTraceLen) (tFinal : F)
    (cHdr : FRIVerifierHeader F spec.compDegLog) (cFinal : F)
    (rawQs : Fin numQueries → F) :
    ∀ (k : ℕ) (hk : k ≤ numQueries) (s : ChannelState F numQueries),
      ¬ P s.oracleLog →
      wpSuccess (verifierQueryLoop dom spec sampler numQueries tr cr α tHdr tFinal cHdr cFinal
        rawQs k hk) (fun _ s' ↦ P s'.oracleLog) s = 0 := by
  have hfriQ : ∀ (d r : ℕ) (hr : r ≤ d) (hdr : FRIVerifierHeader F r) (fv : F)
      (q : Fin (2 ^ d)) (u : ChannelState F numQueries), ¬ P u.oracleLog →
      wpSuccess (friQueryVerifier dom.shift dom.h hr hdr fv q)
        (fun _ s' ↦ P s'.oracleLog) u = 0 := by
    intro d r hr hdr fv q u hu
    have hloop : ∀ (m : ℕ) (hm : m ≤ r) (v : ChannelState F numQueries), ¬ P v.oracleLog →
        wpSuccess (friQueryLoopVerifier dom.shift dom.h hr hdr q m hm)
          (fun _ s' ↦ P s'.oracleLog) v = 0 := by
      intro m
      induction m with
      | zero => intro _ v hv; simpa [friQueryLoopVerifier_zero] using wpSuccess_ret_zero () v hv
      | succ m ih =>
          intro hm v hv
          rw [friQueryLoopVerifier_succ]
          refine wpSuccess_bind_zero_eq
            (friQueryLoopVerifier dom.shift dom.h hr hdr q m (Nat.le_of_succ_le hm)) _ v
            (ih (Nat.le_of_succ_le hm) v hv) fun _ v₁ _ hv₁ ↦ ?_
          refine wpSuccess_bind_zero_eq (readAndCheckOpening _ _ _) _ v₁
            (hOpen _ _ _ v₁ hv₁) fun _ v₂ _ hv₂ ↦ ?_
          refine wpSuccess_bind_zero_eq (readAndCheckOpening _ _ _) _ v₂
            (hOpen _ _ _ v₂ hv₂) fun _ v₃ _ hv₃ ↦ ?_
          exact wpSuccess_bind_zero_eq (readAndCheckOpening _ _ _) _ v₃
            (hOpen _ _ _ v₃ hv₃) fun _ v₄ _ hv₄ ↦ wpSuccess_assert_zero _ v₄ hv₄
    rw [friQueryVerifier_eq]
    refine wpSuccess_bind_zero_eq (friQueryLoopVerifier dom.shift dom.h hr hdr q r le_rfl) _ u
      (hloop r le_rfl u hu) fun _ u₁ _ hu₁ ↦ ?_
    exact wpSuccess_bind_zero_eq (readAndCheckOpening _ _ _) _ u₁
      (hOpen _ _ _ u₁ hu₁) fun _ u₂ _ hu₂ ↦ wpSuccess_assert_zero _ u₂ hu₂
  have htrace : ∀ (q : Fin dom.evalLen) (m : ℕ) (u : ChannelState F numQueries), ¬ P u.oracleLog →
      wpSuccess (readTraceStepsVerifier dom numQueries tr q m)
        (fun _ s' ↦ P s'.oracleLog) u = 0 := by
    intro q m
    induction m with
    | zero => intro u hu; simpa [readTraceStepsVerifier_zero] using wpSuccess_ret_zero _ u hu
    | succ m ih =>
        intro u hu
        rw [readTraceStepsVerifier_succ]
        refine wpSuccess_bind_zero_eq (readTraceStepsVerifier dom numQueries tr q m) _ u
          (ih u hu) fun _ u₁ _ hu₁ ↦ ?_
        exact wpSuccess_bind_zero_eq (readAndCheckOpening tr dom.logEvalLen _) _ u₁
          (hOpen _ _ _ u₁ hu₁) fun _ u₂ _ hu₂ ↦ wpSuccess_ret_zero _ u₂ hu₂
  intro k
  induction k with
  | zero => intro _ s hcl; simpa [verifierQueryLoop_zero] using wpSuccess_ret_zero () s hcl
  | succ k ih =>
      intro hk s hcl
      rw [verifierQueryLoop_succ]
      refine wpSuccess_bind_zero_eq
        (verifierQueryLoop dom spec sampler numQueries tr cr α tHdr tFinal cHdr cFinal rawQs k
          (Nat.le_of_succ_le hk)) _ s
        (ih (Nat.le_of_succ_le hk) s hcl) fun _ s₁ _ hcl₁ ↦ ?_
      refine wpSuccess_bind_zero_eq (readTraceStepsVerifier dom numQueries tr _ numSteps) _ s₁
        (htrace _ numSteps s₁ hcl₁) fun _ s₂ _ hcl₂ ↦ ?_
      refine wpSuccess_bind_zero_eq (readAndCheckOpening cr dom.logEvalLen _) _ s₂
        (hOpen _ _ _ s₂ hcl₂) fun _ s₃ _ hcl₃ ↦ ?_
      refine wpSuccess_bind_zero_eq (ProbStateM.assert _) _ s₃
        (wpSuccess_assert_zero _ s₃ hcl₃) fun _ s₄ _ hcl₄ ↦ ?_
      exact wpSuccess_bind_zero_eq (friQueryVerifier dom.shift dom.h dom.hLogLe tHdr tFinal _) _ s₄
        (hfriQ _ _ dom.hLogLe tHdr tFinal _ s₄ hcl₄)
        fun _ s₅ _ hcl₅ ↦ hfriQ _ _ spec.hCompLogLe cHdr cFinal _ s₅ hcl₅

/-- Single `hashOracle` call never triggers `PrefixTargetHitQuery`. -/
theorem wpSuccess_hashOracle_prefixTargetQuery_zero
    {QPred : OracleLog F numQueries → F → (Fin numQueries → F) → Prop}
    (k : HashKey F) (s : ChannelState F numQueries)
    (hcl : ¬ PrefixTargetHitQuery QPred s.oracleLog) :
    wpSuccess (hashOracle k) (fun _ s' ↦ PrefixTargetHitQuery QPred s'.oracleLog) s = 0 :=
  wpEvent_eq_zero_of_support fun o ho hbad ↦ by
    cases o with
    | none => exact hbad
    | some p =>
        rcases p with ⟨v', s'⟩
        rw [mem_support_hashOracle_iff] at ho
        rcases ho with ⟨_, _, heq⟩ | ⟨_, _, heq⟩
        · simp only [Option.some.injEq, Prod.mk.injEq] at heq
          exact hcl (heq.2 ▸ hbad)
        · simp only [Option.some.injEq, Prod.mk.injEq] at heq
          rw [heq.2] at hbad
          exact hcl ((prefixTargetHitQuery_cons_field_iff QPred _ _ _).mp hbad)

end FieldWPHelpers

/-! ### Verifier-stage freshness/collision WP bound -/

section FreshnessWP

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {numQueries : ℕ}

private theorem wpSuccess_absorb_freshHitsKnown_le (msg : F) {L : ℕ}
    (s : ChannelState F numQueries) (hL : s.oracleLog.length ≤ L)
    (hcl : ¬ FreshHitsKnownLog s.oracleLog) :
    wpSuccess (absorb msg) (fun _ s' ↦ FreshHitsKnownLog s'.oracleLog) s ≤
      ((3 * L + 3 : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) :=
  wpSuccess_absorb_le msg s hcl <|
    (wpSuccess_hashOracle_freshHitsKnown_le _ s hcl).trans
      (ENNReal.div_le_div_right (Nat.cast_le.mpr (by omega)) _)

private theorem wpSuccess_challenge_freshHitsKnown_le {L : ℕ}
    (s : ChannelState F numQueries) (hL : s.oracleLog.length ≤ L)
    (hcl : ¬ FreshHitsKnownLog s.oracleLog) :
    wpSuccess challenge (fun _ s' ↦ FreshHitsKnownLog s'.oracleLog) s ≤
      ((3 * L + 3 : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) :=
  wpSuccess_challenge_le s hcl <|
    (wpSuccess_hashOracle_freshHitsKnown_le _ s hcl).trans
      (ENNReal.div_le_div_right (Nat.cast_le.mpr (by omega)) _)

private theorem wpSuccess_getQueryBatch_freshHitsKnown_zero
    (s : ChannelState F numQueries) (hcl : ¬ FreshHitsKnownLog s.oracleLog) :
    wpSuccess getQueryBatch (fun _ s' ↦ FreshHitsKnownLog s'.oracleLog) s = 0 :=
  wpEvent_eq_zero_of_support fun o ho hbad ↦ by
    cases o with
    | none => exact hbad
    | some p =>
        rcases p with ⟨vs', s'⟩
        rw [getQueryBatch_eq_bind, ProbStateM.mem_support_bind_some_iff] at ho
        rcases ho with ⟨st, s₁, hget, hq⟩
        simp only [ProbStateM.mem_support_get_iff, Option.some.injEq, Prod.mk.injEq] at hget
        rcases hget with ⟨rfl, rfl⟩
        rw [mem_support_queryBatchOracle_iff] at hq
        rcases hq with ⟨_, _, heq⟩ | ⟨_, _, heq⟩
        · simp only [Option.some.injEq, Prod.mk.injEq] at heq
          exact hcl (heq.2 ▸ hbad)
        · simp only [Option.some.injEq, Prod.mk.injEq] at heq
          rw [heq.2] at hbad
          exact hcl ((freshHitsKnownLog_cons_batch_iff _ _ _).mp hbad)

private theorem wpSuccess_readAndCheckOpening_freshHitsKnown_le (root : F) (d idx L : ℕ)
    (s : ChannelState F numQueries) (hL : s.oracleLog.length + d ≤ L)
    (hcl : ¬ FreshHitsKnownLog s.oracleLog) :
    wpSuccess (readAndCheckOpening root d idx) (fun _ s' ↦ FreshHitsKnownLog s'.oracleLog) s ≤
      ((d + 1 : ℕ) : ℝ≥0∞) * (((3 * L + 3 : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)) := by
  rw [readAndCheckOpening_eq]
  refine wpSuccess_bind_zero_left read _ s (wpSuccess_read_zero s hcl) fun val s₁ hr₁ hcl₁ ↦ ?_
  have h1 := read_support hr₁
  refine wpSuccess_bind_zero_left (readList d) _ s₁ (wpSuccess_readList_zero d s₁ hcl₁)
    fun path s₂ hr₂ hcl₂ ↦ ?_
  have h2 := readList_support hr₂
  exact wpSuccess_bind_zero_right (merkleCheck root d idx val path) _ s₂
    ((wpSuccess_merkleCheck_freshHitsKnown_le root d idx val path s₂ hcl₂).trans (by
      gcongr
      have : s₂.oracleLog.length = s.oracleLog.length := by rw [h2.2.2.2, h1.2.2.2]
      omega))
    fun _ s₃ _ hcl₃ ↦ wpSuccess_ret_zero val s₃ hcl₃

private theorem wpSuccess_friCommitLoopVerifier_freshHitsKnown_le (root0 : F) (L : ℕ) :
    ∀ (k : ℕ) (s : ChannelState F numQueries),
      OracleLogWellFormed s.oracleLog → s.oracleLog.length + 3 * k ≤ L →
      ¬ FreshHitsKnownLog s.oracleLog →
      wpSuccess (friCommitLoopVerifier root0 k) (fun _ s' ↦ FreshHitsKnownLog s'.oracleLog) s ≤
        ((3 * k : ℕ) : ℝ≥0∞) * (((3 * L + 3 : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞))
  | 0, s, _, _, hcl => by
      simp only [friCommitLoopVerifier_zero, mul_zero, Nat.cast_zero, zero_mul]
      exact le_of_eq (wpSuccess_ret_zero _ s hcl)
  | k + 1, s, hwf, hL, hcl => by
      let δ : ℝ≥0∞ := ((3 * L + 3 : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)
      rw [friCommitLoopVerifier_succ]
      refine (wpSuccess_bind_bad_le (ε₂ := δ + (δ + δ)) (friCommitLoopVerifier root0 k) _ s
        (wpSuccess_friCommitLoopVerifier_freshHitsKnown_le root0 L k s hwf (by omega) hcl)
        fun prev s₁ hprev hcl₁ ↦ ?_).trans ?_
      · obtain ⟨hwf₁, -, -, -, hlen₁, -⟩ :=
          friCommitLoopVerifier_support root0 k s s₁ prev hwf hprev
        refine wpSuccess_bind_bad_le (ε₂ := δ + δ) challenge _ s₁
          (wpSuccess_challenge_freshHitsKnown_le s₁ (by omega) hcl₁) fun β s₂ hchβ hcl₂ ↦ ?_
        obtain ⟨hwf₂, -, -, -, -, -, -, hlen₂⟩ := challenge_support_extract hwf₁ hchβ
        refine wpSuccess_bind_bad_le (ε₂ := δ) (absorb β) _ s₂
          (wpSuccess_absorb_freshHitsKnown_le β s₂ (by omega) hcl₂) fun _ s₃ hab₁ hcl₃ ↦ ?_
        obtain ⟨hwf₃, -, -, -, -, -, hlen₃⟩ := absorb_support_extract β hwf₂ hab₁
        refine wpSuccess_bind_zero_left read _ s₃ (wpSuccess_read_zero s₃ hcl₃)
          fun nr s₄ hnr hcl₄ ↦ ?_
        have h4len : s₄.oracleLog.length = s₃.oracleLog.length :=
          congrArg List.length (read_support hnr).2.2.2
        exact wpSuccess_bind_zero_right (absorb nr) _ s₄
          (wpSuccess_absorb_freshHitsKnown_le nr s₄ (by omega) hcl₄)
          fun _ s₅ _ hcl₅ ↦ wpSuccess_ret_zero _ s₅ hcl₅
      · change ((3 * k : ℕ) : ℝ≥0∞) * δ + (δ + (δ + δ)) ≤ ((3 * (k + 1) : ℕ) : ℝ≥0∞) * δ
        have h3 : (3 * (k + 1) : ℕ) = 3 * k + 1 + 1 + 1 := by omega
        rw [h3]; push_cast; ring_nf; exact le_rfl

private theorem wpSuccess_friCommitVerifier_freshHitsKnown_le (root0 : F) (r L : ℕ)
    (s : ChannelState F numQueries) (hwf : OracleLogWellFormed s.oracleLog)
    (hL : s.oracleLog.length + (3 * r + 1) ≤ L) (hcl : ¬ FreshHitsKnownLog s.oracleLog) :
    wpSuccess (friCommitVerifier root0 r) (fun _ s' ↦ FreshHitsKnownLog s'.oracleLog) s ≤
      ((3 * r + 1 : ℕ) : ℝ≥0∞) * (((3 * L + 3 : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)) := by
  let δ : ℝ≥0∞ := ((3 * L + 3 : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)
  rw [friCommitVerifier_eq]
  refine (wpSuccess_bind_bad_le (ε₂ := δ) (friCommitLoopVerifier root0 r) _ s
    (wpSuccess_friCommitLoopVerifier_freshHitsKnown_le root0 L r s hwf (by omega) hcl)
    fun hdr s₁ hloop hcl₁ ↦ ?_).trans ?_
  · obtain ⟨hwf₁, -, -, -, hlen₁, -⟩ :=
      friCommitLoopVerifier_support root0 r s s₁ hdr hwf hloop
    refine wpSuccess_bind_zero_left read _ s₁ (wpSuccess_read_zero s₁ hcl₁)
      fun fv s₂ hfv hcl₂ ↦ ?_
    have h2len : s₂.oracleLog.length = s₁.oracleLog.length :=
      congrArg List.length (read_support hfv).2.2.2
    exact wpSuccess_bind_zero_right (absorb fv) _ s₂
      (wpSuccess_absorb_freshHitsKnown_le fv s₂ (by omega) hcl₂)
      fun _ s₃ _ hcl₃ ↦ wpSuccess_ret_zero _ s₃ hcl₃
  · change ((3 * r : ℕ) : ℝ≥0∞) * δ + δ ≤ ((3 * r + 1 : ℕ) : ℝ≥0∞) * δ
    push_cast; ring_nf; exact le_rfl

private theorem wpSuccess_friQueryLoopVerifier_freshHitsKnown_le (shift h : F) {d r : ℕ}
    (hr : r ≤ d) (hdr : FRIVerifierHeader F r) (q : Fin (2 ^ d)) (L : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ r) (s : ChannelState F numQueries),
      OracleLogWellFormed s.oracleLog →
      s.oracleLog.length + friQueryLoopFieldQueries d k ≤ L →
      ¬ FreshHitsKnownLog s.oracleLog →
      wpSuccess (friQueryLoopVerifier shift h hr hdr q k hk)
        (fun _ s' ↦ FreshHitsKnownLog s'.oracleLog) s ≤
        ((friQueryLoopFieldQueries d k : ℕ) : ℝ≥0∞) *
          (((3 * L + 3 : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞))
  | 0, _, s, _, _, hcl => by
      simp only [friQueryLoopVerifier_zero, friQueryLoopFieldQueries_zero, Nat.cast_zero, zero_mul]
      exact le_of_eq (wpSuccess_ret_zero () s hcl)
  | k + 1, hk, s, hwf, hL, hcl => by
      let δ : ℝ≥0∞ := ((3 * L + 3 : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)
      let c₁ : ℝ≥0∞ := ((d - k + 1 : ℕ) : ℝ≥0∞) * δ
      let c₂ : ℝ≥0∞ := ((d - (k + 1) + 1 : ℕ) : ℝ≥0∞) * δ
      rw [friQueryLoopVerifier_succ]
      refine (wpSuccess_bind_bad_le (ε₂ := c₁ + (c₁ + c₂))
        (friQueryLoopVerifier shift h hr hdr q k (Nat.le_of_succ_le hk)) _ s
        (wpSuccess_friQueryLoopVerifier_freshHitsKnown_le shift h hr hdr q L k
          (Nat.le_of_succ_le hk) s hwf
          (by simp only [friQueryLoopFieldQueries_succ] at hL; omega) hcl)
        fun _ s₁ hprev hcl₁ ↦ ?_).trans ?_
      · obtain ⟨hwf₁, -, -, -, hlen₁, -⟩ :=
          friQueryLoopVerifier_support shift h hr hdr q k (Nat.le_of_succ_le hk) s s₁ hwf hprev
        simp only [friQueryLoopFieldQueries_succ] at hL
        refine wpSuccess_bind_bad_le (ε₂ := c₁ + c₂) (readAndCheckOpening _ (d - k) _) _ s₁
          (wpSuccess_readAndCheckOpening_freshHitsKnown_le _ (d - k) _ L s₁ (by omega) hcl₁)
          fun vPos s₂ ho1 hcl₂ ↦ ?_
        obtain ⟨hwf₂, -, -, -, hlen₂, -⟩ := readAndCheckOpening_support _ _ _ s₁ s₂ vPos hwf₁ ho1
        refine wpSuccess_bind_bad_le (ε₂ := c₂) (readAndCheckOpening _ (d - k) _) _ s₂
          (wpSuccess_readAndCheckOpening_freshHitsKnown_le _ (d - k) _ L s₂ (by omega) hcl₂)
          fun vNeg s₃ ho2 hcl₃ ↦ ?_
        obtain ⟨hwf₃, -, -, -, hlen₃, -⟩ := readAndCheckOpening_support _ _ _ s₂ s₃ vNeg hwf₂ ho2
        exact wpSuccess_bind_zero_right (readAndCheckOpening _ (d - (k + 1)) _) _ s₃
          (wpSuccess_readAndCheckOpening_freshHitsKnown_le _ (d - (k + 1)) _ L s₃ (by omega) hcl₃)
          fun _ s₄ _ hcl₄ ↦ wpSuccess_assert_zero _ s₄ hcl₄
      · change ((friQueryLoopFieldQueries d k : ℕ) : ℝ≥0∞) * δ + (c₁ + (c₁ + c₂)) ≤
          ((friQueryLoopFieldQueries d (k + 1) : ℕ) : ℝ≥0∞) * δ
        dsimp only [c₁, c₂]
        simp only [friQueryLoopFieldQueries_succ]; push_cast; ring_nf; exact le_rfl

private theorem wpSuccess_friQueryVerifier_freshHitsKnown_le (shift h : F) {d r : ℕ}
    (hr : r ≤ d) (hdr : FRIVerifierHeader F r) (finalVal : F) (q : Fin (2 ^ d)) (L : ℕ)
    (s : ChannelState F numQueries) (hwf : OracleLogWellFormed s.oracleLog)
    (hL : s.oracleLog.length + friQueryFieldQueries d r ≤ L)
    (hcl : ¬ FreshHitsKnownLog s.oracleLog) :
    wpSuccess (friQueryVerifier shift h hr hdr finalVal q)
      (fun _ s' ↦ FreshHitsKnownLog s'.oracleLog) s ≤
      ((friQueryFieldQueries d r : ℕ) : ℝ≥0∞) *
        (((3 * L + 3 : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)) := by
  let δ : ℝ≥0∞ := ((3 * L + 3 : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)
  let cF : ℝ≥0∞ := ((d - r + 1 : ℕ) : ℝ≥0∞) * δ
  rw [friQueryVerifier_eq]
  simp only [friQueryFieldQueries_eq] at hL ⊢
  refine (wpSuccess_bind_bad_le (ε₂ := cF) (friQueryLoopVerifier shift h hr hdr q r le_rfl) _ s
    (wpSuccess_friQueryLoopVerifier_freshHitsKnown_le shift h hr hdr q L r le_rfl s hwf
      (by omega) hcl)
    fun _ s₁ hloop hcl₁ ↦ ?_).trans ?_
  · obtain ⟨hwf₁, -, -, -, hlen₁, -⟩ :=
      friQueryLoopVerifier_support shift h hr hdr q r le_rfl s s₁ hwf hloop
    exact wpSuccess_bind_zero_right (readAndCheckOpening _ (d - r) _) _ s₁
      (wpSuccess_readAndCheckOpening_freshHitsKnown_le _ (d - r) _ L s₁ (by omega) hcl₁)
      fun _ s₂ _ hcl₂ ↦ wpSuccess_assert_zero _ s₂ hcl₂
  · change ((friQueryLoopFieldQueries d r : ℕ) : ℝ≥0∞) * δ + cF ≤ _
    dsimp only [cF]
    rw [← add_mul, ← Nat.cast_add]

private theorem wpSuccess_readTraceStepsVerifier_freshHitsKnown_le (dom : StarkDomain F)
    (traceRoot : F) (q : Fin dom.evalLen) (L : ℕ) :
    ∀ (k : ℕ) (s : ChannelState F numQueries),
      OracleLogWellFormed s.oracleLog →
      s.oracleLog.length + k * (dom.logEvalLen + 1) ≤ L →
      ¬ FreshHitsKnownLog s.oracleLog →
      wpSuccess (readTraceStepsVerifier dom numQueries traceRoot q k)
        (fun _ s' ↦ FreshHitsKnownLog s'.oracleLog) s ≤
        ((k * (dom.logEvalLen + 1) : ℕ) : ℝ≥0∞) *
          (((3 * L + 3 : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞))
  | 0, s, _, _, hcl => by
      simp only [readTraceStepsVerifier_zero, zero_mul, Nat.cast_zero]
      exact le_of_eq (wpSuccess_ret_zero _ s hcl)
  | k + 1, s, hwf, hL, hcl => by
      let δ : ℝ≥0∞ := ((3 * L + 3 : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)
      let cS : ℝ≥0∞ := ((dom.logEvalLen + 1 : ℕ) : ℝ≥0∞) * δ
      rw [readTraceStepsVerifier_succ]
      rw [Nat.succ_mul] at hL
      refine (wpSuccess_bind_bad_le (ε₂ := cS)
        (readTraceStepsVerifier dom numQueries traceRoot q k) _ s
        (wpSuccess_readTraceStepsVerifier_freshHitsKnown_le dom traceRoot q L k s hwf
          (by omega) hcl)
        fun prev s₁ hprev hcl₁ ↦ ?_).trans ?_
      · obtain ⟨hwf₁, -, -, -, hlen₁, -⟩ :=
          readTraceStepsVerifier_support dom traceRoot q k s s₁ prev hwf hprev
        exact wpSuccess_bind_zero_right (readAndCheckOpening traceRoot dom.logEvalLen _) _ s₁
          (wpSuccess_readAndCheckOpening_freshHitsKnown_le traceRoot dom.logEvalLen _ L s₁
            (by omega) hcl₁)
          fun _ s₂ _ hcl₂ ↦ wpSuccess_ret_zero _ s₂ hcl₂
      · change ((k * (dom.logEvalLen + 1) : ℕ) : ℝ≥0∞) * δ + cS ≤
          (((k + 1) * (dom.logEvalLen + 1) : ℕ) : ℝ≥0∞) * δ
        dsimp only [cS]; rw [Nat.succ_mul]; push_cast; ring_nf; exact le_rfl

private theorem wpSuccess_verifierQueryLoop_freshHitsKnown_le (dom : StarkDomain F) {numSteps : ℕ}
    (spec : StarkSpec F dom numSteps) (sampler : QuerySampler F)
    (traceRoot compRoot α : F)
    (tHdr : FRIVerifierHeader F dom.logTraceLen) (tFinal : F)
    (cHdr : FRIVerifierHeader F spec.compDegLog) (cFinal : F)
    (rawQs : Fin numQueries → F) (L : ℕ) :
    let stepCost := (numSteps + 1) * (dom.logEvalLen + 1) +
      friQueryFieldQueries dom.logEvalLen dom.logTraceLen +
      friQueryFieldQueries dom.logEvalLen spec.compDegLog
    ∀ (k : ℕ) (hk : k ≤ numQueries) (s : ChannelState F numQueries),
      OracleLogWellFormed s.oracleLog → s.oracleLog.length + k * stepCost ≤ L →
      ¬ FreshHitsKnownLog s.oracleLog →
      wpSuccess (verifierQueryLoop dom spec sampler numQueries traceRoot compRoot α
          tHdr tFinal cHdr cFinal rawQs k hk)
        (fun _ s' ↦ FreshHitsKnownLog s'.oracleLog) s ≤
        ((k * stepCost : ℕ) : ℝ≥0∞) * (((3 * L + 3 : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞))
  | 0, _, s, _, _, hcl => by
      simp only [verifierQueryLoop_zero, zero_mul, Nat.cast_zero]
      exact le_of_eq (wpSuccess_ret_zero () s hcl)
  | k + 1, hk, s, hwf, hL, hcl => by
      let stepCost := (numSteps + 1) * (dom.logEvalLen + 1) +
        friQueryFieldQueries dom.logEvalLen dom.logTraceLen +
        friQueryFieldQueries dom.logEvalLen spec.compDegLog
      let δ : ℝ≥0∞ := ((3 * L + 3 : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)
      let cTr : ℝ≥0∞ := ((numSteps * (dom.logEvalLen + 1) : ℕ) : ℝ≥0∞) * δ
      let cCp : ℝ≥0∞ := ((dom.logEvalLen + 1 : ℕ) : ℝ≥0∞) * δ
      let cFT : ℝ≥0∞ := ((friQueryFieldQueries dom.logEvalLen dom.logTraceLen : ℕ) : ℝ≥0∞) * δ
      let cFC : ℝ≥0∞ := ((friQueryFieldQueries dom.logEvalLen spec.compDegLog : ℕ) : ℝ≥0∞) * δ
      have hStepExpand : (numSteps + 1) * (dom.logEvalLen + 1) =
          numSteps * (dom.logEvalLen + 1) + (dom.logEvalLen + 1) := by ring
      rw [verifierQueryLoop_succ]
      have hLk : s.oracleLog.length + k * stepCost ≤ L := by
        change s.oracleLog.length + (k + 1) * stepCost ≤ L at hL
        rw [Nat.succ_mul] at hL; omega
      refine (wpSuccess_bind_bad_le (ε₂ := cTr + (cCp + (cFT + cFC)))
        (verifierQueryLoop dom spec sampler numQueries traceRoot compRoot α
          tHdr tFinal cHdr cFinal rawQs k (Nat.le_of_succ_le hk)) _ s
        (wpSuccess_verifierQueryLoop_freshHitsKnown_le dom spec sampler traceRoot compRoot α
          tHdr tFinal cHdr cFinal rawQs L k (Nat.le_of_succ_le hk) s hwf hLk hcl)
        fun _ s₁ hprev hcl₁ ↦ ?_).trans ?_
      · obtain ⟨hwf₁, -, hlen₁, -⟩ :=
          verifierQueryLoop_support dom spec sampler traceRoot compRoot α
            tHdr tFinal cHdr cFinal rawQs k (Nat.le_of_succ_le hk) s s₁ hwf hprev
        change s.oracleLog.length + (k + 1) * stepCost ≤ L at hL
        rw [Nat.succ_mul] at hL
        dsimp only [stepCost] at hL
        refine wpSuccess_bind_bad_le (ε₂ := cCp + (cFT + cFC))
          (readTraceStepsVerifier dom numQueries traceRoot _ numSteps) _ s₁
          (wpSuccess_readTraceStepsVerifier_freshHitsKnown_le dom traceRoot _ L numSteps s₁ hwf₁
            (by omega) hcl₁)
          fun tVals s₂ htr hcl₂ ↦ ?_
        obtain ⟨hwf₂, -, -, -, hlen₂, -⟩ :=
          readTraceStepsVerifier_support dom traceRoot _ numSteps s₁ s₂ tVals hwf₁ htr
        refine wpSuccess_bind_bad_le (ε₂ := cFT + cFC)
          (readAndCheckOpening compRoot dom.logEvalLen _) _ s₂
          (wpSuccess_readAndCheckOpening_freshHitsKnown_le compRoot dom.logEvalLen _ L s₂
            (by omega) hcl₂)
          fun cVal s₃ hcp hcl₃ ↦ ?_
        obtain ⟨hwf₃, -, -, -, hlen₃, -⟩ :=
          readAndCheckOpening_support _ _ _ s₂ s₃ cVal hwf₂ hcp
        refine wpSuccess_bind_zero_left (ProbStateM.assert _) _ s₃
          (wpSuccess_assert_zero _ s₃ hcl₃) fun _ s₄ hass hcl₄ ↦ ?_
        rw [ProbStateM.mem_support_assert_iff] at hass
        rcases hass with ⟨_, heq⟩ | ⟨_, hne⟩
        · simp only [Option.some.injEq, Prod.mk.injEq] at heq
          rw [heq.2]
          refine wpSuccess_bind_bad_le (ε₂ := cFC)
            (friQueryVerifier dom.shift dom.h dom.hLogLe tHdr tFinal _) _ s₃
            (wpSuccess_friQueryVerifier_freshHitsKnown_le dom.shift dom.h dom.hLogLe tHdr tFinal _
              L s₃ hwf₃ (by omega) hcl₃)
            fun _ s₅ hfriT hcl₅ ↦ ?_
          obtain ⟨hwf₅, -, -, -, hlen₅, -⟩ :=
            friQueryVerifier_support dom.shift dom.h dom.hLogLe tHdr tFinal _ s₃ s₅ hwf₃ hfriT
          exact wpSuccess_friQueryVerifier_freshHitsKnown_le dom.shift dom.h spec.hCompLogLe
            cHdr cFinal _ L s₅ hwf₅ (by omega) hcl₅
        · cases hne
      · change ((k * stepCost : ℕ) : ℝ≥0∞) * δ + (cTr + (cCp + (cFT + cFC))) ≤
          (((k + 1) * stepCost : ℕ) : ℝ≥0∞) * δ
        rw [Nat.succ_mul]
        dsimp only [stepCost, cTr, cCp, cFT, cFC]
        rw [hStepExpand]
        push_cast; ring_nf; exact le_rfl

/-- **Verifier-stage freshness/collision WP bound**: starting from a clean well-formed log of
length `≤ qA`, `verifyMonad` triggers `FreshHitsKnownLog` with probability at most
`vQ * (3 * (qA + vQ + 1) + 3) / |F|`. -/
theorem wpSuccess_verifyMonad_freshHitsKnown_le (dom : StarkDomain F) {numSteps : ℕ}
    (spec : StarkSpec F dom numSteps) (sampler : QuerySampler F) {qA : ℕ}
    (s0 : ChannelState F numQueries) (hwf0 : OracleLogWellFormed s0.oracleLog)
    (hLen : s0.oracleLog.length ≤ qA) (hcl0 : ¬ FreshHitsKnownLog s0.oracleLog) :
    let vQ := verifierFieldQueryBudget dom spec numQueries
    wpSuccess (verifyMonad dom spec sampler numQueries)
      (fun _ s' ↦ FreshHitsKnownLog s'.oracleLog) s0 ≤
      (vQ : ℝ≥0∞) * (((3 * (qA + vQ + 1) + 3 : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)) := by
  let vQ := verifierFieldQueryBudget dom spec numQueries
  let L := qA + vQ + 1
  let δ : ℝ≥0∞ := ((3 * L + 3 : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)
  let cT : ℝ≥0∞ := ((3 * dom.logTraceLen + 1 : ℕ) : ℝ≥0∞) * δ
  let cC : ℝ≥0∞ := ((3 * spec.compDegLog + 1 : ℕ) : ℝ≥0∞) * δ
  let cQ : ℝ≥0∞ := ((numQueries * ((numSteps + 1) * (dom.logEvalLen + 1) +
      friQueryFieldQueries dom.logEvalLen dom.logTraceLen +
      friQueryFieldQueries dom.logEvalLen spec.compDegLog) : ℕ) : ℝ≥0∞) * δ
  have hvQ_def : vQ = 4 + (3 * dom.logTraceLen + 1) + (3 * spec.compDegLog + 1) +
      numQueries * ((numSteps + 1) * (dom.logEvalLen + 1) +
        friQueryFieldQueries dom.logEvalLen dom.logTraceLen +
        friQueryFieldQueries dom.logEvalLen spec.compDegLog) := rfl
  rw [verifyMonad_eq]
  refine wpSuccess_bind_zero_left read _ s0 (wpSuccess_read_zero s0 hcl0) fun tr s₁ hr1 hcl₁ ↦ ?_
  have h1 := read_support hr1
  have hwf₁ : OracleLogWellFormed s₁.oracleLog := h1.2.2.2 ▸ hwf0
  have hlen₁ : s₁.oracleLog.length = s0.oracleLog.length := congrArg List.length h1.2.2.2
  refine (wpSuccess_bind_bad_le (ε₂ := δ + (δ + (δ + (cT + (cC + cQ))))) (absorb tr) _ s₁
    (wpSuccess_absorb_freshHitsKnown_le tr (L := L) s₁ (by omega) hcl₁)
    fun _ s₂ habT hcl₂ ↦ ?_).trans ?_
  · obtain ⟨hwf₂, -, -, -, -, -, hlen₂⟩ := absorb_support_extract tr hwf₁ habT
    refine wpSuccess_bind_bad_le (ε₂ := δ + (δ + (cT + (cC + cQ)))) challenge _ s₂
      (wpSuccess_challenge_freshHitsKnown_le (L := L) s₂ (by omega) hcl₂) fun α s₃ hchα hcl₃ ↦ ?_
    obtain ⟨hwf₃, -, -, -, -, -, -, hlen₃⟩ := challenge_support_extract hwf₂ hchα
    refine wpSuccess_bind_bad_le (ε₂ := δ + (cT + (cC + cQ))) (absorb α) _ s₃
      (wpSuccess_absorb_freshHitsKnown_le α (L := L) s₃ (by omega) hcl₃) fun _ s₄ habα hcl₄ ↦ ?_
    obtain ⟨hwf₄, -, -, -, -, -, hlen₄⟩ := absorb_support_extract α hwf₃ habα
    refine wpSuccess_bind_zero_left read _ s₄ (wpSuccess_read_zero s₄ hcl₄) fun cr s₅ hr2 hcl₅ ↦ ?_
    have h5 := read_support hr2
    have hwf₅ : OracleLogWellFormed s₅.oracleLog := h5.2.2.2 ▸ hwf₄
    have hlen₅ : s₅.oracleLog.length = s₄.oracleLog.length := congrArg List.length h5.2.2.2
    refine wpSuccess_bind_bad_le (ε₂ := cT + (cC + cQ)) (absorb cr) _ s₅
      (wpSuccess_absorb_freshHitsKnown_le cr (L := L) s₅ (by omega) hcl₅) fun _ s₆ habC hcl₆ ↦ ?_
    obtain ⟨hwf₆, -, -, -, -, -, hlen₆⟩ := absorb_support_extract cr hwf₅ habC
    refine wpSuccess_bind_bad_le (ε₂ := cC + cQ) (friCommitVerifier tr dom.logTraceLen) _ s₆
      (wpSuccess_friCommitVerifier_freshHitsKnown_le tr dom.logTraceLen L s₆ hwf₆
        (by omega) hcl₆) fun tPair s₇ hfriT hcl₇ ↦ ?_
    obtain ⟨hwf₇, -, -, -, hlen₇, -⟩ :=
      friCommitVerifier_support tr dom.logTraceLen s₆ s₇ tPair.1 tPair.2 hwf₆ hfriT
    refine wpSuccess_bind_bad_le (ε₂ := cQ) (friCommitVerifier cr spec.compDegLog) _ s₇
      (wpSuccess_friCommitVerifier_freshHitsKnown_le cr spec.compDegLog L s₇ hwf₇
        (by omega) hcl₇) fun cPair s₈ hfriC hcl₈ ↦ ?_
    obtain ⟨hwf₈, -, -, -, hlen₈, -⟩ :=
      friCommitVerifier_support cr spec.compDegLog s₇ s₈ cPair.1 cPair.2 hwf₇ hfriC
    refine wpSuccess_bind_zero_left getQueryBatch _ s₈
      (wpSuccess_getQueryBatch_freshHitsKnown_zero s₈ hcl₈) fun rawQs s₉ hqb hcl₉ ↦ ?_
    obtain ⟨hwf₉, -, -, -, -, hlen₉⟩ := getQueryBatch_support_extract hwf₈ hqb
    exact wpSuccess_verifierQueryLoop_freshHitsKnown_le dom spec sampler tr cr α
      tPair.1 tPair.2 cPair.1 cPair.2 rawQs L numQueries le_rfl s₉ hwf₉ (by omega) hcl₉
  · change δ + (δ + (δ + (δ + (cT + (cC + cQ))))) ≤ (vQ : ℝ≥0∞) * δ
    dsimp only [cT, cC, cQ]
    rw [hvQ_def]; push_cast; ring_nf; exact le_rfl

end FreshnessWP

/-! ### Verifier-stage challenge-specific and query-batch WP bounds -/

section ChallengeAndQueryWP

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {numQueries : ℕ}

private theorem wpSuccess_hashOracle_prefixTarget_zero_of_false
    {Pred : OracleLog F numQueries → HashKey F → F → Prop}
    {k : HashKey F} (hfalse : ∀ l v, ¬ Pred l k v)
    (s : ChannelState F numQueries) (hcl : ¬ PrefixTargetHitField Pred s.oracleLog) :
    wpSuccess (hashOracle k) (fun _ s' ↦ PrefixTargetHitField Pred s'.oracleLog) s = 0 :=
  wpEvent_eq_zero_of_support fun o ho hbad ↦ by
    cases o with
    | none => exact hbad
    | some p =>
        rcases p with ⟨v', s'⟩
        rw [mem_support_hashOracle_iff] at ho
        rcases ho with ⟨_, _, heq⟩ | ⟨_, v, heq⟩
        · simp only [Option.some.injEq, Prod.mk.injEq] at heq
          exact hcl (heq.2 ▸ hbad)
        · simp only [Option.some.injEq, Prod.mk.injEq] at heq
          rw [heq.2] at hbad
          rcases (prefixTargetHitField_cons_field_iff Pred k v s.oracleLog).mp hbad with hp | hp
          · exact hfalse s.oracleLog v hp
          · exact hcl hp

private theorem wpSuccess_absorb_challenge_pred_zero
    {Pred : OracleLog F numQueries → HashKey F → F → Prop} {targetCtr : ℕ}
    (hchOnly : ∀ l k v, Pred l k v → ∃ st, k = .challenge targetCtr st)
    (msg : F) (s : ChannelState F numQueries) (hcl : ¬ PrefixTargetHitField Pred s.oracleLog) :
    wpSuccess (absorb msg) (fun _ s' ↦ PrefixTargetHitField Pred s'.oracleLog) s = 0 :=
  le_antisymm
    (wpSuccess_absorb_le msg s hcl
      (le_of_eq (wpSuccess_hashOracle_prefixTarget_zero_of_false
        (fun l v hp ↦ by rcases hchOnly l _ v hp with ⟨_, h⟩; cases h) s hcl)))
    zero_le

private theorem wpSuccess_challenge_pred_le
    {Pred : OracleLog F numQueries → HashKey F → F → Prop} [∀ l k, DecidablePred (Pred l k)]
    {targetCtr B : ℕ}
    (hchOnly : ∀ l k v, Pred l k v → ∃ st, k = .challenge targetCtr st)
    (hB : ∀ l k, (Finset.univ.filter (Pred l k)).card ≤ B)
    (s : ChannelState F numQueries) (hcl : ¬ PrefixTargetHitField Pred s.oracleLog) :
    wpSuccess challenge (fun _ s' ↦ PrefixTargetHitField Pred s'.oracleLog) s ≤
      if s.challengeCounter = targetCtr then (B : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) else 0 := by
  refine wpSuccess_challenge_le s hcl ?_
  split_ifs with heq
  · exact wpSuccess_hashOracle_prefixTarget_le Pred hB _ s hcl
  · exact le_of_eq (wpSuccess_hashOracle_prefixTarget_zero_of_false
      (fun l v hp ↦ by rcases hchOnly l _ v hp with ⟨_, h⟩; exact heq (HashKey.challenge.inj h).1)
      s hcl)

private theorem wpSuccess_friCommitLoopVerifier_challenge_pred_le
    {Pred : OracleLog F numQueries → HashKey F → F → Prop} [∀ l k, DecidablePred (Pred l k)]
    {targetCtr B : ℕ}
    (hchOnly : ∀ l k v, Pred l k v → ∃ st, k = .challenge targetCtr st)
    (hB : ∀ l k, (Finset.univ.filter (Pred l k)).card ≤ B) (root0 : F) :
    ∀ (k : ℕ) (s : ChannelState F numQueries),
      OracleLogWellFormed s.oracleLog → ¬ PrefixTargetHitField Pred s.oracleLog →
      wpSuccess (friCommitLoopVerifier root0 k)
        (fun _ s' ↦ PrefixTargetHitField Pred s'.oracleLog) s ≤
        if s.challengeCounter ≤ targetCtr ∧ targetCtr < s.challengeCounter + k then
          (B : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)
        else 0
  | 0, s, _, hcl => by
      have hcond : ¬ (s.challengeCounter ≤ targetCtr ∧ targetCtr < s.challengeCounter + 0) := by
        omega
      simp only [hcond, ↓reduceIte, friCommitLoopVerifier_zero]
      exact le_of_eq (wpSuccess_ret_zero _ s hcl)
  | k + 1, s, hwf, hcl => by
      let δk : ℝ≥0∞ :=
        if s.challengeCounter + k = targetCtr then (B : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) else 0
      rw [friCommitLoopVerifier_succ]
      refine (wpSuccess_bind_bad_le (ε₂ := δk) (friCommitLoopVerifier root0 k) _ s
        (wpSuccess_friCommitLoopVerifier_challenge_pred_le hchOnly hB root0 k s hwf hcl)
        fun prev s₁ hprev hcl₁ ↦ ?_).trans ?_
      · obtain ⟨-, -, -, hcc₁, -, -⟩ :=
          friCommitLoopVerifier_support root0 k s s₁ prev hwf hprev
        refine wpSuccess_bind_zero_right challenge _ s₁
          (by simpa only [hcc₁] using wpSuccess_challenge_pred_le hchOnly hB s₁ hcl₁)
          fun β s₂ _ hcl₂ ↦ ?_
        refine wpSuccess_bind_zero_eq (absorb β) _ s₂
          (wpSuccess_absorb_challenge_pred_zero hchOnly β s₂ hcl₂) fun _ s₃ _ hcl₃ ↦ ?_
        refine wpSuccess_bind_zero_eq read _ s₃ (wpSuccess_read_zero s₃ hcl₃)
          fun nr s₄ _ hcl₄ ↦ ?_
        exact wpSuccess_bind_zero_eq (absorb nr) _ s₄
          (wpSuccess_absorb_challenge_pred_zero hchOnly nr s₄ hcl₄)
          fun _ s₅ _ hcl₅ ↦ wpSuccess_ret_zero _ s₅ hcl₅
      · dsimp only [δk]
        split_ifs <;> first | omega | simp

private theorem wpSuccess_friCommitVerifier_challenge_pred_le
    {Pred : OracleLog F numQueries → HashKey F → F → Prop} [∀ l k, DecidablePred (Pred l k)]
    {targetCtr B : ℕ}
    (hchOnly : ∀ l k v, Pred l k v → ∃ st, k = .challenge targetCtr st)
    (hB : ∀ l k, (Finset.univ.filter (Pred l k)).card ≤ B) (root0 : F) (r : ℕ)
    (s : ChannelState F numQueries) (hwf : OracleLogWellFormed s.oracleLog)
    (hcl : ¬ PrefixTargetHitField Pred s.oracleLog) :
    wpSuccess (friCommitVerifier root0 r)
      (fun _ s' ↦ PrefixTargetHitField Pred s'.oracleLog) s ≤
      if s.challengeCounter ≤ targetCtr ∧ targetCtr < s.challengeCounter + r then
        (B : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)
      else 0 := by
  rw [friCommitVerifier_eq]
  refine wpSuccess_bind_zero_right (friCommitLoopVerifier root0 r) _ s
    (wpSuccess_friCommitLoopVerifier_challenge_pred_le hchOnly hB root0 r s hwf hcl)
    fun _ s₁ _ hcl₁ ↦ ?_
  refine wpSuccess_bind_zero_eq read _ s₁ (wpSuccess_read_zero s₁ hcl₁) fun fv s₂ _ hcl₂ ↦ ?_
  exact wpSuccess_bind_zero_eq (absorb fv) _ s₂
    (wpSuccess_absorb_challenge_pred_zero hchOnly fv s₂ hcl₂)
    fun _ s₃ _ hcl₃ ↦ wpSuccess_ret_zero _ s₃ hcl₃

/-- **Verifier-stage challenge-specific `PrefixTargetHitField` WP bound**: any field-oracle bad
event restricted to a single Fiat–Shamir challenge tag `targetCtr` occurs during `verifyMonad`
with probability at most `B / |F|` (factor `1`). -/
theorem wpSuccess_verifyMonad_challenge_pred_le (dom : StarkDomain F) {numSteps : ℕ}
    (spec : StarkSpec F dom numSteps) (sampler : QuerySampler F)
    {Pred : OracleLog F numQueries → HashKey F → F → Prop} [∀ l k, DecidablePred (Pred l k)]
    {targetCtr B : ℕ}
    (hchOnly : ∀ l k v, Pred l k v → ∃ st, k = .challenge targetCtr st)
    (hB : ∀ l k, (Finset.univ.filter (Pred l k)).card ≤ B)
    (s0 : ChannelState F numQueries) (hwf0 : OracleLogWellFormed s0.oracleLog)
    (hcc0 : s0.challengeCounter = 0) (hcl0 : ¬ PrefixTargetHitField Pred s0.oracleLog) :
    wpSuccess (verifyMonad dom spec sampler numQueries)
      (fun _ s' ↦ PrefixTargetHitField Pred s'.oracleLog) s0 ≤
      (B : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by
  have hOpenZero : ∀ root d idx (u : ChannelState F numQueries),
      ¬ PrefixTargetHitField Pred u.oracleLog →
      wpSuccess (readAndCheckOpening root d idx)
        (fun _ s' ↦ PrefixTargetHitField Pred s'.oracleLog) u = 0 :=
    fun root d idx u hu ↦ wpSuccess_readAndCheckOpening_zero_of_merkle_hash_zero
      (fun x v hv ↦ wpSuccess_hashOracle_prefixTarget_zero_of_false
        (fun l w hp ↦ by rcases hchOnly l _ w hp with ⟨_, h⟩; cases h) v hv)
      (fun x y v hv ↦ wpSuccess_hashOracle_prefixTarget_zero_of_false
        (fun l w hp ↦ by rcases hchOnly l _ w hp with ⟨_, h⟩; cases h) v hv)
      root d idx u hu
  let cT : ℝ≥0∞ :=
    if 1 ≤ targetCtr ∧ targetCtr < 1 + dom.logTraceLen then
      (B : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)
    else 0
  let cC : ℝ≥0∞ :=
    if 1 + dom.logTraceLen ≤ targetCtr ∧ targetCtr < 1 + dom.logTraceLen + spec.compDegLog then
      (B : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)
    else 0
  rw [verifyMonad_eq]
  refine wpSuccess_bind_zero_left read _ s0 (wpSuccess_read_zero s0 hcl0) fun tr s₁ hr1 hcl₁ ↦ ?_
  have h1 := read_support hr1
  have hwf₁ : OracleLogWellFormed s₁.oracleLog := h1.2.2.2 ▸ hwf0
  have hcc₁ : s₁.challengeCounter = 0 := h1.2.2.1.trans hcc0
  refine wpSuccess_bind_zero_left (absorb tr) _ s₁
    (wpSuccess_absorb_challenge_pred_zero hchOnly tr s₁ hcl₁) fun _ s₂ habT hcl₂ ↦ ?_
  obtain ⟨hwf₂, -, -, -, -, hcc₂, -⟩ := absorb_support_extract tr hwf₁ habT
  have hcc₂0 : s₂.challengeCounter = 0 := hcc₂.trans hcc₁
  refine (wpSuccess_bind_bad_le (ε₂ := cT + cC) challenge _ s₂
    (by simpa only [hcc₂0] using wpSuccess_challenge_pred_le hchOnly hB s₂ hcl₂)
    fun α s₃ hchα hcl₃ ↦ ?_).trans ?_
  · obtain ⟨hwf₃, -, -, -, -, -, hcc₃, -⟩ := challenge_support_extract hwf₂ hchα
    have hcc₃1 : s₃.challengeCounter = 1 := by omega
    refine wpSuccess_bind_zero_left (absorb α) _ s₃
      (wpSuccess_absorb_challenge_pred_zero hchOnly α s₃ hcl₃) fun _ s₄ habα hcl₄ ↦ ?_
    obtain ⟨hwf₄, -, -, -, -, hcc₄, -⟩ := absorb_support_extract α hwf₃ habα
    refine wpSuccess_bind_zero_left read _ s₄ (wpSuccess_read_zero s₄ hcl₄) fun cr s₅ hr2 hcl₅ ↦ ?_
    have h5 := read_support hr2
    have hwf₅ : OracleLogWellFormed s₅.oracleLog := h5.2.2.2 ▸ hwf₄
    refine wpSuccess_bind_zero_left (absorb cr) _ s₅
      (wpSuccess_absorb_challenge_pred_zero hchOnly cr s₅ hcl₅) fun _ s₆ habC hcl₆ ↦ ?_
    obtain ⟨hwf₆, -, -, -, -, hcc₆, -⟩ := absorb_support_extract cr hwf₅ habC
    have hcc₆1 : s₆.challengeCounter = 1 := by rw [hcc₆, h5.2.2.1, hcc₄, hcc₃1]
    refine wpSuccess_bind_bad_le (ε₂ := cC) (friCommitVerifier tr dom.logTraceLen) _ s₆
      (by simpa only [hcc₆1] using
        wpSuccess_friCommitVerifier_challenge_pred_le hchOnly hB tr dom.logTraceLen s₆ hwf₆ hcl₆)
      fun tPair s₇ hfriT hcl₇ ↦ ?_
    obtain ⟨hwf₇, -, -, hcc₇, -, -⟩ :=
      friCommitVerifier_support tr dom.logTraceLen s₆ s₇ tPair.1 tPair.2 hwf₆ hfriT
    have hcc₇eq : s₇.challengeCounter = 1 + dom.logTraceLen := by rw [hcc₇, hcc₆1]
    refine wpSuccess_bind_zero_right (friCommitVerifier cr spec.compDegLog) _ s₇
      (by simpa only [hcc₇eq] using
        wpSuccess_friCommitVerifier_challenge_pred_le hchOnly hB cr spec.compDegLog s₇ hwf₇ hcl₇)
      fun cPair s₈ _ hcl₈ ↦ ?_
    refine wpSuccess_bind_zero_eq getQueryBatch _ s₈
      (wpEvent_eq_zero_of_support fun o ho hbad ↦ by
        cases o with
        | none => exact hbad
        | some p =>
            rcases p with ⟨vs', s'⟩
            rw [getQueryBatch_eq_bind, ProbStateM.mem_support_bind_some_iff] at ho
            rcases ho with ⟨st, s₁', hget, hq⟩
            simp only [ProbStateM.mem_support_get_iff, Option.some.injEq, Prod.mk.injEq] at hget
            rcases hget with ⟨rfl, rfl⟩
            rw [mem_support_queryBatchOracle_iff] at hq
            rcases hq with ⟨_, _, heq⟩ | ⟨_, _, heq⟩
            · simp only [Option.some.injEq, Prod.mk.injEq] at heq
              exact hcl₈ (heq.2 ▸ hbad)
            · simp only [Option.some.injEq, Prod.mk.injEq] at heq
              rw [heq.2] at hbad
              exact hcl₈ ((prefixTargetHitField_cons_batch_iff Pred _ _ _).mp hbad))
      fun rawQs s₉ _ hcl₉ ↦
        wpSuccess_verifierQueryLoop_zero_of_open_zero hOpenZero dom spec sampler tr cr α
          tPair.1 tPair.2 cPair.1 cPair.2 rawQs numQueries le_rfl s₉ hcl₉
  · dsimp only [cT, cC]
    split_ifs <;> first | omega | simp

/-- **Verifier-stage query-batch `PrefixTargetHitQuery` WP bound**: because `verifyMonad` makes
exactly one `getQueryBatch` call, any prefix-local query-batch bad event with per-call probability
`≤ ε` occurs during `verifyMonad` with probability at most `ε` (factor `1`). -/
theorem wpSuccess_verifyMonad_prefixTargetQuery_le (dom : StarkDomain F) {numSteps : ℕ}
    (spec : StarkSpec F dom numSteps) (sampler : QuerySampler F)
    {QPred : OracleLog F numQueries → F → (Fin numQueries → F) → Prop} {ε : ℝ≥0∞}
    (hε : ∀ l st, (PMF.uniformOfFintype (Fin numQueries → F)).toOuterMeasure
      {vs | QPred l st vs} ≤ ε)
    (s0 : ChannelState F numQueries) (hcl0 : ¬ PrefixTargetHitQuery QPred s0.oracleLog) :
    wpSuccess (verifyMonad dom spec sampler numQueries)
      (fun _ s' ↦ PrefixTargetHitQuery QPred s'.oracleLog) s0 ≤ ε := by
  have hAbs : ∀ msg (u : ChannelState F numQueries), ¬ PrefixTargetHitQuery QPred u.oracleLog →
      wpSuccess (absorb msg) (fun _ s' ↦ PrefixTargetHitQuery QPred s'.oracleLog) u = 0 :=
    fun msg u hu ↦ le_antisymm
      (wpSuccess_absorb_le msg u hu (le_of_eq (wpSuccess_hashOracle_prefixTargetQuery_zero _ u hu)))
      zero_le
  have hCh : ∀ (u : ChannelState F numQueries), ¬ PrefixTargetHitQuery QPred u.oracleLog →
      wpSuccess challenge (fun _ s' ↦ PrefixTargetHitQuery QPred s'.oracleLog) u = 0 :=
    fun u hu ↦ le_antisymm
      (wpSuccess_challenge_le u hu (le_of_eq (wpSuccess_hashOracle_prefixTargetQuery_zero _ u hu)))
      zero_le
  have hOpen : ∀ root d idx (u : ChannelState F numQueries),
      ¬ PrefixTargetHitQuery QPred u.oracleLog →
      wpSuccess (readAndCheckOpening root d idx)
        (fun _ s' ↦ PrefixTargetHitQuery QPred s'.oracleLog) u = 0 :=
    fun root d idx u hu ↦ wpSuccess_readAndCheckOpening_zero_of_merkle_hash_zero
      (fun x v hv ↦ wpSuccess_hashOracle_prefixTargetQuery_zero (.leaf x) v hv)
      (fun x y v hv ↦ wpSuccess_hashOracle_prefixTargetQuery_zero (.node x y) v hv)
      root d idx u hu
  have hfriC : ∀ (root0 : F) (r : ℕ) (u : ChannelState F numQueries),
      ¬ PrefixTargetHitQuery QPred u.oracleLog →
      wpSuccess (friCommitVerifier root0 r)
        (fun _ s' ↦ PrefixTargetHitQuery QPred s'.oracleLog) u = 0 := by
    intro root0 r u hu
    have hloop : ∀ (k : ℕ) (v : ChannelState F numQueries),
        ¬ PrefixTargetHitQuery QPred v.oracleLog →
        wpSuccess (friCommitLoopVerifier root0 k)
          (fun _ s' ↦ PrefixTargetHitQuery QPred s'.oracleLog) v = 0 := by
      intro k
      induction k with
      | zero => intro v hv; simpa [friCommitLoopVerifier_zero] using wpSuccess_ret_zero _ v hv
      | succ k ih =>
          intro v hv
          rw [friCommitLoopVerifier_succ]
          refine wpSuccess_bind_zero_eq (friCommitLoopVerifier root0 k) _ v (ih v hv)
            fun _ v₁ _ hv₁ ↦ ?_
          refine wpSuccess_bind_zero_eq challenge _ v₁ (hCh v₁ hv₁) fun β v₂ _ hv₂ ↦ ?_
          refine wpSuccess_bind_zero_eq (absorb β) _ v₂ (hAbs β v₂ hv₂) fun _ v₃ _ hv₃ ↦ ?_
          refine wpSuccess_bind_zero_eq read _ v₃ (wpSuccess_read_zero v₃ hv₃) fun nr v₄ _ hv₄ ↦ ?_
          exact wpSuccess_bind_zero_eq (absorb nr) _ v₄ (hAbs nr v₄ hv₄)
            fun _ v₅ _ hv₅ ↦ wpSuccess_ret_zero _ v₅ hv₅
    rw [friCommitVerifier_eq]
    refine wpSuccess_bind_zero_eq (friCommitLoopVerifier root0 r) _ u (hloop r u hu)
      fun _ u₁ _ hu₁ ↦ ?_
    refine wpSuccess_bind_zero_eq read _ u₁ (wpSuccess_read_zero u₁ hu₁) fun fv u₂ _ hu₂ ↦ ?_
    exact wpSuccess_bind_zero_eq (absorb fv) _ u₂ (hAbs fv u₂ hu₂)
      fun _ u₃ _ hu₃ ↦ wpSuccess_ret_zero _ u₃ hu₃
  rw [verifyMonad_eq]
  refine wpSuccess_bind_zero_left read _ s0 (wpSuccess_read_zero s0 hcl0) fun tr s₁ _ hcl₁ ↦ ?_
  refine wpSuccess_bind_zero_left (absorb tr) _ s₁ (hAbs tr s₁ hcl₁) fun _ s₂ _ hcl₂ ↦ ?_
  refine wpSuccess_bind_zero_left challenge _ s₂ (hCh s₂ hcl₂) fun α s₃ _ hcl₃ ↦ ?_
  refine wpSuccess_bind_zero_left (absorb α) _ s₃ (hAbs α s₃ hcl₃) fun _ s₄ _ hcl₄ ↦ ?_
  refine wpSuccess_bind_zero_left read _ s₄ (wpSuccess_read_zero s₄ hcl₄) fun cr s₅ _ hcl₅ ↦ ?_
  refine wpSuccess_bind_zero_left (absorb cr) _ s₅ (hAbs cr s₅ hcl₅) fun _ s₆ _ hcl₆ ↦ ?_
  refine wpSuccess_bind_zero_left (friCommitVerifier tr dom.logTraceLen) _ s₆
    (hfriC tr dom.logTraceLen s₆ hcl₆) fun tPair s₇ _ hcl₇ ↦ ?_
  refine wpSuccess_bind_zero_left (friCommitVerifier cr spec.compDegLog) _ s₇
    (hfriC cr spec.compDegLog s₇ hcl₇) fun cPair s₈ _ hcl₈ ↦ ?_
  have hqb : wpSuccess getQueryBatch (fun _ s' ↦ PrefixTargetHitQuery QPred s'.oracleLog) s₈ ≤ ε :=
    wpSuccess_getQueryBatch_le s₈ hcl₈
      (wpSuccess_queryBatchOracle_prefixTarget_le QPred hε s₈.fsState s₈ hcl₈)
  exact wpSuccess_bind_zero_right getQueryBatch _ s₈ hqb fun rawQs s₉ _ hcl₉ ↦
    wpSuccess_verifierQueryLoop_zero_of_open_zero hOpen dom spec sampler tr cr α
      tPair.1 tPair.2 cPair.1 cPair.2 rawQs numQueries le_rfl s₉ hcl₉

end ChallengeAndQueryWP

end Papers.arxiv_2608_01965
