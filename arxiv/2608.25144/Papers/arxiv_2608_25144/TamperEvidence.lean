module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmytro Diikun, "CA-less Mutual Co-Signing
   of Documents over a Unidirectional Visual Channel with Transported Hardware Attestation",
   arXiv:2608.25144, https://arxiv.org/abs/2608.25144. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_25144.Protocol
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind

/-!
# Post-Signing Tamper Evidence (Definition 4, Theorem 3, and Remark 5)

This module formalizes Section 6.4 (Definition 4 `def:tamper`, Theorem 3 `thm:tamper`, and
Remark 5 `rem:cover`) of Dmytro Diikun, *"CA-less Mutual Co-Signing of Documents over a
Unidirectional Visual Channel with Transported Hardware Attestation"* (`arXiv:2608.25144`).

## Main definitions

* `Papers.arxiv_2608_25144.TamperQuery`, `TamperOutput`, `TamperAdversary`, `tamperSigner`,
  `tamperExperiment`, `advTamper`: the content tamper-resistance game and advantage
  `Adv^{tamper}_A` (Definition 4).
* `Papers.arxiv_2608_25144.tamperExperimentWithId`, `advTamperWithId`: strengthened variant
  detecting tampering with either `id` or `vec C`.
* `Papers.arxiv_2608_25144.tamperToEufCma`, `tamperToCR`: black-box reductions `B₁(A)` (to
  EUF-CMA of `Sig`) and `B₂(A)` (to collision resistance of `H`).
* `Papers.arxiv_2608_25144.compositeBindingExperiment`: collision-resistance experiment for the
  39-field composite `finalHash` record (Section 5.6, Appendix B, Remark 5).

## Main results

* `Papers.arxiv_2608_25144.isQueryBounded_tamperToEufCma`: `B₁(A)` preserves query bounds.
* `Papers.arxiv_2608_25144.theorem3_tamper_evidence_withId`,
  `Papers.arxiv_2608_25144.theorem3_tamper_evidence`: Theorem 3 (`thm:tamper`),
  `Adv^{tamper}_A ≤ Adv^{euf-cma}_{B₁(A), Sig} + Adv^{cr}_{B₂(A), H}`.
* `Papers.arxiv_2608_25144.theorem3_tamper_evidence_escaped`,
  `Papers.arxiv_2608_25144.theorem3_tamper_evidence_tlv`: instantiations with Lemma 1's
  control-byte-escaped encoding and unconditional TLV encoding.
* `Papers.arxiv_2608_25144.theorem3_tamper_evidence_cslib`,
  `Papers.arxiv_2608_25144.theorem3_tamper_evidence_negligible`: bridge to
  `Cslib.Crypto.collisionExperiment` and asymptotic negligible-advantage consequence.
* `Papers.arxiv_2608_25144.remark5_composite_finalHash_binding`: tamper evidence of the
  39-field / 31-field composite `finalHash` record (Remark 5 and Appendix B).
-/

public section

namespace Papers.arxiv_2608_25144

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### Definition 4 (Content tamper resistance, `def:tamper`) -/

/-- A signing query `(id, vec C)` submitted to `O_A` in Definition 4 (`def:tamper`). -/
@[ext]
structure TamperQuery (α : Type) where
  /-- Document identifier `id` (colon-free). -/
  id : ColonFreeBytes
  /-- A-content field vector `vec C`. -/
  content : α
  deriving DecidableEq

/-- Output `(id*, vec C*, σ_A*)` of a content-tampering adversary (Definition 4). -/
@[ext]
structure TamperOutput (α Sig : Type) where
  /-- Claimed document identifier `id*`. -/
  id : ColonFreeBytes
  /-- Claimed A-content field vector `vec C*`. -/
  content : α
  /-- Claimed initiator signature `σ_A*`. -/
  sigA : Sig
  deriving DecidableEq

/-- The signed message `m_A = "A:" || id || ":" || hex(h_1(vec C))` for a query. -/
@[expose] def TamperQuery.msgA {d : ℕ} {α : Type}
    (H : List Byte → FixedBytes d) (ver : List Byte) (enc : α → List Byte)
    (q : TamperQuery α) : List Byte :=
  Papers.arxiv_2608_25144.msgA q.id (anchor1 H ver enc q.content)

/-- An adversary against content tamper resistance (Definition 4): receives `pk_A`, queries `O_A`
on content vectors `(id, vec C)`, and outputs `(id*, vec C*, σ_A*)`. -/
abbrev TamperAdversary (α PK Sig : Type) :=
  PK → ProbOracleComp (fun _ : TamperQuery α => Sig) (TamperOutput α Sig)

/-- Initiator signing oracle policy `O_A` (Definition 4): signs `m_A(id, h_1(vec C))` for every
admissible content vector `vec C` and logs the query; refuses inadmissible inputs. -/
def tamperSigner {d : ℕ} {α PK SK Sig : Type}
    (H : List Byte → FixedBytes d) (ver : List Byte)
    (enc : α → List Byte) (adm : α → Bool)
    (S : Signature.Scheme PK SK (List Byte) Sig) :
    Signer SK (TamperQuery α) Sig :=
  fun skA _ q =>
    if adm q.content then
      some (S.sign skA (q.msgA H ver enc))
    else
      none

/-- Content tamper-resistance experiment of Definition 4 (`def:tamper`):
draw `(pk_A, sk_A) ← KGen`, run `A(pk_A)` against `O_A`, and accept iff `vec C*` is admissible,
`Vrfy(pk_A, m_A*, σ_A*) = 1`, and `vec C* ∉ Q_A`. -/
def tamperExperiment {d : ℕ} {α PK SK Sig : Type}
    [Inhabited Sig] [DecidableEq α]
    (H : List Byte → FixedBytes d) (ver : List Byte)
    (enc : α → List Byte) (adm : α → Bool)
    (S : Signature.Scheme PK SK (List Byte) Sig)
    (A : TamperAdversary α PK Sig) : Experiment := do
  let (pkA, skA) ← S.keyGen
  let (out, log) ← (A pkA).runLogWith (tamperSigner H ver enc adm S skA)
  let mAStar := msgA out.id (anchor1 H ver enc out.content)
  let QA := log.map fun p => p.1.content
  return adm out.content && S.verify pkA mAStar out.sigA && decide (out.content ∉ QA)

/-- Strengthened tamper-resistance experiment recording full `(id, vec C)` pairs in `Q_A`, so
tampering with either `id` or `vec C` counts as a win. -/
def tamperExperimentWithId {d : ℕ} {α PK SK Sig : Type}
    [Inhabited Sig] [DecidableEq α]
    (H : List Byte → FixedBytes d) (ver : List Byte)
    (enc : α → List Byte) (adm : α → Bool)
    (S : Signature.Scheme PK SK (List Byte) Sig)
    (A : TamperAdversary α PK Sig) : Experiment := do
  let (pkA, skA) ← S.keyGen
  let (out, log) ← (A pkA).runLogWith (tamperSigner H ver enc adm S skA)
  let mAStar := msgA out.id (anchor1 H ver enc out.content)
  let QA := log.map Prod.fst
  return adm out.content && S.verify pkA mAStar out.sigA &&
    decide (TamperQuery.mk out.id out.content ∉ QA)

/-- Concrete content-tamper advantage `Adv^{tamper}_A` (Definition 4). -/
noncomputable abbrev advTamper {d : ℕ} {α PK SK Sig : Type}
    [Inhabited Sig] [DecidableEq α]
    (H : List Byte → FixedBytes d) (ver : List Byte)
    (enc : α → List Byte) (adm : α → Bool)
    (S : Signature.Scheme PK SK (List Byte) Sig)
    (A : TamperAdversary α PK Sig) : ℝ≥0 :=
  (tamperExperiment H ver enc adm S A).succProbability

/-- Strengthened concrete advantage detecting tampering with either `id` or `vec C`. -/
noncomputable abbrev advTamperWithId {d : ℕ} {α PK SK Sig : Type}
    [Inhabited Sig] [DecidableEq α]
    (H : List Byte → FixedBytes d) (ver : List Byte)
    (enc : α → List Byte) (adm : α → Bool)
    (S : Signature.Scheme PK SK (List Byte) Sig)
    (A : TamperAdversary α PK Sig) : ℝ≥0 :=
  (tamperExperimentWithId H ver enc adm S A).succProbability

/-- Any win under literal Definition 4 (`vec C* ∉ Q_A`) is a win under `tamperExperimentWithId`. -/
theorem advTamper_le_advTamperWithId {d : ℕ} {α PK SK Sig : Type}
    [Inhabited Sig] [DecidableEq α]
    (H : List Byte → FixedBytes d) (ver : List Byte)
    (enc : α → List Byte) (adm : α → Bool)
    (S : Signature.Scheme PK SK (List Byte) Sig)
    (A : TamperAdversary α PK Sig) :
    advTamper H ver enc adm S A ≤ advTamperWithId H ver enc adm S A := by
  apply Game.succProbability_mono
  simp only [tamperExperiment, tamperExperimentWithId, ProbComp.eval_bind, ProbComp.eval_pure]
  refine PMF.bind_apply_mono_on_support _ _ fun ⟨pkA, skA⟩ _ =>
    PMF.bind_apply_mono_on_support _ _ fun ⟨out, log⟩ _ => ?_
  by_cases hwin : (adm out.content &&
      S.verify pkA (msgA out.id (anchor1 H ver enc out.content)) out.sigA &&
      decide (out.content ∉ log.map fun p => p.1.content)) = true
  · have hwin' := hwin
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwin'
    obtain ⟨⟨hadm, hv⟩, hnotC⟩ := hwin'
    have hnotQ : TamperQuery.mk out.id out.content ∉ log.map Prod.fst := by
      intro hmem
      obtain ⟨⟨q, σ⟩, hq, heq⟩ := List.mem_map.mp hmem
      exact hnotC (List.mem_map.mpr ⟨(q, σ), hq, congrArg TamperQuery.content heq⟩)
    rw [hwin]
    simp [hadm, hv, hnotQ]
  · have hfalse : (adm out.content &&
        S.verify pkA (msgA out.id (anchor1 H ver enc out.content)) out.sigA &&
        decide (out.content ∉ log.map fun p => p.1.content)) = false :=
      Bool.eq_false_iff.mpr hwin
    rw [hfalse]
    simp

/-! ### Reductions `B₁` (EUF-CMA) and `B₂` (collision resistance) and Theorem 3 (`thm:tamper`) -/

private def tamperHandler {d : ℕ} {α Sig : Type} [Inhabited Sig]
    (H : List Byte → FixedBytes d) (ver : List Byte)
    (enc : α → List Byte) (adm : α → Bool)
    (q : TamperQuery α) : ProbOracleComp (fun _ : List Byte => Sig) Sig :=
  if adm q.content then
    ProbOracleComp.query (q.msgA H ver enc)
  else
    pure default

/-- Black-box EUF-CMA reduction `B₁(A)` of Theorem 3 (`thm:tamper`): handles event `E₁` where
`m_A*` was never queried to the signing oracle. -/
def tamperToEufCma {d : ℕ} {α PK Sig : Type} [Inhabited Sig]
    (H : List Byte → FixedBytes d) (ver : List Byte)
    (enc : α → List Byte) (adm : α → Bool)
    (A : TamperAdversary α PK Sig) :
    Signature.Forger PK (List Byte) Sig :=
  fun pkA =>
    (fun out : TamperOutput α Sig =>
      (msgA out.id (anchor1 H ver enc out.content), out.sigA)) <$>
      OracleComp.interpret
        (OracleComp.sumHandler
          (fun k => ProbOracleComp.sample (ProbComp.unifFin k))
          (tamperHandler H ver enc adm))
        (A pkA)

/-- The reduction `B₁(A)` makes at most as many signing queries as `A`. -/
theorem isQueryBounded_tamperToEufCma {d : ℕ} {α PK Sig : Type} [Inhabited Sig]
    (H : List Byte → FixedBytes d) (ver : List Byte)
    (enc : α → List Byte) (adm : α → Bool)
    (A : TamperAdversary α PK Sig) (pkA : PK) {q : ℕ}
    (hq : (A pkA).IsQueryBounded q) :
    (tamperToEufCma H ver enc adm A pkA).IsQueryBounded q := by
  unfold tamperToEufCma
  rw [← bind_pure_comp]
  have h1 : (OracleComp.interpret
      (OracleComp.sumHandler
        (fun k => ProbOracleComp.sample (ProbComp.unifFin k))
        (tamperHandler H ver enc adm))
      (A pkA)).IsQueryBounded q := by
    refine hq.interpret fun req => ?_
    cases req with
    | inl k => exact ProbOracleComp.IsQueryBounded.sample (ProbComp.unifFin k)
    | inr r =>
      dsimp only [OracleComp.sumHandler, Sum.elim_inr, tamperHandler]
      split_ifs
      · exact ProbOracleComp.IsQueryBounded.query _
      · exact OracleComp.IsCostBounded.pure default 1
  simpa using h1.bind fun out =>
    OracleComp.IsCostBounded.pure
      (msgA out.id (anchor1 H ver enc out.content), out.sigA) 0

/-- Deterministic collision extractor for `B₂(A)` on Event `E₂`: searches the query log for a
distinct queried content vector `vec C ≠ vec C*` yielding the same signed message `m_A*`. -/
def tamperExtractCollision {d : ℕ} {α Sig : Type} [DecidableEq α]
    (H : List Byte → FixedBytes d) (ver : List Byte) (enc : α → List Byte)
    (out : TamperOutput α Sig) (log : List (TamperQuery α × Sig)) : List Byte × List Byte :=
  match log.find? fun p =>
      decide (p.1.content ≠ out.content) &&
        decide (p.1.msgA H ver enc = msgA out.id (anchor1 H ver enc out.content)) with
  | some (q, _) => (anchor1Preimage ver (enc q.content), anchor1Preimage ver (enc out.content))
  | none => ([], [])

/-- Black-box collision-finding reduction `B₂(A)` of Theorem 3 (`thm:tamper`): samples
`(pk_A, sk_A) ← KGen` itself, simulates `O_A` faithfully, and extracts an `H`-collision on
Event `E₂`. -/
def tamperToCR {d : ℕ} {α PK SK Sig : Type}
    [Inhabited Sig] [DecidableEq α]
    (H : List Byte → FixedBytes d) (ver : List Byte)
    (enc : α → List Byte) (adm : α → Bool)
    (S : Signature.Scheme PK SK (List Byte) Sig)
    (A : TamperAdversary α PK Sig) : ProbComp (List Byte × List Byte) := do
  let (pkA, skA) ← S.keyGen
  let (out, log) ← (A pkA).runLogWith (tamperSigner H ver enc adm S skA)
  return tamperExtractCollision H ver enc out log

/-- Exact simulation lemma for `B₁(A)`: running `A` against `tamperSigner` and mapping logged
queries to `q.msgA` matches running `tamperToEufCma` against `Signer.ofSign S.sign`. -/
private theorem eval_tamper_sim {d : ℕ} {α PK SK Sig : Type} [Inhabited Sig]
    (H : List Byte → FixedBytes d) (ver : List Byte)
    (enc : α → List Byte) (adm : α → Bool)
    (S : Signature.Scheme PK SK (List Byte) Sig)
    (skA : SK) (prog : ProbOracleComp (fun _ : TamperQuery α => Sig) (TamperOutput α Sig)) :
    (ProbComp.eval (prog.runLogWith (tamperSigner H ver enc adm S skA))).map
      (fun (out, log) => (out, log.map fun p => (p.1.msgA H ver enc, p.2))) =
    ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler
        (fun k => ProbOracleComp.sample (ProbComp.unifFin k))
        (tamperHandler H ver enc adm))
      prog).runLogWith (Signer.ofSign S.sign skA)) := by
  rw [ProbOracleComp.runLogWith, ProbOracleComp.runLogWith,
    ProbOracleComp.eval_runState, ProbOracleComp.eval_runState,
    ProbOracleComp.runWith_interpret_sumHandler]
  refine ProbOracleComp.runWith_map_state
    (fun q log => ProbComp.eval (ProbOracleComp.logOracle
      (tamperSigner H ver enc adm S skA) q log))
    (fun q log => ProbOracleComp.runWith
      (fun m l => ProbComp.eval (ProbOracleComp.logOracle (Signer.ofSign S.sign skA) m l))
      (tamperHandler H ver enc adm q) log)
    (fun log => log.map fun p => (p.1.msgA H ver enc, p.2))
    (fun q log => ?_) prog []
  unfold tamperHandler tamperSigner
  by_cases ha : adm q.content = true
  · simp [ha, ProbOracleComp.logOracle, ProbComp.eval_map, PMF.map_comp, Function.comp_def,
      List.map_append]
  · simp [ha, ProbOracleComp.logOracle, ProbComp.eval_pure]

/-- **Theorem 3 (Tamper evidence, strengthened with `id`, `thm:tamper`)**:
if `enc` is injective on the admissible domain `adm`, then for every adversary `A`,
`Adv^{tamperWithId}_A ≤ Adv^{euf-cma}_{B₁(A), Sig} + Adv^{cr}_{B₂(A), H}`. -/
theorem theorem3_tamper_evidence_withId {d : ℕ} {α PK SK Sig : Type}
    [Inhabited Sig] [DecidableEq α]
    (H : List Byte → FixedBytes d) (ver : List Byte)
    (enc : α → List Byte) (adm : α → Bool)
    (hInj : ∀ c₁ c₂, adm c₁ = true → adm c₂ = true → enc c₁ = enc c₂ → c₁ = c₂)
    (S : Signature.Scheme PK SK (List Byte) Sig)
    (A : TamperAdversary α PK Sig) :
    advTamperWithId H ver enc adm S A ≤
      (S.eufCmaExperiment (tamperToEufCma H ver enc adm A)).succProbability +
      (byteCollisionExperiment H (tamperToCR H ver enc adm S A)).succProbability := by
  let μ : PMF ((PK × SK) × (TamperOutput α Sig × List (TamperQuery α × Sig))) :=
    (ProbComp.eval S.keyGen).bind fun keys =>
      (ProbComp.eval ((A keys.1).runLogWith (tamperSigner H ver enc adm S keys.2))).map
        fun res => (keys, res)
  have htamper : ProbComp.eval (tamperExperimentWithId H ver enc adm S A) =
      μ.bind fun ⟨⟨pkA, _⟩, ⟨out, log⟩⟩ =>
        PMF.pure (adm out.content &&
          S.verify pkA (msgA out.id (anchor1 H ver enc out.content)) out.sigA &&
          decide (TamperQuery.mk out.id out.content ∉ log.map Prod.fst)) := by
    simp only [tamperExperimentWithId, μ, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
      PMF.bind_map, Function.comp_def]
  have heuf : ProbComp.eval (S.eufCmaExperiment (tamperToEufCma H ver enc adm A)) =
      μ.bind fun ⟨⟨pkA, _⟩, ⟨out, log⟩⟩ =>
        PMF.pure (S.verify pkA (msgA out.id (anchor1 H ver enc out.content)) out.sigA &&
          freshMessage (msgA out.id (anchor1 H ver enc out.content)) out.sigA
            (log.map fun p => (p.1.msgA H ver enc, p.2))) := by
    simp only [Signature.Scheme.eufCmaExperiment, forgeExperiment, tamperToEufCma,
      ProbComp.eval_bind, ProbComp.eval_pure, μ, PMF.bind_bind]
    congr 1 with ⟨pkA, skA⟩ : 1
    rw [ProbOracleComp.runLogWith_map, ProbComp.eval_map,
      ← eval_tamper_sim H ver enc adm S skA (A pkA), PMF.map_comp, PMF.bind_map, PMF.bind_map]
    rfl
  have hcr : ProbComp.eval (byteCollisionExperiment H (tamperToCR H ver enc adm S A)) =
      μ.bind fun ⟨_, ⟨out, log⟩⟩ =>
        PMF.pure (isByteCollision H
          (tamperExtractCollision H ver enc out log).1
          (tamperExtractCollision H ver enc out log).2) := by
    simp only [eval_byteCollisionExperiment, tamperToCR, μ, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.bind_bind, PMF.bind_map, PMF.pure_bind, Function.comp_def]
  rw [advTamperWithId, Experiment.succProbability, Experiment.succProbability,
    Experiment.succProbability, htamper, heuf, hcr]
  refine succProbability_bind_pure_le_add μ _ _ _ fun ⟨⟨pkA, skA⟩, ⟨out, log⟩⟩ hsupp hwin => ?_
  have hlogAdm : ∀ p ∈ log, adm p.1.content = true := by
    simp only [μ, PMF.mem_support_bind_iff, PMF.mem_support_map_iff, Prod.mk.injEq] at hsupp
    obtain ⟨keys, -, res, hres, hkeq, hreq⟩ := hsupp
    subst hkeq hreq
    exact ProbOracleComp.forall_mem_runLogWith (P := fun p => adm p.1.content = true)
      (O := tamperSigner H ver enc adm S skA)
      (fun _ q _ hprog _ _ => by
        unfold tamperSigner at hprog
        split_ifs at hprog with hadm
        exact hadm)
      (A pkA) hres
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hwin
  obtain ⟨⟨hadmOut, hvA⟩, hnotQ⟩ := hwin
  let mAStar := msgA out.id (anchor1 H ver enc out.content)
  -- Split exhaustively on Event E₁ (mA* not signed) vs Event E₂ (mA* equals some signed mA).
  by_cases hE1 : mAStar ∉ (log.map fun p => (p.1.msgA H ver enc, p.2)).map Prod.fst
  · left
    simp only [Bool.and_eq_true, freshMessage, decide_eq_true_eq]
    exact ⟨hvA, hE1⟩
  · right
    push Not at hE1
    simp only [List.map_map, Function.comp_def, List.mem_map] at hE1
    obtain ⟨⟨q, σ⟩, hqMem, hmsgEq⟩ := hE1
    have ⟨hidEq, hh1Eq⟩ := msgA_injective hmsgEq
    have hcontentNe : q.content ≠ out.content := by
      intro hceq
      apply hnotQ
      refine List.mem_map.mpr ⟨(q, σ), hqMem, ?_⟩
      exact TamperQuery.ext hidEq hceq
    have hex : ∃ p ∈ log,
        (decide (p.1.content ≠ out.content) &&
          decide (p.1.msgA H ver enc = msgA out.id (anchor1 H ver enc out.content))) = true :=
      ⟨(q, σ), hqMem, by simp [hcontentNe, hmsgEq, mAStar]⟩
    cases hfind : log.find? (fun p =>
        decide (p.1.content ≠ out.content) &&
          decide (p.1.msgA H ver enc = msgA out.id (anchor1 H ver enc out.content))) with
    | none =>
      obtain ⟨p, hp, hcond⟩ := hex
      exact absurd hcond (List.find?_eq_none.mp hfind p hp)
    | some p =>
      have hpMem : p ∈ log := List.mem_of_find?_eq_some hfind
      have hpred := List.find?_some hfind
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
      obtain ⟨hpNe, hpMsgEq⟩ := hpred
      have ⟨_, hpH1Eq⟩ := msgA_injective hpMsgEq
      have hpAdm : adm p.1.content = true := hlogAdm p hpMem
      have hpreNe : anchor1Preimage ver (enc p.1.content) ≠ anchor1Preimage ver (enc out.content) :=
        fun heq => hpNe (hInj p.1.content out.content hpAdm hadmOut (anchor1Preimage_inj heq))
      rw [isByteCollision_eq_true_iff]
      unfold tamperExtractCollision
      rw [hfind]
      exact ⟨hpreNe, hpH1Eq⟩

/-- **Theorem 3 (Tamper evidence, exact Definition 4, `thm:tamper`)**:
if `enc` is injective on the admissible domain `adm`, then for every adversary `A`,
`Adv^{tamper}_A ≤ Adv^{euf-cma}_{B₁(A), Sig} + Adv^{cr}_{B₂(A), H}`. -/
theorem theorem3_tamper_evidence {d : ℕ} {α PK SK Sig : Type}
    [Inhabited Sig] [DecidableEq α]
    (H : List Byte → FixedBytes d) (ver : List Byte)
    (enc : α → List Byte) (adm : α → Bool)
    (hInj : ∀ c₁ c₂, adm c₁ = true → adm c₂ = true → enc c₁ = enc c₂ → c₁ = c₂)
    (S : Signature.Scheme PK SK (List Byte) Sig)
    (A : TamperAdversary α PK Sig) :
    advTamper H ver enc adm S A ≤
      (S.eufCmaExperiment (tamperToEufCma H ver enc adm A)).succProbability +
      (byteCollisionExperiment H (tamperToCR H ver enc adm S A)).succProbability :=
  (advTamper_le_advTamperWithId H ver enc adm S A).trans
    (theorem3_tamper_evidence_withId H ver enc adm hInj S A)

/-- **Theorem 3 instantiated with Lemma 1 (`encodeEscaped`)** on any field schema `schema`. -/
theorem theorem3_tamper_evidence_escaped {d : ℕ} {PK SK Sig : Type}
    [Inhabited Sig]
    (H : List Byte → FixedBytes d) (ver : List Byte) (schema : FieldSchema)
    (S : Signature.Scheme PK SK (List Byte) Sig)
    (A : TamperAdversary (FieldVector schema) PK Sig) :
    advTamper H ver encodeEscaped admissibleBool S A ≤
      (S.eufCmaExperiment (tamperToEufCma H ver encodeEscaped admissibleBool A)).succProbability +
      (byteCollisionExperiment H
        (tamperToCR H ver encodeEscaped admissibleBool S A)).succProbability :=
  theorem3_tamper_evidence H ver encodeEscaped admissibleBool
    (fun _ _ h₁ h₂ heq => encodeEscaped_injective_on_admissible
      ((admissibleBool_eq_true_iff _).mp h₁) ((admissibleBool_eq_true_iff _).mp h₂) heq)
    S A

/-- **Theorem 3 instantiated with TLV encoding (Remark 2)**: unconditional tamper evidence with no
admissible-domain restriction. -/
theorem theorem3_tamper_evidence_tlv {d : ℕ} {PK SK Sig : Type}
    [Inhabited Sig]
    (H : List Byte → FixedBytes d) (ver : List Byte)
    (S : Signature.Scheme PK SK (List Byte) Sig)
    (A : TamperAdversary (List (List Byte)) PK Sig) :
    advTamper H ver encodeTLV (fun _ => true) S A ≤
      (S.eufCmaExperiment (tamperToEufCma H ver encodeTLV (fun _ => true) A)).succProbability +
      (byteCollisionExperiment H
        (tamperToCR H ver encodeTLV (fun _ => true) S A)).succProbability :=
  theorem3_tamper_evidence H ver encodeTLV (fun _ => true)
    (fun _ _ _ _ heq => encodeTLV_injective heq) S A

/-- **Theorem 3 bridged to `Cslib.Crypto.collisionExperiment`**. -/
theorem theorem3_tamper_evidence_cslib {d : ℕ} {α PK SK Sig : Type}
    [Inhabited Sig] [DecidableEq α]
    (H : List Byte → FixedBytes d) (Hbits : List Bool → FixedBytes d)
    (hagree : ∀ x, Hbits (bytesToBitsBE x) = H x)
    (ver : List Byte)
    (enc : α → List Byte) (adm : α → Bool)
    (hInj : ∀ c₁ c₂, adm c₁ = true → adm c₂ = true → enc c₁ = enc c₂ → c₁ = c₂)
    (S : Signature.Scheme PK SK (List Byte) Sig)
    (A : TamperAdversary α PK Sig) :
    advTamper H ver enc adm S A ≤
      (S.eufCmaExperiment (tamperToEufCma H ver enc adm A)).succProbability +
      (Cslib.Crypto.collisionExperiment (Param := Unit) (Digest := fun _ => FixedBytes d)
        (fun _ => Hbits) (fun _ _ _ => true)
        (fun _ _ => (fun p => (bytesToBitsBE p.1, bytesToBitsBE p.2)) <$>
          tamperToCR H ver enc adm S A)
        0 ()).succProbability := by
  rw [← succProbability_byteCollisionExperiment_eq_cslib H Hbits hagree]
  exact theorem3_tamper_evidence H ver enc adm hInj S A

/-- Asymptotic negligible-advantage consequence of Theorem 3. -/
theorem theorem3_tamper_evidence_negligible {d : ℕ → ℕ} {α PK SK Sig : ℕ → Type}
    [∀ n, Inhabited (Sig n)] [∀ n, DecidableEq (α n)]
    (H : ∀ n, List Byte → FixedBytes (d n)) (ver : ℕ → List Byte)
    (enc : ∀ n, α n → List Byte) (adm : ∀ n, α n → Bool)
    (hInj : ∀ n c₁ c₂, adm n c₁ = true → adm n c₂ = true → enc n c₁ = enc n c₂ → c₁ = c₂)
    (S : ∀ n, Signature.Scheme (PK n) (SK n) (List Byte) (Sig n))
    (A : ∀ n, TamperAdversary (α n) (PK n) (Sig n))
    (hEUF : Cslib.Crypto.Negligible fun n =>
      ((S n).eufCmaExperiment (tamperToEufCma (H n) (ver n) (enc n) (adm n) (A n))).succProbability)
    (hCR : Cslib.Crypto.Negligible fun n =>
      (byteCollisionExperiment (H n)
        (tamperToCR (H n) (ver n) (enc n) (adm n) (S n) (A n))).succProbability) :
    Cslib.Crypto.Negligible fun n =>
      advTamper (H n) (ver n) (enc n) (adm n) (S n) (A n) :=
  Cslib.Crypto.negligible_of_le (hEUF.add hCR) fun n =>
    theorem3_tamper_evidence (H n) (ver n) (enc n) (adm n) (hInj n) (S n) (A n)

/-! ### Remark 5 (`rem:cover`): 39-field composite `finalHash` tamper resistance -/

/-- Composite verification hash `finalHash = H(encodeCompositeRecord r)` (Section 5.6, Appendix B).
-/
@[expose] def compositeFinalHash {d : ℕ} (H : List Byte → FixedBytes d)
    (r : CompositeRecord) : FixedBytes d :=
  H (encodeCompositeRecord r)

/-- Computable admissibility check for a `CompositeRecord`. -/
def CompositeRecord.admissibleBool : CompositeRecord → Bool
  | .single v => Papers.arxiv_2608_25144.admissibleBool v
  | .cosigned v => Papers.arxiv_2608_25144.admissibleBool v

theorem CompositeRecord.admissibleBool_eq_true_iff (r : CompositeRecord) :
    r.admissibleBool = true ↔ r.Admissible := by
  cases r with
  | single v => exact Papers.arxiv_2608_25144.admissibleBool_eq_true_iff v
  | cosigned v => exact Papers.arxiv_2608_25144.admissibleBool_eq_true_iff v

/-- Composite `finalHash` collision experiment: adversary wins by outputting two distinct
admissible 31/39-field composite records with identical `finalHash` (Remark 5 and Appendix B). -/
def compositeBindingExperiment {d : ℕ} (H : List Byte → FixedBytes d)
    (adversary : ProbComp (CompositeRecord × CompositeRecord)) : Experiment := do
  let (r₁, r₂) ← adversary
  return r₁.admissibleBool && r₂.admissibleBool && decide (r₁ ≠ r₂) &&
    decide (compositeFinalHash H r₁ = compositeFinalHash H r₂)

/-- **Remark 5 (`rem:cover`)**: binding of the 39-field / 31-field composite `finalHash` record
(covering both the A-block and the B-block fields) reduces directly to collision resistance of `H`.
-/
theorem remark5_composite_finalHash_binding {d : ℕ} (H : List Byte → FixedBytes d)
    (adversary : ProbComp (CompositeRecord × CompositeRecord)) :
    (compositeBindingExperiment H adversary).succProbability ≤
      (byteCollisionExperiment H
        ((fun p => (encodeCompositeRecord p.1, encodeCompositeRecord p.2)) <$>
          adversary)).succProbability := by
  apply Game.succProbability_mono
  simp only [compositeBindingExperiment, eval_byteCollisionExperiment, ProbComp.eval_bind,
    ProbComp.eval_map, ProbComp.eval_pure, PMF.bind_map, Function.comp_def]
  refine PMF.bind_apply_mono_on_support _ _ fun ⟨r₁, r₂⟩ _ => ?_
  by_cases hwin : (r₁.admissibleBool && r₂.admissibleBool && decide (r₁ ≠ r₂) &&
      decide (compositeFinalHash H r₁ = compositeFinalHash H r₂)) = true
  · have hwin' := hwin
    simp only [Bool.and_eq_true, decide_eq_true_eq,
      CompositeRecord.admissibleBool_eq_true_iff] at hwin'
    obtain ⟨⟨⟨ha₁, ha₂⟩, hne⟩, hh⟩ := hwin'
    have hcol : isByteCollision H (encodeCompositeRecord r₁) (encodeCompositeRecord r₂) = true := by
      rw [isByteCollision_eq_true_iff]
      exact ⟨fun heq => hne (encodeCompositeRecord_injective ha₁ ha₂ heq), hh⟩
    rw [hwin, hcol]
  · have hfalse : (r₁.admissibleBool && r₂.admissibleBool && decide (r₁ ≠ r₂) &&
        decide (compositeFinalHash H r₁ = compositeFinalHash H r₂)) = false :=
      Bool.eq_false_iff.mpr hwin
    rw [hfalse]
    simp

end Papers.arxiv_2608_25144
