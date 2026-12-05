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
# Co-Signature Inseparability (Definition 2, Theorem 2, and Remark 3)

This module formalizes Section 6.2 (Definition 2 `def:insep`, Theorem 2 `thm:insep`, and
Remark 3 `rem:chain`) of Dmytro Diikun, *"CA-less Mutual Co-Signing of Documents over a
Unidirectional Visual Channel with Transported Hardware Attestation"* (`arXiv:2608.25144`).

## Main definitions

* `Papers.arxiv_2608_25144.InsepQuery`, `InsepAdversary`, `insepSigner`, `insepExperiment`,
  `advInsep`: the co-signature inseparability game and advantage `Adv^{insep}_A` (Definition 2).
* `Papers.arxiv_2608_25144.insepToEufCma`: the black-box EUF-CMA reduction `B(A)` forwarding
  valid `O_B` queries to `O_Sign` and outputting `(m_B*, σ_B*)`.
* `Papers.arxiv_2608_25144.msgBNoChain`, `insepExperimentNoChain`: unchained variant omitting
  `(pk_A, σ_A)` from `m_B` (Remark 3).

## Main results

* `Papers.arxiv_2608_25144.isQueryBounded_insepToEufCma`: `B(A)` preserves query bounds.
* `Papers.arxiv_2608_25144.theorem2_inseparability`: Theorem 2 (`thm:insep`),
  `Adv^{insep}_A ≤ Adv^{euf-cma}_{B(A), Sig}`.
* `Papers.arxiv_2608_25144.theorem2_inseparability_negligible`: asymptotic negligible-advantage
  consequence for families of EUF-CMA signature schemes.
* `Papers.arxiv_2608_25144.remark3_chaining_load_bearing`: Remark 3 (`rem:chain`), dropping
  `(pk_A, σ_A)` from `m_B` permits a 1-query re-pasting adversary to achieve advantage `1`.
-/

public section

namespace Papers.arxiv_2608_25144

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### Definition 2 (Co-signature inseparability, `def:insep`) -/

/-- A query `(id, C, id_B, pk_A, σ_A)` submitted to the responder signing oracle `O_B`
(Definition 2). -/
@[ext]
structure InsepQuery (β PK Sig : Type) where
  /-- Document identifier `id`. -/
  id : ColonFreeBytes
  /-- Canonical A-content string `C`. -/
  content : List Byte
  /-- Responder identity fields `id_B`. -/
  idB : β
  /-- Claimed initiator public key `pk_A`. -/
  pkA : PK
  /-- Claimed initiator signature `σ_A`. -/
  sigA : Sig
  deriving DecidableEq

/-- First anchor `h_1` derived from an `InsepQuery`. -/
@[expose] def InsepQuery.anchor1 {d : ℕ} {β PK Sig : Type}
    (H : List Byte → FixedBytes d) (ver : List Byte) (q : InsepQuery β PK Sig) : FixedBytes d :=
  anchor1Raw H ver q.content

/-- Initiator message `m_A` derived from an `InsepQuery`. -/
@[expose] def InsepQuery.msgA {d : ℕ} {β PK Sig : Type}
    (H : List Byte → FixedBytes d) (ver : List Byte) (q : InsepQuery β PK Sig) : List Byte :=
  Papers.arxiv_2608_25144.msgA q.id (q.anchor1 H ver)

/-- Second anchor `h_2` derived from an `InsepQuery`. -/
@[expose] def InsepQuery.anchor2 {d : ℕ} {β PK Sig : Type}
    (H : List Byte → FixedBytes d) (ver : List Byte) (encB : β → List Byte)
    (q : InsepQuery β PK Sig) : FixedBytes d :=
  Papers.arxiv_2608_25144.anchor2 H ver encB (q.anchor1 H ver) q.idB

/-- Chained responder message `m_B` derived from an `InsepQuery`. -/
@[expose] def InsepQuery.msgB {d : ℕ} {β PK Sig : Type}
    (H : List Byte → FixedBytes d) (ver : List Byte) (encB : β → List Byte)
    (encPK : PK → List Byte) (encSig : Sig → List Byte)
    (q : InsepQuery β PK Sig) : List Byte :=
  Papers.arxiv_2608_25144.msgB encPK encSig q.id (q.anchor2 H ver encB) q.pkA q.sigA

/-- The 4-tuple `(id, h_2, pk_A, σ_A)` recorded in `Q` upon answering an `O_B` query
(Definition 2). -/
@[expose] def InsepQuery.tuple {d : ℕ} {β PK Sig : Type}
    (H : List Byte → FixedBytes d) (ver : List Byte) (encB : β → List Byte)
    (q : InsepQuery β PK Sig) : ColonFreeBytes × FixedBytes d × PK × Sig :=
  (q.id, q.anchor2 H ver encB, q.pkA, q.sigA)

/-- An adversary against co-signature inseparability (Definition 2): receives `pk_B`, makes
adaptive queries to `O_B`, and outputs a candidate co-signed record `R*`. -/
abbrev InsepAdversary (β PK Sig : Type) :=
  PK → ProbOracleComp (fun _ : InsepQuery β PK Sig => Sig) (CoSignedRecord β PK Sig)

/-- Responder signing oracle policy `O_B` (Definition 2): verifies `Vrfy(pk_A, m_A, σ_A) = 1`;
if valid, signs `m_B` under `sk_B` and logs the query; otherwise refuses. -/
def insepSigner {d : ℕ} {β PK SK Sig : Type}
    (H : List Byte → FixedBytes d) (ver : List Byte) (encB : β → List Byte)
    (encPK : PK → List Byte) (encSig : Sig → List Byte)
    (S : Signature.Scheme PK SK (List Byte) Sig) :
    Signer SK (InsepQuery β PK Sig) Sig :=
  fun skB _ q =>
    if S.verify q.pkA (q.msgA H ver) q.sigA then
      some (S.sign skB (q.msgB H ver encB encPK encSig))
    else
      none

/-- The co-signature inseparability experiment of Definition 2 (`def:insep`):
draw `(pk_B, sk_B) ← KGen`, run `A(pk_B)` against `O_B`, fix `pk_B` in `R*`, and accept iff
`Vrfy*(R*) = 1` and `(id*, h_2*, pk_A*, σ_A*) ∉ Q`. -/
def insepExperiment {d : ℕ} {β PK SK Sig : Type}
    [Inhabited Sig] [DecidableEq PK] [DecidableEq Sig]
    (H : List Byte → FixedBytes d) (ver : List Byte) (encB : β → List Byte)
    (encPK : PK → List Byte) (encSig : Sig → List Byte)
    (S : Signature.Scheme PK SK (List Byte) Sig)
    (A : InsepAdversary β PK Sig) : Experiment := do
  let (pkB, skB) ← S.keyGen
  let (R, log) ← (A pkB).runLogWith (insepSigner H ver encB encPK encSig S skB)
  let R' : CoSignedRecord β PK Sig := { R with pkB := pkB }
  let h2Star := anchor2 H ver encB (anchor1Raw H ver R'.content) R'.idB
  let Q := log.map fun p => p.1.tuple H ver encB
  return vrfyStar H ver encB encPK encSig S R' &&
    decide ((R'.id, h2Star, R'.pkA, R'.sigA) ∉ Q)

/-- Concrete co-signature inseparability advantage `Adv^{insep}_A` (Definition 2). -/
noncomputable abbrev advInsep {d : ℕ} {β PK SK Sig : Type}
    [Inhabited Sig] [DecidableEq PK] [DecidableEq Sig]
    (H : List Byte → FixedBytes d) (ver : List Byte) (encB : β → List Byte)
    (encPK : PK → List Byte) (encSig : Sig → List Byte)
    (S : Signature.Scheme PK SK (List Byte) Sig)
    (A : InsepAdversary β PK Sig) : ℝ≥0 :=
  (insepExperiment H ver encB encPK encSig S A).succProbability

/-! ### Black-box EUF-CMA reduction and Theorem 2 (`thm:insep`) -/

/-- Query-forwarding handler for the EUF-CMA reduction `B` in the proof of Theorem 2: checks
`Vrfy(pk_A, m_A, σ_A)` and, if valid, forwards `m_B` to the EUF-CMA signing oracle. -/
private def insepHandler {d : ℕ} {β PK SK Sig : Type} [Inhabited Sig]
    (H : List Byte → FixedBytes d) (ver : List Byte) (encB : β → List Byte)
    (encPK : PK → List Byte) (encSig : Sig → List Byte)
    (S : Signature.Scheme PK SK (List Byte) Sig)
    (q : InsepQuery β PK Sig) :
    ProbOracleComp (fun _ : List Byte => Sig) Sig :=
  if S.verify q.pkA (q.msgA H ver) q.sigA then
    ProbOracleComp.query (q.msgB H ver encB encPK encSig)
  else
    pure default

/-- Black-box EUF-CMA reduction `B(A)` of Theorem 2 (`thm:insep`): sets `pk_B := pk*`, answers
valid `O_B` queries via `O_Sign`, and outputs `(m_B*, σ_B*)`. -/
def insepToEufCma {d : ℕ} {β PK SK Sig : Type} [Inhabited Sig]
    (H : List Byte → FixedBytes d) (ver : List Byte) (encB : β → List Byte)
    (encPK : PK → List Byte) (encSig : Sig → List Byte)
    (S : Signature.Scheme PK SK (List Byte) Sig)
    (A : InsepAdversary β PK Sig) :
    Signature.Forger PK (List Byte) Sig :=
  fun pkB =>
    (fun R : CoSignedRecord β PK Sig =>
      (msgB encPK encSig R.id (anchor2 H ver encB (anchor1Raw H ver R.content) R.idB)
        R.pkA R.sigA, R.sigB)) <$>
      OracleComp.interpret
        (OracleComp.sumHandler
          (fun k => ProbOracleComp.sample (ProbComp.unifFin k))
          (insepHandler H ver encB encPK encSig S))
        (A pkB)

/-- The reduction `insepToEufCma` makes at most as many signing queries as `A`. -/
theorem isQueryBounded_insepToEufCma {d : ℕ} {β PK SK Sig : Type} [Inhabited Sig]
    (H : List Byte → FixedBytes d) (ver : List Byte) (encB : β → List Byte)
    (encPK : PK → List Byte) (encSig : Sig → List Byte)
    (S : Signature.Scheme PK SK (List Byte) Sig)
    (A : InsepAdversary β PK Sig) (pkB : PK) {q : ℕ}
    (hq : (A pkB).IsQueryBounded q) :
    (insepToEufCma H ver encB encPK encSig S A pkB).IsQueryBounded q := by
  unfold insepToEufCma
  rw [← bind_pure_comp]
  have h1 : (OracleComp.interpret
      (OracleComp.sumHandler
        (fun k => ProbOracleComp.sample (ProbComp.unifFin k))
        (insepHandler H ver encB encPK encSig S))
      (A pkB)).IsQueryBounded q := by
    refine hq.interpret fun req => ?_
    cases req with
    | inl k => exact ProbOracleComp.IsQueryBounded.sample (ProbComp.unifFin k)
    | inr r =>
      dsimp only [OracleComp.sumHandler, Sum.elim_inr, insepHandler]
      split_ifs
      · exact ProbOracleComp.IsQueryBounded.query _
      · exact OracleComp.IsCostBounded.pure default 1
  simpa using h1.bind fun R =>
    OracleComp.IsCostBounded.pure
      (msgB encPK encSig R.id (anchor2 H ver encB (anchor1Raw H ver R.content) R.idB)
        R.pkA R.sigA, R.sigB) 0

/-- Exact simulation lemma for Theorem 2: running `A` against `insepSigner` and projecting the
answered query log via `q ↦ q.msgB` has the exact same joint distribution as running the
interpreted adversary against the EUF-CMA signing oracle. -/
private theorem eval_insep_sim {d : ℕ} {β PK SK Sig : Type} [Inhabited Sig]
    (H : List Byte → FixedBytes d) (ver : List Byte) (encB : β → List Byte)
    (encPK : PK → List Byte) (encSig : Sig → List Byte)
    (S : Signature.Scheme PK SK (List Byte) Sig)
    (skB : SK) (prog : ProbOracleComp (fun _ : InsepQuery β PK Sig => Sig)
      (CoSignedRecord β PK Sig)) :
    (ProbComp.eval (prog.runLogWith (insepSigner H ver encB encPK encSig S skB))).map
      (fun (R, log) => (R, log.map fun p => (p.1.msgB H ver encB encPK encSig, p.2))) =
    ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler
        (fun k => ProbOracleComp.sample (ProbComp.unifFin k))
        (insepHandler H ver encB encPK encSig S))
      prog).runLogWith (Signer.ofSign S.sign skB)) := by
  rw [ProbOracleComp.runLogWith, ProbOracleComp.runLogWith,
    ProbOracleComp.eval_runState, ProbOracleComp.eval_runState,
    ProbOracleComp.runWith_interpret_sumHandler]
  refine ProbOracleComp.runWith_map_state
    (fun q log => ProbComp.eval (ProbOracleComp.logOracle
      (insepSigner H ver encB encPK encSig S skB) q log))
    (fun q log => ProbOracleComp.runWith
      (fun m l => ProbComp.eval (ProbOracleComp.logOracle (Signer.ofSign S.sign skB) m l))
      (insepHandler H ver encB encPK encSig S q) log)
    (fun log => log.map fun p => (p.1.msgB H ver encB encPK encSig, p.2))
    (fun q log => ?_) prog []
  unfold insepHandler insepSigner
  by_cases hv : S.verify q.pkA (q.msgA H ver) q.sigA = true
  · simp [hv, ProbOracleComp.logOracle, ProbComp.eval_map, PMF.map_comp, Function.comp_def,
      List.map_append]
  · simp [hv, ProbOracleComp.logOracle, ProbComp.eval_pure]

/-- **Theorem 2 (Co-signature inseparability, `thm:insep`)**:
for every signature scheme `S` with injective public-key serialization `encPK` and injective
colon-free signature serialization `encSig`, and every adversary `A`,
`Adv^{insep}_A ≤ Adv^{euf-cma}_{B(A), Sig}`. -/
theorem theorem2_inseparability {d : ℕ} {β PK SK Sig : Type}
    [Inhabited Sig] [DecidableEq PK] [DecidableEq Sig]
    (H : List Byte → FixedBytes d) (ver : List Byte) (encB : β → List Byte)
    (encPK : PK → List Byte) (encSig : Sig → List Byte)
    (hPK : Function.Injective encPK) (hSig : Function.Injective encSig)
    (hSigNoColon : ∀ σ, colonByte ∉ encSig σ)
    (S : Signature.Scheme PK SK (List Byte) Sig)
    (A : InsepAdversary β PK Sig) :
    advInsep H ver encB encPK encSig S A ≤
      (S.eufCmaExperiment (insepToEufCma H ver encB encPK encSig S A)).succProbability := by
  apply Game.succProbability_mono
  simp only [insepExperiment, Signature.Scheme.eufCmaExperiment, forgeExperiment, insepToEufCma,
    ProbComp.eval_bind, ProbComp.eval_pure]
  refine PMF.bind_apply_mono_on_support _ _ fun ⟨pkB, skB⟩ _ => ?_
  rw [ProbOracleComp.runLogWith_map, ProbComp.eval_map,
    ← eval_insep_sim H ver encB encPK encSig S skB (A pkB), PMF.map_comp, PMF.bind_map]
  refine PMF.bind_apply_mono_on_support _ _ fun ⟨R, log⟩ _ => ?_
  dsimp only [Function.comp_def, Prod.map, id_eq]
  by_cases hwin : (vrfyStar H ver encB encPK encSig S { R with pkB := pkB } &&
      decide ((R.id, anchor2 H ver encB (anchor1Raw H ver R.content) R.idB, R.pkA, R.sigA) ∉
        log.map fun p => p.1.tuple H ver encB)) = true
  · have hwin' := hwin
    simp only [Bool.and_eq_true, vrfyStar_eq_true_iff, decide_eq_true_eq] at hwin'
    obtain ⟨⟨_, hvB⟩, hnotQ⟩ := hwin'
    have hfresh : freshMessage
        (msgB encPK encSig R.id (anchor2 H ver encB (anchor1Raw H ver R.content) R.idB)
          R.pkA R.sigA)
        R.sigB (log.map fun p => (p.1.msgB H ver encB encPK encSig, p.2)) = true := by
      simp only [freshMessage, decide_eq_true_eq, List.map_map, Function.comp_def, List.mem_map]
      rintro ⟨⟨q, σ⟩, hmem, hmsgEq⟩
      have ⟨hid, hh2, hpk, hsig⟩ := msgB_injective hPK hSig hSigNoColon hmsgEq
      apply hnotQ
      exact List.mem_map.mpr ⟨(q, σ), hmem, by
        simp only [InsepQuery.tuple]
        exact Prod.ext hid (Prod.ext hh2 (Prod.ext hpk hsig))⟩
    rw [hwin, hvB, hfresh]
    simp
  · have hfalse : (vrfyStar H ver encB encPK encSig S { R with pkB := pkB } &&
        decide ((R.id, anchor2 H ver encB (anchor1Raw H ver R.content) R.idB, R.pkA, R.sigA) ∉
          log.map fun p => p.1.tuple H ver encB)) = false :=
      Bool.eq_false_iff.mpr hwin
    rw [hfalse]
    simp

/-- Asymptotic negligible-advantage consequence of Theorem 2 for a family of signature schemes. -/
theorem theorem2_inseparability_negligible {d : ℕ → ℕ} {β PK SK Sig : ℕ → Type}
    [∀ n, Inhabited (Sig n)] [∀ n, DecidableEq (PK n)] [∀ n, DecidableEq (Sig n)]
    (H : ∀ n, List Byte → FixedBytes (d n)) (ver : ℕ → List Byte)
    (encB : ∀ n, β n → List Byte)
    (encPK : ∀ n, PK n → List Byte) (encSig : ∀ n, Sig n → List Byte)
    (hPK : ∀ n, Function.Injective (encPK n))
    (hSig : ∀ n, Function.Injective (encSig n))
    (hSigNoColon : ∀ n σ, colonByte ∉ encSig n σ)
    (S : ∀ n, Signature.Scheme (PK n) (SK n) (List Byte) (Sig n))
    (A : ∀ n, InsepAdversary (β n) (PK n) (Sig n))
    (hEUF : Cslib.Crypto.Negligible fun n =>
      ((S n).eufCmaExperiment
        (insepToEufCma (H n) (ver n) (encB n) (encPK n) (encSig n) (S n) (A n))).succProbability) :
    Cslib.Crypto.Negligible fun n =>
      advInsep (H n) (ver n) (encB n) (encPK n) (encSig n) (S n) (A n) :=
  Cslib.Crypto.negligible_of_le hEUF fun n =>
    theorem2_inseparability (H n) (ver n) (encB n) (encPK n) (encSig n)
      (hPK n) (hSig n) (hSigNoColon n) (S n) (A n)

/-! ### Remark 3 (`rem:chain`): Why the chaining fields `(pk_A, σ_A)` are load-bearing -/

/-- Unchained responder message omitting `(pk_A, σ_A)`: `"B:" || id || ":" || hex(h_2)`. -/
@[expose] def msgBNoChain {d : ℕ} (id : ColonFreeBytes) (h2 : FixedBytes d) : List Byte :=
  [asciiBByte, colonByte] ++ id.bytes ++ [colonByte] ++ hexEncode h2.toList

/-- Composite verifier for the unchained variant omitting `(pk_A, σ_A)` from `m_B`. -/
def vrfyStarNoChain {d : ℕ} {β PK SK Sig : Type}
    (H : List Byte → FixedBytes d) (ver : List Byte) (encB : β → List Byte)
    (S : Signature.Scheme PK SK (List Byte) Sig) (R : CoSignedRecord β PK Sig) : Bool :=
  let h1 := anchor1Raw H ver R.content
  let mA := msgA R.id h1
  let h2 := anchor2 H ver encB h1 R.idB
  S.verify R.pkA mA R.sigA && S.verify R.pkB (msgBNoChain R.id h2) R.sigB

/-- Unchained inseparability experiment (Remark 3): `O_B` signs `msgBNoChain` (omitting `pk_A` and
`σ_A`), while the winning condition still checks `(id*, h_2*, pk_A*, σ_A*) ∉ Q`. -/
def insepExperimentNoChain {d : ℕ} {β PK SK Sig : Type}
    [Inhabited Sig] [DecidableEq PK] [DecidableEq Sig]
    (H : List Byte → FixedBytes d) (ver : List Byte) (encB : β → List Byte)
    (S : Signature.Scheme PK SK (List Byte) Sig)
    (A : InsepAdversary β PK Sig) : Experiment := do
  let (pkB, skB) ← S.keyGen
  let (R, log) ← (A pkB).runLogWith fun _ q =>
    if S.verify q.pkA (q.msgA H ver) q.sigA then
      some (S.sign skB (msgBNoChain q.id (q.anchor2 H ver encB)))
    else
      none
  let R' : CoSignedRecord β PK Sig := { R with pkB := pkB }
  let h2Star := anchor2 H ver encB (anchor1Raw H ver R'.content) R'.idB
  let Q := log.map fun p => p.1.tuple H ver encB
  return vrfyStarNoChain H ver encB S R' &&
    decide ((R'.id, h2Star, R'.pkA, R'.sigA) ∉ Q)

/-- **Remark 3 (Chaining fields are load-bearing, `rem:chain`)**:
if `(pk_A, σ_A)` is dropped from `m_B`, then whenever there exist two distinct valid A-side
`(pk_A, σ_A)` pairs on the same `(id, C)`, a 1-query adversary transplants `σ_B` from the first
A-signature onto the second and wins `insepExperimentNoChain` with probability `1`. -/
theorem remark3_chaining_load_bearing {d : ℕ} {β PK SK Sig : Type}
    [Inhabited Sig] [DecidableEq PK] [DecidableEq Sig]
    (H : List Byte → FixedBytes d) (ver : List Byte) (encB : β → List Byte)
    {S : Signature.Scheme PK SK (List Byte) Sig} (hCorrect : S.Correct)
    (id : ColonFreeBytes) (content : List Byte) (idB : β)
    (pkA₁ pkA₂ : PK) (σA₁ σA₂ : Sig)
    (hValid₁ : S.verify pkA₁ (msgA id (anchor1Raw H ver content)) σA₁ = true)
    (hValid₂ : S.verify pkA₂ (msgA id (anchor1Raw H ver content)) σA₂ = true)
    (hne : (pkA₁, σA₁) ≠ (pkA₂, σA₂)) :
    ∃ A : InsepAdversary β PK Sig,
      (∀ pkB, (A pkB).IsQueryBounded 1) ∧
      (insepExperimentNoChain H ver encB S A).succProbability = 1 := by
  let q₁ : InsepQuery β PK Sig := ⟨id, content, idB, pkA₁, σA₁⟩
  let A : InsepAdversary β PK Sig := fun pkB =>
    (fun σB => CoSignedRecord.mk id content idB pkA₂ σA₂ pkB σB) <$>
      ProbOracleComp.query (spec := fun _ : InsepQuery β PK Sig => Sig) q₁
  refine ⟨A, fun pkB => ?_, ?_⟩
  · dsimp only [A]
    rw [← bind_pure_comp]
    simpa using (ProbOracleComp.IsQueryBounded.query q₁).bind fun σB =>
      OracleComp.IsCostBounded.pure (CoSignedRecord.mk id content idB pkA₂ σA₂ pkB σB) 0
  · suffices hEq : ProbComp.eval (insepExperimentNoChain H ver encB S A) = PMF.pure true by
      simp [Experiment.succProbability, Game.succProbability, hEq]
    simp only [insepExperimentNoChain, A, ProbComp.eval_bind, ProbComp.eval_pure]
    have hstep : ∀ keys ∈ (ProbComp.eval S.keyGen).support,
        (ProbComp.eval (((fun σB => CoSignedRecord.mk id content idB pkA₂ σA₂ keys.1 σB) <$>
          ProbOracleComp.query (spec := fun _ : InsepQuery β PK Sig => Sig) q₁).runLogWith
          fun _ q =>
            if S.verify q.pkA (q.msgA H ver) q.sigA then
              some (S.sign keys.2 (msgBNoChain q.id (q.anchor2 H ver encB)))
            else none)).bind
          (fun x => PMF.pure (vrfyStarNoChain H ver encB S { x.1 with pkB := keys.1 } &&
            decide ((x.1.id, anchor2 H ver encB (anchor1Raw H ver x.1.content) x.1.idB,
              x.1.pkA, x.1.sigA) ∉ x.2.map fun p => p.1.tuple H ver encB))) =
        PMF.pure true := by
      intro ⟨pkB, skB⟩ hkeys
      have hrun : ProbComp.eval (((fun σB => CoSignedRecord.mk id content idB pkA₂ σA₂ pkB σB) <$>
            ProbOracleComp.query (spec := fun _ : InsepQuery β PK Sig => Sig) q₁).runLogWith
            fun _ q =>
              if S.verify q.pkA (q.msgA H ver) q.sigA then
                some (S.sign skB (msgBNoChain q.id (q.anchor2 H ver encB)))
              else none) =
          (ProbComp.eval (S.sign skB (msgBNoChain id
            (anchor2 H ver encB (anchor1Raw H ver content) idB)))).map
            fun σB => (CoSignedRecord.mk id content idB pkA₂ σA₂ pkB σB, [(q₁, σB)]) := by
        rw [ProbOracleComp.runLogWith_map, ProbOracleComp.runLogWith,
          ProbOracleComp.runState_query, ProbOracleComp.logOracle_run]
        simp [q₁, InsepQuery.msgA, InsepQuery.anchor1, InsepQuery.anchor2, hValid₁,
          ProbComp.eval_map]
      rw [hrun, PMF.bind_map]
      refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun σB hσB => ?_).trans
        (PMF.bind_const _ _)
      have hvB := hCorrect (pkB, skB) hkeys _ σB hσB
      have hnotMem : (id, anchor2 H ver encB (anchor1Raw H ver content) idB, pkA₂, σA₂) ≠
          q₁.tuple H ver encB := by
        intro heq
        simp only [q₁, InsepQuery.tuple, InsepQuery.anchor2, InsepQuery.anchor1,
          Prod.mk.injEq] at heq
        exact hne (Prod.ext heq.2.2.1.symm heq.2.2.2.symm)
      simp [vrfyStarNoChain, hValid₂, hvB, hnotMem]
    exact (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) hstep).trans (PMF.bind_const _ _)

end Papers.arxiv_2608_25144
