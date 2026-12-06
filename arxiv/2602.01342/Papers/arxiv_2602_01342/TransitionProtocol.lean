module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Poushali Sengupta, Mayank Raikwar, Sabita
   Maharjan, Frank Eliassen, Yan Zhang, "Adaptive Quantum-Safe Cryptography for 6G Vehicular
   Networks via Context-Aware Optimization", arXiv:2602.01342v1, https://arxiv.org/abs/2602.01342,
   DOI: https://doi.org/10.14722/futureg.2026.240099. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Crypto.Negligible
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Crypto.Computational.CollisionResistant
public import CslibFrontier.Crypto.Computational.WordSignature
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PolyTime

/-!
# Secure PQC Transition Protocol and Monotonic Upgrade Security

Formalization of Algorithm 2 (**Secure PQC Transition Protocol**, `alg:transition`,
`main.tex:838-863`), Figure 2 (`fig:pqc-transition`, `main.tex:737-772`), Table II (`tab:failure`,
`main.tex:900-913`), and Theorem 5.2 (**Monotonic Upgrade Security**, `main.tex:925-927`,
Appendix proof `main.tex:1438-1464`) of `arXiv:2602.01342v1`.

Built directly on canonical `Cslib` / `CslibFrontier` cryptographic carriers
(`Cslib.Crypto.WordSignatureScheme`, `WordSignatureScheme.EUFCMA`, `Cslib.Crypto.HashFamily`,
`Cslib.Crypto.Negligible`, `Cslib.Probability.IsOraclePPT`, and
`Turing.MultiTapeTM.ComputableInPolyTime`).

## Main definitions

* `Papers.arxiv_2602_01342.encTransitionPayload`, `encodeProposal`, `encodeAck`: domain-separated
  injective polynomial-time encodings of proposal messages `M = (v_{t+1}, H(X_t), nonce)` and
  signed confirmation acknowledgments.
* `Papers.arxiv_2602_01342.TransitionMessage`, `EndpointState`, `receiverChecks`,
  `senderAckChecks`, `receiverStep`, `atomicTransitionStep`: Algorithm 2 verification predicates,
  local update rule, and atomic two-phase commit transition (`main.tex:843-861`).
* `Papers.arxiv_2602_01342.downgradeGame`, `forgedAckGame`, `listSigningPolicy`: adaptive
  chosen-message games against uniform strict oracle-PPT adversaries (`IsOraclePPT`).
* `Papers.arxiv_2602_01342.asyncFigure2Step` and `TwoPartyProtocol`: asynchronous
  message-dropping protocol semantics for Figure 2 (`main.tex:757-767`) and general finite-round
  two-party protocols under Table I's active network attacker (`main.tex:622`).

## Main results

* `Papers.arxiv_2602_01342.receiverStep_monotonic`, `receiverChecks_false_of_lt`,
  `receiverChecks_false_of_replay`, `receiverChecks_false_of_ctx_mismatch`,
  `atomicTransitionStep_synchronized`, and `honest_upgrade_succeeds`: unconditional deterministic
  invariants and completeness of Algorithm 2.
* `Papers.arxiv_2602_01342.monotonic_upgrade_no_downgrade_negligible`: computational EUF-CMA
  reduction proving that no uniform strict oracle-PPT adversary can induce an accepted transition
  to any `v < v_{t+1}` except with `Negligible` probability.
* `Papers.arxiv_2602_01342.no_forged_ack_negligible`: computational EUF-CMA reduction proving
  that no uniform strict oracle-PPT adversary can forge a peer confirmation acknowledgment except
  with `Negligible` probability.
* `Papers.arxiv_2602_01342.atomic_monotonic_upgrade_security`: combined Theorem 5.2 under
  Algorithm 2's atomic two-phase commit semantics (zero desynchronization, unconditional
  monotonicity below `v_t`, negligible PPT downgrade probability below `v_{t+1}`, and negligible
  PPT forged-confirmation probability).
* `Papers.arxiv_2602_01342.context_hash_collision_negligible`: collision-resistance guarantee
  for context hashes `H(X_t)` under `Cslib.Crypto.HashFamily`.
* `Papers.arxiv_2602_01342.figure2_ack_drop_desynchronizes`,
  `two_generals_no_sync_upgrade`, `two_generals_nonvacuity`, and `figure2_honest_nonvacuity`:
  formal counterexample, Two Generals' impossibility theorem, and unconditional non-vacuity
  witnesses showing that under Table I's asynchronous message-dropping attacker without an atomic
  commit layer, dropping the final `ACK OK` message in Figure 2 causes endpoint desynchronization.
-/

public section

namespace Papers.arxiv_2602_01342

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Domain-Separated Message Encodings -/

/-- Canonical injective bit-string encoding of a tagged transition payload
`(isAck, version, ctxHash, nonce)` (`false` for proposals, `true` for acknowledgments). -/
abbrev encTransitionPayload : (Bool × ℕ × List Bool × List Bool) ↪ List Bool :=
  encPair encBool (encPair encNat (encPair encBits encBits))

/-- Canonical injective bit-string encoding of a transition message tuple
`(proposedVersion, ctxHash, nonce, sig)` returned by an oracle-PPT adversary. -/
abbrev encTransitionMessage : (ℕ × List Bool × List Bool × List Bool) ↪ List Bool :=
  encPair encNat (encPair encBits (encPair encBits encBits))

/-- Canonical encoding of a transition proposal `M = (v_{t+1}, H(X_t), nonce)` (Algorithm 2,
`main.tex:847`) with domain-separation tag `false`. -/
def encodeProposal (version : ℕ) (ctxHash nonce : List Bool) : List Bool :=
  encTransitionPayload (false, version, ctxHash, nonce)

/-- Canonical encoding of a receiver confirmation acknowledgment for `(v_{t+1}, H(X_t), nonce)`
(Algorithm 2, `main.tex:859`) with domain-separation tag `true`. -/
def encodeAck (version : ℕ) (ctxHash nonce : List Bool) : List Bool :=
  encTransitionPayload (true, version, ctxHash, nonce)

/-- Proposal encoding is injective in `(version, ctxHash, nonce)`. -/
theorem encodeProposal_injective {v₁ v₂ : ℕ} {h₁ h₂ n₁ n₂ : List Bool}
    (heq : encodeProposal v₁ h₁ n₁ = encodeProposal v₂ h₂ n₂) :
    v₁ = v₂ ∧ h₁ = h₂ ∧ n₁ = n₂ := by
  have h := encTransitionPayload.injective heq
  simp only [Prod.mk.injEq] at h
  exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩

/-- Acknowledgment encoding is injective in `(version, ctxHash, nonce)`. -/
theorem encodeAck_injective {v₁ v₂ : ℕ} {h₁ h₂ n₁ n₂ : List Bool}
    (heq : encodeAck v₁ h₁ n₁ = encodeAck v₂ h₂ n₂) :
    v₁ = v₂ ∧ h₁ = h₂ ∧ n₁ = n₂ := by
  have h := encTransitionPayload.injective heq
  simp only [Prod.mk.injEq] at h
  exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩

/-- Domain separation: no encoded proposal ever collides with an encoded confirmation ACK. -/
theorem encodeProposal_ne_encodeAck (v₁ v₂ : ℕ) (h₁ h₂ n₁ n₂ : List Bool) :
    encodeProposal v₁ h₁ n₁ ≠ encodeAck v₂ h₂ n₂ := by
  intro heq
  have h := encTransitionPayload.injective heq
  simp only [Prod.mk.injEq, Bool.false_eq_true, false_and] at h

/-! ### Algorithm 2 Protocol State and Deterministic Invariants -/

/-- Signed PQC transition proposal `(v_{t+1}, H(X_t), nonce, sig)` (Algorithm 2,
`main.tex:845-849`). -/
@[ext]
structure TransitionMessage where
  /-- Proposed target PQC version `v_{t+1}`. -/
  proposedVersion : ℕ
  /-- Contextual digest `H(X_t)`. -/
  ctxHash : List Bool
  /-- Freshness nonce `n_t`. -/
  nonce : List Bool
  /-- Digital signature computed under the active scheme. -/
  sig : List Bool
  deriving DecidableEq, Repr

/-- Convert a raw tuple `(version, ctxHash, nonce, sig)` into a `TransitionMessage`. -/
def TransitionMessage.ofTuple (t : ℕ × List Bool × List Bool × List Bool) : TransitionMessage where
  proposedVersion := t.1
  ctxHash := t.2.1
  nonce := t.2.2.1
  sig := t.2.2.2

/-- Local endpoint protocol state storing the current PQC version `v_t`, local context hash
`H(X_t)`, and log of previously seen nonces (Algorithm 2, `main.tex:843, 850-855`). -/
@[ext]
structure EndpointState where
  /-- Currently active PQC version `v_t`. -/
  currentVersion : ℕ
  /-- Endpoint's local context hash `H(X_t)`. -/
  localCtxHash : List Bool
  /-- Nonces already consumed in prior protocol transitions. -/
  usedNonces : List (List Bool)
  deriving DecidableEq, Repr

/-- Receiver verification predicate of Algorithm 2 (`main.tex:850-855`):
verifies (1) monotonic version `v_{t+1} ≥ v_t`, (2) matching local context hash `H(X_t)`,
(3) fresh unused nonce, and (4) valid sender signature on `encodeProposal`. -/
def receiverChecks (S : WordSignatureScheme) (senderPk : List Bool) (st : EndpointState)
    (msg : TransitionMessage) : Bool :=
  decide (st.currentVersion ≤ msg.proposedVersion) &&
    (msg.ctxHash == st.localCtxHash) &&
    !st.usedNonces.contains msg.nonce &&
    S.verify senderPk (encodeProposal msg.proposedVersion msg.ctxHash msg.nonce) msg.sig

/-- Characterization of `receiverChecks = true`. -/
theorem receiverChecks_eq_true_iff (S : WordSignatureScheme) (senderPk : List Bool)
    (st : EndpointState) (msg : TransitionMessage) :
    receiverChecks S senderPk st msg = true ↔
      st.currentVersion ≤ msg.proposedVersion ∧
        msg.ctxHash = st.localCtxHash ∧
        msg.nonce ∉ st.usedNonces ∧
        S.verify senderPk (encodeProposal msg.proposedVersion msg.ctxHash msg.nonce) msg.sig =
          true := by
  cases st
  cases msg
  simp [receiverChecks, Bool.and_eq_true]
  tauto

/-- Sender verification of the receiver's signed confirmation acknowledgment (Algorithm 2,
`main.tex:859`, Appendix `main.tex:1454-1457`). -/
def senderAckChecks (S : WordSignatureScheme) (receiverPk : List Bool) (st : EndpointState)
    (proposedVersion : ℕ) (nonce ackSig : List Bool) : Bool :=
  decide (st.currentVersion ≤ proposedVersion) &&
    !st.usedNonces.contains nonce &&
    S.verify receiverPk (encodeAck proposedVersion st.localCtxHash nonce) ackSig

/-- Characterization of `senderAckChecks = true`. -/
theorem senderAckChecks_eq_true_iff (S : WordSignatureScheme) (receiverPk : List Bool)
    (st : EndpointState) (proposedVersion : ℕ) (nonce ackSig : List Bool) :
    senderAckChecks S receiverPk st proposedVersion nonce ackSig = true ↔
      st.currentVersion ≤ proposedVersion ∧
        nonce ∉ st.usedNonces ∧
        S.verify receiverPk (encodeAck proposedVersion st.localCtxHash nonce) ackSig = true := by
  cases st
  simp [senderAckChecks, Bool.and_eq_true]
  tauto

/-- Receiver local state update in Algorithm 2 (`main.tex:856-861`): updates to
`msg.proposedVersion` and logs `msg.nonce` iff all checks pass; otherwise reverts to `st`. -/
def receiverStep (S : WordSignatureScheme) (senderPk : List Bool) (st : EndpointState)
    (msg : TransitionMessage) : EndpointState :=
  if receiverChecks S senderPk st msg then
    { st with
      currentVersion := msg.proposedVersion
      usedNonces := msg.nonce :: st.usedNonces }
  else
    st

/-- Atomic two-phase transition of Algorithm 2 (`main.tex:856-861`, Table II row 2):
both sender and receiver update simultaneously to `msg.proposedVersion` iff the proposal checks,
mutual confirmation ACK checks, and endpoint version/context consistency all succeed; otherwise
both parties revert to their prior state `v_t`. -/
def atomicTransitionStep (SSender SRecv : WordSignatureScheme) (senderPk receiverPk : List Bool)
    (sendSt recvSt : EndpointState) (msg : TransitionMessage) (ackSig : List Bool) :
    EndpointState × EndpointState :=
  if receiverChecks SSender senderPk recvSt msg &&
      senderAckChecks SRecv receiverPk sendSt msg.proposedVersion msg.nonce ackSig &&
      (sendSt.currentVersion == recvSt.currentVersion) &&
      (sendSt.localCtxHash == recvSt.localCtxHash) then
    ({ sendSt with
       currentVersion := msg.proposedVersion
       usedNonces := msg.nonce :: sendSt.usedNonces },
     { recvSt with
       currentVersion := msg.proposedVersion
       usedNonces := msg.nonce :: recvSt.usedNonces })
  else
    (sendSt, recvSt)

/-- Unconditional monotonicity of `receiverStep`: even against an unbounded adversary capable of
forging arbitrary signatures, the receiver never decreases its active version
(`main.tex:1459-1461`). -/
theorem receiverStep_monotonic (S : WordSignatureScheme) (senderPk : List Bool)
    (st : EndpointState) (msg : TransitionMessage) :
    st.currentVersion ≤ (receiverStep S senderPk st msg).currentVersion := by
  by_cases h : receiverChecks S senderPk st msg = true
  · have hle : st.currentVersion ≤ msg.proposedVersion :=
      ((receiverChecks_eq_true_iff S senderPk st msg).mp h).1
    simpa [receiverStep, h] using hle
  · simp [receiverStep, h]

/-- Forced downgrade rejection (Table II row 5, `main.tex:910`): any message proposing `v < v_t` is
unconditionally rejected and leaves the receiver unchanged. -/
theorem receiverChecks_false_of_lt (S : WordSignatureScheme) (senderPk : List Bool)
    (st : EndpointState) (msg : TransitionMessage) (hlt : msg.proposedVersion < st.currentVersion) :
    receiverChecks S senderPk st msg = false ∧ receiverStep S senderPk st msg = st := by
  have hfalse : receiverChecks S senderPk st msg = false := by
    cases h : receiverChecks S senderPk st msg
    · rfl
    · have hle := ((receiverChecks_eq_true_iff S senderPk st msg).mp h).1
      omega
  exact ⟨hfalse, by simp [receiverStep, hfalse]⟩

/-- Replay rejection (Table II row 1, `main.tex:906, 1444-1446`): any message carrying a previously
used nonce is unconditionally rejected and leaves the receiver unchanged. -/
theorem receiverChecks_false_of_replay (S : WordSignatureScheme) (senderPk : List Bool)
    (st : EndpointState) (msg : TransitionMessage) (hrep : msg.nonce ∈ st.usedNonces) :
    receiverChecks S senderPk st msg = false ∧ receiverStep S senderPk st msg = st := by
  have hfalse : receiverChecks S senderPk st msg = false := by
    cases h : receiverChecks S senderPk st msg
    · rfl
    · exact absurd hrep ((receiverChecks_eq_true_iff S senderPk st msg).mp h).2.2.1
  exact ⟨hfalse, by simp [receiverStep, hfalse]⟩

/-- Context-mismatch rejection (`main.tex:853`): any message whose context hash disagrees with the
receiver's local context hash is unconditionally rejected. -/
theorem receiverChecks_false_of_ctx_mismatch (S : WordSignatureScheme) (senderPk : List Bool)
    (st : EndpointState) (msg : TransitionMessage) (hne : msg.ctxHash ≠ st.localCtxHash) :
    receiverChecks S senderPk st msg = false ∧ receiverStep S senderPk st msg = st := by
  have hfalse : receiverChecks S senderPk st msg = false := by
    cases h : receiverChecks S senderPk st msg
    · rfl
    · exact absurd ((receiverChecks_eq_true_iff S senderPk st msg).mp h).2.1 hne
  exact ⟨hfalse, by simp [receiverStep, hfalse]⟩

/-- Synchronization invariant of Algorithm 2's atomic two-phase commit (`main.tex:856-861`):
starting from equal active versions `v_t`, both endpoints always end in the exact same version
(either both remain at `v_t` or both upgrade to `v_{t+1} ≥ v_t`). -/
theorem atomicTransitionStep_synchronized (SSender SRecv : WordSignatureScheme)
    (senderPk receiverPk : List Bool) (sendSt recvSt : EndpointState)
    (msg : TransitionMessage) (ackSig : List Bool)
    (hsync : sendSt.currentVersion = recvSt.currentVersion) :
    let res := atomicTransitionStep SSender SRecv senderPk receiverPk sendSt recvSt msg ackSig
    res.1.currentVersion = res.2.currentVersion ∧
      sendSt.currentVersion ≤ res.1.currentVersion ∧
      recvSt.currentVersion ≤ res.2.currentVersion := by
  dsimp only [atomicTransitionStep]
  split_ifs with hcond
  · simp only [Bool.and_eq_true] at hcond
    have hle : recvSt.currentVersion ≤ msg.proposedVersion :=
      ((receiverChecks_eq_true_iff SSender senderPk recvSt msg).mp hcond.1.1.1).1
    exact ⟨rfl, hsync.symm ▸ hle, hle⟩
  · exact ⟨hsync, le_rfl, le_rfl⟩

/-- Completeness / liveness of Algorithm 2 (`main.tex:918`): under valid key pairs and honest
signatures from `SSender` and `SRecv`, any legitimate upgrade `v_t ≤ v_{t+1}` with matching context
hash and fresh nonce passes all checks and updates both endpoints to `v_{t+1}`. -/
theorem honest_upgrade_succeeds (SSender SRecv : WordSignatureScheme) (n : ℕ)
    {senderKeys recvKeys : List Bool × List Bool}
    (hSKeys : senderKeys ∈ (ProbComp.eval (SSender.keyGen n)).support)
    (hRKeys : recvKeys ∈ (ProbComp.eval (SRecv.keyGen n)).support)
    {sendSt recvSt : EndpointState} {vNext : ℕ} {nonce propSig ackSig : List Bool}
    (hsync : sendSt.currentVersion = recvSt.currentVersion)
    (hctx : sendSt.localCtxHash = recvSt.localCtxHash)
    (hmono : recvSt.currentVersion ≤ vNext)
    (hfreshS : nonce ∉ sendSt.usedNonces)
    (hfreshR : nonce ∉ recvSt.usedNonces)
    (hPropSig : propSig ∈
      (ProbComp.eval
        (SSender.sign senderKeys.2 (encodeProposal vNext recvSt.localCtxHash nonce))).support)
    (hAckSig : ackSig ∈
      (ProbComp.eval
        (SRecv.sign recvKeys.2 (encodeAck vNext sendSt.localCtxHash nonce))).support) :
    let msg : TransitionMessage := ⟨vNext, recvSt.localCtxHash, nonce, propSig⟩
    let res := atomicTransitionStep SSender SRecv senderKeys.1 recvKeys.1 sendSt recvSt msg ackSig
    receiverChecks SSender senderKeys.1 recvSt msg = true ∧
      senderAckChecks SRecv recvKeys.1 sendSt vNext nonce ackSig = true ∧
      res.1.currentVersion = vNext ∧
      res.2.currentVersion = vNext := by
  have hVerProp :
      SSender.verify senderKeys.1 (encodeProposal vNext recvSt.localCtxHash nonce) propSig = true :=
    SSender.verify_sign n senderKeys.1 senderKeys.2 hSKeys _ propSig hPropSig
  have hVerAck :
      SRecv.verify recvKeys.1 (encodeAck vNext sendSt.localCtxHash nonce) ackSig = true :=
    SRecv.verify_sign n recvKeys.1 recvKeys.2 hRKeys _ ackSig hAckSig
  have hRecvOk :
      receiverChecks SSender senderKeys.1 recvSt ⟨vNext, recvSt.localCtxHash, nonce, propSig⟩ =
        true :=
    (receiverChecks_eq_true_iff SSender senderKeys.1 recvSt _).mpr
      ⟨hmono, rfl, hfreshR, hVerProp⟩
  have hSendOk :
      senderAckChecks SRecv recvKeys.1 sendSt vNext nonce ackSig = true :=
    (senderAckChecks_eq_true_iff SRecv recvKeys.1 sendSt vNext nonce ackSig).mpr
      ⟨by omega, hfreshS, hVerAck⟩
  refine ⟨hRecvOk, hSendOk, ?_, ?_⟩ <;>
    simp [atomicTransitionStep, hRecvOk, hSendOk, hsync, hctx]

/-! ### Computational EUF-CMA Reductions Against Uniform Strict Oracle-PPT Adversaries -/

/-- Adaptive oracle adversary outputting a candidate transition message tuple
`(proposedVersion, ctxHash, nonce, sig)` with oracle access to the honest signing oracle. -/
abbrev TransitionAdversary : Type :=
  ℕ → List Bool → WordOracleComp Unit (ℕ × List Bool × List Bool × List Bool)

/-- Adaptive oracle adversary outputting a candidate confirmation tuple
`(proposedVersion, ctxHash, nonce, ackSig)` with oracle access to the receiver's signing oracle. -/
abbrev AckAdversary : Type :=
  ℕ → List Bool → WordOracleComp Unit (ℕ × List Bool × List Bool × List Bool)

/-- Helper invariant: every message logged by `SignatureScheme.signingOracleOn adm sign sk`
satisfies `adm q = true` whenever the initial log satisfies it. -/
private theorem all_adm_of_mem_support_run_signingOracleOn {β : Type}
    (adm : List Bool → Bool) (sign : List Bool → List Bool → ProbComp (List Bool))
    (sk : List Bool) (prog : WordOracleComp Unit β)
    (init : List (List Bool)) (hinit : ∀ q ∈ init, adm q = true)
    {out : β} {queried : List (List Bool)}
    (hmem : (out, queried) ∈ (ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
        (SignatureScheme.signingOracleOn adm sign sk)) prog).run init)).support) :
    ∀ q ∈ queried, adm q = true := by
  rw [ProbOracleComp.eval_run_interpret_eq_runWith] at hmem
  refine ProbOracleComp.runWith_invariant
    (fun q s => ProbComp.eval (SignatureScheme.signingOracleOn adm sign sk q s))
    (fun s => ∀ q ∈ s, adm q = true) ?_ prog init hinit out queried hmem
  intro ⟨⟨⟩, req⟩ s hs a s' hstep
  rw [SignatureScheme.signingOracleOn] at hstep
  split_ifs at hstep with hadm
  · simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at hstep
    obtain ⟨_, _, heq⟩ := hstep
    cases heq
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact hadm
    · exact hs q hq'
  · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hstep
    exact (Prod.mk.inj hstep).2 ▸ hs

/-- Downgrade-attack experiment for Algorithm 2 (`main.tex:925-927, 1438-1464`):
samples a sender key pair `(pk, sk) ← S.keyGen n`, runs the adaptive adversary against the honest
sender's signing oracle restricted to `policy n`, and accepts iff the receiver accepts a transition
to some version `v < vTarget n` (below the negotiated target version `v_{t+1}`). -/
def downgradeGame (S : WordSignatureScheme) (vCur vTarget : ℕ → ℕ)
    (ctxHash : ℕ → List Bool) (usedNonces : ℕ → List (List Bool))
    (policy : ℕ → List Bool → Bool) (adversary : TransitionAdversary) (n : ℕ) : ProbComp Bool := do
  let keys ← S.keyGen n
  let out ← (OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
      (SignatureScheme.signingOracleOn (policy n) S.sign keys.2)) (adversary n keys.1)).run []
  let msg := TransitionMessage.ofTuple out.1
  let st : EndpointState := ⟨vCur n, ctxHash n, usedNonces n⟩
  return receiverChecks S keys.1 st msg && decide (msg.proposedVersion < vTarget n)

/-- Postprocessing map converting a transition adversary's output `(v, h, nonce, sig)` into a
raw EUF-CMA forgery candidate `(encodeProposal v h nonce, sig)`. -/
private def proposalToForgery (t : ℕ × List Bool × List Bool × List Bool) :
    List Bool × List Bool :=
  (encodeProposal t.1 t.2.1 t.2.2.1, t.2.2.2)

private theorem computableInPolyTime_proposalToForgery :
    ComputableInPolyTime proposalToForgery encTransitionMessage (encPair encBits encBits) := by
  have hVer : ComputableInPolyTime
      (fun t : ℕ × List Bool × List Bool × List Bool => t.1) encTransitionMessage encNat :=
    ComputableInPolyTime.fst encNat (encPair encBits (encPair encBits encBits))
  have hTail : ComputableInPolyTime
      (fun t : ℕ × List Bool × List Bool × List Bool => t.2)
      encTransitionMessage (encPair encBits (encPair encBits encBits)) :=
    ComputableInPolyTime.snd encNat (encPair encBits (encPair encBits encBits))
  have hCtx : ComputableInPolyTime
      (fun t : ℕ × List Bool × List Bool × List Bool => t.2.1) encTransitionMessage encBits :=
    hTail.fst'
  have hTail2 : ComputableInPolyTime
      (fun t : ℕ × List Bool × List Bool × List Bool => t.2.2)
      encTransitionMessage (encPair encBits encBits) :=
    hTail.snd'
  have hNonce : ComputableInPolyTime
      (fun t : ℕ × List Bool × List Bool × List Bool => t.2.2.1) encTransitionMessage encBits :=
    hTail2.fst'
  have hSig : ComputableInPolyTime
      (fun t : ℕ × List Bool × List Bool × List Bool => t.2.2.2) encTransitionMessage encBits :=
    hTail2.snd'
  have hPayload : ComputableInPolyTime
      (fun t : ℕ × List Bool × List Bool × List Bool => (false, t.1, t.2.1, t.2.2.1))
      encTransitionMessage encTransitionPayload :=
    (ComputableInPolyTime.const false).prod (hVer.prod (hCtx.prod hNonce))
  have hEnc : ComputableInPolyTime
      (fun t : ℕ × List Bool × List Bool × List Bool => encodeProposal t.1 t.2.1 t.2.2.1)
      encTransitionMessage encBits :=
    hPayload.encoding_comp
  exact hEnc.prod hSig

/-- Forger reduction translating any transition downgrade adversary into a `Cslib.Crypto.Forger`
against `S.eufCmaGame`. -/
private def downgradeForger (policy : ℕ → List Bool → Bool) (bound : ℕ → ℕ → ℕ)
    (adversary : TransitionAdversary) : Forger :=
  SignatureScheme.restrictQueries policy bound (fun n pk => proposalToForgery <$> adversary n pk)

private theorem isOraclePPT_downgradeForger {policy : ℕ → List Bool → Bool}
    (hpolicy : ComputableInPolyTime (fun p : ℕ × List Bool => policy p.1 p.2)
      (encPair encUnary encBits) encBool)
    {bound : ℕ → ℕ → ℕ}
    (hbound : ComputableInPolyTime (fun p : ℕ × ℕ => bound p.1 p.2)
      (encPair encUnary encUnary) encUnary)
    {adversary : TransitionAdversary} (hadversary : IsOraclePPT encTransitionMessage adversary) :
    IsOraclePPT (encPair encBits encBits) (downgradeForger policy bound adversary) := by
  refine SignatureScheme.isOraclePPT_restrictQueries hpolicy hbound ?_
  exact (hadversary.on.map computableInPolyTime_proposalToForgery).isOraclePPT

/-- **Theorem 5.2 (Monotonic Upgrade Security — Computational No-Downgrade Reduction,
`main.tex:925-927, 1438-1464`)**:
suppose `S` is an EUF-CMA-secure `WordSignatureScheme` and the honest sender's polynomial-time
signing policy `policy` never signs a fresh downgrade proposal `encodeProposal v (ctxHash n) nonce`
with `v < vTarget n` and `nonce ∉ usedNonces n`. Then for every uniform strict oracle-PPT
adversary `adversary`, the probability of inducing the receiver to accept any transition to
`v < vTarget n` is `Negligible`. -/
theorem monotonic_upgrade_no_downgrade_negligible {S : WordSignatureScheme} (hEUF : S.EUFCMA)
    {vCur vTarget : ℕ → ℕ} {ctxHash : ℕ → List Bool} {usedNonces : ℕ → List (List Bool)}
    {policy : ℕ → List Bool → Bool}
    (hpolicyPoly : ComputableInPolyTime (fun p : ℕ × List Bool => policy p.1 p.2)
      (encPair encUnary encBits) encBool)
    (hpolicySafe : ∀ n v nonce, v < vTarget n → nonce ∉ usedNonces n →
      policy n (encodeProposal v (ctxHash n) nonce) = false)
    (adversary : TransitionAdversary) (hadversary : IsOraclePPT encTransitionMessage adversary) :
    Negligible (fun n => Game.succProbability (ProbComp.eval
      (downgradeGame S vCur vTarget ctxHash usedNonces policy adversary n))) := by
  obtain ⟨bound, hboundPoly, hbound⟩ := S.toSignatureScheme.exists_sign_length_bound
  have hforgerPPT := isOraclePPT_downgradeForger hpolicyPoly hboundPoly hadversary
  refine negligible_of_le (hEUF.negligible _ hforgerPPT) fun n => ?_
  apply Game.succProbability_mono
  simp only [downgradeGame, WordSignatureScheme.eufCmaGame, downgradeForger,
    ProbComp.eval_bind, ProbComp.eval_pure]
  refine PMF.bind_apply_mono_on_support _ _ fun keys hkeys => ?_
  have hrun := SignatureScheme.run_restrictQueries_eq_signingOracleOn policy S.sign bound n
    keys.1 keys.2 (hbound n keys hkeys) (fun n pk => proposalToForgery <$> adversary n pk)
  rw [show S.signingOracle keys.2 = SignatureScheme.signingOracleOf S.sign keys.2 from rfl, hrun]
  rw [OracleComp.interpret_map, StateT.run_map, ProbComp.eval_map, PMF.bind_map]
  refine PMF.bind_apply_mono_on_support _ _ fun ⟨t, queried⟩ hmem => ?_
  dsimp only [proposalToForgery]
  cases hwin :
      (receiverChecks S keys.1 ⟨vCur n, ctxHash n, usedNonces n⟩ (TransitionMessage.ofTuple t) &&
        decide ((TransitionMessage.ofTuple t).proposedVersion < vTarget n))
  · simp
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hwin
    rcases hwin with ⟨hchk, hlt⟩
    rcases (receiverChecks_eq_true_iff S keys.1 ⟨vCur n, ctxHash n, usedNonces n⟩
      (TransitionMessage.ofTuple t)).mp hchk with ⟨-, hctxEq, hfresh, hver⟩
    dsimp only [TransitionMessage.ofTuple] at hlt hctxEq hfresh hver
    have hnotQueried : encodeProposal t.1 t.2.1 t.2.2.1 ∉ queried := by
      intro hin
      have hadm : policy n (encodeProposal t.1 t.2.1 t.2.2.1) = true :=
        all_adm_of_mem_support_run_signingOracleOn (policy n) S.sign keys.2
          (adversary n keys.1) [] (by simp) hmem _ hin
      rw [hctxEq] at hadm
      have hfalse := hpolicySafe n t.1 t.2.2.1 hlt hfresh
      exact Bool.false_ne_true (hfalse.symm.trans hadm)
    simp [hnotQueried, hver]

/-- Forged-confirmation experiment for Algorithm 2 (`main.tex:859, 1454-1457`):
samples a receiver key pair `(pk, sk) ← SRecv.keyGen n`, runs the adaptive adversary against the
receiver's signing oracle restricted to `policyAck n`, and accepts iff the sender accepts a
confirmation acknowledgment for a transition `(v, ctxHash n, nonce)` that the receiver's policy
never authorized. -/
def forgedAckGame (SRecv : WordSignatureScheme) (vCur : ℕ → ℕ)
    (ctxHash : ℕ → List Bool) (usedNonces : ℕ → List (List Bool))
    (policyAck : ℕ → List Bool → Bool) (adversary : AckAdversary) (n : ℕ) : ProbComp Bool := do
  let keys ← SRecv.keyGen n
  let out ← (OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
      (SignatureScheme.signingOracleOn (policyAck n) SRecv.sign keys.2))
    (adversary n keys.1)).run []
  let st : EndpointState := ⟨vCur n, ctxHash n, usedNonces n⟩
  return senderAckChecks SRecv keys.1 st out.1.1 out.1.2.2.1 out.1.2.2.2 &&
    !policyAck n (encodeAck out.1.1 (ctxHash n) out.1.2.2.1)

private def ackToForgery (ctxHash : ℕ → List Bool)
    (p : (ℕ × List Bool) × (ℕ × List Bool × List Bool × List Bool)) :
    List Bool × List Bool :=
  (encodeAck p.2.1 (ctxHash p.1.1) p.2.2.2.1, p.2.2.2.2)

private theorem computableInPolyTime_ackToForgery {ctxHash : ℕ → List Bool}
    (hctxPoly : ComputableInPolyTime ctxHash encUnary encBits) :
    ComputableInPolyTime (ackToForgery ctxHash)
      (encPair (encPair encUnary encBits) encTransitionMessage) (encPair encBits encBits) := by
  have hCaller := ComputableInPolyTime.fst (encPair encUnary encBits) encTransitionMessage
  have hMsg := ComputableInPolyTime.snd (encPair encUnary encBits) encTransitionMessage
  have hN : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × (ℕ × List Bool × List Bool × List Bool) => p.1.1)
      (encPair (encPair encUnary encBits) encTransitionMessage) encUnary := hCaller.fst'
  have hCtx : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × (ℕ × List Bool × List Bool × List Bool) => ctxHash p.1.1)
      (encPair (encPair encUnary encBits) encTransitionMessage) encBits := hctxPoly.comp' hN
  have hVer : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × (ℕ × List Bool × List Bool × List Bool) => p.2.1)
      (encPair (encPair encUnary encBits) encTransitionMessage) encNat := hMsg.fst'
  have hNonce : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × (ℕ × List Bool × List Bool × List Bool) => p.2.2.2.1)
      (encPair (encPair encUnary encBits) encTransitionMessage) encBits := hMsg.snd'.snd'.fst'
  have hSig : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × (ℕ × List Bool × List Bool × List Bool) => p.2.2.2.2)
      (encPair (encPair encUnary encBits) encTransitionMessage) encBits := hMsg.snd'.snd'.snd'
  have hPayload : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × (ℕ × List Bool × List Bool × List Bool) =>
        (true, p.2.1, ctxHash p.1.1, p.2.2.2.1))
      (encPair (encPair encUnary encBits) encTransitionMessage) encTransitionPayload :=
    (ComputableInPolyTime.const true).prod (hVer.prod (hCtx.prod hNonce))
  exact hPayload.encoding_comp.prod hSig

private def ackForger (ctxHash : ℕ → List Bool) (policyAck : ℕ → List Bool → Bool)
    (bound : ℕ → ℕ → ℕ) (adversary : AckAdversary) : Forger :=
  SignatureScheme.restrictQueries policyAck bound
    (fun n pk => (fun t => ackToForgery ctxHash ((n, pk), t)) <$> adversary n pk)

private theorem isOraclePPT_ackForger {ctxHash : ℕ → List Bool}
    (hctxPoly : ComputableInPolyTime ctxHash encUnary encBits)
    {policyAck : ℕ → List Bool → Bool}
    (hpolicy : ComputableInPolyTime (fun p : ℕ × List Bool => policyAck p.1 p.2)
      (encPair encUnary encBits) encBool)
    {bound : ℕ → ℕ → ℕ}
    (hbound : ComputableInPolyTime (fun p : ℕ × ℕ => bound p.1 p.2)
      (encPair encUnary encUnary) encUnary)
    {adversary : AckAdversary} (hadversary : IsOraclePPT encTransitionMessage adversary) :
    IsOraclePPT (encPair encBits encBits) (ackForger ctxHash policyAck bound adversary) := by
  refine SignatureScheme.isOraclePPT_restrictQueries hpolicy hbound ?_
  exact (hadversary.on.map_with (computableInPolyTime_ackToForgery hctxPoly)).isOraclePPT

/-- **Peer-Authenticated Confirmation Reduction** (`main.tex:859, 1454-1457`):
under an EUF-CMA-secure receiver signature scheme `SRecv`, no uniform strict oracle-PPT adversary
can cause the sender to accept a confirmation acknowledgment for a transition that the receiver
never authorized, except with `Negligible` probability. -/
theorem no_forged_ack_negligible {SRecv : WordSignatureScheme} (hEUF : SRecv.EUFCMA)
    {vCur : ℕ → ℕ} {ctxHash : ℕ → List Bool} {usedNonces : ℕ → List (List Bool)}
    (hctxPoly : ComputableInPolyTime ctxHash encUnary encBits)
    {policyAck : ℕ → List Bool → Bool}
    (hpolicyPoly : ComputableInPolyTime (fun p : ℕ × List Bool => policyAck p.1 p.2)
      (encPair encUnary encBits) encBool)
    (adversary : AckAdversary) (hadversary : IsOraclePPT encTransitionMessage adversary) :
    Negligible (fun n => Game.succProbability (ProbComp.eval
      (forgedAckGame SRecv vCur ctxHash usedNonces policyAck adversary n))) := by
  obtain ⟨bound, hboundPoly, hbound⟩ := SRecv.toSignatureScheme.exists_sign_length_bound
  have hforgerPPT := isOraclePPT_ackForger hctxPoly hpolicyPoly hboundPoly hadversary
  refine negligible_of_le (hEUF.negligible _ hforgerPPT) fun n => ?_
  apply Game.succProbability_mono
  simp only [forgedAckGame, WordSignatureScheme.eufCmaGame, ackForger,
    ProbComp.eval_bind, ProbComp.eval_pure]
  refine PMF.bind_apply_mono_on_support _ _ fun keys hkeys => ?_
  have hrun := SignatureScheme.run_restrictQueries_eq_signingOracleOn policyAck SRecv.sign bound n
    keys.1 keys.2 (hbound n keys hkeys)
    (fun n pk => (fun t => ackToForgery ctxHash ((n, pk), t)) <$> adversary n pk)
  rw [show SRecv.signingOracle keys.2 = SignatureScheme.signingOracleOf SRecv.sign keys.2 from rfl,
    hrun]
  rw [OracleComp.interpret_map, StateT.run_map, ProbComp.eval_map, PMF.bind_map]
  refine PMF.bind_apply_mono_on_support _ _ fun ⟨t, queried⟩ hmem => ?_
  dsimp only [ackToForgery]
  by_cases hwin :
      (senderAckChecks SRecv keys.1 ⟨vCur n, ctxHash n, usedNonces n⟩ t.1 t.2.2.1 t.2.2.2 &&
        !policyAck n (encodeAck t.1 (ctxHash n) t.2.2.1)) = true
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hwin
    rcases hwin with ⟨hchk, hnotAdm⟩
    rcases (senderAckChecks_eq_true_iff SRecv keys.1 ⟨vCur n, ctxHash n, usedNonces n⟩
      t.1 t.2.2.1 t.2.2.2).mp hchk with ⟨-, -, hver⟩
    dsimp only at hver
    have hnotQueried : encodeAck t.1 (ctxHash n) t.2.2.1 ∉ queried := by
      intro hin
      have hadm : policyAck n (encodeAck t.1 (ctxHash n) t.2.2.1) = true :=
        all_adm_of_mem_support_run_signingOracleOn (policyAck n) SRecv.sign keys.2
          (adversary n keys.1) [] (by simp) hmem _ hin
      exact Bool.false_ne_true (hnotAdm.symm.trans hadm)
    simp [hchk, hnotAdm, hnotQueried, hver]
  · simp only [Bool.not_eq_true] at hwin
    rw [hwin]
    simp

/-- **Theorem 5.2 (Monotonic Upgrade Security under Atomic Two-Phase Commit, `main.tex:925-927`,
Algorithm 2 `main.tex:838-863`)**:
combines all four guarantees of the atomic two-phase protocol:
(1) exact endpoint synchronization (`res.1.currentVersion = res.2.currentVersion`),
(2) unconditional monotonicity (`v' ≥ v_t` even against unbounded adversaries),
(3) negligible PPT downgrade probability below `v_{t+1}` under `SSender.EUFCMA`, and
(4) negligible PPT forged-confirmation probability under `SRecv.EUFCMA`. -/
theorem atomic_monotonic_upgrade_security {SSender SRecv : WordSignatureScheme}
    (hEUFSender : SSender.EUFCMA) (hEUFRecv : SRecv.EUFCMA)
    {vCur vTarget : ℕ → ℕ} {ctxHash : ℕ → List Bool} {usedNonces : ℕ → List (List Bool)}
    (hctxPoly : ComputableInPolyTime ctxHash encUnary encBits)
    {policySend policyAck : ℕ → List Bool → Bool}
    (hpolicySendPoly : ComputableInPolyTime (fun p : ℕ × List Bool => policySend p.1 p.2)
      (encPair encUnary encBits) encBool)
    (hpolicySendSafe : ∀ n v nonce, v < vTarget n → nonce ∉ usedNonces n →
      policySend n (encodeProposal v (ctxHash n) nonce) = false)
    (hpolicyAckPoly : ComputableInPolyTime (fun p : ℕ × List Bool => policyAck p.1 p.2)
      (encPair encUnary encBits) encBool) :
    (∀ senderPk recvPk sendSt recvSt msg ackSig,
      sendSt.currentVersion = recvSt.currentVersion →
      let res := atomicTransitionStep SSender SRecv senderPk recvPk sendSt recvSt msg ackSig
      res.1.currentVersion = res.2.currentVersion ∧
        sendSt.currentVersion ≤ res.1.currentVersion) ∧
    (∀ adv : TransitionAdversary, IsOraclePPT encTransitionMessage adv →
      Negligible (fun n => Game.succProbability (ProbComp.eval
        (downgradeGame SSender vCur vTarget ctxHash usedNonces policySend adv n)))) ∧
    (∀ adv : AckAdversary, IsOraclePPT encTransitionMessage adv →
      Negligible (fun n => Game.succProbability (ProbComp.eval
        (forgedAckGame SRecv vCur ctxHash usedNonces policyAck adv n)))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro senderPk recvPk sendSt recvSt msg ackSig hsync
    have h := atomicTransitionStep_synchronized SSender SRecv senderPk recvPk
      sendSt recvSt msg ackSig hsync
    exact ⟨h.1, h.2.1⟩
  · intro adv hadv
    exact monotonic_upgrade_no_downgrade_negligible hEUFSender hpolicySendPoly hpolicySendSafe
      adv hadv
  · intro adv hadv
    exact no_forged_ack_negligible hEUFRecv hctxPoly hpolicyAckPoly adv hadv

/-- Context-hash collision resistance (`main.tex:847, 853`): when the contextual hash `H` is a
`Cslib.Crypto.HashFamily`, no uniform strict PPT adversary can produce two distinct encoded
contexts colliding under `H` except with `Negligible` probability. -/
theorem context_hash_collision_negligible {H : List Bool → List Bool → List Bool}
    (hH : HashFamily H) (adversary : CollisionFinder)
    (hPPT : IsPPT (encPair encBits encBits) adversary) :
    Negligible (fun n => Game.succProbability (ProbComp.eval
      (collisionGame H (fun _ _ => true) adversary n))) :=
  hH.collisionResistant.negligible adversary hPPT

/-! ### Concrete Polynomial-Time Honest Signing Policy (Non-Vacuity Witness) -/

/-- List-membership signing policy parameterized by an authorized list of bit-string messages
`authorizedMsgs n`. -/
def listSigningPolicy (authorizedMsgs : ℕ → List (List Bool)) (n : ℕ) (raw : List Bool) : Bool :=
  (authorizedMsgs n).contains raw

/-- Unconditional non-vacuity witness showing that the polynomial-time and safety hypotheses of
`monotonic_upgrade_no_downgrade_negligible` and `atomic_monotonic_upgrade_security` are jointly
inhabited on concrete multi-epoch upgrade data (`v_t = 1 < v_{t+1} = 2`, historical stale nonce
in `usedNonces`, and current honest upgrade proposal in the authorized signing log). -/
theorem transition_policy_nonvacuity :
    ∃ (vCur vTarget : ℕ → ℕ) (ctxHash : ℕ → List Bool) (usedNonces : ℕ → List (List Bool))
      (policySend policyAck : ℕ → List Bool → Bool),
      (∀ n, vCur n < vTarget n) ∧
      ComputableInPolyTime ctxHash encUnary encBits ∧
      ComputableInPolyTime (fun p : ℕ × List Bool => policySend p.1 p.2)
        (encPair encUnary encBits) encBool ∧
      ComputableInPolyTime (fun p : ℕ × List Bool => policyAck p.1 p.2)
        (encPair encUnary encBits) encBool ∧
      (∀ n v nonce, v < vTarget n → nonce ∉ usedNonces n →
        policySend n (encodeProposal v (ctxHash n) nonce) = false) ∧
      (∀ n, policySend n (encodeProposal (vTarget n) (ctxHash n) [true]) = true) ∧
      (∀ n, policySend n (encodeProposal (vCur n) (ctxHash n) [false]) = true) := by
  let vCur : ℕ → ℕ := fun _ => 1
  let vTarget : ℕ → ℕ := fun _ => 2
  let ctxHash : ℕ → List Bool := fun _ => [true, false, true]
  let usedNonces : ℕ → List (List Bool) := fun _ => [[false]]
  let authSend : ℕ → List (List Bool) := fun _ =>
    [encodeProposal 2 [true, false, true] [true],
     encodeProposal 1 [true, false, true] [false]]
  let authAck : ℕ → List (List Bool) := fun _ =>
    [encodeAck 2 [true, false, true] [true]]
  let policySend := listSigningPolicy authSend
  let policyAck := listSigningPolicy authAck
  have hSendPoly : ComputableInPolyTime (fun p : ℕ × List Bool => policySend p.1 p.2)
      (encPair encUnary encBits) encBool := by
    have hList : ComputableInPolyTime
        (fun p : ℕ × List Bool => authSend p.1) (encPair encUnary encBits) (encList encBits) :=
      ComputableInPolyTime.const _
    have hVal : ComputableInPolyTime
        (fun p : ℕ × List Bool => p.2) (encPair encUnary encBits) encBits :=
      ComputableInPolyTime.snd encUnary encBits
    exact ComputableInPolyTime.contains hList hVal
  have hAckPoly : ComputableInPolyTime (fun p : ℕ × List Bool => policyAck p.1 p.2)
      (encPair encUnary encBits) encBool := by
    have hList : ComputableInPolyTime
        (fun p : ℕ × List Bool => authAck p.1) (encPair encUnary encBits) (encList encBits) :=
      ComputableInPolyTime.const _
    have hVal : ComputableInPolyTime
        (fun p : ℕ × List Bool => p.2) (encPair encUnary encBits) encBits :=
      ComputableInPolyTime.snd encUnary encBits
    exact ComputableInPolyTime.contains hList hVal
  refine ⟨vCur, vTarget, ctxHash, usedNonces, policySend, policyAck,
    fun _ => by simp only [vCur, vTarget]; omega, ComputableInPolyTime.const _, hSendPoly,
    hAckPoly, ?_, ?_, ?_⟩
  · intro n v nonce hlt hfresh
    have hnotMem : encodeProposal v (ctxHash n) nonce ∉ authSend n := by
      intro hmem
      simp only [authSend, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h2 | h1
      · have hinj := encodeProposal_injective h2
        have : v = 2 := hinj.1
        simp only [vTarget] at hlt
        omega
      · have hinj := encodeProposal_injective h1
        have : nonce = [false] := hinj.2.2
        exact hfresh (by simp [usedNonces, this])
    simp only [policySend, listSigningPolicy]
    cases h : (authSend n).contains (encodeProposal v (ctxHash n) nonce)
    · rfl
    · exact absurd (List.contains_iff_mem.mp h) hnotMem
  · intro n
    simp [policySend, listSigningPolicy, authSend, vTarget, ctxHash]
  · intro n
    simp [policySend, listSigningPolicy, authSend, vCur, ctxHash]

/-! ### Asynchronous Message-Dropping Obstruction (Figure 2 & Two Generals' Theorem) -/

/-- Two-message asynchronous transition semantics of Figure 2 (`fig:pqc-transition`,
`main.tex:757-767`) under Table I's active network attacker (`main.tex:622`) controlled by delivery
bits `deliverPropose` (Vehicle -> RSU) and `deliverAck` (RSU -> Vehicle):
each endpoint updates its local version as soon as its own local verification succeeds. -/
def asyncFigure2Step (SSender SRecv : WordSignatureScheme) (senderPk receiverPk : List Bool)
    (sendSt recvSt : EndpointState) (msg : TransitionMessage) (ackSig : List Bool)
    (deliverPropose deliverAck : Bool) : EndpointState × EndpointState :=
  if deliverPropose && receiverChecks SSender senderPk recvSt msg then
    let recvSt' : EndpointState :=
      { recvSt with
        currentVersion := msg.proposedVersion
        usedNonces := msg.nonce :: recvSt.usedNonces }
    let sendSt' : EndpointState :=
      if deliverAck &&
          senderAckChecks SRecv receiverPk sendSt msg.proposedVersion msg.nonce ackSig then
        { sendSt with
          currentVersion := msg.proposedVersion
          usedNonces := msg.nonce :: sendSt.usedNonces }
      else
        sendSt
    (sendSt', recvSt')
  else
    (sendSt, recvSt)

/-- **Counterexample to asynchronous no-desynchronization in Figure 2** (`main.tex:757-767, 926`):
under Table I's active network attacker that forwards the valid signed proposal
(`deliverPropose = true`) and drops the signed confirmation `ACK OK` (`deliverAck = false`), the
receiver transitions to `v_{t+1}` while the sender reverts to `v_t < v_{t+1}`, causing endpoint
desynchronization with probability 1 on every valid upgrade `v_t < v_{t+1}` (although monotonicity
`v_t ≤ v_sender, v_receiver ≤ v_{t+1}` still holds). -/
theorem figure2_ack_drop_desynchronizes (SSender SRecv : WordSignatureScheme) (n : ℕ)
    {senderKeys recvKeys : List Bool × List Bool}
    (hSKeys : senderKeys ∈ (ProbComp.eval (SSender.keyGen n)).support)
    {sendSt recvSt : EndpointState} {vNext : ℕ} {nonce propSig ackSig : List Bool}
    (hsync : sendSt.currentVersion = recvSt.currentVersion)
    (hlt : recvSt.currentVersion < vNext)
    (hfreshR : nonce ∉ recvSt.usedNonces)
    (hPropSig : propSig ∈
      (ProbComp.eval
        (SSender.sign senderKeys.2 (encodeProposal vNext recvSt.localCtxHash nonce))).support) :
    let msg : TransitionMessage := ⟨vNext, recvSt.localCtxHash, nonce, propSig⟩
    let res := asyncFigure2Step SSender SRecv senderKeys.1 recvKeys.1
      sendSt recvSt msg ackSig true false
    res.1.currentVersion = sendSt.currentVersion ∧
      res.2.currentVersion = vNext ∧
      res.1.currentVersion ≠ res.2.currentVersion := by
  have hVerProp :
      SSender.verify senderKeys.1 (encodeProposal vNext recvSt.localCtxHash nonce) propSig = true :=
    SSender.verify_sign n senderKeys.1 senderKeys.2 hSKeys _ propSig hPropSig
  have hRecvOk :
      receiverChecks SSender senderKeys.1 recvSt ⟨vNext, recvSt.localCtxHash, nonce, propSig⟩ =
        true :=
    (receiverChecks_eq_true_iff SSender senderKeys.1 recvSt _).mpr
      ⟨hlt.le, rfl, hfreshR, hVerProp⟩
  simp only [asyncFigure2Step, hRecvOk, Bool.and_self, ↓reduceIte, Bool.false_and,
    Bool.false_eq_true, true_and]
  omega

/-- Even under arbitrary message drops in `asyncFigure2Step`, neither endpoint ever rolls back below
its starting version `v_t`. -/
theorem asyncFigure2Step_monotonic (SSender SRecv : WordSignatureScheme)
    (senderPk receiverPk : List Bool) (sendSt recvSt : EndpointState)
    (msg : TransitionMessage) (ackSig : List Bool) (deliverPropose deliverAck : Bool) :
    let res := asyncFigure2Step SSender SRecv senderPk receiverPk sendSt recvSt msg ackSig
      deliverPropose deliverAck
    sendSt.currentVersion ≤ res.1.currentVersion ∧
      recvSt.currentVersion ≤ res.2.currentVersion := by
  dsimp only [asyncFigure2Step]
  split_ifs with h1 h2
  · simp only [Bool.and_eq_true] at h1 h2
    have hleR := ((receiverChecks_eq_true_iff SSender senderPk recvSt msg).mp h1.2).1
    have hleS := ((senderAckChecks_eq_true_iff SRecv receiverPk sendSt
      msg.proposedVersion msg.nonce ackSig).mp h2.2).1
    exact ⟨hleS, hleR⟩
  · simp only [Bool.and_eq_true] at h1
    have hleR := ((receiverChecks_eq_true_iff SSender senderPk recvSt msg).mp h1.2).1
    exact ⟨le_rfl, hleR⟩
  · exact ⟨le_rfl, le_rfl⟩

/-- Finite-round deterministic two-party alternating message-passing protocol over a
message-dropping channel (even rounds `0, 2, ...` are sent from sender to receiver; odd rounds
`1, 3, ...` are sent from receiver to sender). A delivery schedule `sched : Fin R → Bool` chooses
for each round whether the in-flight message is delivered (`true`) or dropped (`false`). -/
structure TwoPartyProtocol (R : ℕ) (Msg : Type*) where
  /-- Message emitted by the active speaker in round `r` as a function of its history of received
  messages up to round `r`. -/
  sendMsg : (r : Fin R) → List (Option Msg) → Msg
  /-- Final PQC version chosen by the sender from its received message trace. -/
  decideSender : List (Option Msg) → ℕ
  /-- Final PQC version chosen by the receiver from its received message trace. -/
  decideReceiver : List (Option Msg) → ℕ

/-- Run the first `k` rounds (`k ≤ R`) of a `TwoPartyProtocol` under delivery schedule `sched`,
returning `(senderInbox, receiverInbox)` where each inbox records the sequence of `Option Msg`
arrivals seen by that endpoint. -/
def TwoPartyProtocol.runPrefix {R : ℕ} {Msg : Type*} (P : TwoPartyProtocol R Msg)
    (sched : Fin R → Bool) : (k : ℕ) → k ≤ R → List (Option Msg) × List (Option Msg)
  | 0, _ => ([], [])
  | k + 1, hk =>
    let prev := P.runPrefix sched k (Nat.le_of_succ_le hk)
    let r : Fin R := ⟨k, hk⟩
    if k % 2 = 0 then
      let m := P.sendMsg r prev.1
      let delivered := if sched r then some m else none
      (prev.1, prev.2 ++ [delivered])
    else
      let m := P.sendMsg r prev.2
      let delivered := if sched r then some m else none
      (prev.1 ++ [delivered], prev.2)

/-- Final `(senderVersion, receiverVersion)` produced by `P` under delivery schedule `sched`. -/
def TwoPartyProtocol.outcome {R : ℕ} {Msg : Type*} (P : TwoPartyProtocol R Msg)
    (sched : Fin R → Bool) : ℕ × ℕ :=
  let views := P.runPrefix sched R le_rfl
  (P.decideSender views.1, P.decideReceiver views.2)

/-- Prefix delivery schedule delivering the first `m` rounds (`r < m`) and dropping all subsequent
rounds (`r ≥ m`). -/
private def prefixSched (R m : ℕ) : Fin R → Bool :=
  fun r => decide (r.val < m)

private theorem runPrefix_congr {R : ℕ} {Msg : Type*} (P : TwoPartyProtocol R Msg)
    {s₁ s₂ : Fin R → Bool} :
    ∀ (k : ℕ) (hk : k ≤ R), (∀ r : Fin R, r.val < k → s₁ r = s₂ r) →
      P.runPrefix s₁ k hk = P.runPrefix s₂ k hk := by
  intro k
  induction k with
  | zero =>
    intro _ _
    rfl
  | succ j ih =>
    intro hj hagree
    have hprev : P.runPrefix s₁ j (Nat.le_of_succ_le hj) =
        P.runPrefix s₂ j (Nat.le_of_succ_le hj) :=
      ih (Nat.le_of_succ_le hj) fun r hr => hagree r (Nat.lt_succ_of_lt hr)
    have hlast : s₁ ⟨j, hj⟩ = s₂ ⟨j, hj⟩ := hagree ⟨j, hj⟩ (Nat.lt_succ_self j)
    simp only [TwoPartyProtocol.runPrefix, hprev, hlast]

private theorem runPrefix_drop_sender_eq {R : ℕ} {Msg : Type*} (P : TwoPartyProtocol R Msg)
    {m : ℕ} (heven : m % 2 = 0) :
    ∀ (k : ℕ) (hk : k ≤ R) (_ : m ≤ k),
      (P.runPrefix (prefixSched R (m + 1)) k hk).1 =
        (P.runPrefix (prefixSched R m) k hk).1 := by
  intro k
  induction k with
  | zero =>
    intro _ hm
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
    subst hm0
    rfl
  | succ j ih =>
    intro hj hm
    by_cases hmeq : m = j + 1
    · subst hmeq
      have heq : P.runPrefix (prefixSched R (j + 1 + 1)) (j + 1) hj =
          P.runPrefix (prefixSched R (j + 1)) (j + 1) hj :=
        runPrefix_congr P (j + 1) hj fun r hr => by
          dsimp only [prefixSched]
          rw [decide_eq_true (Nat.lt_succ_of_lt hr), decide_eq_true hr]
      exact congrArg Prod.fst heq
    · by_cases hjm : j = m
      · subst hjm
        have hprev : P.runPrefix (prefixSched R (j + 1)) j (Nat.le_of_succ_le hj) =
            P.runPrefix (prefixSched R j) j (Nat.le_of_succ_le hj) := by
          refine runPrefix_congr P j (Nat.le_of_succ_le hj) fun r hr => ?_
          simp [prefixSched, hr, Nat.lt_succ_of_lt hr]
        simp only [TwoPartyProtocol.runPrefix, heven, ↓reduceIte, hprev]
      · have hmj : m ≤ j := by omega
        have hih := ih (Nat.le_of_succ_le hj) hmj
        have hdrop1 : prefixSched R (m + 1) ⟨j, hj⟩ = false := by
          simp only [prefixSched, decide_eq_false_iff_not, not_lt]
          omega
        have hdrop2 : prefixSched R m ⟨j, hj⟩ = false := by
          simp only [prefixSched, decide_eq_false_iff_not, not_lt]
          omega
        by_cases hjEven : j % 2 = 0
        · simp only [TwoPartyProtocol.runPrefix, hjEven, ↓reduceIte, hih]
        · simp only [TwoPartyProtocol.runPrefix, hjEven, ↓reduceIte, hdrop1, hdrop2,
            Bool.false_eq_true, hih]

private theorem runPrefix_drop_receiver_eq {R : ℕ} {Msg : Type*} (P : TwoPartyProtocol R Msg)
    {m : ℕ} (hodd : m % 2 ≠ 0) :
    ∀ (k : ℕ) (hk : k ≤ R) (_ : m ≤ k),
      (P.runPrefix (prefixSched R (m + 1)) k hk).2 =
        (P.runPrefix (prefixSched R m) k hk).2 := by
  intro k
  induction k with
  | zero =>
    intro _ hm
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
    subst hm0
    exact absurd rfl hodd
  | succ j ih =>
    intro hj hm
    by_cases hmeq : m = j + 1
    · subst hmeq
      have heq : P.runPrefix (prefixSched R (j + 1 + 1)) (j + 1) hj =
          P.runPrefix (prefixSched R (j + 1)) (j + 1) hj :=
        runPrefix_congr P (j + 1) hj fun r hr => by
          dsimp only [prefixSched]
          rw [decide_eq_true (Nat.lt_succ_of_lt hr), decide_eq_true hr]
      exact congrArg Prod.snd heq
    · by_cases hjm : j = m
      · subst hjm
        have hprev : P.runPrefix (prefixSched R (j + 1)) j (Nat.le_of_succ_le hj) =
            P.runPrefix (prefixSched R j) j (Nat.le_of_succ_le hj) := by
          refine runPrefix_congr P j (Nat.le_of_succ_le hj) fun r hr => ?_
          simp [prefixSched, hr, Nat.lt_succ_of_lt hr]
        simp only [TwoPartyProtocol.runPrefix, hodd, ↓reduceIte, hprev]
      · have hmj : m ≤ j := by omega
        have hih := ih (Nat.le_of_succ_le hj) hmj
        have hdrop1 : prefixSched R (m + 1) ⟨j, hj⟩ = false := by
          simp only [prefixSched, decide_eq_false_iff_not, not_lt]
          omega
        have hdrop2 : prefixSched R m ⟨j, hj⟩ = false := by
          simp only [prefixSched, decide_eq_false_iff_not, not_lt]
          omega
        by_cases hjEven : j % 2 = 0
        · simp only [TwoPartyProtocol.runPrefix, hjEven, ↓reduceIte, hdrop1, hdrop2,
            Bool.false_eq_true, hih]
        · simp only [TwoPartyProtocol.runPrefix, hjEven, ↓reduceIte, hih]

/-- **Two Generals' Obstruction for Asynchronous PQC Upgrades** (`main.tex:622, 926`):
for any finite-round deterministic two-party message-passing protocol `P` over a channel where an
adversary can drop messages, if uninterrupted delivery upgrades both endpoints to `vNext ≠ vCur`
while total message loss leaves both at `vCur`, then there exists a message-dropping schedule
`sched` that causes endpoint desynchronization (`(P.outcome sched).1 ≠ (P.outcome sched).2`). -/
theorem two_generals_no_sync_upgrade {R : ℕ} {Msg : Type*} (P : TwoPartyProtocol R Msg)
    {vCur vNext : ℕ} (hne : vNext ≠ vCur)
    (hZeroDrop : P.outcome (fun _ => false) = (vCur, vCur))
    (hAllDeliver : P.outcome (fun _ => true) = (vNext, vNext)) :
    ∃ sched : Fin R → Bool, (P.outcome sched).1 ≠ (P.outcome sched).2 := by
  by_contra hAllSync
  push Not at hAllSync
  have hInv : ∀ m ≤ R, P.outcome (prefixSched R m) = (vCur, vCur) := by
    intro m
    induction m with
    | zero =>
      intro _
      have h0 : prefixSched R 0 = fun _ => false := by
        funext r
        simp [prefixSched]
      rw [h0]
      exact hZeroDrop
    | succ j ih =>
      intro hj
      have hprev := ih (Nat.le_of_succ_le hj)
      have hsync := hAllSync (prefixSched R (j + 1))
      by_cases hjEven : j % 2 = 0
      · have hview := runPrefix_drop_sender_eq P hjEven R le_rfl (Nat.le_of_succ_le hj)
        have hS : (P.outcome (prefixSched R (j + 1))).1 = vCur := by
          have h1 : (P.outcome (prefixSched R (j + 1))).1 = (P.outcome (prefixSched R j)).1 := by
            simp only [TwoPartyProtocol.outcome, hview]
          rw [h1, hprev]
        have hR : (P.outcome (prefixSched R (j + 1))).2 = vCur := hsync.symm.trans hS
        exact Prod.ext hS hR
      · have hview := runPrefix_drop_receiver_eq P hjEven R le_rfl (Nat.le_of_succ_le hj)
        have hR : (P.outcome (prefixSched R (j + 1))).2 = vCur := by
          have h2 : (P.outcome (prefixSched R (j + 1))).2 = (P.outcome (prefixSched R j)).2 := by
            simp only [TwoPartyProtocol.outcome, hview]
          rw [h2, hprev]
        have hS : (P.outcome (prefixSched R (j + 1))).1 = vCur := hsync.trans hR
        exact Prod.ext hS hR
  have hFull : prefixSched R R = fun _ => true := by
    funext r
    simp [prefixSched, r.isLt]
  have hEq := hInv R le_rfl
  rw [hFull, hAllDeliver] at hEq
  exact hne (Prod.mk.inj hEq).1

/-- Unconditional non-vacuity witness showing that the hypotheses of
`two_generals_no_sync_upgrade` are jointly inhabited on a concrete 2-round propose/ACK protocol
`P : TwoPartyProtocol 2 Bool` with `vCur = 1 < vNext = 2`, establishing existence of a
message-dropping desynchronization schedule under standard Lean axioms. -/
theorem two_generals_nonvacuity :
    ∃ (P : TwoPartyProtocol 2 Bool) (vCur vNext : ℕ),
      vCur < vNext ∧
      vNext ≠ vCur ∧
      P.outcome (fun _ => false) = (vCur, vCur) ∧
      P.outcome (fun _ => true) = (vNext, vNext) ∧
      ∃ sched : Fin 2 → Bool, (P.outcome sched).1 ≠ (P.outcome sched).2 := by
  let P : TwoPartyProtocol 2 Bool :=
    { sendMsg := fun _ _ => true
      decideSender := fun inbox => if inbox.contains (some true) then 2 else 1
      decideReceiver := fun inbox => if inbox.contains (some true) then 2 else 1 }
  have hZeroDrop : P.outcome (fun _ => false) = (1, 1) := by
    simp [TwoPartyProtocol.outcome, TwoPartyProtocol.runPrefix, P]
  have hAllDeliver : P.outcome (fun _ => true) = (2, 2) := by
    simp [TwoPartyProtocol.outcome, TwoPartyProtocol.runPrefix, P]
  exact ⟨P, 1, 2, by omega, by omega, hZeroDrop, hAllDeliver,
    two_generals_no_sync_upgrade P (by omega) hZeroDrop hAllDeliver⟩

/-- Concrete equality-checking `WordSignatureScheme` witnessing completeness and polynomial-time
certificates for honest execution and Figure 2 asynchronous transition probes. -/
private def checkSigScheme : WordSignatureScheme where
  keyGen _ := pure ([], [])
  sign _ msg := pure msg
  verify _ msg sig := msg == sig
  keyGen_ppt := (ComputableInPolyTime.const ([], [])).isPPTOn
  sign_ppt := (ComputableInPolyTime.snd encBits encBits).isPPTOn
  verify_polyTime := by polytime
  verify_sign _ _ _ _ _ sig hsig := by
    simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hsig
    subst hsig
    simp

/-- Unconditional non-vacuity witness showing that `honest_upgrade_succeeds` (atomic two-phase
commit succeeds and synchronizes both endpoints at `vNext = 2`) and
`figure2_ack_drop_desynchronizes` (dropping `ACK OK` leaves sender at `v_t = 1` and receiver at
`v_{t+1} = 2`) are jointly inhabited on a concrete `WordSignatureScheme`. -/
theorem figure2_honest_nonvacuity :
    ∃ (S : WordSignatureScheme) (sendSt recvSt : EndpointState) (vNext : ℕ)
      (nonce propSig ackSig : List Bool),
      sendSt.currentVersion = recvSt.currentVersion ∧
      sendSt.localCtxHash = recvSt.localCtxHash ∧
      recvSt.currentVersion < vNext ∧
      nonce ∉ sendSt.usedNonces ∧
      nonce ∉ recvSt.usedNonces ∧
      (let msg : TransitionMessage := ⟨vNext, recvSt.localCtxHash, nonce, propSig⟩
       let resAtomic := atomicTransitionStep S S [] [] sendSt recvSt msg ackSig
       let resAsync := asyncFigure2Step S S [] [] sendSt recvSt msg ackSig true false
       resAtomic.1.currentVersion = vNext ∧
       resAtomic.2.currentVersion = vNext ∧
       resAsync.1.currentVersion = sendSt.currentVersion ∧
       resAsync.2.currentVersion = vNext ∧
       resAsync.1.currentVersion ≠ resAsync.2.currentVersion) := by
  let st : EndpointState := ⟨1, [true, false, true], [[false]]⟩
  have hKeys : ([], []) ∈ (ProbComp.eval (checkSigScheme.keyGen 0)).support := by
    simp [checkSigScheme]
  have hProp : encodeProposal 2 st.localCtxHash [true] ∈
      (ProbComp.eval (checkSigScheme.sign ([] : List Bool)
        (encodeProposal 2 st.localCtxHash [true]))).support := by
    simp [checkSigScheme]
  have hAck : encodeAck 2 st.localCtxHash [true] ∈
      (ProbComp.eval (checkSigScheme.sign ([] : List Bool)
        (encodeAck 2 st.localCtxHash [true]))).support := by
    simp [checkSigScheme]
  have hHon := honest_upgrade_succeeds checkSigScheme checkSigScheme 0 hKeys hKeys
    rfl rfl (show st.currentVersion ≤ 2 by simp [st])
    (by simp [st]) (by simp [st]) hProp hAck
  have hDrop := figure2_ack_drop_desynchronizes checkSigScheme checkSigScheme 0 hKeys
    (recvKeys := ([], [])) rfl (show st.currentVersion < 2 by simp [st]) (by simp [st]) hProp
    (ackSig := encodeAck 2 st.localCtxHash [true])
  exact ⟨checkSigScheme, st, st, 2, [true], _, _, rfl, rfl, by simp [st],
    by simp [st], by simp [st], hHon.2.2.1, hHon.2.2.2, hDrop.1, hDrop.2.1, hDrop.2.2⟩

end Papers.arxiv_2602_01342
