module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Figuera, "Notarized Agents:
   Receiver-Attested Confidential Receipts for AI Agent Actions", arXiv:2606.04193,
   https://arxiv.org/abs/2606.04193. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_04193.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary.Decode
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Interaction
import CslibFrontier.Probability.PMF.Bind

/-!
# Confidentiality of Receipt Contents (Claim 5.2)

Formalization of Claim 5.2 from Juan Figuera, "Notarized Agents: Receiver-Attested Confidential
Receipts for AI Agent Actions" (`arXiv:2606.04193`, Section 5.2, `main.tex:810–824`).

## Main definitions

* `PassiveLogObserver`, `PassiveLogObserver.IsPPT`, `logConfidentialityGame`: two-stage uniform
  strict PPT passive observer of the public transparency log that sees the owner's HPKE public key,
  the service's signing public key, and the full logged `SelloEnvelope` (unencrypted protected
  header, HPKE-sealed payload, and COSE\_Sign1 signature).
* `ActiveLogObserver`, `ActiveLogObserver.IsPPT`, `activeLogConfidentialityGame`: stronger active
  CCA2 observer with adaptive decryption-oracle access on arbitrary `(ct', aad')` pairs distinct
  from the challenge envelope.
* `observerToADCCA2`, `activeObserverToADCCA2`: zero-loss PPT reductions to
  `Cslib.Crypto.Encryption.WordINDCCA2AD`.

## Main results

* `claim_5_2_receipt_confidentiality`: Claim 5.2 (`main.tex:813–820`) — under `hpke.INDCCA2AD`
  (`WordINDCCA2AD`), no passive uniform strict PPT observer of the transparency log can
  distinguish logged Sello envelopes encrypting equal-length receipt bodies `body₀` vs `body₁`
  under the same protected header except with negligible advantage.
* `claim_5_2_active_cca2_confidentiality`: the same indistinguishability holds against active
  adaptive chosen-ciphertext observers.
* `protectedHeader_metadata_visible`: formalizes Section 5.2's explicit metadata-leakage remark
  (`main.tex:821–824`) that `kid`, `selloTokenRef`, and `selloLogUrl` remain readable from any
  logged `SelloEnvelope` without the owner's private key.
-/

public section

namespace Papers.arxiv_2606_04193

open Cslib Cslib.Crypto Cslib.Crypto.Encryption Cslib.Probability Turing.MultiTapeTM

/-! ### Total Decoders for Reduction State Packing -/

/-- Total polynomial-time decoder for `ProtectedHeader`. -/
def decProtectedHeader : Decoder encProtectedHeader :=
  let dTuple : Decoder encProtectedHeaderTuple :=
    Decoder.pair Decoder.intBin (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits
      (Decoder.pair Decoder.bits Decoder.bits)))
  dTuple.map protectedHeaderEquiv.symm protectedHeaderEquiv (fun _ => rfl) (fun _ => rfl)

/-- Encoding of the intermediate state `(svcSk, (hdr, observerState))` passed between Phase 1 and
Phase 2 of the HPKE IND-CCA2-AD reduction. -/
@[expose] def encPackedObserverState :
    List Bool × ProtectedHeader × List Bool ↪ List Bool :=
  encPair encBits (encPair encProtectedHeader encBits)

/-- Total polynomial-time decoder for `encPackedObserverState`. -/
def decPackedObserverState : Decoder encPackedObserverState :=
  Decoder.pair Decoder.bits (Decoder.pair decProtectedHeader Decoder.bits)

/-! ### Section 5.2 (Claim 5.2): Passive Transparency-Log Observer Confidentiality -/

/-- Encoding of the Phase 1 output `(((body₀, body₁), hdr), state)` of a log confidentiality
observer. -/
@[expose] def encLogObserverChoice :
    (((ReceiptBody × ReceiptBody) × ProtectedHeader) × List Bool) ↪ List Bool :=
  encPair (encPair (encPair encReceiptBody encReceiptBody) encProtectedHeader) encBits

/-- A passive observer of the public transparency log (Section 5.2, `main.tex:813–824`):
in Phase 1 it receives `(n, ownerPk, svcPk)` and outputs two candidate receipt bodies
`(body₀, body₁)`, a protected header `hdr`, and a saved state; in Phase 2 it receives the full
publicly logged `SelloEnvelope` (unencrypted `protectedHeader`, HPKE `encryptedPayload`, and
COSE\_Sign1 `signature`) and outputs a distinguishing bit. -/
structure PassiveLogObserver where
  /-- Phase 1: choose challenge receipt bodies `(body₀, body₁)`, header `hdr`, and saved state. -/
  choose : ℕ → List Bool → List Bool →
    ProbComp (((ReceiptBody × ReceiptBody) × ProtectedHeader) × List Bool)
  /-- Phase 2: given `(n, state, env)` for the logged `SelloEnvelope`, output a guess bit. -/
  guess : ℕ → List Bool → SelloEnvelope → ProbComp Bool

/-- Uniform strict PPT admissibility of both stages of a `PassiveLogObserver`. -/
structure PassiveLogObserver.IsPPT (obs : PassiveLogObserver) : Prop where
  /-- Phase 1 selection is uniformly strict PPT in `(n, ownerPk, svcPk)`. -/
  choose : IsPPTOn (encPair encUnary (encPair encBits encBits)) encLogObserverChoice
    (fun ⟨n, ownerPk, svcPk⟩ => obs.choose n ownerPk svcPk)
  /-- Phase 2 guessing is uniformly strict PPT in `(n, state, env)`. -/
  guess : IsPPTOn (encPair encUnary (encPair encBits encSelloEnvelope)) encBool
    (fun ⟨n, st, env⟩ => obs.guess n st env)

/-- Section 5.2 passive transparency-log confidentiality experiment:
samples owner HPKE key pair `(ownerPk, ownerSk)` and service signing key pair `(svcPk, svcSk)`,
runs `obs.choose n ownerPk svcPk` to obtain `((body₀, body₁), hdr)` and saved state `st`, checks
equal encoded body length `(encReceiptBody body₀).length == (encReceiptBody body₁).length`, seals
`body_bit` under `ownerPk` with AAD `encProtectedHeader hdr`, signs the sealed envelope with
`svcSk`, and returns `obs.guess n st env`. -/
def logConfidentialityGame (serviceSig : WordSignatureScheme) (hpke : HPKEScheme)
    (obs : PassiveLogObserver) (bit : Bool) (n : ℕ) : ProbComp Bool := do
  let ownerKeys ← hpke.keyGen n
  let svcKeys ← serviceSig.keyGen n
  let choice ← obs.choose n ownerKeys.1 svcKeys.1
  let ((body₀, body₁), hdr) := choice.1
  if (encReceiptBody body₀).length == (encReceiptBody body₁).length then
    let targetBody := if bit then body₁ else body₀
    let payload ← hpke.sealPayload n ownerKeys.1
      (encReceiptBody targetBody) (encProtectedHeader hdr)
    let sig ← serviceSig.sign svcKeys.2 (coseSigInput hdr payload)
    obs.guess n choice.2 ⟨hdr, payload, sig⟩
  else
    return false

/-- Zero-loss reduction from a `PassiveLogObserver` to a 0-query `WordADCCA2Adversary (List Bool)`
against the underlying HPKE scheme: simulates service key generation in Phase 1 and COSE\_Sign1
envelope signing in Phase 2. -/
def observerToADCCA2 (serviceSig : WordSignatureScheme) (obs : PassiveLogObserver) :
    WordADCCA2Adversary (List Bool) where
  choose n ownerPk :=
    ProbOracleComp.sample do
      let svcKeys ← serviceSig.keyGen n
      let choice ← obs.choose n ownerPk svcKeys.1
      let ((body₀, body₁), hdr) := choice.1
      let packed := encPackedObserverState (svcKeys.2, (hdr, choice.2))
      return (((encReceiptBody body₀, encReceiptBody body₁), encProtectedHeader hdr), packed)
  guess n packed ct :=
    ProbOracleComp.sample do
      let unpacked := decPackedObserverState.decode packed
      let svcSk := unpacked.1
      let hdr := unpacked.2.1
      let st := unpacked.2.2
      let sig ← serviceSig.sign svcSk (coseSigInput hdr ct)
      obs.guess n st ⟨hdr, ct, sig⟩

/-- `observerToADCCA2` preserves uniform strict PPT admissibility. -/
theorem isPPT_observerToADCCA2 (serviceSig : WordSignatureScheme) {obs : PassiveLogObserver}
    (hobs : obs.IsPPT) :
    (observerToADCCA2 serviceSig obs).IsPPT encBits where
  choose := by
    let In := ℕ × List Bool
    let encIn : In ↪ List Bool := encPair encUnary encBits
    let SvcK := List Bool × List Bool
    let encSvcK : SvcK ↪ List Bool := encPair encBits encBits
    let Mid := In × SvcK
    let encMid : Mid ↪ List Bool := encPair encIn encSvcK
    let Out := (((List Bool × List Bool) × List Bool) × List Bool)
    let encOut : Out ↪ List Bool :=
      encPair (encPair (encPair encBits encBits) encBits) encBits
    have hkey : IsPPTOn encIn encSvcK (fun p : In => serviceSig.keyGen p.1) :=
      serviceSig.isPPTOn_keyGen_comp (ComputableInPolyTime.fst encUnary encBits)
    have hchoose : IsPPTOn encMid encLogObserverChoice
        (fun p : Mid => obs.choose p.1.1 p.1.2 p.2.1) := by
      have hprep : ComputableInPolyTime (fun p : Mid => (p.1.1, p.1.2, p.2.1))
          encMid (encPair encUnary (encPair encBits encBits)) :=
        (ComputableInPolyTime.fst encIn encSvcK).fst'.prod
          ((ComputableInPolyTime.fst encIn encSvcK).snd'.prod
            (ComputableInPolyTime.snd encIn encSvcK).fst')
      exact hobs.choose.preprocess hprep
    let Post := Mid × (((ReceiptBody × ReceiptBody) × ProtectedHeader) × List Bool)
    let encPost : Post ↪ List Bool := encPair encMid encLogObserverChoice
    have hpost : ComputableInPolyTime
        (fun p : Post =>
          (((encReceiptBody p.2.1.1.1, encReceiptBody p.2.1.1.2),
            encProtectedHeader p.2.1.2),
          encPackedObserverState (p.1.2.2, (p.2.1.2, p.2.2))))
        encPost encOut := by
      have hChoice := ComputableInPolyTime.snd encMid encLogObserverChoice
      have hHdr : ComputableInPolyTime (fun p : Post => p.2.1.2) encPost encProtectedHeader :=
        hChoice.fst'.snd'
      have hB0 : ComputableInPolyTime (fun p : Post => encReceiptBody p.2.1.1.1) encPost encBits :=
        computableInPolyTime_encReceiptBody hChoice.fst'.fst'.fst'
      have hB1 : ComputableInPolyTime (fun p : Post => encReceiptBody p.2.1.1.2) encPost encBits :=
        computableInPolyTime_encReceiptBody hChoice.fst'.fst'.snd'
      have hHdrBits : ComputableInPolyTime (fun p : Post => encProtectedHeader p.2.1.2)
          encPost encBits :=
        computableInPolyTime_encProtectedHeader hHdr
      have hSvcSk : ComputableInPolyTime (fun p : Post => p.1.2.2) encPost encBits :=
        (ComputableInPolyTime.fst encMid encLogObserverChoice).snd'.snd'
      have hSt : ComputableInPolyTime (fun p : Post => p.2.2) encPost encBits := hChoice.snd'
      have hPacked : ComputableInPolyTime
          (fun p : Post => encPackedObserverState (p.1.2.2, (p.2.1.2, p.2.2))) encPost encBits :=
        (hSvcSk.prod (hHdr.prod hSt)).of_enc_eq fun _ => rfl
      exact ((hB0.prod hB1).prod hHdrBits).prod hPacked
    have hfull : IsPPTOn encIn encOut (fun p : In => do
        let svcKeys ← serviceSig.keyGen p.1
        let choice ← obs.choose p.1 p.2 svcKeys.1
        let ((body₀, body₁), hdr) := choice.1
        let packed := encPackedObserverState (svcKeys.2, (hdr, choice.2))
        return (((encReceiptBody body₀, encReceiptBody body₁), encProtectedHeader hdr), packed)) :=
      hkey.bind_with (hchoose.bind_with hpost.isPPTOn)
    exact hfull.isOraclePPTOn.isOraclePPT
  guess := by
    let In := ℕ × List Bool × List Bool
    let encIn : In ↪ List Bool := encPair encUnary (encPair encBits encBits)
    have hUnpack : ComputableInPolyTime
        (fun p : In => decPackedObserverState.decode p.2.1) encIn encPackedObserverState :=
      decPackedObserverState.computableInPolyTime.comp (ComputableInPolyTime.snd encUnary _).fst'
    have hSvcSk : ComputableInPolyTime
        (fun p : In => (decPackedObserverState.decode p.2.1).1) encIn encBits :=
      hUnpack.fst'
    have hHdr : ComputableInPolyTime
        (fun p : In => (decPackedObserverState.decode p.2.1).2.1) encIn encProtectedHeader :=
      hUnpack.snd'.fst'
    have hCt : ComputableInPolyTime (fun p : In => p.2.2) encIn encBits :=
      (ComputableInPolyTime.snd encUnary _).snd'
    have hSign : IsPPTOn encIn encBits
        (fun p : In =>
          serviceSig.sign (decPackedObserverState.decode p.2.1).1
            (coseSigInput (decPackedObserverState.decode p.2.1).2.1 p.2.2)) :=
      serviceSig.isPPTOn_sign_comp hSvcSk (computableInPolyTime_coseSigInput hHdr hCt)
    have hGuess : IsPPTOn (encPair encIn encBits) encBool
        (fun p : In × List Bool =>
          obs.guess p.1.1 (decPackedObserverState.decode p.1.2.1).2.2
            ⟨(decPackedObserverState.decode p.1.2.1).2.1, p.1.2.2, p.2⟩) := by
      have hFst := ComputableInPolyTime.fst encIn encBits
      have hSig := ComputableInPolyTime.snd encIn encBits
      have hUnp' := hUnpack.comp hFst
      have hEnv : ComputableInPolyTime
          (fun p : In × List Bool =>
            SelloEnvelope.mk (decPackedObserverState.decode p.1.2.1).2.1 p.1.2.2 p.2)
          (encPair encIn encBits) encSelloEnvelope :=
        computableInPolyTime_selloEnvelope_mk hUnp'.snd'.fst' (hCt.comp hFst) hSig
      have hPrep : ComputableInPolyTime
          (fun p : In × List Bool =>
            (p.1.1, (decPackedObserverState.decode p.1.2.1).2.2,
              SelloEnvelope.mk (decPackedObserverState.decode p.1.2.1).2.1 p.1.2.2 p.2))
          (encPair encIn encBits) (encPair encUnary (encPair encBits encSelloEnvelope)) :=
        hFst.fst'.prod (hUnp'.snd'.snd'.prod hEnv)
      exact hobs.guess.preprocess hPrep
    exact (hSign.bind_with hGuess).isOraclePPTOn

/-- **Exact distributional reduction for Claim 5.2**: running `observerToADCCA2 serviceSig obs` in
HPKE's `WordINDCCA2AD` experiment has the exact same Boolean output distribution as running `obs`
in `logConfidentialityGame`. -/
theorem eval_cca2ADGameOn_observerToADCCA2 (serviceSig : WordSignatureScheme) (hpke : HPKEScheme)
    (obs : PassiveLogObserver) (bit : Bool) (n : ℕ) :
    ProbComp.eval
      (cca2ADGameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length) encBits encBits
        hpke.keyGen hpke.sealPayload hpke.openPayload (observerToADCCA2 serviceSig obs) bit n) =
      ProbComp.eval (logConfidentialityGame serviceSig hpke obs bit n) := by
  simp only [cca2ADGameOn, logConfidentialityGame, observerToADCCA2,
    ProbOracleComp.eval_run_interpret_eq_runWith, ProbOracleComp.runWith_sample, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun ownerKeys _ => ?_
  refine PMF.bind_congr_on_support _ _ _ fun svcKeys _ => ?_
  refine PMF.bind_congr_on_support _ _ _ fun choice _ => ?_
  rcases choice with ⟨⟨⟨body₀, body₁⟩, hdr⟩, st⟩
  simp only [csChoiceMsg₀, csChoiceMsg₁, csChoiceAD, csChoiceState,
    decPackedObserverState.decode_enc]
  by_cases hlen : ((encReceiptBody body₀).length == (encReceiptBody body₁).length) = true
  · simp only [hlen, ↓reduceIte, ProbOracleComp.eval_run_interpret_eq_runWith,
      ProbOracleComp.runWith_sample, pmf_norm]
    have htarget : (if bit then encReceiptBody body₁ else encReceiptBody body₀) =
        encReceiptBody (if bit then body₁ else body₀) := by
      cases bit <;> rfl
    rw [htarget]
  · have hlenf : ((encReceiptBody body₀).length == (encReceiptBody body₁).length) = false :=
      Bool.eq_false_iff.mpr hlen
    simp [hlenf]

/-- **Claim 5.2 — Confidentiality of Receipt Contents (`main.tex:813–824`)**:
Under IND-CCA2-AD security of the owner's HPKE scheme (`hpke.INDCCA2AD`), no passive uniform strict
PPT observer of the transparency log (observing owner/service public keys and full logged
`SelloEnvelope`s including unencrypted protected header, sealed payload, and COSE\_Sign1
signature) can distinguish equal-length receipt bodies `body₀` vs `body₁`, except with negligible
advantage. -/
theorem claim_5_2_receipt_confidentiality (serviceSig : WordSignatureScheme) {hpke : HPKEScheme}
    (hCCA : hpke.INDCCA2AD) :
    Game.Indistinguishable
      (fun obs n => ProbComp.eval (logConfidentialityGame serviceSig hpke obs false n))
      (fun obs n => ProbComp.eval (logConfidentialityGame serviceSig hpke obs true n))
      PassiveLogObserver.IsPPT := by
  intro obs hobs
  simpa only [eval_cca2ADGameOn_observerToADCCA2] using
    hCCA (observerToADCCA2 serviceSig obs) (isPPT_observerToADCCA2 serviceSig hobs)

/-! ### Stronger Active CCA2 Confidentiality of Logged Sello Envelopes -/

/-- An active adaptive chosen-ciphertext observer of logged Sello receipts: in both stages it has
adaptive oracle access to the owner's HPKE decryption oracle (`(ct', aad') ↦ Open(ownerSk, ct',
aad')`, rejecting only the challenge pair `(ct, encProtectedHeader hdr)` in Phase 2). -/
structure ActiveLogObserver where
  /-- Phase 1: with decryption oracle access, choose `(body₀, body₁)`, `hdr`, and saved state. -/
  choose : ℕ → List Bool → List Bool →
    WordOracleComp Unit (((ReceiptBody × ReceiptBody) × ProtectedHeader) × List Bool)
  /-- Phase 2: with decryption oracle access, inspect `(n, state, env)` and output a guess bit. -/
  guess : ℕ → List Bool → SelloEnvelope → WordOracleComp Unit Bool

/-- Uniform strict oracle PPT admissibility of both stages of an `ActiveLogObserver`. -/
structure ActiveLogObserver.IsPPT (obs : ActiveLogObserver) : Prop where
  /-- Phase 1 selection is uniformly strict oracle PPT in `(n, ownerPk, svcPk)`. -/
  choose : IsOraclePPTOn (Operation := Unit)
    (encPair encUnary (encPair encBits encBits)) encLogObserverChoice
    (fun ⟨n, ownerPk, svcPk⟩ => obs.choose n ownerPk svcPk)
  /-- Phase 2 guessing is uniformly strict oracle PPT in `(n, state, env)`. -/
  guess : IsOraclePPTOn (Operation := Unit)
    (encPair encUnary (encPair encBits encSelloEnvelope)) encBool
    (fun ⟨n, st, env⟩ => obs.guess n st env)

/-- Active CCA2 confidentiality experiment for logged Sello envelopes. -/
noncomputable def activeLogConfidentialityGame (serviceSig : WordSignatureScheme)
    (hpke : HPKEScheme) (obs : ActiveLogObserver) (bit : Bool) (n : ℕ) : ProbComp Bool := do
  let ownerKeys ← hpke.keyGen n
  let svcKeys ← serviceSig.keyGen n
  let choiceOut ← (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (cca2ADPhase1Oracle encBits hpke.openPayload n ownerKeys.2))
    (obs.choose n ownerKeys.1 svcKeys.1)).run ()
  let ((body₀, body₁), hdr) := choiceOut.1.1
  if (encReceiptBody body₀).length == (encReceiptBody body₁).length then
    let targetBody := if bit then body₁ else body₀
    let payload ← hpke.sealPayload n ownerKeys.1
      (encReceiptBody targetBody) (encProtectedHeader hdr)
    let sig ← serviceSig.sign svcKeys.2 (coseSigInput hdr payload)
    let guessOut ← (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (cca2ADPhase2Oracle encBits hpke.openPayload n ownerKeys.2 payload
          (encProtectedHeader hdr)))
      (obs.guess n choiceOut.1.2 ⟨hdr, payload, sig⟩)).run ()
    return guessOut.1
  else
    return false

/-- Zero-loss reduction from an `ActiveLogObserver` to a `WordADCCA2Adversary (List Bool)`. -/
def activeObserverToADCCA2 (serviceSig : WordSignatureScheme) (obs : ActiveLogObserver) :
    WordADCCA2Adversary (List Bool) where
  choose n ownerPk := do
    let svcKeys ← ProbOracleComp.sample (serviceSig.keyGen n)
    let choice ← obs.choose n ownerPk svcKeys.1
    let ((body₀, body₁), hdr) := choice.1
    let packed := encPackedObserverState (svcKeys.2, (hdr, choice.2))
    return (((encReceiptBody body₀, encReceiptBody body₁), encProtectedHeader hdr), packed)
  guess n packed ct := do
    let unpacked := decPackedObserverState.decode packed
    let svcSk := unpacked.1
    let hdr := unpacked.2.1
    let st := unpacked.2.2
    let sig ← ProbOracleComp.sample (serviceSig.sign svcSk (coseSigInput hdr ct))
    obs.guess n st ⟨hdr, ct, sig⟩

/-- `activeObserverToADCCA2` preserves uniform strict oracle PPT admissibility. -/
theorem isPPT_activeObserverToADCCA2 (serviceSig : WordSignatureScheme) {obs : ActiveLogObserver}
    (hobs : obs.IsPPT) :
    (activeObserverToADCCA2 serviceSig obs).IsPPT encBits where
  choose := by
    let In := ℕ × List Bool
    let encIn : In ↪ List Bool := encPair encUnary encBits
    let SvcK := List Bool × List Bool
    let encSvcK : SvcK ↪ List Bool := encPair encBits encBits
    let Mid := In × SvcK
    let encMid : Mid ↪ List Bool := encPair encIn encSvcK
    let Out := (((List Bool × List Bool) × List Bool) × List Bool)
    let encOut : Out ↪ List Bool :=
      encPair (encPair (encPair encBits encBits) encBits) encBits
    have hkey : IsOraclePPTOn (Operation := Unit) encIn encSvcK
        (fun p : In => ProbOracleComp.sample (serviceSig.keyGen p.1)) :=
      (serviceSig.isPPTOn_keyGen_comp (ComputableInPolyTime.fst encUnary encBits)).isOraclePPTOn
    have hchoose : IsOraclePPTOn (Operation := Unit) encMid encLogObserverChoice
        (fun p : Mid => obs.choose p.1.1 p.1.2 p.2.1) := by
      have hprep : ComputableInPolyTime (fun p : Mid => (p.1.1, p.1.2, p.2.1))
          encMid (encPair encUnary (encPair encBits encBits)) :=
        (ComputableInPolyTime.fst encIn encSvcK).fst'.prod
          ((ComputableInPolyTime.fst encIn encSvcK).snd'.prod
            (ComputableInPolyTime.snd encIn encSvcK).fst')
      exact hobs.choose.preprocess hprep
    let Post := Mid × (((ReceiptBody × ReceiptBody) × ProtectedHeader) × List Bool)
    let encPost : Post ↪ List Bool := encPair encMid encLogObserverChoice
    have hpost : ComputableInPolyTime
        (fun p : Post =>
          (((encReceiptBody p.2.1.1.1, encReceiptBody p.2.1.1.2),
            encProtectedHeader p.2.1.2),
          encPackedObserverState (p.1.2.2, (p.2.1.2, p.2.2))))
        encPost encOut := by
      have hChoice := ComputableInPolyTime.snd encMid encLogObserverChoice
      have hHdr : ComputableInPolyTime (fun p : Post => p.2.1.2) encPost encProtectedHeader :=
        hChoice.fst'.snd'
      have hB0 : ComputableInPolyTime (fun p : Post => encReceiptBody p.2.1.1.1) encPost encBits :=
        computableInPolyTime_encReceiptBody hChoice.fst'.fst'.fst'
      have hB1 : ComputableInPolyTime (fun p : Post => encReceiptBody p.2.1.1.2) encPost encBits :=
        computableInPolyTime_encReceiptBody hChoice.fst'.fst'.snd'
      have hHdrBits : ComputableInPolyTime (fun p : Post => encProtectedHeader p.2.1.2)
          encPost encBits :=
        computableInPolyTime_encProtectedHeader hHdr
      have hSvcSk : ComputableInPolyTime (fun p : Post => p.1.2.2) encPost encBits :=
        (ComputableInPolyTime.fst encMid encLogObserverChoice).snd'.snd'
      have hSt : ComputableInPolyTime (fun p : Post => p.2.2) encPost encBits := hChoice.snd'
      have hPacked : ComputableInPolyTime
          (fun p : Post => encPackedObserverState (p.1.2.2, (p.2.1.2, p.2.2))) encPost encBits :=
        (hSvcSk.prod (hHdr.prod hSt)).of_enc_eq fun _ => rfl
      exact ((hB0.prod hB1).prod hHdrBits).prod hPacked
    exact (hkey.bind_with (hchoose.bind_with
      (hpost.isOraclePPTOn (Operation := Unit)))).isOraclePPT
  guess := by
    let In := ℕ × List Bool × List Bool
    let encIn : In ↪ List Bool := encPair encUnary (encPair encBits encBits)
    have hUnpack : ComputableInPolyTime
        (fun p : In => decPackedObserverState.decode p.2.1) encIn encPackedObserverState :=
      decPackedObserverState.computableInPolyTime.comp (ComputableInPolyTime.snd encUnary _).fst'
    have hSvcSk : ComputableInPolyTime
        (fun p : In => (decPackedObserverState.decode p.2.1).1) encIn encBits :=
      hUnpack.fst'
    have hHdr : ComputableInPolyTime
        (fun p : In => (decPackedObserverState.decode p.2.1).2.1) encIn encProtectedHeader :=
      hUnpack.snd'.fst'
    have hCt : ComputableInPolyTime (fun p : In => p.2.2) encIn encBits :=
      (ComputableInPolyTime.snd encUnary _).snd'
    have hSign : IsOraclePPTOn (Operation := Unit) encIn encBits
        (fun p : In =>
          ProbOracleComp.sample (serviceSig.sign (decPackedObserverState.decode p.2.1).1
            (coseSigInput (decPackedObserverState.decode p.2.1).2.1 p.2.2))) :=
      (serviceSig.isPPTOn_sign_comp hSvcSk
        (computableInPolyTime_coseSigInput hHdr hCt)).isOraclePPTOn
    have hGuess : IsOraclePPTOn (Operation := Unit) (encPair encIn encBits) encBool
        (fun p : In × List Bool =>
          obs.guess p.1.1 (decPackedObserverState.decode p.1.2.1).2.2
            ⟨(decPackedObserverState.decode p.1.2.1).2.1, p.1.2.2, p.2⟩) := by
      have hFst := ComputableInPolyTime.fst encIn encBits
      have hSig := ComputableInPolyTime.snd encIn encBits
      have hUnp' := hUnpack.comp hFst
      have hEnv : ComputableInPolyTime
          (fun p : In × List Bool =>
            SelloEnvelope.mk (decPackedObserverState.decode p.1.2.1).2.1 p.1.2.2 p.2)
          (encPair encIn encBits) encSelloEnvelope :=
        computableInPolyTime_selloEnvelope_mk hUnp'.snd'.fst' (hCt.comp hFst) hSig
      have hPrep : ComputableInPolyTime
          (fun p : In × List Bool =>
            (p.1.1, (decPackedObserverState.decode p.1.2.1).2.2,
              SelloEnvelope.mk (decPackedObserverState.decode p.1.2.1).2.1 p.1.2.2 p.2))
          (encPair encIn encBits) (encPair encUnary (encPair encBits encSelloEnvelope)) :=
        hFst.fst'.prod (hUnp'.snd'.snd'.prod hEnv)
      exact hobs.guess.preprocess hPrep
    exact hSign.bind_with hGuess

/-- Exact distributional equality between `activeLogConfidentialityGame` and `cca2ADGameOn` under
`activeObserverToADCCA2`. -/
theorem eval_cca2ADGameOn_activeObserverToADCCA2 (serviceSig : WordSignatureScheme)
    (hpke : HPKEScheme) (obs : ActiveLogObserver) (bit : Bool) (n : ℕ) :
    ProbComp.eval
      (cca2ADGameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length) encBits encBits
        hpke.keyGen hpke.sealPayload hpke.openPayload
        (activeObserverToADCCA2 serviceSig obs) bit n) =
      ProbComp.eval (activeLogConfidentialityGame serviceSig hpke obs bit n) := by
  simp only [cca2ADGameOn, activeLogConfidentialityGame, activeObserverToADCCA2,
    ProbOracleComp.eval_run_interpret_eq_runWith, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun ownerKeys _ => ?_
  refine PMF.bind_congr_on_support _ _ _ fun svcKeys _ => ?_
  refine PMF.bind_congr_on_support _ _ _ fun choiceOut _ => ?_
  rcases choiceOut with ⟨⟨⟨⟨body₀, body₁⟩, hdr⟩, st⟩, ⟨⟩⟩
  simp only [csChoiceMsg₀, csChoiceMsg₁, csChoiceAD, csChoiceState,
    decPackedObserverState.decode_enc]
  by_cases hlen : ((encReceiptBody body₀).length == (encReceiptBody body₁).length) = true
  · simp only [hlen, ↓reduceIte, ProbOracleComp.eval_run_interpret_eq_runWith,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, encBits_apply, pmf_norm]
    have htarget : (if bit then encReceiptBody body₁ else encReceiptBody body₀) =
        encReceiptBody (if bit then body₁ else body₀) := by
      cases bit <;> rfl
    rw [htarget]
  · have hlenf : ((encReceiptBody body₀).length == (encReceiptBody body₁).length) = false :=
      Bool.eq_false_iff.mpr hlen
    simp [hlenf]

/-- **Claim 5.2 (Active CCA2 Strengthening)**: even against an active adaptive chosen-ciphertext
observer with access to the owner's HPKE decryption oracle on all non-challenge `(ct', aad')` pairs,
logged Sello envelopes remain indistinguishable under `hpke.INDCCA2AD`. -/
theorem claim_5_2_active_cca2_confidentiality (serviceSig : WordSignatureScheme)
    {hpke : HPKEScheme} (hCCA : hpke.INDCCA2AD) :
    Game.Indistinguishable
      (fun obs n => ProbComp.eval (activeLogConfidentialityGame serviceSig hpke obs false n))
      (fun obs n => ProbComp.eval (activeLogConfidentialityGame serviceSig hpke obs true n))
      ActiveLogObserver.IsPPT := by
  intro obs hobs
  simpa only [eval_cca2ADGameOn_activeObserverToADCCA2] using
    hCCA (activeObserverToADCCA2 serviceSig obs) (isPPT_activeObserverToADCCA2 serviceSig hobs)

/-! ### Section 5.2 Caveat: Unencrypted Protected-Header Metadata -/

/-- **Metadata Leakage Remark (Section 5.2, `main.tex:821–824`)**:
Because the COSE\_Sign1 protected header is unencrypted (and serves as HPKE AAD and lookup key),
there is a single uniform polynomial-time extractor on `encSelloEnvelope` that recovers
`(kid, selloTokenRef, selloLogUrl)` from every logged `SelloEnvelope` without possession of the
owner's HPKE private key. -/
theorem protectedHeader_metadata_visible :
    ∃ extract : SelloEnvelope → List Bool × List Bool × List Bool,
      ComputableInPolyTime extract encSelloEnvelope
        (encPair encBits (encPair encBits encBits)) ∧
      ∀ env : SelloEnvelope,
        extract env = (env.protectedHeader.kid, env.protectedHeader.selloTokenRef,
          env.protectedHeader.selloLogUrl) := by
  refine ⟨fun e => (e.protectedHeader.kid, e.protectedHeader.selloTokenRef,
      e.protectedHeader.selloLogUrl), ?_, fun _ => rfl⟩
  have hHdr := computableInPolyTime_selloEnvelope_protectedHeader
    (ComputableInPolyTime.id' (encIn := encSelloEnvelope))
  exact (computableInPolyTime_protectedHeader_kid hHdr).prod
    ((computableInPolyTime_protectedHeader_selloTokenRef hHdr).prod
      (computableInPolyTime_protectedHeader_selloLogUrl hHdr))

end Papers.arxiv_2606_04193
