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

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Partial
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Crypto.Computational.CramerShoup.Scheme
public import CslibFrontier.Crypto.Computational.MerkleTree.Binding
public import CslibFrontier.Crypto.Computational.WordSignature
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.PPT

/-!
# Sello Protocol Specification: Core Carriers, Encodings, and Protocol Flow

Formalization of the Sello receiver-attested confidential receipt protocol from Juan Figuera,
"Notarized Agents: Receiver-Attested Confidential Receipts for AI Agent Actions"
(`arXiv:2606.04193`, Sections 3 and 4).

## Main definitions

* `ResultStatus`, `ReceiptBody`, `ProtectedHeader`, `SelloEnvelope`: Section 4.1 receipt data
  model, COSE\_Sign1 signing input `coseSigInput`, canonical injective bit-string encodings, and
  polynomial-time `PartialDecoder` for `ReceiptBody`.
* `AuthTokenClaims`, `AuthToken`, `verifyAuthToken`: Section 4.2 JWS authorization-token profile
  binding the owner's HPKE public key (`ownerHpkePk`) and log list (`selloLogs`).
* `HPKEScheme`, `HPKEScheme.INDCCA2AD`: single-shot HPKE public-key encryption with associated
  data, reusing `Cslib.Crypto.Encryption.WordINDCCA2AD`.
* `ServiceEntry`, `RevocationEntry`, `IdentityRegistry`, `resolveKey`, `revokedAt?`,
  `isRevokedAt`, `rotateKey`, `revokeKey`: Section 4.4 service identity registry, additive key
  rotation, and transparency-log integrated-time revocation.
* `WitnessedCheckpoint`, `LogInclusionProof`, `logLeaf`, `verifyCheckpoint`,
  `verifyLogInclusion`: Section 4.3 / 5.4 witness-cosigned Merkle transparency log verification on
  top of `Cslib.Crypto.merkleRoot`, `Cslib.Crypto.merklePath`, and `Cslib.Crypto.merkleVerify`.
* `createReceipt`, `verifyReceipt`: Section 4.3 service-side receipt creation and owner-side
  verification (Steps 1–7 plus Section 4.4 integrated-time revocation).

## Main results

* `verifyReceipt_createReceipt`: end-to-end protocol correctness — an honestly created receipt for
  a registered, unrevoked (at log integrated time) service, appended to a witness-cosigned Merkle
  log, passes full owner verification and recovers the exact original `ReceiptBody`.
* `demoProtocol_nonvacuous`: unconditional non-degenerate inhabitation witness for all protocol
  structures and end-to-end correctness.
-/

public section

namespace Papers.arxiv_2606_04193

open Cslib Cslib.Crypto Cslib.Crypto.Encryption Cslib.Probability Turing.MultiTapeTM

/-! ### Section 4.1: Receipt Body, Protected Header, and COSE_Sign1 Envelope -/

/-- Action outcome status in a Sello receipt body (`"success" | "error" | "denied"`, Section 4.1,
`main.tex:606`). -/
inductive ResultStatus where
  /-- The called service completed the requested action. -/
  | success
  /-- The called service encountered an execution error. -/
  | error
  /-- The called service refused the action under its authorization policy. -/
  | denied
  deriving DecidableEq, Repr, Inhabited

/-- Canonical two-bit code for `ResultStatus` (`success ↦ (false, false)`,
`error ↦ (false, true)`, `denied ↦ (true, false)`). -/
@[expose] def resultStatusToBits : ResultStatus → Bool × Bool
  | .success => (false, false)
  | .error => (false, true)
  | .denied => (true, false)

/-- Decode a two-bit pair into `ResultStatus`, defaulting `(true, true)` to `denied`. -/
@[expose] def bitsToResultStatus : Bool × Bool → ResultStatus
  | (false, false) => .success
  | (false, true) => .error
  | (true, _) => .denied

/-- Canonical injective bit-string encoding of `ResultStatus`. -/
@[expose] def encResultStatus : ResultStatus ↪ List Bool :=
  ⟨fun s => encPair encBool encBool (resultStatusToBits s), by
    intro a b h
    have h' := (encPair encBool encBool).injective h
    cases a <;> cases b <;> simp_all [resultStatusToBits]⟩

/-- Strict polynomial-time partial decoder for `ResultStatus`. -/
def decResultStatus : PartialDecoder encResultStatus :=
  PartialDecoder.checked
    (fun w => some (bitsToResultStatus ((Decoder.pair Decoder.bool Decoder.bool).decode w)))
    (fun s => by
      change some (bitsToResultStatus ((Decoder.pair Decoder.bool Decoder.bool).decode
        (encPair encBool encBool (resultStatusToBits s)))) = some s
      rw [(Decoder.pair Decoder.bool Decoder.bool).decode_enc]
      cases s <;> rfl)
    (by
      have hpair : ComputableInPolyTime (Decoder.pair Decoder.bool Decoder.bool).decode
          encBits (encPair encBool encBool) :=
        (Decoder.pair Decoder.bool Decoder.bool).computableInPolyTime
      have hmap : ComputableInPolyTime bitsToResultStatus
          (encPair encBool encBool) encResultStatus := by
        have hfst := ComputableInPolyTime.fst encBool encBool
        have hsnd := ComputableInPolyTime.snd encBool encBool
        have hnorm : ComputableInPolyTime
            (fun p : Bool × Bool => (p.1, !p.1 && p.2))
            (encPair encBool encBool) (encPair encBool encBool) :=
          hfst.prod ((ComputableInPolyTime.bool_not.comp hfst).bool_and' hsnd)
        exact hnorm.of_enc_eq fun p => by
          rcases p with ⟨_ | _, _ | _⟩ <;> rfl
      exact (ComputableInPolyTime.optionSome encResultStatus).comp (hmap.comp hpair))

/-- CBOR-encoded Sello receipt body describing a single observed agent action (Section 4.1,
`main.tex:601–609`). Timestamps are recorded at millisecond resolution so that truncation to whole
seconds (`timestamp / 1000`) directly models Section 5.5's deduplication rule. -/
@[ext]
structure ReceiptBody where
  /-- Agent identifier derived from the authorization-token hash. -/
  agentIdentifier : List Bool
  /-- Action type string (e.g. `"tools/call"`). -/
  actionType : List Bool
  /-- Cryptographic digest (SHA-256) over the canonicalized action input. -/
  actionInputHash : List Bool
  /-- Cryptographic digest (SHA-256) over the canonicalized action output. -/
  actionOutputHash : List Bool
  /-- Outcome status (`"success" | "error" | "denied"`). -/
  resultStatus : ResultStatus
  /-- Service-asserted UTC timestamp (in milliseconds; `timestamp / 1000` is whole seconds). -/
  timestamp : ℕ
  /-- Optional service-defined extension payload. -/
  serviceDefinedFields : Option (List Bool)
  deriving DecidableEq, Repr, Inhabited

/-- Tuple representation of `ReceiptBody` for canonical framing. -/
abbrev ReceiptBodyTuple :=
  List Bool × List Bool × List Bool × List Bool × ResultStatus × ℕ × Option (List Bool)

/-- Equivalence between `ReceiptBody` and its flat tuple of fields. -/
@[expose] def receiptBodyEquiv : ReceiptBody ≃ ReceiptBodyTuple where
  toFun b := (b.agentIdentifier, b.actionType, b.actionInputHash, b.actionOutputHash,
    b.resultStatus, b.timestamp, b.serviceDefinedFields)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Canonical bit-string encoding of `ReceiptBodyTuple`. -/
@[expose] def encReceiptBodyTuple : ReceiptBodyTuple ↪ List Bool :=
  encPair encBits (encPair encBits (encPair encBits (encPair encBits
    (encPair encResultStatus (encPair encNat (encOption encBits))))))

/-- Canonical injective bit-string encoding of `ReceiptBody` (modeling canonical CBOR
serialization). -/
@[expose] def encReceiptBody : ReceiptBody ↪ List Bool :=
  encOfEquiv receiptBodyEquiv encReceiptBodyTuple

/-- Strict polynomial-time partial decoder for `encReceiptBody`: accepts a bit string iff it is the
canonical encoding of a `ReceiptBody`. -/
def decReceiptBody : PartialDecoder encReceiptBody :=
  let dTuple : PartialDecoder encReceiptBodyTuple :=
    PartialDecoder.pair (PartialDecoder.ofDecoder Decoder.bits)
      (PartialDecoder.pair (PartialDecoder.ofDecoder Decoder.bits)
        (PartialDecoder.pair (PartialDecoder.ofDecoder Decoder.bits)
          (PartialDecoder.pair (PartialDecoder.ofDecoder Decoder.bits)
            (PartialDecoder.pair decResultStatus
              (PartialDecoder.pair (PartialDecoder.ofDecoder Decoder.nat)
                (PartialDecoder.ofDecoder (Decoder.option Decoder.bits)))))))
  PartialDecoder.checked
    (fun w => (dTuple.decode w).map receiptBodyEquiv.symm)
    (fun b => by
      change ((dTuple.decode (encReceiptBodyTuple (receiptBodyEquiv b))).map
        receiptBodyEquiv.symm) = some b
      rw [dTuple.decode_enc]
      rfl)
    (dTuple.computable.of_enc_eq fun w => by
      cases dTuple.decode w <;> rfl)

/-- Encoded bit length of a `ReceiptBody` in terms of its fields. -/
theorem length_encReceiptBody (b : ReceiptBody) :
    (encReceiptBody b).length =
      (2 * b.agentIdentifier.length + 1) +
      ((2 * b.actionType.length + 1) +
      ((2 * b.actionInputHash.length + 1) +
      ((2 * b.actionOutputHash.length + 1) +
      ((2 * (encResultStatus b.resultStatus).length + 1) +
      ((2 * (encNat b.timestamp).length + 1) +
      (encOption encBits b.serviceDefinedFields).length))))) := by
  simp only [encReceiptBody, encOfEquiv_apply, receiptBodyEquiv, encReceiptBodyTuple,
    Equiv.coe_fn_mk, encPair_apply, encBits_apply, List.length_append, length_frame]

/-- Standard COSE EdDSA algorithm identifier (`alg = -8`, Section 4.1, `main.tex:621`). -/
@[expose] def eddsaAlg : ℤ := -8

/-- Sello v0.1 protocol version string encoded as ASCII bytes (`"0.1.0"`, Section 4.1,
`main.tex:625`). -/
@[expose] def selloVersionV01 : List Bool :=
  [false, false, true, true, false, false, false, false,
   false, false, true, false, true, true, true, false,
   false, false, true, true, false, false, false, true,
   false, false, true, false, true, true, true, false,
   false, false, true, true, false, false, false, false]

/-- Unencrypted COSE\_Sign1 protected header of a Sello receipt (Section 4.1,
`main.tex:616–631`). -/
@[ext]
structure ProtectedHeader where
  /-- COSE signature algorithm identifier (`alg = -8` for EdDSA / Ed25519). -/
  alg : ℤ
  /-- Binary key identifier (`kid`) for the signing service's key. -/
  kid : List Bool
  /-- Sello protocol version string (e.g. `"0.1.0"`). -/
  selloVersion : List Bool
  /-- Authorization-token reference (`SHA-256(authorization-token-bytes)`). -/
  selloTokenRef : List Bool
  /-- Canonical URL of the transparency log to which this receipt was published. -/
  selloLogUrl : List Bool
  deriving DecidableEq, Repr, Inhabited

/-- Tuple representation of `ProtectedHeader`. -/
abbrev ProtectedHeaderTuple :=
  ℤ × List Bool × List Bool × List Bool × List Bool

/-- Equivalence between `ProtectedHeader` and its tuple of fields. -/
@[expose] def protectedHeaderEquiv : ProtectedHeader ≃ ProtectedHeaderTuple where
  toFun h := (h.alg, h.kid, h.selloVersion, h.selloTokenRef, h.selloLogUrl)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Canonical bit-string encoding of `ProtectedHeaderTuple`. -/
@[expose] def encProtectedHeaderTuple : ProtectedHeaderTuple ↪ List Bool :=
  encPair encIntBin (encPair encBits (encPair encBits (encPair encBits encBits)))

/-- Canonical injective bit-string encoding of `ProtectedHeader`. -/
@[expose] def encProtectedHeader : ProtectedHeader ↪ List Bool :=
  encOfEquiv protectedHeaderEquiv encProtectedHeaderTuple

/-- Sello COSE\_Sign1 receipt envelope wrapping an HPKE-encrypted payload (Section 4.1,
`main.tex:579–583`). -/
@[ext]
structure SelloEnvelope where
  /-- Unencrypted COSE\_Sign1 protected header (also passed as HPKE AAD). -/
  protectedHeader : ProtectedHeader
  /-- HPKE single-shot sealed payload (`enc || ciphertext`). -/
  encryptedPayload : List Bool
  /-- Service's Ed25519 COSE\_Sign1 signature over `(protectedHeader, encryptedPayload)`. -/
  signature : List Bool
  deriving DecidableEq, Repr, Inhabited

/-- Equivalence between `SelloEnvelope` and `(protectedHeader, encryptedPayload, signature)`. -/
@[expose] def selloEnvelopeEquiv :
    SelloEnvelope ≃ ProtectedHeader × List Bool × List Bool where
  toFun e := (e.protectedHeader, e.encryptedPayload, e.signature)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Canonical injective bit-string encoding of `SelloEnvelope`. -/
@[expose] def encSelloEnvelope : SelloEnvelope ↪ List Bool :=
  encOfEquiv selloEnvelopeEquiv
    (encPair encProtectedHeader (encPair encBits encBits))

/-- Canonical COSE\_Sign1 `Sig_structure` bit string signed by the service's Ed25519 key:
covers both the full protected header and the HPKE-encrypted payload (Section 4.1 / 5.1,
`main.tex:582, 800–803`). -/
@[expose] def coseSigInput (hdr : ProtectedHeader) (payload : List Bool) : List Bool :=
  encPair encProtectedHeader encBits (hdr, payload)

/-- `coseSigInput` is injective in `(hdr, payload)`: any modification to any field of
`protectedHeader` or to `encryptedPayload` yields a strictly distinct signed message. -/
theorem coseSigInput_injective :
    Function.Injective (fun p : ProtectedHeader × List Bool => coseSigInput p.1 p.2) :=
  (encPair encProtectedHeader encBits).injective

/-- Component-wise injectivity of `coseSigInput`. -/
theorem coseSigInput_eq_iff {h₁ h₂ : ProtectedHeader} {p₁ p₂ : List Bool} :
    coseSigInput h₁ p₁ = coseSigInput h₂ p₂ ↔ h₁ = h₂ ∧ p₁ = p₂ :=
  ⟨fun h => Prod.mk.inj (@coseSigInput_injective (h₁, p₁) (h₂, p₂) h),
   fun ⟨hh, hp⟩ => by subst hh; subst hp; rfl⟩

/-! ### Section 4.2: JWS Authorization Token & Owner-Key Binding -/

/-- Claims payload inside a compact-serialized JWS authorization token (Section 4.2,
`main.tex:647–660`). -/
@[ext]
structure AuthTokenClaims where
  /-- Standard authorization claims (subject, scopes, expiry, entropy nonce). -/
  extraClaims : List Bool
  /-- Owner's X25519 HPKE public key (`owner_hpke_pk`). -/
  ownerHpkePk : List Bool
  /-- Transparency log URLs (`sello_logs`) nominated by the token. -/
  selloLogs : List (List Bool)
  deriving DecidableEq, Repr, Inhabited

/-- Equivalence between `AuthTokenClaims` and its tuple of fields. -/
@[expose] def authTokenClaimsEquiv :
    AuthTokenClaims ≃ List Bool × List Bool × List (List Bool) where
  toFun c := (c.extraClaims, c.ownerHpkePk, c.selloLogs)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Canonical injective bit-string encoding of `AuthTokenClaims`. -/
@[expose] def encAuthTokenClaims : AuthTokenClaims ↪ List Bool :=
  encOfEquiv authTokenClaimsEquiv
    (encPair encBits (encPair encBits (encList encBits)))

/-- Compact-serialized JWS authorization token signed by the token issuer (Section 4.2,
`main.tex:647–666`). -/
@[ext]
structure AuthToken where
  /-- Verified JSON claims carrying `owner_hpke_pk` and `sello_logs`. -/
  claims : AuthTokenClaims
  /-- JWS signature generated under the token issuer's signing key. -/
  signature : List Bool
  deriving DecidableEq, Repr, Inhabited

/-- Equivalence between `AuthToken` and `(claims, signature)`. -/
@[expose] def authTokenEquiv : AuthToken ≃ AuthTokenClaims × List Bool where
  toFun t := (t.claims, t.signature)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Canonical injective bit-string encoding of `AuthToken` (the raw token bytes over which
`sello_token_ref = SHA-256(token-bytes)` is computed). -/
@[expose] def encAuthToken : AuthToken ↪ List Bool :=
  encOfEquiv authTokenEquiv (encPair encAuthTokenClaims encBits)

/-- Service-side JWS token verification against the token issuer's public key (Section 4.2,
Step 1, `main.tex:674–675`). -/
def verifyAuthToken (tokSig : WordSignatureScheme) (issuerPk : List Bool)
    (tok : AuthToken) : Bool :=
  tokSig.verify issuerPk (encAuthTokenClaims tok.claims) tok.signature

/-- Characterization of `verifyAuthToken`. -/
theorem verifyAuthToken_eq_true_iff (tokSig : WordSignatureScheme) (issuerPk : List Bool)
    (tok : AuthToken) :
    verifyAuthToken tokSig issuerPk tok = true ↔
      tokSig.verify issuerPk (encAuthTokenClaims tok.claims) tok.signature = true :=
  Iff.rfl

/-- Honest JWS issuance passes `verifyAuthToken`. -/
theorem verifyAuthToken_of_sign (tokSig : WordSignatureScheme) {n : ℕ}
    {issuerPk issuerSk : List Bool}
    (hkeys : (issuerPk, issuerSk) ∈ (ProbComp.eval (tokSig.keyGen n)).support)
    (claims : AuthTokenClaims) {sig : List Bool}
    (hsig : sig ∈ (ProbComp.eval (tokSig.sign issuerSk (encAuthTokenClaims claims))).support) :
    verifyAuthToken tokSig issuerPk ⟨claims, sig⟩ = true :=
  tokSig.verify_sign n issuerPk issuerSk hkeys (encAuthTokenClaims claims) sig hsig

/-! ### Polynomial-Time Encoding & Projection Certificates -/

section PolyTimeEncodings

variable {γ : Type} {encIn : γ ↪ List Bool}

private theorem protectedHeader_fields_polyTime :
    ComputableInPolyTime (fun h : ProtectedHeader => protectedHeaderEquiv h)
      encProtectedHeader encProtectedHeaderTuple :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- Encoding a `ProtectedHeader` to raw bit strings is polynomial-time. -/
theorem computableInPolyTime_encProtectedHeader {g : γ → ProtectedHeader}
    (hg : ComputableInPolyTime g encIn encProtectedHeader) :
    ComputableInPolyTime (fun a => encProtectedHeader (g a)) encIn encBits :=
  hg.of_enc_eq fun _ => rfl

/-- Projecting `kid` from a `ProtectedHeader` is polynomial-time. -/
theorem computableInPolyTime_protectedHeader_kid {g : γ → ProtectedHeader}
    (hg : ComputableInPolyTime g encIn encProtectedHeader) :
    ComputableInPolyTime (fun a => (g a).kid) encIn encBits :=
  (protectedHeader_fields_polyTime.comp hg).snd'.fst'

/-- Projecting `selloTokenRef` from a `ProtectedHeader` is polynomial-time. -/
theorem computableInPolyTime_protectedHeader_selloTokenRef {g : γ → ProtectedHeader}
    (hg : ComputableInPolyTime g encIn encProtectedHeader) :
    ComputableInPolyTime (fun a => (g a).selloTokenRef) encIn encBits :=
  (protectedHeader_fields_polyTime.comp hg).snd'.snd'.snd'.fst'

/-- Projecting `selloLogUrl` from a `ProtectedHeader` is polynomial-time. -/
theorem computableInPolyTime_protectedHeader_selloLogUrl {g : γ → ProtectedHeader}
    (hg : ComputableInPolyTime g encIn encProtectedHeader) :
    ComputableInPolyTime (fun a => (g a).selloLogUrl) encIn encBits :=
  (protectedHeader_fields_polyTime.comp hg).snd'.snd'.snd'.snd'

private theorem selloEnvelope_fields_polyTime :
    ComputableInPolyTime (fun e : SelloEnvelope => selloEnvelopeEquiv e)
      encSelloEnvelope (encPair encProtectedHeader (encPair encBits encBits)) :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- Projecting `protectedHeader` from a `SelloEnvelope` is polynomial-time. -/
theorem computableInPolyTime_selloEnvelope_protectedHeader {g : γ → SelloEnvelope}
    (hg : ComputableInPolyTime g encIn encSelloEnvelope) :
    ComputableInPolyTime (fun a => (g a).protectedHeader) encIn encProtectedHeader :=
  (selloEnvelope_fields_polyTime.comp hg).fst'

/-- Projecting `encryptedPayload` from a `SelloEnvelope` is polynomial-time. -/
theorem computableInPolyTime_selloEnvelope_encryptedPayload {g : γ → SelloEnvelope}
    (hg : ComputableInPolyTime g encIn encSelloEnvelope) :
    ComputableInPolyTime (fun a => (g a).encryptedPayload) encIn encBits :=
  (selloEnvelope_fields_polyTime.comp hg).snd'.fst'

/-- Projecting `signature` from a `SelloEnvelope` is polynomial-time. -/
theorem computableInPolyTime_selloEnvelope_signature {g : γ → SelloEnvelope}
    (hg : ComputableInPolyTime g encIn encSelloEnvelope) :
    ComputableInPolyTime (fun a => (g a).signature) encIn encBits :=
  (selloEnvelope_fields_polyTime.comp hg).snd'.snd'

/-- Constructing a `SelloEnvelope` from polynomial-time components is polynomial-time. -/
theorem computableInPolyTime_selloEnvelope_mk
    {hdr : γ → ProtectedHeader} {payload sig : γ → List Bool}
    (hhdr : ComputableInPolyTime hdr encIn encProtectedHeader)
    (hpayload : ComputableInPolyTime payload encIn encBits)
    (hsig : ComputableInPolyTime sig encIn encBits) :
    ComputableInPolyTime (fun a => SelloEnvelope.mk (hdr a) (payload a) (sig a))
      encIn encSelloEnvelope :=
  ComputableInPolyTime.of_enc_eq (hhdr.prod (hpayload.prod hsig)) fun _ => rfl

/-- Computing `coseSigInput` from polynomial-time `(hdr, payload)` is polynomial-time. -/
theorem computableInPolyTime_coseSigInput
    {hdr : γ → ProtectedHeader} {payload : γ → List Bool}
    (hhdr : ComputableInPolyTime hdr encIn encProtectedHeader)
    (hpayload : ComputableInPolyTime payload encIn encBits) :
    ComputableInPolyTime (fun a => coseSigInput (hdr a) (payload a)) encIn encBits :=
  (hhdr.prod hpayload).of_enc_eq fun _ => rfl

private theorem authToken_fields_polyTime :
    ComputableInPolyTime (fun t : AuthToken => authTokenEquiv t)
      encAuthToken (encPair encAuthTokenClaims encBits) :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- Projecting `claims` from an `AuthToken` is polynomial-time. -/
theorem computableInPolyTime_authToken_claims {g : γ → AuthToken}
    (hg : ComputableInPolyTime g encIn encAuthToken) :
    ComputableInPolyTime (fun a => (g a).claims) encIn encAuthTokenClaims :=
  (authToken_fields_polyTime.comp hg).fst'

/-- Projecting `signature` from an `AuthToken` is polynomial-time. -/
theorem computableInPolyTime_authToken_signature {g : γ → AuthToken}
    (hg : ComputableInPolyTime g encIn encAuthToken) :
    ComputableInPolyTime (fun a => (g a).signature) encIn encBits :=
  (authToken_fields_polyTime.comp hg).snd'

/-- Encoding `AuthTokenClaims` to raw bit strings is polynomial-time. -/
theorem computableInPolyTime_encAuthTokenClaims {g : γ → AuthTokenClaims}
    (hg : ComputableInPolyTime g encIn encAuthTokenClaims) :
    ComputableInPolyTime (fun a => encAuthTokenClaims (g a)) encIn encBits :=
  hg.of_enc_eq fun _ => rfl

/-- Encoding `ReceiptBody` to raw bit strings is polynomial-time. -/
theorem computableInPolyTime_encReceiptBody {g : γ → ReceiptBody}
    (hg : ComputableInPolyTime g encIn encReceiptBody) :
    ComputableInPolyTime (fun a => encReceiptBody (g a)) encIn encBits :=
  hg.of_enc_eq fun _ => rfl

end PolyTimeEncodings

/-! ### Section 2.1 / 4.1: Single-Shot HPKE with Associated Data -/

/-- Uniform single-shot Hybrid Public Key Encryption (HPKE, RFC 9180) with associated data
(Section 2.1 / 4.1 / 4.3, `main.tex:317–324, 582, 744–745`). Security is defined directly via
`Cslib.Crypto.Encryption.WordINDCCA2AD`. -/
structure HPKEScheme where
  /-- Sample an owner HPKE key pair `(pk, sk)` at unary security parameter `n`. -/
  keyGen : ℕ → ProbComp (List Bool × List Bool)
  /-- Single-shot HPKE seal `Seal(pk, plaintext, aad)` returning `enc || ciphertext`. -/
  sealPayload : ℕ → List Bool → List Bool → List Bool → ProbComp (List Bool)
  /-- Deterministic single-shot HPKE open `Open(sk, payload, aad)`, returning `none` on
  authentication/decapsulation failure. -/
  openPayload : ℕ → List Bool → List Bool → List Bool → Option (List Bool)
  /-- Key generation is uniformly strict PPT in unary `n`. -/
  keyGen_ppt : IsPPTOn encUnary (encPair encBits encBits) keyGen
  /-- Sealing is uniformly strict PPT in `(n, pk, plaintext, aad)`. -/
  sealPayload_ppt : IsPPTOn (encPair encUnary (encPair encBits (encPair encBits encBits))) encBits
    (fun ⟨n, pk, pt, aad⟩ => sealPayload n pk pt aad)
  /-- Opening is computable in plain polynomial time in `(n, sk, payload, aad)`. -/
  openPayload_polyTime : ComputableInPolyTime
    (fun ⟨n, sk, ct, aad⟩ => openPayload n sk ct aad)
    (encPair encUnary (encPair encBits (encPair encBits encBits))) (encOption encBits)
  /-- Perfect decryption correctness on all supported key pairs, plaintexts, and associated data.
  -/
  openPayload_sealPayload : ∀ n pk sk, (pk, sk) ∈ (ProbComp.eval (keyGen n)).support →
    ∀ pt aad ct, ct ∈ (ProbComp.eval (sealPayload n pk pt aad)).support →
      openPayload n sk ct aad = some pt

namespace HPKEScheme

/-- Single-challenge IND-CCA2 security with associated data for `HPKEScheme` (RFC 9180 / Section
5.2, `main.tex:816–820`), instantiated directly as `Cslib.Crypto.Encryption.WordINDCCA2AD`. -/
abbrev INDCCA2AD (E : HPKEScheme) : Prop :=
  WordINDCCA2AD encBits E.keyGen E.sealPayload E.openPayload

end HPKEScheme

/-! ### Section 4.4: Service Identity Registry, Additive Rotation, and Revocation -/

/-- A service identity record mapping `kid` to `(service_identifier, public_key)` (Section 4.4,
`main.tex:756–759`). -/
@[ext]
structure ServiceEntry where
  /-- Binary key identifier (`kid`) matching `ProtectedHeader.kid`. -/
  kid : List Bool
  /-- Canonical service identifier. -/
  serviceId : List Bool
  /-- Service's Ed25519 public verification key. -/
  publicKey : List Bool
  deriving DecidableEq, Repr, Inhabited

/-- A revocation table record mapping a revoked `kid` to its `revoked_at` timestamp (Section 4.4,
`main.tex:764–770`). -/
@[ext]
structure RevocationEntry where
  /-- Revoked key identifier. -/
  kid : List Bool
  /-- Log-integrated-time cutoff (`revoked_at`): receipts integrated at or after this time are
  rejected. -/
  revokedAt : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Signed service identity registry with additive `entries` and sibling `revoked` table
(Section 4.4, `main.tex:756–770`). -/
@[ext]
structure IdentityRegistry where
  /-- Active and rotated historical service key entries. -/
  entries : List ServiceEntry
  /-- Sibling revocation table mapping revoked `kid`s to `revoked_at` timestamps. -/
  revoked : List RevocationEntry
  deriving DecidableEq, Repr, Inhabited

/-- Resolve a signing service entry from `reg` by `kid` (Section 4.3, Step 5,
`main.tex:738–740`). -/
def IdentityRegistry.resolveKey (reg : IdentityRegistry) (kid : List Bool) :
    Option ServiceEntry :=
  reg.entries.find? fun e => e.kid == kid

/-- Look up the revocation cutoff timestamp for `kid` in `reg.revoked` (Section 4.4,
`main.tex:764–768`). -/
def IdentityRegistry.revokedAt? (reg : IdentityRegistry) (kid : List Bool) : Option ℕ :=
  (reg.revoked.find? fun r => r.kid == kid).map RevocationEntry.revokedAt

/-- Integrated-time revocation test (Section 4.4, `main.tex:765–770`): returns `true` iff `kid`
appears in `reg.revoked` with cutoff `tRev ≤ integratedTime`. Receipts with
`integratedTime < tRev` remain verifiable. -/
def IdentityRegistry.isRevokedAt (reg : IdentityRegistry) (kid : List Bool)
    (integratedTime : ℕ) : Bool :=
  match reg.revokedAt? kid with
  | none => false
  | some tRev => decide (tRev ≤ integratedTime)

/-- Additive key rotation (Section 4.4, `main.tex:761–762`): appends a new key entry with a fresh
`kid` while keeping all existing entries intact. -/
def IdentityRegistry.rotateKey (reg : IdentityRegistry) (entry : ServiceEntry) :
    IdentityRegistry where
  entries := reg.entries ++ [entry]
  revoked := reg.revoked

/-- Record a key revocation `(kid, revokedAt)` in the sibling `revoked` table (Section 4.4,
`main.tex:764–768`). -/
def IdentityRegistry.revokeKey (reg : IdentityRegistry) (kid : List Bool) (revokedAt : ℕ) :
    IdentityRegistry where
  entries := reg.entries
  revoked := ⟨kid, revokedAt⟩ :: reg.revoked

/-- An empty revocation table revokes no keys. -/
@[simp]
theorem IdentityRegistry.isRevokedAt_nil (es : List ServiceEntry) (kid : List Bool)
    (integratedTime : ℕ) :
    ({ entries := es, revoked := [] } : IdentityRegistry).isRevokedAt kid integratedTime =
      false := by
  simp [isRevokedAt, revokedAt?]

/-- Semantic characterization of `IdentityRegistry.isRevokedAt`. -/
theorem IdentityRegistry.isRevokedAt_eq_true_iff (reg : IdentityRegistry) (kid : List Bool)
    (integratedTime : ℕ) :
    reg.isRevokedAt kid integratedTime = true ↔
      ∃ tRev, reg.revokedAt? kid = some tRev ∧ tRev ≤ integratedTime := by
  unfold isRevokedAt
  cases h : reg.revokedAt? kid with
  | none => simp
  | some tRev => simp

/-- Semantic characterization of non-revocation at `integratedTime`. -/
theorem IdentityRegistry.isRevokedAt_eq_false_iff (reg : IdentityRegistry) (kid : List Bool)
    (integratedTime : ℕ) :
    reg.isRevokedAt kid integratedTime = false ↔
      ∀ tRev, reg.revokedAt? kid = some tRev → integratedTime < tRev := by
  unfold isRevokedAt
  cases h : reg.revokedAt? kid with
  | none => simp
  | some tRev => simp

/-- Resolving the head entry's `kid` returns the head entry. -/
@[simp]
theorem IdentityRegistry.resolveKey_cons_self (entry : ServiceEntry) (es : List ServiceEntry)
    (rs : List RevocationEntry) :
    ({ entries := entry :: es, revoked := rs } : IdentityRegistry).resolveKey entry.kid =
      some entry := by
  simp [resolveKey]

/-- Resolving a `kid` distinct from the head entry delegates to the tail. -/
theorem IdentityRegistry.resolveKey_cons_of_ne (entry : ServiceEntry) (es : List ServiceEntry)
    (rs : List RevocationEntry) {kid : List Bool} (hne : entry.kid ≠ kid) :
    ({ entries := entry :: es, revoked := rs } : IdentityRegistry).resolveKey kid =
      ({ entries := es, revoked := rs } : IdentityRegistry).resolveKey kid := by
  simp [resolveKey, beq_eq_false_iff_ne.mpr hne]

/-- Resolving an existing `kid` is preserved by additive key rotation (`rotateKey`). -/
theorem IdentityRegistry.resolveKey_rotateKey_of_isSome (reg : IdentityRegistry)
    (newEntry : ServiceEntry) (kid : List Bool) (entry : ServiceEntry)
    (hres : reg.resolveKey kid = some entry) :
    (reg.rotateKey newEntry).resolveKey kid = some entry := by
  unfold resolveKey at hres ⊢
  unfold rotateKey
  rw [List.find?_append, hres]
  rfl

/-- Looking up a freshly added `kid` after `rotateKey` returns `newEntry` when `kid` was not
previously registered. -/
theorem IdentityRegistry.resolveKey_rotateKey_new (reg : IdentityRegistry)
    (newEntry : ServiceEntry) (hfresh : reg.resolveKey newEntry.kid = none) :
    (reg.rotateKey newEntry).resolveKey newEntry.kid = some newEntry := by
  unfold resolveKey at hfresh ⊢
  unfold rotateKey
  rw [List.find?_append, hfresh]
  simp

/-- Additive rotation does not alter the revocation table. -/
@[simp]
theorem IdentityRegistry.revokedAt?_rotateKey (reg : IdentityRegistry) (newEntry : ServiceEntry)
    (kid : List Bool) :
    (reg.rotateKey newEntry).revokedAt? kid = reg.revokedAt? kid := by
  simp [revokedAt?, rotateKey]

/-- Additive rotation does not alter revocation decisions. -/
@[simp]
theorem IdentityRegistry.isRevokedAt_rotateKey (reg : IdentityRegistry) (newEntry : ServiceEntry)
    (kid : List Bool) (integratedTime : ℕ) :
    (reg.rotateKey newEntry).isRevokedAt kid integratedTime =
      reg.isRevokedAt kid integratedTime := by
  simp [isRevokedAt]

/-- Recording a revocation leaves service key resolution unchanged. -/
@[simp]
theorem IdentityRegistry.resolveKey_revokeKey (reg : IdentityRegistry) (kidRev : List Bool)
    (tRev : ℕ) (kid : List Bool) :
    (reg.revokeKey kidRev tRev).resolveKey kid = reg.resolveKey kid := by
  simp [resolveKey, revokeKey]

/-- Looking up the newly revoked `kid` after `revokeKey` yields `some tRev`. -/
@[simp]
theorem IdentityRegistry.revokedAt?_revokeKey_self (reg : IdentityRegistry) (kid : List Bool)
    (tRev : ℕ) :
    (reg.revokeKey kid tRev).revokedAt? kid = some tRev := by
  simp [revokedAt?, revokeKey]

/-- Recording a revocation for `kidRev` does not affect a distinct key `kid ≠ kidRev`. -/
theorem IdentityRegistry.revokedAt?_revokeKey_ne (reg : IdentityRegistry) {kidRev kid : List Bool}
    (hne : kidRev ≠ kid) (tRev : ℕ) :
    (reg.revokeKey kidRev tRev).revokedAt? kid = reg.revokedAt? kid := by
  simp [revokedAt?, revokeKey, beq_eq_false_iff_ne.mpr hne]

/-! ### Section 4.3 / 5.4: Witness-Cosigned Merkle Transparency Log -/

/-- A witness-cosigned transparency log checkpoint committing to a Merkle root at a fixed tree
depth (Sections 2.1, 3.1, 4.3, 5.4, `main.tex:332–339, 483–485, 735–736, 857–860`). -/
@[ext]
structure WitnessedCheckpoint where
  /-- Canonical URL identifying the transparency log. -/
  logUrl : List Bool
  /-- Depth `d` of the Merkle tree (`Nat.clog 2 leaves.length`). -/
  treeDepth : ℕ
  /-- Merkle root digest computed over the logged entries. -/
  root : List Bool
  /-- Witness cosignatures `(witnessPk, signature)` over `checkpointSigInput`. -/
  witnessSigs : List (List Bool × List Bool)
  deriving DecidableEq, Repr, Inhabited

/-- Canonical bit-string message signed by each independent transparency-log witness:
binds `(logUrl, treeDepth, root)`. -/
@[expose] def checkpointSigInput (logUrl : List Bool) (treeDepth : ℕ)
    (root : List Bool) : List Bool :=
  encPair encBits (encPair encNat encBits) (logUrl, (treeDepth, root))

/-- `checkpointSigInput` is injective in `(logUrl, treeDepth, root)`. -/
theorem checkpointSigInput_injective :
    Function.Injective (fun p : List Bool × ℕ × List Bool =>
      checkpointSigInput p.1 p.2.1 p.2.2) :=
  (encPair encBits (encPair encNat encBits)).injective

/-- Verify that every required witness public key in `trustedWitnesses` has a valid signature on
`cp` (Section 3.1 / 5.4). Requiring `trustedWitnesses ≠ []` ensures non-vacuous witness cosigning.
-/
def verifyCheckpoint (witnessSig : WordSignatureScheme)
    (trustedWitnesses : List (List Bool)) (cp : WitnessedCheckpoint) : Bool :=
  !trustedWitnesses.isEmpty &&
    trustedWitnesses.all fun wpk =>
      cp.witnessSigs.any fun ws =>
        (ws.1 == wpk) &&
          witnessSig.verify wpk (checkpointSigInput cp.logUrl cp.treeDepth cp.root) ws.2

/-- Semantic characterization of `verifyCheckpoint`. -/
theorem verifyCheckpoint_eq_true_iff (witnessSig : WordSignatureScheme)
    (trustedWitnesses : List (List Bool)) (cp : WitnessedCheckpoint) :
    verifyCheckpoint witnessSig trustedWitnesses cp = true ↔
      trustedWitnesses ≠ [] ∧
      ∀ wpk ∈ trustedWitnesses, ∃ sig, (wpk, sig) ∈ cp.witnessSigs ∧
        witnessSig.verify wpk (checkpointSigInput cp.logUrl cp.treeDepth cp.root) sig = true := by
  unfold verifyCheckpoint
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true, List.any_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨hne, hall⟩
    refine ⟨hne, fun wpk hwpk => ?_⟩
    obtain ⟨⟨pk, sig⟩, hmem, hpk, hver⟩ := hall wpk hwpk
    subst hpk
    exact ⟨sig, hmem, hver⟩
  · rintro ⟨hne, hall⟩
    refine ⟨hne, fun wpk hwpk => ?_⟩
    obtain ⟨sig, hmem, hver⟩ := hall wpk hwpk
    exact ⟨(wpk, sig), hmem, rfl, hver⟩

/-- Canonical Merkle leaf encoding binding a signed `SelloEnvelope` to the transparency log's
assigned `integratedTime` (Sections 4.3 & 4.4, `main.tex:772–776`). -/
@[expose] def logLeaf (env : SelloEnvelope) (integratedTime : ℕ) : List Bool :=
  encPair encSelloEnvelope encNat (env, integratedTime)

/-- `logLeaf` is injective in `(env, integratedTime)`: modifying either the envelope or the
log-assigned integrated time produces a distinct Merkle leaf. -/
theorem logLeaf_injective :
    Function.Injective (fun p : SelloEnvelope × ℕ => logLeaf p.1 p.2) :=
  (encPair encSelloEnvelope encNat).injective

/-- Merkle inclusion proof returned by a transparency log for a logged Sello receipt
(Section 4.3, Step 7 & Verification Step 4, `main.tex:717, 735–736, 772–776`). -/
@[ext]
structure LogInclusionProof where
  /-- Leaf index `i` of the entry in the Merkle tree. -/
  leafIndex : ℕ
  /-- Transparency log's assigned integrated timestamp for this entry. -/
  integratedTime : ℕ
  /-- Merkle authentication path from leaf `leafIndex` to `checkpoint.root`. -/
  path : List (List Bool)
  /-- Witness-cosigned Merkle checkpoint against which the path is verified. -/
  checkpoint : WitnessedCheckpoint
  deriving DecidableEq, Repr, Inhabited

/-- Verify Merkle inclusion of `(env, proof.integratedTime)` against the witness-cosigned
checkpoint `proof.checkpoint` using `Cslib.Crypto.merkleVerify` (Section 4.3, Step 4). -/
def verifyLogInclusion (H : List Bool → List Bool → List Bool) (hashKey : List Bool)
    (witnessSig : WordSignatureScheme) (trustedWitnesses : List (List Bool))
    (env : SelloEnvelope) (proof : LogInclusionProof) : Bool :=
  verifyCheckpoint witnessSig trustedWitnesses proof.checkpoint &&
    merkleVerify H hashKey proof.checkpoint.treeDepth proof.checkpoint.root
      proof.leafIndex (logLeaf env proof.integratedTime) proof.path

/-- Semantic characterization of `verifyLogInclusion`. -/
theorem verifyLogInclusion_eq_true_iff (H : List Bool → List Bool → List Bool)
    (hashKey : List Bool) (witnessSig : WordSignatureScheme)
    (trustedWitnesses : List (List Bool)) (env : SelloEnvelope)
    (proof : LogInclusionProof) :
    verifyLogInclusion H hashKey witnessSig trustedWitnesses env proof = true ↔
      verifyCheckpoint witnessSig trustedWitnesses proof.checkpoint = true ∧
      merkleVerify H hashKey proof.checkpoint.treeDepth proof.checkpoint.root
        proof.leafIndex (logLeaf env proof.integratedTime) proof.path = true := by
  simp [verifyLogInclusion]

/-! ### Section 4.3: Service-Side Receipt Creation and Owner-Side Verification -/

/-- Service-side Sello receipt creation (Section 4.3, Steps 1–5, `main.tex:693–712`):
verifies the agent's JWS authorization token against `issuerPk`, builds the protected header with
`sello_token_ref = tokenHash (encAuthToken tok)`, seals `body` under `tok.claims.ownerHpkePk` with
`encProtectedHeader hdr` as HPKE AAD, and signs `(hdr, encryptedPayload)` with `serviceSk`.
Returns `none` if JWS token verification fails. -/
def createReceipt (tokSig serviceSig : WordSignatureScheme) (hpke : HPKEScheme)
    (tokenHash : List Bool → List Bool) (n : ℕ)
    (issuerPk serviceSk kid logUrl : List Bool)
    (tok : AuthToken) (body : ReceiptBody) : ProbComp (Option SelloEnvelope) :=
  if verifyAuthToken tokSig issuerPk tok then do
    let hdr : ProtectedHeader :=
      { alg := eddsaAlg
        kid := kid
        selloVersion := selloVersionV01
        selloTokenRef := tokenHash (encAuthToken tok)
        selloLogUrl := logUrl }
    let payload ← hpke.sealPayload n tok.claims.ownerHpkePk
      (encReceiptBody body) (encProtectedHeader hdr)
    let sig ← serviceSig.sign serviceSk (coseSigInput hdr payload)
    return some ⟨hdr, payload, sig⟩
  else
    return none

/-- Support characterization for `createReceipt`: when the authorization token passes verification,
any `(payload, sig)` supported by HPKE sealing and COSE\_Sign1 signing yields a supported receipt
envelope. -/
theorem mem_support_createReceipt_of_valid (tokSig serviceSig : WordSignatureScheme)
    (hpke : HPKEScheme) (tokenHash : List Bool → List Bool) (n : ℕ)
    (issuerPk serviceSk kid logUrl : List Bool)
    (tok : AuthToken) (body : ReceiptBody)
    (htok : verifyAuthToken tokSig issuerPk tok = true)
    {payload sig : List Bool}
    (hpayload : payload ∈ (ProbComp.eval (hpke.sealPayload n tok.claims.ownerHpkePk
      (encReceiptBody body)
      (encProtectedHeader ⟨eddsaAlg, kid, selloVersionV01,
        tokenHash (encAuthToken tok), logUrl⟩))).support)
    (hsig : sig ∈ (ProbComp.eval (serviceSig.sign serviceSk
      (coseSigInput ⟨eddsaAlg, kid, selloVersionV01,
        tokenHash (encAuthToken tok), logUrl⟩ payload))).support) :
    some ⟨⟨eddsaAlg, kid, selloVersionV01, tokenHash (encAuthToken tok), logUrl⟩, payload, sig⟩ ∈
      (ProbComp.eval (createReceipt tokSig serviceSig hpke tokenHash n
        issuerPk serviceSk kid logUrl tok body)).support := by
  rw [createReceipt, htok]
  simp only [↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
  exact ⟨payload, hpayload, sig, hsig, rfl⟩

/-- Owner-side Sello receipt verification (Section 4.3, Steps 1–7, `main.tex:720–750`, combined
with Section 4.4 integrated-time revocation, `main.tex:765–770`):
1. Matches `sello_token_ref` against `tokenHash (encAuthToken tok)` (Steps 1–2).
2. Verifies `sello_log_url` matches `queriedLogUrl` and `proof.checkpoint.logUrl` (Step 3).
3. Verifies witness-cosigned Merkle inclusion proof (Step 4).
4. Resolves signing service via `reg.resolveKey env.protectedHeader.kid` and rejects if
   `reg.isRevokedAt env.protectedHeader.kid proof.integratedTime` holds (Step 5 + §4.4).
5. Verifies the COSE\_Sign1 signature against the resolved service public key (Step 6).
6. Opens the HPKE payload under `ownerSk` with `encProtectedHeader env.protectedHeader` as AAD
   and strictly decodes the `ReceiptBody` (Step 7).

A receipt is valid (`= some body`) iff all checks succeed. -/
def verifyReceipt (serviceSig witnessSig : WordSignatureScheme) (hpke : HPKEScheme)
    (H : List Bool → List Bool → List Bool) (hashKey : List Bool)
    (tokenHash : List Bool → List Bool) (n : ℕ)
    (ownerSk : List Bool) (tok : AuthToken) (reg : IdentityRegistry)
    (trustedWitnesses : List (List Bool)) (queriedLogUrl : List Bool)
    (env : SelloEnvelope) (proof : LogInclusionProof) : Option ReceiptBody :=
  if env.protectedHeader.selloTokenRef != tokenHash (encAuthToken tok) then
    none
  else if env.protectedHeader.selloLogUrl != queriedLogUrl ||
      proof.checkpoint.logUrl != queriedLogUrl then
    none
  else if !verifyLogInclusion H hashKey witnessSig trustedWitnesses env proof then
    none
  else
    match reg.resolveKey env.protectedHeader.kid with
    | none => none
    | some entry =>
      if reg.isRevokedAt env.protectedHeader.kid proof.integratedTime then
        none
      else if !serviceSig.verify entry.publicKey
          (coseSigInput env.protectedHeader env.encryptedPayload) env.signature then
        none
      else
        match hpke.openPayload n ownerSk env.encryptedPayload
            (encProtectedHeader env.protectedHeader) with
        | none => none
        | some ptBytes => decReceiptBody.decode ptBytes

/-- Complete semantic characterization of owner-side receipt acceptance (`verifyReceipt = some b`).
-/
theorem verifyReceipt_eq_some_iff
    (serviceSig witnessSig : WordSignatureScheme) (hpke : HPKEScheme)
    (H : List Bool → List Bool → List Bool) (hashKey : List Bool)
    (tokenHash : List Bool → List Bool) (n : ℕ)
    (ownerSk : List Bool) (tok : AuthToken) (reg : IdentityRegistry)
    (trustedWitnesses : List (List Bool)) (queriedLogUrl : List Bool)
    (env : SelloEnvelope) (proof : LogInclusionProof) (body : ReceiptBody) :
    verifyReceipt serviceSig witnessSig hpke H hashKey tokenHash n ownerSk tok reg
      trustedWitnesses queriedLogUrl env proof = some body ↔
      env.protectedHeader.selloTokenRef = tokenHash (encAuthToken tok) ∧
      env.protectedHeader.selloLogUrl = queriedLogUrl ∧
      proof.checkpoint.logUrl = queriedLogUrl ∧
      verifyLogInclusion H hashKey witnessSig trustedWitnesses env proof = true ∧
      ∃ entry,
        reg.resolveKey env.protectedHeader.kid = some entry ∧
        reg.isRevokedAt env.protectedHeader.kid proof.integratedTime = false ∧
        serviceSig.verify entry.publicKey
          (coseSigInput env.protectedHeader env.encryptedPayload) env.signature = true ∧
        hpke.openPayload n ownerSk env.encryptedPayload
          (encProtectedHeader env.protectedHeader) = some (encReceiptBody body) := by
  unfold verifyReceipt
  by_cases htok : env.protectedHeader.selloTokenRef = tokenHash (encAuthToken tok)
  · simp only [htok, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, true_and]
    by_cases hlog : env.protectedHeader.selloLogUrl = queriedLogUrl ∧
        proof.checkpoint.logUrl = queriedLogUrl
    · rcases hlog with ⟨hlog1, hlog2⟩
      simp only [hlog1, hlog2, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
        true_and]
      by_cases hinc : verifyLogInclusion H hashKey witnessSig trustedWitnesses env proof = true
      · simp only [hinc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
        cases hres : reg.resolveKey env.protectedHeader.kid with
        | none => simp
        | some entry =>
          simp only [Option.some.injEq, exists_eq_left']
          by_cases hrev : reg.isRevokedAt env.protectedHeader.kid proof.integratedTime = false
          · simp only [hrev, Bool.false_eq_true, ↓reduceIte, true_and]
            by_cases hsig : serviceSig.verify entry.publicKey
                (coseSigInput env.protectedHeader env.encryptedPayload) env.signature = true
            · simp only [hsig, Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
              cases hopen : hpke.openPayload n ownerSk env.encryptedPayload
                  (encProtectedHeader env.protectedHeader) with
              | none => simp
              | some ptBytes =>
                simp only [Option.some.injEq, decReceiptBody.decode_eq_some_iff, eq_comm]
            · have hsigf : serviceSig.verify entry.publicKey
                  (coseSigInput env.protectedHeader env.encryptedPayload) env.signature = false :=
                Bool.eq_false_iff.mpr hsig
              simp [hsigf]
          · have hrevt : reg.isRevokedAt env.protectedHeader.kid proof.integratedTime = true :=
              Bool.eq_true_of_not_eq_false hrev
            simp [hrevt]
      · have hincf : verifyLogInclusion H hashKey witnessSig trustedWitnesses env proof = false :=
          Bool.eq_false_iff.mpr hinc
        simp [hincf]
    · have hlogb : ((env.protectedHeader.selloLogUrl != queriedLogUrl) ||
          (proof.checkpoint.logUrl != queriedLogUrl)) = true := by
        simp only [Bool.or_eq_true, bne_iff_ne, ne_eq]
        tauto
      simp only [hlogb, ↓reduceIte, reduceCtorEq, false_iff, not_and]
      intro h1 h2 _ _
      exact hlog ⟨h1, h2⟩
  · have htokb : (env.protectedHeader.selloTokenRef != tokenHash (encAuthToken tok)) = true :=
      bne_iff_ne.mpr htok
    simp [htokb, htok]

/-- **End-to-End Protocol Correctness (Section 4.3, `main.tex:691–750`)**:
If an owner holds a supported HPKE key pair `(ownerPk, ownerSk)`, a token issuer holds a supported
signing key pair and signs `tok` with `tok.claims.ownerHpkePk = ownerPk`, a registered service
creates a receipt `env` via `createReceipt` and appends `(env, integratedTime)` at index `i` of a
Merkle tree with constant-length digests whose root is cosigned by `trustedWitnesses`, and the
service's `kid` is not revoked at `integratedTime`, then `verifyReceipt` succeeds and recovers the
exact original `ReceiptBody`. -/
theorem verifyReceipt_createReceipt
    (tokSig serviceSig witnessSig : WordSignatureScheme) (hpke : HPKEScheme)
    (H : List Bool → List Bool → List Bool) (hashKey : List Bool) {ℓ : ℕ}
    (hlen : ∀ x, (H hashKey x).length = ℓ)
    (tokenHash : List Bool → List Bool) {n : ℕ}
    {ownerPk ownerSk issuerPk issuerSk svcPk svcSk : List Bool}
    (howner : (ownerPk, ownerSk) ∈ (ProbComp.eval (hpke.keyGen n)).support)
    (hissuer : (issuerPk, issuerSk) ∈ (ProbComp.eval (tokSig.keyGen n)).support)
    (hsvc : (svcPk, svcSk) ∈ (ProbComp.eval (serviceSig.keyGen n)).support)
    {tok : AuthToken} (hownerPk : tok.claims.ownerHpkePk = ownerPk)
    (htokSig : tok.signature ∈
      (ProbComp.eval (tokSig.sign issuerSk (encAuthTokenClaims tok.claims))).support)
    {reg : IdentityRegistry} {kid serviceId logUrl : List Bool}
    (hreg : reg.resolveKey kid = some ⟨kid, serviceId, svcPk⟩)
    {body : ReceiptBody} {env : SelloEnvelope}
    (henv : some env ∈ (ProbComp.eval (createReceipt tokSig serviceSig hpke tokenHash n
      issuerPk svcSk kid logUrl tok body)).support)
    {leaves : List (List Bool)} {i integratedTime : ℕ}
    (hi : i < leaves.length) (hleaf : leaves.getD i [] = logLeaf env integratedTime)
    {trustedWitnesses : List (List Bool)} {witnessSigs : List (List Bool × List Bool)}
    (hrev : reg.isRevokedAt kid integratedTime = false)
    (hwit : verifyCheckpoint witnessSig trustedWitnesses
      ⟨logUrl, Nat.clog 2 leaves.length, merkleRoot H hashKey leaves, witnessSigs⟩ = true) :
    verifyReceipt serviceSig witnessSig hpke H hashKey tokenHash n ownerSk tok reg
      trustedWitnesses logUrl env
      ⟨i, integratedTime, merklePath H hashKey leaves i,
        ⟨logUrl, Nat.clog 2 leaves.length, merkleRoot H hashKey leaves, witnessSigs⟩⟩ =
      some body := by
  have htokValid : verifyAuthToken tokSig issuerPk tok = true :=
    verifyAuthToken_of_sign tokSig hissuer tok.claims htokSig
  simp only [createReceipt, htokValid, ↓reduceIte, hownerPk, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff,
    Option.some.injEq] at henv
  obtain ⟨payload, hpayload, sig, hsig, rfl⟩ := henv
  rw [verifyReceipt_eq_some_iff]
  have hiPow : i < 2 ^ Nat.clog 2 leaves.length :=
    lt_of_lt_of_le hi (Nat.le_pow_clog (by decide) leaves.length)
  have hmerkle := merkleVerify_merklePath hlen leaves hiPow
  rw [hleaf] at hmerkle
  refine ⟨rfl, rfl, rfl, (verifyLogInclusion_eq_true_iff ..).mpr ⟨hwit, hmerkle⟩,
    ⟨kid, serviceId, svcPk⟩, hreg, hrev,
    serviceSig.verify_sign n svcPk svcSk hsvc _ sig hsig,
    hpke.openPayload_sealPayload n ownerPk ownerSk howner (encReceiptBody body) _ payload hpayload⟩

/-! ### Unconditional Non-Degenerate Structural Witness -/

/-- Concrete structural `WordSignatureScheme` inhabitant used exclusively for unconditional
non-vacuity witnesses of protocol definitions and correctness (authenticated by framed key/message
binding; not claimed to be cryptographically EUF-CMA). -/
def demoWordSig : WordSignatureScheme where
  keyGen _ := pure ([true, false], [false, true])
  sign sk msg := pure (encPair encBits encBits (sk, msg))
  verify pk msg sig :=
    (pk == [true, false]) && (sig == encPair encBits encBits ([false, true], msg))
  keyGen_ppt := (ComputableInPolyTime.const ([true, false], [false, true])).isPPTOn
  sign_ppt := (ComputableInPolyTime.of_enc_eq (encD := encBits)
    (ComputableInPolyTime.id' (encIn := encPair encBits encBits)) (fun _ => rfl)).isPPTOn
  verify_polyTime := by
    let T := List Bool × List Bool × List Bool
    let E : T ↪ List Bool := encPair encBits (encPair encBits encBits)
    have hpk : ComputableInPolyTime (fun p : T => p.1 == [true, false]) E encBool :=
      ComputableInPolyTime.beq (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.const _)
    have hexp : ComputableInPolyTime
        (fun p : T => encPair encBits encBits ([false, true], p.2.1)) E encBits :=
      ((ComputableInPolyTime.const ([false, true] : List Bool)).prod
        ((ComputableInPolyTime.snd _ _).fst')).of_enc_eq fun _ => rfl
    have hsig : ComputableInPolyTime
        (fun p : T => p.2.2 == encPair encBits encBits ([false, true], p.2.1)) E encBool :=
      ComputableInPolyTime.beq ((ComputableInPolyTime.snd _ _).snd') hexp
    exact hpk.bool_and' hsig
  verify_sign n pk sk hkeys msg sig hsig := by
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hkeys hsig
    rcases hkeys with ⟨rfl, rfl⟩
    subst hsig
    simp

@[simp]
theorem demoWordSig_keyGen (n : ℕ) :
    demoWordSig.keyGen n = pure ([true, false], [false, true]) := by
  simp [demoWordSig]

@[simp]
theorem demoWordSig_sign (sk msg : List Bool) :
    demoWordSig.sign sk msg = pure (encPair encBits encBits (sk, msg)) := by
  simp [demoWordSig]

@[simp]
theorem demoWordSig_verify (pk msg sig : List Bool) :
    demoWordSig.verify pk msg sig =
      ((pk == [true, false]) && (sig == encPair encBits encBits ([false, true], msg))) := by
  simp [demoWordSig]

/-- Concrete structural `HPKEScheme` inhabitant used exclusively for unconditional non-vacuity
witnesses of protocol definitions and correctness (enforces key and AAD matching on open; not
claimed to be cryptographically IND-CCA2). -/
def demoHPKE : HPKEScheme where
  keyGen _ := pure ([true, true], [false, false])
  sealPayload _ pk pt aad := pure (encPair encBits (encPair encBits encBits) (pk, (pt, aad)))
  openPayload _ sk ct aad :=
    if (sk == [false, false]) && (unframe ct == [true, true]) &&
        (dropFrame (dropFrame ct) == aad) then
      some (unframe (dropFrame ct))
    else
      none
  keyGen_ppt := (ComputableInPolyTime.const ([true, true], [false, false])).isPPTOn
  sealPayload_ppt := by
    let T := ℕ × List Bool × List Bool × List Bool
    let E : T ↪ List Bool := encPair encUnary (encPair encBits (encPair encBits encBits))
    have hsnd : ComputableInPolyTime (fun p : T => p.2) E
        (encPair encBits (encPair encBits encBits)) :=
      ComputableInPolyTime.snd _ _
    exact (ComputableInPolyTime.of_enc_eq (encD := encBits)
      (g := fun p : T => encPair encBits (encPair encBits encBits) p.2) hsnd
      (fun _ => rfl)).isPPTOn
  openPayload_polyTime := by
    let T := ℕ × List Bool × List Bool × List Bool
    let E : T ↪ List Bool := encPair encUnary (encPair encBits (encPair encBits encBits))
    have hsk : ComputableInPolyTime (fun p : T => p.2.1) E encBits :=
      (ComputableInPolyTime.snd _ _).fst'
    have hct : ComputableInPolyTime (fun p : T => p.2.2.1) E encBits :=
      (ComputableInPolyTime.snd _ _).snd'.fst'
    have haad : ComputableInPolyTime (fun p : T => p.2.2.2) E encBits :=
      (ComputableInPolyTime.snd _ _).snd'.snd'
    have hcond1 := ComputableInPolyTime.beq hsk (ComputableInPolyTime.const [false, false])
    have hcond2 := ComputableInPolyTime.beq (ComputableInPolyTime.unframe.comp hct)
      (ComputableInPolyTime.const [true, true])
    have hdrop1 := ComputableInPolyTime.dropFrame.comp hct
    have hcond3 := ComputableInPolyTime.beq (ComputableInPolyTime.dropFrame.comp hdrop1) haad
    have hcond := (hcond1.bool_and' hcond2).bool_and' hcond3
    have hsome := (ComputableInPolyTime.optionSome encBits).comp
      (ComputableInPolyTime.unframe.comp hdrop1)
    exact hcond.ite hsome (ComputableInPolyTime.const none)
  openPayload_sealPayload n pk sk hkeys pt aad ct hct := by
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hkeys hct
    rcases hkeys with ⟨rfl, rfl⟩
    subst hct
    simp only [encPair_apply, encBits_apply, unframe_frame_append, dropFrame_frame_append,
      beq_self_eq_true, Bool.and_self, ↓reduceIte]

@[simp]
theorem demoHPKE_keyGen (n : ℕ) :
    demoHPKE.keyGen n = pure ([true, true], [false, false]) := by
  simp [demoHPKE]

@[simp]
theorem demoHPKE_sealPayload (n : ℕ) (pk pt aad : List Bool) :
    demoHPKE.sealPayload n pk pt aad =
      pure (encPair encBits (encPair encBits encBits) (pk, (pt, aad))) := by
  simp [demoHPKE]

/-- **Unconditional Non-Vacuity Witness**: the full Sello protocol (JWS token issuance, HPKE
sealing with protected-header AAD, COSE\_Sign1 signing, Merkle tree commitment, witness cosigning,
and owner-side verification) is jointly satisfiable on a non-degenerate action body, service key
entry, and witnessed log. -/
theorem demoProtocol_nonvacuous :
    let body : ReceiptBody :=
      { agentIdentifier := [true, false, true]
        actionType := [false, true, true]
        actionInputHash := List.replicate 8 true
        actionOutputHash := List.replicate 8 false
        resultStatus := .success
        timestamp := 1780000000500
        serviceDefinedFields := some [true, true] }
    let claims : AuthTokenClaims :=
      { extraClaims := [true, false, false, true]
        ownerHpkePk := [true, true]
        selloLogs := [[true, true, false]] }
    let tok : AuthToken :=
      ⟨claims, encPair encBits encBits ([false, true], encAuthTokenClaims claims)⟩
    let reg : IdentityRegistry :=
      { entries := [⟨[true], [false, true], [true, false]⟩]
        revoked := [] }
    let H : List Bool → List Bool → List Bool := fun _ x => [x.length % 2 == 0, true]
    ∃ env proof,
      some env ∈ (ProbComp.eval (createReceipt demoWordSig demoWordSig demoHPKE id 4
        [true, false] [false, true] [true] [true, true, false] tok body)).support ∧
      verifyReceipt demoWordSig demoWordSig demoHPKE H [true, false] id 4
        [false, false] tok reg [[true, false]] [true, true, false] env proof = some body := by
  intro body claims tok reg H
  let hdr : ProtectedHeader :=
    { alg := eddsaAlg
      kid := [true]
      selloVersion := selloVersionV01
      selloTokenRef := encAuthToken tok
      selloLogUrl := [true, true, false] }
  let payload := encPair encBits (encPair encBits encBits)
    ([true, true], (encReceiptBody body, encProtectedHeader hdr))
  let sig := encPair encBits encBits ([false, true], coseSigInput hdr payload)
  let env : SelloEnvelope := ⟨hdr, payload, sig⟩
  let leaves : List (List Bool) := [logLeaf env 1780000001]
  let root := merkleRoot H [true, false] leaves
  let wsig := encPair encBits encBits
    ([false, true], checkpointSigInput [true, true, false] (Nat.clog 2 leaves.length) root)
  let cp : WitnessedCheckpoint :=
    ⟨[true, true, false], Nat.clog 2 leaves.length, root, [([true, false], wsig)]⟩
  let proof : LogInclusionProof := ⟨0, 1780000001, merklePath H [true, false] leaves 0, cp⟩
  have henv : some env ∈ (ProbComp.eval (createReceipt demoWordSig demoWordSig demoHPKE id 4
      [true, false] [false, true] [true] [true, true, false] tok body)).support := by
    have htok : verifyAuthToken demoWordSig [true, false] tok = true := by
      simp [verifyAuthToken, demoWordSig, tok]
    rw [createReceipt, htok]
    simp only [↓reduceIte, demoHPKE, demoWordSig, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    exact ⟨payload, rfl, sig, rfl, rfl⟩
  refine ⟨env, proof, henv, ?_⟩
  exact verifyReceipt_createReceipt demoWordSig demoWordSig demoWordSig demoHPKE H [true, false]
    (ℓ := 2) (fun _ => rfl) id (n := 4)
    (ownerPk := [true, true]) (ownerSk := [false, false])
    (issuerPk := [true, false]) (issuerSk := [false, true])
    (svcPk := [true, false]) (svcSk := [false, true])
    (by simp [demoHPKE]) (by simp [demoWordSig]) (by simp [demoWordSig])
    rfl (by simp [demoWordSig, tok])
    (serviceId := [false, true]) (by simp [IdentityRegistry.resolveKey, reg])
    (env := env) henv (leaves := leaves) (i := 0) (integratedTime := 1780000001)
    (by simp [leaves]) (by simp [leaves])
    (by simp [IdentityRegistry.isRevokedAt, IdentityRegistry.revokedAt?, reg])
    (by simp [verifyCheckpoint, demoWordSig, wsig, root])

end Papers.arxiv_2606_04193
