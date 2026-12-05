module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saee Desai, Tom Shimoni, Eddie Cameron,
   David Akamine, Aniketh Chunduri, "Towards Post-Quantum Secure Pharmacovigilance with ML-KEM
   and ML-DSA", arXiv:2606.09412, https://arxiv.org/abs/2606.09412. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.Encryption.KEMDEM
public import CslibFrontier.Crypto.Computational.Signature.Scheme

/-!
# Post-Quantum Pharmacovigilance Data Pipeline: Definitions and Correctness

This module formalizes the core cryptographic pipeline architecture and Algorithm 1 ("Secure Data
Transmission Pipeline") from Saee Desai, Tom Shimoni, Eddie Cameron, David Akamine, and Aniketh
Chunduri, *Towards Post-Quantum Secure Pharmacovigilance with ML-KEM and ML-DSA*
(`arXiv:2606.09412`, Sections 4–5, `main.tex:104–269`).

The pipeline composes four canonical cryptographic primitives on top of `CslibFrontier.Crypto`:
1. A key encapsulation mechanism `kem : Cslib.Crypto.KEM` (instantiated in the paper by
   ML-KEM-768, `main.tex:43,131–132,182`),
2. A key derivation function `kdf : SS → K` (instantiated by HKDF-SHA-256,
   `main.tex:43,134–135,184`),
3. A symmetric authenticated cipher `cipher : Cslib.Crypto.Cipher` (instantiated by AES-256-GCM
   operating on raw byte streams across TXT, CSV, JSON, and PDF files,
   `main.tex:43,137–138,167–169,210–213`), and
4. A digital signature scheme `sig : Cslib.Crypto.Signature.Scheme` signing the encrypted payload
   (instantiated by ML-DSA-65, `main.tex:43,140–141,182`).

## Main definitions

* `Papers.arxiv_2606_09412.FileFormat`: the four pharmacovigilance file formats (TXT, CSV, JSON,
  PDF; `main.tex:169,212`).
* `Papers.arxiv_2606_09412.FileCodec`: raw byte-stream encoding/decoding interface for format
  independence (`main.tex:169,212`).
* `Papers.arxiv_2606_09412.StandardMetadata`: structured packet metadata (`filename`, `format`,
  `source`, `timestamp`, `byteSize`; `main.tex:212,222,446`).
* `Papers.arxiv_2606_09412.Packet`: transmitted payload tuple `(ctKem, ctAes, sig, metadata)`
  (`main.tex:216–223,245`).
* `Papers.arxiv_2606_09412.deriveKEM`: composition of a KEM with a key derivation function.
* `Papers.arxiv_2606_09412.Pipeline`: the four-primitive pharmacovigilance pipeline, together
  with `Pipeline.hybridPKE`, `Pipeline.send`, `Pipeline.receive` (§4.3 verify-then-decapsulate),
  and `Pipeline.receiveAlg1` (Algorithm 1 decapsulate-then-verify).

## Main results

* `Papers.arxiv_2606_09412.deriveKEM_correct`: composing a correct KEM with any KDF preserves
  KEM correctness.
* `Papers.arxiv_2606_09412.Pipeline.receiveAlg1_eq_receive`: Algorithm 1's receiver order
  (`main.tex:250–264`) and Section 4.3's receiver order (`main.tex:152–161`) compute identical
  results on every packet.
* `Papers.arxiv_2606_09412.Pipeline.correct`: end-to-end correctness of Algorithm 1
  (`main.tex:229`) whenever the KEM, cipher, and signature scheme are correct.
* `Papers.arxiv_2606_09412.Pipeline.format_roundtrip`: format-independent byte-stream
  reconstruction across arbitrary file formats (`main.tex:167–169,210–213`).
-/

public section

namespace Papers.arxiv_2606_09412

open Cslib Cslib.Crypto

/-! ### Supported File Formats, Byte-Stream Codec, and Metadata -/

/-- The four pharmacovigilance file formats supported by the pipeline
(`main.tex:43,169,212`). -/
inductive FileFormat : Type where
  | txt
  | csv
  | json
  | pdf
  deriving DecidableEq, Repr

/-- A byte-stream serializer/deserializer allowing the cryptographic layer to treat arbitrary file
formats uniformly as raw bit/byte sequences (`main.tex:167–169,210–213`). -/
structure FileCodec (File : Type) where
  /-- Encode a structured file into a raw bit stream. -/
  encode : File → List Bool
  /-- Reconstruct the file from its decrypted raw bit stream. -/
  decode : List Bool → Option File
  /-- Honest encoding followed by decoding recovers the original file. -/
  roundtrip : ∀ f : File, decode (encode f) = some f

/-- Structured metadata attached to transmitted pharmacovigilance payloads
(`main.tex:212,222,446`). -/
@[ext]
structure StandardMetadata where
  /-- Original file name. -/
  filename : String
  /-- File format tag (TXT, CSV, JSON, or PDF). -/
  format : FileFormat
  /-- Originating hospital or source identifier. -/
  source : String
  /-- Transmission timestamp. -/
  timestamp : ℕ
  /-- Payload size in bytes. -/
  byteSize : ℕ
  deriving DecidableEq, Repr

/-- A structured network packet transmitted from the hospital to the gateway and pharmaceutical
receiver (`main.tex:216–223,245`). -/
@[ext]
structure Packet (CT C Sig Meta : Type) where
  /-- Post-quantum KEM ciphertext (ML-KEM). -/
  ctKem : CT
  /-- Authenticated symmetric ciphertext (AES-256-GCM nonce + tag + ciphertext). -/
  ctAes : C
  /-- Digital signature over `ctAes` (ML-DSA). -/
  sig : Sig
  /-- Associated payload metadata. -/
  metadata : Meta
  deriving DecidableEq

/-- Replace only the metadata field of a transmitted packet (`main.tex:299–300,446`). -/
def Packet.withMetadata {CT C Sig Meta : Type} (pkt : Packet CT C Sig Meta) (md' : Meta) :
    Packet CT C Sig Meta :=
  { pkt with metadata := md' }

@[simp]
theorem Packet.withMetadata_ctKem {CT C Sig Meta : Type} (pkt : Packet CT C Sig Meta)
    (md' : Meta) : (pkt.withMetadata md').ctKem = pkt.ctKem := by rfl

@[simp]
theorem Packet.withMetadata_ctAes {CT C Sig Meta : Type} (pkt : Packet CT C Sig Meta)
    (md' : Meta) : (pkt.withMetadata md').ctAes = pkt.ctAes := by rfl

@[simp]
theorem Packet.withMetadata_sig {CT C Sig Meta : Type} (pkt : Packet CT C Sig Meta)
    (md' : Meta) : (pkt.withMetadata md').sig = pkt.sig := by rfl

@[simp]
theorem Packet.withMetadata_metadata {CT C Sig Meta : Type} (pkt : Packet CT C Sig Meta)
    (md' : Meta) : (pkt.withMetadata md').metadata = md' := by rfl

/-! ### KDF-Derived KEM Composition -/

/-- Composing a KEM `E` with a deterministic key derivation function `kdf : SS → K` (modeling
ML-KEM followed by HKDF-SHA-256 in Algorithm 1, `main.tex:234–237,251–254`). -/
def deriveKEM {PK SK CT SS K : Type} (E : KEM PK SK CT SS) (kdf : SS → K) : KEM PK SK CT K where
  keyGen := E.keyGen
  encaps pk := do
    let ck ← E.encaps pk
    return (ck.1, kdf ck.2)
  decaps sk ct := (E.decaps sk ct).map kdf

@[simp]
theorem deriveKEM_keyGen {PK SK CT SS K : Type} (E : KEM PK SK CT SS) (kdf : SS → K) :
    (deriveKEM E kdf).keyGen = E.keyGen := by rfl

theorem deriveKEM_encaps {PK SK CT SS K : Type} (E : KEM PK SK CT SS) (kdf : SS → K) (pk : PK) :
    (deriveKEM E kdf).encaps pk = (do let ck ← E.encaps pk; return (ck.1, kdf ck.2)) := by rfl

@[simp]
theorem deriveKEM_decaps {PK SK CT SS K : Type} (E : KEM PK SK CT SS) (kdf : SS → K)
    (sk : SK) (ct : CT) :
    (deriveKEM E kdf).decaps sk ct = (E.decaps sk ct).map kdf := by rfl

/-- Semantic distribution of `deriveKEM` encapsulation. -/
theorem eval_deriveKEM_encaps {PK SK CT SS K : Type} (E : KEM PK SK CT SS) (kdf : SS → K)
    (pk : PK) :
    ProbComp.eval ((deriveKEM E kdf).encaps pk) =
      (ProbComp.eval (E.encaps pk)).map fun ck => (ck.1, kdf ck.2) := by
  simp only [deriveKEM, ProbComp.eval_bind, ProbComp.eval_pure]
  rfl

/-- If the underlying KEM is correct, then composing it with any KDF preserves KEM correctness
(`main.tex:234–237,251–254`). -/
theorem deriveKEM_correct {PK SK CT SS K : Type} {E : KEM PK SK CT SS} (kdf : SS → K)
    (hE : E.Correct) : (deriveKEM E kdf).Correct := by
  intro keys hkeys ck hck
  simp only [deriveKEM, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.support_pure, Set.mem_singleton_iff] at hck
  obtain ⟨orig, horig, rfl⟩ := hck
  simp only [deriveKEM, hE keys hkeys orig horig, Option.map_some]

/-! ### Pharmacovigilance Secure Data Transmission Pipeline (Algorithm 1) -/

/-- The four-primitive post-quantum pharmacovigilance pipeline (`main.tex:126–161,225–266`),
combining a KEM, a key derivation function, a symmetric cipher, and a signature scheme over
symmetric ciphertexts. -/
@[ext]
structure Pipeline (PK_kem SK_kem CT_kem SS K M C PK_sig SK_sig Sig Meta : Type) where
  /-- Post-quantum key encapsulation mechanism (ML-KEM-768 in the paper). -/
  kem : KEM PK_kem SK_kem CT_kem SS
  /-- Key derivation function mapping KEM shared secrets to symmetric keys (HKDF-SHA-256). -/
  kdf : SS → K
  /-- Symmetric authenticated cipher encrypting raw file payloads (AES-256-GCM). -/
  cipher : Cipher K M C
  /-- Digital signature scheme authenticating the encrypted payload `ctAes` (ML-DSA-65). -/
  sig : Signature.Scheme PK_sig SK_sig C Sig

namespace Pipeline

variable {PK_kem SK_kem CT_kem SS K M C PK_sig SK_sig Sig Meta : Type}
variable (P : Pipeline PK_kem SK_kem CT_kem SS K M C PK_sig SK_sig Sig Meta)

/-- The underlying KEM–KDF–DEM hybrid public-key encryption scheme induced by `P`, reusing
`Cslib.Crypto.KEM.hybrid`. -/
def hybridPKE : PKE PK_kem SK_kem M (CT_kem × C) :=
  (deriveKEM P.kem P.kdf).hybrid P.cipher

theorem hybridPKE_eq : P.hybridPKE = (deriveKEM P.kem P.kdf).hybrid P.cipher := by rfl

theorem hybridPKE_keyGen : P.hybridPKE.keyGen = P.kem.keyGen := by rfl

theorem hybridPKE_encrypt (pkKem : PK_kem) (file : M) :
    P.hybridPKE.encrypt pkKem file = (do
      let encapsulated ← (deriveKEM P.kem P.kdf).encaps pkKem
      let ctAes ← P.cipher.encrypt encapsulated.2 file
      return (encapsulated.1, ctAes)) := by rfl

theorem hybridPKE_decrypt (skKem : SK_kem) (ct : CT_kem × C) :
    P.hybridPKE.decrypt skKem ct =
      ((P.kem.decaps skKem ct.1).map P.kdf).bind fun k => P.cipher.decrypt k ct.2 := by rfl

/-- Correctness of the underlying KEM–KDF–DEM hybrid public-key encryption core, proved directly
from `Cslib.Crypto.KEM.hybrid_correct` and `deriveKEM_correct`. -/
theorem hybridPKE_correct (hKem : P.kem.Correct) (hCipher : P.cipher.Correct) :
    P.hybridPKE.Correct :=
  KEM.hybrid_correct (deriveKEM_correct P.kdf hKem) hCipher

/-- Sender side (Hospital) of Algorithm 1 (`main.tex:130–145,231–245`): encapsulate a shared secret
under `pkKem`, derive the symmetric key via `kdf`, encrypt `file`, sign the encrypted payload
`ctAes` with `skSig`, and attach `md`. -/
def send (pkKem : PK_kem) (skSig : SK_sig) (file : M) (md : Meta) :
    ProbComp (Packet CT_kem C Sig Meta) := do
  let (ctKem, ss) ← P.kem.encaps pkKem
  let kAes := P.kdf ss
  let ctAes ← P.cipher.encrypt kAes file
  let σ ← P.sig.sign skSig ctAes
  return ⟨ctKem, ctAes, σ, md⟩

/-- Semantic distribution of `Pipeline.send`. -/
theorem eval_send (pkKem : PK_kem) (skSig : SK_sig) (file : M) (md : Meta) :
    ProbComp.eval (P.send pkKem skSig file md) =
      (ProbComp.eval (P.kem.encaps pkKem)).bind fun ck =>
        (ProbComp.eval (P.cipher.encrypt (P.kdf ck.2) file)).bind fun ctAes =>
          (ProbComp.eval (P.sig.sign skSig ctAes)).map fun σ => ⟨ck.1, ctAes, σ, md⟩ := by
  simp only [send, ProbComp.eval_bind, ProbComp.eval_pure]
  rfl

/-- Receiver side following Section 4.3 (`main.tex:148–161`): verify the digital signature on
`pkt.ctAes` under `pkSig`, decapsulate `pkt.ctKem` with `skKem`, derive the symmetric key via
`kdf`, decrypt `pkt.ctAes`, and return `(file, pkt.metadata)`. -/
def receive (skKem : SK_kem) (pkSig : PK_sig) (pkt : Packet CT_kem C Sig Meta) :
    Option (M × Meta) :=
  if P.sig.verify pkSig pkt.ctAes pkt.sig then
    (P.kem.decaps skKem pkt.ctKem).bind fun ss =>
      (P.cipher.decrypt (P.kdf ss) pkt.ctAes).map fun file => (file, pkt.metadata)
  else
    none

/-- Receiver side following Algorithm 1 (`main.tex:248–264`): decapsulate `pkt.ctKem` and derive
`kAes` first, then check `Verify(ctAes, σ)` and decrypt `pkt.ctAes`. -/
def receiveAlg1 (skKem : SK_kem) (pkSig : PK_sig) (pkt : Packet CT_kem C Sig Meta) :
    Option (M × Meta) :=
  (P.kem.decaps skKem pkt.ctKem).bind fun ss =>
    let kAes := P.kdf ss
    if P.sig.verify pkSig pkt.ctAes pkt.sig then
      (P.cipher.decrypt kAes pkt.ctAes).map fun file => (file, pkt.metadata)
    else
      none

/-- Algorithm 1's decapsulate-then-verify order (`main.tex:250–264`) and Section 4.3's
verify-then-decapsulate order (`main.tex:152–161`) are extensionally identical on all inputs. -/
theorem receiveAlg1_eq_receive (skKem : SK_kem) (pkSig : PK_sig)
    (pkt : Packet CT_kem C Sig Meta) :
    P.receiveAlg1 skKem pkSig pkt = P.receive skKem pkSig pkt := by
  unfold receiveAlg1 receive
  cases hdec : P.kem.decaps skKem pkt.ctKem <;>
    cases hv : P.sig.verify pkSig pkt.ctAes pkt.sig <;> rfl

/-- Signature verification failure causes immediate packet rejection (`main.tex:154,257–259`). -/
theorem receive_eq_none_of_verify_false (skKem : SK_kem) (pkSig : PK_sig)
    (pkt : Packet CT_kem C Sig Meta) (h : P.sig.verify pkSig pkt.ctAes pkt.sig = false) :
    P.receive skKem pkSig pkt = none := by
  simp [receive, h]

/-- KEM decapsulation rejection causes packet rejection (`main.tex:157,251`). -/
theorem receive_eq_none_of_decaps_none (skKem : SK_kem) (pkSig : PK_sig)
    (pkt : Packet CT_kem C Sig Meta) (h : P.kem.decaps skKem pkt.ctKem = none) :
    P.receive skKem pkSig pkt = none := by
  simp [receive, h]

/-- Symmetric decryption / AEAD authentication failure causes packet rejection
(`main.tex:160,262,294`). -/
theorem receive_eq_none_of_decrypt_none (skKem : SK_kem) (pkSig : PK_sig)
    (pkt : Packet CT_kem C Sig Meta) {ss : SS}
    (hdec : P.kem.decaps skKem pkt.ctKem = some ss)
    (hfail : P.cipher.decrypt (P.kdf ss) pkt.ctAes = none) :
    P.receive skKem pkSig pkt = none := by
  simp [receive, hdec, hfail]

/-- Any accepted packet necessarily passes digital signature verification under `pkSig`. -/
theorem verify_eq_true_of_receive_isSome {skKem : SK_kem} {pkSig : PK_sig}
    {pkt : Packet CT_kem C Sig Meta} (h : (P.receive skKem pkSig pkt).isSome = true) :
    P.sig.verify pkSig pkt.ctAes pkt.sig = true := by
  cases hv : P.sig.verify pkSig pkt.ctAes pkt.sig with
  | true => rfl
  | false => simp [receive, hv] at h

/-- Any accepted packet decapsulates to a shared secret under which the symmetric cipher accepts
`pkt.ctAes` (`main.tex:156–161,250–264`). -/
theorem exists_decaps_decrypt_of_receive_eq_some {skKem : SK_kem} {pkSig : PK_sig}
    {pkt : Packet CT_kem C Sig Meta} {file : M} {md : Meta}
    (h : P.receive skKem pkSig pkt = some (file, md)) :
    P.sig.verify pkSig pkt.ctAes pkt.sig = true ∧
      pkt.metadata = md ∧
      ∃ ss, P.kem.decaps skKem pkt.ctKem = some ss ∧
        P.cipher.decrypt (P.kdf ss) pkt.ctAes = some file := by
  unfold receive at h
  split at h
  · rename_i hv
    cases hdec : P.kem.decaps skKem pkt.ctKem with
    | none => simp [hdec] at h
    | some ss =>
      cases hct : P.cipher.decrypt (P.kdf ss) pkt.ctAes with
      | none => simp [hdec, hct] at h
      | some f =>
        simp only [hdec, hct, Option.bind_some, Option.map_some, Option.some.injEq,
          Prod.mk.injEq] at h
        exact ⟨hv, h.2, ss, rfl, h.1 ▸ hct⟩
  · simp at h

/-- Replacing a packet's metadata commutes with `receive`, leaving verification, decapsulation,
and decryption unchanged (`main.tex:299–300,446`). -/
theorem receive_withMetadata (skKem : SK_kem) (pkSig : PK_sig)
    (pkt : Packet CT_kem C Sig Meta) (md' : Meta) :
    P.receive skKem pkSig (pkt.withMetadata md') =
      (P.receive skKem pkSig pkt).map fun fm => (fm.1, md') := by
  unfold receive
  simp only [Packet.withMetadata_ctAes, Packet.withMetadata_sig, Packet.withMetadata_ctKem,
    Packet.withMetadata_metadata]
  cases hv : P.sig.verify pkSig pkt.ctAes pkt.sig with
  | false => simp
  | true =>
    cases hdec : P.kem.decaps skKem pkt.ctKem with
    | none => simp
    | some ss =>
      simp [Function.comp_def]

/-- **End-to-End Correctness of Algorithm 1** (`main.tex:229`): whenever the KEM, symmetric cipher,
and signature scheme are correct, every honestly generated key pair and transmitted packet is
verified and decrypted to the exact input file and metadata. -/
theorem correct (hKem : P.kem.Correct) (hCipher : P.cipher.Correct) (hSig : P.sig.Correct) :
    ∀ kemKeys ∈ (ProbComp.eval P.kem.keyGen).support,
      ∀ sigKeys ∈ (ProbComp.eval P.sig.keyGen).support,
        ∀ file md,
          ∀ pkt ∈ (ProbComp.eval (P.send kemKeys.1 sigKeys.2 file md)).support,
            P.receive kemKeys.2 sigKeys.1 pkt = some (file, md) := by
  intro kemKeys hKemKeys sigKeys hSigKeys file md pkt hpkt
  simp only [send, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.support_pure, Set.mem_singleton_iff] at hpkt
  obtain ⟨⟨ctKem, ss⟩, hEnc, ctAes, hCt, σ, hSig', rfl⟩ := hpkt
  have hDec : P.kem.decaps kemKeys.2 ctKem = some ss := hKem kemKeys hKemKeys (ctKem, ss) hEnc
  have hPlain : P.cipher.decrypt (P.kdf ss) ctAes = some file := hCipher (P.kdf ss) file ctAes hCt
  have hVer : P.sig.verify sigKeys.1 ctAes σ = true := hSig sigKeys hSigKeys ctAes σ hSig'
  simp only [receive, hVer, ↓reduceIte, hDec, Option.bind_some, hPlain, Option.map_some]

/-- **Format-Independent Reconstruction** (`main.tex:167–169,210–213`): when the pipeline operates
on raw bit/byte streams (`M = List Bool`), any file format equipped with a `FileCodec` (such as
TXT, CSV, JSON, or PDF) round-trips faithfully through `send`, `receive`, and `codec.decode`. -/
theorem format_roundtrip
    {P : Pipeline PK_kem SK_kem CT_kem SS K (List Bool) C PK_sig SK_sig Sig Meta}
    (hKem : P.kem.Correct) (hCipher : P.cipher.Correct) (hSig : P.sig.Correct)
    {File : Type} (codec : FileCodec File)
    {kemKeys : PK_kem × SK_kem} (hKemKeys : kemKeys ∈ (ProbComp.eval P.kem.keyGen).support)
    {sigKeys : PK_sig × SK_sig} (hSigKeys : sigKeys ∈ (ProbComp.eval P.sig.keyGen).support)
    (file : File) (md : Meta) {pkt : Packet CT_kem C Sig Meta}
    (hpkt : pkt ∈ (ProbComp.eval (P.send kemKeys.1 sigKeys.2 (codec.encode file) md)).support) :
    (P.receive kemKeys.2 sigKeys.1 pkt).bind (fun fm => (codec.decode fm.1).map (·, fm.2)) =
      some (file, md) := by
  rw [P.correct hKem hCipher hSig kemKeys hKemKeys sigKeys hSigKeys (codec.encode file) md pkt
    hpkt]
  simp only [Option.bind_some, codec.roundtrip file, Option.map_some]

end Pipeline

end Papers.arxiv_2606_09412
