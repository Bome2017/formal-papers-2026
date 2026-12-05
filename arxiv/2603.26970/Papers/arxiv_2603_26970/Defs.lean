module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian Sheng Wang, "HFIPay:
   Privacy-Preserving, Cross-Chain Cryptocurrency Payments to Human-Friendly Identifiers",
   arXiv:2603.26970, https://arxiv.org/abs/2603.26970. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Primitives.ByteString
public import CslibFrontier.Crypto.Primitives.Hash.Keccak
public import CslibFrontier.Crypto.Primitives.Hash.SHA2
import Mathlib.Tactic.Ring

/-!
# HFIPay Protocol Definitions, Canonical Encodings, and Address Derivations

Core mathematical objects for *HFIPay: Privacy-Preserving, Cross-Chain Cryptocurrency Payments to
Human-Friendly Identifiers* (`arXiv:2603.26970`, Sections 2–5).

## Main definitions

* `Papers.arxiv_2603_26970.encodeFields`: canonical injective byte-stuffed serialization of
  ordered field lists (Table 1, `main.tex:289-305`).
* `Papers.arxiv_2603_26970.ProtocolParams`: abstract domain-separated hash, deterministic root
  derivation, identifier normalization, and address derivation parameters.
* `Papers.arxiv_2603_26970.PaymentRequest`, `RecipientIdentity`, `DirectoryEntry`,
  `RelayDirectory`, `BindingAttestation`, `BindingLayer`: the five protocol roles from Section 2.1
  (`main.tex:141-184`).
* `Papers.arxiv_2603_26970.keccak256Bytes`, `evmCreate2Address`, `solanaFindPDA`: EVM CREATE2
  and Solana PDA address derivations (`main.tex:414-430`), built directly on
  `Cslib.Crypto.Keccak.byteSponge` and `Cslib.Crypto.SHA2.sha256Bytes`.
* `Papers.arxiv_2603_26970.nvmEvmAddress`, `nvmSvmAddress`, `nvmBvmAddress`,
  `nvmNativeAddress`: n-VM cross-chain address derivations (`main.tex:580-585`).
* `Papers.arxiv_2603_26970.QuoteRelation`, `ClaimRelation`, `CrossClaimRelation`: the quote
  relation $\Phi_{\mathsf{quote}}$ (`main.tex:374-380`), same-chain claim relation
  $\Phi_{\mathsf{claim}}$ (`main.tex:481-487`), and cross-chain claim relation
  (`main.tex:603-612`).
* `Papers.arxiv_2603_26970.ObserverView`, `PreClaimView`, `PublicMetadata`: public on-chain
  observer views for G1 and G2 (`main.tex:706-713, 760-763`).

## Main results

* `Papers.arxiv_2603_26970.encodeFields_injective`: injectivity of canonical field serialization.
* `Papers.arxiv_2603_26970.bytesToBitsBE_injective`: injectivity of big-endian byte-to-bit
  conversion from `Cslib.Crypto.bytesToBitsBE`.
* `Papers.arxiv_2603_26970.encodeTagged_ne_of_tag_ne`: domain separation across distinct tags.
* `Papers.arxiv_2603_26970.length_keccak256Bytes`, `length_evmCreate2Address`,
  `length_nvmEvmAddress`, `length_nvmSvmAddress`, `length_nvmBvmAddress`: byte-width invariants.
-/

public section

namespace Papers.arxiv_2603_26970

open Cslib.Crypto

/-- Convert an ASCII `String` to a list of `Cslib.Crypto.Byte` values (kernel-reducible). -/
@[expose] def stringToBytes (s : String) : List Byte :=
  s.toList.map fun c => ⟨c.toNat % 256, Nat.mod_lt _ (by decide)⟩

/-- Convert a natural number to its minimal big-endian byte representation (empty for `0`). -/
@[expose] def natToBytesBE : ℕ → List Byte
  | 0 => []
  | n + 1 =>
    natToBytesBE ((n + 1) / 256) ++ [⟨(n + 1) % 256, Nat.mod_lt _ (by decide)⟩]

/-- Canonical 8-byte big-endian encoding of a natural number via
`Cslib.Crypto.natToFixedBytesBE`. -/
@[expose] def natToBytes8 (n : ℕ) : List Byte :=
  (natToFixedBytesBE 8 n).toList

/-- Byte-stuffing escape function: replaces every zero byte `0` with `[0, 1]`. -/
@[expose] def escapeField : List Byte → List Byte
  | [] => []
  | b :: bs =>
    if b = 0 then (0 : Byte) :: (1 : Byte) :: escapeField bs
    else b :: escapeField bs

/-- Canonical unambiguous serialization of an ordered list of byte-string fields, escaping each
field and terminating it with the reserved delimiter `[0, 0]` (`main.tex:305`). -/
@[expose] def encodeFields : List (List Byte) → List Byte
  | [] => []
  | f :: fs => escapeField f ++ [(0 : Byte), (0 : Byte)] ++ encodeFields fs

/-- Encode a domain-separated structured message with tag `tag` and ordered payload `fields`. -/
@[expose] def encodeTagged (tag : List Byte) (fields : List (List Byte)) : List Byte :=
  encodeFields (tag :: fields)

private lemma escapeField_append_delim_inj {f g r₁ r₂ : List Byte}
    (h : escapeField f ++ [(0 : Byte), (0 : Byte)] ++ r₁ =
         escapeField g ++ [(0 : Byte), (0 : Byte)] ++ r₂) :
    f = g ∧ r₁ = r₂ := by
  induction f generalizing g with
  | nil =>
    cases g with
    | nil =>
      simp only [escapeField, List.nil_append, List.cons_append, List.cons.injEq,
        true_and] at h
      exact ⟨rfl, h⟩
    | cons b bs =>
      simp only [escapeField, List.nil_append, List.cons_append] at h
      by_cases hb : b = 0
      · subst hb
        simp only [ite_true, List.cons_append, List.cons.injEq] at h
        exact absurd h.2.1 (by decide)
      · simp only [hb, ite_false, List.cons_append, List.cons.injEq] at h
        exact absurd h.1.symm hb
  | cons a as ih =>
    cases g with
    | nil =>
      simp only [escapeField, List.nil_append, List.cons_append] at h
      by_cases ha : a = 0
      · subst ha
        simp only [ite_true, List.cons_append, List.cons.injEq] at h
        exact absurd h.2.1 (by decide)
      · simp only [ha, ite_false, List.cons_append, List.cons.injEq] at h
        exact False.elim h.1
    | cons b bs =>
      simp only [escapeField] at h
      by_cases ha : a = 0 <;> by_cases hb : b = 0
      · subst ha; subst hb
        simp only [ite_true, List.cons_append, List.cons.injEq, true_and] at h
        obtain ⟨h1, h2⟩ := ih h
        exact ⟨congrArg (List.cons (0 : Byte)) h1, h2⟩
      · subst ha
        simp only [ite_true, hb, ite_false, List.cons_append, List.cons.injEq] at h
        exact absurd h.1.symm hb
      · subst hb
        simp only [ha, ite_false, ite_true, List.cons_append, List.cons.injEq] at h
        exact False.elim h.1
      · simp only [ha, hb, ite_false, List.cons_append, List.cons.injEq] at h
        obtain ⟨h1, h2⟩ := ih h.2
        exact ⟨by rw [h.1, h1], h2⟩

/-- Canonical field-list serialization `encodeFields` is injective. -/
theorem encodeFields_injective : Function.Injective encodeFields := by
  intro xs ys h
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons g gs =>
      simp only [encodeFields, List.append_assoc] at h
      cases g with
      | nil => simp [escapeField] at h
      | cons b bs =>
        by_cases hb : b = 0 <;> simp [escapeField, hb] at h
  | cons f fs ih =>
    cases ys with
    | nil =>
      simp only [encodeFields, List.append_assoc] at h
      cases f with
      | nil => simp [escapeField] at h
      | cons a as =>
        by_cases ha : a = 0 <;> simp [escapeField, ha] at h
    | cons g gs =>
      simp only [encodeFields] at h
      obtain ⟨hfg, hrest⟩ := escapeField_append_delim_inj h
      exact congrArg₂ List.cons hfg (ih hrest)

/-- Equality of domain-tagged encodings implies equality of both tag and field list. -/
theorem encodeTagged_inj {t₁ t₂ : List Byte} {f₁ f₂ : List (List Byte)}
    (h : encodeTagged t₁ f₁ = encodeTagged t₂ f₂) : t₁ = t₂ ∧ f₁ = f₂ := by
  have hcons := encodeFields_injective h
  cases hcons
  exact ⟨rfl, rfl⟩

/-- Domain-tagged encoding is injective in both tag and field list. -/
theorem encodeTagged_injective :
    Function.Injective (fun p : List Byte × List (List Byte) => encodeTagged p.1 p.2) := by
  intro ⟨t₁, f₁⟩ ⟨t₂, f₂⟩ h
  obtain ⟨rfl, rfl⟩ := encodeTagged_inj h
  rfl

/-- Distinct domain-separation tags always yield distinct canonical encodings. -/
theorem encodeTagged_ne_of_tag_ne {t₁ t₂ : List Byte} (ht : t₁ ≠ t₂)
    (f₁ f₂ : List (List Byte)) : encodeTagged t₁ f₁ ≠ encodeTagged t₂ f₂ :=
  fun h => ht (encodeTagged_inj h).1

/-- Big-endian byte-to-bit serialization `Cslib.Crypto.bytesToBitsBE` is injective. -/
theorem bytesToBitsBE_injective : Function.Injective bytesToBitsBE := by
  intro xs ys h
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons b bs =>
      have hlen := congrArg List.length h
      simp [length_bytesToBitsBE] at hlen
  | cons a as ih =>
    cases ys with
    | nil =>
      have hlen := congrArg List.length h
      simp [length_bytesToBitsBE] at hlen
    | cons b bs =>
      simp only [bytesToBitsBE] at h
      have hlen_a : (byteBitsBE a).length = 8 := by
        simpa [bytesToBitsBE] using length_bytesToBitsBE [a]
      have hlen_b : (byteBitsBE b).length = 8 := by
        simpa [bytesToBitsBE] using length_bytesToBitsBE [b]
      have htake : byteBitsBE a = byteBitsBE b := by
        have ht := congrArg (List.take 8) h
        rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
          List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)] at ht
        exact ht
      have hab : a = b := by
        have := congrArg byteOfBitsBE htake
        rwa [byteOfBitsBE_byteBitsBE, byteOfBitsBE_byteBitsBE] at this
      have hdrop : bytesToBitsBE as = bytesToBitsBE bs := by
        have hd := congrArg (List.drop 8) h
        rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
          List.nil_append, List.drop_append_of_le_length (by omega),
          List.drop_of_length_le (by omega), List.nil_append] at hd
        exact hd
      exact congrArg₂ List.cons hab (ih hdrop)

/-- Domain tag `"hfipay:bind"` for per-intent blinded bindings (`main.tex:372`). -/
@[expose] def tagBind : List Byte := stringToBytes "hfipay:bind"

/-- Domain tag `"hfipay:bind-key"` for off-chain binding-key commitments (`main.tex:155`). -/
@[expose] def tagBindKey : List Byte := stringToBytes "hfipay:bind-key"

/-- Domain tag `"hfipay:bind-attest"` for binding-layer attestations (`main.tex:175`). -/
@[expose] def tagBindAttest : List Byte := stringToBytes "hfipay:bind-attest"

/-- Domain tag `"hfipay:claim"` for same-chain claim messages (`main.tex:297, 478`). -/
@[expose] def tagClaim : List Byte := stringToBytes "hfipay:claim"

/-- Domain tag `"hfipay:cross-claim"` for cross-chain n-VM claim messages (`main.tex:298, 604`). -/
@[expose] def tagCrossClaim : List Byte := stringToBytes "hfipay:cross-claim"

/-- Domain tag `"hfipay:refund"` for sender-authorized refund messages (`main.tex:299, 393`). -/
@[expose] def tagRefund : List Byte := stringToBytes "hfipay:refund"

/-- Domain prefix `"evm:"` for n-VM EVM address derivation (`main.tex:581`). -/
@[expose] def tagNvmEvm : List Byte := stringToBytes "evm:"

/-- Domain prefix `"svm:"` for n-VM SVM address derivation (`main.tex:582`). -/
@[expose] def tagNvmSvm : List Byte := stringToBytes "svm:"

/-- Domain prefix `"bvm:"` for n-VM BVM address derivation (`main.tex:583`). -/
@[expose] def tagNvmBvm : List Byte := stringToBytes "bvm:"

/-- Seed prefix `"hfipay"` for Solana PDA derivation (`main.tex:426`). -/
@[expose] def tagSolanaSeed : List Byte := stringToBytes "hfipay"

/-- Canonical Solana PDA derivation marker `"ProgramDerivedAddress"`. -/
@[expose] def tagPdaMarker : List Byte := stringToBytes "ProgramDerivedAddress"

/-- Pairwise distinctness of the six `hfipay:*` authorization domain tags. -/
theorem hfipay_tags_pairwise_ne :
    tagBind ≠ tagBindKey ∧ tagBind ≠ tagBindAttest ∧ tagBind ≠ tagClaim ∧
    tagBind ≠ tagCrossClaim ∧ tagBind ≠ tagRefund ∧
    tagBindKey ≠ tagBindAttest ∧ tagBindKey ≠ tagClaim ∧
    tagBindKey ≠ tagCrossClaim ∧ tagBindKey ≠ tagRefund ∧
    tagBindAttest ≠ tagClaim ∧ tagBindAttest ≠ tagCrossClaim ∧
    tagBindAttest ≠ tagRefund ∧
    tagClaim ≠ tagCrossClaim ∧ tagClaim ≠ tagRefund ∧
    tagCrossClaim ≠ tagRefund := by
  decide

/-! ### Chain-specific and n-VM concrete address derivations -/

/-- Original Ethereum Keccak-256 hash built directly from `Cslib.Crypto.Keccak.byteSponge` with
rate 1088 bits (17 lanes), capacity 512 bits (8 lanes), empty domain suffix, and 32-byte output. -/
@[expose] def keccak256Bytes (input : List Byte) : List Byte :=
  Keccak.byteSponge Keccak.shake256Layout [] input 32

/-- `keccak256Bytes` always produces a 32-byte digest. -/
@[simp] theorem length_keccak256Bytes (input : List Byte) :
    (keccak256Bytes input).length = 32 :=
  Keccak.length_byteSponge Keccak.shake256Layout [] input 32

/-- Definition (EVM Address Derivation, `main.tex:414-421`):
$\alpha_{\text{EVM}} = \mathsf{CREATE2}(\texttt{factory}, \texttt{intentId},
\keccak(\texttt{initcode}))$, taking the trailing 20 bytes `[12:32]` of the EIP-1014 Keccak-256
digest `keccak256(0xff || factory || intentId || keccak256(initCode))`. -/
@[expose] def evmCreate2Address (factory intentId initCode : List Byte) : List Byte :=
  (keccak256Bytes ([(255 : Byte)] ++ factory ++ intentId ++ keccak256Bytes initCode)).drop 12

/-- `evmCreate2Address` always returns a 20-byte Ethereum address. -/
@[simp] theorem length_evmCreate2Address (factory intentId initCode : List Byte) :
    (evmCreate2Address factory intentId initCode).length = 20 := by
  simp [evmCreate2Address]

/-- Candidate Solana PDA digest for a given bump seed (`main.tex:423-430`), using
`Cslib.Crypto.SHA2.sha256Bytes`. -/
@[expose] def solanaPdaCandidate (programId intentId : List Byte) (bump : Byte) : List Byte :=
  SHA2.sha256Bytes (tagSolanaSeed ++ intentId ++ [bump] ++ programId ++ tagPdaMarker)

/-- `solanaPdaCandidate` always produces a 32-byte candidate address. -/
@[simp] theorem length_solanaPdaCandidate (programId intentId : List Byte) (bump : Byte) :
    (solanaPdaCandidate programId intentId bump).length = 32 := by
  simp [solanaPdaCandidate, SHA2.sha256Bytes_eq_toList]

private def findBumpAux (isOffCurve : List Byte → Bool) (programId intentId : List Byte) :
    ℕ → Option (List Byte × Byte)
  | 0 =>
    let cand := solanaPdaCandidate programId intentId (0 : Byte)
    if isOffCurve cand then some (cand, (0 : Byte)) else none
  | k + 1 =>
    let b : Byte := ⟨(k + 1) % 256, Nat.mod_lt _ (by decide)⟩
    let cand := solanaPdaCandidate programId intentId b
    if isOffCurve cand then some (cand, b) else findBumpAux isOffCurve programId intentId k

/-- Definition (Solana Address Derivation, `main.tex:423-430`):
$\alpha_{\text{SOL}} = \mathsf{FindPDA}(\texttt{programId}, [\texttt{"hfipay"} \|
\texttt{intentId}])$, scanning canonical bump seeds from `255` down to `0` for the first off-curve
SHA-256 candidate. -/
def solanaFindPDA (isOffCurve : List Byte → Bool)
    (programId intentId : List Byte) : Option (List Byte × Byte) :=
  findBumpAux isOffCurve programId intentId 255

private theorem findBumpAux_offCurve {isOffCurve : List Byte → Bool}
    {programId intentId addr : List Byte} {bump : Byte} {k : ℕ}
    (h : findBumpAux isOffCurve programId intentId k = some (addr, bump)) :
    addr = solanaPdaCandidate programId intentId bump ∧ isOffCurve addr = true := by
  induction k with
  | zero =>
    simp only [findBumpAux] at h
    split_ifs at h with hoff
    · cases h
      exact ⟨rfl, hoff⟩
  | succ k ih =>
    simp only [findBumpAux] at h
    split_ifs at h with hoff
    · cases h
      exact ⟨rfl, hoff⟩
    · exact ih h

/-- Any address returned by `solanaFindPDA` is off-curve and has length 32 bytes. -/
theorem solanaFindPDA_spec {isOffCurve : List Byte → Bool}
    {programId intentId addr : List Byte} {bump : Byte}
    (h : solanaFindPDA isOffCurve programId intentId = some (addr, bump)) :
    addr = solanaPdaCandidate programId intentId bump ∧
      isOffCurve addr = true ∧ addr.length = 32 := by
  obtain ⟨rfl, hoff⟩ := findBumpAux_offCurve h
  exact ⟨rfl, hoff, length_solanaPdaCandidate programId intentId bump⟩

/-- n-VM EVM address derivation (`main.tex:581`, Eq. (1)):
$\alpha_{\text{EVM}} = \SHA(\texttt{"evm:"} \| \texttt{id\_com})[12{:}32]$. -/
@[expose] def nvmEvmAddress (idCom : List Byte) : List Byte :=
  (SHA2.sha256Bytes (tagNvmEvm ++ idCom)).drop 12

/-- n-VM SVM address derivation (`main.tex:582`, Eq. (2)):
$\alpha_{\text{SVM}} = \SHA(\texttt{"svm:"} \| \texttt{id\_com})$. -/
@[expose] def nvmSvmAddress (idCom : List Byte) : List Byte :=
  SHA2.sha256Bytes (tagNvmSvm ++ idCom)

/-- n-VM BVM address derivation (`main.tex:583`, Eq. (3)):
$\alpha_{\text{BVM}} = \SHA(\texttt{"bvm:"} \| \texttt{id\_com})$. -/
@[expose] def nvmBvmAddress (idCom : List Byte) : List Byte :=
  SHA2.sha256Bytes (tagNvmBvm ++ idCom)

/-- n-VM native address derivation (`main.tex:584`, Eq. (4)):
$\alpha_{\text{native}} = \texttt{id\_com}$. -/
@[expose] def nvmNativeAddress (idCom : List Byte) : List Byte :=
  idCom

/-- `nvmEvmAddress` always produces a 20-byte EVM address (`main.tex:581`). -/
@[simp] theorem length_nvmEvmAddress (idCom : List Byte) :
    (nvmEvmAddress idCom).length = 20 := by
  simp [nvmEvmAddress, SHA2.sha256Bytes_eq_toList]

/-- `nvmSvmAddress` always produces a 32-byte SVM address (`main.tex:582`). -/
@[simp] theorem length_nvmSvmAddress (idCom : List Byte) :
    (nvmSvmAddress idCom).length = 32 := by
  simp [nvmSvmAddress, SHA2.sha256Bytes_eq_toList]

/-- `nvmBvmAddress` always produces a 32-byte BVM address (`main.tex:583`). -/
@[simp] theorem length_nvmBvmAddress (idCom : List Byte) :
    (nvmBvmAddress idCom).length = 32 := by
  simp [nvmBvmAddress, SHA2.sha256Bytes_eq_toList]

/-! ### System model roles and protocol parameters (Section 2, `main.tex:134-273`) -/

/-- The two HFIPay binding deployment modes (`main.tex:199-205`). -/
inductive DeploymentMode where
  /-- Relay is trusted for both one-time enrollment and per-intent recipient binding. -/
  | baseline
  /-- Binding layer attests $K_{B,e}$ and relay supplies sender-verifiable quote proofs. -/
  | verifiedQuote
  deriving DecidableEq, Repr

/-- Single-use intent lifecycle states (`main.tex:559-569`). -/
inductive IntentStatus where
  /-- Intent created and registered before funding. -/
  | created
  /-- Funds deposited at deterministic address $\alpha$. -/
  | funded
  /-- Recipient submitted valid ZK-ACE claim proof and received exact amount $v$. -/
  | claimed
  /-- Intent passed expiration time $T_{\mathsf{exp}}$ without being claimed. -/
  | expired
  /-- Pre-authorized sender refund executed after expiry. -/
  | refunded
  deriving DecidableEq, Repr

/-- Deployment-wide protocol primitives and domain constants (`main.tex:147-196, 282-305`). -/
structure ProtocolParams where
  /-- Deployment-domain tag $d_{\mathsf{dep}}$ unique to this HFIPay / n-VM deployment. -/
  depTag : List Byte
  /-- Domain separator $\mathsf{domain}_{\mathsf{id}}$ for identity commitments (`main.tex:193`). -/
  idDomain : List Byte
  /-- Context label $\mathsf{Ctx}_{\mathsf{bind}}$ for epoch handle derivation (`main.tex:151`). -/
  bindCtx : List Byte
  /-- Abstract domain-separated protocol hash $H$ over canonical byte encodings. -/
  hash : List Byte → List Byte
  /-- Deterministic key derivation $\mathsf{Derive}(\mathsf{REV}_B, \mathsf{Ctx}_{\mathsf{bind}} \|
  e)$. -/
  derive : List Byte → List Byte → List Byte
  /-- Identifier canonicalization function $\mathsf{Norm}(e_B)$. -/
  norm : List Byte → List Byte
  /-- Deterministic chain-specific address derivation $\mathsf{DeriveAddress}(c, \texttt{intentId})$
  (depends only on chain identifier and intent identifier). -/
  deriveAddr : List Byte → List Byte → List Byte

/-- Definition (Sender, `main.tex:141-145`): payment request initiated by sender $A$. -/
@[ext] structure PaymentRequest where
  /-- Recipient human-friendly identifier $e_B$ (e.g., email address or phone number). -/
  recipientId : List Byte
  /-- Canonical source-chain asset descriptor $a$. -/
  asset : List Byte
  /-- Quoted payment amount $v$. -/
  amount : ℕ
  /-- Target chain identifier $c$. -/
  chain : List Byte
  /-- Optional sender-authorized refund destination $\gamma_A$. -/
  refundDest : Option (List Byte)
  /-- Expiration timestamp $T_{\mathsf{exp}}$. -/
  expiry : ℕ
  deriving DecidableEq, Repr

/-- Definition (Recipient, `main.tex:147-159` and `main.tex:193`): deterministic identity root
$\mathsf{REV}_B$ and commitment salt $s_B$ controlled by recipient $B$. -/
@[ext] structure RecipientIdentity where
  /-- Deterministic identity root $\mathsf{REV}_B$ (recoverable across devices via VA-DAR). -/
  rev : List Byte
  /-- Commitment salt $s_B$ used to derive $\IDcom_B$. -/
  salt : List Byte
  deriving DecidableEq, Repr

/-- Canonical preimage for $\IDcom_B = H(\mathsf{REV}_B \| s_B \| \mathsf{domain}_{\mathsf{id}})$
(`main.tex:193`). -/
@[expose] def idCommitmentInput (P : ProtocolParams) (id : RecipientIdentity) : List Byte :=
  encodeFields [id.rev, id.salt, P.idDomain]

/-- Identity commitment $\IDcom_B = H(\mathsf{REV}_B \| s_B \| \mathsf{domain}_{\mathsf{id}})$
(`main.tex:193`). -/
@[expose] def identityCommitment (P : ProtocolParams) (id : RecipientIdentity) : List Byte :=
  P.hash (idCommitmentInput P id)

/-- Epoch-scoped private claim-binding handle
$u_{B,e} = H(\mathsf{Derive}(\mathsf{REV}_B, \mathsf{Ctx}_{\mathsf{bind}} \| e))$
(`main.tex:151`). -/
@[expose] def epochBindingHandle (P : ProtocolParams) (rev epoch : List Byte) : List Byte :=
  P.hash (P.derive rev (encodeFields [P.bindCtx, epoch]))

/-- Canonical preimage for $K_{B,e} = H(\texttt{"hfipay:bind-key"} \| u_{B,e})$
(`main.tex:155`). -/
@[expose] def bindKeyInput (handle : List Byte) : List Byte :=
  encodeTagged tagBindKey [handle]

/-- Off-chain binding-key commitment $K_{B,e} = H(\texttt{"hfipay:bind-key"} \| u_{B,e})$
(`main.tex:155`). -/
@[expose] def bindingKeyCommitment (P : ProtocolParams) (handle : List Byte) : List Byte :=
  P.hash (bindKeyInput handle)

/-- Canonical preimage for $\rho = H(\texttt{"hfipay:bind"} \| u_{B,e} \| \texttt{intentId})$
(`main.tex:372`). -/
@[expose] def bindInput (handle intentId : List Byte) : List Byte :=
  encodeTagged tagBind [handle, intentId]

/-- Per-intent blinded recipient binding $\rho = H(\texttt{"hfipay:bind"} \| u_{B,e} \|
\texttt{intentId})$ (`main.tex:372`). -/
@[expose] def blindedBinding (P : ProtocolParams) (handle intentId : List Byte) : List Byte :=
  P.hash (bindInput handle intentId)

/-- Canonical payload attested by the binding layer $\mathcal{I}$ (`main.tex:175`):
$\texttt{"hfipay:bind-attest"} \| \mathsf{Norm}(e_B) \| K_{B,e} \| e \| T_{\mathsf{bind}}$. -/
@[expose] def bindAttestInput (normId bindKeyCom epoch : List Byte)
    (bindHorizon : ℕ) : List Byte :=
  encodeTagged tagBindAttest [normId, bindKeyCom, epoch, natToBytes8 bindHorizon]

/-- Canonical claim message preimage (Table 1, `main.tex:297, 478`):
$\texttt{"hfipay:claim"} \| d_{\mathsf{dep}} \| c \| a \| e \| \texttt{intentId} \| \rho \| v \|
\beta \| T_{\mathsf{exp}} \| n$. -/
@[expose] def claimMessageInput (P : ProtocolParams) (chain asset epoch intentId rho : List Byte)
    (amount : ℕ) (dest : List Byte) (expiry nonce : ℕ) : List Byte :=
  encodeTagged tagClaim
    [P.depTag, chain, asset, epoch, intentId, rho, natToBytes8 amount, dest,
     natToBytes8 expiry, natToBytes8 nonce]

/-- Claim message digest $m_i$ (`main.tex:478`). -/
@[expose] def claimMessage (P : ProtocolParams) (chain asset epoch intentId rho : List Byte)
    (amount : ℕ) (dest : List Byte) (expiry nonce : ℕ) : List Byte :=
  P.hash (claimMessageInput P chain asset epoch intentId rho amount dest expiry nonce)

/-- Canonical cross-chain claim message preimage (Table 1, `main.tex:298, 604`):
$\texttt{"hfipay:cross-claim"} \| d_{\mathsf{dep}} \| c_s \| a \| e \| c_d \| \texttt{intentId} \|
\rho \| v \| \beta_{c_d} \| T_{\mathsf{exp}} \| n_d$. -/
@[expose] def crossClaimMessageInput (P : ProtocolParams)
    (srcChain asset epoch dstChain intentId rho : List Byte)
    (amount : ℕ) (dest : List Byte) (expiry nonce : ℕ) : List Byte :=
  encodeTagged tagCrossClaim
    [P.depTag, srcChain, asset, epoch, dstChain, intentId, rho, natToBytes8 amount, dest,
     natToBytes8 expiry, natToBytes8 nonce]

/-- Cross-chain claim message digest $m_d$ (`main.tex:604`). -/
@[expose] def crossClaimMessage (P : ProtocolParams)
    (srcChain asset epoch dstChain intentId rho : List Byte)
    (amount : ℕ) (dest : List Byte) (expiry nonce : ℕ) : List Byte :=
  P.hash (crossClaimMessageInput P srcChain asset epoch dstChain intentId rho amount dest
    expiry nonce)

/-- Canonical refund message preimage (Table 1, `main.tex:299, 393`):
$\texttt{"hfipay:refund"} \| d_{\mathsf{dep}} \| c \| a \| \texttt{intentId} \| \rho \| v \|
\gamma_A \| T_{\mathsf{exp}}$. -/
@[expose] def refundMessageInput (P : ProtocolParams) (chain asset intentId rho : List Byte)
    (amount : ℕ) (refundDest : List Byte) (expiry : ℕ) : List Byte :=
  encodeTagged tagRefund
    [P.depTag, chain, asset, intentId, rho, natToBytes8 amount, refundDest, natToBytes8 expiry]

/-- Distinct handles produce distinct canonical `bindInput` preimages for any fixed `intentId`. -/
theorem bindInput_injective_left (intentId : List Byte) :
    Function.Injective (fun u => bindInput u intentId) := by
  intro u₁ u₂ h
  have hlist : [u₁, intentId] = [u₂, intentId] := (encodeTagged_inj h).2
  cases hlist
  rfl

/-- `bindInput` is jointly injective in `(handle, intentId)`. -/
theorem bindInput_injective :
    Function.Injective (fun p : List Byte × List Byte => bindInput p.1 p.2) := by
  intro ⟨u₁, i₁⟩ ⟨u₂, i₂⟩ h
  have hlist : [u₁, i₁] = [u₂, i₂] := (encodeTagged_inj h).2
  cases hlist
  rfl

/-- `bindKeyInput` is injective in `handle`. -/
theorem bindKeyInput_injective : Function.Injective bindKeyInput := by
  intro u₁ u₂ h
  have hlist : [u₁] = [u₂] := (encodeTagged_inj h).2
  cases hlist
  rfl

/-- Claim, cross-chain claim, and refund canonical preimages are pairwise disjoint regardless of
field values (`main.tex:285-305`). -/
theorem authorization_messages_domain_separated (P : ProtocolParams)
    (c c_s c_d a e id rho dest γ : List Byte) (v exp n : ℕ) :
    claimMessageInput P c a e id rho v dest exp n ≠
      crossClaimMessageInput P c_s a e c_d id rho v dest exp n ∧
    claimMessageInput P c a e id rho v dest exp n ≠
      refundMessageInput P c a id rho v γ exp ∧
    crossClaimMessageInput P c_s a e c_d id rho v dest exp n ≠
      refundMessageInput P c a id rho v γ exp := by
  have htags := hfipay_tags_pairwise_ne
  refine ⟨?_, ?_, ?_⟩
  · exact encodeTagged_ne_of_tag_ne htags.2.2.2.2.2.2.2.2.2.2.2.2.1 _ _
  · exact encodeTagged_ne_of_tag_ne htags.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ _
  · exact encodeTagged_ne_of_tag_ne htags.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ _

/-- Definition (Binding Layer, `main.tex:170-179`): an attestation issued by $\mathcal{I}$ binding
a normalized identifier to a binding-key commitment $K_{B,e}$, epoch $e$, and validity horizon
$T_{\mathsf{bind}}$. -/
@[ext] structure BindingAttestation where
  /-- Normalized identifier $\mathsf{Norm}(e_B)$. -/
  normId : List Byte
  /-- Attested binding-key commitment $K_{B,e}$. -/
  bindKeyCom : List Byte
  /-- Binding epoch $e$. -/
  epoch : List Byte
  /-- Validity horizon $T_{\mathsf{bind}}$. -/
  bindHorizon : ℕ
  /-- Opaque attestation bytes $\tau_B$. -/
  signature : List Byte
  deriving DecidableEq, Repr

/-- Binding layer verification interface (`main.tex:170-179`): verifies $\tau_B$ against the
canonical attested payload and current time. -/
structure BindingLayer where
  /-- Verify an attestation signature over `bindAttestInput normId K e T_bind`. -/
  verifyAttest : List Byte → List Byte → Bool

/-- Check whether attestation `att` is valid and unexpired at time `now`. -/
@[expose] def BindingLayer.isValidAttestation (I : BindingLayer) (att : BindingAttestation)
    (now : ℕ) : Bool :=
  decide (now ≤ att.bindHorizon) &&
    I.verifyAttest (bindAttestInput att.normId att.bindKeyCom att.epoch att.bindHorizon)
      att.signature

/-- `I.isValidAttestation att now = true` whenever `now ≤ att.bindHorizon` and the attestation
signature verifies. -/
theorem BindingLayer.isValidAttestation_eq_true (I : BindingLayer) (att : BindingAttestation)
    (now : ℕ) (hHor : now ≤ att.bindHorizon)
    (hSig : I.verifyAttest (bindAttestInput att.normId att.bindKeyCom att.epoch att.bindHorizon)
      att.signature = true) :
    I.isValidAttestation att now = true := by
  simp [BindingLayer.isValidAttestation, hHor, hSig]

/-- Private directory entry stored by relay $\mathcal{R}$ (`main.tex:161-168`). -/
@[ext] structure DirectoryEntry where
  /-- Recipient identity commitment $\IDcom_B$. -/
  idCom : List Byte
  /-- Epoch-scoped private claim-binding handle $u_{B,e}$. -/
  handle : List Byte
  /-- Off-chain binding-key commitment $K_{B,e}$. -/
  bindKeyCom : List Byte
  /-- Binding epoch $e$. -/
  epoch : List Byte
  /-- Deployment mode (`baseline` or `verifiedQuote`). -/
  mode : DeploymentMode
  /-- Optional binding-layer attestation $\tau_B$ (present in verified-quote mode). -/
  attestation : Option BindingAttestation
  /-- Auxiliary off-chain directory metadata. -/
  metadata : List Byte
  deriving DecidableEq, Repr

/-- Definition (Relay Service, `main.tex:161-168`): private directory mapping normalized
identifiers to directory entries, plus private intent records. -/
structure RelayDirectory where
  /-- Private lookup table $\mathsf{Norm}(e_B) \mapsto (\IDcom, u_e, K_e, e, \texttt{mode},
  \texttt{metadata})$. -/
  lookup : List Byte → Option DirectoryEntry
  /-- Private list of `(recipientId, intentId)` associations held off-chain by $\mathcal{R}$. -/
  pendingIntents : List (List Byte × List Byte)

/-! ### Quote and claim relations (Sections 3.3 and 3.5) -/

/-- Public inputs $(\rho_i, K_{B,e}, \texttt{intentId}_i)$ to the off-chain quote relation
$\Phi_{\mathsf{quote}}$ (`main.tex:374-380`). -/
@[ext] structure QuotePublicInput where
  /-- Intent-specific blinded recipient binding $\rho_i$. -/
  rho : List Byte
  /-- Attested binding-key commitment $K_{B,e}$. -/
  bindKeyCom : List Byte
  /-- Random intent identifier $\texttt{intentId}_i$. -/
  intentId : List Byte
  deriving DecidableEq, Repr

/-- Quote relation $\Phi_{\mathsf{quote}}$ (`main.tex:374-380`): witness $u$ satisfies both
$K_{B,e} = H(\texttt{"hfipay:bind-key"} \| u)$ and
$\rho_i = H(\texttt{"hfipay:bind"} \| u \| \texttt{intentId}_i)$. -/
def QuoteRelation (P : ProtocolParams) (pub : QuotePublicInput) (u : List Byte) : Prop :=
  pub.bindKeyCom = bindingKeyCommitment P u ∧
    pub.rho = blindedBinding P u pub.intentId

/-- Characterization of `QuoteRelation` (without `@[simp]` to preserve abstraction). -/
theorem quoteRelation_iff (P : ProtocolParams) (pub : QuotePublicInput) (u : List Byte) :
    QuoteRelation P pub u ↔
      pub.bindKeyCom = bindingKeyCommitment P u ∧
      pub.rho = blindedBinding P u pub.intentId :=
  Iff.rfl

/-- Off-chain quote tuple $q_i$ returned by relay $\mathcal{R}$ to sender $A$ (`main.tex:386`). -/
@[ext] structure QuoteTuple where
  /-- Random intent identifier $\texttt{intentId}_i$. -/
  intentId : List Byte
  /-- Deterministic deposit address $\alpha_i$. -/
  depositAddr : List Byte
  /-- Blinded recipient binding $\rho_i$. -/
  rho : List Byte
  /-- Quoted asset descriptor $a_i$. -/
  asset : List Byte
  /-- Quoted payment amount $v_i$. -/
  amount : ℕ
  /-- Chain identifier $c_i$. -/
  chain : List Byte
  /-- Coarse binding epoch label $e_i$. -/
  epoch : List Byte
  /-- Optional refund destination $\gamma_{A,i}$. -/
  refundDest : Option (List Byte)
  /-- Intent expiration timestamp $T_{\mathsf{exp},i}$. -/
  expiry : ℕ
  /-- Off-chain binding-key commitment $K_{B,e_i}$. -/
  bindKeyCom : List Byte
  /-- Attestation validity horizon $T_{\mathsf{bind},i}$. -/
  bindHorizon : ℕ
  /-- Binding-layer attestation $\tau_B$. -/
  attestation : BindingAttestation
  /-- Off-chain quote proof bytes $\pi_i^{\mathsf{quote}}$. -/
  quoteProof : List Byte
  /-- Quote expiration timestamp $T_{\mathsf{quote}}$. -/
  quoteExpiry : ℕ
  deriving DecidableEq, Repr

/-- Extract the public inputs for $\Phi_{\mathsf{quote}}$ from a quote tuple. -/
@[expose] def QuoteTuple.toPublicInput (q : QuoteTuple) : QuotePublicInput :=
  ⟨q.rho, q.bindKeyCom, q.intentId⟩

/-- Sender-side quote verification predicate in verified-quote mode (Section 3.3, Step 8,
`main.tex:389`). -/
@[expose] def senderVerifiesQuote (P : ProtocolParams) (I : BindingLayer)
    (verifyQuoteProof : QuotePublicInput → List Byte → Bool)
    (req : PaymentRequest) (q : QuoteTuple) (now : ℕ) : Bool :=
  decide (now ≤ q.quoteExpiry) &&
    decide (q.attestation.normId = P.norm req.recipientId) &&
    decide (q.attestation.bindKeyCom = q.bindKeyCom) &&
    decide (q.attestation.epoch = q.epoch) &&
    decide (q.attestation.bindHorizon = q.bindHorizon) &&
    I.isValidAttestation q.attestation now &&
    verifyQuoteProof q.toPublicInput q.quoteProof &&
    decide (q.depositAddr = P.deriveAddr q.chain q.intentId) &&
    decide (q.asset = req.asset) &&
    decide (q.amount = req.amount) &&
    decide (q.chain = req.chain) &&
    decide (q.refundDest = req.refundDest) &&
    decide (q.expiry = req.expiry)

/-- Semantic sufficiency lemma for `senderVerifiesQuote`: if all 13 verification checks hold,
the sender accepts the quote (`main.tex:389`). -/
theorem senderVerifiesQuote_eq_true (P : ProtocolParams) (I : BindingLayer)
    (verifyQuoteProof : QuotePublicInput → List Byte → Bool)
    (req : PaymentRequest) (q : QuoteTuple) (now : ℕ)
    (hQuoteExp : now ≤ q.quoteExpiry)
    (hNorm : q.attestation.normId = P.norm req.recipientId)
    (hKey : q.attestation.bindKeyCom = q.bindKeyCom)
    (hEpoch : q.attestation.epoch = q.epoch)
    (hHor : q.attestation.bindHorizon = q.bindHorizon)
    (hAtt : I.isValidAttestation q.attestation now = true)
    (hProof : verifyQuoteProof q.toPublicInput q.quoteProof = true)
    (hAddr : q.depositAddr = P.deriveAddr q.chain q.intentId)
    (hAsset : q.asset = req.asset)
    (hAmt : q.amount = req.amount)
    (hChain : q.chain = req.chain)
    (hRef : q.refundDest = req.refundDest)
    (hExp : q.expiry = req.expiry) :
    senderVerifiesQuote P I verifyQuoteProof req q now = true := by
  simp [senderVerifiesQuote, hQuoteExp, hNorm, hKey, hEpoch, hHor, hAtt, hProof, hAddr, hAsset,
    hAmt, hChain, hRef, hExp]

/-- Public inputs to the same-chain claim relation $\Phi_{\mathsf{claim}}$ (`main.tex:481`). -/
@[ext] structure ClaimPublicInput where
  /-- Recipient identity commitment $\IDcom_B$. -/
  idCom : List Byte
  /-- On-chain blinded recipient binding $\rho_i$. -/
  rho : List Byte
  /-- Chain identifier $c_i$. -/
  chain : List Byte
  /-- Quoted asset descriptor $a_i$. -/
  asset : List Byte
  /-- Coarse binding epoch label $e_i$. -/
  epoch : List Byte
  /-- Intent identifier $\texttt{intentId}_i$. -/
  intentId : List Byte
  /-- Quoted amount $v_i$. -/
  amount : ℕ
  /-- Recipient-chosen destination address $\beta_i$. -/
  dest : List Byte
  /-- Intent expiration timestamp $T_{\mathsf{exp}}$. -/
  expiry : ℕ
  /-- Replay-protection nonce $n_i$. -/
  nonce : ℕ
  deriving DecidableEq, Repr

/-- Private witness for $\Phi_{\mathsf{claim}}$ (`main.tex:470, 482-487`). -/
@[ext] structure ClaimWitness where
  /-- Deterministic identity root $\mathsf{REV}_B$. -/
  rev : List Byte
  /-- Opening salt $s_B$ for $\IDcom_B$. -/
  salt : List Byte
  /-- Epoch-scoped private binding handle $u_{B,e_i}$. -/
  handle : List Byte
  /-- ZK-ACE authorization witness material. -/
  authWitness : List Byte
  deriving DecidableEq, Repr

/-- Same-chain claim relation $\Phi_{\mathsf{claim}}$ (`main.tex:481-487`), parameterized by the
ZK-ACE message-authorization predicate `zkAceAuth idRoot msg authWitness` (`main.tex:468-471`). -/
def ClaimRelation (P : ProtocolParams) (zkAceAuth : List Byte → List Byte → List Byte → Prop)
    (pub : ClaimPublicInput) (w : ClaimWitness) : Prop :=
  pub.idCom = identityCommitment P ⟨w.rev, w.salt⟩ ∧
    w.handle = epochBindingHandle P w.rev pub.epoch ∧
    pub.rho = blindedBinding P w.handle pub.intentId ∧
    zkAceAuth w.rev
      (claimMessage P pub.chain pub.asset pub.epoch pub.intentId pub.rho
        pub.amount pub.dest pub.expiry pub.nonce)
      w.authWitness

/-- Characterization of `ClaimRelation` (without `@[simp]` to preserve abstraction). -/
theorem claimRelation_iff (P : ProtocolParams)
    (zkAceAuth : List Byte → List Byte → List Byte → Prop)
    (pub : ClaimPublicInput) (w : ClaimWitness) :
    ClaimRelation P zkAceAuth pub w ↔
      pub.idCom = identityCommitment P ⟨w.rev, w.salt⟩ ∧
      w.handle = epochBindingHandle P w.rev pub.epoch ∧
      pub.rho = blindedBinding P w.handle pub.intentId ∧
      zkAceAuth w.rev
        (claimMessage P pub.chain pub.asset pub.epoch pub.intentId pub.rho
          pub.amount pub.dest pub.expiry pub.nonce)
        w.authWitness :=
  Iff.rfl

/-- Public inputs to the cross-chain n-VM claim relation (`main.tex:603-612`). -/
@[ext] structure CrossClaimPublicInput where
  /-- Recipient identity commitment $\IDcom_B$. -/
  idCom : List Byte
  /-- On-chain blinded recipient binding $\rho$. -/
  rho : List Byte
  /-- Source chain identifier $c_s$. -/
  srcChain : List Byte
  /-- Stored source-asset descriptor $a$. -/
  asset : List Byte
  /-- Coarse binding epoch label $e$. -/
  epoch : List Byte
  /-- Destination VM identifier $c_d$. -/
  dstChain : List Byte
  /-- Intent identifier $\texttt{intentId}$. -/
  intentId : List Byte
  /-- Quoted amount $v$. -/
  amount : ℕ
  /-- Destination address $\beta_{c_d}$ on $c_d$. -/
  dest : List Byte
  /-- Intent expiration timestamp $T_{\mathsf{exp}}$. -/
  expiry : ℕ
  /-- Cross-chain replay nonce $n_d$. -/
  nonce : ℕ
  deriving DecidableEq, Repr

/-- Cross-chain claim relation (`main.tex:603-612`): identical identity and blinded-binding checks
as `ClaimRelation`, authorizing `crossClaimMessage` instead of `claimMessage`. -/
def CrossClaimRelation (P : ProtocolParams)
    (zkAceAuth : List Byte → List Byte → List Byte → Prop)
    (pub : CrossClaimPublicInput) (w : ClaimWitness) : Prop :=
  pub.idCom = identityCommitment P ⟨w.rev, w.salt⟩ ∧
    w.handle = epochBindingHandle P w.rev pub.epoch ∧
    pub.rho = blindedBinding P w.handle pub.intentId ∧
    zkAceAuth w.rev
      (crossClaimMessage P pub.srcChain pub.asset pub.epoch pub.dstChain pub.intentId
        pub.rho pub.amount pub.dest pub.expiry pub.nonce)
      w.authWitness

/-- Characterization of `CrossClaimRelation` (without `@[simp]` to preserve abstraction). -/
theorem crossClaimRelation_iff (P : ProtocolParams)
    (zkAceAuth : List Byte → List Byte → List Byte → Prop)
    (pub : CrossClaimPublicInput) (w : ClaimWitness) :
    CrossClaimRelation P zkAceAuth pub w ↔
      pub.idCom = identityCommitment P ⟨w.rev, w.salt⟩ ∧
      w.handle = epochBindingHandle P w.rev pub.epoch ∧
      pub.rho = blindedBinding P w.handle pub.intentId ∧
      zkAceAuth w.rev
        (crossClaimMessage P pub.srcChain pub.asset pub.epoch pub.dstChain pub.intentId
          pub.rho pub.amount pub.dest pub.expiry pub.nonce)
        w.authWitness :=
  Iff.rfl

/-! ### Public metadata and on-chain observer views (Section 5, `main.tex:706-763`) -/

/-- Explicitly public metadata tuple $m = (c, a, v, e, t, \texttt{status})$ (`main.tex:718`). -/
@[ext] structure PublicMetadata where
  /-- Chain identifier $c$. -/
  chain : List Byte
  /-- Asset descriptor $a$. -/
  asset : List Byte
  /-- Quoted payment amount $v$. -/
  amount : ℕ
  /-- Coarse public binding epoch label $e$. -/
  epoch : List Byte
  /-- Public block timestamp $t$. -/
  timestamp : ℕ
  /-- Lifecycle status of the intent. -/
  status : IntentStatus
  deriving DecidableEq, Repr

/-- Post-claim event data emitted when an intent is claimed (`main.tex:693-694, 794-798`). -/
@[ext] structure ClaimDisclosure where
  /-- Public claim destination address $\beta$. -/
  dest : List Byte
  /-- Optional identity commitment $\IDcom_B$ exposed if the verifier interface reveals it. -/
  exposedIdCom : Option (List Byte)
  deriving DecidableEq, Repr

/-- Single publicly observable on-chain intent tuple (`main.tex:710`). -/
@[ext] structure OnChainIntentView where
  /-- Random intent identifier $\texttt{intentId}_i$. -/
  intentId : List Byte
  /-- Deterministic payment address $\alpha_i$. -/
  depositAddr : List Byte
  /-- Intent-specific blinded binding $\rho_i$. -/
  rho : List Byte
  /-- Explicitly public metadata $(c_i, a_i, v_i, e_i, t_i, \texttt{status}_i)$. -/
  metadata : PublicMetadata
  /-- Optional post-claim disclosure (present only after claim). -/
  claimLog : Option ClaimDisclosure
  deriving DecidableEq, Repr

/-- Definition (Observer View, `main.tex:706-713`): full public on-chain state visible to an
observer $\mathcal{O}$ with no access to $\mathcal{R}$'s private directory. -/
abbrev ObserverView := List OnChainIntentView

/-- Pre-claim projection of a single funded-unclaimed intent tuple, omitting all claim-time
disclosures (`main.tex:760-763`). -/
@[ext] structure PreClaimIntentView where
  /-- Random intent identifier $\texttt{intentId}_i$. -/
  intentId : List Byte
  /-- Deterministic payment address $\alpha_i$. -/
  depositAddr : List Byte
  /-- Intent-specific blinded binding $\rho_i$. -/
  rho : List Byte
  /-- Explicitly public metadata $(c_i, a_i, v_i, e_i, t_i, \texttt{status}_i)$. -/
  metadata : PublicMetadata
  deriving DecidableEq, Repr

/-- Definition (Pre-Claim View, `main.tex:760-763`): restriction of `ObserverView` to funded
unclaimed intents, stripping all claim-time disclosures. -/
@[expose] def preClaimView (view : ObserverView) : List PreClaimIntentView :=
  (view.filter fun entry => decide (entry.metadata.status = IntentStatus.funded) &&
      entry.claimLog.isNone).map
    fun entry => ⟨entry.intentId, entry.depositAddr, entry.rho, entry.metadata⟩

/-- Every tuple in `preClaimView` has status `IntentStatus.funded`. -/
theorem status_eq_funded_of_mem_preClaimView {view : ObserverView} {item : PreClaimIntentView}
    (h : item ∈ preClaimView view) : item.metadata.status = IntentStatus.funded := by
  simp only [preClaimView, List.mem_map, List.mem_filter, Bool.and_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨entry, ⟨_, hstat, _⟩, rfl⟩ := h
  exact hstat

/-- Projecting a quote tuple to its pre-claim on-chain view omits $(K_{B,e}, \tau_B,
\pi^{\mathsf{quote}})$ (`main.tex:803`). -/
@[expose] def QuoteTuple.toPreClaimView (q : QuoteTuple) (timestamp : ℕ)
    (status : IntentStatus) : PreClaimIntentView :=
  ⟨q.intentId, q.depositAddr, q.rho,
    ⟨q.chain, q.asset, q.amount, q.epoch, timestamp, status⟩⟩

end Papers.arxiv_2603_26970
