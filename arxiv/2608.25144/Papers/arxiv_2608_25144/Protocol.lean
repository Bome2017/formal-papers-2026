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

public import CslibFrontier.Crypto.Computational.CollisionResistant
public import CslibFrontier.Crypto.Computational.Signature.Scheme
public import Papers.arxiv_2608_25144.Encoding

/-!
# Protocol Primitives: Two-Stage Anchors, Signature Chaining, and Attestation

This module formalizes Sections 3, 5.2, 5.3, 5.4, and the composite verifier `Vrfy*` of Section 6
of Dmytro Diikun, *"CA-less Mutual Co-Signing of Documents over a Unidirectional Visual Channel
with Transported Hardware Attestation"* (`arXiv:2608.25144`).

## Main definitions

* `Papers.arxiv_2608_25144.ColonFreeBytes`: byte strings excluding `:` (such as UUIDs and Base64
  tokens).
* `Papers.arxiv_2608_25144.anchor1Preimage`, `anchor1Raw`, `anchor1`, `anchor2Preimage`,
  `anchor2`: the two-stage hash anchors `h_1 = H(ver || RS || C)` and
  `h_2 = H(ver || RS || h_1 || enc(id_B))` (Section 5.2).
* `Papers.arxiv_2608_25144.msgA`, `msgB`: the domain-separated chained signing messages
  `m_A = "A:" || id || ":" || h_1` and `m_B = "B:" || id || ":" || h_2 || ":" || pk_A || ":" || σ_A`
  (Section 5.3).
* `Papers.arxiv_2608_25144.CoSignedRecord`, `vrfyStar`: a co-signed record `R` and the
  third-party verifier `Vrfy*(R)` (Section 6).
* `Papers.arxiv_2608_25144.clientDataHash`, `deviceTokenDigestA`, `deviceTokenDigestB`,
  `AttestationScheme`, `attVer`: hardware attestation primitives and challenge binding
  `cdh = H(c || H(pk))` (Sections 3 and 5.4).
* `Papers.arxiv_2608_25144.isByteCollision`, `byteCollisionExperiment`: byte-level collision
  experiment, bridged directly to `Cslib.Crypto.collisionExperiment`.

## Main results

* `Papers.arxiv_2608_25144.anchor1Preimage_ver_sep`, `anchor1Preimage_inj`, `anchor2Preimage_inj`:
  cross-scheme domain separation and preimage injectivity for the two-stage hash anchor.
* `Papers.arxiv_2608_25144.msgA_ne_msgB`, `msgA_injective`, `msgB_injective`: cross-role domain
  separation and unique decodability of `m_A` and `m_B` (allowing `:` inside `pk_A`, matching
  `B64(X):B64(Y)` in Section 7 and Theorem 2).
* `Papers.arxiv_2608_25144.vrfyStar_honest`: completeness of the two-turn protocol without
  re-signing `σ_A`.
* `Papers.arxiv_2608_25144.extractClientDataHashCollision_spec`: outer-or-inner `H`-collision
  extraction from distinct `(c, pk)` pairs sharing a client-data hash `H(c || H(pk))`.
* `Papers.arxiv_2608_25144.succProbability_byteCollisionExperiment_eq_cslib`: exact equivalence
  between `byteCollisionExperiment` and `Cslib.Crypto.collisionExperiment`.
-/

public section

namespace Papers.arxiv_2608_25144

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### Colon-free byte strings (UUIDs, Base64 tokens, hex digests) -/

/-- A byte string guaranteed not to contain the colon delimiter `:` (`0x3A`). -/
@[ext]
structure ColonFreeBytes where
  /-- Underlying byte sequence. -/
  bytes : List Byte
  /-- Absence of `:` (`0x3A`). -/
  noColon : colonByte ∉ bytes
  deriving DecidableEq

instance : Inhabited ColonFreeBytes where
  default := ⟨[], by simp⟩

/-- Construct a `ColonFreeBytes` from the lowercase ASCII hex encoding of any byte list. -/
@[expose] def ColonFreeBytes.ofHex (bs : List Byte) : ColonFreeBytes :=
  ⟨hexEncode bs, colonByte_not_mem_hexEncode bs⟩

theorem FixedBytes.toList_injective {d : ℕ} : Function.Injective (FixedBytes.toList (n := d)) := by
  intro x y h
  exact List.ofFn_injective h

/-! ### Two-stage hash anchor (Section 5.2) -/

/-- Preimage of the first anchor: `ver || RS || C` (Section 5.2). -/
@[expose] def anchor1Preimage (ver content : List Byte) : List Byte :=
  ver ++ [rsByte] ++ content

/-- First anchor computed directly from the canonical content string `C`:
`h_1 = H(ver || RS || C)`. -/
@[expose] def anchor1Raw {d : ℕ} (H : List Byte → FixedBytes d)
    (ver content : List Byte) : FixedBytes d :=
  H (anchor1Preimage ver content)

/-- First anchor computed from a content vector `c` via canonicalization `enc`:
`h_1(c) = H(ver || RS || enc(c))`. -/
@[expose] def anchor1 {d : ℕ} {α : Type*} (H : List Byte → FixedBytes d)
    (ver : List Byte) (enc : α → List Byte) (c : α) : FixedBytes d :=
  anchor1Raw H ver (enc c)

/-- Preimage of the second anchor: `ver || RS || h_1 || enc(id_B)` (Section 5.2). -/
@[expose] def anchor2Preimage {d : ℕ} (ver : List Byte) (h1 : FixedBytes d)
    (encIdB : List Byte) : List Byte :=
  ver ++ [rsByte] ++ h1.toList ++ encIdB

/-- Second anchor binding `B`'s identity fields to `h_1`:
`h_2 = H(ver || RS || h_1 || enc(id_B))`. -/
@[expose] def anchor2 {d : ℕ} {β : Type*} (H : List Byte → FixedBytes d)
    (ver : List Byte) (encB : β → List Byte) (h1 : FixedBytes d) (idB : β) : FixedBytes d :=
  H (anchor2Preimage ver h1 (encB idB))

/-- Proof-prose variant of the second-anchor preimage from the proof of Theorem 1:
`h_1 || RS || enc(id_B)`. -/
@[expose] def anchor2PreimageSep {d : ℕ} (h1 : FixedBytes d) (encIdB : List Byte) : List Byte :=
  h1.toList ++ [rsByte] ++ encIdB

/-- For a fixed scheme tag `ver`, `anchor1Preimage ver` is injective in the content string `C`. -/
theorem anchor1Preimage_inj {ver c₁ c₂ : List Byte}
    (heq : anchor1Preimage ver c₁ = anchor1Preimage ver c₂) : c₁ = c₂ := by
  simpa [anchor1Preimage, List.append_assoc] using heq

/-- **Cross-scheme domain separation (Section 5.2)**: distinct `RS`-free scheme tags `ver₁ ≠ ver₂`
yield disjoint first-anchor preimages for all contents. -/
theorem anchor1Preimage_ver_sep {ver₁ ver₂ c₁ c₂ : List Byte}
    (h₁ : rsByte ∉ ver₁) (h₂ : rsByte ∉ ver₂) (hne : ver₁ ≠ ver₂) :
    anchor1Preimage ver₁ c₁ ≠ anchor1Preimage ver₂ c₂ := by
  intro heq
  have heq' : ver₁ ++ rsByte :: c₁ = ver₂ ++ rsByte :: c₂ := by
    simpa [anchor1Preimage, List.append_assoc] using heq
  exact hne (append_sep_inj_left h₁ h₂ heq').1

/-- For a fixed scheme tag `ver`, `anchor2Preimage ver` is jointly injective in `(h_1, enc(id_B))`
because `h_1` has fixed byte length `d`. -/
theorem anchor2Preimage_inj {d : ℕ} {ver : List Byte} {h₁ h₁' : FixedBytes d} {e₁ e₂ : List Byte}
    (heq : anchor2Preimage ver h₁ e₁ = anchor2Preimage ver h₁' e₂) :
    h₁ = h₁' ∧ e₁ = e₂ := by
  have htail : h₁.toList ++ e₁ = h₁'.toList ++ e₂ := by
    have heq' : (ver ++ [rsByte]) ++ (h₁.toList ++ e₁) =
        (ver ++ [rsByte]) ++ (h₁'.toList ++ e₂) := by
      simpa [anchor2Preimage, List.append_assoc] using heq
    exact List.append_cancel_left heq'
  have ⟨hh, he⟩ := List.append_inj htail (by simp)
  exact ⟨FixedBytes.toList_injective hh, he⟩

/-- The `h_1 || RS || e` variant of the second-anchor preimage is likewise jointly injective in
`(h_1, e)` because `h_1` has fixed byte length `d`. -/
theorem anchor2PreimageSep_inj {d : ℕ} {h₁ h₁' : FixedBytes d} {e₁ e₂ : List Byte}
    (heq : anchor2PreimageSep h₁ e₁ = anchor2PreimageSep h₁' e₂) :
    h₁ = h₁' ∧ e₁ = e₂ := by
  have heq' : h₁.toList ++ (rsByte :: e₁) = h₁'.toList ++ (rsByte :: e₂) := by
    simpa [anchor2PreimageSep, List.append_assoc] using heq
  have ⟨hh, he⟩ := List.append_inj heq' (by simp)
  exact ⟨FixedBytes.toList_injective hh, List.cons.inj he |>.2⟩

/-! ### Signed messages, chaining, and composite verifier `Vrfy*` (Sections 5.3 and 6) -/

/-- Initiator signed message `m_A = "A:" || id || ":" || hex(h_1)` (Section 5.3). -/
@[expose] def msgA {d : ℕ} (id : ColonFreeBytes) (h1 : FixedBytes d) : List Byte :=
  [asciiAByte, colonByte] ++ id.bytes ++ [colonByte] ++ hexEncode h1.toList

/-- Responder chained signed message
`m_B = "B:" || id || ":" || hex(h_2) || ":" || encPK(pk_A) || ":" || encSig(σ_A)`
(Section 5.3). -/
@[expose] def msgB {d : ℕ} {PK Sig : Type*} (encPK : PK → List Byte) (encSig : Sig → List Byte)
    (id : ColonFreeBytes) (h2 : FixedBytes d) (pkA : PK) (sigA : Sig) : List Byte :=
  [asciiBByte, colonByte] ++ id.bytes ++ [colonByte] ++ hexEncode h2.toList ++
    [colonByte] ++ encPK pkA ++ [colonByte] ++ encSig sigA

/-- **Cross-role domain separation (Section 5.3)**: party `A` messages (`"A:..."`) and party `B`
messages (`"B:..."`) never collide. -/
theorem msgA_ne_msgB {d : ℕ} {PK Sig : Type*} (encPK : PK → List Byte) (encSig : Sig → List Byte)
    (id₁ id₂ : ColonFreeBytes) (h1 h2 : FixedBytes d) (pkA : PK) (sigA : Sig) :
    msgA id₁ h1 ≠ msgB encPK encSig id₂ h2 pkA sigA := by
  intro h
  simp only [msgA, msgB, List.cons_append, List.nil_append, List.cons.injEq] at h
  exact asciiAByte_ne_asciiBByte h.1

/-- **Unique decodability of `m_A` (Theorem 3 proof)**: `m_A = "A:" || id || ":" || hex(h_1)`
uniquely determines `(id, h_1)` because `id` contains no `:` and `hexEncode` is injective. -/
theorem msgA_injective {d : ℕ} {id₁ id₂ : ColonFreeBytes} {h₁ h₂ : FixedBytes d}
    (heq : msgA id₁ h₁ = msgA id₂ h₂) :
    id₁ = id₂ ∧ h₁ = h₂ := by
  have htail : id₁.bytes ++ colonByte :: hexEncode h₁.toList =
      id₂.bytes ++ colonByte :: hexEncode h₂.toList := by
    simpa [msgA, List.append_assoc] using heq
  have ⟨hid, hhex⟩ := append_sep_inj_left id₁.noColon id₂.noColon htail
  exact ⟨ColonFreeBytes.ext hid, FixedBytes.toList_injective (hexEncode_injective hhex)⟩

/-- **Unique decodability of `m_B` (Theorem 2 proof)**:
`m_B = "B:" || id || ":" || hex(h_2) || ":" || encPK(pk_A) || ":" || encSig(σ_A)` uniquely
determines `(id, h_2, pk_A, σ_A)` whenever `encPK` and `encSig` are injective and `encSig` is
colon-free (as for Base64-encoded DER signatures). Notably, `encPK` is permitted to contain `:`,
accommodating the `B64(X):B64(Y)` public-key serialization of Section 7. -/
theorem msgB_injective {d : ℕ} {PK Sig : Type*}
    {encPK : PK → List Byte} {encSig : Sig → List Byte}
    (hPK : Function.Injective encPK) (hSig : Function.Injective encSig)
    (hSigNoColon : ∀ σ, colonByte ∉ encSig σ)
    {id₁ id₂ : ColonFreeBytes} {h₁ h₂ : FixedBytes d} {pk₁ pk₂ : PK} {σ₁ σ₂ : Sig}
    (heq : msgB encPK encSig id₁ h₁ pk₁ σ₁ = msgB encPK encSig id₂ h₂ pk₂ σ₂) :
    id₁ = id₂ ∧ h₁ = h₂ ∧ pk₁ = pk₂ ∧ σ₁ = σ₂ := by
  have h1 : id₁.bytes ++ colonByte :: (hexEncode h₁.toList ++ colonByte ::
      (encPK pk₁ ++ colonByte :: encSig σ₁)) =
      id₂.bytes ++ colonByte :: (hexEncode h₂.toList ++ colonByte ::
      (encPK pk₂ ++ colonByte :: encSig σ₂)) := by
    simpa [msgB, List.append_assoc] using heq
  have ⟨hid, h2⟩ := append_sep_inj_left id₁.noColon id₂.noColon h1
  have ⟨hhex, h3⟩ := append_sep_inj_left
    (colonByte_not_mem_hexEncode h₁.toList) (colonByte_not_mem_hexEncode h₂.toList) h2
  have ⟨hpk, hsig⟩ := append_sep_inj_right (hSigNoColon σ₁) (hSigNoColon σ₂) h3
  exact ⟨ColonFreeBytes.ext hid, FixedBytes.toList_injective (hexEncode_injective hhex),
    hPK hpk, hSig hsig⟩

/-- A mutually co-signed document record `R = (id, C, id_B, pk_A, σ_A, pk_B, σ_B)` (Section 6). -/
@[ext]
structure CoSignedRecord (β PK Sig : Type) where
  /-- Document identifier `id` (UUID, colon-free). -/
  id : ColonFreeBytes
  /-- Canonical A-content byte string `C = enc(vec C)`. -/
  content : List Byte
  /-- Responder identity fields `id_B`. -/
  idB : β
  /-- Initiator public key `pk_A`. -/
  pkA : PK
  /-- Initiator signature `σ_A` on `m_A`. -/
  sigA : Sig
  /-- Responder public key `pk_B`. -/
  pkB : PK
  /-- Responder signature `σ_B` on `m_B`. -/
  sigB : Sig
  deriving DecidableEq

/-- Third-party offline verifier `Vrfy*(R)` of Section 6:
`Vrfy*(R) = 1 ↔ Vrfy(pk_A, m_A, σ_A) = 1 ∧ Vrfy(pk_B, m_B, σ_B) = 1`. -/
def vrfyStar {d : ℕ} {β PK SK Sig : Type}
    (H : List Byte → FixedBytes d) (ver : List Byte) (encB : β → List Byte)
    (encPK : PK → List Byte) (encSig : Sig → List Byte)
    (S : Signature.Scheme PK SK (List Byte) Sig) (R : CoSignedRecord β PK Sig) : Bool :=
  let h1 := anchor1Raw H ver R.content
  let mA := msgA R.id h1
  let h2 := anchor2 H ver encB h1 R.idB
  let mB := msgB encPK encSig R.id h2 R.pkA R.sigA
  S.verify R.pkA mA R.sigA && S.verify R.pkB mB R.sigB

theorem vrfyStar_eq_true_iff {d : ℕ} {β PK SK Sig : Type}
    (H : List Byte → FixedBytes d) (ver : List Byte) (encB : β → List Byte)
    (encPK : PK → List Byte) (encSig : Sig → List Byte)
    (S : Signature.Scheme PK SK (List Byte) Sig) (R : CoSignedRecord β PK Sig) :
    vrfyStar H ver encB encPK encSig S R = true ↔
      S.verify R.pkA (msgA R.id (anchor1Raw H ver R.content)) R.sigA = true ∧
      S.verify R.pkB
        (msgB encPK encSig R.id (anchor2 H ver encB (anchor1Raw H ver R.content) R.idB)
          R.pkA R.sigA)
        R.sigB = true := by
  simp [vrfyStar]

/-- **Completeness of the two-turn protocol (Sections 5.2--5.3)**: if `S` is correct, party `A`
signs `m_A` using only `h_1` (before `B` is known), and party `B` subsequently computes `h_2` and
signs `m_B`, then `Vrfy*` accepts without `A` ever re-signing. -/
theorem vrfyStar_honest {d : ℕ} {β PK SK Sig : Type}
    (H : List Byte → FixedBytes d) (ver : List Byte) (encB : β → List Byte)
    (encPK : PK → List Byte) (encSig : Sig → List Byte)
    {S : Signature.Scheme PK SK (List Byte) Sig} (hCorrect : S.Correct)
    {keysA keysB : PK × SK}
    (hA : keysA ∈ (ProbComp.eval S.keyGen).support)
    (hB : keysB ∈ (ProbComp.eval S.keyGen).support)
    (id : ColonFreeBytes) (content : List Byte) (idB : β)
    {σA σB : Sig}
    (hσA : σA ∈ (ProbComp.eval (S.sign keysA.2 (msgA id (anchor1Raw H ver content)))).support)
    (hσB : σB ∈ (ProbComp.eval (S.sign keysB.2
      (msgB encPK encSig id (anchor2 H ver encB (anchor1Raw H ver content) idB)
        keysA.1 σA))).support) :
    vrfyStar H ver encB encPK encSig S ⟨id, content, idB, keysA.1, σA, keysB.1, σB⟩ = true := by
  rw [vrfyStar_eq_true_iff]
  exact ⟨hCorrect keysA hA _ σA hσA, hCorrect keysB hB _ σB hσB⟩

/-! ### Transported hardware attestation primitives (Sections 3 and 5.4) -/

/-- Platform-attested client-data hash `cdh = H(c || H(pk))` (Section 5.4). -/
@[expose] def clientDataHash {d : ℕ} (H : List Byte → FixedBytes d)
    (challenge pkBytes : List Byte) : FixedBytes d :=
  H (challenge ++ (H pkBytes).toList)

/-- Context-separated attestation token digest for party `A`:
`H("ctx_device_A:" || τ_A)` (Section 5.4, Appendix B). -/
@[expose] def deviceTokenDigestA {d : ℕ} (H : List Byte → FixedBytes d)
    (tauA : List Byte) : FixedBytes d :=
  H (utf8Bytes "ctx_device_A:" ++ tauA)

/-- Context-separated attestation token digest for party `B`:
`H("ctx_device_B:" || τ_B)` (Appendix B). -/
@[expose] def deviceTokenDigestB {d : ℕ} (H : List Byte → FixedBytes d)
    (tauB : List Byte) : FixedBytes d :=
  H (utf8Bytes "ctx_device_B:" ++ tauB)

/-- Extract an `H`-collision (either outer `c || H(pk)` or inner `pk`) from two distinct pairs
`(c₁, pk₁) ≠ (c₂, pk₂)` with the same client-data hash `H(c₁ || H(pk₁)) = H(c₂ || H(pk₂))`. -/
def extractClientDataHashCollision {d : ℕ} (H : List Byte → FixedBytes d)
    (c₁ pk₁ c₂ pk₂ : List Byte) : List Byte × List Byte :=
  if c₁ ++ (H pk₁).toList ≠ c₂ ++ (H pk₂).toList then
    (c₁ ++ (H pk₁).toList, c₂ ++ (H pk₂).toList)
  else
    (pk₁, pk₂)

/-- Correctness of `extractClientDataHashCollision`: whenever `(c₁, pk₁) ≠ (c₂, pk₂)` share the
same `clientDataHash`, the extracted pair is a genuine `H`-collision (`m₁ ≠ m₂` and `H m₁ = H m₂`).
-/
theorem extractClientDataHashCollision_spec {d : ℕ} (H : List Byte → FixedBytes d)
    {c₁ pk₁ c₂ pk₂ : List Byte}
    (hne : (c₁, pk₁) ≠ (c₂, pk₂))
    (hcdh : clientDataHash H c₁ pk₁ = clientDataHash H c₂ pk₂) :
    let pair := extractClientDataHashCollision H c₁ pk₁ c₂ pk₂
    pair.1 ≠ pair.2 ∧ H pair.1 = H pair.2 := by
  dsimp only
  unfold extractClientDataHashCollision
  split_ifs with houter
  · exact ⟨houter, hcdh⟩
  · push Not at houter
    have hclen : c₁.length = c₂.length := by
      have htot := congrArg List.length houter
      simp only [List.length_append, FixedBytes.length_toList] at htot
      omega
    have ⟨hc, hHpk⟩ := List.append_inj houter hclen
    have hpkNe : pk₁ ≠ pk₂ := fun hpk => hne (Prod.ext hc hpk)
    exact ⟨hpkNe, FixedBytes.toList_injective hHpk⟩

/-- A hardware attestation scheme `Att = (GenKey, GenAttest, AttVerRaw)` operating on fixed-length
`d`-byte client-data hashes (Sections 3 and 5.4). -/
structure AttestationScheme (d : ℕ) (PK Token : Type) where
  /-- Generate a fresh key pair inside a genuine secure element and return its public key. -/
  genKey : ProbComp PK
  /-- Produce a platform attestation token binding `pk` and client-data hash `cdh`. -/
  genAttest : PK → FixedBytes d → ProbComp Token
  /-- Verify an attestation token against `(pk, cdh)`. -/
  verifyRaw : PK → FixedBytes d → Token → Bool

/-- Challenge-bound attestation verifier `AttVer(pk, c, τ) := AttVerRaw(pk, H(c || H(pk)), τ)`
(Sections 5.4 and 6.3). -/
def attVer {d : ℕ} {PK Token : Type}
    (H : List Byte → FixedBytes d) (encPK : PK → List Byte)
    (Att : AttestationScheme d PK Token) (pk : PK) (challenge : List Byte) (tau : Token) : Bool :=
  Att.verifyRaw pk (clientDataHash H challenge (encPK pk)) tau

theorem attVer_eq_true_iff {d : ℕ} {PK Token : Type}
    (H : List Byte → FixedBytes d) (encPK : PK → List Byte)
    (Att : AttestationScheme d PK Token) (pk : PK) (challenge : List Byte) (tau : Token) :
    attVer H encPK Att pk challenge tau = true ↔
      Att.verifyRaw pk (clientDataHash H challenge (encPK pk)) tau = true := by
  unfold attVer
  rfl

/-! ### Byte-level collision experiment and bridge to `Cslib.Crypto.collisionExperiment` -/

/-- Test whether `(m₁, m₂)` is a byte-level collision for `H : List Byte → FixedBytes d`. -/
def isByteCollision {d : ℕ} (H : List Byte → FixedBytes d) (m₁ m₂ : List Byte) : Bool :=
  (m₁ != m₂) && decide (H m₁ = H m₂)

theorem isByteCollision_eq_true_iff {d : ℕ} (H : List Byte → FixedBytes d)
    {m₁ m₂ : List Byte} :
    isByteCollision H m₁ m₂ = true ↔ m₁ ≠ m₂ ∧ H m₁ = H m₂ := by
  simp [isByteCollision]

/-- Byte-level collision-finding experiment for `H : List Byte → FixedBytes d`. -/
def byteCollisionExperiment {d : ℕ} (H : List Byte → FixedBytes d)
    (adversary : ProbComp (List Byte × List Byte)) : Experiment := do
  let pair ← adversary
  return isByteCollision H pair.1 pair.2

/-- Distribution law of `byteCollisionExperiment`. -/
theorem eval_byteCollisionExperiment {d : ℕ} (H : List Byte → FixedBytes d)
    (adversary : ProbComp (List Byte × List Byte)) :
    ProbComp.eval (byteCollisionExperiment H adversary) =
      (ProbComp.eval adversary).bind fun pair => PMF.pure (isByteCollision H pair.1 pair.2) := by
  simp only [byteCollisionExperiment, ProbComp.eval_bind, ProbComp.eval_pure]

/-- Exact bridge between `byteCollisionExperiment` and `Cslib.Crypto.collisionExperiment` over
`List Bool` via `bytesToBitsBE`. -/
theorem succProbability_byteCollisionExperiment_eq_cslib {d : ℕ}
    (H : List Byte → FixedBytes d) (Hbits : List Bool → FixedBytes d)
    (hagree : ∀ x, Hbits (bytesToBitsBE x) = H x)
    (adversary : ProbComp (List Byte × List Byte)) :
    (byteCollisionExperiment H adversary).succProbability =
      (Cslib.Crypto.collisionExperiment (Param := Unit) (Digest := fun _ => FixedBytes d)
        (fun _ => Hbits) (fun _ _ _ => true)
        (fun _ _ => (fun p => (bytesToBitsBE p.1, bytesToBitsBE p.2)) <$> adversary)
        0 ()).succProbability := by
  apply congrArg Game.succProbability
  simp only [byteCollisionExperiment, Cslib.Crypto.collisionExperiment, ProbComp.eval_bind,
    ProbComp.eval_map, ProbComp.eval_pure, PMF.bind_map, Function.comp_def]
  congr 1 with pair : 1
  congr 1
  rw [Bool.eq_iff_iff, isByteCollision_eq_true_iff, Cslib.Crypto.isCollisionFor_eq_true_iff]
  simp only [true_and, hagree, ne_eq, bytesToBitsBE_injective.eq_iff]

/-- Pointwise Boolean union bound on a common PMF `μ`: if `f x = true` implies
`g₁ x = true ∨ g₂ x = true` on `μ.support`, then the success probability of `f` is at most the
sum of the success probabilities of `g₁` and `g₂`. -/
theorem succProbability_bind_pure_le_add {α : Type*} (μ : PMF α) (f g₁ g₂ : α → Bool)
    (h : ∀ x ∈ μ.support, f x = true → g₁ x = true ∨ g₂ x = true) :
    Game.succProbability (μ.bind fun x => PMF.pure (f x)) ≤
      Game.succProbability (μ.bind fun x => PMF.pure (g₁ x)) +
      Game.succProbability (μ.bind fun x => PMF.pure (g₂ x)) := by
  have hle : (μ.bind fun x => PMF.pure (f x)) true ≤
      (μ.bind fun x => PMF.pure (g₁ x)) true + (μ.bind fun x => PMF.pure (g₂ x)) true := by
    rw [PMF.bind_apply, PMF.bind_apply, PMF.bind_apply, ← tsum_add]
    refine tsum_le_tsum fun x => ?_
    by_cases hx : x ∈ μ.support
    · rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      cases hf : f x
      · simp
      · rcases h x hx hf with h1 | h2
        · simp [h1]
        · simp [h2]
    · have h0 : μ x = 0 := by simpa [PMF.mem_support_iff] using hx
      simp [h0]
  rw [Game.succProbability, Game.succProbability, Game.succProbability,
    ← ENNReal.toNNReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  exact ENNReal.toNNReal_mono
    (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) hle

end Papers.arxiv_2608_25144
