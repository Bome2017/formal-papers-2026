module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Ginesin, "Git Hash Chain
   Malleability", arXiv:2607.02820, https://arxiv.org/abs/2607.02820. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Primitives.ByteString
public import Papers.arxiv_2607_02820.Defs

import Mathlib.Tactic.Linarith

/-!
# Structural Malleation of OpenPGP Version 4 Signature Packets (RSA and EdDSA)

This module formalizes Section 3.2 (*Structural malleation (RSA and EdDSA)*, `main.tex:149-155`)
and the unhashed-subpacket stripping mitigation from Section 7 (`main.tex:316`) of Jacob
Ginesin, *"Git Hash Chain Malleability"* (`arXiv:2607.02820`).

## Main definitions

* `Papers.arxiv_2607_02820.OpenPGPSubpacket`: an RFC 4880 §5.2.3 subpacket `(subType, data)`
  with bit-7 criticality (`isCritical`) and private/experimental type `100`
  (`privateExperimentalSubpacket`; `main.tex:153`).
* `Papers.arxiv_2607_02820.OpenPGPV4SigPacket`: an RFC 4880 §5.2.3 version-4 signature packet
  separating `hashedSubpackets`, `unhashedSubpackets`, and `sigMaterial` (`main.tex:151`).
* `Papers.arxiv_2607_02820.v4SignedInput`: the exact RFC 4880 §5.2.4 byte stream hashed during
  signature generation and verification (excluding `unhashedSubpackets` by construction).
* `Papers.arxiv_2607_02820.serializeV4Packet` and `parseV4Packet`: OpenPGP v4 packet wire
  serialization (with 5-octet long-length outer header; `main.tex:154`) and round-trip parser.
* `Papers.arxiv_2607_02820.openPGPV4Verify`: conforming RFC 4880 verifier enforcing critical
  subpacket recognition while ignoring unknown non-critical subpackets (`main.tex:153`).
* `Papers.arxiv_2607_02820.appendUnhashedSubpacket`: structural malleator appending a
  non-critical type-100 subpacket to `unhashedSubpackets` (`main.tex:153-154`).
* `Papers.arxiv_2607_02820.stripUnhashed`: canonicalization mitigation removing unhashed
  subpackets before identity derivation (`main.tex:316`).

## Main results

* `parseV4Packet_serializeV4Packet` and `serializeV4Packet_injective`: round-trip parsing and
  injectivity on well-formed v4 packets.
* `v4SignedInput_appendUnhashed`: appending an unhashed subpacket leaves the signed digest input
  byte-for-byte identical (`main.tex:154`).
* `openPGPV4Verify_appendUnhashed`: conforming local and server verifiers accept the malleated
  packet if and only if they accept the original (`main.tex:154`).
* `serializeV4Packet_appendUnhashed_ne`: appending an unhashed subpacket strictly increases the
  serialized packet length and produces distinct wire bytes (`main.tex:154`).
* `structural_malleation_succeeds_for_unique_algo`: structural malleation succeeds for RSA and
  EdDSA even when the underlying cryptographic signature scheme has strictly unique valid
  signatures (`main.tex:151`).
* `stripUnhashed_appendUnhashed`: stripping unhashed subpackets neutralizes structural
  malleation (`main.tex:316`).
-/

public section

namespace Papers.arxiv_2607_02820

open Cslib.Crypto

/-- OpenPGP public-key algorithm ID for RSA (RFC 4880 §9.1). -/
def openPGPAlgRSA : Byte := ⟨1, by decide⟩

/-- OpenPGP public-key algorithm ID for ECDSA (RFC 6637). -/
def openPGPAlgECDSA : Byte := ⟨19, by decide⟩

/-- OpenPGP public-key algorithm ID for EdDSA (RFC 9580). -/
def openPGPAlgEdDSA : Byte := ⟨22, by decide⟩

/-- OpenPGP new-format packet tag byte for Signature packets (tag 2: `0xC0 | 2 = 0xC2`). -/
def openPGPSigTagByte : Byte := ⟨194, by decide⟩

/-- Encode a 16-bit unsigned integer as 2 big-endian bytes. -/
def encodeUInt16BE (n : ℕ) : List Byte :=
  [⟨(n / 256) % 256, Nat.mod_lt _ (by decide)⟩,
   ⟨n % 256, Nat.mod_lt _ (by decide)⟩]

/-- Decode 2 big-endian bytes as a 16-bit unsigned integer. -/
def decodeUInt16BE (b₁ b₀ : Byte) : ℕ :=
  b₁.val * 256 + b₀.val

/-- Encode a 32-bit unsigned integer as 4 big-endian bytes. -/
def encodeUInt32BE (n : ℕ) : List Byte :=
  [⟨(n / 16777216) % 256, Nat.mod_lt _ (by decide)⟩,
   ⟨(n / 65536) % 256, Nat.mod_lt _ (by decide)⟩,
   ⟨(n / 256) % 256, Nat.mod_lt _ (by decide)⟩,
   ⟨n % 256, Nat.mod_lt _ (by decide)⟩]

/-- Decode 4 big-endian bytes as a 32-bit unsigned integer. -/
def decodeUInt32BE (b₃ b₂ b₁ b₀ : Byte) : ℕ :=
  ((b₃.val * 256 + b₂.val) * 256 + b₁.val) * 256 + b₀.val

/-- An OpenPGP signature subpacket (RFC 4880 §5.2.3.1). -/
@[ext]
structure OpenPGPSubpacket where
  /-- Subpacket type octet (bit 7 is the critical flag). -/
  subType : Byte
  /-- Subpacket body octets following the type octet. -/
  data : List Byte
  deriving DecidableEq

/-- Bit 7 of `subType` marks a subpacket as critical (RFC 4880 §5.2.3.1). -/
def OpenPGPSubpacket.isCritical (sp : OpenPGPSubpacket) : Bool :=
  decide (128 ≤ sp.subType.val)

/-- Construct a non-critical private/experimental subpacket of type `100` (RFC 4880 §5.2.3.1;
`main.tex:153`). -/
def privateExperimentalSubpacket (data : List Byte) : OpenPGPSubpacket :=
  { subType := ⟨100, by decide⟩, data := data }

@[simp]
theorem privateExperimentalSubpacket_isCritical (data : List Byte) :
    (privateExperimentalSubpacket data).isCritical = false := by rfl

/-- RFC 4880 §5.2.3.1 subpacket length header encoding (`len = 1 + data.length`). -/
def encodeSubpacketLen (len : ℕ) : List Byte :=
  if h1 : len < 192 then
    [⟨len, by omega⟩]
  else if h2 : len < 8384 then
    let adj := len - 192
    [⟨adj / 256 + 192, by omega⟩, ⟨adj % 256, Nat.mod_lt _ (by decide)⟩]
  else
    ⟨255, by decide⟩ :: encodeUInt32BE len

/-- Parse an RFC 4880 §5.2.3.1 subpacket length header, returning `(len, rest)`. -/
def parseSubpacketLen : List Byte → Option (ℕ × List Byte)
  | [] => none
  | b₀ :: rest =>
    if b₀.val < 192 then
      some (b₀.val, rest)
    else if b₀.val < 224 then
      match rest with
      | b₁ :: rest' => some ((b₀.val - 192) * 256 + b₁.val + 192, rest')
      | [] => none
    else if b₀.val = 255 then
      match rest with
      | b₃ :: b₂ :: b₁ :: b₀' :: rest' => some (decodeUInt32BE b₃ b₂ b₁ b₀', rest')
      | _ => none
    else
      none

/-- Serialize a single RFC 4880 subpacket (`len || subType || data`). -/
def encodeSubpacket (sp : OpenPGPSubpacket) : List Byte :=
  encodeSubpacketLen (1 + sp.data.length) ++ [sp.subType] ++ sp.data

/-- Serialize a list of subpackets without the 2-octet area-length prefix. -/
def encodeSubpackets (sps : List OpenPGPSubpacket) : List Byte :=
  sps.flatMap encodeSubpacket

/-- Serialize a subpacket area with its RFC 4880 2-octet big-endian length prefix. -/
def encodeSubpacketArea (sps : List OpenPGPSubpacket) : List Byte :=
  let bytes := encodeSubpackets sps
  encodeUInt16BE bytes.length ++ bytes

/-- Parse a single subpacket from the front of a byte stream. -/
def parseOneSubpacket (bs : List Byte) : Option (OpenPGPSubpacket × List Byte) :=
  match parseSubpacketLen bs with
  | none => none
  | some (len, rest) =>
    if 1 ≤ len ∧ len ≤ rest.length then
      match rest with
      | [] => none
      | st :: body =>
        let dlen := len - 1
        some ({ subType := st, data := body.take dlen }, body.drop dlen)
    else
      none

/-- Parse an exact byte slice of concatenated subpackets. -/
def parseSubpacketsSlice : ℕ → List Byte → Option (List OpenPGPSubpacket)
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, bs =>
    match parseOneSubpacket bs with
    | none => none
    | some (sp, rest) =>
      match parseSubpacketsSlice fuel rest with
      | none => none
      | some sps => some (sp :: sps)

/-- An RFC 4880 §5.2.3 version-4 OpenPGP signature packet (`main.tex:151`). -/
@[ext]
structure OpenPGPV4SigPacket where
  /-- Signature type octet (e.g. `0x00` binary document). -/
  sigType : Byte
  /-- Public-key algorithm octet (`1` = RSA, `19` = ECDSA, `22` = EdDSA). -/
  pubKeyAlg : Byte
  /-- Hash algorithm octet (e.g. `8` = SHA-256). -/
  hashAlg : Byte
  /-- Hashed subpacket region (covered by the cryptographic signature). -/
  hashedSubpackets : List OpenPGPSubpacket
  /-- Unhashed subpacket region (excluded from the cryptographic signature per RFC 4880 §5.2.3). -/
  unhashedSubpackets : List OpenPGPSubpacket
  /-- Upper octet of the left 16 bits of the signed hash value. -/
  hashLeft16Hi : Byte
  /-- Lower octet of the left 16 bits of the signed hash value. -/
  hashLeft16Lo : Byte
  /-- Algorithm-specific raw signature material (e.g. RSA, EdDSA, or ECDSA MPIs). -/
  sigMaterial : List Byte
  deriving DecidableEq

/-- RFC 4880 §5.2.4 hashed portion of a version-4 signature packet:
`version (4) || sigType || pubKeyAlg || hashAlg || hashedLen || hashedSubpackets`. -/
def v4HashedRegion (pkt : OpenPGPV4SigPacket) : List Byte :=
  [⟨4, by decide⟩, pkt.sigType, pkt.pubKeyAlg, pkt.hashAlg] ++
    encodeSubpacketArea pkt.hashedSubpackets

/-- RFC 4880 §5.2.4 6-octet trailer hashed after the hashed region:
`0x04 || 0xFF || uint32BE(v4HashedRegion.length)`. -/
def v4Trailer (pkt : OpenPGPV4SigPacket) : List Byte :=
  [⟨4, by decide⟩, ⟨255, by decide⟩] ++ encodeUInt32BE (v4HashedRegion pkt).length

/-- Exact RFC 4880 §5.2.4 digest input for a version-4 signature packet over `payload`.
By construction, `pkt.unhashedSubpackets` does not appear anywhere in `v4SignedInput`
(`main.tex:151`). -/
def v4SignedInput (payload : List Byte) (pkt : OpenPGPV4SigPacket) : List Byte :=
  payload ++ v4HashedRegion pkt ++ v4Trailer pkt

/-- Wire body of a version-4 OpenPGP signature packet. -/
def serializeV4Body (pkt : OpenPGPV4SigPacket) : List Byte :=
  v4HashedRegion pkt ++ encodeSubpacketArea pkt.unhashedSubpackets ++
    [pkt.hashLeft16Hi, pkt.hashLeft16Lo] ++ pkt.sigMaterial

/-- Wire serialization of a version-4 OpenPGP signature packet using the new-format tag `0xC2`
and 5-octet long-length outer header (`0xFF || uint32BE body.length`; `main.tex:154`). -/
def serializeV4Packet (pkt : OpenPGPV4SigPacket) : List Byte :=
  let body := serializeV4Body pkt
  [openPGPSigTagByte, ⟨255, by decide⟩] ++ encodeUInt32BE body.length ++ body

/-- A subpacket satisfies RFC 4880 length limits if `1 + data.length < 2^32`. -/
def OpenPGPSubpacket.WellFormed (sp : OpenPGPSubpacket) : Prop :=
  1 + sp.data.length < 4294967296

/-- A version-4 OpenPGP signature packet satisfies RFC 4880 wire length limits when both
subpacket areas fit in their 2-octet length headers (`< 65536`), every subpacket length fits in
32 bits, and the total body length fits in 32 bits. -/
def OpenPGPV4SigPacket.WellFormed (pkt : OpenPGPV4SigPacket) : Prop :=
  (encodeSubpackets pkt.hashedSubpackets).length < 65536 ∧
    (encodeSubpackets pkt.unhashedSubpackets).length < 65536 ∧
    (∀ sp ∈ pkt.hashedSubpackets, sp.WellFormed) ∧
    (∀ sp ∈ pkt.unhashedSubpackets, sp.WellFormed) ∧
    (serializeV4Body pkt).length < 4294967296

/-- Decidable check for `OpenPGPV4SigPacket.WellFormed`. -/
def OpenPGPV4SigPacket.wellFormedBool (pkt : OpenPGPV4SigPacket) : Bool :=
  decide ((encodeSubpackets pkt.hashedSubpackets).length < 65536) &&
    decide ((encodeSubpackets pkt.unhashedSubpackets).length < 65536) &&
    pkt.hashedSubpackets.all (fun sp => decide (1 + sp.data.length < 4294967296)) &&
    pkt.unhashedSubpackets.all (fun sp => decide (1 + sp.data.length < 4294967296)) &&
    decide ((serializeV4Body pkt).length < 4294967296)

/-- Parse a serialized version-4 OpenPGP signature packet produced with a 5-octet outer length
header. -/
def parseV4Packet (bs : List Byte) : Option OpenPGPV4SigPacket :=
  match bs with
  | tag :: ltag :: b3 :: b2 :: b1 :: b0 :: body =>
    if tag = openPGPSigTagByte ∧ ltag.val = 255 ∧ decodeUInt32BE b3 b2 b1 b0 = body.length then
      match body with
      | ver :: sigType :: pubKeyAlg :: hashAlg :: hLen1 :: hLen0 :: afterHLen =>
        if ver.val = 4 then
          let hLen := decodeUInt16BE hLen1 hLen0
          if hLen ≤ afterHLen.length then
            let hSlice := afterHLen.take hLen
            let afterHashed := afterHLen.drop hLen
            match parseSubpacketsSlice hSlice.length hSlice, afterHashed with
            | some hashed, uLen1 :: uLen0 :: afterULen =>
              let uLen := decodeUInt16BE uLen1 uLen0
              if uLen ≤ afterULen.length then
                let uSlice := afterULen.take uLen
                let afterUnhashed := afterULen.drop uLen
                match parseSubpacketsSlice uSlice.length uSlice, afterUnhashed with
                | some unhashed, hlHi :: hlLo :: sigMat =>
                  some {
                    sigType := sigType
                    pubKeyAlg := pubKeyAlg
                    hashAlg := hashAlg
                    hashedSubpackets := hashed
                    unhashedSubpackets := unhashed
                    hashLeft16Hi := hlHi
                    hashLeft16Lo := hlLo
                    sigMaterial := sigMat
                  }
                | _, _ => none
              else none
            | _, _ => none
          else none
        else none
      | _ => none
    else none
  | _ => none

/-- RFC 4880 §5.2.3.1 subpacket criticality policy: every critical subpacket must be recognized
by `recognizedCritical`, whereas unknown non-critical subpackets are ignored (`main.tex:153`). -/
def openPGPSubpacketsSupported (recognizedCritical : Byte → Bool)
    (sps : List OpenPGPSubpacket) : Bool :=
  sps.all fun sp => !sp.isCritical || recognizedCritical sp.subType

/-- Conforming RFC 4880 version-4 signature packet verifier (`git verify-commit` and server
verifiers; `main.tex:151-154`). -/
def openPGPV4Verify {PK : Type*}
    (algoVerify : PK → List Byte → List Byte → Bool)
    (recognizedCritical : Byte → Bool)
    (pk : PK) (payload : List Byte) (pkt : OpenPGPV4SigPacket) : Bool :=
  pkt.wellFormedBool &&
    openPGPSubpacketsSupported recognizedCritical pkt.hashedSubpackets &&
    openPGPSubpacketsSupported recognizedCritical pkt.unhashedSubpackets &&
    algoVerify pk (v4SignedInput payload pkt) pkt.sigMaterial

/-- Wire-level OpenPGP version-4 verifier: parses raw signature bytes and applies
`openPGPV4Verify`. -/
def openPGPBytesVerify {PK : Type*}
    (algoVerify : PK → List Byte → List Byte → Bool)
    (recognizedCritical : Byte → Bool)
    (pk : PK) (payload : List Byte) (sigBytes : List Byte) : Bool :=
  match parseV4Packet sigBytes with
  | none => false
  | some pkt => openPGPV4Verify algoVerify recognizedCritical pk payload pkt

/-- **Structural malleation (`main.tex:153-154`)**: append a non-critical private/experimental
subpacket of type `100` carrying `data` to the unhashed subpacket region, leaving
`hashedSubpackets` and `sigMaterial` untouched. -/
def appendUnhashedSubpacket (pkt : OpenPGPV4SigPacket) (data : List Byte) :
    OpenPGPV4SigPacket :=
  { pkt with unhashedSubpackets := pkt.unhashedSubpackets ++ [privateExperimentalSubpacket data] }

/-- **Mitigation (§7, `main.tex:316`)**: strip all unhashed subpackets from a version-4 signature
packet before deriving any identity signal or commit digest. -/
def stripUnhashed (pkt : OpenPGPV4SigPacket) : OpenPGPV4SigPacket :=
  { pkt with unhashedSubpackets := [] }

/-! ### Round-trip codec proofs -/

private theorem decodeUInt16BE_encodeUInt16BE {n : ℕ} (hn : n < 65536) :
    decodeUInt16BE ⟨(n / 256) % 256, Nat.mod_lt _ (by decide)⟩
      ⟨n % 256, Nat.mod_lt _ (by decide)⟩ = n := by
  simp only [decodeUInt16BE]
  have hdiv : n / 256 < 256 := by omega
  rw [Nat.mod_eq_of_lt hdiv]
  omega

private theorem decodeUInt32BE_encodeUInt32BE {n : ℕ} (hn : n < 4294967296) :
    decodeUInt32BE
      ⟨(n / 16777216) % 256, Nat.mod_lt _ (by decide)⟩
      ⟨(n / 65536) % 256, Nat.mod_lt _ (by decide)⟩
      ⟨(n / 256) % 256, Nat.mod_lt _ (by decide)⟩
      ⟨n % 256, Nat.mod_lt _ (by decide)⟩ = n := by
  simp only [decodeUInt32BE]
  have h3 : n / 16777216 < 256 := by omega
  rw [Nat.mod_eq_of_lt h3]
  omega

private theorem parseSubpacketLen_encodeSubpacketLen {len : ℕ} (hlen : len < 4294967296)
    (rest : List Byte) :
    parseSubpacketLen (encodeSubpacketLen len ++ rest) = some (len, rest) := by
  unfold encodeSubpacketLen
  split_ifs with h1 h2
  · simp only [List.cons_append, List.nil_append, parseSubpacketLen]
    simp [h1]
  · simp only [List.cons_append, List.nil_append, parseSubpacketLen]
    have hlo : ¬ ((len - 192) / 256 + 192 < 192) := by omega
    have hhi : (len - 192) / 256 + 192 < 224 := by omega
    simp only [hlo, ↓reduceIte, hhi, Option.some.injEq, Prod.mk.injEq, and_true]
    omega
  · simp only [encodeUInt32BE, List.cons_append, List.nil_append, parseSubpacketLen]
    have hlt1 : ¬ (255 < 192) := by decide
    have hlt2 : ¬ (255 < 224) := by decide
    simp only [hlt1, hlt2, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, and_true]
    exact decodeUInt32BE_encodeUInt32BE hlen

private theorem encodeSubpacketLen_length_pos (len : ℕ) :
    0 < (encodeSubpacketLen len).length := by
  unfold encodeSubpacketLen
  split_ifs <;> simp [encodeUInt32BE]

private theorem encodeSubpacket_length_ge_two (sp : OpenPGPSubpacket) :
    2 ≤ (encodeSubpacket sp).length := by
  simp only [encodeSubpacket, List.length_append, List.length_singleton]
  have hpos := encodeSubpacketLen_length_pos (1 + sp.data.length)
  omega

private theorem parseOneSubpacket_encodeSubpacket {sp : OpenPGPSubpacket}
    (hwf : sp.WellFormed) (rest : List Byte) :
    parseOneSubpacket (encodeSubpacket sp ++ rest) = some (sp, rest) := by
  simp only [parseOneSubpacket, encodeSubpacket, List.append_assoc, List.cons_append,
    List.nil_append]
  rw [parseSubpacketLen_encodeSubpacketLen hwf]
  have hle : 1 ≤ 1 + sp.data.length ∧
      1 + sp.data.length ≤ (sp.subType :: (sp.data ++ rest)).length := by
    simp only [List.length_cons, List.length_append]
    omega
  simp only [hle, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
  rw [List.take_left, List.drop_left]

private theorem parseSubpacketsSlice_encodeSubpackets :
    ∀ (sps : List OpenPGPSubpacket) (fuel : ℕ),
      (encodeSubpackets sps).length ≤ fuel →
      (∀ sp ∈ sps, sp.WellFormed) →
      parseSubpacketsSlice fuel (encodeSubpackets sps) = some sps
  | [], _, _, _ => by
    simp only [encodeSubpackets, List.flatMap_nil]
    cases ‹ℕ› <;> rfl
  | sp :: sps, fuel, hfuel, hwf => by
    have hlen_sp : 2 ≤ (encodeSubpacket sp).length := encodeSubpacket_length_ge_two sp
    have hlen_tot : (encodeSubpackets (sp :: sps)).length =
        (encodeSubpacket sp).length + (encodeSubpackets sps).length := by
      simp [encodeSubpackets]
    cases fuel with
    | zero => omega
    | succ fuel' =>
      have hne : encodeSubpackets (sp :: sps) ≠ [] := by
        intro h
        have := congrArg List.length h
        simp only [List.length_nil] at this
        omega
      have hparse : parseSubpacketsSlice (fuel' + 1) (encodeSubpackets (sp :: sps)) =
          match parseOneSubpacket (encodeSubpackets (sp :: sps)) with
          | none => none
          | some (sp', rest) =>
            match parseSubpacketsSlice fuel' rest with
            | none => none
            | some restSps => some (sp' :: restSps) := by
        cases hlist : encodeSubpackets (sp :: sps) with
        | nil => exact absurd hlist hne
        | cons b bs => rfl
      rw [hparse]
      have hflat : encodeSubpackets (sp :: sps) = encodeSubpacket sp ++ encodeSubpackets sps := by
        simp [encodeSubpackets]
      rw [hflat, parseOneSubpacket_encodeSubpacket (hwf sp List.mem_cons_self)]
      dsimp only
      have hfuel' : (encodeSubpackets sps).length ≤ fuel' := by omega
      rw [parseSubpacketsSlice_encodeSubpackets sps fuel' hfuel'
        (fun x hx => hwf x (List.mem_cons_of_mem _ hx))]

/-- **Round-trip parsing of serialized OpenPGP v4 signature packets**: any well-formed
`OpenPGPV4SigPacket` serializes and parses back identically. -/
theorem parseV4Packet_serializeV4Packet {pkt : OpenPGPV4SigPacket} (hwf : pkt.WellFormed) :
    parseV4Packet (serializeV4Packet pkt) = some pkt := by
  rcases hwf with ⟨hhLen, huLen, hhWf, huWf, hbodyLen⟩
  simp only [serializeV4Packet, encodeUInt32BE, List.cons_append, List.nil_append, parseV4Packet]
  rw [decodeUInt32BE_encodeUInt32BE hbodyLen]
  simp only [and_self, ↓reduceIte]
  simp only [serializeV4Body, v4HashedRegion, encodeSubpacketArea, encodeUInt16BE,
    List.append_assoc, List.cons_append, List.nil_append]
  rw [decodeUInt16BE_encodeUInt16BE hhLen]
  have hhLe : (encodeSubpackets pkt.hashedSubpackets).length ≤
      (encodeSubpackets pkt.hashedSubpackets ++
        (⟨(encodeSubpackets pkt.unhashedSubpackets).length / 256 % 256,
          Nat.mod_lt _ (by decide)⟩ ::
         ⟨(encodeSubpackets pkt.unhashedSubpackets).length % 256,
          Nat.mod_lt _ (by decide)⟩ ::
         (encodeSubpackets pkt.unhashedSubpackets ++
          pkt.hashLeft16Hi :: pkt.hashLeft16Lo :: pkt.sigMaterial))).length := by
    simp
  simp only [hhLe, ↓reduceIte, List.take_left, List.drop_left]
  rw [parseSubpacketsSlice_encodeSubpackets pkt.hashedSubpackets _ (le_refl _) hhWf]
  dsimp only
  rw [decodeUInt16BE_encodeUInt16BE huLen]
  have huLe : (encodeSubpackets pkt.unhashedSubpackets).length ≤
      (encodeSubpackets pkt.unhashedSubpackets ++
        pkt.hashLeft16Hi :: pkt.hashLeft16Lo :: pkt.sigMaterial).length := by
    simp
  simp only [huLe, ↓reduceIte, List.take_left, List.drop_left]
  rw [parseSubpacketsSlice_encodeSubpackets pkt.unhashedSubpackets _ (le_refl _) huWf]

/-- `serializeV4Packet` is injective on well-formed OpenPGP v4 signature packets. -/
theorem serializeV4Packet_injective {pkt₁ pkt₂ : OpenPGPV4SigPacket}
    (h₁ : pkt₁.WellFormed) (h₂ : pkt₂.WellFormed)
    (heq : serializeV4Packet pkt₁ = serializeV4Packet pkt₂) :
    pkt₁ = pkt₂ := by
  have h := congrArg parseV4Packet heq
  rw [parseV4Packet_serializeV4Packet h₁, parseV4Packet_serializeV4Packet h₂] at h
  exact Option.some.inj h

/-- Equivalence between `wellFormedBool = true` and `WellFormed`. -/
theorem wellFormedBool_eq_true_iff (pkt : OpenPGPV4SigPacket) :
    pkt.wellFormedBool = true ↔ pkt.WellFormed := by
  simp only [OpenPGPV4SigPacket.wellFormedBool, OpenPGPV4SigPacket.WellFormed,
    OpenPGPSubpacket.WellFormed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  tauto

/-! ### Structural malleation theorems (§3.2, `main.tex:149-155`) -/

/-- **RFC 4880 §5.2.4 digest invariance (`main.tex:151, 154`)**: appending an unhashed subpacket
leaves the signed digest input `v4SignedInput` byte-for-byte identical. -/
@[simp]
theorem v4SignedInput_appendUnhashed (payload : List Byte) (pkt : OpenPGPV4SigPacket)
    (data : List Byte) :
    v4SignedInput payload (appendUnhashedSubpacket pkt data) = v4SignedInput payload pkt := by rfl

/-- Appending an unhashed subpacket strictly increases the serialized packet length
(`main.tex:154`). -/
theorem serializeV4Packet_appendUnhashed_length_gt (pkt : OpenPGPV4SigPacket) (data : List Byte) :
    (serializeV4Packet pkt).length <
      (serializeV4Packet (appendUnhashedSubpacket pkt data)).length := by
  simp only [serializeV4Packet, serializeV4Body, appendUnhashedSubpacket, v4HashedRegion,
    encodeSubpacketArea, encodeSubpackets, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.length_append, List.length_cons, List.length_nil,
    encodeUInt32BE, encodeUInt16BE]
  have hge := encodeSubpacket_length_ge_two (privateExperimentalSubpacket data)
  omega

/-- Appending an unhashed subpacket always yields strictly distinct wire bytes (`main.tex:154`). -/
theorem serializeV4Packet_appendUnhashed_ne (pkt : OpenPGPV4SigPacket) (data : List Byte) :
    serializeV4Packet (appendUnhashedSubpacket pkt data) ≠ serializeV4Packet pkt := by
  intro h
  have hlen := congrArg List.length h
  have hgt := serializeV4Packet_appendUnhashed_length_gt pkt data
  omega

/-- Appending a non-critical type-100 subpacket preserves `openPGPV4Verify` (for both strict local
`git verify-commit` and server verification) whenever the enlarged packet respects RFC 4880 wire
length limits (`main.tex:153-154`). -/
theorem openPGPV4Verify_appendUnhashed {PK : Type*}
    (algoVerify : PK → List Byte → List Byte → Bool)
    (recognizedCritical : Byte → Bool)
    (pk : PK) (payload : List Byte) (pkt : OpenPGPV4SigPacket) (data : List Byte)
    (hwf : pkt.WellFormed)
    (hwf' : (appendUnhashedSubpacket pkt data).WellFormed) :
    openPGPV4Verify algoVerify recognizedCritical pk payload
        (appendUnhashedSubpacket pkt data) =
      openPGPV4Verify algoVerify recognizedCritical pk payload pkt := by
  have hwfB : pkt.wellFormedBool = true := (wellFormedBool_eq_true_iff pkt).mpr hwf
  have hwfB' : (appendUnhashedSubpacket pkt data).wellFormedBool = true :=
    (wellFormedBool_eq_true_iff _).mpr hwf'
  unfold openPGPV4Verify
  rw [hwfB, hwfB', v4SignedInput_appendUnhashed]
  simp only [Bool.true_and, appendUnhashedSubpacket, openPGPSubpacketsSupported,
    List.all_append, List.all_cons, List.all_nil, privateExperimentalSubpacket_isCritical,
    Bool.not_false, Bool.true_or, Bool.and_true]

/-- **Structural Malleation of Git Commits for RSA and EdDSA (`main.tex:149-155`)**: even when
the underlying cryptographic algorithm (e.g. RSA or EdDSA) is algebraically non-malleable,
appending a non-critical type-100 unhashed subpacket yields a second validly signed Git commit
with identical payload (`tree`, `parents`, `author`, `committer`, `message`), valid wire-level
OpenPGP verification (accepted by both local `git verify-commit` and GitHub), distinct Git object
serialization, and distinct commit hash absent a collision of `H`. -/
theorem openPGP_structural_malleation_gitCommit {PK Digest : Type*}
    (H : List Byte → Digest)
    (algoVerify : PK → List Byte → List Byte → Bool)
    (recognizedCritical : Byte → Bool)
    (pk : PK) (p : CommitPayload) (pkt : OpenPGPV4SigPacket) (data : List Byte)
    (hwf : pkt.WellFormed)
    (hwf' : (appendUnhashedSubpacket pkt data).WellFormed)
    (hvalid : openPGPBytesVerify algoVerify recognizedCritical pk
      (serializePayload p) (serializeV4Packet pkt) = true)
    (hnc : NoCollisionAt H
      (serializeGitObject (GitCommit.signed p
        (serializeV4Packet (appendUnhashedSubpacket pkt data))))
      (serializeGitObject (GitCommit.signed p (serializeV4Packet pkt)))) :
    let c := GitCommit.signed p (serializeV4Packet pkt)
    let c' := GitCommit.signed p (serializeV4Packet (appendUnhashedSubpacket pkt data))
    c'.payload = c.payload ∧
      openPGPBytesVerify algoVerify recognizedCritical pk
        (serializePayload c'.payload) (serializeV4Packet (appendUnhashedSubpacket pkt data)) =
          true ∧
      serializeGitObject c' ≠ serializeGitObject c ∧
      commitHash H c' ≠ commitHash H c := by
  have hvalid' : openPGPBytesVerify algoVerify recognizedCritical pk (serializePayload p)
      (serializeV4Packet (appendUnhashedSubpacket pkt data)) = true := by
    simp only [openPGPBytesVerify, parseV4Packet_serializeV4Packet hwf,
      parseV4Packet_serializeV4Packet hwf'] at hvalid ⊢
    rw [openPGPV4Verify_appendUnhashed algoVerify recognizedCritical pk _ pkt data hwf hwf']
    exact hvalid
  have hne := serializeV4Packet_appendUnhashed_ne pkt data
  have hser : serializeGitObject (GitCommit.signed p
        (serializeV4Packet (appendUnhashedSubpacket pkt data))) ≠
      serializeGitObject (GitCommit.signed p (serializeV4Packet pkt)) :=
    fun h => hne (serializeGitObject_signed_inj_sig h)
  exact ⟨by simp only [GitCommit.signed_payload],
    by simpa only [GitCommit.signed_payload] using hvalid',
    hser, commitHash_ne_of_noCollisionAt hnc hser⟩

/-- Distinct type-100 unhashed subpacket payloads yield strictly distinct serialized OpenPGP v4
packets (`main.tex:153, 190`). -/
theorem serializeV4Packet_appendUnhashed_inj_data (pkt : OpenPGPV4SigPacket)
    {d₁ d₂ : List Byte}
    (h₁ : (appendUnhashedSubpacket pkt d₁).WellFormed)
    (h₂ : (appendUnhashedSubpacket pkt d₂).WellFormed)
    (heq : serializeV4Packet (appendUnhashedSubpacket pkt d₁) =
      serializeV4Packet (appendUnhashedSubpacket pkt d₂)) :
    d₁ = d₂ := by
  have hpkt := serializeV4Packet_injective h₁ h₂ heq
  have hu : pkt.unhashedSubpackets ++ [privateExperimentalSubpacket d₁] =
      pkt.unhashedSubpackets ++ [privateExperimentalSubpacket d₂] :=
    congrArg OpenPGPV4SigPacket.unhashedSubpackets hpkt
  have hsing := List.append_cancel_left hu
  have hsp := List.cons.inj hsing |>.1
  exact congrArg OpenPGPSubpacket.data hsp

/-! ### Mitigation: stripping unhashed subpackets (§7, `main.tex:316`) -/

/-- **Unhashed-subpacket stripping neutralizes structural malleation (`main.tex:316`)**: any
structurally malleated packet normalizes to the exact same canonical packet as the original. -/
@[simp]
theorem stripUnhashed_appendUnhashed (pkt : OpenPGPV4SigPacket) (data : List Byte) :
    stripUnhashed (appendUnhashedSubpacket pkt data) = stripUnhashed pkt := by rfl

/-- Stripping unhashed subpackets preserves `v4SignedInput` and signature verification. -/
theorem openPGPV4Verify_stripUnhashed {PK : Type*}
    (algoVerify : PK → List Byte → List Byte → Bool)
    (recognizedCritical : Byte → Bool)
    (pk : PK) (payload : List Byte) (pkt : OpenPGPV4SigPacket)
    (hvalid : openPGPV4Verify algoVerify recognizedCritical pk payload pkt = true) :
    openPGPV4Verify algoVerify recognizedCritical pk payload (stripUnhashed pkt) = true := by
  simp only [openPGPV4Verify, Bool.and_eq_true] at hvalid ⊢
  rcases hvalid with ⟨⟨⟨hwfB, hhashSup⟩, _⟩, halgo⟩
  have hwf := (wellFormedBool_eq_true_iff pkt).mp hwfB
  rcases hwf with ⟨hhLen, _, hhWf, _, hbodyLen⟩
  have hwfStrip : (stripUnhashed pkt).WellFormed := by
    refine ⟨hhLen, by simp [stripUnhashed, encodeSubpackets], hhWf, ?_, ?_⟩
    · intro sp hsp
      simp only [stripUnhashed, List.not_mem_nil] at hsp
    · have hle : (serializeV4Body (stripUnhashed pkt)).length ≤ (serializeV4Body pkt).length := by
        simp [serializeV4Body, stripUnhashed, v4HashedRegion, encodeSubpacketArea,
          encodeSubpackets, encodeUInt16BE]
      omega
  refine ⟨⟨⟨(wellFormedBool_eq_true_iff _).mpr hwfStrip, hhashSup⟩, ?_⟩, halgo⟩
  simp [stripUnhashed, openPGPSubpacketsSupported]

/-! ### Concrete Non-Degenerate RSA & EdDSA Witnesses -/

/-- Concrete well-formed OpenPGP v4 EdDSA (`pubKeyAlg = 22`) signature packet carrying an
existing hashed creation-time subpacket (`type = 2`, 4-byte timestamp) and 64-byte Ed25519
signature material. -/
def witnessEdDSAPacket : OpenPGPV4SigPacket where
  sigType := ⟨0, by decide⟩
  pubKeyAlg := openPGPAlgEdDSA
  hashAlg := ⟨8, by decide⟩
  hashedSubpackets := [{ subType := ⟨2, by decide⟩, data := encodeUInt32BE 1767225600 }]
  unhashedSubpackets := []
  hashLeft16Hi := ⟨0xAB, by decide⟩
  hashLeft16Lo := ⟨0xCD, by decide⟩
  sigMaterial := List.replicate 64 ⟨0x5A, by decide⟩

/-- Concrete well-formed OpenPGP v4 RSA (`pubKeyAlg = 1`) signature packet carrying a hashed
creation-time subpacket and 256-byte RSA-2048 signature material. -/
def witnessRSAPacket : OpenPGPV4SigPacket where
  sigType := ⟨0, by decide⟩
  pubKeyAlg := openPGPAlgRSA
  hashAlg := ⟨8, by decide⟩
  hashedSubpackets := [{ subType := ⟨2, by decide⟩, data := encodeUInt32BE 1767225600 }]
  unhashedSubpackets := []
  hashLeft16Hi := ⟨0x12, by decide⟩
  hashLeft16Lo := ⟨0x34, by decide⟩
  sigMaterial := List.replicate 256 ⟨0xA5, by decide⟩

private theorem witnessPacket_malleable_aux (pkt : OpenPGPV4SigPacket)
    (hhash : pkt.hashedSubpackets =
      [{ subType := ⟨2, by decide⟩, data := encodeUInt32BE 1767225600 }])
    (hunhash : pkt.unhashedSubpackets = [])
    (hsigLen : pkt.sigMaterial.length ≤ 1024)
    (payload : List Byte) :
    let pktM := appendUnhashedSubpacket pkt [⟨1, by decide⟩]
    let verifyFn : Unit → List Byte → List Byte → Bool := fun _ msg sig =>
      decide (msg = v4SignedInput payload pkt ∧ sig = pkt.sigMaterial)
    openPGPBytesVerify verifyFn (fun _ => false) () payload (serializeV4Packet pkt) = true ∧
      openPGPBytesVerify verifyFn (fun _ => false) () payload (serializeV4Packet pktM) = true ∧
      serializeV4Packet pktM ≠ serializeV4Packet pkt := by
  intro pktM verifyFn
  have htsWf : ({ subType := ⟨2, by decide⟩, data := encodeUInt32BE 1767225600 } :
      OpenPGPSubpacket).WellFormed := by
    simp [OpenPGPSubpacket.WellFormed, encodeUInt32BE]
  have hexpWf : (privateExperimentalSubpacket [⟨1, by decide⟩]).WellFormed := by
    simp [OpenPGPSubpacket.WellFormed, privateExperimentalSubpacket]
  have hhhLen : (encodeSubpackets pkt.hashedSubpackets).length = 6 := by
    rw [hhash]; decide
  have hwf : pkt.WellFormed := by
    refine ⟨by omega, by simp [hunhash, encodeSubpackets], ?_, ?_, ?_⟩
    · intro sp hsp
      rw [hhash, List.mem_singleton] at hsp
      subst hsp; exact htsWf
    · intro sp hsp
      rw [hunhash] at hsp; cases hsp
    · have huLen0 : (encodeSubpackets pkt.unhashedSubpackets).length = 0 := by
        simp [hunhash, encodeSubpackets]
      simp only [serializeV4Body, v4HashedRegion, encodeSubpacketArea, encodeUInt16BE,
        List.length_append, List.length_cons, List.length_nil, hhhLen, huLen0]
      omega
  have hwf' : pktM.WellFormed := by
    have huLen' : (encodeSubpackets pktM.unhashedSubpackets).length = 3 := by
      simp [pktM, appendUnhashedSubpacket, hunhash, encodeSubpackets, encodeSubpacket,
        encodeSubpacketLen, privateExperimentalSubpacket]
    refine ⟨by simpa [pktM, appendUnhashedSubpacket] using (by omega :
        (encodeSubpackets pkt.hashedSubpackets).length < 65536),
      by omega, ?_, ?_, ?_⟩
    · intro sp hsp
      simp only [pktM, appendUnhashedSubpacket, hhash, List.mem_singleton] at hsp
      subst hsp; exact htsWf
    · intro sp hsp
      simp only [pktM, appendUnhashedSubpacket, hunhash, List.nil_append,
        List.mem_singleton] at hsp
      subst hsp; exact hexpWf
    · have hhhLen' : (encodeSubpackets pktM.hashedSubpackets).length = 6 := hhhLen
      simp only [serializeV4Body, v4HashedRegion, encodeSubpacketArea, encodeUInt16BE,
        List.length_append, List.length_cons, List.length_nil, hhhLen', huLen']
      have hsigEq : pktM.sigMaterial.length = pkt.sigMaterial.length := rfl
      omega
  have hv : openPGPBytesVerify verifyFn (fun _ => false) () payload
      (serializeV4Packet pkt) = true := by
    rw [openPGPBytesVerify, parseV4Packet_serializeV4Packet hwf]
    dsimp only
    rw [openPGPV4Verify, (wellFormedBool_eq_true_iff _).mpr hwf]
    have hsup1 : openPGPSubpacketsSupported (fun _ => false) pkt.hashedSubpackets = true := by
      rw [hhash]; decide
    have hsup2 : openPGPSubpacketsSupported (fun _ => false) pkt.unhashedSubpackets = true := by
      rw [hunhash]; decide
    have halgo : verifyFn () (v4SignedInput payload pkt) pkt.sigMaterial = true := by
      simp [verifyFn]
    simp [hsup1, hsup2, halgo]
  have hv' : openPGPBytesVerify verifyFn (fun _ => false) () payload
      (serializeV4Packet pktM) = true := by
    rw [openPGPBytesVerify, parseV4Packet_serializeV4Packet hwf']
    dsimp only
    rw [openPGPV4Verify_appendUnhashed _ _ _ _ _ _ hwf hwf']
    simpa [openPGPBytesVerify, parseV4Packet_serializeV4Packet hwf] using hv
  exact ⟨hv, hv', serializeV4Packet_appendUnhashed_ne _ _⟩

/-- **Concrete RSA OpenPGP Structural Malleation Lemma (for any commit payload)**: given any
payload bytes `payload`, there is a strictly unique RSA-tagged OpenPGP verifier accepting both
`witnessRSAPacket` and its type-100 malleated twin while their wire serializations differ. -/
theorem witnessRSAPacket_malleable_for_payload (payload : List Byte) :
    let rsaM := appendUnhashedSubpacket witnessRSAPacket [⟨1, by decide⟩]
    let rsaV : Unit → List Byte → List Byte → Bool := fun _ msg sig =>
      decide (msg = v4SignedInput payload witnessRSAPacket ∧
        sig = witnessRSAPacket.sigMaterial)
    witnessRSAPacket.pubKeyAlg = openPGPAlgRSA ∧
      openPGPBytesVerify rsaV (fun _ => false) () payload
        (serializeV4Packet witnessRSAPacket) = true ∧
      openPGPBytesVerify rsaV (fun _ => false) () payload (serializeV4Packet rsaM) = true ∧
      serializeV4Packet rsaM ≠ serializeV4Packet witnessRSAPacket := by
  have h := witnessPacket_malleable_aux witnessRSAPacket rfl rfl
    (by simp only [witnessRSAPacket, List.length_replicate]; decide) payload
  exact ⟨by rfl, h.1, h.2.1, h.2.2⟩

/-- **Concrete EdDSA OpenPGP Structural Malleation Lemma (for any commit payload)**: given any
payload bytes `payload`, there is a strictly unique EdDSA-tagged OpenPGP verifier accepting both
`witnessEdDSAPacket` and its type-100 malleated twin while their wire serializations differ. -/
theorem witnessEdDSAPacket_malleable_for_payload (payload : List Byte) :
    let edM := appendUnhashedSubpacket witnessEdDSAPacket [⟨1, by decide⟩]
    let edV : Unit → List Byte → List Byte → Bool := fun _ msg sig =>
      decide (msg = v4SignedInput payload witnessEdDSAPacket ∧
        sig = witnessEdDSAPacket.sigMaterial)
    witnessEdDSAPacket.pubKeyAlg = openPGPAlgEdDSA ∧
      openPGPBytesVerify edV (fun _ => false) () payload
        (serializeV4Packet witnessEdDSAPacket) = true ∧
      openPGPBytesVerify edV (fun _ => false) () payload (serializeV4Packet edM) = true ∧
      serializeV4Packet edM ≠ serializeV4Packet witnessEdDSAPacket := by
  have h := witnessPacket_malleable_aux witnessEdDSAPacket rfl rfl
    (by simp only [witnessEdDSAPacket, List.length_replicate]; decide) payload
  exact ⟨by rfl, h.1, h.2.1, h.2.2⟩

/-- **Concrete OpenPGP Structural Malleation Witness (RSA and EdDSA)**: for a strictly unique
deterministic verifier (accepting only the exact signed digest and signature material), appending
a type-100 unhashed subpacket to `witnessEdDSAPacket` or `witnessRSAPacket` preserves verification
while strictly changing the serialized packet bytes. -/
theorem openPGP_concrete_witness :
    let payload := asciiBytes "tree abc\nauthor Alice\ncommitter Alice\n\ninit\n"
    let edVerify : Unit → List Byte → List Byte → Bool := fun _ msg sig =>
      decide (msg = v4SignedInput payload witnessEdDSAPacket ∧
        sig = witnessEdDSAPacket.sigMaterial)
    let rsaVerify : Unit → List Byte → List Byte → Bool := fun _ msg sig =>
      decide (msg = v4SignedInput payload witnessRSAPacket ∧
        sig = witnessRSAPacket.sigMaterial)
    let edMalleated := appendUnhashedSubpacket witnessEdDSAPacket [⟨1, by decide⟩]
    let rsaMalleated := appendUnhashedSubpacket witnessRSAPacket [⟨1, by decide⟩]
    openPGPBytesVerify edVerify (fun _ => false) () payload
        (serializeV4Packet witnessEdDSAPacket) = true ∧
      openPGPBytesVerify edVerify (fun _ => false) () payload
        (serializeV4Packet edMalleated) = true ∧
      serializeV4Packet edMalleated ≠ serializeV4Packet witnessEdDSAPacket ∧
      openPGPBytesVerify rsaVerify (fun _ => false) () payload
        (serializeV4Packet witnessRSAPacket) = true ∧
      openPGPBytesVerify rsaVerify (fun _ => false) () payload
        (serializeV4Packet rsaMalleated) = true ∧
      serializeV4Packet rsaMalleated ≠ serializeV4Packet witnessRSAPacket := by
  intro payload
  have hed := witnessEdDSAPacket_malleable_for_payload payload
  have hrsa := witnessRSAPacket_malleable_for_payload payload
  exact ⟨hed.2.1, hed.2.2.1, hed.2.2.2, hrsa.2.1, hrsa.2.2.1, hrsa.2.2.2⟩

end Papers.arxiv_2607_02820
