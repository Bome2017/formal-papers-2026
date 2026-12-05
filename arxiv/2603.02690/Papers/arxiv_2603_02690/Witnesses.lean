/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian Sheng Wang, "VA-DAR: A PQC-Ready,
   Vendor-Agnostic Deterministic Artifact Resolution for Serverless, Enumeration-Resistant
   Wallet Recovery", arXiv:2603.02690, https://arxiv.org/abs/2603.02690. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_02690.Protocol
public import Papers.arxiv_2603_02690.EnumerationResistance
public import Papers.arxiv_2603_02690.MappingIntegrity
public import Papers.arxiv_2603_02690.MappingIntegrityDerivedSecurity
public import Papers.arxiv_2603_02690.OptionAMappingIntegritySecurity
public import Papers.arxiv_2603_02690.RollbackSafetySecurity

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Probability.MinEntropy
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.PPT

/-!
# Concrete Non-Degenerate Witnesses for VA-DAR (`arXiv:2603.02690`)

This module constructs concrete, non-degenerate inhabitants of every structure defined in the
VA-DAR formalization (`AEADScheme`, `VADARPrimitives`, `ExplicitCoinWordSignature`) and
instantiates the main protocol and finite-security theorems on non-trivial multi-entry /
multi-query inputs (`n = 8`, `Q = 2`, distinct identities/passphrases/artifacts) to witness
joint hypothesis satisfiability and non-vacuity under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2603_02690.concreteAEAD`: concrete keyed-XOR tagged AEAD scheme with full
  key/nonce/AAD/ciphertext integrity verification.
* `Papers.arxiv_2603_02690.concretePrimitives`: concrete `VADARPrimitives` with RFC 9106
  `Argon2Params` (`65536 KiB`, `3` iterations, `4` lanes).
* `Papers.arxiv_2603_02690.concreteExplicitSig`: concrete `ExplicitCoinWordSignature` with
  distinct domain-tagged public/secret keys (`pk = true :: r`, `sk = false :: r`).

## Main results

* `Papers.arxiv_2603_02690.witness_concreteAEAD_rejects_tampering`
* `Papers.arxiv_2603_02690.witness_protocol_flows_and_atomic_binding`
* `Papers.arxiv_2603_02690.witness_concreteExplicitSig_nontrivial`
* `Papers.arxiv_2603_02690.witness_theorem_enumeration_resistance`
* `Papers.arxiv_2603_02690.witness_theorem_mapping_integrity_random_key`
* `Papers.arxiv_2603_02690.witness_theorem_mapping_integrity_passphrase_derived`
* `Papers.arxiv_2603_02690.witness_remark_option_a_mapping_integrity`
* `Papers.arxiv_2603_02690.witness_theorem_rollback_safety`
-/

public section

namespace Papers.arxiv_2603_02690

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Concrete Non-Degenerate `AEADScheme` and `VADARPrimitives` -/

/-- Keyed repeating-mask XOR stream over bit strings. -/
@[expose] def xorMask (key pt : List Bool) : List Bool :=
  pt.zipWith (fun b i => b != key.getD (i % key.length) false) (List.range pt.length)

private lemma xorMask_involutive (key pt : List Bool) : xorMask key (xorMask key pt) = pt := by
  refine List.ext_getElem ?_ fun i hi₁ hi₂ => ?_
  · simp [xorMask]
  · simp only [xorMask, List.getElem_zipWith, List.getElem_range]
    cases pt[i] <;> cases key.getD (i % key.length) false <;> rfl

/-- Canonical injective payload encoding for `concreteAEAD`. -/
@[expose] def encAeadPayload :
    (List Bool × List Bool × List Bool × List Bool) ↪ List Bool :=
  encPair encBits (encPair encBits (encPair encBits encBits))

/-- Total polynomial-time decoder inverting `encAeadPayload`. -/
@[expose] def decAeadPayload : Decoder encAeadPayload :=
  Decoder.pair Decoder.bits (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits Decoder.bits))

/-- Concrete non-degenerate `AEADScheme` combining a keyed XOR mask with exact integrity checks
over `(key, nonce, aad, ciphertext)`. -/
@[expose] def concreteAEAD : AEADScheme where
  enc key nonce pt aad := encAeadPayload (key, nonce, aad, xorMask key pt)
  dec key nonce ct aad :=
    let (k, nc, ad, body) := decAeadPayload.decode ct
    if (k == key) && (nc == nonce) && (ad == aad) &&
        (encAeadPayload (k, nc, ad, body) == ct) then
      some (xorMask key body)
    else
      none
  dec_enc key nonce pt aad := by
    simp [decAeadPayload.decode_enc, xorMask_involutive]

/-- Negative tampering witness: `concreteAEAD` recovers plaintext honestly and rejects decryption
under a wrong key, wrong nonce, wrong AAD, or modified ciphertext. -/
theorem witness_concreteAEAD_rejects_tampering :
    let key := [true, false, true, true, false, true, false, false]
    let wrongKey := [false, false, true, true, false, true, false, false]
    let nonce := [true, true, false, true]
    let wrongNonce := [false, true, false, true]
    let aad := [true, false, false, true, true]
    let wrongAad := [true, false, false, true, false]
    let pt := [true, false, true, false, true, true, false, true]
    let ct := concreteAEAD.enc key nonce pt aad
    concreteAEAD.dec key nonce ct aad = some pt ∧
      concreteAEAD.dec wrongKey nonce ct aad = none ∧
      concreteAEAD.dec key wrongNonce ct aad = none ∧
      concreteAEAD.dec key nonce ct wrongAad = none ∧
      concreteAEAD.dec key nonce (false :: ct) aad = none := by
  dsimp only
  refine ⟨concreteAEAD.dec_enc _ _ _ _, ?_, ?_, ?_, ?_⟩
  · simp [concreteAEAD, decAeadPayload.decode_enc]
  · simp [concreteAEAD, decAeadPayload.decode_enc]
  · simp [concreteAEAD, decAeadPayload.decode_enc]
  · dsimp only [concreteAEAD]
    split_ifs with h
    · exfalso
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      rw [h1, h2, h3] at h4
      have hhead := congrArg List.head? h4
      simp [encAeadPayload, encPair_apply, frame] at hhead
    · rfl

/-- Concrete RFC 9106 Argon2id parameter profile (`64 MiB`, `3` iterations, `4` lanes). -/
@[expose] def rfc9106Argon2Params : Argon2Params :=
  { memory := 65536, time := 3, parallelism := 4 }

/-- Concrete non-degenerate `VADARPrimitives` with domain-tagged injective bitstring derivations
(every `DiscoveryID` starts with `true` and is injective in `passphrase`). -/
@[expose] def concretePrimitives : VADARPrimitives where
  norm := id
  hash msg := true :: msg
  argon2id pw salt params :=
    encPair encBits (encPair encBits encArgon2Params) (pw, salt, params)
  hkdf key info := encPair encBits encBits (key, info)
  hmac key msg := true :: encPair encBits encBits (key, msg)
  aead := concreteAEAD
  ctxDid := [true, false, false, true]
  paramsLookup := rfc9106Argon2Params

/-- Concrete equality-checked registry authenticator (`auth = encPair(pk, msg)`). -/
@[expose] def concreteVerify (pk msg auth : List Bool) : Bool :=
  !pk.isEmpty && (auth == encPair encBits encBits (pk, msg))

private lemma concretePrimitives_discoveryId_head (ident pw : List Bool) :
    (concretePrimitives.discoveryId ident pw).head? = some true := rfl

private lemma concretePrimitives_discoveryId_inj_pw (ident pw₁ pw₂ : List Bool)
    (h : concretePrimitives.discoveryId ident pw₁ = concretePrimitives.discoveryId ident pw₂) :
    pw₁ = pw₂ := by
  refine VADARPrimitives.discoveryId_injective_passphrase concretePrimitives ident ?_ ?_ ?_ h
  · intro k₁ k₂ hk
    have h1 := (List.cons.inj hk).2
    exact congrArg Prod.fst ((encPair encBits encBits).injective h1)
  · intro ikm₁ ikm₂ hikm
    exact congrArg Prod.fst ((encPair encBits encBits).injective hikm)
  · intro p₁ p₂ hp
    exact congrArg Prod.fst ((encPair encBits (encPair encBits encArgon2Params)).injective hp)

private lemma protocol_flows_witness_aux (P : VADARPrimitives)
    (hhead : ∀ ident pw, (P.discoveryId ident pw).head? = some true)
    (hinj : ∀ ident pw₁ pw₂, P.discoveryId ident pw₁ = P.discoveryId ident pw₂ → pw₁ = pw₂) :
    let ident := [true, false, true, true, false, false, true, false]
    let pw1 := [true, true, false, true, false, true, true, false]
    let pw2 := [false, true, true, false, true, false, false, true]
    let rev1 := [true, false, false, true, true, false, true, true]
    let rev2 := [false, false, true, true, false, true, false, true]
    let pk1 := [true, true, true, false, true]
    let pk2 := [true, false, false, false, true]
    let pkAttacker := [false, true, false, true, true]
    let peerDid := [false, false, false, true, true, true]
    let peerRec : RegistryRecord :=
      { cid := [false, true], ver := 3, commit := [true, false], pkOwner := [true, false],
        auth := [true, true] }
    let initReg : RegistryState := [(peerDid, peerRec)]
    let initStore : DecentralizedStorage := fun _ => none
    let cid1 := [true, false, true, false, true]
    let cid2 := [false, true, false, true, false]
    let cid3 := [true, true, true, false, false]
    let sa2_1 := P.sealBackupArtifact pw1 rev1 1 [true, false]
      rfc9106Argon2Params [true] [true, true] [false, true]
    let did1 := P.discoveryId ident pw1
    let auth1 := encPair encBits encBits (pk1,
      authMessage did1 cid1 1 (P.artifactCommit sa2_1))
    let out1 := registerFlow1 P concreteVerify initStore initReg ident pw1 rev1 1
      [true, false] rfc9106Argon2Params [true] [true, true] [false, true] cid1 pk1 auth1
    let attCreate := RegistryOp.create did1 [false, false] [true] pkAttacker
      (encPair encBits encBits (pkAttacker, authMessage did1 [false, false] 1 [true]))
    let sa2_2 := P.sealBackupArtifact pw1 rev2 2 [false, true]
      rfc9106Argon2Params [true] [false, false] [true, true]
    let auth2 := encPair encBits encBits (pk1,
      authMessage did1 cid2 2 (P.artifactCommit sa2_2))
    let out2 := updateFlow3SamePassphrase P concreteVerify out1.storage
      out1.registry ident pw1 rev2 2 [false, true] rfc9106Argon2Params [true] [false, false]
      [true, true] cid2 2 auth2
    let sa2_3 := P.sealBackupArtifact pw2 rev2 3 [true, true]
      rfc9106Argon2Params [true] [true, false] [false, false]
    let did2 := P.discoveryId ident pw2
    let auth3 := encPair encBits encBits (pk2,
      authMessage did2 cid3 1 (P.artifactCommit sa2_3))
    let authTomb := encPair encBits encBits (pk1, deleteMessage did1 3 (some did2))
    let out3 := updateFlow3RotatePassphrase P concreteVerify out2.storage
      out2.registry ident pw1 pw2 rev2 3 [true, true] rfc9106Argon2Params [true] [true, false]
      [false, false] cid3 pk2 auth3 3 (some did2) authTomb
    out1.accepted = true ∧
      recoverFlow2 P out1.storage out1.registry ident pw1 = some rev1 ∧
      recoverFlow2 P out1.storage out1.registry ident pw2 = none ∧
      (applyRegistryOp concreteVerify out1.registry attCreate).1 = false ∧
      out2.accepted = true ∧
      recoverFlow2 P out2.storage out2.registry ident pw1 = some rev2 ∧
      out3.accepted = true ∧
      recoverFlow2 P out3.storage out3.registry ident pw2 = some rev2 ∧
      recoverFlow2 P out3.storage out3.registry ident pw1 = none := by
  intro ident pw1 pw2 rev1 rev2 pk1 pk2 pkAttacker peerDid peerRec initReg initStore
    cid1 cid2 cid3 sa2_1 did1 auth1 out1 attCreate sa2_2 auth2 out2 sa2_3 did2 auth3 authTomb out3
  have hnePeer1 : did1 ≠ peerDid := by
    intro h
    have hh := congrArg List.head? h
    rw [hhead] at hh
    simp [peerDid] at hh
  have hnePeer2 : did2 ≠ peerDid := by
    intro h
    have hh := congrArg List.head? h
    rw [hhead] at hh
    simp [peerDid] at hh
  have hneDid : did1 ≠ did2 := by
    intro h
    have hpw := hinj ident pw1 pw2 h
    simp [pw1, pw2] at hpw
  have hfresh1 : registryLookup initReg did1 = none := by
    rw [show initReg = [(peerDid, peerRec)] from rfl, registryLookup_cons,
      beq_false_of_ne hnePeer1]
    rfl
  have hfresh2 : registryLookup initReg did2 = none := by
    rw [show initReg = [(peerDid, peerRec)] from rfl, registryLookup_cons,
      beq_false_of_ne hnePeer2]
    rfl
  have hauth1 : concreteVerify pk1
      (authMessage did1 cid1 1 (P.artifactCommit sa2_1)) auth1 = true := by
    simp [concreteVerify, pk1, auth1]
  have h1 := corollary_recoverability P concreteVerify initStore initReg
    ident pw1 rev1 1 [true, false] rfc9106Argon2Params [true] [true, true] [false, true]
    cid1 pk1 auth1 hfresh1 hauth1
  have hbind := first_registration_atomic_binding concreteVerify initReg did1 cid1
    (P.artifactCommit sa2_1) pk1 auth1 hfresh1
  obtain ⟨rec1, hrec1, hpk1, hver1, hreject⟩ := hbind.2.2.2 hauth1
  have hout1Reg : out1.registry =
      (applyRegistryOp concreteVerify initReg
        (.create did1 cid1 (P.artifactCommit sa2_1) pk1 auth1)).2 := rfl
  have hrec1' : registryLookup out1.registry did1 = some rec1 := by rwa [hout1Reg]
  have hrec1Exact : rec1 = RegistryRecord.mk cid1 1 (P.artifactCommit sa2_1)
      pk1 auth1 false none := by
    have hcreate : applyRegistryOp concreteVerify initReg
        (.create did1 cid1 (P.artifactCommit sa2_1) pk1 auth1) =
        (true, registrySet initReg did1
          (RegistryRecord.mk cid1 1 (P.artifactCommit sa2_1)
            pk1 auth1 false none)) := by
      simp [applyRegistryOp_create, hfresh1, hauth1]
    rw [hout1Reg, hcreate, registryLookup_registrySet_self] at hrec1'
    exact Option.some.inj hrec1'.symm
  have htomb1 : rec1.tombstoned = false := by rw [hrec1Exact]
  have hwrong : recoverFlow2 P out1.storage out1.registry ident pw2 = none := by
    have hlook2 : registryLookup out1.registry did2 = none := by
      rw [hout1Reg,
        registryLookup_applyRegistryOp_of_ne concreteVerify initReg
          (.create did1 cid1 (P.artifactCommit sa2_1) pk1 auth1) hneDid,
        hfresh2]
    exact recoverFlow2_eq_none_of_lookup_none P out1.storage out1.registry ident pw2 hlook2
  have hatt : (applyRegistryOp concreteVerify out1.registry attCreate).1 = false := by
    rw [hout1Reg, hreject]
  have hauth2 : concreteVerify rec1.pkOwner
      (authMessage did1 cid2 2 (P.artifactCommit sa2_2)) auth2 = true := by
    rw [hpk1]; simp [concreteVerify, pk1, auth2]
  have h2 := recoverability_after_same_passphrase_update P concreteVerify
    out1.storage out1.registry ident pw1 rev2 2 [false, true] rfc9106Argon2Params [true]
    [false, false] [true, true] cid2 2 auth2 hrec1' htomb1 (by omega) hauth2
  have hout2Reg : out2.registry =
      (applyRegistryOp concreteVerify out1.registry
        (.update did1 cid2 2 (P.artifactCommit sa2_2) auth2)).2 := rfl
  have hrec2 : registryLookup out2.registry did1 =
      some (RegistryRecord.mk cid2 2 (P.artifactCommit sa2_2)
        pk1 auth2 false none) := by
    rw [hout2Reg, applyRegistryOp_update, hrec1']
    simp [htomb1, hver1, hpk1, concreteVerify, pk1, auth2, registryLookup_registrySet_self]
  have hfresh2Out2 : registryLookup out2.registry did2 = none := by
    rw [hout2Reg,
      registryLookup_applyRegistryOp_of_ne concreteVerify out1.registry
        (.update did1 cid2 2 (P.artifactCommit sa2_2) auth2) hneDid,
      hout1Reg,
      registryLookup_applyRegistryOp_of_ne concreteVerify initReg
        (.create did1 cid1 (P.artifactCommit sa2_1) pk1 auth1) hneDid,
      hfresh2]
  have hauth3 : concreteVerify pk2
      (authMessage did2 cid3 1 (P.artifactCommit sa2_3)) auth3 = true := by
    simp [concreteVerify, pk2, auth3]
  have hauthTomb : concreteVerify
      (RegistryRecord.mk cid2 2 (P.artifactCommit sa2_2) pk1 auth2 false none).pkOwner
      (deleteMessage did1 3 (some did2)) authTomb = true := by
    simp [concreteVerify, pk1, authTomb]
  have h3 := recoverability_after_rotated_passphrase_update P concreteVerify
    out2.storage out2.registry ident pw1 pw2 rev2 3 [true, true] rfc9106Argon2Params [true]
    [true, false] [false, false] cid3 pk2 auth3 3 (some did2) authTomb hneDid hfresh2Out2 hrec2
    (by dsimp only; omega) hauth3 hauthTomb
  exact ⟨h1.1, h1.2, hwrong, hatt, h2.1, h2.2, h3.1, h3.2.1, h3.2.2⟩

/-- Joint non-degenerate protocol witness on a multi-entry registry (pre-populated with an unrelated
peer record), exercising:
1. Flow 1 registration + Flow 2 recovery (`corollary_recoverability`),
2. Wrong-passphrase recovery rejection,
3. First-registration atomic binding (`first_registration_atomic_binding`),
4. Flow 3 Case 1 same-passphrase update (`recoverability_after_same_passphrase_update`, v1 → v2),
5. Flow 3 Case 2 passphrase rotation + old-DID tombstoning
   (`recoverability_after_rotated_passphrase_update`). -/
theorem witness_protocol_flows_and_atomic_binding :
    let ident := [true, false, true, true, false, false, true, false]
    let pw1 := [true, true, false, true, false, true, true, false]
    let pw2 := [false, true, true, false, true, false, false, true]
    let rev1 := [true, false, false, true, true, false, true, true]
    let rev2 := [false, false, true, true, false, true, false, true]
    let pk1 := [true, true, true, false, true]
    let pk2 := [true, false, false, false, true]
    let pkAttacker := [false, true, false, true, true]
    let peerDid := [false, false, false, true, true, true]
    let peerRec : RegistryRecord :=
      { cid := [false, true], ver := 3, commit := [true, false], pkOwner := [true, false],
        auth := [true, true] }
    let initReg : RegistryState := [(peerDid, peerRec)]
    let initStore : DecentralizedStorage := fun _ => none
    let cid1 := [true, false, true, false, true]
    let cid2 := [false, true, false, true, false]
    let cid3 := [true, true, true, false, false]
    let sa2_1 := concretePrimitives.sealBackupArtifact pw1 rev1 1 [true, false]
      rfc9106Argon2Params [true] [true, true] [false, true]
    let did1 := concretePrimitives.discoveryId ident pw1
    let auth1 := encPair encBits encBits (pk1,
      authMessage did1 cid1 1 (concretePrimitives.artifactCommit sa2_1))
    let out1 := registerFlow1 concretePrimitives concreteVerify initStore initReg ident pw1 rev1 1
      [true, false] rfc9106Argon2Params [true] [true, true] [false, true] cid1 pk1 auth1
    let attCreate := RegistryOp.create did1 [false, false] [true] pkAttacker
      (encPair encBits encBits (pkAttacker, authMessage did1 [false, false] 1 [true]))
    let sa2_2 := concretePrimitives.sealBackupArtifact pw1 rev2 2 [false, true]
      rfc9106Argon2Params [true] [false, false] [true, true]
    let auth2 := encPair encBits encBits (pk1,
      authMessage did1 cid2 2 (concretePrimitives.artifactCommit sa2_2))
    let out2 := updateFlow3SamePassphrase concretePrimitives concreteVerify out1.storage
      out1.registry ident pw1 rev2 2 [false, true] rfc9106Argon2Params [true] [false, false]
      [true, true] cid2 2 auth2
    let sa2_3 := concretePrimitives.sealBackupArtifact pw2 rev2 3 [true, true]
      rfc9106Argon2Params [true] [true, false] [false, false]
    let did2 := concretePrimitives.discoveryId ident pw2
    let auth3 := encPair encBits encBits (pk2,
      authMessage did2 cid3 1 (concretePrimitives.artifactCommit sa2_3))
    let authTomb := encPair encBits encBits (pk1, deleteMessage did1 3 (some did2))
    let out3 := updateFlow3RotatePassphrase concretePrimitives concreteVerify out2.storage
      out2.registry ident pw1 pw2 rev2 3 [true, true] rfc9106Argon2Params [true] [true, false]
      [false, false] cid3 pk2 auth3 3 (some did2) authTomb
    out1.accepted = true ∧
      recoverFlow2 concretePrimitives out1.storage out1.registry ident pw1 = some rev1 ∧
      recoverFlow2 concretePrimitives out1.storage out1.registry ident pw2 = none ∧
      (applyRegistryOp concreteVerify out1.registry attCreate).1 = false ∧
      out2.accepted = true ∧
      recoverFlow2 concretePrimitives out2.storage out2.registry ident pw1 = some rev2 ∧
      out3.accepted = true ∧
      recoverFlow2 concretePrimitives out3.storage out3.registry ident pw2 = some rev2 ∧
      recoverFlow2 concretePrimitives out3.storage out3.registry ident pw1 = none :=
  protocol_flows_witness_aux concretePrimitives concretePrimitives_discoveryId_head
    concretePrimitives_discoveryId_inj_pw

/-! ### Concrete Non-Degenerate `ExplicitCoinWordSignature` -/

private lemma concreteExplicitSig_detKeyGen_polyTime :
    ComputableInPolyTime (fun p : ℕ × List Bool => (true :: p.2, false :: p.2))
      (encPair encUnary encBits) (encPair encBits encBits) := by
  have h2 : ComputableInPolyTime (fun p : ℕ × List Bool => p.2)
      (encPair encUnary encBits) encBits := ComputableInPolyTime.snd _ _
  have hpk : ComputableInPolyTime (fun p : ℕ × List Bool => true :: p.2)
      (encPair encUnary encBits) encBits :=
    ComputableInPolyTime.bitsAppend (.const [true]) h2
  have hsk : ComputableInPolyTime (fun p : ℕ × List Bool => false :: p.2)
      (encPair encUnary encBits) encBits :=
    ComputableInPolyTime.bitsAppend (.const [false]) h2
  exact hpk.prod hsk

/-- Concrete non-degenerate `ExplicitCoinWordSignature` with distinct domain-tagged public and
secret keys (`pk = true :: r`, `sk = false :: r`) and exact key-and-message-checked verification. -/
noncomputable def concreteExplicitSig : ExplicitCoinWordSignature where
  keyGen n := (fun r => (true :: r, false :: r)) <$> BitString.sampleList n
  sign sk msg := pure (encPair encBits encBits (sk.tail, msg))
  verify pk msg sig :=
    !pk.isEmpty && (pk.headD false == true) && (sig == encPair encBits encBits (pk.tail, msg))
  keyGen_ppt := by
    have hf : ComputableInPolyTime (fun r : List Bool => (true :: r, false :: r))
        encBits (encPair encBits encBits) :=
      concreteExplicitSig_detKeyGen_polyTime.comp ((ComputableInPolyTime.const 0).prod .id')
    exact isPPTOn_sampleList.map hf
  sign_ppt := by
    have htail : ComputableInPolyTime (fun p : List Bool × List Bool => p.1.tail)
        (encPair encBits encBits) encBits :=
      ComputableInPolyTime.bitsTail.comp (ComputableInPolyTime.fst _ _)
    have hmsg : ComputableInPolyTime (fun p : List Bool × List Bool => p.2)
        (encPair encBits encBits) encBits := ComputableInPolyTime.snd _ _
    have hpair : ComputableInPolyTime
        (fun p : List Bool × List Bool => encPair encBits encBits (p.1.tail, p.2))
        (encPair encBits encBits) encBits :=
      (ComputableInPolyTime.of_eq (f := encPair encBits encBits) (encOut := encBits)
        fun _ => rfl).comp (htail.prod hmsg)
    exact hpair.isPPTOn
  verify_polyTime := by
    let E := encPair encBits (encPair encBits encBits)
    have hpk : ComputableInPolyTime (fun p : List Bool × List Bool × List Bool => p.1) E encBits :=
      ComputableInPolyTime.fst _ _
    have hmsg : ComputableInPolyTime (fun p : List Bool × List Bool × List Bool => p.2.1)
        E encBits := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
    have hsig : ComputableInPolyTime (fun p : List Bool × List Bool × List Bool => p.2.2)
        E encBits := (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
    have hne : ComputableInPolyTime (fun p : List Bool × List Bool × List Bool => !p.1.isEmpty)
        E encBool := ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.bitsIsEmpty.comp hpk)
    have hhd : ComputableInPolyTime
        (fun p : List Bool × List Bool × List Bool => p.1.headD false == true) E encBool :=
      ComputableInPolyTime.beq
        ((ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp hpk)
        (.const true)
    have htail : ComputableInPolyTime (fun p : List Bool × List Bool × List Bool => p.1.tail)
        E encBits := ComputableInPolyTime.bitsTail.comp hpk
    have hexp : ComputableInPolyTime
        (fun p : List Bool × List Bool × List Bool => encPair encBits encBits (p.1.tail, p.2.1))
        E encBits :=
      (ComputableInPolyTime.of_eq (f := encPair encBits encBits) (encOut := encBits)
        fun _ => rfl).comp (htail.prod hmsg)
    have heq : ComputableInPolyTime
        (fun p : List Bool × List Bool × List Bool =>
          p.2.2 == encPair encBits encBits (p.1.tail, p.2.1)) E encBool :=
      ComputableInPolyTime.beq hsig hexp
    have h12 : ComputableInPolyTime
        (fun p : List Bool × List Bool × List Bool => !p.1.isEmpty && (p.1.headD false == true))
        E encBool :=
      (ComputableInPolyTime.ite' hne hhd (.const false)).of_enc_eq fun p => by
        cases p.1.isEmpty <;> simp
    exact (ComputableInPolyTime.ite' h12 heq (.const false)).of_enc_eq fun p => by
      rcases p with ⟨pk, msg, sig⟩
      cases pk with
      | nil => simp
      | cons b tl => cases b <;> simp
  verify_sign n pk sk hkeys msg sig hsig := by
    simp only [ProbComp.eval_map, BitString.eval_sampleList, PMF.mem_support_map_iff,
      ProbComp.eval_pure, PMF.mem_support_pure_iff] at hkeys hsig
    rcases hkeys with ⟨r, _, hpair⟩
    cases hpair
    subst hsig
    simp
  detKeyGen _ r := (true :: r, false :: r)
  detKeyGen_polyTime := concreteExplicitSig_detKeyGen_polyTime
  eval_detKeyGen_eq_keyGen n := by
    simp [ProbComp.eval_map, BitString.eval_sampleList]

/-- Negative forgery-rejection witness for `concreteExplicitSig`: distinct public/secret keys,
acceptance of genuine signatures, and rejection of modified signatures or messages. -/
theorem witness_concreteExplicitSig_nontrivial :
    let seed := [true, false, true, true, false, true, false, false]
    let kp := concreteExplicitSig.detKeyGen 8 seed
    let msg := [true, true, false, true, false]
    let sig := encPair encBits encBits (kp.2.tail, msg)
    kp.1 ≠ kp.2 ∧
      concreteExplicitSig.verify kp.1 msg sig = true ∧
      concreteExplicitSig.verify kp.1 msg (false :: sig) = false ∧
      concreteExplicitSig.verify kp.1 (false :: msg) sig = false := by
  dsimp only [concreteExplicitSig]
  refine ⟨by decide, by simp, ?_, ?_⟩
  · simp only [List.isEmpty_cons, Bool.not_false, List.headD_cons, beq_self_eq_true,
      Bool.and_self, List.tail_cons, Bool.true_and, beq_eq_false_iff_ne]
    intro h
    have hl := congrArg List.length h
    simp at hl
  · simp only [List.isEmpty_cons, Bool.not_false, List.headD_cons, beq_self_eq_true,
      Bool.and_self, List.tail_cons, Bool.true_and, beq_eq_false_iff_ne]
    intro h
    have hinj := (encPair encBits encBits).injective h
    have h2 := congrArg Prod.snd hinj
    simp at h2

/-! ### Helper: Exact Min-Entropy of `BitString.sampleList n` -/

private lemma le_minEntropy_sampleList (n : ℕ) :
    (n : ℝ) ≤ Cslib.Probability.PMF.minEntropy (ProbComp.eval (BitString.sampleList n)) := by
  rw [BitString.eval_sampleList, Cslib.Probability.PMF.le_minEntropy_iff]
  intro a
  by_cases ha : a.length = n
  · have hval : BitString.uniformList n a = (2 ^ n : ℝ≥0∞)⁻¹ := by
      have h1 : BitString.uniformList n =
          (PMF.uniformOfFintype (BitString n)).map List.ofFn := rfl
      rw [h1, PMF.map_apply]
      have huniq : ∀ x : BitString n, a = List.ofFn x ↔ x = BitString.ofList n a := by
        intro x
        constructor
        · intro h; subst h; ext i; simp [BitString.ofList]
        · intro h; subst h; exact (BitString.ofFn_ofList ha).symm
      rw [tsum_eq_single (BitString.ofList n a)]
      · simp only [BitString.ofFn_ofList ha, ↓reduceIte, PMF.uniformOfFintype_apply]
        have hcard : Fintype.card (BitString n) = 2 ^ n := by
          simp [BitString]
        rw [hcard, Nat.cast_pow, Nat.cast_ofNat]
      · intro x hx
        have hne : a ≠ List.ofFn x := fun h => hx ((huniq x).mp h)
        simp only [hne, ↓reduceIte]
    rw [hval, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  · have hzero : BitString.uniformList n a = 0 := by
      by_contra hne
      have hmem : a ∈ (BitString.uniformList n).support := by rwa [PMF.mem_support_iff]
      exact ha (BitString.length_of_mem_support_uniformList hmem)
    rw [hzero, ENNReal.toReal_zero]
    positivity

/-! ### Joint Non-Degenerate Security Theorem Witnesses (`n = 8`, `Q = 2`) -/

/-- Length-exact concrete keyed PRF candidate for finite-security witness instantiations. -/
def witnessHmac (key msg : List Bool) : List Bool :=
  (xorMask key (msg ++ List.replicate key.length true)).take key.length

private lemma witnessHmac_length (key msg : List Bool) :
    (witnessHmac key msg).length = key.length := by
  simp only [witnessHmac, xorMask, List.length_take, List.length_zipWith, List.length_append,
    List.length_replicate, List.length_range, min_self]
  omega

/-- Concrete non-empty discovery context string indexed by security parameter `n`. -/
def witnessCtxDid (n : ℕ) : List Bool := [true, false, true] ++ List.replicate n false
/-- Concrete non-empty normalized identifier string indexed by `n`. -/
def witnessNormId (n : ℕ) : List Bool := [false, true, true] ++ List.replicate n true
/-- Concrete non-empty public auxiliary view string indexed by `n`. -/
def witnessPubAux (n : ℕ) : List Bool := [true, true, false] ++ List.replicate n false
/-- Concrete non-empty Stage A lookup salt indexed by `n`. -/
def witnessSalt (n : ℕ) : List Bool := [true, false, false, true] ++ List.replicate n true
/-- Concrete non-empty initial CID indexed by `n`. -/
def witnessCid (n : ℕ) : List Bool := [true, false, true, true] ++ List.replicate n false
/-- Concrete non-empty initial commitment indexed by `n`. -/
def witnessCommit (n : ℕ) : List Bool := [false, true, false, true] ++ List.replicate n true
/-- Exact input length of `didInput witnessCtxDid witnessNormId n`. -/
def witnessInLen (n : ℕ) : ℕ := (didInput witnessCtxDid witnessNormId n).length

/-- Non-trivial 2-query `IsOraclePPT` enumeration adversary: queries both `O_Argon` (`false`) and
`O_HKDF` (`true`) on view-dependent inputs before returning a decision bit. -/
noncomputable def witnessEnumAdv : EnumAdversary := fun n view => do
  let r₁ ← List.take n <$>
    ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (false, view)
  let r₂ ← List.take n <$>
    ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (true, r₁)
  return r₂.headD false

private lemma witnessEnumAdv_queryBounded (n : ℕ) (view : List Bool) :
    (witnessEnumAdv n view).IsQueryBounded 2 := by
  dsimp only [witnessEnumAdv, ProbOracleComp.query]
  rw [map_eq_bind_pure_comp, bind_assoc]
  refine OracleComp.IsCostBounded.liftBind_iff.mpr ⟨by simp, fun r₁ => ?_⟩
  simp only [Function.comp_def, pure_bind, map_eq_bind_pure_comp, bind_assoc]
  refine OracleComp.IsCostBounded.liftBind_iff.mpr ⟨by simp, fun r₂ => ?_⟩
  exact OracleComp.IsCostBounded.pure _ 0

private lemma isOraclePPT_witnessEnumAdv : IsOraclePPT encBool witnessEnumAdv := by
  refine IsOraclePPTOn.isOraclePPT ?_
  have hq1 : IsOraclePPTOn (encPair encUnary encBits) encBits (fun p : ℕ × List Bool =>
      List.take p.1 <$>
        ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (false, p.2)) :=
    IsOraclePPTOn.query_take false (ComputableInPolyTime.snd _ _) (ComputableInPolyTime.fst _ _)
  have hq2 : IsOraclePPTOn (encPair (encPair encUnary encBits) encBits) encBits
      (fun p : (ℕ × List Bool) × List Bool =>
        List.take p.1.1 <$>
          ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (true, p.2)) :=
    IsOraclePPTOn.query_take true (ComputableInPolyTime.snd _ _)
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hbind := hq1.keep_input.bind hq2
  have hhd : ComputableInPolyTime (fun r : List Bool => r.headD false) encBits encBool :=
    ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false
  simpa only [witnessEnumAdv, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
    using hbind.map hhd

/-- Joint non-degenerate witness for **Theorem 1 (`theorem_enumeration_resistance` and
`theorem_enumeration_resistance_minEntropy`)** at `n = 8`, `Q = 2`, `μ = 8`, using the uniform
8-bit passphrase distribution and a genuine 2-query `IsOraclePPT` adversary. -/
theorem witness_theorem_enumeration_resistance :
    IsOraclePPT encBool witnessEnumAdv ∧
    (enumAdvantage witnessInLen id witnessHmac BitString.sampleList witnessSalt
        (fun _ => rfc9106Argon2Params) witnessCtxDid witnessNormId witnessPubAux
        witnessEnumAdv 8 ≤
      argon2idOwAdvantage BitString.sampleList witnessSalt (fun _ => rfc9106Argon2Params)
        (enumToArgonInverter witnessInLen witnessHmac witnessSalt (fun _ => rfc9106Argon2Params)
          witnessCtxDid witnessNormId witnessPubAux witnessEnumAdv) 8 +
      Game.advantage
        (ProbComp.eval (prfRealGame witnessInLen witnessHmac
          (enumToPrfDistinguisher id witnessCtxDid witnessNormId witnessPubAux witnessEnumAdv) 8))
        (ProbComp.eval (prfIdealGame witnessInLen id
          (enumToPrfDistinguisher id witnessCtxDid witnessNormId witnessPubAux witnessEnumAdv) 8)) +
      (2 : ℝ≥0) / 2 ^ 8) ∧
    ((enumAdvantage witnessInLen id witnessHmac BitString.sampleList witnessSalt
        (fun _ => rfc9106Argon2Params) witnessCtxDid witnessNormId witnessPubAux
        witnessEnumAdv 8 : ℝ) ≤
      (2 : ℝ) * 2 ^ (-(8 : ℝ)) +
      (Game.advantage
        (ProbComp.eval (prfRealGame witnessInLen witnessHmac
          (enumToPrfDistinguisher id witnessCtxDid witnessNormId witnessPubAux witnessEnumAdv) 8))
        (ProbComp.eval (prfIdealGame witnessInLen id
          (enumToPrfDistinguisher id witnessCtxDid witnessNormId witnessPubAux witnessEnumAdv) 8))
        : ℝ) +
      (2 : ℝ) / 2 ^ 8) := by
  refine ⟨isOraclePPT_witnessEnumAdv, ?_, ?_⟩
  · exact theorem_enumeration_resistance witnessInLen id witnessHmac BitString.sampleList
      witnessSalt (fun _ => rfc9106Argon2Params) witnessCtxDid witnessNormId witnessPubAux
      witnessEnumAdv 8 2 rfl (fun k q _ => witnessHmac_length k q)
      (fun did _ => witnessEnumAdv_queryBounded 8 _)
  · exact theorem_enumeration_resistance_minEntropy witnessInLen id witnessHmac BitString.sampleList
      witnessSalt (fun _ => rfc9106Argon2Params) witnessCtxDid witnessNormId witnessPubAux
      witnessEnumAdv 8 2 rfl (fun k q _ => witnessHmac_length k q)
      (fun did _ => witnessEnumAdv_queryBounded 8 _) (le_minEntropy_sampleList 8)

/-- Non-trivial 2-query `IsOraclePPT` Model (R) mapping-integrity adversary: queries both the
honest-update oracle (`false`) and the registry-write oracle (`true`). -/
noncomputable def witnessMapRAdv : MapRAdversary := fun n view => do
  let r₁ ← List.take n <$>
    ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool)
      (false, encPair encBits encBits (view, [true, false]))
  let _ ← List.take 1 <$>
    ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (true, r₁)
  return ()

private lemma witnessMapRAdv_queryBounded (n : ℕ) (view : List Bool) :
    (witnessMapRAdv n view).IsQueryBounded 2 := by
  dsimp only [witnessMapRAdv, ProbOracleComp.query]
  rw [map_eq_bind_pure_comp, bind_assoc]
  refine OracleComp.IsCostBounded.liftBind_iff.mpr ⟨by simp, fun r₁ => ?_⟩
  simp only [Function.comp_def, pure_bind, map_eq_bind_pure_comp, bind_assoc]
  refine OracleComp.IsCostBounded.liftBind_iff.mpr ⟨by simp, fun r₂ => ?_⟩
  exact OracleComp.IsCostBounded.pure () 0

private lemma isOraclePPT_witnessMapRAdv : IsOraclePPT (encFinEnum Unit) witnessMapRAdv := by
  refine IsOraclePPTOn.isOraclePPT ?_
  have hreq1 : ComputableInPolyTime
      (fun p : ℕ × List Bool => encPair encBits encBits (p.2, [true, false]))
      (encPair encUnary encBits) encBits :=
    (ComputableInPolyTime.of_eq (f := encPair encBits encBits) (encOut := encBits)
      fun _ => rfl).comp ((ComputableInPolyTime.snd _ _).prod (.const [true, false]))
  have hq1 : IsOraclePPTOn (encPair encUnary encBits) encBits (fun p : ℕ × List Bool =>
      List.take p.1 <$> ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool)
        (false, encPair encBits encBits (p.2, [true, false]))) :=
    IsOraclePPTOn.query_take false hreq1 (ComputableInPolyTime.fst _ _)
  have hq2 : IsOraclePPTOn (encPair (encPair encUnary encBits) encBits) encBits
      (fun p : (ℕ × List Bool) × List Bool =>
        List.take 1 <$> ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool)
          (true, p.2)) :=
    IsOraclePPTOn.query_take true (ComputableInPolyTime.snd _ _) (.const 1)
  have hbind := hq1.keep_input.bind hq2
  simpa only [witnessMapRAdv, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
    using hbind.map (.const ())

private lemma concreteExplicitSig_sigBound (n : ℕ)
    (keys : List Bool × List Bool)
    (hkeys : keys ∈ (ProbComp.eval (concreteExplicitSig.keyGen n)).support)
    (msg sig : List Bool)
    (hsig : sig ∈ (ProbComp.eval (concreteExplicitSig.sign keys.2 msg)).support) :
    sig.length ≤ 2 * n + 1 + msg.length := by
  simp only [concreteExplicitSig, ProbComp.eval_map, BitString.eval_sampleList,
    PMF.mem_support_map_iff, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hkeys hsig
  rcases hkeys with ⟨r, hr, rfl⟩
  have hrl : r.length = n := BitString.length_of_mem_support_uniformList hr
  subst hsig
  simp [encBits_apply, hrl]

/-- Joint non-degenerate witness for **Theorem 2 Model (R)**
(`theorem_mapping_integrity_random_key`) at `n = 8`, `verCap n = 2`, using `concreteExplicitSig`
and a 2-query `IsOraclePPT` adversary. -/
theorem witness_theorem_mapping_integrity_random_key :
    IsOraclePPT (encFinEnum Unit) witnessMapRAdv ∧
    mapRAdvantage concreteExplicitSig.toWordSignatureScheme witnessCtxDid witnessCid witnessCommit
      witnessMapRAdv 8 ≤
    Game.succProbability (ProbComp.eval (concreteExplicitSig.toWordSignatureScheme.eufCmaGame
      (mapRToForger concreteExplicitSig.toWordSignatureScheme
        (fun n m => 2 * n + 1 + m) (fun _ => 2) witnessCtxDid witnessCid witnessCommit
        witnessMapRAdv) 8)) := by
  refine ⟨isOraclePPT_witnessMapRAdv, ?_⟩
  exact theorem_mapping_integrity_random_key concreteExplicitSig.toWordSignatureScheme
    (fun n m => 2 * n + 1 + m) (fun _ => 2) witnessCtxDid witnessCid witnessCommit
    witnessMapRAdv 8
    (fun keys hkeys msg sig hsig => concreteExplicitSig_sigBound 8 keys hkeys msg sig hsig)
    (fun _ _ _ _ => witnessMapRAdv_queryBounded 8 _)

/-- Non-trivial 2-query `IsOraclePPT` Model (D) / Option A adversary: queries both `O_Argon`
(`Sum.inl false`) and the registry-write oracle (`Sum.inr true`). -/
noncomputable def witnessMapDAdv : MapDAdversary := fun n view => do
  let r₁ ← List.take n <$>
    ProbOracleComp.query (spec := fun _ : (Bool ⊕ Bool) × List Bool => List Bool)
      (Sum.inl false, view)
  let _ ← List.take 1 <$>
    ProbOracleComp.query (spec := fun _ : (Bool ⊕ Bool) × List Bool => List Bool)
      (Sum.inr true, r₁)
  return ()

private lemma witnessMapDAdv_queryBounded (n : ℕ) (view : List Bool) :
    (witnessMapDAdv n view).IsQueryBounded 2 := by
  dsimp only [witnessMapDAdv, ProbOracleComp.query]
  rw [map_eq_bind_pure_comp, bind_assoc]
  refine OracleComp.IsCostBounded.liftBind_iff.mpr ⟨by simp, fun r₁ => ?_⟩
  simp only [Function.comp_def, pure_bind, map_eq_bind_pure_comp, bind_assoc]
  refine OracleComp.IsCostBounded.liftBind_iff.mpr ⟨by simp, fun r₂ => ?_⟩
  exact OracleComp.IsCostBounded.pure () 0

private lemma isOraclePPT_witnessMapDAdv : IsOraclePPT (encFinEnum Unit) witnessMapDAdv := by
  refine IsOraclePPTOn.isOraclePPT ?_
  have hq1 : IsOraclePPTOn (encPair encUnary encBits) encBits (fun p : ℕ × List Bool =>
      List.take p.1 <$>
        ProbOracleComp.query (spec := fun _ : (Bool ⊕ Bool) × List Bool => List Bool)
          (Sum.inl false, p.2)) :=
    IsOraclePPTOn.query_take (Sum.inl false) (ComputableInPolyTime.snd _ _)
      (ComputableInPolyTime.fst _ _)
  have hq2 : IsOraclePPTOn (encPair (encPair encUnary encBits) encBits) encBits
      (fun p : (ℕ × List Bool) × List Bool =>
        List.take 1 <$>
          ProbOracleComp.query (spec := fun _ : (Bool ⊕ Bool) × List Bool => List Bool)
            (Sum.inr true, p.2)) :=
    IsOraclePPTOn.query_take (Sum.inr true) (ComputableInPolyTime.snd _ _) (.const 1)
  have hbind := hq1.keep_input.bind hq2
  simpa only [witnessMapDAdv, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
    using hbind.map (.const ())

/-- Joint non-degenerate witness for **Theorem 2 Model (D)
(`theorem_mapping_integrity_passphrase_derived` and `_minEntropy`)** at `n = 8`, `Q = 2`, `μ = 8`,
using `concreteExplicitSig` and a 2-query `IsOraclePPT` adversary. -/
theorem witness_theorem_mapping_integrity_passphrase_derived :
    IsOraclePPT (encFinEnum Unit) witnessMapDAdv ∧
    (mapDAdvantage concreteExplicitSig witnessInLen witnessHmac BitString.sampleList witnessSalt
        (fun _ => rfc9106Argon2Params) witnessCtxDid witnessNormId witnessCid witnessCommit
        witnessMapDAdv 8 ≤
      Game.succProbability (ProbComp.eval (concreteExplicitSig.eufCmaGame
        (mapDToForger concreteExplicitSig.toWordSignatureScheme
          (fun n m => 2 * n + 1 + m) (fun _ => 2) witnessInLen witnessHmac witnessCtxDid
          witnessNormId witnessCid witnessCommit witnessMapDAdv) 8)) +
      argon2idOwAdvantage BitString.sampleList witnessSalt (fun _ => rfc9106Argon2Params)
        (mapDToArgonInverter concreteExplicitSig (fun _ => 2) witnessInLen witnessHmac witnessSalt
          (fun _ => rfc9106Argon2Params) witnessCtxDid witnessNormId witnessCid witnessCommit
          witnessMapDAdv) 8 +
      (2 : ℝ≥0) / 2 ^ 8) ∧
    ((mapDAdvantage concreteExplicitSig witnessInLen witnessHmac BitString.sampleList witnessSalt
        (fun _ => rfc9106Argon2Params) witnessCtxDid witnessNormId witnessCid witnessCommit
        witnessMapDAdv 8 : ℝ) ≤
      (Game.succProbability (ProbComp.eval (concreteExplicitSig.eufCmaGame
        (mapDToForger concreteExplicitSig.toWordSignatureScheme
          (fun n m => 2 * n + 1 + m) (fun _ => 2) witnessInLen witnessHmac witnessCtxDid
          witnessNormId witnessCid witnessCommit witnessMapDAdv) 8)) : ℝ) +
      (2 : ℝ) * 2 ^ (-(8 : ℝ)) + (2 : ℝ) / 2 ^ 8) := by
  refine ⟨isOraclePPT_witnessMapDAdv, ?_, ?_⟩
  · exact theorem_mapping_integrity_passphrase_derived concreteExplicitSig
      (fun n m => 2 * n + 1 + m) (fun _ => 2) witnessInLen witnessHmac BitString.sampleList
      witnessSalt (fun _ => rfc9106Argon2Params) witnessCtxDid witnessNormId witnessCid
      witnessCommit witnessMapDAdv 8 2 le_rfl
      (fun keys hkeys msg sig hsig => concreteExplicitSig_sigBound 8 keys hkeys msg sig hsig)
      (fun _ _ _ _ _ _ => witnessMapDAdv_queryBounded 8 _)
  · exact theorem_mapping_integrity_passphrase_derived_minEntropy concreteExplicitSig
      (fun n m => 2 * n + 1 + m) (fun _ => 2) witnessInLen witnessHmac BitString.sampleList
      witnessSalt (fun _ => rfc9106Argon2Params) witnessCtxDid witnessNormId witnessCid
      witnessCommit witnessMapDAdv 8 2 le_rfl
      (fun keys hkeys msg sig hsig => concreteExplicitSig_sigBound 8 keys hkeys msg sig hsig)
      (fun _ _ _ _ _ _ => witnessMapDAdv_queryBounded 8 _) (le_minEntropy_sampleList 8)

/-- Joint non-degenerate witness for **Remark 3 (Option A Mapping Integrity —
`remark_option_a_mapping_integrity` and `_minEntropy`)** at `n = 8`, `Q = 2`, `μ = 8`. -/
theorem witness_remark_option_a_mapping_integrity :
    (mapOptAAdvantage (fun _ => 1024) witnessHmac BitString.sampleList witnessSalt
        (fun _ => rfc9106Argon2Params) witnessCtxDid witnessNormId witnessCid witnessCommit
        witnessMapDAdv 8 ≤
      Game.advantage
        (ProbComp.eval (prfRealGame (fun _ => 1024) witnessHmac
          (mapOptAToPrfDistinguisher (fun _ => 1024) id (fun _ => 2) witnessHmac witnessCtxDid
            witnessNormId witnessCid witnessCommit witnessMapDAdv) 8))
        (ProbComp.eval (prfIdealGame (fun _ => 1024) id
          (mapOptAToPrfDistinguisher (fun _ => 1024) id (fun _ => 2) witnessHmac witnessCtxDid
            witnessNormId witnessCid witnessCommit witnessMapDAdv) 8)) +
      argon2idOwAdvantage BitString.sampleList witnessSalt (fun _ => rfc9106Argon2Params)
        (mapOptAToArgonInverter (fun _ => 1024) witnessHmac (fun _ => 2) witnessSalt
          (fun _ => rfc9106Argon2Params) witnessCtxDid witnessNormId witnessCid witnessCommit
          witnessMapDAdv) 8 +
      (2 : ℝ≥0) / 2 ^ 8 + (2 : ℝ≥0) / 2 ^ 8) ∧
    ((mapOptAAdvantage (fun _ => 1024) witnessHmac BitString.sampleList witnessSalt
        (fun _ => rfc9106Argon2Params) witnessCtxDid witnessNormId witnessCid witnessCommit
        witnessMapDAdv 8 : ℝ) ≤
      (Game.advantage
        (ProbComp.eval (prfRealGame (fun _ => 1024) witnessHmac
          (mapOptAToPrfDistinguisher (fun _ => 1024) id (fun _ => 2) witnessHmac witnessCtxDid
            witnessNormId witnessCid witnessCommit witnessMapDAdv) 8))
        (ProbComp.eval (prfIdealGame (fun _ => 1024) id
          (mapOptAToPrfDistinguisher (fun _ => 1024) id (fun _ => 2) witnessHmac witnessCtxDid
            witnessNormId witnessCid witnessCommit witnessMapDAdv) 8)) : ℝ) +
      (2 : ℝ) * (2 : ℝ) ^ (-(8 : ℝ)) + (2 : ℝ) / (2 : ℝ) ^ 8 + (2 : ℝ) / (2 : ℝ) ^ 8) := by
  refine ⟨?_, ?_⟩
  · exact remark_option_a_mapping_integrity (fun _ => 1024) id (fun _ => 2) witnessHmac
      BitString.sampleList witnessSalt (fun _ => rfc9106Argon2Params) witnessCtxDid witnessNormId
      witnessCid witnessCommit (fun k q _ => witnessHmac_length k q) witnessMapDAdv 8 2 le_rfl
      (fun _ _ _ _ => witnessMapDAdv_queryBounded 8 _)
  · exact remark_option_a_mapping_integrity_minEntropy (fun _ => 1024) id (fun _ => 2) witnessHmac
      BitString.sampleList witnessSalt (fun _ => rfc9106Argon2Params) witnessCtxDid witnessNormId
      witnessCid witnessCommit (fun k q _ => witnessHmac_length k q) witnessMapDAdv 8 2 8 le_rfl
      (fun _ _ _ _ => witnessMapDAdv_queryBounded 8 _) (le_minEntropy_sampleList 8)

/-- Concrete keyed hash function for the rollback-safety witness. -/
def witnessHash (hk x : List Bool) : List Bool := encPair encBits encBits (hk, x)

/-- Sequence of distinct backup artifacts (`witnessSa2Seq n 0 ≠ witnessSa2Seq n 1`). -/
@[expose] def witnessSa2Seq (n k : ℕ) : BackupArtifact :=
  { version := k + 1
    saltPw := [true, false] ++ List.replicate n false
    paramsPw := rfc9106Argon2Params
    aeadAlg := [true, true]
    nonce := [false, true] ++ List.replicate k true
    aad := [true, false, true]
    ct := [true, false, true, false] ++ List.replicate (k + 1) true }

/-- Sequence of distinct content identifiers for honest updates. -/
def witnessCidSeq (n k : ℕ) : List Bool :=
  [true, false] ++ List.replicate n true ++ List.replicate k false

/-- Non-trivial 2-query `IsOraclePPT` rollback adversary: makes two registry-write queries and
returns a view-and-reply-dependent candidate artifact byte string. -/
noncomputable def witnessRollAdv : RollbackAdversary := fun _n view => do
  let r₁ ← List.take 1 <$>
    ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), view)
  let r₂ ← List.take 1 <$>
    ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), r₁ ++ view)
  return r₁ ++ r₂ ++ [true, false, true]

private lemma isOraclePPT_witnessRollAdv : IsOraclePPT encBits witnessRollAdv := by
  refine IsOraclePPTOn.isOraclePPT ?_
  have hq1 : IsOraclePPTOn (encPair encUnary encBits) encBits (fun p : ℕ × List Bool =>
      List.take 1 <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), p.2)) :=
    IsOraclePPTOn.query_take () (ComputableInPolyTime.snd _ _) (.const 1)
  have happ : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.2 ++ p.1.2)
      (encPair (encPair encUnary encBits) encBits) encBits :=
    ComputableInPolyTime.bitsAppend (ComputableInPolyTime.snd _ _)
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
  have hq2 : IsOraclePPTOn (encPair (encPair encUnary encBits) encBits) encBits
      (fun p : (ℕ × List Bool) × List Bool =>
        List.take 1 <$>
          ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
            ((), p.2 ++ p.1.2)) :=
    IsOraclePPTOn.query_take () happ (.const 1)
  have hbind := hq1.keep_input.bind hq2.keep_input
  have hpost : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × List Bool) × List Bool => p.1.2 ++ p.2 ++ [true, false, true])
      (encPair (encPair (encPair encUnary encBits) encBits) encBits) encBits :=
    ComputableInPolyTime.bitsAppend
      (ComputableInPolyTime.bitsAppend
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ _))
      (.const [true, false, true])
  simpa only [witnessRollAdv, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
    using hbind.map hpost

/-- Joint non-degenerate witness for **Theorem 3 (`theorem_rollback_safety_exists`)** with
`numUpdates n = 2` distinct backup artifacts (`witnessSa2Seq n 0 ≠ witnessSa2Seq n 1`), exact fresh
client view (`ε_fresh = 0`), and a genuine 2-query `IsOraclePPT` rollback adversary. -/
theorem witness_theorem_rollback_safety :
    witnessSa2Seq 8 0 ≠ witnessSa2Seq 8 1 ∧
    ∃ (B : MapRAdversary), IsOraclePPT (encFinEnum Unit) B ∧
      ∃ (C : CollisionFinder), IsPPT (encPair encBits encBits) C ∧
        ∀ n, rollAdvantage concreteExplicitSig.toWordSignatureScheme witnessHash witnessCtxDid
            witnessCid witnessCommit (fun _ => 2) witnessCidSeq witnessSa2Seq
            (fun n _ reg => pure (registryLookup reg (witnessCtxDid n))) witnessRollAdv n ≤
          Game.succProbability (ProbComp.eval (collisionGame witnessHash (fun _ _ => true) C n)) +
          mapRAdvantage concreteExplicitSig.toWordSignatureScheme witnessCtxDid witnessCid
            witnessCommit B n + 0 := by
  refine ⟨fun h => by have hv := congrArg BackupArtifact.version h; simp [witnessSa2Seq] at hv, ?_⟩
  have hH : ComputableInPolyTime (fun p : List Bool × List Bool => witnessHash p.1 p.2)
      (encPair encBits encBits) encBits :=
    ComputableInPolyTime.of_eq (f := encPair encBits encBits) (encOut := encBits) fun _ => rfl
  have hdid : ComputableInPolyTime witnessCtxDid encUnary encBits :=
    ComputableInPolyTime.bitsAppend (.const [true, false, true])
      (ComputableInPolyTime.bitsReplicate false)
  have hinitCid : ComputableInPolyTime witnessCid encUnary encBits :=
    ComputableInPolyTime.bitsAppend (.const [true, false, true, true])
      (ComputableInPolyTime.bitsReplicate false)
  have hinitCom : ComputableInPolyTime witnessCommit encUnary encBits :=
    ComputableInPolyTime.bitsAppend (.const [false, true, false, true])
      (ComputableInPolyTime.bitsReplicate true)
  have hcidSeq : ComputableInPolyTime (fun p : ℕ × ℕ => witnessCidSeq p.1 p.2)
      (encPair encUnary encUnary) encBits :=
    ComputableInPolyTime.bitsAppend
      (ComputableInPolyTime.bitsAppend (.const [true, false])
        ((ComputableInPolyTime.bitsReplicate true).comp (ComputableInPolyTime.fst _ _)))
      ((ComputableInPolyTime.bitsReplicate false).comp (ComputableInPolyTime.snd _ _))
  have hsa2Seq : ComputableInPolyTime (fun p : ℕ × ℕ => witnessSa2Seq p.1 p.2)
      (encPair encUnary encUnary) encBackupArtifact := by
    have h1 : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) (encPair encUnary encUnary) encUnary :=
      ComputableInPolyTime.fst _ _
    have h2 : ComputableInPolyTime (fun p : ℕ × ℕ => p.2) (encPair encUnary encUnary) encUnary :=
      ComputableInPolyTime.snd _ _
    have hk1 : ComputableInPolyTime (fun p : ℕ × ℕ => p.2 + 1)
        (encPair encUnary encUnary) encUnary := by
      polytime
    have hsalt : ComputableInPolyTime (fun p : ℕ × ℕ => [true, false] ++ List.replicate p.1 false)
        (encPair encUnary encUnary) encBits :=
      ComputableInPolyTime.bitsAppend (.const [true, false])
        ((ComputableInPolyTime.bitsReplicate false).comp h1)
    have hnonce : ComputableInPolyTime (fun p : ℕ × ℕ => [false, true] ++ List.replicate p.2 true)
        (encPair encUnary encUnary) encBits :=
      ComputableInPolyTime.bitsAppend (.const [false, true])
        ((ComputableInPolyTime.bitsReplicate true).comp h2)
    have hct : ComputableInPolyTime
        (fun p : ℕ × ℕ => [true, false, true, false] ++ List.replicate (p.2 + 1) true)
        (encPair encUnary encUnary) encBits :=
      ComputableInPolyTime.bitsAppend (.const [true, false, true, false])
        ((ComputableInPolyTime.bitsReplicate true).comp hk1)
    have hver : ComputableInPolyTime (fun p : ℕ × ℕ => p.2 + 1)
        (encPair encUnary encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp hk1
    have hparams : ComputableInPolyTime (fun _ : ℕ × ℕ => rfc9106Argon2Params)
        (encPair encUnary encUnary) encArgon2Params := .const rfc9106Argon2Params
    have haead : ComputableInPolyTime (fun _ : ℕ × ℕ => [true, true])
        (encPair encUnary encUnary) encBits := .const [true, true]
    have haad : ComputableInPolyTime (fun _ : ℕ × ℕ => [true, false, true])
        (encPair encUnary encUnary) encBits := .const [true, false, true]
    have htuple := hver.prod (hsalt.prod (hparams.prod (haead.prod (hnonce.prod (haad.prod hct)))))
    exact htuple.of_enc_eq fun p => rfl
  exact theorem_rollback_safety_exists concreteExplicitSig.toWordSignatureScheme
    (fun n _ reg => pure (registryLookup reg (witnessCtxDid n))) (fun _ => 0)
    hH hdid hinitCid hinitCom (.const 2) hcidSeq hsa2Seq isOraclePPT_witnessRollAdv
    (fun _ => by omega) (fun _ _ _ _ => by simp [ProbComp.eval_pure, PMF.map])

end Papers.arxiv_2603_02690
