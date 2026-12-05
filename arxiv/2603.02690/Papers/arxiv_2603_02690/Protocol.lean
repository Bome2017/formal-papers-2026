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

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Tactic.PolyTime

/-!
# VA-DAR Protocol Specification, Registry State Machine, and Recoverability

This module formalizes the VA-DAR protocol architecture from Sections 4–9 and Corollary 1
(`arXiv:2603.02690`, `main.tex:247-574, 772-779`):

- **Domain-separation constants** (Eqs. `eq:salt-lookup`, `eq:ksa`, `eq:kidx`, `eq:kreg`,
  `eq:klocal`) with verified pairwise distinctness.
- **Sealed artifact structures**: local device-bound artifacts (`LocalArtifact`, SA1/SA3,
  Table `tab:artifacts`, Eq. `eq:klocal`) and password-sealed backup artifacts (`BackupArtifact`,
  SA2, Table `tab:sa2`) together with canonical injective bit-string encodings.
- **Two-stage key schedule and discovery identifier** (`VADARPrimitives`, Eqs.
  `eq:salt-lookup`–`eq:did`).
- **Registry record structure and state machine** (`RegistryRecord`, Table `tab:record`;
  Option A HMAC authorization, Eq. `eq:auth-hmac`; Option B signature authorization, Eq.
  `eq:auth-sig`; atomic initialize-if-empty semantics; strict per-key version monotonicity,
  Section 8.3).
- **Protocol Flows 1–3** (initial registration, cross-device recovery, and backup update /
  discovery revocation in both unchanged-passphrase and rotated-passphrase cases).

## Main results

- `Papers.arxiv_2603_02690.registry_owner_immutable`: once a discovery ID is registered, no
  accepted operation alters its bound owner verification key.
- `Papers.arxiv_2603_02690.registry_ver_monotone`: accepted operations preserve monotonic
  versioning per discovery ID, and updates strictly increase the version counter.
- `Papers.arxiv_2603_02690.registry_reject_rollback`: stale-version updates are rejected.
- `Papers.arxiv_2603_02690.registry_reject_overwrite`: `create` on an existing key is rejected.
- `Papers.arxiv_2603_02690.corollary_recoverability`: Corollary 1 (`main.tex:772-779`),
  cross-device recoverability (G1) using only `(I, P)` without any device-bound secret (G5).
- `Papers.arxiv_2603_02690.recoverability_after_same_passphrase_update` and
  `Papers.arxiv_2603_02690.recoverability_after_rotated_passphrase_update`: recoverability
  after Flow 3 updates (Cases 1 and 2).
-/

public section

namespace Papers.arxiv_2603_02690

open Turing.MultiTapeTM

/-! ### Bit-string utilities and domain-separation tags -/

/-- Encode a byte value `n : ℕ` (`< 256`) as its 8 little-endian bits. -/
@[expose] def byteNatToBits (n : ℕ) : List Bool :=
  [n % 2 == 1, (n / 2) % 2 == 1, (n / 4) % 2 == 1, (n / 8) % 2 == 1,
   (n / 16) % 2 == 1, (n / 32) % 2 == 1, (n / 64) % 2 == 1, (n / 128) % 2 == 1]

/-- Encode an ASCII domain-separation label deterministically into a bit string. -/
@[expose] def encodeDomainTag (s : String) : List Bool :=
  s.toList.flatMap fun c => byteNatToBits c.toNat

/-- Domain prefix `"va-dar:lookup:v1"` used in Stage A lookup-salt derivation
(Eq. `eq:salt-lookup`, `main.tex:285-288`). -/
@[expose] def lookupSaltDomain : List Bool :=
  encodeDomainTag "va-dar:lookup:v1"

/-- HKDF info string `"acegf:sa2:seal"` for backup-artifact sealing key `K_sa`
(Eq. `eq:ksa`, `main.tex:309-312`). -/
@[expose] def sa2SealInfo : List Bool :=
  encodeDomainTag "acegf:sa2:seal"

/-- HKDF info string `"va-dar:discovery:index"` for discovery indexing key `K_idx`
(Eq. `eq:kidx`, `main.tex:313-316`). -/
@[expose] def discoveryIndexInfo : List Bool :=
  encodeDomainTag "va-dar:discovery:index"

/-- HKDF info string `"va-dar:registry:auth"` for registry authorization key `K_reg`
(Eq. `eq:kreg`, `main.tex:317-320`). -/
@[expose] def registryAuthInfo : List Bool :=
  encodeDomainTag "va-dar:registry:auth"

/-- HKDF info string `"acegf:local:seal"` for device-local sealing key `K_local`
(Eq. `eq:klocal`, `main.tex:392-396`). -/
@[expose] def localSealInfo : List Bool :=
  encodeDomainTag "acegf:local:seal"

/-- Strict domain separation: `discoveryIndexInfo ≠ registryAuthInfo`. -/
theorem discoveryIndexInfo_ne_registryAuthInfo : discoveryIndexInfo ≠ registryAuthInfo := by
  decide

/-- Strict domain separation: `sa2SealInfo ≠ discoveryIndexInfo`. -/
theorem sa2SealInfo_ne_discoveryIndexInfo : sa2SealInfo ≠ discoveryIndexInfo := by
  decide

/-- Strict domain separation: `sa2SealInfo ≠ registryAuthInfo`. -/
theorem sa2SealInfo_ne_registryAuthInfo : sa2SealInfo ≠ registryAuthInfo := by
  decide

/-- Strict domain separation: `localSealInfo ≠ sa2SealInfo`. -/
theorem localSealInfo_ne_sa2SealInfo : localSealInfo ≠ sa2SealInfo := by
  decide

/-- Strict domain separation: `localSealInfo ≠ discoveryIndexInfo`. -/
theorem localSealInfo_ne_discoveryIndexInfo : localSealInfo ≠ discoveryIndexInfo := by
  decide

/-- Strict domain separation: `localSealInfo ≠ registryAuthInfo`. -/
theorem localSealInfo_ne_registryAuthInfo : localSealInfo ≠ registryAuthInfo := by
  decide

/-! ### Canonical framed encodings for VA-DAR tuples -/

/-- Argon2id cost parameters `(m, t, p)` (memory, time/iterations, parallelism;
Table `tab:sa2`, `main.tex:378`). -/
@[ext] structure Argon2Params where
  /-- Memory cost parameter `m`. -/
  memory : ℕ
  /-- Time / iteration count parameter `t`. -/
  time : ℕ
  /-- Parallelism parameter `p`. -/
  parallelism : ℕ
deriving DecidableEq

/-- Canonical injective encoding of `Argon2Params` into `List Bool`. -/
@[expose] def encArgon2Params : Argon2Params ↪ List Bool :=
  ⟨fun p => encPair encNat (encPair encNat encNat) (p.memory, p.time, p.parallelism),
    fun p₁ p₂ h => by
      have hp := (encPair encNat (encPair encNat encNat)).injective h
      cases p₁; cases p₂
      simp only [Prod.mk.injEq] at hp
      rcases hp with ⟨rfl, rfl, rfl⟩
      rfl⟩

/-- Total polynomial-time decoder inverting `encArgon2Params`. -/
def decArgon2Params : Decoder encArgon2Params :=
  (Decoder.pair Decoder.nat (Decoder.pair Decoder.nat Decoder.nat)).map
    (fun t => ⟨t.1, t.2.1, t.2.2⟩)
    (fun p => (p.memory, p.time, p.parallelism))
    (fun _ => rfl)
    (fun _ => rfl)

/-- Injective encoding of an Argon2id query `(passphrase, salt, params)`. -/
@[expose] def encArgonQuery : (List Bool × List Bool × Argon2Params) ↪ List Bool :=
  encPair encBits (encPair encBits encArgon2Params)

/-- Total polynomial-time decoder inverting `encArgonQuery`. -/
def decArgonQuery : Decoder encArgonQuery :=
  Decoder.pair Decoder.bits (Decoder.pair Decoder.bits decArgon2Params)

/-- Injective encoding of an HKDF query `(ikm, info)`. -/
@[expose] def encHkdfQuery : (List Bool × List Bool) ↪ List Bool :=
  encPair encBits encBits

/-- `encHkdfQuery` applies the canonical bit-pair encoding to `(ikm, info)`. -/
theorem encHkdfQuery_apply (ikm info : List Bool) :
    encHkdfQuery (ikm, info) = encPair encBits encBits (ikm, info) := rfl

/-- Total polynomial-time decoder inverting `encHkdfQuery`. -/
def decHkdfQuery : Decoder encHkdfQuery :=
  Decoder.pair Decoder.bits Decoder.bits

/-- Injective encoding of the lookup-salt hash input `"va-dar:lookup:v1" || Norm(I)`
(Eq. `eq:salt-lookup`, `main.tex:285-288`). -/
@[expose] def lookupSaltInput (normId : List Bool) : List Bool :=
  encPair encBits encBits (lookupSaltDomain, normId)

/-- Injective encoding of the discovery-ID HMAC input `ctx_did || Norm(I)`
(Eq. `eq:did`, `main.tex:335-339`). -/
@[expose] def discoveryIdInput (ctxDid normId : List Bool) : List Bool :=
  encPair encBits encBits (ctxDid, normId)

/-- `discoveryIdInput` encodes `(ctxDid, normId)` with `encPair encBits encBits`. -/
theorem discoveryIdInput_eq_encPair (ctxDid normId : List Bool) :
    discoveryIdInput ctxDid normId = encPair encBits encBits (ctxDid, normId) := rfl

/-- `discoveryIdInput` is injective in `(ctxDid, normId)`. -/
theorem discoveryIdInput_injective :
    Function.Injective (fun p : List Bool × List Bool => discoveryIdInput p.1 p.2) :=
  (encPair encBits encBits).injective

/-! ### Authenticated Encryption and Sealed Artifacts -/

/-- Deterministic authenticated encryption with associated data (`AEAD.Enc` / `AEAD.Dec`,
Section 2.3 `main.tex:180-182` and Table `tab:sa2` `main.tex:382-383`). -/
@[ext] structure AEADScheme where
  /-- Encrypt plaintext `pt` under key `k`, nonce `nonce`, and associated data `aad`. -/
  enc : List Bool → List Bool → List Bool → List Bool → List Bool
  /-- Decrypt ciphertext `ct` under key `k`, nonce `nonce`, and associated data `aad`. -/
  dec : List Bool → List Bool → List Bool → List Bool → Option (List Bool)
  /-- Perfect decryption correctness on honestly sealed ciphertexts. -/
  dec_enc : ∀ k nonce pt aad, dec k nonce (enc k nonce pt aad) aad = some pt

/-- Password-sealed portable backup artifact `SA2` (Table `tab:sa2`, `main.tex:370-388`).
Contains all parameters needed for decryption and commitment verification except the passphrase. -/
@[ext] structure BackupArtifact where
  /-- Artifact format version (`version`). -/
  version : ℕ
  /-- Per-artifact password KDF salt (`salt_pw`). -/
  saltPw : List Bool
  /-- Per-artifact Argon2id cost parameters `(m, t, p)` (`params_pw`). -/
  paramsPw : Argon2Params
  /-- AEAD algorithm identifier (`aead_alg`). -/
  aeadAlg : List Bool
  /-- AEAD nonce (`nonce`). -/
  nonce : List Bool
  /-- Associated data (`aad`). -/
  aad : List Bool
  /-- Ciphertext `AEAD.Enc(K_sa, nonce, REV, aad)` (`ct`). -/
  ct : List Bool
deriving DecidableEq

/-- Canonical injective serialization of `BackupArtifact` (`SA2`) for commitment hashing
`H(SA2)` (Table `tab:record`, `main.tex:417`). -/
@[expose] def encBackupArtifact : BackupArtifact ↪ List Bool :=
  ⟨fun a =>
      encPair encNat (encPair encBits (encPair encArgon2Params
        (encPair encBits (encPair encBits (encPair encBits encBits)))))
        (a.version, a.saltPw, a.paramsPw, a.aeadAlg, a.nonce, a.aad, a.ct),
    fun a₁ a₂ h => by
      have ht := (encPair encNat (encPair encBits (encPair encArgon2Params
        (encPair encBits (encPair encBits (encPair encBits encBits)))))).injective h
      cases a₁; cases a₂
      simp only [Prod.mk.injEq] at ht
      rcases ht with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      rfl⟩

/-- Total polynomial-time decoder inverting `encBackupArtifact`. -/
def decBackupArtifact : Decoder encBackupArtifact :=
  (Decoder.pair Decoder.nat (Decoder.pair Decoder.bits (Decoder.pair decArgon2Params
    (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits
      (Decoder.pair Decoder.bits Decoder.bits)))))).map
    (fun t => ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2⟩)
    (fun a => (a.version, a.saltPw, a.paramsPw, a.aeadAlg, a.nonce, a.aad, a.ct))
    (fun _ => rfl)
    (fun _ => rfl)

/-- Device-bound local sealed artifact `SA1` / `SA3` (Table `tab:artifacts`, `main.tex:252-268`;
Section 7.2, `main.tex:390-400`). -/
@[ext] structure LocalArtifact where
  /-- Stable per-app/per-user passkey PRF label. -/
  label : List Bool
  /-- AEAD algorithm identifier. -/
  aeadAlg : List Bool
  /-- AEAD nonce. -/
  nonce : List Bool
  /-- Associated data. -/
  aad : List Bool
  /-- Ciphertext `AEAD.Enc(K_local, nonce, REV, aad)`. -/
  ct : List Bool
deriving DecidableEq

/-! ### VA-DAR Primitive Instantiation and Two-Stage Key Schedule -/

/-- Deterministic cryptographic primitives and public context configuring a VA-DAR instance
(Sections 2.3, 5, 6, and 7, `main.tex:172-194, 276-401`). -/
@[ext] structure VADARPrimitives where
  /-- Deterministic identifier normalization `Norm(email)` (`main.tex:191-192`). -/
  norm : List Bool → List Bool
  /-- Hash function `H` (`main.tex:185`). -/
  hash : List Bool → List Bool
  /-- Memory-hard password KDF `Argon2id(P, salt, params)` (`main.tex:175`). -/
  argon2id : List Bool → List Bool → Argon2Params → List Bool
  /-- Domain-separation KDF `HKDF(ikm, info)` (`main.tex:176-177`). -/
  hkdf : List Bool → List Bool → List Bool
  /-- Keyed message authentication code `HMAC(key, msg)` (`main.tex:178-179`). -/
  hmac : List Bool → List Bool → List Bool
  /-- Authenticated encryption scheme `AEAD.Enc` / `AEAD.Dec` (`main.tex:180-182`). -/
  aead : AEADScheme
  /-- Public discovery context `ctx_did` binding `app_id`, `registry_id`, and version
  (`main.tex:332-334, 352-359`). -/
  ctxDid : List Bool
  /-- Stage A Argon2id lookup parameters `params_lookup` (`main.tex:293`). -/
  paramsLookup : Argon2Params

namespace VADARPrimitives

/-- Stage A deterministic lookup salt `salt_lookup = H("va-dar:lookup:v1" || Norm(I))`
(Eq. `eq:salt-lookup`, `main.tex:285-288`). -/
@[expose] def lookupSalt (P : VADARPrimitives) (ident : List Bool) : List Bool :=
  P.hash (lookupSaltInput (P.norm ident))

/-- Stage A lookup/auth root `K_lookup = Argon2id(P, salt_lookup, params_lookup)`
(Eq. `eq:klookup`, `main.tex:290-294`). -/
@[expose] def lookupKey (P : VADARPrimitives) (ident passphrase : List Bool) : List Bool :=
  P.argon2id passphrase (P.lookupSalt ident) P.paramsLookup

/-- Stage B artifact decryption root `K_sealroot = Argon2id(P, salt_pw, params_pw)`
(Eq. `eq:ksealroot`, `main.tex:299-302`). -/
@[expose] def sealRootKey (P : VADARPrimitives) (passphrase saltPw : List Bool)
    (paramsPw : Argon2Params) : List Bool :=
  P.argon2id passphrase saltPw paramsPw

/-- Backup artifact sealing key `K_sa = HKDF(K_sealroot, "acegf:sa2:seal")`
(Eq. `eq:ksa`, `main.tex:309-312`). -/
@[expose] def sealingKey (P : VADARPrimitives) (passphrase saltPw : List Bool)
    (paramsPw : Argon2Params) : List Bool :=
  P.hkdf (P.sealRootKey passphrase saltPw paramsPw) sa2SealInfo

/-- Discovery indexing key `K_idx = HKDF(K_lookup, "va-dar:discovery:index")`
(Eq. `eq:kidx`, `main.tex:313-316`). -/
@[expose] def indexKey (P : VADARPrimitives) (ident passphrase : List Bool) : List Bool :=
  P.hkdf (P.lookupKey ident passphrase) discoveryIndexInfo

/-- Registry authorization key `K_reg = HKDF(K_lookup, "va-dar:registry:auth")`
(Eq. `eq:kreg`, `main.tex:317-320`). -/
@[expose] def regAuthKey (P : VADARPrimitives) (ident passphrase : List Bool) : List Bool :=
  P.hkdf (P.lookupKey ident passphrase) registryAuthInfo

/-- Keyed discovery identifier `DiscoveryID = HMAC(K_idx, ctx_did || Norm(I))`
(Eq. `eq:did`, `main.tex:335-339`). -/
@[expose] def discoveryId (P : VADARPrimitives) (ident passphrase : List Bool) : List Bool :=
  P.hmac (P.indexKey ident passphrase) (discoveryIdInput P.ctxDid (P.norm ident))

/-- If `hmac`, `hkdf`, and `argon2id` are injective in their first argument on the
Stage-A lookup path, then `discoveryId` is injective in the passphrase. -/
theorem discoveryId_injective_passphrase (P : VADARPrimitives) (ident : List Bool)
    (hhmac : Function.Injective (fun k => P.hmac k (discoveryIdInput P.ctxDid (P.norm ident))))
    (hhkdf : Function.Injective (fun ikm => P.hkdf ikm discoveryIndexInfo))
    (hargon : Function.Injective (fun pw => P.argon2id pw (P.lookupSalt ident) P.paramsLookup)) :
    Function.Injective (P.discoveryId ident) := by
  intro pw₁ pw₂ h
  exact hargon (hhkdf (hhmac h))

/-- Device-local sealing key `K_local = HKDF(PRF_Di(label), "acegf:local:seal")`
(Eq. `eq:klocal`, `main.tex:392-396`). -/
@[expose] def localSealingKey (P : VADARPrimitives) (prfOutput : List Bool) : List Bool :=
  P.hkdf prfOutput localSealInfo

/-- Construct the backup sealed artifact `SA2` sealing `rev` under `K_sa`
(Table `tab:sa2`, `main.tex:370-388`; Flow 1 step 6, `main.tex:502`). -/
@[expose] def sealBackupArtifact (P : VADARPrimitives) (passphrase rev : List Bool) (version : ℕ)
    (saltPw : List Bool) (paramsPw : Argon2Params) (aeadAlg nonce aad : List Bool) :
    BackupArtifact where
  version := version
  saltPw := saltPw
  paramsPw := paramsPw
  aeadAlg := aeadAlg
  nonce := nonce
  aad := aad
  ct := P.aead.enc (P.sealingKey passphrase saltPw paramsPw) nonce rev aad

/-- Decrypt a backup sealed artifact `SA2` using only `passphrase` and the parameters
embedded in `SA2` (Flow 2 steps 7–8, `main.tex:530-533`). -/
@[expose] def openBackupArtifact (P : VADARPrimitives) (passphrase : List Bool)
    (sa2 : BackupArtifact) : Option (List Bool) :=
  let kSa := P.sealingKey passphrase sa2.saltPw sa2.paramsPw
  P.aead.dec kSa sa2.nonce sa2.ct sa2.aad

/-- Artifact commitment `commit = H(SA2)` (Table `tab:record`, `main.tex:417`). -/
@[expose] def artifactCommit (P : VADARPrimitives) (sa2 : BackupArtifact) : List Bool :=
  P.hash (encBackupArtifact sa2)

/-- Construct a local artifact `SA1` / `SA3` sealed under a device-bound passkey PRF
(Section 7.2, `main.tex:390-400`). -/
@[expose] def sealLocalArtifact (P : VADARPrimitives) (devicePrf : List Bool → List Bool)
    (label aeadAlg nonce aad rev : List Bool) : LocalArtifact where
  label := label
  aeadAlg := aeadAlg
  nonce := nonce
  aad := aad
  ct := P.aead.enc (P.localSealingKey (devicePrf label)) nonce rev aad

/-- Unlock a local artifact `SA1` / `SA3` on the device providing `devicePrf`
(Flow 1 step 3, `main.tex:493`). -/
@[expose] def openLocalArtifact (P : VADARPrimitives) (devicePrf : List Bool → List Bool)
    (saLocal : LocalArtifact) : Option (List Bool) :=
  P.aead.dec (P.localSealingKey (devicePrf saLocal.label))
    saLocal.nonce saLocal.ct saLocal.aad

/-- Opening an honestly sealed `SA2` recovers `rev` directly from the passphrase alone. -/
theorem openBackupArtifact_sealBackupArtifact (P : VADARPrimitives)
    (passphrase rev : List Bool) (version : ℕ) (saltPw : List Bool)
    (paramsPw : Argon2Params) (aeadAlg nonce aad : List Bool) :
    P.openBackupArtifact passphrase
        (P.sealBackupArtifact passphrase rev version saltPw paramsPw aeadAlg nonce aad) =
      some rev := by
  exact P.aead.dec_enc _ _ _ _

/-- Opening an honestly sealed local artifact `SA1`/`SA3` on its bound device recovers `rev`. -/
theorem openLocalArtifact_sealLocalArtifact (P : VADARPrimitives)
    (devicePrf : List Bool → List Bool) (label aeadAlg nonce aad rev : List Bool) :
    P.openLocalArtifact devicePrf
        (P.sealLocalArtifact devicePrf label aeadAlg nonce aad rev) =
      some rev := by
  exact P.aead.dec_enc _ _ _ _

end VADARPrimitives

/-! ### Registry Records, Authorization Payloads, and State Machine -/

/-- Canonical authorization payload `DiscoveryID || cid || ver || commit` for registration and
update authorization (Eqs. `eq:auth-hmac` and `eq:auth-sig`, `main.tex:434-457`).
Tagged with leading bit `false` so write authorizations are disjoint from delete authorizations. -/
@[expose] def authMessage (did cid : List Bool) (ver : ℕ) (commit : List Bool) : List Bool :=
  encPair encBool (encPair encBits (encPair encBits (encPair encNat encBits)))
    (false, did, cid, ver, commit)

/-- `authMessage` encodes `(false, did, cid, ver, commit)` via framed pairs. -/
theorem authMessage_eq_encPair (did cid : List Bool) (ver : ℕ) (commit : List Bool) :
    authMessage did cid ver commit =
      encPair encBool (encPair encBits (encPair encBits (encPair encNat encBits)))
        (false, did, cid, ver, commit) := rfl

/-- Canonical authorization payload for deleting or tombstoning `did` at version `ver`
(with optional migration redirect target `redirect`, Flow 3 Case 2, `main.tex:562-564`).
Tagged with leading bit `true` so delete authorizations never collide with write authorizations. -/
@[expose] def deleteMessage (did : List Bool) (ver : ℕ) (redirect : Option (List Bool)) :
    List Bool :=
  encPair encBool (encPair encBits (encPair encNat (encOption encBits)))
    (true, did, ver, redirect)

/-- `deleteMessage` encodes `(true, did, ver, redirect)` via framed pairs. -/
theorem deleteMessage_eq_encPair (did : List Bool) (ver : ℕ) (redirect : Option (List Bool)) :
    deleteMessage did ver redirect =
      encPair encBool (encPair encBits (encPair encNat (encOption encBits)))
        (true, did, ver, redirect) := rfl

/-- `authMessage` is injective in all four components `(did, cid, ver, commit)`. -/
theorem authMessage_injective {did₁ cid₁ commit₁ did₂ cid₂ commit₂ : List Bool} {ver₁ ver₂ : ℕ}
    (h : authMessage did₁ cid₁ ver₁ commit₁ = authMessage did₂ cid₂ ver₂ commit₂) :
    did₁ = did₂ ∧ cid₁ = cid₂ ∧ ver₁ = ver₂ ∧ commit₁ = commit₂ := by
  have hp := (encPair encBool (encPair encBits (encPair encBits
    (encPair encNat encBits)))).injective h
  simp only [Prod.mk.injEq, true_and] at hp
  exact hp

/-- `deleteMessage` is injective in `(did, ver, redirect)`. -/
theorem deleteMessage_injective {did₁ did₂ : List Bool} {ver₁ ver₂ : ℕ}
    {r₁ r₂ : Option (List Bool)}
    (h : deleteMessage did₁ ver₁ r₁ = deleteMessage did₂ ver₂ r₂) :
    did₁ = did₂ ∧ ver₁ = ver₂ ∧ r₁ = r₂ := by
  have hp := (encPair encBool (encPair encBits (encPair encNat (encOption encBits)))).injective h
  simp only [Prod.mk.injEq, true_and] at hp
  exact hp

/-- Write authorization messages and delete/tombstone authorization messages never collide. -/
theorem authMessage_ne_deleteMessage (did₁ cid commit did₂ : List Bool) (ver₁ ver₂ : ℕ)
    (redirect : Option (List Bool)) :
    authMessage did₁ cid ver₁ commit ≠ deleteMessage did₂ ver₂ redirect := by
  intro h
  have htag := congrArg unframe h
  simp only [authMessage, deleteMessage, unframe_encPair, encBool_apply,
    List.cons.injEq, and_true] at htag
  exact Bool.false_ne_true htag

/-- Option A HMAC authorization tag `HMAC(K_reg, DiscoveryID || cid || ver || commit)`
(Eq. `eq:auth-hmac`, `main.tex:434-439`). -/
def hmacAuth (hmac : List Bool → List Bool → List Bool)
    (kReg did cid : List Bool) (ver : ℕ) (commit : List Bool) : List Bool :=
  hmac kReg (authMessage did cid ver commit)

/-- Public registry record stored at a discovery identifier key (Table `tab:record`,
`main.tex:409-424`; Flow 3 Case 2 tombstone/redirect metadata, `main.tex:562-564`). -/
@[ext] structure RegistryRecord where
  /-- Content identifier `cid` of `SA2` in decentralized storage. -/
  cid : List Bool
  /-- Monotonic version counter `ver` (starting at `1` on registration). -/
  ver : ℕ
  /-- Artifact commitment `commit = H(SA2)`. -/
  commit : List Bool
  /-- Owner verification key `pk_owner` atomically bound at first registration. -/
  pkOwner : List Bool
  /-- Update authorization proof `auth` (signature in Option B, HMAC/proof in Option A). -/
  auth : List Bool
  /-- Tombstone flag set during Flow 3 Case 2 key migration (`main.tex:562`). -/
  tombstoned : Bool := false
  /-- Optional redirect pointer to the rotated `DiscoveryID'` (`main.tex:563`). -/
  redirect : Option (List Bool) := none
deriving DecidableEq

/-- State-changing registry operation submitted by a client or adversary
(Section 8, `main.tex:448-480`; Definition 2, `main.tex:609-613`). -/
inductive RegistryOp where
  /-- Atomic initialize-if-empty registration binding `(did, pkOwner)` at version `1`. -/
  | create (did cid commit pkOwner auth : List Bool)
  /-- Authorized monotonic-version update on an existing non-tombstoned entry. -/
  | update (did cid : List Bool) (ver : ℕ) (commit auth : List Bool)
  /-- Authorized delete / tombstone (with optional redirect) on an existing entry. -/
  | delete (did : List Bool) (ver : ℕ) (redirect : Option (List Bool)) (auth : List Bool)
deriving DecidableEq

namespace RegistryOp

/-- Discovery identifier targeted by a registry operation. -/
@[expose] def targetDid : RegistryOp → List Bool
  | create did _ _ _ _ => did
  | update did _ _ _ _ => did
  | delete did _ _ _ => did

@[simp] theorem targetDid_create (did cid commit pkOwner auth : List Bool) :
    (create did cid commit pkOwner auth).targetDid = did := rfl
@[simp] theorem targetDid_update (did cid : List Bool) (ver : ℕ) (commit auth : List Bool) :
    (update did cid ver commit auth).targetDid = did := rfl
@[simp] theorem targetDid_delete (did : List Bool) (ver : ℕ) (redirect : Option (List Bool))
    (auth : List Bool) : (delete did ver redirect auth).targetDid = did := rfl

/-- Authorization payload checked by the registry verifier for a registry operation. -/
@[expose] def authPayload : RegistryOp → List Bool
  | create did cid commit _ _ => authMessage did cid 1 commit
  | update did cid ver commit _ => authMessage did cid ver commit
  | delete did ver redirect _ => deleteMessage did ver redirect

@[simp] theorem authPayload_create (did cid commit pkOwner auth : List Bool) :
    (create did cid commit pkOwner auth).authPayload = authMessage did cid 1 commit := rfl
@[simp] theorem authPayload_update (did cid : List Bool) (ver : ℕ) (commit auth : List Bool) :
    (update did cid ver commit auth).authPayload = authMessage did cid ver commit := rfl
@[simp] theorem authPayload_delete (did : List Bool) (ver : ℕ) (redirect : Option (List Bool))
    (auth : List Bool) :
    (delete did ver redirect auth).authPayload = deleteMessage did ver redirect := rfl

/-- Authorization proof (signature or tag) carried by a registry operation. -/
@[expose] def authProof : RegistryOp → List Bool
  | create _ _ _ _ auth => auth
  | update _ _ _ _ auth => auth
  | delete _ _ _ auth => auth

@[simp] theorem authProof_create (did cid commit pkOwner auth : List Bool) :
    (create did cid commit pkOwner auth).authProof = auth := rfl
@[simp] theorem authProof_update (did cid : List Bool) (ver : ℕ) (commit auth : List Bool) :
    (update did cid ver commit auth).authProof = auth := rfl
@[simp] theorem authProof_delete (did : List Bool) (ver : ℕ) (redirect : Option (List Bool))
    (auth : List Bool) : (delete did ver redirect auth).authProof = auth := rfl

/-- Version counter carried by a registry operation (`1` for `create`). -/
@[expose] def version : RegistryOp → ℕ
  | create _ _ _ _ _ => 1
  | update _ _ ver _ _ => ver
  | delete _ ver _ _ => ver

@[simp] theorem version_create (did cid commit pkOwner auth : List Bool) :
    (create did cid commit pkOwner auth).version = 1 := rfl
@[simp] theorem version_update (did cid : List Bool) (ver : ℕ) (commit auth : List Bool) :
    (update did cid ver commit auth).version = ver := rfl
@[simp] theorem version_delete (did : List Bool) (ver : ℕ) (redirect : Option (List Bool))
    (auth : List Bool) : (delete did ver redirect auth).version = ver := rfl

end RegistryOp

/-- Framed tuple encoding underlying `encodeRegistryOp`.
Tag `0` = `create`, tag `1` = `update`, tag `2` = `delete`. -/
@[expose] def encRegistryOpTuple :
    (ℕ × List Bool × List Bool × ℕ × List Bool × List Bool × List Bool × Option (List Bool)) ↪
      List Bool :=
  encPair encNat (encPair encBits (encPair encBits (encPair encNat
    (encPair encBits (encPair encBits (encPair encBits (encOption encBits)))))))

/-- `encRegistryOpTuple` applies the nested framed-pair encoder to an 8-tuple. -/
theorem encRegistryOpTuple_apply
    (t : ℕ × List Bool × List Bool × ℕ × List Bool × List Bool × List Bool × Option (List Bool)) :
    encRegistryOpTuple t =
      encPair encNat (encPair encBits (encPair encBits (encPair encNat
        (encPair encBits (encPair encBits (encPair encBits (encOption encBits))))))) t := rfl

/-- Encode a `RegistryOp` into a bit string for oracle queries. -/
@[expose] def encodeRegistryOp : RegistryOp → List Bool
  | .create did cid commit pkOwner auth =>
      encRegistryOpTuple (0, did, cid, 1, commit, pkOwner, auth, none)
  | .update did cid ver commit auth =>
      encRegistryOpTuple (1, did, cid, ver, commit, [], auth, none)
  | .delete did ver redirect auth =>
      encRegistryOpTuple (2, did, [], ver, [], [], auth, redirect)

/-- Total polynomial-time decoder for `encRegistryOpTuple`. -/
@[expose] def decRegistryOpTuple : Decoder encRegistryOpTuple :=
  Decoder.pair Decoder.nat (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits
    (Decoder.pair Decoder.nat (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits
      (Decoder.pair Decoder.bits (Decoder.option Decoder.bits)))))))

/-- Total polynomial-time decoder for `RegistryOp` from an arbitrary bit word. -/
@[expose] def decodeRegistryOp (w : List Bool) : RegistryOp :=
  let (tag, did, cid, ver, commit, pkOwner, auth, redirect) := decRegistryOpTuple.decode w
  if tag == 0 then .create did cid commit pkOwner auth
  else if tag == 1 then .update did cid ver commit auth
  else .delete did ver redirect auth

/-- Branching characterization of `decodeRegistryOp` in terms of `decRegistryOpTuple.decode`. -/
theorem decodeRegistryOp_eq (w : List Bool) :
    decodeRegistryOp w =
      let (tag, did, cid, ver, commit, pkOwner, auth, redirect) := decRegistryOpTuple.decode w
      if tag == 0 then .create did cid commit pkOwner auth
      else if tag == 1 then .update did cid ver commit auth
      else .delete did ver redirect auth := rfl

/-- `decodeRegistryOp` is a left inverse of `encodeRegistryOp`. -/
theorem decodeRegistryOp_encodeRegistryOp (op : RegistryOp) :
    decodeRegistryOp (encodeRegistryOp op) = op := by
  cases op <;> simp only [decodeRegistryOp, encodeRegistryOp, decRegistryOpTuple.decode_enc] <;> rfl

/-- Computable finite-map representation of the public registry state
mapping each registered `DiscoveryID` to its latest `RegistryRecord`. -/
abbrev RegistryState := List (List Bool × RegistryRecord)

/-- Lookup the latest record for `did` in `state`. -/
@[expose] def registryLookup (state : RegistryState) (did : List Bool) : Option RegistryRecord :=
  state.lookup did

/-- Empty registry contains no record for any discovery identifier. -/
@[simp] theorem registryLookup_nil (did : List Bool) : registryLookup [] did = none := rfl

/-- Looking up `did` in a prepended registry state checks the head key first. -/
theorem registryLookup_cons (k : List Bool) (v : RegistryRecord) (rest : RegistryState)
    (did : List Bool) :
    registryLookup ((k, v) :: rest) did = if did == k then some v else registryLookup rest did := by
  simp only [registryLookup, List.lookup]
  cases did == k <;> rfl

/-- Looking up `did` in `registryLookup` agrees with `List.lookup`. -/
theorem registryLookup_eq_lookup (state : RegistryState) (did : List Bool) :
    registryLookup state did = state.lookup did := rfl

/-- Set or overwrite the entry for `did` in `state` by prepending `(did, rec)`. -/
@[expose] def registrySet (state : RegistryState) (did : List Bool) (rec : RegistryRecord) :
    RegistryState :=
  (did, rec) :: state

/-- `registrySet` prepends `(did, rec)` to the registry log. -/
theorem registrySet_eq_cons (state : RegistryState) (did : List Bool) (rec : RegistryRecord) :
    registrySet state did rec = (did, rec) :: state := rfl

@[simp]
theorem registryLookup_registrySet_self (state : RegistryState) (did : List Bool)
    (rec : RegistryRecord) :
    registryLookup (registrySet state did rec) did = some rec := by
  simp [registryLookup, registrySet]

theorem registryLookup_registrySet_of_ne (state : RegistryState) {did₁ did₂ : List Bool}
    (h : did₁ ≠ did₂) (rec : RegistryRecord) :
    registryLookup (registrySet state did₁ rec) did₂ = registryLookup state did₂ := by
  simp [registryLookup, registrySet, List.lookup, beq_false_of_ne h.symm]

/-- Execute one registry operation under verifier `verify (pk msg auth : List Bool) : Bool`,
enforcing:
1. **Atomic initialize-if-empty** on `create` (`state` must have no record at `did`,
   `ver = 1`, and `verify pkOwner (authMessage did cid 1 commit) auth = true`).
2. **Strict per-key version monotonicity** (`old.ver < ver`) and owner authorization
   under `old.pkOwner` on `update` and `delete`.

Returns `(accepted, nextState)`. -/
@[expose] def applyRegistryOp (verify : List Bool → List Bool → List Bool → Bool)
    (state : RegistryState) (op : RegistryOp) : Bool × RegistryState :=
  match op with
  | .create did cid commit pkOwner auth =>
      match registryLookup state did with
      | none =>
          if verify pkOwner (authMessage did cid 1 commit) auth then
            (true, registrySet state did
              { cid := cid, ver := 1, commit := commit, pkOwner := pkOwner, auth := auth })
          else
            (false, state)
      | some _ => (false, state)
  | .update did cid ver commit auth =>
      match registryLookup state did with
      | some old =>
          if !old.tombstoned && decide (old.ver < ver) &&
              verify old.pkOwner (authMessage did cid ver commit) auth then
            (true, registrySet state did
              { cid := cid, ver := ver, commit := commit, pkOwner := old.pkOwner, auth := auth,
                tombstoned := false, redirect := none })
          else
            (false, state)
      | none => (false, state)
  | .delete did ver redirect auth =>
      match registryLookup state did with
      | some old =>
          if decide (old.ver < ver) &&
              verify old.pkOwner (deleteMessage did ver redirect) auth then
            (true, registrySet state did
              { cid := old.cid, ver := ver, commit := old.commit, pkOwner := old.pkOwner,
                auth := auth, tombstoned := true, redirect := redirect })
          else
            (false, state)
      | none => (false, state)

/-- Semantics of `applyRegistryOp` on a `create` operation. -/
theorem applyRegistryOp_create (verify : List Bool → List Bool → List Bool → Bool)
    (state : RegistryState) (did cid commit pkOwner auth : List Bool) :
    applyRegistryOp verify state (.create did cid commit pkOwner auth) =
      match registryLookup state did with
      | none =>
          if verify pkOwner (authMessage did cid 1 commit) auth then
            (true, registrySet state did
              { cid := cid, ver := 1, commit := commit, pkOwner := pkOwner, auth := auth })
          else
            (false, state)
      | some _ => (false, state) := rfl

/-- Semantics of `applyRegistryOp` on an `update` operation. -/
theorem applyRegistryOp_update (verify : List Bool → List Bool → List Bool → Bool)
    (state : RegistryState) (did cid : List Bool) (ver : ℕ) (commit auth : List Bool) :
    applyRegistryOp verify state (.update did cid ver commit auth) =
      match registryLookup state did with
      | some old =>
          if !old.tombstoned && decide (old.ver < ver) &&
              verify old.pkOwner (authMessage did cid ver commit) auth then
            (true, registrySet state did
              { cid := cid, ver := ver, commit := commit, pkOwner := old.pkOwner, auth := auth,
                tombstoned := false, redirect := none })
          else
            (false, state)
      | none => (false, state) := rfl

/-- Semantics of `applyRegistryOp` on a `delete` operation. -/
theorem applyRegistryOp_delete (verify : List Bool → List Bool → List Bool → Bool)
    (state : RegistryState) (did : List Bool) (ver : ℕ) (redirect : Option (List Bool))
    (auth : List Bool) :
    applyRegistryOp verify state (.delete did ver redirect auth) =
      match registryLookup state did with
      | some old =>
          if decide (old.ver < ver) &&
              verify old.pkOwner (deleteMessage did ver redirect) auth then
            (true, registrySet state did
              { cid := old.cid, ver := ver, commit := old.commit, pkOwner := old.pkOwner,
                auth := auth, tombstoned := true, redirect := redirect })
          else
            (false, state)
      | none => (false, state) := rfl

/-- Rejected operations leave the registry state unchanged. -/
theorem applyRegistryOp_snd_of_false {verify : List Bool → List Bool → List Bool → Bool}
    {state : RegistryState} {op : RegistryOp}
    (h : (applyRegistryOp verify state op).1 = false) :
    (applyRegistryOp verify state op).2 = state := by
  cases op with
  | create did cid commit pkOwner auth =>
      simp only [applyRegistryOp] at h ⊢
      cases hlook : registryLookup state did with
      | none =>
          rw [hlook] at h
          by_cases hv : verify pkOwner (authMessage did cid 1 commit) auth = true
          · simp [hv] at h
          · simp [hv]
      | some _ => rfl
  | update did cid ver commit auth =>
      simp only [applyRegistryOp] at h ⊢
      cases hlook : registryLookup state did with
      | none => rfl
      | some old =>
          rw [hlook] at h
          by_cases hv : (!old.tombstoned && decide (old.ver < ver) &&
              verify old.pkOwner (authMessage did cid ver commit) auth) = true
          · simp [hv] at h
          · simp [hv]
  | delete did ver redirect auth =>
      simp only [applyRegistryOp] at h ⊢
      cases hlook : registryLookup state did with
      | none => rfl
      | some old =>
          rw [hlook] at h
          by_cases hv : (decide (old.ver < ver) &&
              verify old.pkOwner (deleteMessage did ver redirect) auth) = true
          · simp [hv] at h
          · simp [hv]

/-- An operation targeting `did₁` never modifies the registry entry of any distinct `did₂ ≠ did₁`.
-/
theorem registryLookup_applyRegistryOp_of_ne (verify : List Bool → List Bool → List Bool → Bool)
    (state : RegistryState) (op : RegistryOp) {did : List Bool} (hne : op.targetDid ≠ did) :
    registryLookup (applyRegistryOp verify state op).2 did = registryLookup state did := by
  cases op with
  | create d cid commit pkOwner auth =>
      simp only [RegistryOp.targetDid] at hne
      simp only [applyRegistryOp]
      cases hlook : registryLookup state d with
      | none =>
          dsimp only
          split_ifs
          · exact registryLookup_registrySet_of_ne state hne _
          · rfl
      | some _ => rfl
  | update d cid ver commit auth =>
      simp only [RegistryOp.targetDid] at hne
      simp only [applyRegistryOp]
      cases hlook : registryLookup state d with
      | none => rfl
      | some old =>
          dsimp only
          split_ifs
          · exact registryLookup_registrySet_of_ne state hne _
          · rfl
  | delete d ver redirect auth =>
      simp only [RegistryOp.targetDid] at hne
      simp only [applyRegistryOp]
      cases hlook : registryLookup state d with
      | none => rfl
      | some old =>
          dsimp only
          split_ifs
          · exact registryLookup_registrySet_of_ne state hne _
          · rfl

/-- Atomic initialize-if-empty invariant: `create` is always rejected if `did` is already bound
(Section 8.2, `main.tex:449-450`; Definition 2, `main.tex:604-608`). -/
theorem registry_reject_overwrite (verify : List Bool → List Bool → List Bool → Bool)
    (state : RegistryState) {did : List Bool} {old : RegistryRecord}
    (hreg : registryLookup state did = some old) (cid commit pkOwner auth : List Bool) :
    applyRegistryOp verify state (.create did cid commit pkOwner auth) = (false, state) := by
  simp [applyRegistryOp, hreg]

/-- Strict version monotonicity invariant: any update with `ver ≤ old.ver` is rejected
(Section 8.3, `main.tex:477-480`). -/
theorem registry_reject_rollback (verify : List Bool → List Bool → List Bool → Bool)
    (state : RegistryState) {did : List Bool} {old : RegistryRecord}
    (hreg : registryLookup state did = some old) (cid : List Bool) {ver : ℕ}
    (hle : ver ≤ old.ver) (commit auth : List Bool) :
    applyRegistryOp verify state (.update did cid ver commit auth) = (false, state) := by
  have hnotlt : ¬ old.ver < ver := Nat.not_lt.mpr hle
  simp [applyRegistryOp, hreg, hnotlt]

/-- Owner-key immutability: once `did` is registered with `old.pkOwner`, no registry operation
can remove the entry or change `pkOwner`, and the version counter never decreases. -/
theorem registry_owner_immutable_and_ver_monotone
    (verify : List Bool → List Bool → List Bool → Bool)
    (state : RegistryState) {did : List Bool} {old : RegistryRecord}
    (hreg : registryLookup state did = some old) (op : RegistryOp) :
    ∃ nextRec : RegistryRecord,
      registryLookup (applyRegistryOp verify state op).2 did = some nextRec ∧
      nextRec.pkOwner = old.pkOwner ∧ old.ver ≤ nextRec.ver := by
  by_cases htarget : op.targetDid = did
  · cases op with
    | create d cid commit pkOwner auth =>
        simp only [RegistryOp.targetDid] at htarget
        subst htarget
        exact ⟨old, by simp [applyRegistryOp, hreg], rfl, le_rfl⟩
    | update d cid ver commit auth =>
        simp only [RegistryOp.targetDid] at htarget
        subst htarget
        simp only [applyRegistryOp, hreg]
        by_cases hv : (!old.tombstoned && decide (old.ver < ver) &&
            verify old.pkOwner (authMessage d cid ver commit) auth) = true
        · simp only [hv, ↓reduceIte, registryLookup_registrySet_self]
          have hlt : old.ver < ver := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
            exact hv.1.2
          exact ⟨_, rfl, rfl, Nat.le_of_lt hlt⟩
        · simp only [hv, Bool.false_eq_true, ↓reduceIte, hreg]
          exact ⟨old, rfl, rfl, le_rfl⟩
    | delete d ver redirect auth =>
        simp only [RegistryOp.targetDid] at htarget
        subst htarget
        simp only [applyRegistryOp, hreg]
        by_cases hv : (decide (old.ver < ver) &&
            verify old.pkOwner (deleteMessage d ver redirect) auth) = true
        · simp only [hv, ↓reduceIte, registryLookup_registrySet_self]
          have hlt : old.ver < ver := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
            exact hv.1
          exact ⟨_, rfl, rfl, Nat.le_of_lt hlt⟩
        · simp only [hv, Bool.false_eq_true, ↓reduceIte, hreg]
          exact ⟨old, rfl, rfl, le_rfl⟩
  · rw [registryLookup_applyRegistryOp_of_ne verify state op htarget, hreg]
    exact ⟨old, rfl, rfl, le_rfl⟩

/-- Any accepted operation on an already-registered `did` must be an `update` or `delete`
with strictly greater version `old.ver < op.version` and valid authorization under `old.pkOwner`.
This is the core structural link connecting `G_map` to EUF-CMA forgery. -/
theorem registry_accept_registered_implies_valid_auth
    (verify : List Bool → List Bool → List Bool → Bool)
    (state : RegistryState) {did : List Bool} {old : RegistryRecord}
    (hreg : registryLookup state did = some old) {op : RegistryOp}
    (htarget : op.targetDid = did)
    (hacc : (applyRegistryOp verify state op).1 = true) :
    old.ver < op.version ∧ verify old.pkOwner op.authPayload op.authProof = true := by
  cases op with
  | create d cid commit pkOwner auth =>
      simp only [RegistryOp.targetDid] at htarget
      subst htarget
      simp [applyRegistryOp, hreg] at hacc
  | update d cid ver commit auth =>
      simp only [RegistryOp.targetDid] at htarget
      subst htarget
      simp only [applyRegistryOp, hreg] at hacc
      split_ifs at hacc with hv
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
      exact ⟨hv.1.2, hv.2⟩
  | delete d ver redirect auth =>
      simp only [RegistryOp.targetDid] at htarget
      subst htarget
      simp only [applyRegistryOp, hreg] at hacc
      split_ifs at hacc with hv
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
      exact ⟨hv.1, hv.2⟩

/-- Apply a list of registry operations sequentially. -/
@[expose] def applyRegistryOps (verify : List Bool → List Bool → List Bool → Bool)
    (state : RegistryState) : List RegistryOp → RegistryState
  | [] => state
  | op :: ops => applyRegistryOps verify (applyRegistryOp verify state op).2 ops

/-- Owner-key immutability and version monotonicity across arbitrary sequences of operations. -/
theorem registry_owner_immutable (verify : List Bool → List Bool → List Bool → Bool)
    (state : RegistryState) (ops : List RegistryOp) {did : List Bool} {old : RegistryRecord}
    (hreg : registryLookup state did = some old) :
    ∃ finalRec : RegistryRecord,
      registryLookup (applyRegistryOps verify state ops) did = some finalRec ∧
      finalRec.pkOwner = old.pkOwner ∧ old.ver ≤ finalRec.ver := by
  induction ops generalizing state old with
  | nil => exact ⟨old, hreg, rfl, le_rfl⟩
  | cons op rest ih =>
      obtain ⟨mid, hmid, hpk, hver⟩ :=
        registry_owner_immutable_and_ver_monotone verify state hreg op
      obtain ⟨fin, hfin, hpk', hver'⟩ := ih (applyRegistryOp verify state op).2 hmid
      exact ⟨fin, hfin, hpk'.trans hpk, hver.trans hver'⟩

/-- If no operation targeting `did` is accepted across a sequence of operations, the record
at `did` remains completely unchanged. -/
theorem registryLookup_applyRegistryOps_eq_of_none_accepted
    (verify : List Bool → List Bool → List Bool → Bool)
    (state : RegistryState) (ops : List RegistryOp) (did : List Bool)
    (hnone : ∀ op ∈ ops, op.targetDid = did →
      ∀ s, (applyRegistryOp verify s op).1 = true → False) :
    registryLookup (applyRegistryOps verify state ops) did = registryLookup state did := by
  induction ops generalizing state with
  | nil => rfl
  | cons op rest ih =>
      have hrest : ∀ op' ∈ rest, op'.targetDid = did →
          ∀ s, (applyRegistryOp verify s op').1 = true → False :=
        fun op' hm => hnone op' (List.mem_cons_of_mem op hm)
      rw [applyRegistryOps, ih (applyRegistryOp verify state op).2 hrest]
      by_cases ht : op.targetDid = did
      · cases hacc : (applyRegistryOp verify state op).1
        · rw [applyRegistryOp_snd_of_false hacc]
        · exact False.elim (hnone op List.mem_cons_self ht state hacc)
      · exact registryLookup_applyRegistryOp_of_ne verify state op ht

/-! ### Decentralized Storage, Protocol Flows 1–3, and Corollary 1 (Recoverability — G1) -/

/-- Decentralized content-addressed storage mapping `CID` to `BackupArtifact` (`SA2`)
(Section 2.1, `main.tex:154-155`). -/
abbrev DecentralizedStorage := List Bool → Option BackupArtifact

/-- Upload an artifact to decentralized storage under content identifier `cid`. -/
@[expose] def storagePut (store : DecentralizedStorage) (cid : List Bool) (sa2 : BackupArtifact) :
    DecentralizedStorage :=
  fun c => if c = cid then some sa2 else store c

@[simp]
theorem storagePut_self (store : DecentralizedStorage) (cid : List Bool) (sa2 : BackupArtifact) :
    storagePut store cid sa2 cid = some sa2 := by
  simp [storagePut]

/-- Result of Flow 1 (Initial Registration, Section 9.1, `main.tex:486-512`). -/
structure RegistrationOutcome where
  /-- Keyed discovery identifier `DiscoveryID`. -/
  did : List Bool
  /-- Constructed backup artifact `SA2`. -/
  sa2 : BackupArtifact
  /-- Artifact commitment `H(SA2)`. -/
  commit : List Bool
  /-- Whether the registry accepted the initial registration. -/
  accepted : Bool
  /-- Updated decentralized storage containing `SA2` at `cid`. -/
  storage : DecentralizedStorage
  /-- Updated public registry state. -/
  registry : RegistryState

/-- Flow 1: Initial Registration on device `D1` (Section 9.1, `main.tex:486-512`).
Unlocks `REV`, derives `K_lookup`, `K_idx`, `K_sealroot`, `K_sa`, seals `SA2`, uploads `SA2`
at `cid`, computes `DiscoveryID` and `commit = H(SA2)`, and writes the version-1 record
atomically binding `pkOwner`. -/
@[expose] def registerFlow1 (P : VADARPrimitives)
    (verify : List Bool → List Bool → List Bool → Bool)
    (store : DecentralizedStorage) (reg : RegistryState)
    (ident passphrase rev : List Bool) (artifactVer : ℕ) (saltPw : List Bool)
    (paramsPw : Argon2Params) (aeadAlg nonce aad cid pkOwner auth : List Bool) :
    RegistrationOutcome :=
  let sa2 := P.sealBackupArtifact passphrase rev artifactVer saltPw paramsPw aeadAlg nonce aad
  let commit := P.artifactCommit sa2
  let did := P.discoveryId ident passphrase
  let store' := storagePut store cid sa2
  let (acc, reg') := applyRegistryOp verify reg (.create did cid commit pkOwner auth)
  { did := did, sa2 := sa2, commit := commit, accepted := acc, storage := store', registry := reg' }

/-- Flow 2: Cross-Device Recovery on a new device `D2` (Section 9.2, `main.tex:514-539`).
Depends **only** on `(ident, passphrase)` and public infrastructure `(reg, store)` — no
device-bound PRF (`PRF_D1`) or local artifact (`SA1`) is taken as input (Goal G5). -/
@[expose] def recoverFlow2 (P : VADARPrimitives) (store : DecentralizedStorage)
    (reg : RegistryState) (ident passphrase : List Bool) : Option (List Bool) :=
  let did := P.discoveryId ident passphrase
  match registryLookup reg did with
  | none => none
  | some rec =>
      if rec.tombstoned then
        none
      else
        match store rec.cid with
        | none => none
        | some sa2 =>
            if P.artifactCommit sa2 == rec.commit then
              P.openBackupArtifact passphrase sa2
            else
              none

/-- Flow 2 returns `none` when no registry entry exists for `P.discoveryId ident passphrase`. -/
theorem recoverFlow2_eq_none_of_lookup_none (P : VADARPrimitives) (store : DecentralizedStorage)
    (reg : RegistryState) (ident passphrase : List Bool)
    (h : registryLookup reg (P.discoveryId ident passphrase) = none) :
    recoverFlow2 P store reg ident passphrase = none := by
  simp [recoverFlow2, h]

/-- **Corollary 1 (Recoverability — G1)** (`main.tex:772-779`).
After Flow 1 registers a wallet with valid authorization on an unused discovery key `did`,
any new device holding only `(ident, passphrase)` and reading the resulting public registry
and storage executes Flow 2 (`recoverFlow2`) and recovers `some rev`, without requiring any
device-bound secret (satisfying both G1 and G5). -/
theorem corollary_recoverability (P : VADARPrimitives)
    (verify : List Bool → List Bool → List Bool → Bool)
    (store : DecentralizedStorage) (reg : RegistryState)
    (ident passphrase rev : List Bool) (artifactVer : ℕ) (saltPw : List Bool)
    (paramsPw : Argon2Params) (aeadAlg nonce aad cid pkOwner auth : List Bool)
    (hfresh : registryLookup reg (P.discoveryId ident passphrase) = none)
    (hauth :
      let sa2 := P.sealBackupArtifact passphrase rev artifactVer saltPw paramsPw aeadAlg nonce aad
      verify pkOwner
        (authMessage (P.discoveryId ident passphrase) cid 1 (P.artifactCommit sa2)) auth = true) :
    let out := registerFlow1 P verify store reg ident passphrase rev artifactVer saltPw paramsPw
      aeadAlg nonce aad cid pkOwner auth
    out.accepted = true ∧ recoverFlow2 P out.storage out.registry ident passphrase = some rev := by
  dsimp only [registerFlow1, recoverFlow2]
  have hacc :
      applyRegistryOp verify reg
        (.create (P.discoveryId ident passphrase) cid
          (P.artifactCommit
            (P.sealBackupArtifact passphrase rev artifactVer saltPw paramsPw aeadAlg nonce aad))
          pkOwner auth) =
      (true, registrySet reg (P.discoveryId ident passphrase)
        { cid := cid
          ver := 1
          commit := P.artifactCommit
            (P.sealBackupArtifact passphrase rev artifactVer saltPw paramsPw aeadAlg nonce aad)
          pkOwner := pkOwner
          auth := auth }) := by
    simp [applyRegistryOp, hfresh, hauth]
  rw [hacc]
  refine ⟨rfl, ?_⟩
  simp only [registryLookup_registrySet_self, Bool.false_eq_true, ↓reduceIte, storagePut_self,
    beq_self_eq_true, VADARPrimitives.openBackupArtifact_sealBackupArtifact]

/-- Flow 3 (Case 1: unchanged passphrase `P' = P`, Section 9.3, `main.tex:556-558`).
Seals a fresh `SA2'` under the same passphrase `P` with fresh `saltPw'`, uploads to `cid'`,
and submits an authorized update on the same `DiscoveryID` incrementing `ver`. -/
@[expose] def updateFlow3SamePassphrase (P : VADARPrimitives)
    (verify : List Bool → List Bool → List Bool → Bool)
    (store : DecentralizedStorage) (reg : RegistryState)
    (ident passphrase rev : List Bool) (artifactVer : ℕ) (saltPw' : List Bool)
    (paramsPw' : Argon2Params) (aeadAlg nonce' aad' cid' : List Bool)
    (newVer : ℕ) (auth' : List Bool) : RegistrationOutcome :=
  let sa2' := P.sealBackupArtifact passphrase rev artifactVer saltPw' paramsPw' aeadAlg nonce' aad'
  let commit' := P.artifactCommit sa2'
  let did := P.discoveryId ident passphrase
  let store' := storagePut store cid' sa2'
  let (acc, reg') := applyRegistryOp verify reg (.update did cid' newVer commit' auth')
  { did := did, sa2 := sa2', commit := commit', accepted := acc, storage := store',
    registry := reg' }

/-- Flow 3 Case 1 preserves cross-device recoverability under `(ident, passphrase)` whenever
`old.ver < newVer` and the update carries valid owner authorization. -/
theorem recoverability_after_same_passphrase_update (P : VADARPrimitives)
    (verify : List Bool → List Bool → List Bool → Bool)
    (store : DecentralizedStorage) (reg : RegistryState)
    (ident passphrase rev : List Bool) (artifactVer : ℕ) (saltPw' : List Bool)
    (paramsPw' : Argon2Params) (aeadAlg nonce' aad' cid' : List Bool)
    (newVer : ℕ) (auth' : List Bool) {old : RegistryRecord}
    (hreg : registryLookup reg (P.discoveryId ident passphrase) = some old)
    (hactive : old.tombstoned = false)
    (hver : old.ver < newVer)
    (hauth :
      let sa2' := P.sealBackupArtifact passphrase rev artifactVer saltPw' paramsPw'
        aeadAlg nonce' aad'
      verify old.pkOwner
        (authMessage (P.discoveryId ident passphrase) cid' newVer (P.artifactCommit sa2'))
        auth' = true) :
    let out := updateFlow3SamePassphrase P verify store reg ident passphrase rev artifactVer
      saltPw' paramsPw' aeadAlg nonce' aad' cid' newVer auth'
    out.accepted = true ∧ recoverFlow2 P out.storage out.registry ident passphrase = some rev := by
  dsimp only [updateFlow3SamePassphrase, recoverFlow2]
  have hacc :
      applyRegistryOp verify reg
        (.update (P.discoveryId ident passphrase) cid' newVer
          (P.artifactCommit
            (P.sealBackupArtifact passphrase rev artifactVer saltPw' paramsPw'
              aeadAlg nonce' aad'))
          auth') =
      (true, registrySet reg (P.discoveryId ident passphrase)
        { cid := cid'
          ver := newVer
          commit := P.artifactCommit
            (P.sealBackupArtifact passphrase rev artifactVer saltPw' paramsPw'
              aeadAlg nonce' aad')
          pkOwner := old.pkOwner
          auth := auth'
          tombstoned := false
          redirect := none }) := by
    simp [applyRegistryOp, hreg, hactive, hver, hauth]
  rw [hacc]
  refine ⟨rfl, ?_⟩
  simp only [registryLookup_registrySet_self, Bool.false_eq_true, ↓reduceIte, storagePut_self,
    beq_self_eq_true, VADARPrimitives.openBackupArtifact_sealBackupArtifact]

/-- Flow 3 (Case 2: rotated passphrase `P' ≠ P`, Section 9.3, `main.tex:559-565`).
Registers a new entry at `DiscoveryID'` (version `1`) under `(ident, passphrase')` and
tombstones the prior `DiscoveryID` entry (with optional redirect pointer). -/
@[expose] def updateFlow3RotatePassphrase (P : VADARPrimitives)
    (verify : List Bool → List Bool → List Bool → Bool)
    (store : DecentralizedStorage) (reg : RegistryState)
    (ident oldPassphrase newPassphrase rev : List Bool) (artifactVer : ℕ) (saltPw' : List Bool)
    (paramsPw' : Argon2Params) (aeadAlg nonce' aad' cid' pkOwner' authNew : List Bool)
    (tombVer : ℕ) (redirect : Option (List Bool)) (authTomb : List Bool) :
    RegistrationOutcome :=
  let regNew := registerFlow1 P verify store reg ident newPassphrase rev artifactVer saltPw'
    paramsPw' aeadAlg nonce' aad' cid' pkOwner' authNew
  let oldDid := P.discoveryId ident oldPassphrase
  let (tombAcc, regFinal) :=
    applyRegistryOp verify regNew.registry (.delete oldDid tombVer redirect authTomb)
  { did := regNew.did
    sa2 := regNew.sa2
    commit := regNew.commit
    accepted := regNew.accepted && tombAcc
    storage := regNew.storage
    registry := regFinal }

/-- Flow 3 Case 2 enables recovery under `(ident, newPassphrase)` and revokes discovery
under `(ident, oldPassphrase)` whenever the rotated discovery ID is distinct and fresh. -/
theorem recoverability_after_rotated_passphrase_update (P : VADARPrimitives)
    (verify : List Bool → List Bool → List Bool → Bool)
    (store : DecentralizedStorage) (reg : RegistryState)
    (ident oldPassphrase newPassphrase rev : List Bool) (artifactVer : ℕ) (saltPw' : List Bool)
    (paramsPw' : Argon2Params) (aeadAlg nonce' aad' cid' pkOwner' authNew : List Bool)
    (tombVer : ℕ) (redirect : Option (List Bool)) (authTomb : List Bool)
    {old : RegistryRecord}
    (hneDid : P.discoveryId ident oldPassphrase ≠ P.discoveryId ident newPassphrase)
    (hfreshNew : registryLookup reg (P.discoveryId ident newPassphrase) = none)
    (hold : registryLookup reg (P.discoveryId ident oldPassphrase) = some old)
    (htombVer : old.ver < tombVer)
    (hauthNew :
      let sa2' := P.sealBackupArtifact newPassphrase rev artifactVer saltPw' paramsPw'
        aeadAlg nonce' aad'
      verify pkOwner'
        (authMessage (P.discoveryId ident newPassphrase) cid' 1 (P.artifactCommit sa2'))
        authNew = true)
    (hauthTomb :
      verify old.pkOwner
        (deleteMessage (P.discoveryId ident oldPassphrase) tombVer redirect) authTomb = true) :
    let out := updateFlow3RotatePassphrase P verify store reg ident oldPassphrase newPassphrase
      rev artifactVer saltPw' paramsPw' aeadAlg nonce' aad' cid' pkOwner' authNew
      tombVer redirect authTomb
    out.accepted = true ∧
      recoverFlow2 P out.storage out.registry ident newPassphrase = some rev ∧
      recoverFlow2 P out.storage out.registry ident oldPassphrase = none := by
  dsimp only [updateFlow3RotatePassphrase, registerFlow1]
  set sa2' := P.sealBackupArtifact newPassphrase rev artifactVer saltPw' paramsPw'
    aeadAlg nonce' aad'
  set newDid := P.discoveryId ident newPassphrase
  set oldDid := P.discoveryId ident oldPassphrase
  have hcreate :
      applyRegistryOp verify reg (.create newDid cid' (P.artifactCommit sa2') pkOwner' authNew) =
      (true, registrySet reg newDid
        { cid := cid', ver := 1, commit := P.artifactCommit sa2',
          pkOwner := pkOwner', auth := authNew }) := by
    simp [applyRegistryOp, hfreshNew, hauthNew, sa2', newDid]
  rw [hcreate]
  have hold' : registryLookup (registrySet reg newDid
        { cid := cid', ver := 1, commit := P.artifactCommit sa2',
          pkOwner := pkOwner', auth := authNew }) oldDid = some old := by
    rw [registryLookup_registrySet_of_ne reg hneDid.symm, hold]
  have hdel :
      applyRegistryOp verify
        (registrySet reg newDid
          { cid := cid', ver := 1, commit := P.artifactCommit sa2',
            pkOwner := pkOwner', auth := authNew })
        (.delete oldDid tombVer redirect authTomb) =
      (true, registrySet
        (registrySet reg newDid
          { cid := cid', ver := 1, commit := P.artifactCommit sa2',
            pkOwner := pkOwner', auth := authNew })
        oldDid
        { cid := old.cid, ver := tombVer, commit := old.commit, pkOwner := old.pkOwner,
          auth := authTomb, tombstoned := true, redirect := redirect }) := by
    simp [applyRegistryOp, hold', htombVer, hauthTomb]
  rw [hdel]
  refine ⟨rfl, ?_, ?_⟩
  · dsimp only [recoverFlow2]
    change (match registryLookup _ newDid with | none => none | some rec => _) = some rev
    rw [registryLookup_registrySet_of_ne _ hneDid, registryLookup_registrySet_self]
    simp only [Bool.false_eq_true, ↓reduceIte, storagePut_self, beq_self_eq_true,
      sa2', VADARPrimitives.openBackupArtifact_sealBackupArtifact]
  · dsimp only [recoverFlow2]
    change (match registryLookup _ oldDid with | none => none | some rec => _) = none
    rw [registryLookup_registrySet_self]
    simp

end Papers.arxiv_2603_02690
