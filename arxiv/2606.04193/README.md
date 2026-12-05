# Notarized Agents: Receiver-Attested Confidential Receipts for AI Agent Actions

Lean 4 (`v4.36.0`) formalization of the Sello protocol specification, computational security
claims, integrated-time revocation rules, replay deduplication, retrieval-gap separation, and
wire-format size independence from Juan Figuera's paper *Notarized Agents: Receiver-Attested
Confidential Receipts for AI Agent Actions* (`arXiv:2606.04193v1`).

All definitions, uniform strict polynomial-time reductions, and theorems are proved completely
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and
zero additional axioms, building directly on `CslibFrontier`'s computational cryptography library
(`WordSignatureScheme`, `EUFCMA`, `WordINDCCA2AD`, `merkleRoot`, `merklePath`, `merkleVerify`,
`MerklePositionBinding`, `HashFamily`, and `SHA2.sha256Bytes`).

## Source & Attribution

- **Title**: *Notarized Agents: Receiver-Attested Confidential Receipts for AI Agent Actions*
- **Author(s)**: Juan Figuera
- **Copyright**: Copyright © 2026 Juan Figuera (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.04193 (`arXiv:2606.04193v1`, Draft of May 30, 2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- [`Papers/arxiv_2606_04193.lean`](Papers/arxiv_2606_04193/) — root umbrella re-exporting all
  submodules.
- [`Papers/arxiv_2606_04193/Defs.lean`](Papers/arxiv_2606_04193/Defs.lean) — Section 4 protocol structures
  (`ResultStatus`, `ReceiptBody`, `ProtectedHeader`, `SelloEnvelope`, `AuthTokenClaims`,
  `AuthToken`, `HPKEScheme`, `IdentityRegistry`, `WitnessedCheckpoint`, `LogInclusionProof`),
  canonical injective bit-string encodings, polynomial-time `PartialDecoder` for `ReceiptBody`,
  `createReceipt`, `verifyReceipt`, end-to-end correctness (`verifyReceipt_createReceipt`), and
  unconditional non-vacuity witness (`demoProtocol_nonvacuous`).
- [`Papers/arxiv_2606_04193/Integrity.lean`](Papers/arxiv_2606_04193/Integrity.lean) — Section 4.2 JWS owner-key binding,
  Claim 5.1 receipt integrity (both EUF-CMA header/payload tampering and SUF-CMA / unique-signature
  full-envelope tampering), and Claim 5.3 independence of attestation against a compromised agent
  and operator.
- [`Papers/arxiv_2606_04193/Confidentiality.lean`](Papers/arxiv_2606_04193/Confidentiality.lean) — Claim 5.2 passive and
  active IND-CCA2-AD confidentiality of logged receipt contents plus explicit protected-header
  metadata visibility.
- [`Papers/arxiv_2606_04193/TransparencyAndRevocation.lean`](Papers/arxiv_2606_04193/TransparencyAndRevocation.lean) —
  Claim 5.4 Merkle receipt tamper-evidence and witness-cosigned root immutability, Section 4.4 /
  5.3 additive rotation, backdating-resistant integrated-time revocation, and bounded compromise
  window, Section 5.5 replay deduplication and suppression limitation, Section 6 retrieval gap and
  completeness mechanisms, and Section 7.2 wire-format size independence.

## Source-to-Lean Correspondence

| Source Reference (`main.tex`) | Formalized Lean 4 Declaration(s) |
| :--- | :--- |
| §4.1 Receipt structure (`main.tex:577–635`) | `Papers.arxiv_2606_04193.ReceiptBody`, `ProtectedHeader`, `SelloEnvelope`, `coseSigInput`, `decReceiptBody` |
| §4.2 JWS owner-key binding (`main.tex:637–689`) | `Papers.arxiv_2606_04193.AuthToken`, `verifyAuthToken`, `owner_key_binding_secure`, `owner_key_substitution_negligible`, `encAuthTokenClaims_not_mem_of_ownerHpkePk_ne` |
| §4.3 Protocol flow & end-to-end validity (`main.tex:691–750`) | `Papers.arxiv_2606_04193.createReceipt`, `verifyReceipt`, `verifyReceipt_eq_some_iff`, `verifyReceipt_createReceipt`, `demoProtocol_nonvacuous` |
| §4.4 Service identity, additive rotation & integrated-time revocation (`main.tex:753–784`) | `Papers.arxiv_2606_04193.IdentityRegistry`, `verifyReceipt_preserved_after_rotation`, `verifyReceipt_eq_none_of_revoked`, `revocation_resists_backdating`, `historical_receipt_verifiable_after_revocation`, `revocation_backdating_witness` |
| §5.1 Claim: Integrity of recorded actions (`main.tex:797–807`) | `Papers.arxiv_2606_04193.claim_5_1_receipt_integrity`, `wordSUFCMA_of_unique_eufcma`, `claim_5_1_strong_envelope_integrity`, `claim_5_1_strong_envelope_integrity_of_unique_eufcma`, `verifyReceipt_eq_none_of_cose_invalid` |
| §5.2 Claim: Confidentiality of receipt contents (`main.tex:813–824`) | `Papers.arxiv_2606_04193.claim_5_2_receipt_confidentiality`, `claim_5_2_active_cca2_confidentiality`, `protectedHeader_metadata_visible` |
| §5.3 Claim: Independence of attestation & compromise window (`main.tex:830–848`) | `Papers.arxiv_2606_04193.claim_5_3_independence_of_attestation`, `verifyReceipt_requires_honest_service_sig`, `claim_5_3_compromise_damage_window` |
| §5.4 Claim: Tamper-evidence of the receipt set (`main.tex:854–866`) | `Papers.arxiv_2606_04193.claim_5_4_merkle_modification_collision`, `claim_5_4_merkle_honest_log_collision`, `claim_5_4_receipt_tamper_evidence`, `claim_5_4_witness_root_immutability` |
| §5.5 Service replay deduplication & suppression (`main.tex:869–908`) | `Papers.arxiv_2606_04193.DedupKey`, `dedupKey`, `deduplicateReceipts`, `dedupKey_eq_of_service_replay`, `deduplicateReceipts_collapses_replay`, `dedupKey_ne_of_different_second`, `AgentStep`, `emittedReceipts`, `emittedReceipts_eq_nil_of_all_local`, `suppression_attack_indistinguishable` |
| §6 Retrieval gap & completeness mechanisms (`main.tex:913–979`) | `Papers.arxiv_2606_04193.section_6_retrieval_gap_general`, `section_6_retrieval_gap_ten_of_twenty`, `section_6_full_log_audit_complete`, `section_6_multi_log_redundancy_complete` |
| §7.2 Fixed-size receipt independence of action I/O (`main.tex:1057–1080`) | `Papers.arxiv_2606_04193.sha256Bits`, `length_sha256Bits`, `receiptBody_encoded_length_independent_of_action_io` |

## Upstream Library Reuse

This formalization builds directly on `CslibFrontier` (`Cslib.Crypto.*` and `Turing.MultiTapeTM.*`):

- `Cslib.Crypto.WordSignatureScheme` and `Cslib.Crypto.WordSignatureScheme.EUFCMA`
  (`CslibFrontier.Crypto.Computational.WordSignature`) for COSE\_Sign1 service signing, JWS token
  signing, and transparency-log witness cosigning.
- `Cslib.Crypto.Encryption.WordINDCCA2AD` and `Cslib.Crypto.Encryption.cca2ADGameOn`
  (`CslibFrontier.Crypto.Computational.CramerShoup.Scheme`) for single-shot HPKE confidentiality
  with the unencrypted protected header as associated data.
- `Cslib.Crypto.merkleRoot`, `Cslib.Crypto.merklePath`, `Cslib.Crypto.merkleVerify`,
  `Cslib.Crypto.isCollision_of_merkleVerify`, `Cslib.Crypto.isCollision_of_merkleVerify_merklePath`,
  `Cslib.Crypto.MerklePositionBinding`, and `Cslib.Crypto.merklePositionBinding_of_hashFamily`
  (`CslibFrontier.Crypto.Computational.MerkleTree.Binding`) for append-only Merkle transparency
  log verification and collision-resistant tamper-evidence.
- `Cslib.Crypto.HashFamily` (`CslibFrontier.Crypto.Computational.CollisionResistant`) and
  `Cslib.Crypto.SHA2.sha256Bytes` / `Cslib.Crypto.bytesToBitsBE`
  (`CslibFrontier.Crypto.Primitives.Hash.SHA2`, `CslibFrontier.Crypto.Primitives.ByteString`) for
  collision-resistant Merkle hashing and fixed-length 256-bit action I/O digests.
- `Turing.MultiTapeTM.Decoder`, `Turing.MultiTapeTM.PartialDecoder`, `encOfEquiv`, `encPair`,
  `encIntBin`, `encNat`, `encOption`, and `encList` for canonical injective bit-string encodings
  and strict polynomial-time decoding.

## Scope & Modeling Notes

- **Computational security formalization of informal Section 5 arguments:** Section 5 of
  `arXiv:2606.04193` notes that its security analysis is informal while tying each claim to a
  standard cryptographic assumption (EUF-CMA of Ed25519 in §5.1 and §5.3, IND-CCA2 of single-shot
  HPKE in §5.2, and Merkle collision resistance plus witness cosigning in §5.4). This formalization
  instantiates each claim as a concrete uniform strict PPT security game over `CslibFrontier`'s
  `WordSignatureScheme`, `WordINDCCA2AD`, and `HashFamily`/`MerklePositionBinding` primitives,
  with explicit zero-loss PPT reductions.
- **Claim 5.1 and modification of the signature field itself (`main.tex:801–803`):** Modifying any
  field of `ProtectedHeader` or `encryptedPayload` changes the signed message `coseSigInput` and
  reduces directly to standard `WordSignatureScheme.EUFCMA` (`claim_5_1_receipt_integrity`).
  Detecting a modification strictly to the signature bytes on an unchanged `(protectedHeader,
  encryptedPayload)` corresponds to strong existential unforgeability (`wordSUFCMA`); we formalize
  both `claim_5_1_strong_envelope_integrity` under `wordSUFCMA` and
  `claim_5_1_strong_envelope_integrity_of_unique_eufcma` showing that `EUFCMA` plus unique valid
  signatures (`hasUniqueSignatures`, as held by deterministic canonical Ed25519) implies full
  envelope integrity.
- **Empirical benchmarks and qualitative sections (§7.1, §7.3–7.4, §8):** Sections 7.1–7.3 report
  first-party Node.js microbenchmark latency measurements on Apple M2 hardware, Section 7.4
  presents a qualitative comparison table of surveyed receipt projects, and Section 8 discusses
  adoption incentives and sketched future extensions. All formal protocol definitions (§4),
  security claims (§5.1–5.4), revocation and replay-deduplication rules (§4.4, §5.5),
  retrieval-gap separation and completeness mechanisms (§6), and fixed-size digest invariance
  (§7.2, `receiptBody_encoded_length_independent_of_action_io`) are formalized in Lean 4 above.
