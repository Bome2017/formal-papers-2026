# Safecloud: A Distributed, Encrypted Storage Cloud for Streaming

Complete Lean 4 formalization of the formal definitions, theorems, corollaries, propositions, and
supporting remarks (Sections 3–6) of Gregory Magarshak, *Safecloud: A Distributed, Encrypted Storage
Cloud for Streaming* (`arXiv:2606.09870`), built directly on `CslibFrontier` cryptographic
foundations (`HMAC-SHA256`, `SHA-256`, `PseudorandomFunctionOn`, `KeyDerivation.Secure`,
`SymmetricINDCPAOn`, `SymmetricCipher.INDCPA`, `NonceCipher.INDCPA`, `HashFamily`, `MerkleTree`, and
`SignatureScheme.EUFCMA`).

## Source & Attribution

- **Title**: *Safecloud: A Distributed, Encrypted Storage Cloud for Streaming*
- **Author(s)**: Gregory Magarshak
- **Copyright**: Copyright © 2026 Gregory Magarshak (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.09870 (`arXiv:2606.09870`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Coverage |
| --- | --- |
| `Papers.arxiv_2606_09870` | Umbrella module re-exporting all six submodules |
| `Papers.arxiv_2606_09870.KeyHierarchy` | Definition 1 (`deriveHKDF`), domain-separated labels & AAD, Theorem 1 (`thm:agree`), owner-scoped convergence (§3.4) |
| `Papers.arxiv_2606_09870.DelegationContainment` | Theorem 2 (`thm:contain`), Corollary 3 (`cor:independent`), ancestor unrecoverability, cross-owner separation (§3.4) |
| `Papers.arxiv_2606_09870.BlindVerifiability` | CIDv1 content addressing, Theorem 4 (`thm:blind`) for symmetric & nonce-based IND-CPA, position binding remark (§3.3) |
| `Papers.arxiv_2606_09870.RetrievalSoundness` | `0x00`/`0x01` domain-separated Merkle tree, Theorem 5 (`thm:retrieval`) binding & upload forms, concrete SHA-256 Merkle tree, Three Parallel Trees (§4) |
| `Papers.arxiv_2606_09870.DelegationAuth` | Hash-then-sign EUF-CMA reduction, Manifest Binding Proof remark (§4), Range Capability Delegation & nested chains (§5) |
| `Papers.arxiv_2606_09870.Streaming` | Instrumented player model, Proposition 6 (`prop:stream`), parallel tracks & segment unlocking (§6.2–6.3), Table 2 cost separation (§6.4), end-to-end concrete witness |

## Fidelity Table

| Source Item | Label / TeX Location | Lean Declaration | Module | Status | Key Hypotheses | Notes |
| --- | --- | --- | --- | --- | --- | --- |
| Definition 1 (Derivation) | `def:derive` (`main.tex:269-276`) | `deriveHKDF`, `deriveIV12`, `deriveHKDFStep` | `KeyHierarchy` | Complete | None | RFC 5869 HKDF-SHA256 (`IKM = s`, `salt = SHA256(c)`, `info = ℓ`, `L = 32`) + 12-byte IV truncation |
| Domain-separated labels & AAD | §3.1–3.3 (`main.tex:278-289`, `362`, `397-401`) | `KeyLabel`, `KeyLabel.toBytes_injective`, `KeyLabel.toBits_injective`, `chunkAAD_injective` | `KeyHierarchy` | Complete | None | Exact ASCII encodings (`enc.root`, `access.root`, `track.<name>`, `subtree.<S>.<E>`, `chunk.key.<j>`, `chunk.iv.<j>`, `safecloud.chunk:<i>`) |
| Theorem 1 (Derivation agreement) | `thm:agree` (`main.tex:296-314`) | `derivation_agreement`, `derivation_agreement_track`, `derivation_agreement_hkdf`, `derivation_agreement_path` | `KeyHierarchy` | Complete | `S ≤ i`, `i < E` | Proves `S + (i - S) = i`, `i - S < E - S`, and owner/grantee key & IV agreement |
| Remark (Relative index) | §3.2 (`main.tex:316-326`) | `subtreePath`, `chunkKeyPath`, `chunkIVPath`, `derivation_agreement` | `KeyHierarchy` | Complete | `S ≤ i`, `i < E` | Relative index `j = i - S` under `subtree.<S>.<E>` |
| Theorem 2 (Delegation containment) | `thm:contain` (`main.tex:328-348`) | `delegation_containment`, `delegation_containment_track`, `path_delegation_containment` | `DelegationContainment` | Complete | `PseudorandomFunctionOn (fun _ _ => true) id F` | Covers off-range chunks `(S', E') ≠ (S, E)`, sibling tracks `τ' ≠ τ`, and ancestors (`e`, `r`, `a`, `trackPath`) via PRF indistinguishability + 2-query ancestor unrecoverability |
| Corollary 3 (Independent track & segment unlocking) | `cor:independent` (`main.tex:350-356`) | `independent_track_unlocking`, `independent_segment_unlocking` | `DelegationContainment` | Complete | `PseudorandomFunctionOn (fun _ _ => true) id F` | Full `Cslib.Crypto.KeyDerivation.Secure` indistinguishability of sibling track and segment keys |
| Theorem 4 (Blind verifiability) | `thm:blind` (`main.tex:370-385`) | `dropVerifyCID_complete`, `dropVerifyCID_sound_of_hashFamily`, `blind_verifiability_drop_symmetricINDCPAOn`, `blind_verifiability_cid_symmetricINDCPAOn`, `blind_verifiability_symmetricCipher`, `blind_verifiability_nonceCipher` | `BlindVerifiability` | Complete | `HashFamily H`; `SymmetricINDCPAOn equalLengthValid` / `SymmetricCipher.INDCPA` / `NonceCipher.INDCPA` | Keyless Drop CIDv1 verification completeness & soundness, plus IND-CPA confidentiality of both Drop `(ct, cid)` and CID-only `cid` views |
| Convergence & deduplication | §3.4 (`main.tex:387-396`) | `owner_convergent_encryption`, `distinct_owners_chunk_keys_indistinguishable` | `KeyHierarchy`, `DelegationContainment` | Complete | Same root vs. independent uniform owner roots | Identical content under one owner yields identical CIDs; distinct owners yield independent pseudorandom chunk keys |
| Remark (Position binding) | §3.4 (`main.tex:397-401`) | `HasAADBinding`, `position_binding_swap_rejected`, `blind_verifiability_concrete_witness` | `BlindVerifiability` | Complete | `HasAADBinding E`, `i ≠ i'` | Injectivity of `chunkAAD` rejects ciphertext transplantation across chunk positions |
| Three parallel trees over one path | §4 (`main.tex:404-415`) | `NavigationPath`, `navigation_path_coherent` | `RetrievalSoundness` | Complete | `nav.inScope`, `nav.chunkIdx < chunks.length` | Single path simultaneously indexes Merkle proof, encryption-tree key/IV, and access-tree scope |
| Theorem 5 (Retrieval soundness) | `thm:retrieval` (`main.tex:416-435`) | `scLeafInput_ne_scNodeInput`, `scRetrieveVerify_honest`, `retrieval_soundness_binding`, `retrieval_soundness_upload`, `scRetrieveVerifyBytes_honest` | `RetrievalSoundness` | Complete | `HashFamily H` | Exact `0x00`/`0x01` domain-separated Merkle tree over `CID_i = CIDv1(H(ct))`, with two-stage polynomial-time collision extraction for both binding and upload-commitment games |
| Remark (Binding proof) | §4 (`main.tex:437-442`) | `ManifestStatement`, `verifyManifestBinding`, `verifyManifestBinding_complete`, `manifest_binding_unforgeable` | `DelegationAuth` | Complete | `S.EUFCMA`, `HashFamily H` | Secret-free verification and adaptive hash-then-sign EUF-CMA unforgeability of `(encPubKey, accessPubKey, ρ)` |
| Range capability delegation | §5 (`main.tex:445-458`) | `DelegationContext`, `DelegationStatement`, `SignedDelegation`, `verifyRangeDelegation`, `verifyRangeDelegation_complete`, `verifyDelegationChain`, `verifyDelegationChain_range_contained`, `range_delegation_unforgeable`, `delegation_auth_nested_witness` | `DelegationAuth` | Complete | `S.EUFCMA`, `HashFamily H` | Offline verification over `(ρ, S, E, exp)`, nested sub-range/expiry monotonicity, and adaptive unforgeability |
| Proposition 6 (Random-access streaming) | `prop:stream` (`main.tex:480-496`) | `PlayerTrace`, `PlayerRun`, `playerDeriveChunkKey`, `playerPlayChunk`, `random_access_streaming_cost_and_locality`, `random_access_streaming_fetch_independent`, `random_access_streaming_correct`, `random_access_streaming_track` | `Streaming` | Complete | `cipher.Correct`, `S ≤ i < E`, `i < plaintexts.length` | Instrumented trace proving exact `1` key derivation (`2` with IV), exact `1` fetch (`[i]`), zero prior chunks derived/fetched, storage independence, and end-to-end recovery |
| Parallel tracks & segment unlocking | §6.2–6.3 (`main.tex:498-523`) | `parallel_track_segment_unlocking`, `streaming_end_to_end_witness` | `Streaming` | Complete | `PseudorandomFunctionOn (fun _ _ => true) id F`, `track₁ ≠ track₂` | Joint playback on an authorized track/segment with computational hiding of sibling tracks |
| Table 2 (Analytical key-management costs) | §6.4 (`main.tex:538-577`) | `safecloudRangeKeys`, `perChunkRangeKeys`, `key_material_cost_separation` | `Streaming` | Complete | `1 < E - S`, `cipher.Correct` | Formalizes `1` subtree key vs. `E - S` per-chunk keys, `1` seek key derivation, and whole-file baseline non-containment |

## Formalization Notes

- **Concrete primitives alongside asymptotic security models**: Concrete byte-level constructions use
  RFC 5869 HKDF-SHA256 (`deriveHKDF` via `Cslib.Crypto.HMAC.hmacSHA256` and
  `Cslib.Crypto.SHA2.sha256Bytes`, with 12-byte IV prefix truncation `truncateIV12`) and
  `0x00`/`0x01` domain-separated SHA-256 Merkle trees (`scUploadRootBytes`,
  `scRetrieveVerifyBytes`). Asymptotic security proofs (Theorems 2, 4, and 5, Corollary 3, manifest
  binding, and range delegation unforgeability) are proved in `CslibFrontier`'s uniform strict
  probabilistic polynomial-time model (`PseudorandomFunctionOn`, `KeyDerivation.Secure`,
  `SymmetricINDCPAOn`, `SymmetricCipher.INDCPA`, `NonceCipher.INDCPA`, `HashFamily`, and
  `SignatureScheme.EUFCMA`).
- **Nonce-CPA AAD specialization and concrete AEAD witness**: Theorem
  `blind_verifiability_nonceCipher` fixes the `NonceCipher` associated-data type `D` to `Unit`
  (matching `CslibFrontier`'s `NonceCipher.unitCPACodec`) rather than `chunkAAD i`. Separately, the
  supporting executable witness `concreteEtMCipher` (used in `blind_verifiability_concrete_witness`
  and `position_binding_swap_rejected`) embeds `committedAAD` in its ciphertext tuple
  `(ct, committedAAD, tag)` alongside a repeating 32-byte `HMAC-SHA256` XOR mask so that
  `HasAADBinding` holds unconditionally without assuming computational MAC unforgeability.
- **Hash-then-sign for arbitrary-length statements**: Because `Cslib.Crypto.SignatureScheme` signs
  `n`-bit messages at security parameter `n`, manifest statements `(encPubKey, accessPubKey, ρ)`
  and delegation statements over `(ρ, S, E, exp)` are canonically encoded via injective bit-string
  embeddings and hashed with a `HashFamily H` before signing. Theorem `hashThenSign_eufcma` proves
  adaptive EUF-CMA unforgeability of this composition via an explicit reduction to `S.EUFCMA` and
  `H`'s collision resistance.
- **Complete coverage of compiled formal results**: Every compiled definition, theorem, corollary,
  proposition, and supporting mathematical remark in `main.tex` (`def:derive`, `thm:agree`,
  `thm:contain`, `cor:independent`, `thm:blind`, `thm:retrieval`, `prop:stream`, Table 2, and
  Sections 3–6) is formalized and verified with zero `sorry`s under standard Lean axioms
  (`propext`, `Classical.choice`, `Quot.sound`) (`Sections 7–8` describe the economic and
  settlement design prose without formal theorem statements, as noted in Section 9,
  `main.tex:746-749`).
