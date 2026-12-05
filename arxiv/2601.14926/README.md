# Formalization of *On Implementing Hybrid Post-Quantum End-to-End Encryption* (`arXiv:2601.14926`)

Lean 4 (`v4.36.0`) formalization of the hybrid post-quantum end-to-end encryption protocol,
security reductions, zero-trust relay guarantees, forward-secrecy and key-rotation analyses,
and fixed-vs-variable session amortization model presented in `arXiv:2601.14926v1`.

All declarations live in `namespace Papers.arxiv_2601_14926` and are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical
`CslibFrontier` and `Mathlib` cryptographic and analytical carriers. Hardware benchmarking
measurements, Python/liboqs runtime logs, and deployment engineering walkthroughs in §4 of the
preprint are empirical and outside the scope of mathematical formalization.

## Source & Attribution

- **Title**: *On Implementing Hybrid Post-Quantum End-to-End Encryption*
- **Author(s)**: Aditi Gandhi, Aakankshya Das, Aswani Kumar Cherukuri
- **Copyright**: Copyright © 2026 Aditi Gandhi, Aakankshya Das, Aswani Kumar Cherukuri (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.14926 (`arXiv:2601.14926v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2601_14926/Defs.lean` | Typed (`kdfKEM`, `hybridE2EE`) and asymptotic word-level (`kdfEncaps`, `kdfDecaps`, `e2eeEncrypt`, `e2eeDecrypt`, `secParamLenValid`, `KEMINDCCA`) protocol definitions and semantic API / PPT certificates. |
| `Papers/arxiv_2601_14926/Correctness.lean` | End-to-end decryption correctness (`kdfKEM_correct`, `hybridE2EE_correct`, `e2eeDecrypt_e2eeEncrypt`); NIST FIPS 203 ML-KEM-768 (`kyber768Params`, `kyber768_isStandard`, `kyber768_kpke_cpaAdvantage_le`, `kyber_kpke_indcpa_of_mlwe`, `fo_kem_romINDCCA_of_kpke_indcpa`); FIPS 180-4 SHA-256 256-bit key derivation (`sha256KeyBytes`, `sha256KeyBits`, `sha256KeyBytes_length`, `sha256KeyBits_length`, `sha256KeyBits_eq_iff_sha256_eq`); AES-GCM GHASH bound (`gcm_ghash_xor_duf`). |
| `Papers/arxiv_2601_14926/Confidentiality.lean` | Typed concrete bounds (`advantage_hybridE2EE_le_two_mul`, `advantage_hybridE2EE_le`); asymptotic IND-CPA (`kdfKEM_indcpa`, `hybridE2EE_indcpa_of_kem_indcpa`); asymptotic IND-CCA2 and IND-CPA from IND-CCA2 KEM + KDF + Authenticated Encryption (`ae_implies_oneTimeINDCCA`, `hybridE2EE_indcca2_of_kem_ae`, `hybridE2EE_indcpa_of_kem_ae`, `exists_hybridE2EE_cca_reductions`, `advantage_hybridE2EE_cca_le_ae`); sharpness counterexamples (`constKdf_hybridE2EE_advantage_eq_one`, `not_hybridE2EE_indcca2_of_otp_dem`). |
| `Papers/arxiv_2601_14926/RelayAndIntegrity.lean` | Passive multi-session zero-trust relay blindness (`relayMultiSessionExperiment`, `advantage_relayMultiSession_le`, `advantage_relayMultiSession_hybridE2EE_le`); active compromised relay multi-challenge and interleaved CCA2 security (`zeroTrustRelay_multiCCA2_of_kem_ae`, `zeroTrustRelay_interleavedCCA2_of_kem_ae`); session-bound hybrid ciphertext integrity (`sessionIntegrityExperiment`, `sessionIntegrity_succProbability_le`); active-relay key-substitution forgery without signatures (`activeRelay_keySubstitution_forgery`, `activeRelay_word_keySubstitution_forgery`). |
| `Papers/arxiv_2601_14926/ForwardSecrecy.lean` | Ephemeral-keypair forward secrecy (`ephemeralForwardSecrecyExperiment`, `ephemeralForwardSecrecy_advantage_eq`, `ephemeralForwardSecrecy_hybridE2EE_le`); post-compromise key rotation (`postCompromiseExperiment`, `postCompromise_advantage_eq`, `postCompromise_hybridE2EE_le`); static-key compromise failure (`staticKeyCompromiseExperiment`, `staticKey_compromise_advantage_eq_one`, `staticKey_hybridE2EE_compromise_advantage_eq_one`). |
| `Papers/arxiv_2601_14926/PerformanceModel.lean` | `SessionCostModel`, fixed-vs-variable latency decomposition (`SessionCostModel.ephemeralTotalCost_eq`, `SessionCostModel.ephemeral_sub_amortized_eq`, `SessionCostModel.amortizedTotalCost_le_ephemeralTotalCost`, `SessionCostModel.amortizedTotalCost_lt_ephemeralTotalCost`), strict monotonicity and convergence of session amortization (`SessionCostModel.amortizedPerMsgCost_strictAnti`, `SessionCostModel.tendsto_amortizedPerMsgCost`), and payload crossover threshold (`SessionCostModel.cVar_mul_crossoverPayload`, `SessionCostModel.lt_crossoverPayload_iff`, `SessionCostModel.gt_crossoverPayload_iff`). |
| `Papers/arxiv_2601_14926/Witnesses.lean` | Unconditional non-degenerate witnesses on 256-bit keys/plaintexts (`witness_hybridE2EE_256bit_correct`, `witness_threeSession_forwardSecrecy_and_staticFailure`), word-level KEMs (`witness_wordKEM_otp_not_indcca2`), and positive cost parameters (`witness_kyberAesCostModel`). |
| `Papers/arxiv_2601_14926.lean` | Top-level umbrella module re-exporting all submodules. |

## Paper-to-Lean Correspondence

| Source section (`arXiv:2601.14926v1`) | Main Lean declarations (`Papers.arxiv_2601_14926`) |
| :--- | :--- |
| §1, §3.1 items i–vi (Hybrid E2EE architecture & decryption correctness) | `kdfKEM`, `hybridE2EE`, `e2eeEncrypt`, `e2eeDecrypt`, `kdfKEM_correct`, `hybridE2EE_correct`, `e2eeDecrypt_e2eeEncrypt` |
| §1, §2, §3 (CRYSTALS-Kyber-768 / ML-KEM-768, SHA-256, AES-GCM GHASH) | `kyber768_isStandard`, `kyber768_params_spec`, `kyber768_kpke_cpaAdvantage_le`, `kyber_kpke_indcpa_of_mlwe`, `fo_kem_romINDCCA_of_kpke_indcpa`, `sha256KeyBytes_length`, `sha256KeyBits_length`, `sha256KeyBits_eq_iff_sha256_eq`, `gcm_ghash_xor_duf` |
| §1 (Confidentiality under IND-CCA2 KEM + AES-GCM) | `advantage_hybridE2EE_le_two_mul`, `kdfKEM_indcpa`, `hybridE2EE_indcpa_of_kem_indcpa`, `ae_implies_oneTimeINDCCA`, `hybridE2EE_indcca2_of_kem_ae`, `hybridE2EE_indcpa_of_kem_ae`, `advantage_hybridE2EE_cca_le_ae` |
| §1, §3.1 item v, Fig. 3 (Zero-trust relay server blindness) | `advantage_relayMultiSession_le`, `advantage_relayMultiSession_hybridE2EE_le`, `zeroTrustRelay_multiCCA2_of_kem_ae`, `zeroTrustRelay_interleavedCCA2_of_kem_ae` |
| §1, §3.1 items iv–vi (Integrity & tampering detection) | `sessionIntegrity_succProbability_le`, `activeRelay_keySubstitution_forgery`, `activeRelay_word_keySubstitution_forgery` |
| §1, §4 item iii (Forward secrecy & key rotation) | `ephemeralForwardSecrecy_advantage_eq`, `ephemeralForwardSecrecy_hybridE2EE_le`, `postCompromise_advantage_eq`, `postCompromise_hybridE2EE_le`, `staticKey_hybridE2EE_compromise_advantage_eq_one` |
| §4 Performance Analysis (Fixed vs. variable cost & amortization) | `SessionCostModel`, `SessionCostModel.ephemeralTotalCost_eq`, `SessionCostModel.ephemeral_sub_amortized_eq`, `SessionCostModel.amortizedTotalCost_le_ephemeralTotalCost`, `SessionCostModel.amortizedTotalCost_lt_ephemeralTotalCost`, `SessionCostModel.amortizedPerMsgCost_strictAnti`, `SessionCostModel.tendsto_amortizedPerMsgCost`, `SessionCostModel.lt_crossoverPayload_iff`, `SessionCostModel.gt_crossoverPayload_iff` |

## Formalization Notes

1. **Prose-level claims in the source preprint**: `arXiv:2601.14926` focuses on system
   implementation and empirical evaluation. While §1 states confidentiality under IND-CCA2 Kyber
   and IND-CPA AES-GCM, forward secrecy through ephemeral key generation, integrity via
   authenticated encryption, and zero-trust relay blindness (referring to a formal analysis in §4),
   §4 of the preprint presents experimental measurements and prose commentary without formal
   definitions or proofs. This formalization supplies precise game-based definitions and
   machine-checked reductions on canonical `CslibFrontier` carriers for every claim.
2. **Necessity of symmetric ciphertext integrity for adaptive hybrid IND-CCA2**: §1 mentions
   IND-CCA2 security of Kyber together with IND-CPA security of AES-GCM. While an IND-CPA KEM
   and one-time IND-CPA DEM suffice for hybrid IND-CPA confidentiality
   (`hybridE2EE_indcpa_of_kem_indcpa`), IND-CPA alone on the DEM does not yield adaptive hybrid
   IND-CCA2 security: `not_hybridE2EE_indcca2_of_otp_dem` (witnessed unconditionally by
   `witness_wordKEM_otp_not_indcca2`) proves that composing any correct KEM with the
   unconditionally one-time IND-CPA word one-time pad fails `INDCCA2On` with advantage `1`.
   Incorporating AES-GCM's authenticated-encryption guarantee (`SymmetricCipher.AuthenticatedEncryption`,
   combining `INDCPA` and `CiphertextIntegrity`) upgrades the hybrid scheme to full single-,
   multi-challenge, and interleaved adaptive IND-CCA2 security (`hybridE2EE_indcca2_of_kem_ae`,
   `zeroTrustRelay_multiCCA2_of_kem_ae`, `zeroTrustRelay_interleavedCCA2_of_kem_ae`).
3. **Key-derivation uniformity beyond determinism**: §3.1 item iii and §4 item ii describe
   SHA-256 as deterministically transforming Kyber's shared secret into a uniform 256-bit session
   key (and §4 recommends HKDF). Determinism alone is insufficient for confidentiality:
   `constKdf_hybridE2EE_advantage_eq_one` proves that a constant deterministic KDF breaks hybrid
   confidentiality with advantage `1` for every KEM, even with a perfectly secret DEM. The
   confidentiality and integrity reductions therefore state the exact pushforward-uniformity
   hypothesis `(BitString.uniformList (keyLen n)).map (F n) = ProbComp.eval (E.keyGen n)` (or
   `(ProbComp.eval sampleSS).map kdf = ProbComp.eval sampleKey` in the typed setting).
4. **Ephemeral keypairs versus static keypairs for forward secrecy**: §1 attributes forward
   secrecy to ephemeral key generation, whereas §4 item iii loosely writes that fresh
   encapsulation per session and session key rotation achieve forward secrecy for messages
   encrypted after key rotation. The formalization separates these three regimes cleanly:
   - Ephemeral per-session KEM keypairs with past-key erasure achieve forward secrecy for past
     sessions (`ephemeralForwardSecrecy_advantage_eq`, `ephemeralForwardSecrecy_hybridE2EE_le`).
   - Rotating to a fresh independent keypair after compromise achieves post-compromise security
     for subsequent sessions (`postCompromise_advantage_eq`, `postCompromise_hybridE2EE_le`).
   - Reusing a static KEM keypair across sessions (even with fresh per-session encapsulation)
     does not provide forward secrecy: `staticKey_hybridE2EE_compromise_advantage_eq_one` proves
     distinguishing advantage `1` upon compromise of the static secret key.
5. **Sender-authentication boundary without digital signatures**: §1 explicitly excludes sender
   authentication from the threat model ("sender verification requires digital signatures, which we
   defer to future work"), whereas §5 remarks in passing that the scheme "confirms the sender".
   `sessionIntegrity_succProbability_le` establishes integrity of the DEM ciphertext component
   under an honestly encapsulated session key, while `activeRelay_keySubstitution_forgery` and
   `activeRelay_word_keySubstitution_forgery` show that an active relay holding only the
   recipient's public key can forge valid ciphertexts for arbitrary chosen plaintexts unless
   digital signatures are added.
6. **Symmetric cipher variants mentioned in prose**: The preprint specifies AES-256-GCM in §1,
   §2, §3.1, and §4, while briefly mentioning AES-CBC (§2, §3.1) and XChaCha20 (§4, §5). The
   protocol theorems parameterize over any symmetric `Cipher` or authenticated `SymmetricCipher`,
   making all security reductions applicable uniformly across AEAD instantiations, alongside the
   explicit GCM GHASH universal-hash theorem (`gcm_ghash_xor_duf`).
7. **Modeling idealizations on `CslibFrontier` carriers**: The asymptotic hybrid IND-CCA2
   composition theorem (`hybridE2EE_indcca2_of_kem_ae`, together with the derived multi-challenge
   and interleaved relay theorems `zeroTrustRelay_multiCCA2_of_kem_ae` and
   `zeroTrustRelay_interleavedCCA2_of_kem_ae`) assumes standard-model `KEMINDCCA`, exact
   zero-error KEM correctness (`hcorrect`), and fixed `n`-bit plaintext lengths
   (`secParamLenValid`). By contrast, the Fujisaki–Okamoto ML-KEM theorem
   (`fo_kem_romINDCCA_of_kpke_indcpa`) is proved in the random oracle model (`ROMINDCCA`) with
   negligible decryption failure `δ`, and practical AES-256-GCM supports arbitrary-length
   plaintexts rather than fixed `n`-bit messages.
