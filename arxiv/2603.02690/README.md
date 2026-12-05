# VA-DAR: Vendor-Agnostic Deterministic Artifact Resolution (`arXiv:2603.02690`)

Lean 4 (`v4.36.0`) formalization of **VA-DAR**, a post-quantum-ready, vendor-agnostic deterministic
artifact resolution protocol for serverless, enumeration-resistant wallet recovery, verified
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *VA-DAR: A PQC-Ready, Vendor-Agnostic Deterministic Artifact Resolution for Serverless, Enumeration-Resistant Wallet Recovery*
- **Author(s)**: Jian Sheng Wang
- **Copyright**: Copyright © 2026 Jian Sheng Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.02690 (`arXiv:2603.02690`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Modeling Notes

- **Complete compiled-source coverage**: Every formal mathematical definition, key-derivation
  equation (Eqs. 1–10), sealed artifact and registry record structure (Tables 1–3), protocol flow
  (Flows 1–3), security game (Definitions 1–3), main theorem (Theorems 1–3), extended Option A
  analysis (Remark 3), and recoverability corollary (Corollary 1) in
  `main.tex` is formalized in `namespace Papers.arxiv_2603_02690`
  with zero `sorry`s and zero extra axioms.
- **Two-stage KDF random-oracle model**: Following the paper's proof sketches for Theorem 1,
  Theorem 2 Model (D), and Remark 3, the two-stage password KDF schedule (`Argon2id` followed by
  domain-separated `HKDF` into `K_idx` and `K_reg`) is modeled with stateful lazy random-oracle
  evaluation (`KDFOracle.lean`, `KDFDecoupling.lean`), proving both explicit Argon2id-inversion
  reductions (`Argon2idOneWay`) and information-theoretic min-entropy guessing bounds
  (`Q · 2^(-μ)`) via `Cslib.Probability.PMF.minEntropy`.
- **Signature and hash primitives**: Option B mapping integrity and rollback safety reuse
  `Cslib.Crypto.WordSignatureScheme` (unrestricted bit-string messages with strict uniform
  oracle-PPT EUF-CMA security `WordSignatureScheme.EUFCMA`), `Cslib.Crypto.PseudorandomFunctionOver`,
  and `Cslib.Crypto.CollisionResistant` (keyed collision-resistant hash families, avoiding
  impossible unkeyed uniform collision resistance). Model (D) extends `WordSignatureScheme` to
  `ExplicitCoinWordSignature` with a uniform deterministic polynomial-time `detKeyGen` reproducing
  `keyGen` on uniform `n`-bit seeds `K_reg`.
- **Option A verifier model (Remark 3)**: Option A validates length-bounded HMAC tags via an
  injective `optAPad` encoding (`authPayload.length < inLen n`) under a secret `K_reg` that is
  never exposed to the adversary, matching the paper's zero-knowledge / off-chain verifier model.
- **Non-vacuity**: `Papers/arxiv_2603_02690/Witnesses.lean` constructs concrete, non-degenerate
  inhabitants of `AEADScheme`, `VADARPrimitives`, and `ExplicitCoinWordSignature`, and instantiates
  every main protocol and finite-security theorem on non-trivial multi-entry / multi-query inputs
  (`n = 8`, `Q = 2`, distinct identities, passphrases, and backup artifacts).

## Module Overview

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2603_02690.lean` | Umbrella re-exporting all 16 submodules. |
| `Papers/arxiv_2603_02690/Protocol.lean` | Eqs. (1)–(8), Tables 1–3, Eqs. (9)–(10) payloads, registry transition invariants, Flows 1–3, and **Corollary 1** (`corollary_recoverability`). |
| `Papers/arxiv_2603_02690/KDFOracle.lean` | Two-stage Argon2id/HKDF random-oracle handler (`kdfHandler`, `runKdf`) and lazy pre-sampling invariance. |
| `Papers/arxiv_2603_02690/KDFDecoupling.lean` | `ArgonInverter`, `Argon2idOneWay`, and generic decoupling bounds (`kdf_decoupling_advantage_le`, `_minEntropy`). |
| `Papers/arxiv_2603_02690/EnumerationResistance.lean` | **Definition 1** (`def:enum`) and **Theorem 1** (`theorem_enumeration_resistance`, `_minEntropy`, `_negligible`) with PPT reductions. |
| `Papers/arxiv_2603_02690/RegistryPolyTime.lean` | First-registration atomic binding (`first_registration_atomic_binding`) and compact polynomial-time registry transitions. |
| `Papers/arxiv_2603_02690/MappingIntegrity.lean` | **Definition 2** (`def:map`) and **Theorem 2 Model (R)** (`theorem_mapping_integrity_random_key`, `_negligible`). |
| `Papers/arxiv_2603_02690/MappingIntegrityDerived.lean` | `ExplicitCoinWordSignature`, Model (D) game (`mapDGame`), observation equivalence, and EUF-CMA forger PPT certificate (`isOraclePPT_mapDToForger`). |
| `Papers/arxiv_2603_02690/MappingIntegrityDerivedInverter.lean` | Model (D) Argon2id inverter PPT certificate (`isOraclePPT_mapDToArgonInverter`) and monitor coupling. |
| `Papers/arxiv_2603_02690/MappingIntegrityDerivedSecurity.lean` | **Theorem 2 Model (D)** (`theorem_mapping_integrity_passphrase_derived`, `_minEntropy`, `_negligible`). |
| `Papers/arxiv_2603_02690/OptionAMappingIntegrity.lean` | **Remark 3 (Option A)** HMAC-authenticated game (`mapOptAGame`), Argon2id inverter reduction, and inverter PPT certificate. |
| `Papers/arxiv_2603_02690/OptionAMappingIntegrityPrf.lean` | Option A PRF distinguisher (`mapOptAToPrfDistinguisher`) and uniform strict oracle-PPT certificate (`isOraclePPT_mapOptAToPrfDistinguisher`). |
| `Papers/arxiv_2603_02690/OptionAMappingIntegrityReal.lean` | Option A absorbing-game equivalence and real-PRF coupling (`decoupledOptA_le_prfRealGame`). |
| `Papers/arxiv_2603_02690/OptionAMappingIntegritySecurity.lean` | **Remark 3 (Option A)** security bounds (`remark_option_a_mapping_integrity`, `_minEntropy`, `_negligible`). |
| `Papers/arxiv_2603_02690/RollbackSafety.lean` | **Definition 3** (`def:roll`), `rollGame`, reductions (`rollToMapAdversary`, `rollToCollisionFinder`), and PPT certificates. |
| `Papers/arxiv_2603_02690/RollbackSafetySecurity.lean` | **Theorem 3** (`theorem_rollback_safety`, `_exists`, `_negligible`). |
| `Papers/arxiv_2603_02690/Witnesses.lean` | Concrete non-degenerate instances (`concreteAEAD`, `concretePrimitives`, `concreteExplicitSig`) and joint-hypothesis theorem witnesses. |

## Paper-to-Lean 1:1 Correspondence

| Source Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2603_02690.*`) |
| :--- | :--- |
| Table 1 (`tab:artifacts`, `main.tex:252–268`) | `BackupArtifact`, `LocalArtifact`, `VADARPrimitives.sealBackupArtifact`, `VADARPrimitives.sealLocalArtifact` |
| Eq. (1) (`eq:salt-lookup`, `main.tex:285–288`) | `lookupSaltDomain`, `lookupSaltInput`, `VADARPrimitives.lookupSalt` |
| Eq. (2) (`eq:klookup`, `main.tex:290–294`) | `VADARPrimitives.lookupKey` |
| Eq. (3) (`eq:ksealroot`, `main.tex:299–302`) | `VADARPrimitives.sealRootKey` |
| Eqs. (4)–(6) (`eq:ksa`, `eq:kidx`, `eq:kreg`, `main.tex:308–321`) | `sa2SealInfo`, `discoveryIndexInfo`, `registryAuthInfo`, `VADARPrimitives.sealingKey`, `VADARPrimitives.indexKey`, `VADARPrimitives.regAuthKey`, domain-separation theorems (`discoveryIndexInfo_ne_registryAuthInfo`, etc.) |
| Eq. (7) (`eq:did`, `main.tex:335–339`) | `discoveryIdInput`, `discoveryIdInput_injective`, `VADARPrimitives.discoveryId` |
| Table 2 (`tab:sa2`, `main.tex:370–388`) | `Argon2Params`, `AEADScheme`, `BackupArtifact`, `encBackupArtifact`, `VADARPrimitives.openBackupArtifact_sealBackupArtifact` |
| Eq. (8) (`eq:klocal`, `main.tex:392–396`) | `localSealInfo`, `VADARPrimitives.localSealingKey`, `VADARPrimitives.openLocalArtifact_sealLocalArtifact` |
| Table 3 (`tab:record`, `main.tex:409–424`) | `RegistryRecord`, `RegistryOp`, `RegistryState`, `applyRegistryOp`, `registry_reject_overwrite`, `registry_reject_rollback`, `registry_owner_immutable_and_ver_monotone`, `registry_accept_registered_implies_valid_auth` |
| Eq. (9) (`eq:auth-hmac`, `main.tex:434–439`) | `authMessage`, `optAPad`, `optATag`, `optAVerify`, `optARegVerify` |
| Eq. (10) (`eq:auth-sig`, `main.tex:452–457`) | `authMessage`, `deleteMessage`, `authMessage_injective`, `authMessage_ne_deleteMessage` |
| Flows 1–3 & Remark 2 (`main.tex:486–573`) | `registerFlow1`, `recoverFlow2`, `updateFlow3SamePassphrase`, `recoverability_after_same_passphrase_update`, `updateFlow3RotatePassphrase`, `recoverability_after_rotated_passphrase_update` |
| Definition 1 (`def:enum`, `main.tex:583–597`) | `EnumAdversary`, `enumRealGame`, `enumIdealGame`, `enumAdvantage`, `enumGuessingAdvantage`, `enumAdvantage_eq_two_mul_enumGuessingAdvantage` |
| Definition 2 (`def:map`, `main.tex:599–614`) | `first_registration_atomic_binding`, `MapRAdversary`, `mapRGame`, `mapRAdvantage`, `MapDAdversary`, `mapDGame`, `mapDAdvantage` |
| Definition 3 (`def:roll`, `main.tex:616–628`) | `RollbackAdversary`, `clientAccepts`, `rollWin`, `runHonestUpdates`, `rollGame`, `rollAdvantage` |
| **Theorem 1** (`thm:enum`, `main.tex:634–668`) | `theorem_enumeration_resistance`, `theorem_enumeration_resistance_minEntropy`, `theorem_enumeration_resistance_negligible`, `isOraclePPT_enumToPrfDistinguisher`, `isOraclePPT_enumToArgonInverter` |
| **Theorem 2, Model (R)** (`thm:map`, `main.tex:670–712`) | `theorem_mapping_integrity_random_key`, `theorem_mapping_integrity_random_key_negligible`, `isOraclePPT_mapRToForger` |
| **Theorem 2, Model (D)** (`thm:map`, `main.tex:670–712`) | `ExplicitCoinWordSignature`, `theorem_mapping_integrity_passphrase_derived`, `theorem_mapping_integrity_passphrase_derived_minEntropy`, `theorem_mapping_integrity_passphrase_derived_negligible`, `isOraclePPT_mapDToForger`, `isOraclePPT_mapDToArgonInverter` |
| **Remark 3 (Option A)** (`main.tex:714–720`) | `remark_option_a_mapping_integrity`, `remark_option_a_mapping_integrity_minEntropy`, `remark_option_a_mapping_integrity_negligible`, `isOraclePPT_mapOptAToPrfDistinguisher`, `isOraclePPT_mapOptAToArgonInverter` |
| **Theorem 3** (`thm:roll`, `main.tex:722–770`) | `theorem_rollback_safety`, `theorem_rollback_safety_exists`, `theorem_rollback_safety_negligible`, `isOraclePPT_rollToMapAdversary`, `isPPT_rollToCollisionFinder` |
| **Corollary 1 (Recoverability — G1)** (`main.tex:772–779`) | `corollary_recoverability` |

## Upstream Declarations Reused

- **`CslibFrontier`**: `Cslib.Crypto.WordSignatureScheme` (`.eufCmaGame`, `.EUFCMA`, `.verify_sign`, `.toSignatureScheme`), `Cslib.Crypto.PseudorandomFunctionOver`, `Cslib.Crypto.prfRealGame`, `Cslib.Crypto.prfIdealGame`, `Cslib.Crypto.CollisionResistant`, `Cslib.Crypto.collisionGame`, `Cslib.Crypto.isCollision`, `Cslib.Crypto.Game` (`.advantage`, `.succProbability`, `.advantage_triangle`), `Cslib.Crypto.Negligible`, `Cslib.Probability.IsPPT`, `Cslib.Probability.IsPPTOn`, `Cslib.Probability.IsOraclePPT`, `Cslib.Probability.IsOraclePPTOn`, `Cslib.Probability.PMF.minEntropy`, `Cslib.OracleComp`, `Cslib.ProbComp`, `Cslib.ProbOracleComp`, `Cslib.BitString`, `Turing.MultiTapeTM.ComputableInPolyTime`, `Turing.MultiTapeTM.Decoder`, `Turing.MultiTapeTM.encPair`/`encList`/`encNat`/`encUnary`/`encBits`/`encBool`/`encOption`.
- **`Mathlib`**: `PMF`, `ℝ≥0`, `ℝ≥0∞`, `Real.rpow`, `tsum` bounds, `List` / `Fin` / `Function.update` algebra.
