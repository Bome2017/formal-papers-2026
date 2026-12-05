# Synchronized DNA Sources for Unconditionally Secure Cryptography (`arXiv:2603.17149`)

Lean 4 formalization of the mathematical models, cryptographic security guarantees, combinatorial
bounds, digitization properties, attack-detection invariants, BCH mask reconciliation, and Bayesian
consensus Qscore derivations in *Synchronized DNA sources for unconditionally secure cryptography*
(`arXiv:2603.17149v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

Because the source preprint (`arXiv:2603.17149v1`, `main.tex`) is an experimental
molecular-biology and applied-cryptography manuscript presenting its quantitative claims in prose
and figure captions (with the referenced Supplementary Notes 1–8 and wet-lab datasets not bundled
in the arXiv TeX source), this formalization isolates and proves every mathematical construction
and security/coding/statistical property stated in `main.tex` while excluding purely empirical
measurements (sequencing throughput, NIST SP 800-90B empirical test outputs, and wet-lab reagents).

## Source & Attribution

- **Title**: *Synchronized DNA sources for unconditionally secure cryptography*
- **Author(s)**: Sandra Jaudou, Hélène Gasnier, Elias Boudjella, Marc Canève, Victoria Bloquert, Vasily Shenshin, Tilio Pilet, Sacha Gaucher, Soo Hyeon Kim, Philippe Gaborit, Gouenou Coatrieux, Matthieu Labousse, Anthony Genot, Yannick Rondelez
- **Copyright**: Copyright © 2026 Sandra Jaudou, Hélène Gasnier, Elias Boudjella, Marc Canève, Victoria Bloquert, Vasily Shenshin, Tilio Pilet, Sacha Gaucher, Soo Hyeon Kim, Philippe Gaborit, Gouenou Coatrieux, Matthieu Labousse, Anthony Genot, Yannick Rondelez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.17149 (`arXiv:2603.17149v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2603_17149` and are re-exported by
`Papers/arxiv_2603_17149.lean`:

| Module | Mathematical Scope |
| :--- | :--- |
| `Papers/arxiv_2603_17149/Defs.lean` | Quaternary DNA alphabet `Base`, Watson–Crick complement and `revComp`, 2-bit quaternary encoding `toTwoBits`, key-space cardinalities (`4^70 = 2^140`, `4^30`), `purineParity` / `fivePPD`, and column-wise binary mask assembly. |
| `Papers/arxiv_2603_17149/RandomnessAndOTP.lean` | Piling-up bias suppression for `kPPD`/`5PPD`, exact Boolean and `kPPD` min-entropy formulas on `Cslib.Probability.PMF.minEntropy`, Shannon OTP perfect secrecy on `Cslib.Crypto.Protocols.PerfectSecrecy.otp`, end-to-end DNA-OTP secrecy, and privacy amplification via `Cslib.Probability.IsTwoUniversal`. |
| `Papers/arxiv_2603_17149/ProtocolAndSecurity.lean` | Unique-index `DnaPad` sifting synchronization, zero payload leakage during sifting, 2-copy splitting and Attack Scenario 1 tripartite exclusion, UMI multiplicity classification, Attack Scenario 2 amplification necessity and binomial UMI anomaly law, and Fig. 3f interference index monotonicity. |
| `Papers/arxiv_2603_17149/ErrorCorrectionAndConsensus.lean` | BCH unique bounded-distance mask reconciliation on `PaperLib.InformationTheory.Coding.CyclicCode`, exact binomial tail and multi-block union bounds for decryption failure rate `≤ 2^(-128)`, and Bayesian Phred log-odds justification of the `-4.8` approximate consensus Qscore. |

## Source Correspondence (`main.tex`)

| Source Location (`main.tex`) | Claim / Construction | Lean Declaration(s) |
| :--- | :--- | :--- |
| `main.tex:73, 86, 91` | Shannon OTP perfect secrecy, uniform ciphertext, key-length bound | `dnaOtpScheme`, `dnaOtp_perfectlySecret`, `dnaOtp_ciphertextDist_uniform`, `dnaOtp_keySpace_ge`, `dnaBlockOtpScheme_ciphertextDist_uniform`, `dnaBlockOtpScheme_perfectlySecret`, `dnaFivePPDOtp_perfectlySecret` |
| `main.tex:97, 106, 118` | Quaternary DNA alphabet, Watson–Crick complement, 2-bit encoding (`A=00, G=01, C=10, T=11`) | `Base`, `Base.card_eq_four`, `Base.complement`, `Base.toTwoBits`, `revComp`, `revComp_revComp` |
| `main.tex:110, 152, 210` | Combinatorial DNA key space (`14 × 5` bases, `> 2^140 ≈ 10^42`) and `6`-block (`4^30 ~ 10^18`) indexing capacity | `card_dnaDomain`, `card_payloadSpace_eq_two_pow_140`, `two_pow_140_bounds`, `card_fullKeySpace_gt_two_pow_140`, `card_indexCapacity_sixBlocks` |
| `main.tex:115, 119, 200, 212` | Block-5 Purine Parity Digitization (`5PPD`), strand-orientation flip, 50/50 balance, column-wise mask assembly | `purineParity`, `fivePPD`, `purineParity_revComp`, `fivePPD_revComp`, `card_purineParity_eq`, `card_fivePPD_eq`, `assembleMaskBits`, `assembleMaskBitVec`, `hammingDist_assembleMaskBits_le` |
| `main.tex:119, 121–122` | Piling-up bias suppression and min-entropy of `5PPD` and assembled masks | `purineParity_bias_prod`, `abs_fivePPD_bias_le`, `minEntropy_bool_eq`, `minEntropy_purineParity_eq`, `le_minEntropy_fivePPD`, `minEntropy_fivePPD_uniform`, `minEntropy_assembleMaskBitVec_uniform`, `biasedFivePPD_witness` |
| `main.tex:108, 210, 212` | Unique-index sifting synchronization and zero payload leakage | `DnaPad`, `DnaPad.sift_sync`, `DnaPad.siftPayloads_mask_sync`, `sift_transcript_zero_payload_leakage` |
| `main.tex:106, 129, 135, 138, 142` | 2-copy splitting, Scenario 1 tripartite exclusion `(Alice ∩ Bob) ∩ Eve = ∅`, uncompromised UMI multiplicity | `tripartite_shared_empty_of_two_copy_split`, `disjoint_shared_eve_of_two_copy_split`, `card_holding_parties_le_copyCount`, `shared_multiplicity_eq_one_of_two_copy`, `unshared_of_multiplicity_ge_two_left`, `unshared_of_multiplicity_ge_two_right`, `card_shared_multiplicity_ge_two_eq_zero` |
| `main.tex:129, 135–138, 191–193` | Scenario 2 amplification necessity, binomial UMI anomaly law, privacy amplification, Fig. 3f interference index | `amplification_necessary_for_tripartite_leak`, `prob_bobPostCount_eq_zero`, `prob_bobPostCount_eq_one`, `prob_bobPostCount_ge_two`, `prob_bobPostCount_ge_two_pos_iff`, `oneCycle_copyAndReplace_anomalous_prob`, `privacyAmplification_conditional_bound`, `privacyAmplification_entropy_loss`, `interferenceIndex`, `interferenceIndex_strictAnti_sharedHighMult`, `molecularSecurity_nonvacuity_witness` |
| `main.tex:74, 102, 124–125` | BCH unique bounded-distance mask reconciliation, binomial tail, `≤ 2^(-128)` failure budget | `bch_minDist_ge`, `bch_unique_decoding`, `otp_bch_mask_reconciliation`, `bch_seven_four_single_error_witness`, `prob_bitErrorCount_eq`, `blockFailureProb_eq_binomialTail`, `multiBlock_failureProb_le`, `overall_decryptionFailure_le_two_neg_128` |
| `main.tex:208, 210` | Phred Bayesian log-odds consensus and `-4.8` penalty approximate Qscore | `phredError`, `readLikelihood`, `consensusLikelihood`, `approxConsensusQscore`, `ten_mul_logb10_three_lt`, `exact_logOdds_qscore_eq`, `approxConsensusQscore_le_idealized_logOdds`, `consensusQscore_nonvacuity_witness` |

## Upstream Reuse

This formalization builds directly on canonical shared definitions and theorems from upstream
libraries without duplicating them:

- **`Cslib`**: `Cslib.BitString`, `Cslib.Crypto.Protocols.PerfectSecrecy.otp`,
  `Cslib.Crypto.Protocols.PerfectSecrecy.otp_perfectlySecret`,
  `Cslib.Crypto.Protocols.PerfectSecrecy.otp_ciphertextDist_eq_uniform`,
  `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme.perfectlySecret_keySpace_ge`,
  `Cslib.Probability.PMF.uniformOfFintype`, `Cslib.Probability.PMF.posteriorDist_eq_prior_of_outputIndist`,
  and statistical distance `Cslib.Probability.PMF.instMetricSpace`.
- **`CslibFrontier`**: `Cslib.BitString.equivBitVec`, `Cslib.Probability.PMF.minEntropy`,
  `Cslib.Probability.PMF.iid`, `Cslib.Probability.PMF.piFin`, `Cslib.Probability.PMF.IsSource`,
  `Cslib.Probability.IsTwoUniversal.leftover_hash_conditional_of_isSource`, and
  `Cslib.Probability.IsTwoUniversal.leftover_hash_of_isSource_of_logb_le`.
- **`PaperLib` & `TauCeti`**: `TauCeti.cyclicCodeOfGenPoly`,
  `TauCeti.finrank_cyclicCodeOfGenPoly`, `TauCeti.mem_cyclicCodeOfGenPoly`, and
  `Set.hammingMinDist_le`.
- **`Mathlib`**: `hammingDist`, `Real.logb`, `Fintype.card`, `Finset.powersetCard`, and `PMF`.

## Formalization Notes

1. **Index block count phrasing (`main.tex:210`)**: The text refers to "fusing blocks 8-14 as an
   index ... (that is, 6 blocks originating from the index strand as index ...)" and states an
   indexing capacity of `$4^{30} \sim 10^{18}$`. Note that inclusive range `8..14` comprises `7`
   blocks (`35` nucleotides, capacity `4^35`), whereas `6` blocks of `5` nucleotides give `30`
   nucleotides and the stated capacity `4^30` (`card_indexCapacity_sixBlocks`). Both counts follow
   immediately from the general formula `card_dnaDomain`.
2. **Bayesian origin of the `-4.8` consensus Qscore penalty (`main.tex:208`)**: Because the
   referenced Supplementary Note 8 is not bundled in the staged source, `exact_logOdds_qscore_eq`
   reconstructs the exact 4-base Phred log-odds derivation showing that each non-majority base
   incurs a log-scale term `q_i + 10 * log₁₀(3) + 10 * log₁₀(1 - ε_i)`. Since
   `10 * log₁₀(3) ≈ 4.7712 < 4.8` (`ten_mul_logb10_three_lt`), subtracting `4.8` per non-majority
   read yields a conservative lower bound on the idealized pairwise log-odds against every rival
   base (`approxConsensusQscore_le_idealized_logOdds`).
3. **Ideal 2-copy boundary of the interference index (`main.tex:135 Fig. 3f`)**: Under an idealized
   error-free 2-copy split, zero shared keys have UMI multiplicity `≥ 2`
   (`card_shared_multiplicity_ge_two_eq_zero`), making the denominator of the Fig. 3f interference
   index zero. Accordingly, `interferenceIndex_pos` and
   `interferenceIndex_strictAnti_sharedHighMult` include the explicit positive-denominator
   assumptions matching the experimental regime where biomolecular imperfections produce nonzero
   baseline `i ≥ 2` counts (`main.tex:138`).
