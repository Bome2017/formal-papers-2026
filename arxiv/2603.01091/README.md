# On the Practical Feasibility of Harvest-Now, Decrypt-Later Attacks (`arXiv:2603.01091`)

## Source & Attribution

- **Title**: *On the Practical Feasibility of Harvest-Now, Decrypt-Later Attacks*
- **Author(s)**: Javier Blanco-Romero, Florina Almenares Mendoza, Carlos García Rubio, Celeste Campo, Daniel Díaz Sánchez
- **Copyright**: Copyright © 2026 Javier Blanco-Romero, Florina Almenares Mendoza, Carlos García Rubio, Celeste Campo, Daniel Díaz Sánchez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.01091 (`arXiv:2603.01091v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes the mathematical, cryptographic, and economic models of `arXiv:2603.01091v1` in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

- **In scope (formalized unconditionally):** All eight numbered equations (Eqs. (1)–(8)), the analytical protocol-overhead asymptotes and minimal-archive bounds (Appendix B, Table 3), the global harvest table calculations (Table 2) and analytical 10-year parameter-box envelope, the Shannon-entropy ciphertext incompressibility floor, discrete-logarithm recovery against ephemeral Diffie–Hellman, static key transport collapse, TLS 1.3 `KeyUpdate` and pure-PSK / 0-RTT compromise cascades vs. SSH / PSK-DHE independent fresh-DH epoch isolation, transcript-hash boundary separation, padded record asymptotic negligibility, and storage-vs-quantum economic axis asymmetry.
- **Out of scope (empirical / experimental):** OpenSSL/OpenSSH loopback packet-capture measurements, testbed keylog verification runs, and empirical Monte Carlo sampling plots (Figs. 1, 2, 4, and 5).

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2603_01091.Defs` | Core definitions for Eqs. (1)–(8) and canonical TLS 1.3, SSH, and QUIC framing profiles |
| `Papers.arxiv_2603_01091.CryptoRecovery` | Mosca's inequality, Shannon-entropy ciphertext incompressibility, DH/DL recovery, static key transport, `KeyUpdate`, PSK cascade, and fresh-DH isolation |
| `Papers.arxiv_2603_01091.StorageModel` | Storage model collapse, overhead expansion, framing asymptote limit, small-payload divergence, SSH alignment padding, and minimal-archive bounds |
| `Papers.arxiv_2603_01091.StorageEconomics` | Table 2 verification, exact closed forms, finite differences, convexity, monotonicity, and 10-year box envelope for Eq. (6) |
| `Papers.arxiv_2603_01091.Mitigation` | Partial-decryption rekeying multiplier (Eq. (7)), wire-overhead limit, workload composability, TLS 1.3 padding (Eq. (8)), and economic asymmetry |
| `Papers.arxiv_2603_01091` | Root re-export module |

## Upstream Library Reuse

This formalization builds directly on canonical `Mathlib`, `Cslib`, and `CslibFrontier` carriers and theorems:

- `Cslib.BitString`, `Cslib.BitString.card` (`Cslib.Foundations.Data.BitString`, `CslibFrontier.Foundations.Data.BitString.Basic`)
- `Cslib.Probability.PMF.entropy`, `PMF.conditionalEntropy`, `PMF.entropy_ge_of_dist_uniform`, `PMF.entropy_ge_of_dist_uniform_le`, `PMF.entropy_map_of_injOn`, `PMF.entropy_le_log_card`, `PMF.entropy_pi`, `PMF.iid` (`CslibFrontier.Probability.Entropy`, `CslibFrontier.Probability.Entropy.BitString`, `CslibFrontier.Probability.Entropy.Pi`, `CslibFrontier.Probability.IID`, `Cslib.Probability.StatisticalDistance`)
- `Cslib.Crypto.PrimeOrderGroupFamily`, `PrimeOrderGroupFamily.dhExecution`, `PrimeOrderGroupFamily.dhKeyExchange`, `PrimeOrderGroupFamily.mem_support_dhExecution`, `PrimeOrderGroupFamily.dhKeyExchange_correct` (`CslibFrontier.Crypto.Computational.KeyExchange`)
- `Cslib.Crypto.dlToCDH`, `Cslib.Crypto.dlAdvantage`, `Cslib.Crypto.cdhAdvantage`, `Cslib.Crypto.dlAdvantage_le_cdhAdvantage_dlToCDH` (`CslibFrontier.Crypto.Computational.DiffieHellman.Finite`)

## Source-to-Lean Correspondence

All declarations live in `namespace Papers.arxiv_2603_01091`.

| Source item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Eq. (1), Mosca's inequality (Section 3, Section 5.3) | `moscaUrgent`, `moscaUrgent_iff_gt_sub`, `moscaUrgent_mono`, `moscaUrgent_of_longLived_data` |
| Ciphertext Shannon-entropy floor (Section 5.1) | `ciphertext_lossless_compression_lower_bound`, `ciphertext_lossless_compression_ge_sub_two`, `uniform_ciphertext_incompressible`, `uniform_ciphertext_bytes_incompressible` |
| Quantum DL recovery on DH (Section 4) | `dh_sharedSecret_recovered_by_dlOracle`, `dhKeyExchange_recovered_by_dlOracle`, `dl_to_cdh_advantage_bound` |
| Static RSA collapse (Section 4.2, Section 6.2) | `StaticKeyTransport`, `staticKeyTransport_single_key_breaks_all_sessions` |
| TLS 1.3 `KeyUpdate` chain (Section 4.3, Section 6.3.2) | `keyUpdateEpoch`, `keyUpdate_chain_determined_by_initial_dl`, `keyUpdate_chain_entropy_le_single_epoch`, `keyUpdate_chain_conditionalEntropy_eq_zero` |
| TLS 1.3 pure-PSK & 0-RTT cascade (Appendices A.1–A.2) | `pskCascadeRMS`, `pskCascadeEarlySecret`, `pskCascade_determined_by_originating_dl`, `pskCascade_entropy_le_single_origin`, `transcriptHash_boundary_distinct` |
| SSH & PSK-DHE fresh-DH epoch isolation (Section 4.5, Section 6.3) | `freshDh_epochs_joint_entropy`, `freshDh_uncompromised_conditional_entropy`, `freshDh_entropy_gt_keyUpdate_of_two_le` |
| Eqs. (2)–(3), per-session storage model (Section 5.1) | `FramingBreakdown`, `ProtocolFraming`, `exactSessionStorage`, `sessionStorage`, `exactSessionStorage_eq_sessionStorage_of_mean`, `exactSessionStorage_le_sessionStorage_of_le`, `streamSessionStorage_le_sessionStorage` |
| Eq. (4), expanded protocol overhead (Section 5.2) | `protocolOverhead`, `streamOverhead`, `protocolOverhead_eq_expanded`, `streamOverhead_eq_expanded`, `framingAsymptote_le_streamOverhead`, `streamOverhead_lt_framingAsymptote_add` |
| Eq. (5), framing asymptote & handshake invariance (Section 5.1–5.2) | `framingAsymptote`, `tendsto_streamOverhead_framingAsymptote`, `ProtocolFraming.tendsto_streamOverheadAt_asymptote`, `tendsto_protocolOverhead_of_packetRate`, `tendsto_streamOverhead_atTop_nhdsGT_zero`, `streamOverhead_handshake_reduction_tendsto_zero` |
| Appendix B & Table 3, minimal-archive bounds (Section 5.2, Appendix B) | `ssh_alignment_padding_mean`, `protocol_breakdowns_exact`, `framingAsymptote_sub`, `tls13_asymptote_bounds`, `ssh_asymptote_bounds`, `quic_asymptote_bounds`, `minimal_archive_gap_all_protocols` |
| Table 2 & annual 1% uncertainty band (Section 5.3) | `annualHarvestCost`, `annualHarvestCost_mono`, `harvestCost_table_values`, `annualHarvestCost_onePercent_uncertainty_envelope` |
| Eq. (6), cumulative storage cost & 10-yr envelope (Section 5.3) | `cumulativeCost`, `cumulativeCost_succ_sub`, `cumulativeCost_second_diff`, `cumulativeCost_eq_double_sum`, `cumulativeCost_strictMono_horizon`, `cumulativeCost_closed_form_eq_one`, `cumulativeCost_closed_form_ne_one`, `cumulativeCost_mono_params`, `cumulativeCost_tenYear_onePercent_envelope` |
| Eq. (7), SSH `RekeyLimit`, & `E · T_q` (Section 5.3, Section 6.3) | `quantumMultiplier`, `effectiveQuantumMultiplier`, `effectiveQuantumMultiplier_eq_one_of_le`, `effectiveQuantumMultiplier_eq_one_of_target_le`, `effectiveQuantumMultiplier_mono`, `ssh_effective_rekey_threshold_bounds`, `ssh_double_threshold_multiplier_bound`, `rekeyOverheadRatio_lt_div`, `tendsto_rekeyOverheadRatio`, `quantumWorkload_composable`, `ssh_rekey_latency_example` |
| Eq. (8), padded record length & Fig. 5 asymptotics (Section 6.4) | `paddedRecordLength`, `paddedSessionStorage`, `paddedRecordLength_eq_natDiv`, `paddedRecordLength_block_aligned`, `paddedRecordLength_bounds`, `paddedRecordLength_small_payload`, `paddedRecordLength_eq_unpadded_of_dvd`, `tls13_fullRecord_padding_sweep`, `tendsto_paddedSessionOverhead_asymptote` |
| Two-axis economic asymmetry (Section 6, Section 6.4, Section 8) | `storageInflation_costRatio_invariant`, `rekeying_quantum_to_wire_leverage_tendsto_atTop` |
