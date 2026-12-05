# On the Bit Error Rate Fluctuation Induced by Multipath Interference in the Coherent Regime for Intra Data Center Applications

Lean 4 formalization of Wing-Chau Ng and Scott Yam, *On the Bit Error Rate Fluctuation Induced by
Multipath Interference in the Coherent Regime for Intra Data Center Applications*
(`arXiv:2603.20995v1`), proved under standard Lean axioms.

## Source & Attribution

- **Title**: *On the Bit Error Rate Fluctuation Induced by Multipath Interference in the Coherent Regime for Intra Data Center Applications*
- **Author(s)**: Wing-Chau Ng, Scott Yam
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2603.20995 (`arXiv:2603.20995v1`); arXiv cs.IT (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All definitions, intermediate lemmas, and theorems in `Papers/arxiv_2603_20995/` are formalized in
`namespace Papers.arxiv_2603_20995` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). The formalization covers the analytical formulation in Section 2, the constellation
dilation and contraction proofs in Section 2.1, and the analytical coherent-regime vs.
decorrelation-regime bit error rate fluctuation and phase-averaging properties in Section 3 (the
Monte Carlo numerical simulation traces in Section 3 are empirical simulation plots).

## Section-to-Module Mapping

| Source Section | Lean Module | Mathematical Content |
|:--- |:--- |:--- |
| Section 2 & Section 3 parameters | `Papers/arxiv_2603_20995/PhasorModel.lean` | PAM-4 constellation $\mathscr{D} = \{-1.5, -0.5, 0.5, 1.5\}$ (`pam4Level`), Gray-code bijection (`pam4GrayEncode`, `pam4GrayDecode`, `pam4GrayDecode_adjacent_hamming_one`), round-trip delay $\tau = n L / c$ (`roundTripDelay`), complex signal and single-reflection interferer field phasors (`signalPhasor`, `interfererPhasor`), phase offset $\Phi = \omega_o\tau - \Delta\omega t + \Delta\omega\tau$ (`mpiPhaseOffset`), square-law photodetection expansion (`normSq_signalPhasor_add_interfererPhasor`, `receivedSignal`), extinction ratio (`extinctionRatioLinear`, `extinctionRatioDB`), signal-to-interference ratio $\mathrm{SIR} = -20\log_{10}\rho$ (`sirDB`, `mpiAmpOfSirDB`), and physical link carrier `OpticalMpiLink` instantiated on `paperNominalLink` and `paperBenchmarkLink`. |
| Section 2.1 & Section 3 | `Papers/arxiv_2603_20995/ConstellationDilation.lean` | Common-mode modulated PAM-4 reference curves (`mpiReferenceLevel`, `mpiReferenceLevel_succ_sub`), mean-field MPI-impaired PAM-4 levels $R_i$ (`mpiConstellationLevel`, `mpiConstellationLevel_two`, `mpiConstellationLevel_three`), self-amplitude modulation increment (`samIncrement`, `samIncrement_strictAnti`), adjacent Euclidean distance $\Delta R_k = R_{k+1} - R_k$ (`mpiAdjacentDistance`, `mpiAdjacentDistance_eq`, `mpiAdjacentDistance_two_eq`), constellation dilation at $\Phi = 0$ (`mpiAdjacentDistance_two_zero_zero`, `one_lt_mpiAdjacentDistance_zero_zero`), constellation contraction at $\Phi = \pi$ (`mpiAdjacentDistance_two_pi_zero`, `mpiAdjacentDistance_pi_zero_lt_one`), universal two-sided bounds (`mpiAdjacentDistance_mem_Icc`), strict monotonicity across the principal phase-offset grid $\{0, \pi/4, \pi/2, 3\pi/4, \pi\}$ (`principalPhaseOffset`, `strictMono_pam4CoherentBer_principalPhaseOffset`), coherent-regime BER bounds (`pam4CoherentBer_mem_Icc`), and decorrelation-regime ($L \gg L_c$) phase-offset invariance (`intervalIntegral_mpiEnvelope_eq_zero`, `phaseAvg_mpiConstellationLevel`, `phaseAvg_mpiAdjacentDistance`, `intervalIntegral_pam4CoherentBer_eq`). |
