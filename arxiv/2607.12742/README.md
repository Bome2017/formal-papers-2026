# Stability Buys Time: A Re-Keying Game for Encrypted Multi-Agent Control

Lean 4 (`v4.36.0`) formalization of the mathematical models, propositions, corollary, Stackelberg
equilibria, algebraic leakage structure, and closed-loop spectral stability results from
*Stability Buys Time: A Re-Keying Game for Encrypted Multi-Agent Control* (`arXiv:2607.12742`),
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Stability Buys Time: A Re-Keying Game for Encrypted Multi-Agent Control*
- **Author(s)**: Sai Sandeep Damera, John S. Baras
- **Copyright**: Copyright © 2026 Sai Sandeep Damera, John S. Baras (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.12742 (`arXiv:2607.12742`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formal mathematical statement in `main.tex` — Proposition 1
(`apte:prop:passive`), Remark 1 (`apte:rem:passive_calibration`), Proposition 2
(`apte:prop:window`), Corollary 1 (`apte:cor:floor`), the Phase-2 Stackelberg re-keying game
(`apte:eq:compromise`, `apte:eq:payoffs`, `apte:eq:tstar`), the OpenFHE flooding-horizon
correspondence (`apte:eq:hrk`, `apte:eq:flood`), the multi-agent Laplacian consensus/formation
spectral analysis (including all four exact closed-loop spectral radii in Table 1,
`apte:tab:sigmamax`), the CKKS negacyclic leakage system (`apte:eq:ckks`, `apte:eq:dec`,
`apte:eq:leak`, `apte:eq:encloop`), the Fisher information saturation vs. linear-growth
dichotomy (`apte:subsec:exp_rank`), and the exact per-topology numerical instantiations at
$\Delta = 2^{37}$ and $\Delta = 2^{59}$ (Figures 2 and 3) — is proved under standard Lean axioms.

The empirical OpenFHE.jl simulation measurements reported in Section 6 (Monte Carlo position RMS
sweeps measuring $\sigma_{\max}$ and the $18$-dimensional $\chi^2$ observer-innovation detection
curve) are external experimental data rather than mathematical theorems; their measured values
($\sigma_{\max} \in \{0.30, 0.60, 0.75\}$, $e = 2^{14}$, $s = 30$) are taken as concrete inputs
when verifying the paper's numerical regime bounds and per-topology equilibria.

## Module Overview

- `Papers/arxiv_2607_12742.lean`: umbrella module re-exporting all five components.
- `Papers/arxiv_2607_12742/FleetControl.lean`: multi-agent dynamics (`SimpleGraph.lapMatrix`,
  `Matrix.kronecker`, `SimpleGraph.cycleGraph`, `SimpleGraph.boxProd`), universal Laplacian
  spectral bounds, consensus mean conservation and geometric disagreement contraction, Kronecker
  spectral-radius invariance, and exact closed-loop spectral radii for $C_9$, $C_3 \square C_3$,
  and $K_9$ (Table 1).
- `Papers/arxiv_2607_12742/CKKSLeakage.lean`: CKKS negacyclic ring
  $R_q = \mathbb{Z}_q[X]/(X^N + 1)$ via upstream `Cslib.Negacyclic` and
  `Cslib.Crypto.negacyclicEquiv`, approximate real decryption, full-rank single-ciphertext
  recovery via `Cslib.rotMatrix`, homomorphic closure under a fixed key, and cumulative Fisher
  trace saturation vs. linear growth.
- `Papers/arxiv_2607_12742/PassivePhase.lean`: Phase-1 passive baseline (Proposition 1 and
  Remark 1), OpenFHE flooding curve (`apte:eq:flood`), re-key horizon (`apte:eq:hrk`), and their
  exact mutual inversion.
- `Papers/arxiv_2607_12742/PrecisionWindow.lean`: Phase-2 precision window (Proposition 2),
  securability floor (Corollary 1), edge sensitivities, and exact bounds at $\Delta = 2^{37}$
  and $\Delta = 2^{59}$.
- `Papers/arxiv_2607_12742/RekeyingGame.lean`: Phase-2 Stackelberg re-keying game, strict
  dominance of aggressive manipulation, follower best-response trichotomy, unique equilibrium
  $T^\star$ on finite grids and positive integer cycles, bridge to upstream
  `Cslib.GameTheory.BimatrixGame`, cross-topology monotonicity independent of $a_s$, value of
  detection, and per-topology equilibrium instantiation (Figures 2 and 3).

## Formalized Results Map

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2607_12742.*`) |
| :--- | :--- |
| Dynamics & consensus (`apte:eq:agent`, `apte:eq:consensus`, L224–234) | `agentDynamicsStep`, `consensusMatrix`, `fleetConsensusMatrix`, `consensusMatrix_preserves_sum`, `consensusMatrix_pow_disagreement_contraction` |
| CKKS ring, decryption & loop (`apte:eq:ckks`, `apte:eq:dec`, `apte:eq:encloop`, L239–259) | `CKKSCiphertext`, `CKKSInvariant`, `approxDecrypt`, `ckks_homAdd_invariant`, `ckks_homSmul_invariant`, `ckks_homMatrixMul_invariant`, `error_of_approxDecrypt` |
| Leakage constraint & rank (`apte:eq:leak`, `apte:subsec:leakage`, `apte:subsec:exp_rank`, L302–306, L503) | `leakageMatrix`, `ckks_leakage_iff`, `ckks_leakage_rotMatrix_iff`, `ckks_leakage_adjoinRoot_iff`, `ckks_key_recovery_of_isUnit`, `ckks_single_ciphertext_full_rank`, `fisher_trace_saturates_of_contraction`, `fisher_trace_linear_growth_of_fresh` |
| Proposition 1: Passive baseline (`apte:prop:passive`, L348–355) | `optimalPassiveFlooding`, `passive_adversary_bestResponse`, `passive_feasibility_iff_at_max`, `passive_stackelberg_of_isLeast`, `proposition_passive_baseline`, `passive_baseline_openfhe` |
| Remark 1 (`apte:rem:passive_calibration`, L357–360) | `remark_passive_failure_of_large_budget` |
| OpenFHE flooding & re-key horizon (`apte:eq:hrk`, `apte:eq:flood`, L384–390) | `openfheRekeyHorizon`, `openfheFloodingLevel`, `openfheFloodingLevel_le_iff_le_rekeyHorizon`, `openfheRekeyHorizon_openfheFloodingLevel`, `openfheFloodingLevel_openfheRekeyHorizon` |
| Proposition 2: Precision window (`apte:prop:window`, L407–414) | `precisionThreshold`, `openfheRekeyHorizon_strictMono_delta`, `proposition_precision_window`, `proposition_precision_window_active_interior`, `precisionThreshold_ratio`, `precisionThreshold_anti_sigmaMax` |
| Corollary 1: Securability floor (`apte:cor:floor`, L416–419) | `securabilityFloor`, `corollary_securability_floor`, `securabilityFloor_ring_bounds`, `securabilityFloor_torus_bounds`, `securabilityFloor_complete_bounds`, `securabilityFloor_topology_order` |
| Re-keying game & equilibrium (`apte:eq:compromise`, `apte:eq:payoffs`, `apte:eq:tstar`, L426–444) | `Posture`, `RekeyingGame`, `RekeyingGame.optimalCadence`, `RekeyingGame.optimalNatCadence`, `RekeyingGame.aggressive_strictly_dominated`, `RekeyingGame.compromise_at_bestResponse_iff`, `stackelberg_equilibrium_eq_tstar`, `stackelberg_equilibrium_nat_cycles`, `RekeyingGame.bimatrix_pureBestResponse₂_iff`, `optimalCadence_mono_sigmaMax`, `value_of_detection_cadence_ge` |
| Table 1 closed-loop spectral radii (`apte:tab:sigmamax`, L477–492) | `ring9_formation_spectralRadius`, `torus9_nominal_formation_spectralRadius`, `torus9_nominal_not_schurStable`, `torus9_stabilized_formation_spectralRadius`, `complete9_formation_spectralRadius`, `table1_schur_stability_summary` |
| Regime map, Fig. 2 equilibria & Fig. 3(b) ledger (`apte:fig:decisionmatrix`, `apte:fig:regimemap`, L442, L513–531) | `operatingPoint_rekeyHorizons`, `referencePrecision_static_suffices`, `per_topology_equilibrium_instantiation`, `ring_leakage_ledger_behavior` |

## Modeling Details

- **Passive-phase minimum existence (`proposition_passive_baseline`)**: In `main.tex:350`,
  $Q_{\mathrm{break}}$ is stated to be monotonically increasing; existence of a least element
  $\sigma^\star \in \{\sigma \ge 0 : Q_{\mathrm{break}}(\sigma) \ge \overline{Q}\}$ uses the
  standard regularity assumptions that $Q_{\mathrm{break}}$ is continuous on $[0, \infty)$ and
  attains at least $\overline{Q}$ (both proved unconditionally for the OpenFHE curve in
  `passive_baseline_openfhe`). The pure-monotonicity admissibility criterion
  (`passive_feasibility_iff_at_max`) requires no continuity assumption.
- **Sharp dominance inequalities in Phase 2 (`stackelberg_equilibrium_eq_tstar`,
  `stackelberg_equilibrium_nat_cycles`)**: The informal condition $L_{\mathrm{key}} \gg
  c_{\mathrm{rk}}$ in `main.tex:436` is formalized by the sharp threshold
  $L_{\mathrm{key}} > c_{\mathrm{rk}} / T^\star$ (on discrete cycles $T^\star \ge 1$,
  $L_{\mathrm{key}} > c_{\mathrm{rk}}$ already suffices), together with
  $V_{\mathrm{key}} > c_{\mathrm{det}} (p_s - \alpha)$ ensuring the follower chooses the
  stealthy posture whenever $Q_{\mathrm{break}} / a_s \le T < Q_{\mathrm{break}}$.
- **Boundary conventions**: Phase 1 (`apte:prop:passive`) requires $Q_{\mathrm{break}}(\sigma)
  \ge \overline{Q}$ for key secrecy, whereas Phase 2 (`apte:eq:compromise`, `apte:eq:tstar`)
  defines compromise at $\lambda_a T \ge Q_{\mathrm{break}}(\sigma_{\max})$ and safe cadences by
  $a_s T < Q_{\mathrm{break}}(\sigma_{\max})$. Both sections are formalized with their exact
  inequalities from the source text.
