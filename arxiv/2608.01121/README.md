# Formalization of *Polynomial Time Quantum Approximation Schemes for Constrained Optimisation* (`arXiv:2608.01121v1`)

Lean 4 formalization of Chinonso Onah and Kristel Michielsen, *Polynomial Time Quantum Approximation Schemes for Constrained Optimisation* (`arXiv:2608.01121v1`).

## Source & Attribution

- **Title**: *Polynomial Time Quantum Approximation Schemes for Constrained Optimisation*
- **Author(s)**: Chinonso Onah, Kristel Michielsen
- **Copyright**: Copyright © 2026 Chinonso Onah, Kristel Michielsen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.01121 (`arXiv:2608.01121v1`); arXiv quant-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Mathematical coverage**: All definitions, algorithms, lemmas, propositions, theorems, and corollaries in Sections 2–4, Sections 6.1–6.3, and Appendices C.1–C.8 (`main.tex` through `\end{document}` and `app3.tex`) are formalized inside `namespace Papers.arxiv_2608_01121`.
- **Empirical / experimental sections**: Section 5 (superconducting hardware demonstrations on `ibm_brisbane` and `ibm_sherbrooke` for `QOptlib` TSP benchmarks, `fig:brisbane-feasible`, `fig:sherbrooke-feasible`) and the empirical/heuristic block-prefiltering and top-$L$ compression evaluations in Section 6.4 (`ssec:hh-algorithms`, `sec:hh-robustness`, `fig:empirical-runtimes`) and Appendix C.9 (`tab:full-hh-k3`, `tab:full-hh-k4`) are experimental benchmark reports outside the formal mathematical proof scope.

## Module Architecture & Source Correspondence

1. **`Papers/arxiv_2608_01121.lean`** — Root module re-exporting all nine submodules below.
2. **`Papers/arxiv_2608_01121/Defs.lean`** — Shared mathematical definitions:
   - OFM kernel, one-hot embedding, block-$XY$ mixer, CE--QAOA circuit and distribution (`def:kernel-requirement`, `eq:mixerm`, `sec:ce-qaoa-setup`, `eq:app-ce-state`): `oneHotWordEmbed`, `oneHotKet`, `oneHotSubspace`, `blockXYMixerHam`, `totalMixerHam`, `blockXYMixerUnitary`, `ceMixerUnitaryMat`, `ofmInitialState`, `OFMKernel`, `ceQAOAWordState`, `ceQAOAState`, `ceQAOADist`, `ceQAOAOptMass`, `assignmentFeasible`, `tspWordCost`, `tspTourCost`.
   - Dephased reference and Fejér objects (`eq:app-wrapped-phase`, `eq:app-phase-gap`, `eq:app-fejer`, `eq:app-factorization`): `torusDist`, `wrappedPhaseGap`, `paperFejer`, `fejerOffPeakBound`, `mixerTransitionMat`, `mixerEnvelope`, `optEnvelopeWeight`, `factorizedRefDist`.
   - Quantum channels and diamond norm: `kronIdSuperop`, `diamondNorm`, `depolarizingChannel`, `compBasisMeas`, `measProbDist`, `unitaryChannel`.
   - Feasibility repair, heavy hitters, and hybrid complexity classes (`eq:repair-def`, `def:heavy-hitter`, `def:HH`, `def:ptqas`, `def:fprasq`, `def:bounded-approx`): `permBoolMatrix`, `IsPermBoolMatrix`, `boolMatHammingDist`, `boolMatOverlap`, `IsNearestPerm`, `pushforwardDist`, `heavyHitterSet`, `empiricalFreq`, `empiricalHeavyHitters`, `ConstrainedMinFamily`, `IsPTQAS`, `IsStrongPTQAS`, `IsFPRASq`, `IsExactHitFPRASq`, `IsPromisedApproxScheme`.
3. **`Papers/arxiv_2608_01121/OFMKernel.lean`** — OFM kernel, block-$XY$ mixer properties, and parallel exchange depth:
   - One-hot subspace dimension and initial state normalization (`finrank_oneHotSubspace`, `isNormalizedState_ofmInitialState`).
   - Penalty-level partition and permutation invariance (`OFMKernel.penaltyLevel_disjoint`, `OFMKernel.comp_perm_mem_penaltyLevel_iff`, `OFMKernel.perm_comp_mem_penaltyLevel_iff`).
   - Block-$XY$ mixer invariance, self-adjointness, sharp operator norm bound, and block commutativity (`blockXYMixerHam_oneHotLift`, `norm_blockXYMixerHam_oneHotLift_le`, `norm_blockXYMixerHam_ofmInitialState`, `commutatorOp_blockXYMixerHam`).
   - Assignment and TSP specializations (`assignmentOFMKernel`, `tspOFMKernel`, `assignmentFeasible_equiv_perm`).
   - CE--QAOA unitarity, state normalization, and $O(p n)$ parallel exchange depth via edge coloring of $K_n$ (`ceMixerUnitaryMat_mem_unitaryGroup`, `ceProblemUnitaryMat_mem_unitaryGroup`, `isProbDist_ceQAOADist`, `exchangeCount_eq`, `exists_parallel_exchange_schedule`, `totalSequentialDepth_le`, `commutatorOp_exchangeTerm_eq_zero_of_disjoint`; `rem:gatedepth`).
4. **`Papers/arxiv_2608_01121/LipschitzNoise.lean`** — Diamond norm, CPTP contractivity, and noise-vs-depth bounds:
   - Diamond norm triangle inequality/submultiplicativity and CPTP trace-norm contractivity (`IsCPTP.traceNorm_map_le`, `IsCPTP.diamondNorm_le_one`, `diamondNorm_comp_fold_sub_le`).
   - Exact single- and two-qubit depolarizing diamond norm `(15/16)η` (`isCPTP_depolarizingChannel`, `half_diamondNorm_depolarizingChannel_sub_id`, `half_diamondNorm_depolarizingChannel_fin_four`).
   - Lipschitz total-variation bound (`lipschitz_noise_tv_bound`, `lem:lipschitz-noise`), combined circuit-compression and noise TV bound (`thm_combined_tv`, `thm:combined_tv`), threshold-vs-depth trade-off (`depth_vs_threshold_tradeoff`, `thm:depth_vs_threshold`), and threshold adjustment routine (`hhThresholdAdjust`, `hhThresholdAdjust_spec`, `hhThresholdAdjust_retains_opt`, `alg:HH-threshold`).
5. **`Papers/arxiv_2608_01121/HeavyHitters.lean`** — Classical and quantum-informed heavy-hitter theory:
   - Deterministic `1 / τ` cardinality bound (`card_heavyHitterSet_le`, `card_empiricalHeavyHitters_le`, `lem:HH-cardinality`) and worst-case sharpness (`heavyHitter_cardinality_sharp`, `prop:HH-sharp`).
   - Multiplicative Chernoff empirical retention (`empiricalFreq_lt_half_prob_le`, `heavyHitterSet_subset_empirical_prob_ge`, `heavyHitter_retention_of_sample_budget`, `lem:HH-retention`).
   - Margin-based Hoeffding/McDiarmid exact recovery and boundary counterexample (`exact_heavyHitter_recovery_of_margin`, `exists_margin_free_exact_recovery_failure`, `rem:HH-margin`).
   - Classical heavy-hitter post-processing runtime (`classical_HH_runtime_bound`, `classical_HH_retention_runtime`, `cor:HH-runtime`).
   - Quantum-informed threshold `τ_q = (c/4) n^{-k}` under TV noise and empirical sample retention (`quantum_informed_heavyHitter`, `thm:quantum-informed-HH`; `quantum_informed_empirical_retention`, `cor:quantum-informed-empirical`).
6. **`Papers/arxiv_2608_01121/FejerReference.lean`** — Dephased reference model and Fejér success bounds:
   - Cost-basis integral twirling and collapse to computational-basis measurement (`costDephasingChannel_int_eq_compBasisMeas`, `eq:app-dephasing`).
   - Doubly stochastic mixer transition matrix and uniform stationary behavior (`localMixerTransitionMat_mem_doublyStochastic`, `mixerTransitionMat_mem_doublyStochastic`, `mixerTransitionMat_mulVec_uniform`, `mixerTransitionMat_eq_prod_local`, `mixerTransitionMat_zero`, `lem:app-mixer-properties`).
   - Envelope probability validity (`isProbDist_mixerEnvelope`, `lem:app-envelope-prob`).
   - Wrapped phase gap positivity for integer spectra and Lebesgue-null degeneracy set (`wrappedPhaseGap_pos_int`, `volume_wrappedPhaseGap_eq_zero`, `rem:app-phase-gap`).
   - Fejér kernel identities and off-peak decay (`paperFejer_eq_sum_exp`, `paperFejer_eq_sin_div`, `paperFejer_le_fejerOffPeakBound`, `eq:app-Mp-bound`).
   - Factorized reference optimal-mass lower bound, inverse-polynomial corollary, and $O(\delta^{-1}\varepsilon^{-1/2})$ depth sufficiency (`factorizedRefDist_optMass_ge`, `thm:app-fejer-success`; `factorizedRefDist_optMass_ge_invPoly`, `factorizedRefDist_optMass_omega`, `cor:app-inverse-poly`; `fejerDepth_sufficient_of_invPoly`, `exists_fejerDepth_order_sqrt`, `cor:app-depth`).
7. **`Papers/arxiv_2608_01121/SamplingAndNPHQ.lean`** — PHQC sampling, NP-HQ post-processing, and noise robustness:
   - PHQC grid search and minimum-cost feasibility selection (`phqcGridSelect`, `phqcGridSelect_spec`, `phqcGridSelect_opt_of_hit`, `alg:PHQC`).
   - I.i.d. hit/no-hit exponential bounds (`one_sub_pow_le_exp_neg`, `nohit_prob_eq_one_sub_pow`, `phqc_nohit_bound`, `phqc_hit_prob_ge`, `lem:phqc-nohit`).
   - PHQC exact-recovery and polynomial runtime guarantees (`thm_phqc_exact`, `thm_phqc_exact_constrainedMinFamily`, `thm_phqc_exact_ceQAOA`, `phqc_poly_shot_runtime_bound`, `thm:phqc-exact`).
   - NP-HQ deterministic repair + scoring loop and $O(S n^3)$ post-processing bound (`nphqPostProcess`, `nphqPostProcess_spec`, `nphqPostProcess_opt_of_hit`, `nphq_postprocess_decomposed_ops_bound`, `alg:NP-HQ`).
   - Noise-robust optimal mass and shot complexity (`thm_noise_robust`, `thm_noise_robust_cptp`, `thm:noise_robust`) and per-layer error threshold (`eps_th_bound`, Appendix C.7 / `app3.tex`).
8. **`Papers/arxiv_2608_01121/Repair.lean`** — Feasibility repair via Hungarian projection and column swap:
   - Hamming-to-overlap equivalence (`boolMatHammingDist_permBoolMatrix_add_two_mul_overlap`, `isNearestPerm_iff_forall_boolMatOverlap_le`, `lem:hamming-matching`).
   - Verified $O(n^3)$ Hungarian nearest-permutation repair (`hungarianRepair`, `isNearestPerm_hungarianRepairPerm`, `isPermBoolMatrix_hungarianRepair`, `hungarianRepairSteps_le`, `hungarianRepairWord_mem_assignmentFeasible`, `alg:hungarian-repair`).
   - Idempotency (`hungarianRepair_of_isPermBoolMatrix`, `hungarianRepair_idem`, `lem:idempotent`).
   - Subset monotonicity, TV contraction, and optimal-mass preservation (`sum_le_sum_pushforwardDist_of_eqOn`, `measureReal_le_map_of_eqOn`, `lem:repair-monotone-set`; `tvDistVec_pushforwardDist_le`, `lem:tv-contraction`; `sum_perm_le_sum_pushforwardDist_hungarianRepair`, `lem:repair-monotone`; `le_pushforwardDist_hungarianRepair_perm`, `cor:mass-monotone`).
   - $O(n)$ column-swap TSP repair and additive cost bounds (`swapRepair`, `swapRepairSteps_le`, `swapRepair_of_injective`, `tspTourCost_swapRepair_le`, `tspTourCost_swapRepair_sub_tspOFMKernel_optCost_le`, `lem:swap-repair`).
9. **`Papers/arxiv_2608_01121/ApproximationSchemes.lean`** — `FPRAS_q`, `PTQAS`, promised fallback, and NISQ solvability:
   - Multi-shot `NP-HQ` output distribution (`nphqPick`, `nphqShotOutputDist`, `nphqShotOutputDist_opt_mass_ge`, `sum_optSet_le_pushforward`).
   - Noiseless and noisy exact-hit `FPRAS_q` and strong `PTQAS` guarantees (`nphq_isStrongPTQAS`, `nphq_isExactHitFPRASq`, `nphq_tsp_exactHitFPRASq`, `thm:ehqc-fprasq-exact`; `nphq_noisy_isStrongPTQAS`, `nphq_noisy_isExactHitFPRASq`, `nphq_cptp_noisy_isExactHitFPRASq`, `cor:ehqc-fprasq-noisy`).
   - Promised multiplicative $(1+\varepsilon)$ fallback via additive repair and bounded aspect ratio (`additive_repair_to_multiplicative_fallback`, `promised_fallback_conditioned_on_miss`, `boundedAspectRatioTSP`, `tsp_swapRepair_isPromisedApproxScheme`, `tsp_hungarian_isPromisedApproxScheme`, `prop:promised-fallback`).
   - Concrete NISQ gate/circuit oracle model and solvability on $n^2$ qubits (`NISQGate`, `zeroStateDensity`, `IsNISQSolvableModel`, `cor_ehqc_in_nisq`, `cor:ehqc-in-nisq`).
10. **`Papers/arxiv_2608_01121/QuantumClassicalSeparation.lean`** — Complexity separation and classical oracle limits:
    - Inverse-polynomial one-sided amplification into `Computability.InBPP` (`amplifiedTrialVerifier`, `bpp_amplify_one_sided_inverse_poly`).
    - Classical "sample + Hungarian" reduction (`ClassicalTrialHitSpec`, `promise_search_inBPP_of_classical_sampler`, `npSubsetBPP_of_promise_reduction`) and quantum-classical separation under `¬ Computability.NPSubsetBPP` (`thm_qc_gap`, `nonvacuity_qc_gap_quantum`, `thm:qc-gap`).
    - Structural classical oracle hierarchy `(A)` unconstrained `2^{n^2}`, `(B)` row-one-hot `n^n`, and `(C)` uniform permutation `n!` (`OracleModelKind`, `OracleModelKind.card_sampleMat`, `uniformPerm_fixedOpt_prob_eq_inv_factorial`, `uniformPerm_finset_prob_lt_inv_poly`, `OracleClassicalSamplerSpec`, `thm_no_classical_sampler`, `thm_no_classical_sampler_of_isNPHard`, `thm:no-classical-sampler`).
