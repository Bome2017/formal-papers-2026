# Formalization of *Distributional Quantum Query Complexity* (`arXiv:2610.06835`)

Lean 4 (`v4.36.0`) formalization of Shalev Ben-David and M. H. Ebtehaj, *"Distributional Quantum Query Complexity"* (`arXiv:2610.06835`, 2026), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) across 30 modular files under `Papers/arxiv_2610_06835/` exported by [`Papers/arxiv_2610_06835.lean`](Papers/arxiv_2610_06835/).

## Source & Attribution

- **Title**: *Distributional Quantum Query Complexity*
- **Author(s)**: Shalev Ben-David, M. H. Ebtehaj
- **Copyright**: Copyright © 2026 Shalev Ben-David, M. H. Ebtehaj (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.06835 (`arXiv:2610.06835`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview of Formalized Results

The formalization covers all compiled results in Sections 2–9 and Appendices A–D of `arXiv:2610.06835`:

### Section 2: Preliminaries (`MatrixAnalysis`, `Fidelity`, `Optimization`, `QueryModel`, `QuantumChannels`)

| Paper item | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Trace norm, Schur complement, Loewner monotonicity & convexity of inversion, Kraus channels, Hadamard channel, support replacement (`lem:channel-norm-contraction`, `thm:hadamard-channel`, `lem:adversary-support-replacement`) | `posSemidef_fromBlocks_iff_schur`, `posDef_inv_anti`, `posDef_inv_convex`, `inv_hadamard_le_hadamard_inv`, `channel_norm_contraction`, `hadamardChannel_exists_kraus`, `adversary_support_replacement` | `MatrixAnalysis.lean` |
| Root fidelity, Alberti's theorem (`thm:alberti`), Fuchs–van de Graaf with priors (`lem:Fuchs-van-de-Graaf-priors`), Helstrom's theorem, purified distance | `rootFidelity`, `rootFidelity_joint_concave`, `alberti_sqrt`, `alberti_additive`, `fuchs_van_de_graaf_priors`, `helstrom_with_priors`, `purifiedDistance_triangle` | `Fidelity.lean` |
| SDP weak & Slater strong duality, Sion's minimax theorem (`thm:sion-minimax`) | `sdp_weak_duality`, `slater_primal`, `slater_dual`, `sion_minimax_ereal`, `sion_minimax_real` | `Optimization.lean` |
| Quantum query algorithm model, Gram matrix conversion, one-query decomposition (`lem:one-query-decomposition`) | `QueryAlgorithm`, `CanConvert`, `canConvert_allOnes_iff`, `ProjMeas`, `one_query_decomposition` | `QueryModel.lean` |
| Kraus map data processing for trace norm and fidelity, partial trace norm bound, finite matrix tensor products | `krausMap_traceNorm_le`, `rootFidelity_krausMap_ge`, `opNorm_partialTraceLeft_state_le`, `matTensor_posSemidef`, `matTensorPow_posSemidef` | `QuantumChannels.lean` |

### Section 3: Distributional Quantum Query Complexity (`WitnessSets`, `FidelityCharacterization`, `DecisionSign`, `StateConversion`)

| Paper item | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Uhlmann's theorem (`thm:uhlmann`), $\mu$-witness sets $\mathcal{W}_f^\mu$, valid Gram sets $\mathcal{G}_{f,\varepsilon}^\mu$, compactness & convexity (`def:witness-set`, `def:valid-grams`, `lem:compactness-gmueps`, Appendix A) | `uhlmann_inner_le`, `uhlmann_exists_unitary`, `witnessSet`, `suppWitnessSet`, `validGramSet`, `witnessSet_convex`, `witnessSet_isClosed`, `suppWitnessSet_isCompact`, `validGramSet_convex`, `validGramSet_isCompact` | `WitnessSets.lean` |
| Fidelity characterization of distributional query complexity (`def:distributional-query-complexity`, `thm:fidelity-charecterization`) | `ComputesWithError`, `distQueryComplexity`, `computesWithError_iff_exists_validGram`, `fidelity_characterization` | `FidelityCharacterization.lean` |
| Sign-matrix characterization and trace-norm upper bound for Boolean decision problems (`lem:decision-sign-characterization`, `lem:trace-norm-upper-bound-for-boolean-functions`) | `decision_sign_characterization`, `trace_norm_upper_bound_for_boolean_functions` | `DecisionSign.lean` |
| Catalyst-reuse lemma and distributional state conversion theorem (`thm:catalyst-state-conversion`, `lem:catalyst-reuse`, Appendix B) | `catalyst_reuse_on`, `catalyst_state_conversion` | `StateConversion.lean` |

### Section 4: Distributional $\gamma_2$ Norm (`DistGamma2`, `DistGamma2Properties`, `DistGamma2WorstCase`, `DistGamma2Query`)

| Paper item | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Distributional $\gamma_2$ norm $\bar{\gamma}_2^\mu(B \mid \{Z_i\})$ and equivalent primal/dual/factorization formulations (`prop:equiv-avg-gamma2`) | `distGamma2`, `distGamma2_eq_hermitian_sSup`, `equiv_avg_gamma2` | `DistGamma2.lean` |
| Algebraic, Hadamard, and support-restriction properties (`prop:avggamma2-properties`, Appendix C.1) | `equiv_avg_gamma2_real`, `distGamma2_add_le`, `distGamma2_smul`, `distGamma2_hadamard_le`, `distGamma2_le_hadamard_filters`, `distGamma2_hadamard_both_le`, `distGamma2_support_restriction` | `DistGamma2Properties.lean` |
| Analogy between distributional and worst-case $\gamma_2$ norms (`prop:average-to-worst-gamma2`, `lem:max-over-dist`, Appendix D.1) | `max_over_dist`, `average_to_worst_gamma2` | `DistGamma2WorstCase.lean` |
| Query filter equivalence, hybrid lower bound, and algorithm construction from $\bar{\gamma}_2^\mu$ (`lem:equiv-avg-gamma2-query`, `prop:hybrid-gamma2`, `prop:distalg-from-avggamma2`) | `equiv_avg_gamma2_query`, `equiv_avg_gamma2_query_quotient`, `hybrid_gamma2_alg`, `hybrid_gamma2`, `distalg_from_avggamma2` | `DistGamma2Query.lean` |

### Section 5: Distributional Adversary Method (`DistAdversary`, `DistAdversaryDirectSum`)

| Paper item | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Distributional adversary bound $\mathrm{Adv}_\varepsilon^\mu(f)$, dual universal hardness certificate, recovery of worst-case adversary, and query bounds (`def:adv`, `lem:adv-universal-hardness-cert`, `prop:recovering-worst-case-adversary`, `adv-lowerbound`, `prop:adv-upperbound`, Corollary 5.5, Appendix D.2) | `distAdv`, `distAdv_attained`, `adv_universal_hardness_cert`, `recovering_worst_case_adversary`, `recovering_worst_case_adversary_decision`, `adv_lowerbound`, `adv_upperbound`, `adv_query_bounds`, `adv_query_bounds_bias` | `DistAdversary.lean` |
| Direct-sum theorem for the distributional adversary method (`thm:direct-sum-distributional-adversary`, `prop:direct-sum-lower-bound`, `prop:direct-sum-upper-bound`) | `direct_sum_lower_bound`, `direct_sum_upper_bound`, `direct_sum_distributional_adversary` | `DistAdversaryDirectSum.lean` |

### Section 6: Relaxed and Shaltiel-Free Adversary Methods (`RelaxedAdversary`, `RelaxedAdversaryBounds`, `ShaltielFree`)

| Paper item | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Relaxed adversary $\mathrm{rAdv}_\delta^\mu(f)$, compact restriction, and dual hardness certificates (`def:radv`, `lem:radv-compact-restriction`, `lem:radv-universal-hardness-cert`, Proposition 6.4) | `relaxedAdv`, `radv_compact_restriction`, `radv_universal_hardness_cert`, `radv_decision_dual` | `RelaxedAdversary.lean` |
| PSD repair lemma, comparison with $\mathrm{Adv}_\varepsilon^\mu$, and query complexity bounds (`prop:radv-upperbound`, `lem:radv-psd-repair`, `cor:radv-query-comparison`) | `adv_ge_radv_func`, `adv_ge_radv_decision`, `radv_psd_repair`, `radv_upperbound`, `radv_query_comparison_func`, `radv_query_comparison_decision` | `RelaxedAdversaryBounds.lean` |
| Shaltiel-free adversary $\mathrm{sfAdv}^{\nu_0,\nu_1}(g)$, monotonicity, and dual hardness certificate (`def:sfadv`, `lemma:sfadv-monotonicity`, `lem:dual-sfadv-hardness`) | `sfAdv`, `sfadv_monotonicity`, `dual_sfadv_hardness` | `ShaltielFree.lean` |

### Section 7: Composition Theorem (`CompositionLifting`, `Composition`)

| Paper item | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Composition matrix $G$, lifting channel $\mathcal{E}_\Gamma^\uparrow$, adjoint action, and filtered norm bounds (`def:composition-G`, `lem:G-properties`, `def:composition-lifting-map`, `lem:composition-channel-properties`, `lem:comp-adjoint-applications`, `lem:composition-filtered-norms`, Appendix C.2) | `CompDom`, `compInp`, `compDist`, `composition_filtered_norms` | `CompositionLifting.lean` |
| Adversary composition theorem, `TRIV` tightness, and distributional quantum query complexity composition theorem (`thm:composition-adversary`, `prop:composition-adversary-bounds`, `lem:triv-radv-certificate`, `prop:composition-triv-tightness`, `thm:composition-distributional-query`) | `composition_adversary_adv`, `composition_adversary_radv`, `triv_radv_certificate`, `triv_radv_amplification`, `composition_triv_tightness`, `composition_adversary`, `composition_distributional_query` | `Composition.lean` |

### Section 8: Filtered Fidelity, Multiplicative $\bar{\delta}_2^\mu$, and XOR Lemma (`FilteredFidelity*`, `Delta2Gamma2Connection`, `MultiplicativeGamma2`, `DistributionalXOR`)

| Paper item | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Filtered fidelity $\mathcal{F}_c(A, B \mid \{P_i\})$, minimax and dual formulations (`prop:equiv-filtered-fidelity`) | `filteredFidelity`, `equiv_filtered_fidelity` | `FilteredFidelity.lean` |
| Filtered fidelity properties: symmetry, homogeneity, monotonicity, supermultiplicativity, joint concavity, support invariance, data processing (`prop:filtered-fidelity-properties`, Appendix C.3) | `filteredFidelity_symm`, `filteredFidelity_smul`, `filteredFidelity_mono_c`, `filteredFidelity_tensor`, `filteredFidelity_joint_concave`, `filteredFidelity_kraus_ge` | `FilteredFidelityBasicProps.lean` |
| Sign-filter vanishing characterization (`prop:filtered-fidelity-properties` (xii)) | `filteredFidelity_signFilter_eq_zero_iff` | `FilteredFidelitySign.lean` |
| Log-log convexity and joint continuity of filtered fidelity (`prop:filtered-fidelity-properties` (iii), (vi)) | `filteredFidelity_log_log_convex`, `continuousOn_filteredFidelity` | `FilteredFidelityAnalytic.lean` |
| Connection between $\bar{\delta}_2^\mu$ and $\bar{\gamma}_2^\mu$ (`prop:delta2-gamma2-connection`, Appendix D.3) | `matLog_mono`, `delta2_gamma2_connection` | `Delta2Gamma2Connection.lean` |
| Multiplicative measure $\bar{\delta}_2^\mu$, tensorization, properties, and query lower/upper bounds (`def:filtered-delta2`, `prop:avgdelta2-properties`, `lem:filtered-delta2-lowerbound`, `lem:filtered-delta2-upperbound`) | `distDelta2`, `distDelta2_tensorPow`, `distDelta2_lowerSemicontinuousOn`, `avgdelta2_properties`, `filtered_delta2_lowerbound`, `filtered_delta2_upperbound` | `MultiplicativeGamma2.lean` |
| Decision-problem $\bar{\delta}_2^\mu$ bounds and distributional XOR lemma (`lem:decision-delta2-bounds`, `thm:distributional-xor`) | `decision_delta2_bounds`, `distributional_xor` | `DistributionalXOR.lean` |

### Section 9: Alberti Adversary Method and Direct-Product Theorem (`AlbertiAdversary`, `AlbertiAdversaryDuality`, `AlbertiDirectProduct`)

| Paper item | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Alberti adversary measure $\mathrm{AAdv}_\alpha^\mu(f)$, attainment, and max-relative entropy helpers (`def:aadv`) | `albertiAdv`, `maxSignDmax`, `albertiAdv_nonneg`, `albertiAdv_le_card`, `albertiAdv_attained` | `AlbertiAdversary.lean` |
| Dual universal hardness certificate for $\mathrm{AAdv}_\alpha^\mu(f)$ (`lem:aadv-universal-hardness-cert`) | `le_albertiAdv_of_dual_cert`, `aadv_universal_hardness_cert` | `AlbertiAdversaryDuality.lean` |
| Query complexity bounds, exact direct-product identity for $\mathrm{AAdv}_\alpha^\mu$, and direct-product theorem for distributional quantum query complexity (`prop:aadv-lowerbound`, `prop:aadv-upperbound`, `prop:aadv-direct-product`, `thm:direct-product-distributional-query`) | `aadv_le_distQueryComplexity`, `aadv_query_bounds`, `aadv_direct_product`, `direct_product_distributional_query` | `AlbertiDirectProduct.lean` |

## Upstream Libraries Reused

- **Mathlib**: `Matrix`, `Matrix.PosSemidef`, `Matrix.PosDef`, `Matrix.IsHermitian.spectral_theorem`, `Matrix.hadamard`, `CFC.sqrt`, `EuclideanSpace`, `LinearIsometryEquiv`, `ConvexOn` / `ConcaveOn` / `QuasiconvexOn` / `QuasiconcaveOn`, `Sion` (`exists_isMaxOn`, Sion minimax), Hahn–Banach separation (`geometric_hahn_banach_closed_point`), `Real.log`, `Real.logb`, `EReal`.
- **CslibFrontier**: `CslibFrontier.Foundations.LinearAlgebra.Matrix.PolarDecomposition`, `CslibFrontier.Foundations.LinearAlgebra.Matrix.Kronecker`, `CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace`, `CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing` (`Matrix.traceNorm` and related density-matrix primitives).

## Formalization Notes

- **Zero-denominator convention in Lemma 9.2 (`aadv_universal_hardness_cert`)**: In the dual characterization of $\mathrm{AAdv}_\alpha^\mu(f)$, feasible positive-definite matrices $\Gamma \succ 0$ satisfying $\Gamma \succeq I_{f^{-1}(s)}$ for all $s$ include diagonal matrices (such as $\Gamma = I$), for which $\max_i D_{\max}(\Gamma \circ S_i \| \Gamma) = 0$. For any such diagonal feasible matrix, $\Gamma_{x,x} \ge 1$ on every $x \in \Sigma$, so $\langle \Gamma, |\mu\rangle\langle\mu| \rangle \ge 1 \ge \alpha$ and $\log \alpha - \log \langle \Gamma, |\mu\rangle\langle\mu| \rangle \le 0$. Following the paper's convention that such certificates contribute at most $0$, we guard the ratio with `if maxSignDmax inp Γ = 0 then 0 else ...`, which agrees with the nonnegativity of $\mathrm{AAdv}_\alpha^\mu(f)$ and avoids division by zero.
- **Compact-truncation minimax argument in Lemma 9.2**: When exchanging $\inf_{W \in \mathcal{W}_f^\mu}$ and $\sup_{c > 1}$ in the strong-duality direction of `aadv_universal_hardness_cert`, the unbounded parameter domain $r = (\log c)^{-1} \in (0, \infty)$ is handled by applying Sion's minimax theorem on compact subintervals $[1/(n+1), n+1]$ for each $n \in \mathbb{N}$ and extracting a convergent subsequence of witnesses in the compact support-restricted witness set $\mathrm{suppWitnessSet}\ f\ \mu$. This avoids boundary discontinuities at $r \to 0^+$ or $r \to \infty$ while establishing the exact duality identity stated in the paper.
- **Uncompiled TeX sections**: Two propositions in `main.tex` (`prop:direct-sum-tightness` and `thm:direct-sum-distributional-query`) appear inside `\iffalse ... \fi` blocks in the source preprint and are not part of the compiled paper; correspondingly, they are omitted from the formalization.
- **Joint non-vacuity sanity checks**: Section `SanityWitnesses` at the end of [`AlbertiDirectProduct.lean`](Papers/arxiv_2610_06835/AlbertiDirectProduct.lean) compiles concrete instantiations of the adversary query bounds, direct-sum theorem, composition theorem (on 2-bit parity composed with 2-bit parity under balanced conditional distributions), distributional XOR lemma, Alberti adversary direct-product identity, and distributional query direct-product theorem on 2-bit Boolean parity under the uniform distribution.
