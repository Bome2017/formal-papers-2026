# Fidelity Estimation to a Known Quantum State Is Nearly Quadratic in the Smaller Rank

Lean 4 formalization of Gye Jin Lee and Sunghyeon Jo, *Fidelity Estimation to a Known Quantum State Is Nearly Quadratic in the Smaller Rank* (`arXiv:2608.01770`; source TeX title: *The Sample Complexity of Fidelity Estimation to a Known Rank-$r$ Reference State Is $\widetilde{\Theta}(r^2/\varepsilon^2)$*).

Every definition, lemma, proposition, theorem, and corollary in the compiled source manuscript (`main.tex`) is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2608_01770`, reusing canonical carriers from `Mathlib`, `TauCeti`, `Cslib`, and `CslibFrontier`.

## Source & Attribution

- **Title**: *Fidelity Estimation to a Known Quantum State Is Nearly Quadratic in the Smaller Rank*
- **Author(s)**: Gye Jin Lee, Sunghyeon Jo
- **Copyright**: Copyright © 2026 Gye Jin Lee, Sunghyeon Jo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.01770 (`arXiv:2608.01770`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2608_01770` and are exported through `Papers/arxiv_2608_01770.lean`:

| Module | Source section(s) | Contents |
| :--- | :--- | :--- |
| `Defs.lean` | §1–2 | Tensor powers, vectorization, block trace norm, TV/Hellinger affinity, quantum estimators, two-prior principle (`lem:bayes`), Gaussian concentration (`lem:gaussian-concentration`) |
| `BarycentricMoments.lean` | §3.1.1 | Barycentric moment cancellation (`lem:bary-cancel`), endpoint concentration (`lem:endpoint-concentration`) |
| `PacketCorrection.lean` | §3.1.2 | Quantitative packet correction (`lem:packet-correction`) and `B < 1` counterexample |
| `MomentTwins.lean` | §3.1 | Equal-weight moment twins (`prop:moment-twins`) |
| `WishartSchur.lean` | §3.2.1, App. A | Complex Wick tensor expectation (`eq:wick-tensor`), doubly correlated Wishart Schur moments (`lem:wishart-schur`) |
| `SchurTwirl.lean` | §3.2.2, App. B | Explicit local unitary twirl (`lem:twirl`) |
| `SchurBayes.lean` | §3.2.2 | Size-biased Schur--Bayes decomposition and TV identity (`prop:schur-bayes`) |
| `Indistinguishability.lean` | §3.3 | Expected long-cycle bound (`lem:long-cycles`), Cauchy cancellation (`prop:cauchy-cancel`), base indistinguishability (`cor:base-indist`) |
| `NuclearTails.lean` | §4.1 | Normalized nuclear-norm functional (`eq:T-def`), low-rank upper bound (`eq:low-T`), Ginibre/Wishart nuclear-norm lower tails (`lem:ginibre-nuclear`) |
| `Separation.lean` | §4.1 | Weighted exponential moment bound (`lem:weighted-exp`), size-biased tail control, conditioned nuclear-norm separation (`eq:base-gap`) |
| `Embedding.lean` | §4.2 | Direct-sum embedding `ω_{G,q}`, fixed rank-`r` reference `σ = P_T / r`, fidelity scaling (`eq:fidelity-embedding`), noncommutativity (`eq:noncommuting`) |
| `BinomialThinning.lean` | §4.2.1 | Occupation-sector isometries, orthogonal binomial thinning (`lem:binomial-thinning`), copy monotonicity (`eq:k-less-m`), binomial tail (`eq:bin-tail`), mixed-state trace-distance transfer (`eq:graph-trace-bound`) |
| `Main.lean` | §1, §5.1 | Estimator post-processing and purified lifting, Theorem 1.1 (`thm:main`), non-degenerate intended-domain witnesses |
| `SpectrumConsequences.lean` | §1, §5.2 | Normalized square-root trace estimation (`cor:half-power-intro`), TV continuity (`eq:T-TV-continuity`), quantum spectrum estimation (`cor:spectrum-intro`), rank-distance tail identity (`eq:rank-distance-tail`), two-sided rank testing (`cor:rank-testing`) |

## Main Results Map

| Paper item (`main.tex`) | Lean declaration (`Papers.arxiv_2608_01770.*`) |
| :--- | :--- |
| Theorem 1.1 (`thm:main`) | `fidelity_estimation_noncommuting_lower_bound`, `fidelity_estimation_sample_complexity` |
| Corollary 1.2 (`cor:half-power-intro`) | `sqrt_trace_estimation_lower_bound` |
| Corollary 1.3 (`cor:spectrum-intro`) | `spectrum_estimation_lower_bound` |
| Lemma 2.1 (`lem:bayes`) | `two_prior_binary_lower_bound`, `two_prior_lower_bound` |
| Eq. (`eq:tv-affinity`) | `tvDist_le_sqrt_one_sub_hellingerAffinity_sq` |
| Eq. (`eq:block-trace-norm`) | `traceNorm_sum_sigma_isometry_conj` |
| Lemma 2.2 (`lem:gaussian-concentration`) | `gaussian_concentration_real`, `gaussian_concentration_complex`, `gaussian_concentration_ginibre` |
| Proposition 3.1 (`prop:moment-twins`) | `exact_moment_twins` |
| Lemma 3.2 (`lem:bary-cancel`) | `barycentric_cancellation`, `baryProb_properties` |
| Lemma 3.3 (`lem:endpoint-concentration`) | `endpoint_concentration` |
| Lemma 3.4 (`lem:packet-correction`) | `quantitative_packet_correction` (and `packet_correction_counterexample_of_lt_one`) |
| Lemma 3.5 (`lem:wishart-schur`) | `ginibre_wishart_tensor_expectation`, `wishart_schur_moment` |
| Lemma 3.6 (`lem:twirl`) | `explicit_local_unitary_twirl` |
| Proposition 3.7 (`prop:schur-bayes`) | `schur_bayes_decomposition`, `traceDistance_sizeBiasedAvgPureState_eq_tv` |
| Lemma 3.8 (`lem:long-cycles`) | `expected_cycle_count_eq`, `expected_long_cycles` |
| Proposition 3.9 (`prop:cauchy-cancel`) | `cauchy_cancellation_bound` |
| Corollary 3.10 (`cor:base-indist`) | `base_indistinguishability_package`, `base_indistinguishability` |
| Eqs. (`eq:T-def`), (`eq:low-T`) | `rootFidelity_maximallyMixed_eq_sqrtTraceFunc`, `sqrtTraceFunc_eq_normalizedNuclear`, `normalizedNuclear_le_sqrt_of_rank_le` |
| Lemma 4.1 (`lem:ginibre-nuclear`) | `schatten_124_interpolation`, `ginibre_fourth_moment`, `ginibre_nuclear_norm_tail`, `wishartBaseLaw_nuclear_tail` |
| Lemma 4.2 (`lem:weighted-exp`) | `weighted_exp_sum_moment_bound`, `base_separated_priors_package` |
| Eqs. (`eq:omega-block`), (`eq:fidelity-embedding`), (`eq:noncommuting`) | `embeddedState_block_formula`, `rootFidelity_embeddedStateFin`, `embeddedStateFin_not_commute_refStateFin` |
| Lemma 4.3 (`lem:binomial-thinning`) | `orthogonal_binomial_thinning`, `traceDistance_binomial_thinning`, `traceDistance_avgEmbeddedMixedStateFin_le` |
| Eq. (`eq:T-TV-continuity`) | `abs_probSqrtTrace_sub_le_sqrt_two_tvDist` |
| Eq. (`eq:rank-distance-tail`) | `rankDistance_eq_tail_sum` |
| Corollary 5.1 (`cor:rank-testing`) | `rank_testing_lower_bound` |

## Upstream Library Reuse

This formalization builds directly on canonical definitions and theorems from `Mathlib`, `TauCeti`, `Cslib`, and `CslibFrontier`:

- **`CslibFrontier.Foundations.Quantum`** (`DensityMatrix`, `DensityMatrix.{FidelityTraceDistance,PurificationOverlap,TraceDistanceDataProcessing}`, `POVM`, `POVM.Density`) and **`Cslib.Quantum`**: `IsDensityMatrix`, `IsDensityMatrix.partialTraceRight`, `POVM`, `POVM.densityProb`, `helstrom_success_le`, `Matrix.traceNorm`, `Matrix.traceNorm_eq_max_re_trace`, `Matrix.re_trace_conjTranspose_mul_le_traceNorm`, and partial-trace trace-distance data processing.
- **`CslibFrontier.Foundations.LinearAlgebra.Matrix.PolarDecomposition`**: polar decomposition and singular-value / trace-norm helpers.
- **`TauCeti`**:
  - `TauCeti.Probability.Distributions.Gaussian.{Concentration,Multivariate}`: Gaussian concentration (`hasSubgaussianMGF_stdGaussian_sub_integral`) and standard Gaussian laws (used for Lemma 2.2).
  - `TauCeti.Probability.Distributions.Gaussian.ProperComplex.{Basic,MixedMoments,Modulus,Product}`, `TauCeti.Probability.Distributions.Gamma.Basic`, & `TauCeti.Analysis.Matrix.{Frobenius,MeasurableSpace}`: `properComplexGaussianScalar`, `properComplexGaussianMeasure`, complex Wick formula (`integral_prod_mul_prod_conj_sub_properComplexGaussianMeasure_eq_permanent`), Gamma laws for sums of squared complex Gaussian moduli (`map_sum_norm_sq_pi_properComplexGaussianScalar`), and matrix measurability/Frobenius structure.
  - `TauCeti.RepresentationTheory.Symmetric.{ClassSize,FrobeniusCharacteristic,Specht.{Character,Complex,Module,Orthogonality},TensorAction.{Basic,GeneralLinear}}` & `TauCeti.RingTheory.MvPolynomial.Symmetric.{PowerSum.Basic,Schur.{Basic,Cauchy}}`: `spechtChar`, `schurPoly`, Frobenius formula (`psumPart_eq_sum_spechtCharValue_smul_schurPoly`, `sum_spechtChar_smul_psumPart`), and the Cauchy identity.
  - `TauCeti.RepresentationTheory.ClassicalGroups.{TensorPower.Basic,UnitaryTrick,WeylModule.{Basic,Character}}`, `TauCeti.RepresentationTheory.Compact.Haar`, `TauCeti.MeasureTheory.Measure.Haar.Unique`, & `TauCeti.Topology.Algebra.UnitaryGroup`: Schur--Weyl / Weyl-module characters and compact Haar averaging on `U(r)` (used for Lemma 3.6 and Proposition 3.7).
  - `TauCeti.Analysis.InnerProductSpace.KyFan`: Ky Fan trace inequality (`LinearMap.IsSymmetric.sum_re_inner_apply_self_le_sum_eigenvalues`, used for `eq:rank-distance-tail`).

## Formalization Notes

- **Lemma 3.4 (`lem:packet-correction`, `main.tex:474-508`, `arXiv:2608.01770`) — explicit `1 ≤ B` condition**:
  In the stated inequalities (`eq:packet-explicit-size`, `eq:packet-displacement-bound`), the support bound `B` enters as `r ≥ η⁻¹ B^K (C_pc K)^{5K}` (alongside `r ≥ 4 K / η`) and `‖δ‖_∞ ≤ 2 η⁻¹ (C_pc K)^K (K B^K / r) ≤ 1 / 2`. As the proof notes parenthetically at `main.tex:544` ("where the harmless case `B < 1` may be absorbed by replacing `B` with `max{B, 1}`"), the bound `|e_k| ≤ 4 K B^K / r` relies on `B^k ≤ B^K` for `1 ≤ k ≤ K` and therefore requires `1 ≤ B` (or replacing `B` by `max{B, 1}` in the statement itself). When `0 < B < 1`, the literal statement without `1 ≤ B` does not hold: taking `K = 2`, `M = 6`, `r = 200`, `η = 1 / 20`, and sufficiently small `ε > 0` with `B = 2 ε < 1`, the four-point moment-matched distributions on `{0, ε, √2 ε, 2 ε}` satisfy all hypotheses of Lemma 3.4 for any constant `C_pc ≥ 10`, yet no integer rounding counts `n₀, n₁` within `K + 2` of target masses and no control displacements `δ` can simultaneously achieve exact first-moment matching and satisfy `‖δ‖_∞ ≤ 2 η⁻¹ (C_pc K)^K (K B^K / r)`, because irrationality of `√2` forces an `Ω(ε)` rounding discrepancy while the literal RHS scales as `O(ε²)`.
  - **Compiling counterexample (standard Lean axioms)**: `Papers.arxiv_2608_01770.packet_correction_counterexample_of_lt_one` in `Papers/arxiv_2608_01770/PacketCorrection.lean`.
  - **Repaired lemma**: `Papers.arxiv_2608_01770.quantitative_packet_correction` adds the explicit hypothesis `1 ≤ B`. Every downstream application in the paper (`Proposition 3.1`, `exact_moment_twins`, where `B = 2 (K + 1)^M ≥ 2`) automatically satisfies `1 ≤ B`, so all subsequent propositions, theorems, and corollaries hold verbatim without modification.
- **Asymptotic upper-bound citations**: Theorem 1.1 (`thm:main`) and Corollary 1.3 (`cor:spectrum-intro`) remark in prose that combining the paper's lower bounds with the previously published upper bounds of Wang (2026) and Pelecanos--Spilecki--Tang--Wright (2026) yields the matching `Θ̃` characterizations. The Lean theorems formalize all new lower bounds proved in `arXiv:2608.01770` unconditionally under standard Lean axioms.
