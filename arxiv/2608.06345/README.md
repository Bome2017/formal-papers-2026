# Dimension-Free Polylogarithmic Quantum Shadow Tomography

Lean 4 formalization of *Dimension-Free Polylogarithmic Quantum Shadow Tomography* (`arXiv:2608.06345`) by Fernando Granha Jeronimo, Qizhao Huang, and Lenny Liu. All 20 core definitions, algorithms, lemmas, propositions, theorems, and corollaries (plus Remark 2.2 on flattening sequential measurements) in `main.tex` are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

## Source & Attribution

- **Title**: *Dimension-Free Polylogarithmic Quantum Shadow Tomography*
- **Author(s)**: Fernando Granha Jeronimo, Qizhao Huang, Lenny Liu
- **Copyright**: Copyright © 2026 Fernando Granha Jeronimo, Qizhao Huang, Lenny Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.06345 (`arXiv:2608.06345`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2608_06345` and are re-exported by `Papers/arxiv_2608_06345.lean`:

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2608_06345/Defs.lean` | Tensor powers `tensorPow`, observables `IsObservable`, shadow-tomography strategies (`ShadowStrategy`, `HasGuarantee`, Def. 1.1), support projector and pseudoinverse square root (`supportProj`, `invSqrt`), finite ensembles (`FiniteEnsemble`), support-completed PGM (`completedPGM`, Def. 2.1), and product observable measurements (`productObservablePOVM`). |
| `Papers/arxiv_2608_06345/BinomialMoments.lean` | Appendix A binomial central moment bounds (`binomial_moments_bound`, `sSup_binomial_moments_bound`, `lem:binomial-moments`), explicit factorial/moment constant bounds (`binomial_moment_const_le`, `binomial_moments_explicit_bound`, `lem: binomial-coefficient-bound`), and shifted quadratic tail bounds for Section 4 (`binomial_shifted_tail_sq_le`). |
| `Papers/arxiv_2608_06345/SequentialPGM.lean` | Sequential posterior-refocused PGM (`seqPosterior`, `seqCondPGM`, `seqHistProb`, `seqFinalProb`, Alg. 1), flattening into a collective POVM (`flattenedSequentialPGM`, `flattenedSequentialPGM_densityProb`, Remark 2.2), Personick's optimal scalar estimator (`personickOperator`, `personick_optimal_scalar_estimator`, Prop. 2.3), and the factor-two quadratic comparison (`factor_two_quadratic_comparison`, `factor_two_tensorPow`, Thm. 2.4). |
| `Papers/arxiv_2608_06345/HigherMoments.lean` | Signed-power one-step comparison and perturbation lemmas (`signed_power_one_step`, `signed_power_perturbation`, Lemmas 3.1–3.2), the `2r`-th central moment recursion (`momentCoeff`, `finite_ensemble_moment_bound`, Thm. 3.3), moment coefficient growth bounds (`moment_coeff_growth`, Prop. 3.4), and finite-prior polynomial sample complexity (`finite_prior_sample_complexity`, Cor. 3.5). |
| `Papers/arxiv_2608_06345/PosteriorLocalization.lean` | Posterior concentration deficit (`posteriorDeficit`, `posteriorDeficit_supermartingale`), one-block localization (`one_block_localization`, Thm. 4.1), single-observable high-confidence concentration (`finite_prior_high_confidence`, Thm. 4.3), and simultaneous `M`-observable finite-prior concentration (`simultaneous_finite_prior_concentration`, Cor. 4.4). |
| `Papers/arxiv_2608_06345/WorstCase.lean` | Common finite grid decoder (`gridSize`, `GridAlphabet`, `gridRound`, `coarseGrainedPOVM`, Sec. 5.1), finite-state minimax via Sion's minimax theorem (`finite_minimax`, `finite_minimax_eq`, Lemma 5.1), finite-state uniformization (`finite_state_uniformization`, Prop. 5.2), trace-distance stability (`trace_distance_stability`, Lemma 5.3), compact finite trace-distance net (`exists_finite_traceDistance_net`), finite-net lift (`finite_net_lift`, Thm. 5.4), main theorem (`dimension_free_polylog_shadow_tomography`, Thm. 1.2 with `C = 49152`), and non-degenerate 2D qubit non-vacuity witnesses (`qubit_observables_nonvacuous`, `qubitUniformEnsemble`, `main_theorem_qubit_witness`). |

## Paper-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2608_06345.*`) |
| :--- | :--- |
| Definition 1.1 (`def:shadow-tomography`, L93–121) | `ShadowStrategy`, `ShadowStrategy.failureProb`, `ShadowStrategy.HasGuarantee` |
| Theorem 1.2 (`thm:main`, L137–153) | `dimension_free_polylog_shadow_tomography` |
| Definition 2.1 (`lem:completed-pgm`, L212–231) | `completedPGM`, `completedPGM_symm`, `completedPGM_marginal` |
| Algorithm 1 (`alg:sequential-pgm`, L342–376) | `posteriorUpdate`, `seqPosterior`, `seqCondPGM`, `seqHistProb`, `seqFinalProb` |
| Remark 2.2 (`prop:flatten`, L386–409) | `flattenedSequentialPGM`, `flattenedSequentialPGM_densityProb` |
| Proposition 2.3 (`prop:personick`, L435–456) | `personickOperator`, `personickOperator_sylvester`, `personickOperator_unique`, `personick_optimal_scalar_estimator` |
| Theorem 2.4 (`thm:factor-two`, L583–599) | `pgm_risk_le_two_mul_optimalScalarRisk`, `factor_two_quadratic_comparison`, `factor_two_tensorPow` |
| Lemma 3.1 (`lem:signed-power-step`, L728–738) | `signedPower`, `signed_power_one_step` |
| Lemma 3.2 (`lem:signed-perturbation`, L764–774) | `signed_power_perturbation` |
| Theorem 3.3 (`thm:finite-ensemble-moment`, L812–833) | `momentCoeff`, `finite_ensemble_moment_bound` |
| Proposition 3.4 (`prop:constant-growth`, L1074–1080) | `moment_coeff_growth` |
| Corollary 3.5 (`cor:finite-prior-sample-complexity`, L1191–1220) | `finite_prior_sample_complexity` |
| Theorem 4.1 (`thm:one-block-localization`, L1362–1385) | `posteriorDeficit`, `posteriorDeficit_supermartingale`, `one_block_localization` |
| Theorem 4.3 (`thm:finite-prior-high-confidence`, L1570–1605) | `highConfRounds`, `highConfBlockSize`, `finite_prior_high_confidence` |
| Corollary 4.4 (`cor:finite-prior-concentration`, L1626–1649) | `highConf_copy_bound`, `simultaneous_finite_prior_concentration` |
| Lemma 5.1 (`lem:finite-minimax`, L1899–1915) | `finite_minimax`, `finite_minimax_eq` |
| Proposition 5.2 (`prop:finite-uniformization`, L1964–2004) | `finite_state_uniformization` |
| Lemma 5.3 (`lem:trace-distance-stability`, L2111–2131) | `traceDistance_tensorPow_le`, `trace_distance_stability` |
| Theorem 5.4 (`thm:finite-net-lift`, L2168–2191) | `exists_finite_traceDistance_net`, `finite_net_lift` |
| Lemma A.1 (`lem:binomial-moments`, L2269–2280) | `binomialMomentConst`, `binomial_moments_bound`, `sSup_binomial_moments_bound` |
| Lemma A.2 (`lem: binomial-coefficient-bound`, L2308–2325) | `binomial_moment_const_le`, `binomial_moments_explicit_bound` |

## Upstream Libraries Reused

This formalization builds directly on canonical `Mathlib` and `CslibFrontier` carriers and theorems:

- **Density matrices & POVMs**: `Cslib.Quantum.IsDensityMatrix`, `Cslib.Quantum.POVM`, `POVM.densityProb`, `POVM.map`, `POVM.reindex`, `POVM.comap`, `POVM.basis`, `POVM.const`, `Cslib.Quantum.SupportLE`.
- **Trace norm & trace distance**: `Matrix.traceNorm`, `Cslib.Quantum.traceDistance`, `Matrix.traceNorm_isometry_conj`, `Matrix.traceNorm_add_le`, `Matrix.traceNorm_eq_max_re_trace`, `POVM.abs_sum_densityProb_sub_le_traceDistance`.
- **Probabilistic concentration**: `Cslib.Probability.PMF.coin`, `Cslib.Probability.PMF.pi`, `Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge_card_mul` (Hoeffding's inequality).
- **Functional calculus & minimax**: `Matrix.IsHermitian.cfc`, `CFC.sqrt`, `Sion.exists_isSaddlePointOn`.
