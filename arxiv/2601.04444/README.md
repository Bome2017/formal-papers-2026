# Formalization of *Nearly Time-Optimal Pure State Tomography with Pauli Measurements* (`arXiv:2601.04444v1`)

This package formalizes Sabee Grewal, Meghal Gupta, William He, Aniruddha Sen, and Mihir Singhal, *Nearly Time-Optimal Pure State Tomography with Pauli Measurements* (`arXiv:2601.04444v1`, January 2026; LaTeX title: *Pauli Measurements Are Near-Optimal for Pure State Tomography*) in Lean 4 (`v4.36.0`). All 21 mathematical definitions, lemmas, algorithms, corollaries, and theorems in the source preprint (`main.tex`) are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), incorporating three minor technical repairs documented in `## Formalization Notes` with compiling counterexamples.

## Source & Attribution

- **Title**: *Nearly Time-Optimal Pure State Tomography with Pauli Measurements*
- **Author(s)**: Sabee Grewal, Meghal Gupta, William He, Aniruddha Sen, Mihir Singhal
- **Version & Date**: `arXiv:2601.04444v1` (January 2026)
- **Copyright**: Copyright © 2026 Sabee Grewal, Meghal Gupta, William He, Aniruddha Sen, Mihir Singhal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.04444v1 (`arXiv:2601.04444v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

All declarations live in `namespace Papers.arxiv_2601_04444` and are re-exported by `Papers/arxiv_2601_04444.lean`:

- `Papers/arxiv_2601_04444/Concentration.lean` — Hoeffding (Lemma 2) and Bernstein (Lemma 3) concentration bounds and `PMF` majority/median amplification bridges.
- `Papers/arxiv_2601_04444/PauliStates.lean` — `n`-qubit pure states and density matrices on `Cslib.Quantum`, Pauli observables `{I, X, Y, Z}^n` and product bases `{X, Y, Z}^n`, `POVM` measurement laws, and the Pauli–Frobenius Parseval identity.
- `Papers/arxiv_2601_04444/RademacherLevels.lean` — Level decomposition `L(v_k)`, `Est-v-Squared`, `Level-Check`, two-sided truncation `truncU` (plus counterexample `oneSided_truncation_can_be_negative`), and per-trial concentration/expectation lemmas (Lemmas 12, 13, 14, and 15).
- `Papers/arxiv_2601_04444/RademacherNorm.lean` — Algorithms 3–4, Corollary 16, Lemma 17, and the repaired $\widetilde{O}(1/\alpha^2)$ Rademacher norm estimation theorem (`rademacherNorm_estimation`).
- `Papers/arxiv_2601_04444/RademacherLowerBound.lean` — Information-theoretic $\Omega(\log(1/\alpha)/\alpha^2)$ query lower bound (`rademacherNorm_query_lower_bound`) and refutation of the literal $O(1/\alpha^2)$ statement in Theorem 11 (`rademacherNorm_literal_O_inv_sq_false`).
- `Papers/arxiv_2601_04444/FrobeniusEstimation.lean` — Nonadaptive Pauli measurement schemes (Definition 9), Frobenius distance estimation (Theorem 10), and simultaneous classical-$\sigma$ reuse across finite candidate families.
- `Papers/arxiv_2601_04444/Gluing.lean` — Prefix probability and conditional pure states, optimal gluing coefficients (Lemma 4), Bloch-sphere $\eta$-net covering, and `Find-Coeffs` (Lemma 5).
- `Papers/arxiv_2601_04444/TreeTomography.lean` — First-hit suffix-independence coupling, repaired per-level dyadic grid (`gridEps`, with counterexample `paper_dyadic_grid_misses_root`), and Algorithms 1–2.
- `Papers/arxiv_2601_04444/TreeTomographyFactor.lean` — Level/scale product factorization and sufficient-samples lemma (Lemma 7).
- `Papers/arxiv_2601_04444/TreeTomographyProof.lean` — Bottom-up node distance invariant (Lemma 8) and constant-failure-probability core tomography (`tomographyCore_correct`).
- `Papers/arxiv_2601_04444/Tomography.lean` — Majority-ball amplification (`majorityBallSelect`), `RandomizedPauliBasisScheme`, exact-arithmetic operation counts (`tomographyCoreOps`, `tomographyTotalOps`), headline theorems (Theorems 1 and 6: `pureStateTomography_intro`, `pureStateTomography_main`), and non-degenerate 2-qubit Bell-state witnesses (`bellState2`).

## Mapping of Source Results

| Source item (`arXiv:2601.04444v1`, `main.tex`) | Lean declaration(s) in `Papers.arxiv_2601_04444` |
| :--- | :--- |
| Theorem 1 (Section 1) | `pureStateTomography_intro` |
| Lemma 2 (Section 3.2) | `hoeffding_abs_sum_sub_mean_ge_le`, `hoeffding_abs_sum_sub_mean_gt_le`, `pmf_pi_hoeffding_abs_sum_sub_mean_ge_le` |
| Lemma 3 (Section 3.2) | `bernstein_sum_ge_le`, `bernstein_abs_sum_sub_mean_gt_le`, `pmf_pi_bernstein_abs_sum_sub_mean_gt_le` |
| Lemma 4 (Section 4.1.1) | `exists_optimal_gluing_coeffs` |
| Lemma 5 (Section 4.1.2) | `findCoeffsSelect`, `exists_findCoeffsScheme`, `findCoeffs_correct` |
| Algorithm 1 (Section 4.2) | `TreeTomographyConfig`, `buildMeasurementSet`, `exists_tomographyCoreConfig` |
| Algorithm 2 (Section 4.2) | `reconstructNodePMF`, `reconstructHeightPMF`, `tomographyFromMeasurements`, `tomographyCoreDist` |
| Theorem 6 (Section 4.2) | `pureStateTomography_main` |
| Lemma 7 (Section 4.2) | `enough_samples_per_node_level`, `enough_samples_per_node` |
| Lemma 8 (Section 4.2) | `NodeInvariant`, `node_fidelity_invariant`, `tomographyCore_correct` |
| Definition 9 (Section 5) | `NonadaptivePauliScheme`, `TwoStateNonadaptivePauliScheme`, `NonadaptivePauliBasisScheme`, `RandomizedPauliBasisScheme` |
| Theorem 10 (Section 5) | `frobenius_distance_estimation`, `frobenius_classical_sigma_simultaneous` |
| Theorem 11 (Section 5) | `rademacherNorm_estimation` (repaired $\widetilde{O}(1/\alpha^2)$); `rademacherNorm_literal_O_inv_sq_false` (literal $O(1/\alpha^2)$ counterexample) |
| Algorithm 3 (Section 5.1) | `rawQueryCount`, `chooseIndicesPMF`, `rawRademacherScheme` |
| Algorithm 4 (Section 5.1) | `estVSquared`, `levelCheck`, `truncU`, `rHatTrial`, `rHatLevel`, `rawBuildEstimator` |
| Lemma 12 (Section 5.1) | `level_concentration` |
| Lemma 13 (Section 5.1) | `estVSquared_concentration` |
| Lemma 14 (Section 5.1) | `truncation_agreement` |
| Lemma 15 (Section 5.1) | `expect_rHatTrial_approx` |
| Corollary 16 (Section 5.1) | `expect_rHatLevel_approx` |
| Lemma 17 (Section 5.1) | `concentration_rHatLevel` |

## Formalization Notes

Three minor technical discrepancies in `arXiv:2601.04444v1` (`main.tex`) were identified during formalization; each is documented by a compiling counterexample theorem under standard Lean axioms and repaired cleanly without affecting the main tomography theorems:

1. **Polylogarithmic factor in Theorem 11 (Section 5).**
   The statement of Theorem 11 writes $M = O(1/\alpha^2)$, whereas Algorithms 3–4 and the paper's own proof use $\Theta(\log^2(1/\alpha)/\alpha^2)$ queries (and rescaling $\alpha$ by $\operatorname{polylog}(1/\alpha)$ yields $\widetilde{O}(1/\alpha^2)$). Moreover, no nonadaptive scheme can achieve $O(1/\alpha^2)$ uniformly over $N$ and $\alpha$: `Papers.arxiv_2601_04444.rademacherNorm_query_lower_bound` proves via Hellinger/$\chi^2$ indistinguishability against sparse spikes on $N \ge 1/\alpha^2$ coordinates that every nonadaptive estimator with accuracy $\alpha$ and success probability $\ge 2/3$ requires $\Omega(\log(1/\alpha)/\alpha^2)$ queries, yielding `Papers.arxiv_2601_04444.rademacherNorm_literal_O_inv_sq_false`. In `Papers.arxiv_2601_04444.rademacherNorm_estimation`, we formalize the $\widetilde{O}(1/\alpha^2)$ upper bound (`M ≤ C * (log(2/α))^6 / α^2`) matching the paper's proof, which is fully sufficient for Theorem 10 (`frobenius_distance_estimation`), Theorem 6 (`pureStateTomography_main`), and Theorem 1 (`pureStateTomography_intro`).

2. **Two-sided clamping in Algorithm 4 and Lemma 17 (Section 5.1).**
   Algorithm 4 defines $\widetilde{U}_{j,t} \gets \min(U_{j,t}, 16 \cdot 4^{-j})$ where $U_{j,t} = \mu^{(1)} \mu^{(2)}$ is a product of two independent empirical means in $[-1, 1]$, and the proof of Lemma 17 invokes Lemma 3 using the bound $0 \le \hat{r}_{j,t} \le 16 \cdot 4^{-j}$. Because $\mu^{(1)}$ and $\mu^{(2)}$ can have opposite signs, the one-sided truncation $\min(U_{j,t}, 16 \cdot 4^{-j})$ can be negative, as witnessed by `Papers.arxiv_2601_04444.oneSided_truncation_can_be_negative`. Replacing the truncation with two-sided clamping `truncU j u = max 0 (min u (16 * 4⁻¹ ^ j))` preserves Lemma 14 (`truncation_agreement`) and restores $0 \le \hat{r}_{j,t} \le 16 \cdot 4^{-j}$ needed for Bernstein's inequality in `concentration_rHatLevel`.

3. **Per-level dyadic accuracy grid and fallback placement in Algorithms 1–2 and Lemma 7 (Section 4.2).**
   Algorithm 1 initializes a level-independent grid $\mathcal{E} = \{\epsilon, 2\epsilon, 4\epsilon, \dots, 1\}$, whereas Lemma 7 selects $\epsilon' \in \mathcal{E}$ satisfying $\epsilon' \le 0.01 \epsilon_x$. At the root $\ell = 0$, $p_\emptyset = 1$ and $\epsilon_\emptyset = \epsilon$, so every element of $\{\epsilon, 2\epsilon, \dots, 1\}$ strictly exceeds $0.01 \epsilon_\emptyset$, as witnessed by `Papers.arxiv_2601_04444.paper_dyadic_grid_misses_root`. In addition, the literal "Else Return Fail" branch inside the `for ε' ∈ ℰ` loop of Algorithm 2 would abort on the smallest scale rather than advancing to larger scales, and the repetition count $C (\epsilon'/\epsilon) 2^\ell n^2$ omits the logarithmic dependence on $\log(2^n |\mathcal{P}_{\ell,\epsilon'}|)$ needed when $\epsilon$ is super-exponentially small in $n$. We repair these with the per-level grid `gridEps n ℓ ε g = min 1 (0.005 · 2^{-ℓ} ε · 2^g)`, explicit repetition count `max 1 ⌈200 (ε'/ε) 2^ℓ log(12 · 2^n · max 1 M_{ℓ,g})⌉`, and moving the fallback state outside the scale loop (keeping total copy complexity within $\widetilde{O}(2^n \operatorname{poly}(n) \log(1/\delta) / \epsilon)$).

4. **Runtime model (Theorems 1 and 6).**
   `Papers.arxiv_2601_04444.tomographyCoreOps` and `Papers.arxiv_2601_04444.tomographyTotalOps` count exact arithmetic and bit-inspection operations across Algorithms 1–2 (`buildMeasurementSet`, `tomographyFromMeasurements`, Bloch-sphere net simulation in `Find-Coeffs`) and pairwise inner-product checks in `majorityBallSelect`. In `pureStateTomography_main` and `pureStateTomography_intro`, we prove the explicit polynomial bound `(tomographyTotalOps cfg R : ℝ) ≤ C_t * (2^n)^22 * (1/ε)^8 * (log(2/δ))^2`, which is $\operatorname{poly}(2^n, 1/\epsilon)$ for any fixed failure probability $\delta \in (0, 1]$ and $\operatorname{poly}(2^n, 1/\epsilon, \log(2/\delta))$ uniformly in $\delta$.

## Upstream Library Reuse

This formalization builds directly on `Mathlib`, `Cslib`, and `CslibFrontier`:
- `Cslib.Quantum`: `IsDensityMatrix`, `POVM`, `POVM.measureDensity`, `pureState`, `isDensityMatrix_pureState`, `posSemidef_pureState`, `trace_pureState`.
- `CslibFrontier.Probability.PMF.{Event,Bind,Map,Uniform,Union,EventBind}` and `CslibFrontier.Probability.Product`: `PMF.pi`, `pi_apply`, `pi_map`, `pi_bind`, `pi_bind_update`, `bind_pi_update`, `pi_fin_succ`, `toOuterMeasure_bind_toReal`, `toOuterMeasure_bind_failure_toReal_le`, `toOuterMeasure_toReal_biUnion_finset_le`.
- `CslibFrontier.Foundations.Data.Finset.Median`: `Cslib.median`, `Cslib.abs_median_sub_le`.
- `Mathlib.Probability.Moments.SubGaussian` & `Mathlib.Analysis.Matrix.Normed`: Hoeffding/sub-Gaussian concentration (`measure_sum_ge_le_of_iIndepFun`), Frobenius matrix norm, `EuclideanSpace`, and finite-dimensional complex inner products.
