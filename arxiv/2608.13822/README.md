# Sharp Minimax Theory for Randomized Experiments (`arXiv:2608.13822`)

Complete Lean 4 formalization of Timothy Sudijono, Edgar Dobriban, and Eric Tchetgen Tchetgen,
*"Sharp Minimax Theory for Randomized Experiments"* (`arXiv:2608.13822`), verifying every
theorem, proposition, lemma, and proof in the paper unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Sharp Minimax Theory for Randomized Experiments*
- **Author(s)**: Timothy Sudijono, Edgar Dobriban, Eric Tchetgen Tchetgen
- **Copyright**: Copyright © 2026 Timothy Sudijono, Edgar Dobriban, Eric Tchetgen Tchetgen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.13822 (`arXiv:2608.13822`); arXiv math.ST (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical scope**: All definitions, reductions, dual programs, Airy ground-state and shrinkage ODE/tail estimates, discrete Van Trees inequality, second-order `1/n - C_A n^{-4/3} + o(n^{-4/3})` upper and lower bounds, finite-population risk decompositions, admissibility/dominance results, first-order minimaxity ratios, second-order suboptimality gaps, and worst-case characterizations in `main.tex` (with one minor `n = 2` boundary clarification documented in [Formalization Notes](#formalization-notes)).
- **Non-theorem prose & empirical plots**: Section 3's heuristic variational motivation (`main.tex`, lines 202–234, explicitly disclaimed as informal intuition in Section 6, line 630) and numerical simulation/plot figures (Figures 1–6) are excluded as non-theorem exposition.

## Module Architecture

### Paper Modules (`Papers/arxiv_2608_13822/`)

- `Papers/arxiv_2608_13822.lean` — root entry module re-exporting all 12 paper submodules.
- `Papers/arxiv_2608_13822/Defs.lean` — shared definitions and evaluation APIs: potential outcomes (`PotentialOutcomes`, `IsBinaryOutcomes`, `IsBoundedOutcomes`, `sate`), designs and risks (`Design`, `Estimator`, `experimentRisk`, `binaryMaxRisk`, `binaryMinimaxRisk`, `boundedMaxRisk`, `boundedMinimaxRisk`, `Dominates`, `IsAdmissibleProcedure`), class-variable model (`classVar`, `classVarCount`, `iteObsPMF`, `ReducedPoint`, `reducedObsPMF`, `reducedMinimaxRisk`, `optEstimator`, `bernoulliMixEstimator`, `dualBayesRisk`), second-order Airy constructions (`airyMinimaxConst`, `airyGroundState`, `airyShrinkage`, `airyEstimator`, `SignedPoint`, `rademacherSumPMF`, `secondOrderRisk`, `airyPriorRho`, `symmetricPriorPMF`), and standard procedures (`breDesign`, `creDesign`, `dimEstimator`, `htEstimator`, `chtEstimator`, `binomialInverseMoment`).
- `Papers/arxiv_2608_13822/ReducedModel.lean` — finite minimax theorem and least-favorable priors, permutation symmetry (`intermediateMinimaxRisk_eq_reducedMinimaxRisk`), strict monotonicity of unnormalized minimax risks (`strictMono_unnormalizedMinimaxRisk`), unique minimax estimator as posterior mean (`existsUnique_reduced_minimax_estimator`, `reduced_minimax_estimator_admissible`), and Appendix A epigraph/dual characterization (`reducedMinimaxRisk_eq_epigraph`, `concaveOn_dualBayesRisk`, `reducedMinimaxRisk_eq_iSup_dualBayesRisk`, `reduced_minimax_eq_dual_ratio`).
- `Papers/arxiv_2608_13822/ClassVarModel.lean` — class-variable coupling between binary randomized experiments, the Bayesian potential-outcome model `bayesModelPMF`, and `(breDesign n, optEstimator f)` risk (`experimentRisk_bre_opt`).
- `Papers/arxiv_2608_13822/BinaryReduction.lean` — minimax reduction over `{0, 1}^{2n}` and admissibility of `(BRE, Opt)` (`binaryMaxRisk_bre_opt`, `binaryMinimaxRisk_eq_reducedMinimaxRisk`, `isAdmissible_bre_opt`, `minimax_risk_reduction`).
- `Papers/arxiv_2608_13822/BoundedReduction.lean` — affine rescaling and conditional Bernoulli-mixture reduction over `[L, U]^{2n}` (`boundedMaxRisk_bre_mix`, `boundedMinimaxRisk_eq`, `boundedMinimaxRisk_toReal_eq`), plus `reducedMinimaxRisk_pos` and infinite unbounded risk (`unboundedMaxRisk_eq_top`).
- `Papers/arxiv_2608_13822/AiryGroundState.lean` — positivity, parity, `C^2` regularity, Schrödinger ODE, unit half-line `L^2` norm, Dirichlet energy, and stretched-exponential decay of `airyGroundState` (`φ_A`), plus parity, positivity, Riccati ODE, square-root growth/decay bounds, and global Lipschitz bounds on `airyShrinkage` (`h_A`) and `airyShrinkage^2`, `deriv airyShrinkage`.
- `Papers/arxiv_2608_13822/RademacherBinomial.lean` — exact binomial representation, sign symmetry, and moment identities for `rademacherSumPMF` and the shifted binomial kernel `radProb`.
- `Papers/arxiv_2608_13822/DiscreteVanTrees.lean` — discrete Fisher information `discreteFisherInfo` and the discrete Van Trees Bayes-risk lower bound (`discrete_van_trees`).
- `Papers/arxiv_2608_13822/SecondOrderUpperBound.lean` — Stein's lemma for Rademacher sums (`stein_rademacherSumPMF`, `stein_rademacher_sums`) and the `1/n - C_A n^{-4/3} + O(n^{-3/2})` risk upper bound (`secondOrderRisk_airyEstimator_uniform_bound`, `second_order_minimax_risk_upper_bound`).
- `Papers/arxiv_2608_13822/SecondOrderLowerBound.lean` — discrete Airy prior partition-sum asymptotics (`tendsto_airyPriorNorm_mul_rpow`, `tendsto_airyPriorRho_zero`), discrete Fisher information asymptotics (`tendsto_discreteFisherInfo_airyPriorRho`), and Bayes/minimax risk lower bounds (`second_order_minimax_risk_lower_bound_estimator`, `second_order_minimax_risk_lower_bound`).
- `Papers/arxiv_2608_13822/StandardProcedures.lean` — `binomialInverseMoment_asymptotics`, finite-population variance risk decompositions (`experimentRisk_cre_dim`, `experimentRisk_bre_dim`, `experimentRisk_bre_ht`, `experimentRisk_bre_cht`), maximum binary risks (`binaryMaxRisk_cre_dim`, `binaryMaxRisk_bre_ht`, `binaryMaxRisk_bre_cht`, `binaryMaxRisk_bre_dim_exact`, `binaryMaxRisk_bre_dim_asymptotics`), and admissibility/dominance (`isAdmissible_cre_dim`, `isAdmissible_bre_cht`, `cre_dim_dominates_bre_ht`, `cre_dim_dominates_bre_dim`, `admissibility_of_procedures`).
- `Papers/arxiv_2608_13822/MainResults.lean` — equivalence between `ReducedPoint n` and `SignedPoint n`, first-order `1/n` rate of `X/n`, largest-negative-zero characterization of `airyMinimaxConst`, headline second-order expansion `second_order_minimax_risk_behavior` (and binary/bounded corollaries), non-dominance (`no_dominance_bre_opt_cre_dim`), first-order minimaxity ratios and second-order `C_A n^{-4/3}` gaps, count invariance (`experimentRisk_bre_opt_eq_of_counts_eq`), worst-case characterizations, and the `n = 2` counterexample `bre_dim_worstCase_two_counterexample`.

### Supporting `PaperLib` Modules

- `PaperLib.Analysis.SpecialFunctions.AiryLogDerivative` — Airy logarithmic derivative `Real.airyLogDeriv = Ai' / Ai`, strict positivity on `[a_1', ∞)`, Riccati ODE, growth/decay estimates, and asymptotics.
- `PaperLib.Probability.Decision.FiniteQuadraticMinimax` — general minimax equality (`finiteQuadMinimax_eq_maximin`), existence of minimax estimators and least-favorable priors, posterior-mean characterization on positive marginals, and admissibility of deterministic minimax rules.

## Formalization Notes

1. **Non-uniqueness of worst-case binary configurations for `(BRE, DIM)` at `n = 2`**
   (`main.tex`, Section 4, line 275; referencing Proposition 1,
   `prop:maximum_risks`, lines 265–274, and Appendix C, lines 962–964).

   - **Compiled claim**: Proposition 1 (`prop:maximum_risks`) is stated for all even `n` (`n ≥ 2`).
     Immediately following Proposition 1, line 275 writes: *"For the procedures using `DIM` with
     `n` even, the worst-case is `n/2` units with `(Y_i(1), Y_i(0)) = (1, 1)` and `n/2` units
     with `(0, 0)`. These worst-case configurations have zero SATE and are unique up to relabeling
     of units."*
   - **Boundary discrepancy at `n = 2`**: In the risk decomposition for `(BRE, DIM)` (Appendix C,
     lines 953–963),
     $$R_n(\mathrm{BRE}, \mathrm{DIM}) \le \frac{n a_n}{2(n - 1)}(1 - \tau^2) + 2^{1-n}\tau^2$$
     with equality for `(CRE, DIM)` at `n = 2` since `K = 1/(n-1) = 1 > 1/2`, whereas for
     `(BRE, DIM)` at `n = 2`, `a_2 = 1/2`, so the variance coefficient `n a_n / (2n - 2)` equals
     `1/2 = 2^{1-n}`. Consequently, `(1 - \tau^2)` and `\tau^2` carry the same coefficient `1/2`,
     and any binary table with zero unit-variance terms `(S_1^2 = S_0^2 = S_\tau^2 = 0)` and
     `|\tau| = 1` also attains the maximum risk `1/2`. In particular, the constant table
     `P_1(i) = (1, 0)` (and symmetrically `(0, 1)`) achieves `R_2(\mathrm{BRE}, \mathrm{DIM}) = 1/2`
     while having `sate(P_1) = 1 ≠ 0` and zero `(1, 1)` units. For all even `n ≥ 4`, the strict
     inequality `n a_n / (2n - 2) > 2^{1-n}` holds and uniqueness up to relabeling holds as
     stated.
   - **Formalized counterexample & repaired theorem** (`Papers/arxiv_2608_13822/MainResults.lean`):
     - `bre_dim_worstCase_two_counterexample` proves that `P₁ := fun _ ↦ (1, 0) : PotentialOutcomes 2`
       satisfies `IsBinaryOutcomes P₁`,
       `experimentRisk (breDesign 2) dimEstimator P₁ = binaryMaxRisk (breDesign 2) dimEstimator`,
       `sate P₁ = 1`, and `(Finset.univ.filter fun i : Fin 2 ↦ P₁ i = (1, 1)).card = 0`.
     - `experimentRisk_cre_dim_eq_binaryMaxRisk_iff` verifies the uniqueness characterization for
       `(CRE, DIM)` across all even `n ≥ 2`, and `experimentRisk_bre_dim_eq_binaryMaxRisk_iff`
       verifies the exact characterization for `(BRE, DIM)` across all even `n ≥ 4`.
