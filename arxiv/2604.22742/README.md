# Boolean PCSPs through the lens of Fourier Analysis

Lean 4 formalization of *Boolean PCSPs through the lens of Fourier Analysis* by Demian Banakh
and Katzper Michno (`arXiv:2604.22742v1`).

## Source & Attribution

- **Title**: *Boolean PCSPs through the lens of Fourier Analysis*
- **Author(s)**: Demian Banakh, Katzper Michno
- **Copyright**: Copyright © 2026 Demian Banakh, Katzper Michno (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.22742 (`arXiv:2604.22742v1`, dated April 24, 2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture hypotheses (not kernel axioms):** `Papers.arxiv_2604_22742.Rich2To1Conjecture` (the Rich 2-to-1 Games Conjecture of Braverman, Khot, and Minzer, passed explicitly as a `Prop` hypothesis to conditional NP-hardness Theorems 1.1, 2.2, 4.1, 4.2, 5.6, and the unate hardness theorem `hardness_for_unate_over_cube` in Section 5, matching the paper's conditional statements).

## Scope & Theorem Map

All declarations live in `namespace Papers.arxiv_2604_22742`, exported by
`Papers/arxiv_2604_22742.lean`.

| Paper Result | Source Location | Lean Declaration (`Papers.arxiv_2604_22742.*`) | Module |
|---|---|---|---|
| **Theorem 1.1** | `intro/main.tex` | `hardness_for_ptfs_and_unate_biased_distribution` | `UnatePCSP.lean` |
| **Theorem 1.2** *(informal)* | `intro/main.tex` | `unate_tractability` (Thm 5.11), `ordered_tractability` (Thm 5.5) | `UnateTractable.lean`, `OrderedTractable.lean` |
| **Theorem 2.1** | `Prelims.tex` | `pcsp_polyTimeReducible_of_pol_subset` | `Reduction.lean` |
| **Theorem 2.2** | `Prelims.tex` | `pcsp_npHard_of_randomTwoToOneCondition` | `RichTwoToOne.lean` |
| **Proposition 2.4** | `Prelims.tex` | `biasedInfluence_eq_sum_fourierCoeff_sq` | `Defs.lean` |
| **Corollary 2.5** | `Prelims.tex` | `biasedTotalInfluence_eq_sum_card_fourierCoeff_sq` | `Defs.lean` |
| **Proposition 2.6** | `Prelims.tex` | `shapleyInfluence_eq_integral_biasedInfluence`, `shapleyTotalInfluence_eq_integral_biasedTotalInfluence` | `Defs.lean` |
| **Proposition 2.7** | `Prelims.tex` | `biasedNoiseOp_eq_sum_fourier`, `biasedFourierCoeff_biasedNoiseOp` | `Defs.lean` |
| **Claim 2.8** | `Prelims.tex` | `biasedInner_biasedNoiseOp_eq`, `biasedNoiseSensitivity_eq_two_mul_sum_fourier` | `Defs.lean` |
| **Theorem 3.1** | `infpreservation/main.tex` | `conditional_sv_preservation` | `CubeShapley.lean` |
| **Lemma 3.2** | `infpreservation/main.tex` | `influence_preservation_lemma`, `uniform_influence_preservation_lemma` | `InfluencePreservation.lean` |
| **Proposition 3.3** | `infpreservation/main.tex` | `biased_isReasonable`, `biased_isUniformlyReasonable` | `CubeShapley.lean` |
| **Theorem 3.4** | `infpreservation/main.tex` | `cube_influence_preservation` | `CubeShapley.lean` |
| **Proposition 3.5** | `infpreservation/main.tex` | `shapley_isReasonable` | `CubeShapley.lean` |
| **Theorem 3.6** | `infpreservation/main.tex` | `shapley_influence_preservation` | `CubeShapley.lean` |
| **Theorem 4.1** | `polynomials/s.intro.tex` | `hardness_for_ptfs_over_cube` | `PTFHardness.lean` |
| **Theorem 4.2** | `polynomials/s.intro.tex` | `hardness_for_ptfs_over_shapley` | `PTFHardness.lean` |
| **Proposition 4.3** | `polynomials/s.adversary-quadratic-ptf.tex` | `adversary_fan` | `FanAdversary.lean` |
| **Theorem 4.4** | `polynomials/s.hardness-over-cube.tex` | `ptf_noise_sensitivity_bound` | `PTFNoise.lean` |
| **Proposition 4.5** | `polynomials/s.hardness-over-cube.tex` | `ptfs_are_low_degree_concentrated` | `PTFHardness.lean` |
| **Proposition 4.6** | `polynomials/s.hardness-over-cube.tex` | `ptfs_have_sublinear_influence_biased` | `PTFHardness.lean` |
| **Propositions 4.7–4.8** | `polynomials/s.hardness-over-cube.tex` | `ptfs_have_constant_number_of_indices_with_big_influence`, `ptfs_minions_satisfy_random_2_to_1_condition` | `PTFHardness.lean` |
| **Section 4.3 (Shapley PTFs)** | `polynomials/s.hardness-over-shapley.tex` | `ptfs_have_small_total_shapley`, `constant_number_of_influential_coordinates_shapley_ptfs` | `PTFHardness.lean` |
| **Lemma 5.1** | `monotonicity/s.ordered.tex` | `ordered_total_influence_le_sqrt` | `BiasedFriedgut.lean` |
| **Theorem 5.5** | `monotonicity/s.ordered.tex` | `ordered_tractability` | `OrderedTractable.lean` |
| **Theorem 5.6** | `monotonicity/s.ordered.tex` | `ordered_hardness_from_cube_influence_preservation` | `OrderedHard.lean` |
| **Lemma 5.7** | `monotonicity/s.unate.tex` | `unate_total_influence_le_sqrt` | `BiasedFriedgut.lean` |
| **Section 5.2 (Unate gadget)** | `monotonicity/s.unate.tex` | `unate_structural_gadget` | `UnateBasics.lean` |
| **Theorem 5.11** | `monotonicity/s.unate.tex` | `unate_tractability` | `UnateTractable.lean` |
| **Section 5.2 (Unate hardness)** | `monotonicity/s.unate.tex` | `hardness_for_unate_over_cube` | `UnatePCSP.lean` |
| **Section 5.2 (Biased unate influences)** | `monotonicity/s.unate.tex` | `unate_constant_influential_coordinates_biased` | `UnatePCSP.lean` |
| **Section 5.2 (Shapley unate influences)** | `monotonicity/s.unate.tex` | `unate_sublinear_total_shapley` | `UnatePCSP.lean` |
| **Appendix A (Claims A.1–A.2)** | `infpreservation/s.reasonable_distributions.tex`, `appendix/s.influence-preservation-lemma.tex` | `reasonable_distributions_restrictions`, `reasonable_set_extensions` | `ReasonableDist.lean` |
| **Appendix A (Lemmas A.3–A.5)** | `appendix/s.influence-preservation-lemma.tex` | `influence_first_step`, `derivative_small_totalInfluence`, `pullback_expect_pos` | `InfluencePreservation.lean` |
| **Appendix B (Anti-concentration & PTFs)** | `appendix/s.ptfs-low-degree-concentration.tex` | `biased_hypercontractivity_2_4`, `biased_two_function_hypercontractivity`, `carbery_wright_gaussian`, `biased_invariance_principle`, `hypercube_anticoncentration`, `regularity_is_small_influence`, `ptf_noise_sensitivity_regular`, `random_restriction_regular`, `random_restriction_determined`, `aux_for_induction` | `BiasedInvariance.lean`, `CarberyWright1D.lean`, `CarberyWrightLoc.lean`, `CarberyWright.lean`, `PTFRegular.lean`, `PTFNoise.lean` |
| **Appendix C (Ordered PCSPs)** | `appendix/s.ordered.tex` | `biased_bonami_beckner_2_4`, `biased_friedgut_junta` | `BiasedFriedgut.lean` |
| **Appendix D (Unate PCSPs)** | `appendix/s.unate.tex` | `unate_partial_deriv`, `unateExpect_mono`, `unate_level_curve`, `monoCurve_exists_uniform_subseq`, `regions_to_curve`, `unate_random_minor`, `boundary_is_line`, `sign_symmetric_minors`, `midpoint_on_curve`, `at_has_large_shapley_value` (Prop D.9), `monotone_not_low_degree_concentrated` (Prop D.10) | `UnateBasics.lean`, `UnateCurves.lean`, `UnateLinearity.lean`, `UnateTractable.lean`, `UnatePCSP.lean` |
| **Appendix E (Proposition E.1)** | `appendix/s.random-2-to-1-reduction.tex` | `pmc_polyTimeReducible_pcsp`, `gapRich2To1_polyTimeReducible_pmc` | `RichTwoToOne.lean` |
| **Non-vacuity witness** | — | `pol_relStructTLe_self_eq_dictators`, `headline_hardness_nonvacuity` | `UnatePCSP.lean` |

## Upstream Libraries Used

- **`Mathlib`**: Analysis, calculus, measure theory, Gaussian probability, polynomials, finite combinatorics, and linear algebra.
- **`TauCeti`**: `TauCeti.Analysis.Convex.LogConcave` and `TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic` (log-concavity and Prékopa–Leindler machinery for the 1D and multidimensional Carbery–Wright anticoncentration proofs).
- **`Cslib` & `CslibFrontier`**:
  - Complexity classes and multi-tape Turing machine polynomial-time reductions (`CslibFrontier.Computability.Complexity.Classes.Promise.*`, `CslibFrontier.Computability.Machines.Turing.MultiTape.*`, `CslibFrontier.Computability.PCP.Approximation.LabelCover`).
  - Boolean analysis, polymorphisms, PTFs, unate functions, Margulis–Russo, Tribes, multilinear polynomials, and Gaussian/smooth-test probability (`CslibFrontier.Logics.Polymorphism`, `CslibFrontier.Foundations.BooleanAnalysis.*`, `CslibFrontier.Foundations.Probability.*`, `CslibFrontier.Foundations.Data.Polynomial.LagrangeEval`).

## Formalization Notes

1. **Pull-back compatibility inequality orientation (`infpreservation/s.reasonable_distributions.tex:30`, `arXiv:2604.22742v1`)**:
   In the definition of a reasonable distribution family, the pull-back compatibility condition is
   written as an upper bound $\pi^{\leftarrow}\mu_n(S) \le c_2 \cdot \mu_m(S)$ in the source text,
   whereas the proof of Lemma 3.2 (and Lemma A.5) uses the opposite lower-bound orientation
   $\pi^{\leftarrow}\mu_n(S) \ge c_2 \cdot \mu_m(S)$ so that large $\mu_m$-measure implies large
   pull-back measure on the minor. Indeed, for the uniform distribution $\mu_{1/2}$ on $\{0, 1\}^2$
   with $S = \{0^2, 1^2\}$ and the 2-to-1 projection $\pi : [2] \to [1]$, the pull-back assigns
   probability $1$ to $S$ while $\mu_2(S) = 1/2$, and more generally on $\{0, 1\}^{2m}$ the
   diagonal has pull-back measure $1$ versus product measure $2^{-m}$, refuting any uniform upper
   bound (`Papers.arxiv_2604_22742.not_literalPullbackCompat_biased_half`, proved under standard
   Lean axioms: `propext`, `Classical.choice`, `Quot.sound`). Using the intended lower-bound
   orientation in `IsReasonable` / `IsUniformlyReasonable`, Propositions 3.3 and 3.5, Claims
   A.1–A.2, Lemma 3.2, Theorems 3.1, 3.4, and 3.6, and all downstream hardness theorems hold
   unconditionally.

2. **Explicit parameter and background-theorem notes**:
   - **Theorem 2.3** (the cited external background Boolean PCSP tractability theorem for the
     polymorphism minions of constant-0 functions, `MAX`, `MIN`, `XOR`, `AT`, `THR_t`, and their
     negations, due to Brakensiek–Guruswami–Wrochna–Živný, Ficak–Kozik–Olšák–Stankiewicz, and
     Banakh–Kozik) is referenced in the paper to deduce polynomial-time solvability from minion
     containment; in Lean we define these minions in `Defs.lean` and prove all minion-containment
     theorems (`ordered_tractability`, `unate_tractability`) explicitly as well as all structural
     gadgets and polymorphism characterizations.
   - Standard non-degeneracy hypotheses that are implicit in the paper's prose are stated
     explicitly where needed (e.g., `1 ≤ k` for degree-`k` PTFs, `p ∈ (0, 1)` for `p`-biased
     Fourier bases, and `1 ≤ m` for the `m`-ary threshold polymorphism in
     `thr_isPolymorphism_orderedExample`).
   - All results are verified jointly non-vacuous on the concrete ordered/unate/PTF Boolean PCSP
     template `(T^≤, T^≤)` (`headline_hardness_nonvacuity`).
