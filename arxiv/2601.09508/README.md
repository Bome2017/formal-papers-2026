# Oracle-free Boltzmann Sampling for Powersets (`arXiv:2601.09508v3`)

Lean 4 formalization of Jean C. Peyen's preprint *Oracle-free Boltzmann Sampling for Powersets*
(`arXiv:2601.09508v3`).

## Source & Attribution

- **Title**: *Oracle-free Boltzmann Sampling for Powersets*
- **Author(s)**: Jean Peyen
- **Copyright**: Copyright © 2026 Jean Peyen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.09508 (`arXiv:2601.09508v3`); arXiv cs.DM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Verification Scope

All mathematical definitions (Sections 1–2, Definitions 1–3, Equations (1)–(6)), propositions
(Section 3, Propositions 4–7), Algorithm 1, rejection-sampling schemes, scaling-limit and
calibration results (Section 4, Examples 8–9), and unbounded/generic dominating-sequence extensions
(Section 5, including `Z = X + Y + 1` simulation of `Geom_•(1 - z)`, Example 10 `PSet(ℕ_•)`, and
the generic dominating-sequence sampling scheme) compiled in
`main.tex` are formalized and verified under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

Non-mathematical empirical sections of the paper — namely the runtime benchmark tables
(Tables 1–3), empirical timing plots (`bench1.png`, `bench2.png`), and sample Python simulation
plots (`part1.png`, `part2.png`, `part_square1.png`, `part_square2.png`, `3515-121-103.png`,
`large.png`) — are not formalized as theorems, though the exact theoretical scaling limits plotted
for Examples 8 and 9 are proved in `VershikLimit.lean` and `SquarePartitionLimit.lean` /
`SquareCalibration.lean`.

One mathematical discrepancy in the compiled `v3` source text (`Proposition 4`, Equation (8)
omitting the off-diagonal condition $\ell \neq \ell'$) is documented with a compiling counterexample
and repaired statement in [Formalization Notes](#formalization-notes).

## Canonical Foundations Reused

- Generating functions and distributions: `TauCeti.Probability.pgf`,
  `ProbabilityTheory.poissonMeasure`, `ProbabilityTheory.geometricMeasure`,
  `TauCeti.Probability.negativeBinomialMeasure`, and `ProbabilityTheory.gammaMeasure`.
- Infinite occupancy sample spaces and probability: `MeasureTheory.Measure.infinitePi`,
  `ProbabilityTheory.cond`, `ProbabilityTheory.iIndepFun`, and `ProbabilityTheory.covariance`.
- Combinatorics and analysis: `YoungDiagram`, `Mathlib.Analysis.Analytic.IsolatedZeros`,
  `Mathlib.Analysis.Normed.Group.Tannery`, `hasSum_zeta_two`,
  `Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral`,
  `Mathlib.MeasureTheory.Function.JacobianOneDim`, and `Mathlib.MeasureTheory.Integral.Gamma`.

## Module Map

- [`../arxiv-2601.09508.lean`](Papers/arxiv_2601_09508/): Root module re-exporting all 13 leaves under
  `namespace Papers.arxiv_2601_09508`.
- [`Defs.lean`](Papers/arxiv_2601_09508/Defs.lean): Boltzmann distribution and expected-size identity (Section 1,
  Equations (1)–(2)), powerset combinatorics and generating functions (Definition 1, Equation (3)),
  and occupancy model definitions (`IsOccupancyModel`, `OccupancySpace`, `occupancyMult`,
  `occupancyInd`, `occupancyFinset`; Definitions 2–3, Equations (4)–(6)).
- [`OccupancyMeasures.lean`](Papers/arxiv_2601_09508/OccupancyMeasures.lean): Canonical product measure
  `occupancyModelMeasure`, subset avoidance/containment and inclusion–exclusion laws, marginal
  probabilities (Equation (7)), off-diagonal covariance formula (Proposition 4, Equation (8) for
  `ℓ ≠ ℓ'`), diagonal variance formula, and Poisson counterexample to diagonal Equation (8).
- [`PoissonIndependence.lean`](Papers/arxiv_2601_09508/PoissonIndependence.lean): Factorization of joint cylinder events and
  mutual independence `iIndepFun` of truncated occupancy indicators under a Poisson ball count
  (Proposition 5, Part 1).
- [`PoissonCharacterization.lean`](Papers/arxiv_2601_09508/PoissonCharacterization.lean): Functional-equation
  characterization, equivalence of zero accumulation and infinite nonzero support for summable
  frequencies, and converse Poisson characterization from pairwise uncorrelated occupancy indicators
  (Proposition 5, Part 2).
- [`PowersetBoltzmann.lean`](Papers/arxiv_2601_09508/PowersetBoltzmann.lean): Powerset Boltzmann frequencies
  `powersetBoltzmannFreq`, canonical model `powersetBoltzmannModel`, exact Boltzmann output law on
  `Finset A`, and normalization (`HasSum = 1`) of `powersetBoltzmannPMF` (Proposition 6,
  Equations (9)–(10)).
- [`ThinnedProposal.lean`](Papers/arxiv_2601_09508/ThinnedProposal.lean): Level-set fiber summation and general thinned
  Poisson proposal framework (`thinnedIterPMF`, `thinnedSamplerMeasure`, `thinnedAcceptedCount`,
  `thinnedOutputFinset`) establishing Poisson thinning and exact powerset Boltzmann output laws.
- [`BoundedSampler.lean`](Papers/arxiv_2601_09508/BoundedSampler.lean): Bounded counting-sequence sampler
  `boundedAlgoSampler` with `Geom(1 - z)` size proposal and rate `aBar / (1 - z)` (Proposition 7,
  Algorithm 1), plus exact and approximate rejection-sampling measures (Section 4).
- [`StrictPartitions.lean`](Papers/arxiv_2601_09508/StrictPartitions.lean): Strict partitions `(ℕ, id)`, Young diagram
  envelope `youngDiagramUpper` bridged to Mathlib's `YoungDiagram`, Algorithm 1 instantiation,
  expected-size series, and asymptotic `𝔼_z(N) ~ π^2 / (12 * (1 - z)^2)` as `z → 1⁻` (Example 8,
  Part 1).
- [`VershikLimit.lean`](Papers/arxiv_2601_09508/VershikLimit.lean): Vershik constants `vershikConstant = √12 / π` and
  `vershikCalibConstant = 12 / π^2`, strict-partition calibration `strictPartitionCalibZ`,
  expected-size and loop-count calibration asymptotics (`boltzmannExpectedSize_calib_isEquivalent`,
  `strictPartitionLambdaBar_calib_isEquivalent`, `strictPartitionLambdaBar_isEquivalent_expectedSize`),
  Vershik's limit shape `vershikLimitShape`, and pointwise convergence of rescaled expected Young
  diagrams (`tendsto_strictPartitionRescaledExpectedYoungDiagram_calib`) (Example 8, Part 2).
- [`SquarePartitions.lean`](Papers/arxiv_2601_09508/SquarePartitions.lean): Strict partitions into perfect squares,
  two-parameter thinned Boltzmann sampler `squareThinnedSampler`, PMF normalization, discrete
  Boltzmann expected length `squareBoltzmannExpectedLength`, discrete expected size
  `squareBoltzmannExpectedSize`, and expected Young diagram expectations (Example 9, Part 1).
- [`SquarePartitionLimit.lean`](Papers/arxiv_2601_09508/SquarePartitionLimit.lean): `Gamma(1 / 2, 1)` survival curve
  `gammaHalfSurvival` bridged to canonical `gammaMeasure (1 / 2) 1` and Gaussian tail integrals,
  calibration parameters `squareCalibZ1` and `squareCalibZ2`, continuum expected-length and
  expected-size Gaussian integral identities, parameterized loop-count asymptotic, and pointwise
  convergence of rescaled expected Young diagrams to `gammaHalfSurvival` (Example 9, Part 2).
- [`SquareCalibration.lean`](Papers/arxiv_2601_09508/SquareCalibration.lean): Discrete calibration asymptotics proving
  `squareBoltzmannExpectedLength ~ eM` and `squareBoltzmannExpectedSize ~ eN`, together with
  `λ̄(z_1, z_2) ~ √(2 * 𝔼_{z_1, z_2}(N) * 𝔼_{z_1, z_2}(M)) / Γ(3 / 2)` and pointwise
  `Gamma(1 / 2, 1)` convergence for Young diagrams rescaled directly by the true discrete
  expectations (Example 9, Part 3).
- [`UnboundedSamplers.lean`](Papers/arxiv_2601_09508/UnboundedSamplers.lean): Section 5 extensions for exponentially
  bounded (`a_n ≤ b * c^n`, instantiated on binary words `List Bool`), linearly bounded
  (`a_n ≤ b * n` with `Geom_•(1 - z)` bridged to `negativeBinomialMeasure 2 (1 - z)`, the
  independent-sum identity `Z = X + Y + 1` in `geomPointedMeasure_eq_map_add_geom` and
  `hasLaw_add_add_one_geomPointedMeasure`, and Example 10 `PSet(ℕ_•)` on `Σ m : ℕ, Fin m`), and
  the generic dominating-sequence sampling scheme (`domSeqProposalMeasure`, `domSeqAcceptProb`,
  `domSeqSampler`, `prob_thinnedOutputFinset_domSeqSampler`).

## Formalization Notes

All citations below refer to Jean C. Peyen, *Oracle-free Boltzmann Sampling for Powersets*
(`arXiv:2601.09508v3`, compiled source `main.tex`).

### 1. Diagonal Specialization of Equation (8) (Section 3, Proposition 4)

* **Source location**: `main.tex`, Proposition 4, Equation (8)
  (, line 105) and proof (line 117).
* **Discrepancy**: Equation (8) states without an off-diagonal side condition that
  $$\mathrm{Cov}(\nu'_\ell, \nu'_{\ell'}) = G_M(1 - (f_\ell + f_{\ell'})) - G_M(1 - f_\ell) G_M(1 - f_{\ell'}).$$
  For distinct boxes $\ell \neq \ell'$, this identity holds verbatim
  (`IsOccupancyModel.covariance_occupancyInd_of_ne` in [`OccupancyMeasures.lean`](Papers/arxiv_2601_09508/OccupancyMeasures.lean)),
  since $\mathbb{P}(\nu_\ell = 0, \nu_{\ell'} = 0) = G_M(1 - (f_\ell + f_{\ell'}))$. On the diagonal
  $\ell = \ell'$, however, the event $\{(\nu_\ell, \nu_\ell) = (0, 0)\}$ is simply $\{\nu_\ell = 0\}$
  of probability $G_M(1 - f_\ell)$ rather than $G_M(1 - 2 f_\ell)$, so the diagonal covariance is the
  Bernoulli variance
  $$\mathrm{Cov}(\nu'_\ell, \nu'_\ell) = G_M(1 - f_\ell)\bigl(1 - G_M(1 - f_\ell)\bigr)$$
  (`IsOccupancyModel.covariance_occupancyInd_self`).
* **Counterexample**: `exists_occupancyModel_covariance_self_ne_pgf_formula` in
  [`OccupancyMeasures.lean`](Papers/arxiv_2601_09508/OccupancyMeasures.lean) constructs the canonical occupancy model over
  $\mathbb{N}$ with strictly positive geometric box frequencies $f_n = 2^{-(n + 1)}$ summing to $1$
  and $M \sim \mathrm{Poiss}(1)$, proving
  $$\mathrm{Cov}(\nu'_0, \nu'_0) = e^{-1/2}(1 - e^{-1/2}) \neq 0 = G_M(1 - 2 f_0) - G_M(1 - f_0)^2.$$
* **Repair**: Adding the explicit side condition $\ell \neq \ell'$ yields the valid off-diagonal
  covariance formula `IsOccupancyModel.covariance_occupancyInd_of_ne`. All downstream uses in
  `arXiv:2601.09508v3` — in particular Proposition 5, Part 2 (`main.tex`, lines 125 and 140–186,
  formalized in [`PoissonCharacterization.lean`](Papers/arxiv_2601_09508/PoissonCharacterization.lean)) — invoke Equation (8)
  only for distinct indices $\ell \neq \ell'$.
