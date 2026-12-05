# Sensor Design for Accuracy-Bounded Estimation via Maximum-Entropy Likelihood Synthesis

Lean 4 formalization of Raktim Bhattacharya, *"Sensor Design for Accuracy-Bounded Estimation via Maximum-Entropy Likelihood Synthesis"* (`arXiv:2605.11120v1`, compiled source `main_v2.tex`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). All paper-specific definitions, lemmas, theorems, and local instances are scoped inside `namespace Papers.arxiv_2605_11120`.

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing Raktim Bhattacharya, *"Sensor Design for Accuracy-Bounded Estimation via Maximum-Entropy Likelihood Synthesis"* (`arXiv:2605.11120v1`, compiled source `main_v2.tex`).

### 1. Convexity of $f$-Divergence Accuracy Constraint Sets (Section 2.1, Line 110)

#### Source Statement

In Section 2.1 (`main_v2.tex`, line 110 of `arXiv:2605.11120v1`), immediately after formulating the maximum-entropy likelihood synthesis problem

$$\min_{\pi \ll \pi_k^-} D_{\mathrm{KL}}(\pi \,\|\, \pi_k^-) \quad \text{s.t.} \quad \mathcal{D}(\pi, \pi_k^\star) \le \varepsilon_k,$$

the paper states:

> "The constraint set $\mathcal{C}_{\varepsilon_k} = \{\pi \in \mathcal{P}(\mathcal{X}) : \mathcal{D}(\pi, \pi_k^\star) \le \varepsilon_k\}$ is convex for Wasserstein, MMD, and moment constraints (ensuring a unique solution by strict convexity of the KL objective), but not generally for $f$-divergences."

#### Mathematical Analysis

In Section 3.3 (lines 222–225), an $f$-divergence is defined for a **convex** function $f : \mathbb{R}_+ \to \mathbb{R}$ with $f(1) = 0$ by

$$D_f(\mu \,\|\, \nu) = \int f\!\left(\frac{d\mu}{d\nu}\right) d\nu.$$

By Csiszár's classical convexity theorem for $f$-divergences (arising from the perspective function $(u, v) \mapsto v f(u / v)$ of a convex function $f$), the map $\pi \mapsto D_f(\pi \,\|\, \pi_k^\star)$ is convex on the space of probability measures $\mathcal{P}(\mathcal{X})$ (and jointly convex in $(\pi, \pi_k^\star)$): for any probability measures $\pi_1, \pi_2 \in \mathcal{P}(\mathcal{X})$, any $\sigma$-finite reference measure $\pi_k^\star$, and any weights $a, b \ge 0$ with $a + b = 1$,

$$D_f(a \pi_1 + b \pi_2 \,\|\, \pi_k^\star) \le a\, D_f(\pi_1 \,\|\, \pi_k^\star) + b\, D_f(\pi_2 \,\|\, \pi_k^\star).$$

Consequently, for every convex generator $f$ with $f(1) = 0$ and every budget $\varepsilon_k \ge 0$, the sublevel set

$$\mathcal{C}_{\varepsilon_k} = \{\pi \in \mathcal{P}(\mathcal{X}) : D_f(\pi \,\|\, \pi_k^\star) \le \varepsilon_k\}$$

is **always convex** (and likewise on the discrete probability simplex $\Delta_N$ for the shared-support $f$-divergence $D_f(w_k \,\|\, v_k) = \sum_j v_{k,j} f(w_{k,j} / v_{k,j})$ in Eq. `(12)`). Strict convexity of $D_{\mathrm{KL}}(\cdot \,\|\, \pi_k^-)$ therefore guarantees uniqueness of the optimal posterior for $f$-divergence constraints just as it does for Wasserstein, MMD, and moment constraints, whenever the feasible set contains a measure with finite relative entropy $D_{\mathrm{KL}}(\pi \,\|\, \pi_k^-) < \infty$.

*(Remark on Section 3.3, line 234)*: When particle supports are disjoint, Section 3.3 notes a numerical implementation heuristic in which target weights are interpolated onto the prior support via kernel smoothing before evaluating $\chi^2$-divergence. While an ad hoc surrogate functional need not be convex in general, the exact $f$-divergence $D_f(\cdot \,\|\, \pi_k^\star)$ of Eq. `(11)` always has convex sublevel sets.

#### Formal Verification and Refutation in Lean

All statements below are proved in `namespace Papers.arxiv_2605_11120` under standard Lean axioms:

- **Convexity inequality (`Papers/arxiv-2605.11120/Metrics.lean`)**: `fDiv_smul_add_smul_le` proves
  $$D_f(a \cdot \pi_1 + b \cdot \pi_2 \,\|\, \pi^\star) \le a \cdot D_f(\pi_1 \,\|\, \pi^\star) + b \cdot D_f(\pi_2 \,\|\, \pi^\star)$$
  for every `ConvexOn ℝ (Set.Ioi 0) f` with `f 1 = 0`, all probability measures `π₁, π₂ : Measure X`, any `[SigmaFinite π_star]`, and `a + b = 1` in `ℝ≥0`.
- **Sublevel convexity (`Papers/arxiv-2605.11120/Metrics.lean`)**: `convex_fDiv_synthesisConstraintSet` proves `Convex ℝ≥0 (synthesisConstraintSet (InformationTheory.fDiv f) π_star ε)` for every convex generator `f` with `f 1 = 0`, every `[SigmaFinite π_star]`, and every budget `ε : ℝ≥0∞`.
- **Non-existence of non-convex $f$-divergence constraint sets (`Papers/arxiv-2605.11120/Metrics.lean`)**: `not_exists_nonconvex_fDiv_constraint` proves
  $$\neg \exists (\pi^\star : \mathrm{Measure}\ \mathcal{X})\ (\varepsilon \in [0, \infty]),\; \neg \mathrm{Convex}_{\mathbb{R}_{\ge 0}}\big(\mathcal{C}_\varepsilon(D_f(\cdot \,\|\, \pi^\star))\big),$$
  establishing that no target measure $\pi^\star$ and budget $\varepsilon$ can produce a non-convex sublevel set for a convex $f$-divergence generator.
- **Uniqueness and discrete counterpart (`Papers/arxiv-2605.11120/Metrics.lean`)**: `unique_fDiv_isMaxEntPosterior` establishes posterior uniqueness at the measure level, while `convexOn_discreteFDiv` and `existsUnique_discreteFDiv_isParticleMaxEntWeights` establish simplex convexity and existence/uniqueness of the discrete maximum-entropy weights.
- **Multimodal benchmark verification (`Papers/arxiv-2605.11120/Scenarios.lean`)**: `convex_fDiv_constraint_scenarioBTarget`, `convex_chiSqDiv_constraint_scenarioBTarget`, `convex_jensenShannonDiv_constraint_scenarioBTarget`, `unique_fDiv_isMaxEntPosterior_scenarioB`, and `convexOn_discreteFDiv_scenarioB` instantiate these results directly on the multimodal JPDA target mixture `scenarioBTarget` and discrete Scenario B weights from Section 6.

## Source & Attribution

- **Title**: *Sensor Design for Accuracy-Bounded Estimation via Maximum-Entropy Likelihood Synthesis*
- **Author(s)**: Raktim Bhattacharya
- **Copyright**: Copyright © 2026 Raktim Bhattacharya (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.11120 (`arXiv:2605.11120v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

Rather than deriving a measurement likelihood from a forward sensor physics model and subsequently optimizing sensor placement, the paper inverts the Bayesian estimation design workflow:

1. **Information Design (Maximum-Entropy Likelihood Synthesis)**: Given a dynamical prior $\pi_k^-$, a target posterior $\pi_k^\star$ encoding an estimation accuracy specification, a distributional discrepancy $\mathcal{D}$, and a budget $\varepsilon_k \ge 0$, select
   $$\pi_k^{\mathrm{opt}} = \arg\min_{\pi \ll \pi_k^-} D_{\mathrm{KL}}(\pi \,\|\, \pi_k^-) \quad \text{s.t.} \quad \mathcal{D}(\pi, \pi_k^\star) \le \varepsilon_k,$$
   and recover the implied likelihood via the Radon–Nikodym derivative $L_k^{\mathrm{opt}} \propto d\pi_k^{\mathrm{opt}} / d\pi_k^-$ (or $L_{k,i}^\star \propto w_{k,i}^{\mathrm{opt}} / w_{k,i}^-$ on discrete particle ensembles).
2. **Accuracy Metrics**: Instantiates the synthesis problem at both the measure and particle levels for $p$-Wasserstein distance (including the linear-program coupling formulation, joint convexity, and Sinkhorn Gibbs-kernel scaling), Maximum Mean Discrepancy (RKHS mean embeddings, positive semidefinite Gram matrices, and Gaussian RBF kernels), Csiszár $f$-divergences (KL, reverse KL, Pearson $\chi^2$, and Jensen–Shannon divergences), moment/feature constraints (including $\ell_1$/$\ell_\infty$ linear reformulations), and hybrid multi-constraint / weighted discrepancies.
3. **Symmetric Exponential-Tilt Case**: Establishes closed-form optimality of the quadratic exponential tilt $d\pi^{\mathrm{opt}}/d\pi^-(e) \propto \exp(-\lambda \|e\|^2)$ under second-moment bounds $\mathbb{E}_\pi[\|e\|^2] \le \varepsilon^2$, monotone scalar root-finding for the particle Lagrange multiplier $\lambda \ge 0$, and exact univariate and multivariate Gaussian Kalman-like covariance updates.
4. **Parametric Distillation & Two-Layer Sensor Design**: Formalizes Gaussian-mixture, exponential-family, and $R$-sensor Gaussian kernel likelihoods (with unconstrained softmax and log-bandwidth reparameterization), scale-invariant log-domain weighted least-squares distillation, $W_2$-to-Dirac RMS error characterization, realizability gap bounds, effective sample size bounds $1 \le \mathrm{ESS}(w) \le N$, and two-layer recursive filter integration.
5. **Numerical Scenarios**: Constructs exact Gaussian and finite Gaussian-mixture models on $\mathbb{R}$ for Scenario A ($\mathcal{N}(-5, 9) \to \mathcal{N}(0, 0.25)$) and Scenario B (three-mode IMM prior to two-mode JPDA target), proving joint constraint feasibility, posterior uniqueness across metrics, discrete particle synthesis solvability, and two-layer sensor realizability.

### Scope Boundaries

- **Formalized under standard Lean axioms**: All mathematical definitions, convexity and uniqueness theorems, Radon–Nikodym and discrete likelihood recovery propositions, metric-specific measure and particle programs, Sinkhorn scaling convergence, exponential-tilt optimality and Gaussian Kalman-like updates, scale-invariant distillation identities, realizability and ESS bounds, and analytical Scenario A / Scenario B witnesses.
- **Computational heuristics**: Floating-point numerical solvers (L-BFGS-B restarts and outer bisection stopping tolerances) and pseudorandom Monte Carlo sampling ($N = 2000, M = 500$) are represented via their exact mathematical optimization formulations, deterministic candidate selection over arbitrary candidate families, and exact small-ensemble multimodal benchmarks. Section 7 discusses heuristic extensions and future work and contains no formal theorems.

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations (`Papers.arxiv_2605_11120`) |
|:--- |:--- |:--- |
| Section 2 (General Maximum-Entropy Framework) | `Papers/arxiv-2605.11120/Framework.lean` | `bayesUpdateMeasure`, `synthesisConstraintSet`, `IsMaxEntPosterior`, `unique_isMaxEntPosterior`, `optimalLikelihood`, `prop_likelihood_recovery`, `particleKL`, `strictConvexOn_particleKL`, `IsParticleMaxEntWeights`, `existsUnique_isParticleMaxEntWeights_of_convex_lsc`, `particleBayesUpdate`, `particleLikelihood`, `prop_particle_likelihood_recovery` |
| Section 3.1 (Wasserstein Distance) | `Papers/arxiv-2605.11120/Metrics.lean` | `convex_wasserstein_synthesisConstraintSet`, `unique_wasserstein_isMaxEntPosterior`, `IsWassersteinProgramFeasible`, `discreteWassersteinDist`, `convexOn_particleKL_wassersteinProgram`, `existsUnique_discreteWasserstein_isParticleMaxEntWeights`, `sinkhornGibbsKernel`, `tendsto_sinkhornPlan_iterate_gibbsKernel` |
| Section 3.2 (Maximum Mean Discrepancy) | `Papers/arxiv-2605.11120/Metrics.lean` | `mmdDist`, `convex_mmd_synthesisConstraintSet`, `unique_mmd_isMaxEntPosterior`, `gramMatrix`, `posSemidef_gramMatrix`, `discreteMMDSq`, `mmdDist_finiteProbMeasure_sq_eq_discreteMMDSq`, `existsUnique_discreteMMD_isParticleMaxEntWeights`, `gaussianRBFKernel`, `posSemidef_gaussianRBFKernel` |
| Section 3.3 ($f$-Divergence Metrics) & Section 2.1 | `Papers/arxiv-2605.11120/Metrics.lean` | `fDiv_smul_add_smul_le`, `convex_fDiv_synthesisConstraintSet`, `not_exists_nonconvex_fDiv_constraint`, `unique_fDiv_isMaxEntPosterior`, `klGenerator`, `reverseKLGenerator`, `chiSqGenerator`, `jensenShannonGenerator`, `discreteFDiv`, `convexOn_discreteFDiv`, `existsUnique_discreteFDiv_isParticleMaxEntWeights` |
| Sections 3.4–3.5 (Moment, Feature, and Hybrid Constraints) | `Papers/arxiv-2605.11120/Metrics.lean` | `momentDiscrepancy`, `discreteMomentDiscrepancy`, `existsUnique_discreteMoment_isParticleMaxEntWeights`, `norm_pi_le_iff_bounds`, `sum_abs_le_iff_exists_bounds`, `hybridMultiConstraintSet`, `hybridWeightedDiscrepancy`, `convex_hybridMultiConstraintSet`, `existsUnique_discreteHybridMulti_isParticleMaxEntWeights` |
| Section 4 (Special Symmetric Case) | `Papers/arxiv-2605.11120/SymmetricTilt.lean` | `quadTiltPartition`, `quadTiltPosterior`, `rnDeriv_quadTiltPosterior`, `prop_exp_tilt_optimal`, `particleTiltWeights`, `particleTiltSecondMoment`, `particleTiltWeights_isParticleMaxEntWeights`, `exists_particleTilt_multiplier`, `quadTiltPosterior_gaussianReal`, `klDiv_quadTiltPosterior_gaussianReal`, `quadTiltPosterior_multivariateGaussian`, `klDiv_quadTiltPosterior_multivariateGaussian` |
| Section 5 (Likelihood Parameterization and Sensor Design) | `Papers/arxiv-2605.11120/SensorDesign.lean` | `SensorSuiteParams`, `IsValidSensorParams`, `softmaxWeights`, `expBandwidths`, `sensorParamsOfUnconstrained`, `sensorMixtureLikelihood`, `mogLikelihood`, `expFamilyLikelihood`, `rawDistillationLoss`, `scaleInvariantFittingLoss`, `scaleInvariantFittingLoss_eq_zero_iff`, `tendsto_scaleInvariantFittingLoss_particleSupportSensorSuite`, `wassersteinEDist_two_finiteProbMeasure_dirac`, `realizabilityGap`, `realizabilityGap_le_of_triangle`, `effectiveSampleSize`, `one_le_effectiveSampleSize`, `effectiveSampleSize_le_card`, `layer2SensorFit`, `twoLayerSensorStep`, `recursiveSensorStep` |
| Section 6 (Numerical Experiments) | `Papers/arxiv-2605.11120/Scenarios.lean` | `gaussianMixtureMeasure`, `scenarioAPrior`, `scenarioATarget`, `klDiv_scenarioATarget_scenarioAPrior`, `scenarioA_synthesisConstraintSets_nonempty_and_kl_finite`, `scenarioBPrior`, `scenarioBTarget`, `variance_id_scenarioBPrior`, `variance_id_scenarioBTarget`, `scenarioBCoupling`, `existsUnique_scenarioB_discreteWasserstein_maxEnt`, `existsUnique_scenarioB_discreteMMD_maxEnt`, `existsUnique_scenarioB_discreteMoment_maxEnt`, `existsUnique_scenarioB_discreteFDiv_maxEnt`, `scenarioBSensorSuite`, `scenarioBTwoLayerStep`, `convex_fDiv_constraint_scenarioBTarget` |
| Top-level umbrella | `Papers/arxiv-2605.11120.lean` | Re-exports all five modules above |
