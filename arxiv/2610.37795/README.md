# Universal Short-Time Fourier Transform: Data-Adaptive Window-Length Selection for Time-Frequency Analysis

## Source & Attribution

- **Title**: *Universal Short-Time Fourier Transform: Data-Adaptive Window-Length Selection for Time-Frequency Analysis*
- **Author(s)**: Manan Mittal, Kanad Sarkar, Ryan M. Corey, John R. Buck, Andrew C. Singer
- **Copyright**: Copyright © 2026 Manan Mittal, Kanad Sarkar, Ryan M. Corey, John R. Buck, Andrew C. Singer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.37795 (`arXiv:2610.37795v1`); arXiv eess.SP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

This directory contains a complete, `sorry`-free Lean 4 formalization of the mathematical
definitions, propositions, theorems, corollaries, and appendix proofs of `arXiv:2610.37795v1`,
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external
megatheorem axioms. Three minor statement discrepancies in `arXiv:2610.37795v1` are resolved with
explicit counterexample theorems and sharp repaired theorems documented below under
`## Formalization Notes`:

- **Section II (`Papers/arxiv_2610_37795/Defs.lean`)**: Causal frame boundaries $n_m = m H$,
  zero-padded causal observation buffers $\mathbf{x}_m \in \mathbb{R}^N$, resolution memory states
  $s \in \{0, \dots, s_{\max}\}$ with $s_{\max} = \lfloor N / H \rfloor - 1$, physical window
  supports $L_s = (s + 1) H$, right-aligned unit-sum taper predicate `IsCandidateTaper`, ternary
  transition actions (`maintain`, `grow`, `reset`), admissible window schedules $\mathcal{T}_M$,
  and bounded-switch schedules $\mathcal{T}_{k,M}$.
- **Section II-A (`Papers/arxiv_2610_37795/CandidateBank.lean`)**: Concrete normalized uniform
  rectangular (`uniformTaper`) and truncated-Gaussian (`gaussianTaper`) candidate tapers, windowed
  frames $\mathbf{z}_{m,s} = \mathbf{w}_{L_s} \odot \mathbf{x}_m$, the unitary $N$-point discrete
  Fourier transform $\mathcal{F}_N$ and its inverse $\mathcal{F}_N^{-1}$ bridged to Mathlib's
  `ZMod.dft` and `ZMod.unitaryDFT`, Parseval–Plancherel unitarity, single-impulse flat spectral
  magnitude, conjugate symmetry on real frames, and candidate spectra $\mathbf{X}_{m,s}$.
- **Section III (`Papers/arxiv_2610_37795/RenyiEntropy.lean`)**: Order-three base-2 Rényi entropy
  $H_3(v) = -\frac{1}{2} \log_2 (\sum_i v_i^3)$ (`InformationTheory.discreteRenyiEntropyBits 3`) on
  finite probability mass functions (`ProbabilityTheory.IsProbDist`), point-mass zero
  characterization ($H_3(v) = 0 \iff v$ is a point mass), uniform upper bound $H_3(v) \le \log_2 K$,
  frame energy $E_{m,s} = \|\mathbf{z}_{m,s}\|_2^2$, right-aligned padding and active-slice
  operators, temporal and weighted spectral energy PMFs $p_{m,s}$ and $q_{m,s}$, and normalized
  joint time-frequency resolution loss $\ell_{m,s} \in [0, 2]$.
- **Section III, Section VI & Appendix A (`Papers/arxiv_2610_37795/EntropyFloor.lean`)**: Composite
  analysis operator $\mathcal{A}_{L_s} = \mathcal{P}_{\mathcal{K}} \mathcal{F}_N \iota_{L_s}$,
  injectivity for full $N$-bin complex frames and unique-bin real frames, **Theorem 1** (Positive
  Discrete STFT Entropy Floor, proved via unit-sphere compactness and flat DFT magnitude of unit
  impulses), standardized across-candidate loss $d_{m,s}$, 2-D global spectrogram Rényi entropy
  $\mathcal{H}_3^{\mathrm{TF}}$, and non-vacuity witness `entropyFloor_nonvacuous`.
- **Section IV-A–C (`Papers/arxiv_2610_37795/UniversalRegret.lean`)**: Cumulative standardized
  schedule loss $D_M(\tau)$, exponential likelihood $P(\widetilde{\mathbf{x}}^M \mid \tau) =
  \exp(-\beta D_M(\tau))$, hindsight oracle weight $P^*(\widetilde{\mathbf{x}}^M)$, universal
  mixture $\widetilde{P}_u(\widetilde{\mathbf{x}}^M)$, cumulative mix-loss $L_M^{\mathrm{mix}}$,
  the mixture domination inequality, ternary Krichevsky–Trofimov (KT) add-$1/3$ transition rules
  (`PaperLib.Statistics.Sequential.TernaryKrichevskyTrofimov`), marginal Dirichlet integral over
  $\Delta^2$ (`TauCeti.Probability.dirichletMeasure`), closed-form schedule prior $P(\tau)$, and
  sub-probability normalization $\sum_{\tau \in \mathcal{T}_M} P(\tau) \le 1$.
- **Section IV-C (`Papers/arxiv_2610_37795/RegretBounds.lean`)**: **Proposition 1** (Schedule Code
  Length Bound), **Theorem 2** (U-STFT Mix-Loss Regret Bound), **Corollary 1** (Finite-sample
  excess loss bound, vanishing positive excess loss, and sharp $\limsup \le 0$ bound, plus
  counterexamples for the unqualified $= 0$ limit on both `suboptimalFixedLoss` and the realized
  U-STFT signal `altTwoSignal`), and non-vacuity witness `regretBounds_nonvacuous`.
- **Section V-A (`Papers/arxiv_2610_37795/TrellisRecursion.lean`)**: State-dependent Markovian
  transition rates $P_T(s' \mid s)$ (`trellisKernel` as a `ProbabilityTheory.IsStochasticMatrix`),
  sparse dyadic lattice $\mathbb{L}_{\mathrm{dyadic}}$ and its logarithmic cardinality bound
  `card_dyadicLattice_le`, forward trellis recursion bridged to
  `PaperLib.Probability.MarkovChain.ForwardFiltering` for predictive priors $\pi_{m-1}(s)$,
  marginal frame evidences $\widetilde{P}_u(\mathbf{x}_m \mid \widetilde{\mathbf{x}}^{m-1})$, and
  filtered posteriors $\mu_m(s)$, **Theorem 3** (Exact State Aggregation on the Memory Trellis),
  counterexamples and repairs for the two Section V-A statement discrepancies, and non-vacuity
  witness `trellisRecursion_nonvacuous`.
- **Section V-B, V-C & Section VI (`Papers/arxiv_2610_37795/Synthesis.lean`)**: Posterior-weighted
  composite complex spectrum $S_A[m,k]$ and effective analysis window $\mathbf{g}_m$,
  **Proposition 2** (Effective-Window Identity $S_A[m,\cdot] = \mathcal{F}_N(\mathbf{g}_m \odot
  \mathbf{x}_m)$), continuous stationary-phase integral linearity, **Theorem 4** (Posterior Mix-Loss
  Dominance via `InformationTheory.discreteKLDiv` and `ForwardFiltering`), strict positivity of the
  cumulative sample envelope $E[n] = \sum_m g_m^{\mathrm{ext}}[n] > 0$ across $[0, M H)$,
  pre-normalized signal $u[n] = x[n] / E[n]$, companion synthesis stream $S_F[m,\cdot]$,
  **Theorem 5** (Exact Identity Reconstruction via inverse unitary DFT and unweighted overlap-add
  synthesis), vanishing normalized reconstruction error $\mathcal{E}_{\mathrm{rec}} = 0$, the
  hyperbolic chirp instantaneous frequency trajectory $f_c(t)$, and non-vacuity witness
  `synthesis_nonvacuous`.

## Formalization Notes

Three minor repairable statement discrepancies in `paper.tex`
(`arXiv:2610.37795v1`) were identified during formalization; each has a compiling counterexample
theorem and a sharp repaired formalization proved under standard Lean axioms:

1. **Unqualified fixed-window asymptotic equality in Corollary 1 (`\label{cor:fixed-window}`,
   `paper.tex:342-346`, `arXiv:2610.37795v1`)**:
   - *Observation*: Corollary 1 states that $\lim_{M \to \infty} \frac{1}{M}(L_M^{\mathrm{mix}} -
     \sum_{m=1}^M d_{m,s^*}) = 0$ for every fixed state $s^*$ with $\pi_0(s^*) > 0$. When $s^*$ is
     strictly suboptimal relative to another admissible schedule, the universal mixture tracks the
     better schedule and the excess loss becomes strictly negative at a linear rate.
   - *Counterexample & repair (`Papers/arxiv_2610_37795/RegretBounds.lean`)*: For
     `suboptimalFixedLoss` ($s_{\max} = 1$, loss $0$ at state $0$ and $1$ at state $1$, uniform
     $\pi_0$, $\beta = 1$), `tendsto_suboptimalFixedLoss_excess_div_atTop` proves the per-frame
     excess loss converges to $-1 \ne 0$ (`not_tendsto_zero_suboptimalFixedLoss_excess_div`).
     Moreover, `not_tendsto_zero_altTwoSignalLoss_excess_div` proves the same failure end-to-end on
     the realized U-STFT standardized resolution loss `altTwoSignalLoss` generated by the period-2
     real signal `altTwoSignal` ($H = 2, N = 4$, uniform tapers, unique-bin real DFT). The sharp
     true asymptotic guarantees are `limsup_fixedWindow_mixLoss_sub_div_le_zero_of_bounded`
     ($\limsup \le 0$), `tendsto_max_zero_fixedWindow_mixLoss_sub_div_atTop` (vanishing positive
     excess), and `tendsto_fixedWindow_mixLoss_sub_div_atTop_of_nonneg` (convergence to $0$ when the
     excess is nonnegative).

2. **Combined `maintain` and `reset` transition mass at state $s = 0$ (Section V-A,
   `\label{eq:trans-maintain}`–`\label{eq:trans-reset}` and
   `\label{eq:prior-reset}`–`\label{eq:prior-step}`,
   `paper.tex:358-371, 423-436`, `arXiv:2610.37795v1`)**:
   - *Observation*: For $0 \le s < s_{\max}$, both `maintain` ($s \to s$) and `reset` ($s \to 0$) map
     state $s = 0$ to state $0$ with probability $\frac{1/3}{0+1} = 1/3$. Evaluating Equation
     `\label{eq:prior-reset}` at $s = 0$ using a single $P_T(0 \mid 0) = 1/3$ reset term while
     restricting `\label{eq:prior-step}` to $0 < s \le s_{\max}$ omits the $0 \to 0$ `maintain`
     contribution $\frac{1}{3}\mu_m(0)$, leaving total mass $1 - \frac{1}{3}\mu_m(0) < 1$ when
     $\mu_m(0) > 0$.
   - *Counterexample & repair (`Papers/arxiv_2610_37795/TrellisRecursion.lean`)*: On $s_{\max} = 1$
     with uniform $\mu$, `sum_literalPaperPriorUpdate_ne_one` proves the unmerged update
     `literalPaperPriorUpdate` sums to $5/6 \ne 1$. Summing all admissible actions mapping $s$ to
     $\mathrm{next}$ in `trellisTransition` / `trellisKernel` ($P_T(0 \mid 0) = 2/3$ for
     $s_{\max} \ge 1$) restores row-stochasticity (`isStochasticMatrix_trellisKernel`) and unit
     prior mass (`sum_propagatePrior_trellisTransition_eq_one`).

3. **Markovian trellis schedule prior vs. Dirichlet-multinomial prior in Theorem 3
   (`\label{thm:state-exactness}`,
   `paper.tex:438-454`, `arXiv:2610.37795v1`)**:
   - *Observation*: Theorem 3 writes the forward trellis evidence product as $\sum_{\tau \in
     \mathcal{T}_M} P(\tau) \exp\{-\beta D_M(\tau)\}$, referring to the Section IV-C symbol
     $P(\tau)$. In Section IV-C, $P(\tau)$ is the
     full-history exchangeable Dirichlet-multinomial prior $P_{\mathrm{Dir}}(\tau)$, whereas Section
     V-A obtains an $\mathcal{O}(s_{\max})$ Markovian recursion by conditioning KT transition rates
     on the current run depth $(r, g, u) = (0, s_m, 0)$, producing the Markovian transition kernel
     $P_T(s_{m+1} \mid s_m)$.
   - *Counterexample & repair (`Papers/arxiv_2610_37795/TrellisRecursion.lean`)*: On
     `discrepancyCounterexampleLoss` ($s_{\max} = 1$, $M = 2$, $\beta = 1$, uniform $\pi_0$),
     `prod_marginalFrameEvidence_discrepancyCounterexampleLoss` evaluates the forward trellis product
     to $(11 + 13 e^{-1}) / 24$, whereas
     `universalMixture_dirichletSchedulePrior_discrepancyCounterexampleLoss` evaluates the
     Dirichlet-multinomial mixture to $(8 + 8 e^{-1}) / 24$
     (`trellis_prod_ne_dirichlet_universalMixture`). As proved in
     `prod_marginalFrameEvidence_trellisTransition_eq_universalMixture`, the forward trellis product
     computes the exact universal schedule mixture weighted by the Markovian trellis schedule prior
     $P_{\mathrm{trellis}}(\tau) = \pi_0(s_1) \prod_{m=1}^{M-1} P_T(s_{m+1} \mid s_m)$
     (`markovSchedulePrior`); correspondingly, Theorem 4's cumulative trellis regret bound
     (`sum_posteriorExpectedLoss_add_kl_le_cumulativeLoss_add` in
     `Papers/arxiv_2610_37795/Synthesis.lean`) holds with code length
     $-\beta^{-1}\ln P_{\mathrm{trellis}}(\tau^*)$ rather than the Dirichlet-multinomial code-length
     bound of Theorem 2.

## Module Mapping

| Source section (`paper.tex`) | Lean module | Main declarations |
| :--- | :--- | :--- |
| Section II | `Papers/arxiv_2610_37795/Defs.lean` | `frameBoundary`, `zeroPadSignal`, `observationBuffer`, `maxState`, `windowSupport`, `IsCandidateTaper`, `TransitionAction`, `isAdmissibleTransition`, `IsAdmissibleSchedule`, `admissibleSchedules`, `stepAction`, `actionCount`, `numResolutionChanges`, `boundedSwitchSchedules` |
| Section II-A | `Papers/arxiv_2610_37795/CandidateBank.lean` | `card_activeSupport`, `uniformTaper`, `isCandidateTaper_uniformTaper`, `gaussianTaper`, `isCandidateTaper_gaussianTaper`, `windowedFrame`, `realToComplexFrame`, `unitaryDFT`, `invUnitaryDFT`, `sum_norm_unitaryDFT_sq`, `norm_unitaryDFT_single_sq`, `conjFreqBin`, `unitaryDFT_realToComplexFrame_conjFreqBin`, `candidateSpectrum` |
| Section III | `Papers/arxiv_2610_37795/RenyiEntropy.lean` | `IsFinPMF`, `renyiEntropy3`, `IsPointMass`, `renyiEntropy3_eq_zero_iff_isPointMass`, `renyiEntropy3_le_logb_card`, `div_logb_card_mem_Icc`, `frameEnergy`, `realFrameEnergy`, `rightPadComplex`, `activeSliceComplex`, `temporalEnergyPMF`, `weightedSpectralEnergy`, `spectralEnergyPMF`, `normalizedResolutionLoss`, `normalizedResolutionLoss_mem_Icc` |
| Section III, VI & Appendix A | `Papers/arxiv_2610_37795/EntropyFloor.lean` | `analysisOp`, `RetainsUniqueRealBins`, `standardRealUniqueBins`, `analysisOp_ne_zero_of_univ`, `analysisOp_realToComplexFrame_ne_zero_of_retainsUniqueRealBins`, `exists_pos_entropy_floor_complex`, `exists_pos_entropy_floor_real`, `exists_pos_entropy_floor_windowedFrame`, `candidateMean`, `candidateStd`, `standardizedLoss`, `globalSpectrogramPMF`, `globalSpectrogramRenyi3`, `entropyFloor_nonvacuous` |
| Section IV | `Papers/arxiv_2610_37795/UniversalRegret.lean` | `cumulativeLoss`, `pathLikelihood`, `bestScheduleLoss`, `hindsightOracleLikelihood_eq_exp_neg_mul_bestScheduleLoss`, `universalMixture`, `mixLoss`, `mixLoss_le_cumulativeLoss_add`, `ktResetProb`, `ktGrowProb`, `ktMaintainProb`, `dirichletMultinomialWeight`, `dirichletIntegral`, `dirichletIntegral_eq_dirichletMultinomialWeight`, `dirichletSchedulePrior`, `sum_dirichletSchedulePrior_le_one` |
| Section IV-C | `Papers/arxiv_2610_37795/RegretBounds.lean` | `ktCodeLengthConst`, `neg_log_dirichletSchedulePrior_le`, `mixLossRegret`, `mixLossRegret_le`, `fixedWindow_mixLoss_sub_le`, `tendsto_fixedWindow_regretBound_div_atTop`, `tendsto_max_zero_fixedWindow_mixLoss_sub_div_atTop`, `limsup_fixedWindow_mixLoss_sub_div_le_zero_of_bounded`, `not_tendsto_zero_suboptimalFixedLoss_excess_div`, `altTwoSignal`, `altTwoSignalLoss`, `not_tendsto_zero_altTwoSignalLoss_excess_div`, `regretBounds_nonvacuous` |
| Section V-A | `Papers/arxiv_2610_37795/TrellisRecursion.lean` | `trellisMaintainProb`, `trellisGrowProb`, `trellisResetProb`, `trellisTransition`, `trellisKernel`, `isStochasticMatrix_trellisKernel`, `dyadicLattice`, `card_dyadicLattice_le`, `uniformInitialPrior`, `marginalFrameEvidence`, `filteredPosterior`, `propagatePrior`, `trellisPriorSeq`, `trellisPosteriorSeq`, `markovSchedulePrior`, `prod_marginalFrameEvidence_trellisTransition_eq_universalMixture`, `sum_literalPaperPriorUpdate_ne_one`, `trellis_prod_ne_dirichlet_universalMixture`, `trellisRecursion_nonvacuous` |
| Section V-B, V-C & VI | `Papers/arxiv_2610_37795/Synthesis.lean` | `compositeSpectrum`, `effectiveWindow`, `compositeSpectrum_eq_candidateSpectrum_effectiveWindow`, `stationaryPhaseIntegral`, `frameMixLoss`, `posteriorExpectedLoss`, `discreteKL`, `posteriorExpectedLoss_eq_frameMixLoss_sub_kl`, `posteriorExpectedLoss_le_frameMixLoss`, `sum_frameMixLoss_trellisPriorSeq_eq_mixLoss`, `sum_realizedLoss_le_mixLoss`, `sampleEnvelope_pos_of_lt`, `prenormalizedSignal`, `companionSynthesisSpectrum`, `overlapAddSynthesis_effectiveWindow_eq`, `normalizedReconstructionError_overlapAddSynthesis_eq_zero`, `hyperbolicChirpFreq`, `synthesis_nonvacuous` |
| Paper umbrella | `Papers/arxiv_2610_37795.lean` | Re-exports all modules under `namespace Papers.arxiv_2610_37795` |
