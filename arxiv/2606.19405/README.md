# Multi-Type Branching Inference on Contact Trees with Application to COVID-19 (`arXiv:2606.19405v1`)

Lean 4 formalization of the mathematical model, backward Kolmogorov ODEs, stationary distribution, spectral-gap convergence, contact-tree likelihood, reparameterisation scaling laws, and Bayesian posterior specifications from `arXiv:2606.19405v1` (`Manuscript.tex`).

## Formalization Notes

This document records the minor, locally repairable statement and display discrepancies identified in the compiled LaTeX source (`Manuscript.tex`, `arXiv:2606.19405v1`, *Multi-type branching inference on contact trees with application to COVID-19* by Augustine Okolie, Johannes Müller, Eno Akarawak, and Isaac Ajiboye) during formalization in Lean 4. Every discrepancy below admits an explicit formal counterexample under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) together with a verified adjusted formulation used throughout the formalization.

---

### 1. Shifted Integration Limits and Arguments in the Fixed-Degree Volterra Step (`Manuscript.tex:365-366`)

- **Source location**: Section 2.1, unnumbered variation-of-constants display inside the proof of Proposition for $D_j^i(t)$ (`eq:D_fixed`, `Manuscript.tex:365-366`).
- **Printed formula**:
  $$D_j^i(t) = \sigma e^{-(\gamma + (k-i)\beta)(t-\tau)} \chi_i(j) + \int_0^{t-\tau} (k-i)\beta e^{-(\gamma+(k-i)\beta)(t-\tau-c)}\bigl[E_0(c) D_j^{i+1}(c) + E_{i+1}(c) D_j^0(c)\bigr]\,dc.$$
- **Note**: For $\tau > 0$, $D_j^m$ has initial condition imposed at $\tau$ (`D_j^m(\tau) = \sigma \chi_m(j)`) and solves the backward ODE on $[\tau, \infty)$. Integrating over $c \in [0, t-\tau]$ with kernel $e^{-(\gamma+(k-i)\beta)(t-\tau-c)}$ and unshifted arguments $E_0(c), D_j^{i+1}(c), E_{i+1}(c), D_j^0(c)$ evaluates $D_j^m$ at times below $\tau$ and shifts the kernel argument by $\tau$, disagreeing with the ODE solution whenever $\tau > 0$.
- **Lean counterexample**: `Papers.arxiv_2606_19405.proof_shifted_volterra_counterexample` (`Papers/arxiv_2606_19405/FixedObsDensityODE.lean`) constructs global ODE solutions `E, D` for $\theta = (\beta = 1, \mu = 0, \sigma = 1)$, $k = 1$, $i = 0$, $j = 1$, $\tau = 1$, $t = 2$, proving that the printed shifted integral differs strictly from `fixedObsDensity θ 1 1 1 0 2`.
- **Formalization**: Integrate over $s \in [\tau, t]$ with kernel $e^{-(\gamma+(k-i)\beta)(t-s)}$ and unshifted integrands evaluated at $s$, formalized in `fixedObsVolterraStep` and verified in `IsFixedObsDensitySol.eq_fixedObsVolterraStep` and `fixedObsDensity_eq_volterraStep`.

---

### 2. Sign discrepancy in the Reparameterised Density ODE `eq:Dij_reparam` (`Manuscript.tex:962-966`)

- **Source location**: Section 2.5 (`sec:reparam`), `eq:Dij_reparam` (`Manuscript.tex:962-966`).
- **Printed formula**: Inside the overall factor $-\gamma[\,\cdots]$, both infection source terms $\frac{(k-i)R_0(k)}{k}\widehat{E}_0 D_j^{i+1}$ and $\frac{(k-i)R_0(k)}{k}E_{(i+1,k)}\widehat{D}_j^0$ are printed with `+` signs.
- **Note**: Distributing the leading $-\gamma$ gives negative contributions $-\frac{(k-i)R_0(k)\gamma}{k}(\cdots) = -(k-i)\beta(\cdots)$, contradicting the positive signs on those terms in `eq:D_random` (`Manuscript.tex:418-423`).
- **Lean counterexample**: `Papers.arxiv_2606_19405.literal_eq_Dij_reparam_false` (`Papers/arxiv_2606_19405/RandomObsDensityODE.lean`) evaluates at $W = \mathrm{deterministic}(1)$, $\theta = (1, 1/2, 1/2)$, $k = 1$, $i = 0$, $j = 1$, $\tau = 0$, $t = 0$: the literal expression gives $-1/2$ whereas the true right-derivative is $+1/2$, disproving `HasDerivWithinAt`.
- **Formalization**: Subtract the two infection source terms inside $-\gamma[\,\cdots]$, proved in `randomObsDensity_hasDerivWithinAt_reparam`.

---

### 3. Worked Three-Tip Likelihood Formula `eq:L5-final` and `eq:lik3-final` (`Manuscript.tex:821-864`)

- **Source location**: Section 3.1, worked example for $n = 3$ observations, `eq:L5-final` (`Manuscript.tex:821-830`) and `eq:lik3-final` (`Manuscript.tex:843-864`).
- **Note**: The printed closed-form factorization pulls a common factor $L_4$ outside the bracketed daughter-role sum at $\tau_2$, multiplies internal branches by single-tip transition densities $D_{i_0+1}^{(i_0,k)}(\Delta_0)$ and $D_{i_0+2}^{(i_0+1,k)}(\Delta_1)$ (and $\widehat{D}^0_{i_0+2}(\Delta_1)$), and treats the newborn daughter carrying the $\tau_1$ subtree as contributing $\widehat{D}^0_{i_0+2}(\Delta_1) L_4$ with root degree $k$ retained inside $L_4$. Along internal edges, the backward ODE propagates the full downstream subtree density via `randomBranchSol` initialized with `eq:branching-contribution` (`Manuscript.tex:663-669`), and when the newborn daughter carries the subtree rooted at $\tau_1$, its entire root-degree dependence is integrated out with weights $w_\ell$. Furthermore, since $D_j^{(i,k)}(0) = \sigma \chi_i(j) = 0$ for $j \neq i$, the factor $D_{i_0+1}^{(i_0,k)}(\Delta_0)$ forces `eq:lik3-final` to vanish whenever $\Delta_0 = 0$.
- **Lean counterexamples**: `Papers.arxiv_2606_19405.literal_eq_lik3_final_vanishes_at_zero` and `Papers.arxiv_2606_19405.literal_eq_lik3_final_strict_pos_false` (`Papers/arxiv_2606_19405/LikelihoodErrata.lean`) refute the printed expression `literalLik3Final` both when an internal branch has zero length and on the strictly time-ordered tree with $t_0 = -3, \tau_2 = -2, \tau_1 = -1, t_1 = -1, t_2 = t_3 = 0$ where all five elapsed times equal $1$ ($\Delta_0 = \Delta_1 = \Delta_{12} = \Delta_{21} = \Delta_{31} = 1$, $k = 3$, $\sigma = e^{-50}$).
- **Formalization**: Evaluate subtree densities recursively using `subtreeObsDensity` and `avgNewbornSubtreeObsDensity` via `randomBranchSol` (`Papers/arxiv_2606_19405/Likelihood.lean`), consistent with `eq:branching-contribution` (`Manuscript.tex:663-678`).

---

### 4. Index Scoping and Extraneous Transition Factors in `eq:likelihood-conditioned` (`Manuscript.tex:881-900`)

- **Source location**: Section 3.2, Theorem `thm:likelihood`, `eq:likelihood-conditioned` (`Manuscript.tex:881-900`).
- **Note**: In the displayed formula `eq:likelihood-conditioned`, the root state index $i_0$ is summed inside $\sum_{i_0=0}^k \frac{\pi_{i_0 \mid k}}{1 - E_{(i_0,k)}(-\hat t_0)}$ while simultaneously appearing free in $D^{(i_0,k)}_{i_{0+1}}(\Delta_0)$ outside the sum. Moreover, multiplying $\prod_{\ell=1}^n D^{(i_\ell,k)}_{j_\ell}(\Delta_\ell)$ together with $D^{(i_0,k)}_{i_{0+1}}(\Delta_0)$ and all $n - 1$ internal branching products over-counts observation densities (for $n = 2$, yielding five $D$-factors scaling as $O(\sigma^4)$ after root conditioning, whereas the true conditioned 2-tip likelihood scales as $\Theta(\sigma^2)$).
- **Lean counterexample**: `Papers.arxiv_2606_19405.literal_eq_likelihood_conditioned_false` (`Papers/arxiv_2606_19405/LikelihoodErrata.lean`) proves on a supercritical model ($W = \mathrm{deterministic}(3)$, $\mathbb{E}[K] = 3 > 1$, $\theta = (1, 1, e^{-50})$, growth rate $r = 1 - e^{-50} > 0$ solving `eigenCharFun W θ r = 1`, with the exact stationary distribution $\pi_{i\mid k} = \mathrm{condStationary}\,\theta\,r\,k\,i$) and a strictly time-ordered 2-tip tree ($t_0 = -2$, $\tau_1 = -1$, $t_1 = t_2 = 0$, $\Delta_0 = \Delta_1 = \Delta_2 = 1$) that `literalThmLikelihoodN2` differs strictly from `condTreeLikelihood` for every choice of the free indices $i_0, i_1, i_2, i_m \in \{0, 1, 2, 3\}$.
- **Formalization**: Place the recursive pruning likelihood `treeLikelihood W θ i₀ k t₀ T` inside the weighted sum over `k` and `i₀` in `condTreeLikelihood` (and `bayesCondTreeLikelihood`), proved normalized at $n = 1, k = 0$ in `integral_condTreeLikelihood_single_tip_zero_deg`.

---

### 5. Global Jacobian Scaling Exponent in `sec:reparam` (`Manuscript.tex:980-983`)

- **Source location**: Section 2.5 (`sec:reparam`), prose following `eq:scaling` (`Manuscript.tex:980-983`).
- **Printed claim**: The prose states that rescaling all rates by $\gamma$ produces "the global Jacobian factor $\gamma^n$ from the $n$ tip initial conditions $\sigma \chi_i(j) = p_{\mathrm{obs}} \gamma \chi_i(j)$".
- **Note**: A rooted binary tree with $n$ tips has $n - 1$ internal branching nodes (`ContactTree.numTips_eq_numBranches_add_one`), and each branching event contributes a factor $(k-i)\beta = (k-i) R_0(k) \gamma / k$, supplying an additional factor of $\gamma^{n-1}$. The exact global scaling factor is therefore $\gamma^n \cdot \gamma^{n-1} = \gamma^{2n-1}$, agreeing with $\gamma^n$ only when $n = 1$ or $\gamma = 1$.
- **Lean counterexample**: `Papers.arxiv_2606_19405.literal_eq_scaling_gamma_pow_tips_false` (`Papers/arxiv_2606_19405/ScalingAndBayes.lean`) proves on a 2-tip strictly time-ordered contact tree with $\gamma = 2$ that the true likelihood scales by $\gamma^3 = 8 \neq \gamma^2 = 4$.
- **Formalization**: Full scaling laws with factor `c₀ ^ (2 * T.numTips - 1)` are proved for `subtreeObsDensity`, `avgNewbornSubtreeObsDensity`, `treeLikelihood`, `condTreeLikelihood`, and `bayesCondTreeLikelihood` (`subtreeObsDensity_scaleRates`, `treeLikelihood_scaleRates`, `condTreeLikelihood_scaleRates`, `bayesCondTreeLikelihood_scaleRates`).

---

### 6. Fixed Index `i` Instead of Summation Index `s` in `eq:state_marg` (`Manuscript.tex:1164-1170`)

- **Source location**: Section 4.2.1 (`subsubsec:bayes_model`), `eq:state_marg` (`Manuscript.tex:1164-1170`).
- **Printed formula**:
  $$\log\Bigl(\sum_{s=0}^k \pi_s (k-i)\beta e^{-(\gamma + (k-i)\beta)\delta}\Bigr).$$
- **Note**: The equilibrium weight uses the summation index $\pi_s$ while the branching rate and survival exponent retain a fixed index $i$ instead of $s$.
- **Lean counterexample**: `Papers.arxiv_2606_19405.literal_eq_state_marg_fixed_i_false` (`Papers/arxiv_2606_19405/PriorModels.lean`) exhibits strictly positive parameters $k = 2$, $i = 0$, $\delta = 1$, $\theta = (1, 1/2, 1/2)$ and positive normalized weights $\pi$ for which the fixed-$i$ sum differs strictly from the true marginalisation over $s$.
- **Formalization**: Evaluate the rate and survival hazard at the summation variable `s` in `stateMargTerm` (`∑ s ∈ Finset.range (k + 1), π s * θ.infRate k s * Real.exp (-θ.exitRate k s * δ)`), proved positive for `Real.log` in `stateMargTerm_pos`.

## Source & Attribution

- **Title**: *Multi-type branching inference on contact trees with application to COVID-19*
- **Author(s)**: Augustine Okolie, Johannes Müller, Eno Akarawakc, Isaac Ajiboye
- **Copyright**: Copyright © 2026 Augustine Okolie, Johannes Müller, Eno Akarawakc, Isaac Ajiboye (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.19405 (`arXiv:2606.19405v1`); arXiv q-bio.QM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

*(Note: The compiled LaTeX manuscript spells the third author's surname `Akarawak`; the arXiv metadata spelling `Akarawakc` is retained above verbatim from the source metadata.)*

## Scope

- **Finite-support degree distributions (`DegreeDist`)**: In `Manuscript.tex`, the random contact degree $K \sim w_k$ is written as a general sum over $k \ge 0$ in Sections 2–3 and truncated to finite support $\{1, \dots, K_{\max}\}$ in Sections 4.2.1 and 5.3. In this formalization, `DegreeDist` (`Model.lean`) models finite-support distributions supported on $\{0, \dots, \mathrm{maxDeg}\}$ (matching the finite matrix generator $A$ in Section 2.3 and the truncated priors of Sections 4.2.1 and 5.3, while scoping the general sums of Sections 2–3 to finite-support degree distributions).
- **Supplementary Information proofs completed**: In `Manuscript.tex`, the proofs of `prop:stationary-random`, `prop:spectral-gap-random`, and `cor:Spi-random` are deferred to external Supplementary Information. All three propositions—including the exact spectral gap $\delta = r - \max_{\ell \ge 1} \Re\lambda_\ell = (\mathbb{E}[K] - 1)\beta$ (`spectralGap`), exponential convergence $\|\mathbf{p}(t) - \boldsymbol{\pi}\| \le C e^{-\delta t}$ at that exact rate $\delta$, and equilibrium susceptible-depletion limits—are formally proved in full here under standard Lean axioms.
- **Source discrepancies repaired**: Six minor local/display discrepancies in `Manuscript.tex` (`eq:D_fixed` shifted Volterra proof integral, `eq:Dij_reparam` sign, `eq:L5-final`/`eq:lik3-final` three-tip factorization, `eq:likelihood-conditioned` root-index scoping and extraneous $D$ factors, `eq:scaling` Jacobian exponent $\gamma^n$ vs $\gamma^{2n-1}$, and `eq:state_marg` fixed $i$ vs summation index $s$) are shown not to hold as stated via explicit counterexamples and amended in the formalization; see [Formalization Notes](#formalization-notes).
- **Empirical and computational sections**: Sections 4.1.2, 4.2.2, 5.1, 5.2, 5.4, and Section 6 present Monte-Carlo outbreak simulations, numerical ODE-grid MLE fits, MCMC diagnostics, Karnataka COVID-19 IDSP cohort summaries, and discussion rather than formal mathematical theorems. The exact mathematical definitions underlying those analyses—resolved-tree five-term log-likelihood (`resolvedTreeLogLik`, parameterized explicitly by tip/clade/branch lists), AIC, LogNormal and truncated Negative Binomial priors, latent-time feasibility indicators, and unnormalized joint posteriors (`simJointPosteriorUnnorm`, `covidJointPosteriorUnnorm`, parameterized explicitly by degree-conditional weights `πCond`)—are formalized and verified in `PriorModels.lean` and `ScalingAndBayes.lean` (alongside the formal reproduction hierarchy $\bar{R}_0 < R_0$ in `EquilibriumDepletion.lean`).

## Upstream Foundations Reused

- `TauCeti.Analysis.ODE.GlobalSolution` (`ODE.globalSolution`) and `PaperLib.Analysis.ODE.HilbertAsymptotics` (`ODE.existsUnique_isGlobalODESolutionIciOn`) for global existence and uniqueness of the fixed- and random-degree backward ODE systems.
- `PaperLib.LinearAlgebra.Matrix.MetzlerPerron` for irreducible Metzler Perron–Frobenius eigenvectors, spectral gap, and semigroup exponential decay in `GeneratorSpectrum.lean`, `EquilibriumVector.lean`, and `SpectralGap.lean`.
- `TauCeti.Probability.Distributions.LogNormal.Basic` (`logNormalPDFReal`) and `TauCeti.Probability.Distributions.NegativeBinomial.Basic` (`negativeBinomialWeightReal`) for the Bayesian prior densities and truncated Negative Binomial contact-degree distribution.
- `PaperLib.Combinatorics.PhylogeneticTree.Shape` (`BinaryTreeShape`, `SameNonplanarTree`) for canonical rooted binary nonplanar tree topology equivalence.

## Module Architecture

| Module | Paper Sections | Key Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2606_19405` (`Papers/arxiv_2606_19405.lean`) | All | Root umbrella re-exporting all 14 modules |
| `Model.lean` | §2, §2.4 | `BranchingParams`, `DegreeDist`, `ContactType`, `basicR0`, `typeR0`, `eqResidualR0Cond`, `eqResidualR0` |
| `FixedUnobsODE.lean` | §2.1.1, §2.2 | `IsFixedUnobsSol`, `fixedUnobs`, `fixedUnobsVolterraStep`, `fixedUnobs_mono_idx`, `[0, 1]` bounds |
| `FixedObsDensityODE.lean` | §2.1.2, §2.2 | `typeIndicator`, `IsFixedObsDensitySol`, `fixedObsDensity`, `fixedObsVolterraStep`, `proof_shifted_volterra_counterexample` |
| `RandomUnobsODE.lean` | §2.2 (`prop:E-random`) | `avgNewbornUnobs`, `condAvgUnobs`, `IsRandomUnobsSol`, `randomUnobs`, `randomUnobs_deterministic` |
| `PriorModels.lean` | §2.5, §4.2.1, §5.3 | `BranchingParams.ofPerDegree`, `ofUncondR0`, `scaleRates`, `unitRate`, `stateMargTerm`, `literal_eq_state_marg_fixed_i_false`, `r0PriorSimPDF`, `r0PriorCovidPDF`, `meanDegPriorCovidPDF`, `negBinDegreeDist` |
| `RandomObsDensityODE.lean` | §2.2 (`prop:random-D`), §2.5, §3.1.1 | `avgNewbornObsDensity`, `IsRandomBranchSol`, `randomBranchSol`, `IsRandomObsDensitySol`, `randomObsDensity`, `randomObsDensity_scaleRates`, `randomObsDensity_hasDerivWithinAt_reparam`, `literal_eq_Dij_reparam_false` |
| `Stationary.lean` | §2.3 (`prop:stationary-random`) | `IsExpectedCountODE`, `prodFactor`, `stationaryWeight`, `condStationary`, `eigenCharFun`, `stationaryWeight_solves_ode`, `existsUnique_pos_eigenCharFun` |
| `EquilibriumDepletion.lean` | §2.3 (`cor:Spi-random`), §2.4, §5.4 | `meanEqSusceptible_eq_meanDeg_sub_one`, `eqSusceptibleCond_deterministic`, `tendsto_eqSusceptibleCond_deterministic`, `eqResidualR0_condStationary`, `eqResidualR0_condStationary_lt_basicR0` |
| `GeneratorSpectrum.lean` | §2.3 (`prop:spectral-gap-random`) | `SupportedType`, `ActiveType`, `SatType`, `generatorMatrix`, `activeGeneratorMatrix`, `activeGeneratorMatrix_isIrreducibleMetzler`, `dominantGrowthRate`, `spectralGap`, `generatorMatrix_re_le_sub_spectralGap`, `exists_nondom_eigenvalue_re_eq_sub_spectralGap` |
| `EquilibriumVector.lean` | §2.3 (`prop:spectral-gap-random`) | `stationaryDist`, `normFreq`, `isExpectedCountODE_stationaryDist`, `eigenCharFun_dominantGrowthRate_eq_one`, `active_semigroup_exp_bound` |
| `SpectralGap.lean` | §2.3 (`prop:spectral-gap-random`) | `exists_normFreq_exp_bound`, `tendsto_normFreq_atTop`, `prop_spectral_gap_random` |
| `Likelihood.lean` | §3.1–3.2 (`thm:likelihood`, `rem:topology`) | `ContactTree`, `SameNonplanarTopology`, `subtreeObsDensity`, `treeLikelihood`, `condTreeLikelihood`, `bayesCondTreeLikelihood`, `condTreeLikelihood_sameNonplanarTopology`, `integral_condTreeLikelihood_single_tip_zero_deg` |
| `LikelihoodErrata.lean` | §3.1–3.2 (formalization notes witnesses) | `literalLik3Final`, `literal_eq_lik3_final_vanishes_at_zero`, `literal_eq_lik3_final_strict_pos_false`, `literalThmLikelihoodN2`, `literal_eq_likelihood_conditioned_false` |
| `ScalingAndBayes.lean` | §2.5 (`eq:scaling`), §4.1.1, §4.2.1, §5.3 | `ContactTree.scaleTimes`, `treeLikelihood_scaleRates`, `condTreeLikelihood_scaleRates`, `literal_eq_scaling_gamma_pow_tips_false`, `resolvedTreeLogLik`, `resolvedTreeLikelihood`, `exp_resolvedTreeLogLik`, `aic`, `uniformDegreePrior`, `feasibilityIndicator`, `simJointPosteriorUnnorm`, `covidJointPosteriorUnnorm` |

## Source-to-Lean Correspondence

| Paper Reference (`Manuscript.tex`) | Formalized Statement(s) | Status |
|:--- |:--- |:--- |
| §2 (`sec:model`), rates & types | `BranchingParams`, `DegreeDist`, `ContactType` (`Model.lean`) | Formalized (finite-support `DegreeDist`) |
| §2.1.1, Prop. (`eq:E_fixed`) | `IsFixedUnobsSol`, `exists_isFixedUnobsSol`, `eq_of_isFixedUnobsSol`, `fixedUnobs`, `fixedUnobs_eq_volterraStep`, `fixedUnobs_mono_idx` (`FixedUnobsODE.lean`) | Formalized |
| §2.1.2, Prop. (`eq:D_fixed`) | `IsFixedObsDensitySol`, `exists_isFixedObsDensitySol`, `eq_of_isFixedObsDensitySol`, `fixedObsDensity`, `fixedObsDensity_eq_volterraStep` (`FixedObsDensityODE.lean`) | Repaired Volterra limits (`## Formalization Notes` §1) |
| §2.2, `prop:E-random` (`eq:E_random`) | `avgNewbornUnobs`, `condAvgUnobs`, `IsRandomUnobsSol`, `exists_isRandomUnobsSol`, `randomUnobs`, `randomUnobs_deterministic` (`RandomUnobsODE.lean`) | Formalized (finite-support `DegreeDist`) |
| §2.2, `prop:random-D` (`eq:D_random`) | `avgNewbornObsDensity`, `IsRandomObsDensitySol`, `exists_isRandomObsDensitySol`, `randomObsDensity`, `randomObsDensity_deterministic` (`RandomObsDensityODE.lean`) | Formalized (finite-support `DegreeDist`) |
| §2.3, `prop:stationary-random` (`eq:stationary_distribution_ode_random`, `eq:rnd-eigen-main`) | `IsExpectedCountODE`, `stationaryWeight`, `condStationary`, `eigenCharFun`, `stationaryWeight_solves_ode`, `ode_exp_ansatz_implies_eigenCharFun`, `existsUnique_pos_eigenCharFun` (`Stationary.lean`), `isExpectedCountODE_stationaryDist` (`EquilibriumVector.lean`) | Proved in full (finite-support `DegreeDist`) |
| §2.3, `prop:spectral-gap-random` | `spectralGap`, `generatorMatrix_re_le_sub_spectralGap`, `exists_nondom_eigenvalue_re_eq_sub_spectralGap` (`GeneratorSpectrum.lean`), `exists_normFreq_exp_bound`, `tendsto_normFreq_atTop`, `prop_spectral_gap_random` (`SpectralGap.lean`) | Proved in full at exact spectral gap $\delta$ |
| §2.3, `cor:Spi-random` | `eqSusceptibleCond_condStationary`, `meanEqSusceptible_eq_meanDeg_sub_one`, `eqSusceptibleCond_deterministic`, `tendsto_eqSusceptibleCond_deterministic` (`EquilibriumDepletion.lean`) | Proved in full (finite-support `DegreeDist`) |
| §2.4, `eq:basic_r0_random`–`eq:Rbar0-random` & §5.4 | `DegreeDist.basicR0`, `BranchingParams.typeR0`, `DegreeDist.eqResidualR0Cond`, `DegreeDist.eqResidualR0`, `eqResidualR0_condStationary`, `eqResidualR0_condStationary_lt_basicR0` (`Model.lean`, `EquilibriumDepletion.lean`) | Formalized |
| §2.5, `sec:reparam` (`eq:reparam_inv`, `eq:R0_random`, `eq:E_reparam`, `eq:Dij_reparam`, `eq:scaling`) | `BranchingParams.ofPerDegree`, `ofUncondR0`, `scaleRates`, `unitRate` (`PriorModels.lean`), `randomUnobs_hasDerivWithinAt_reparam`, `randomObsDensity_hasDerivWithinAt_reparam`, `literal_eq_Dij_reparam_false` (`RandomObsDensityODE.lean`), `ContactTree.scaleTimes`, `treeLikelihood_scaleRates`, `condTreeLikelihood_scaleRates`, `literal_eq_scaling_gamma_pow_tips_false` (`ScalingAndBayes.lean`) | Amended sign & Jacobian (`## Formalization Notes` §§2, 5) |
| §3.1, `eq:branching-contribution` & 3-tip example (`eq:lik3-final`) | `ContactTree`, `subtreeObsDensity`, `treeLikelihood` (`Likelihood.lean`), `literal_eq_lik3_final_vanishes_at_zero`, `literal_eq_lik3_final_strict_pos_false` (`LikelihoodErrata.lean`) | Repaired recursive pruning (`## Formalization Notes` §3) |
| §3.2, `thm:likelihood` (`eq:likelihood-conditioned`) & `rem:topology` | `condTreeLikelihood`, `bayesCondTreeLikelihood`, `condTreeLikelihood_sameNonplanarTopology`, `integral_condTreeLikelihood_single_tip_zero_deg` (`Likelihood.lean`), `literal_eq_likelihood_conditioned_false` (`LikelihoodErrata.lean`) | Repaired $i_0$ scoping & recursive pruning (`## Formalization Notes` §4) |
| §4.1.1, `subsubsec:estimation_setup` | `tipDensityLogTerm`, `unobsExtinctionLogTerm`, `interBranchSurvivalLogTerm`, `branchRateLogTerm`, `rootCondLogTerm`, `resolvedTreeLogLik`, `resolvedTreeLikelihood`, `exp_resolvedTreeLogLik`, `resolvedTreeLogLik_eq_log`, `aic` (`ScalingAndBayes.lean`) | Formalized |
| §4.2.1 & §5.3, `eq:state_marg`, `eq:full_posterior`, `subsec:assumptions` | `stateMargTerm`, `literal_eq_state_marg_fixed_i_false`, `r0PriorSimPDF`, `r0PriorCovidPDF`, `meanDegPriorCovidPDF`, `negBinDegreeDist` (`PriorModels.lean`), `uniformDegreePrior`, `feasibilityIndicator`, `simJointPosteriorUnnorm`, `covidJointPosteriorUnnorm` (`ScalingAndBayes.lean`) | Repaired index $s$ (`## Formalization Notes` §6) |
