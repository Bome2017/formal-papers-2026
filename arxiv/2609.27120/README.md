# Dual Boundary Condition Inference (`arXiv:2609.27120v1`)

Lean 4 (`v4.36.0`, `module` system) formalization of Luis Razo and Eliahu Cohen, *Dual
Boundary Condition Inference: A Two-Boundary Product Rule and Its Implications* (`arXiv:2609.27120v1`,
<https://arxiv.org/abs/2609.27120>), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), zero `sorry`s, and zero custom or external axioms.

## Source & Attribution

- **Title**: *Dual Boundary Condition Inference: A Two-Boundary Product Rule and Its Implications*
- **Authors**: Luis Razo and Eliahu Cohen
- **Copyright**: Copyright © 2026 Luis Razo and Eliahu Cohen (retained under Creative Commons
  Attribution 4.0 International; no explicit copyright notice was supplied in
  `main.tex`).
- **Source**: [`https://arxiv.org/abs/2609.27120`](https://arxiv.org/abs/2609.27120)
  (`arXiv:2609.27120v1`, categories `quant-ph`, `math.ST`, `stat.TH`, submitted 2026-09-22,
  updated 2026-09-24; compiled LaTeX source in `main.tex`, matching
  `latest_version = v1`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  canonical URL [`https://creativecommons.org/licenses/by/4.0/`](https://creativecommons.org/licenses/by/4.0/)
  and legalcode [`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: The original paper and this adaptation are provided "as is"
  without warranties of any kind (see Section 5 of CC BY 4.0 at
  [`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2609_27120.lean`
  and `Papers/arxiv_2609_27120/*.lean`) and its accompanying documentation (`README.md`,
  `## Formalization Notes`) are an AI-generated formalization adapted from the source preprint by translating and
  formalizing its mathematical definitions, theorem statements, and proofs in Lean 4.
- **Non-Endorsement Notice**: No endorsement by, or affiliation with, the original authors or
  copyright holders is implied.

## Scope & Verification

- **Formalization basis**: Lean 4 (`v4.36.0`, `module` system) using only the standard Lean
  axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.
- **Umbrella module**: `Papers/arxiv_2609_27120.lean` (`Papers.arxiv_2609_27120`).
- **Scope notes**:
  - Formalizes every mathematical definition, theorem, proposition, lemma, formal remark, and
    Appendix A proof across Sections 2–9 of `main.tex`
    (`arXiv:2609.27120v1`).
  - Expository prose in Section 1 (Introduction), Section 10 (Conclusion), and philosophical or
    literature-survey remarks (such as weak measurement and TSVF interpretive framing, Feynman's
    formulation equivalence, and Bertschinger et al. unique-information comparison) is commentary
    rather than formal theorem statements.
  - Routine domain hypotheses left tacit in the preprint — such as strict positivity of boundary
    weights where logarithms, Kullback–Leibler divergences, or exponential-family parameterizations
    are used, nonzero normalizing sums ($Z > 0$), and finite nonempty outcome spaces — are made
    explicit in the Lean theorem signatures.

## Mathematical Overview

1. **The DBCI operator and single-boundary limits (`Operator.lean`)**:
   - Defines weight normalization $\mathcal{C}[w]$ (`normalizeWeight`), uniform weights
     `uniformWeight` (bridged to `PMF.uniformFintype`), the DBCI operator
     $p_{\mathrm{DBCI}}(x) = p_{\mathrm{fwd}}(x)\,p_{\mathrm{bwd}}(x) / Z$ (`dbciOperator`),
     the equal-exponent exponential family $W^*_\lambda[f,b]$ (`expFamilyWeight`), and Bayesian
     updating $U_L p$ (`bayesianUpdate`).
   - Proves support-overlap well-definedness ($Z > 0 \iff \mathrm{supp}(p_{\mathrm{fwd}}) \cap
     \mathrm{supp}(p_{\mathrm{bwd}}) \neq \emptyset$), positive-scalar rescaling invariance,
     neutral uniform-boundary behavior, prior-correction vs. double-counting in joint models,
     Bayes' rule recovery, and the Boltzmann total-energy identity
     $E(x) = -\log p_{\mathrm{fwd}}(x) - \log p_{\mathrm{bwd}}(x)$.
2. **Quantum rank-one ABL reduction and degenerate counterexamples (`QuantumABL.lean`)**:
   - Defines rank-one basis projectors `rankOneProjector` and `rankOneMeasurement`
     (`QuantumInformation.IsProjectiveMeasurement`), basis Born weights `bornProbBasis` (bridged to
     `QuantumInformation.bornProb` and `bornFinsupp`), pure-state `ablPureProb`, polar-form
     `phaseState`, and general density-operator/positive-effect Lüders `ablLudersProb`.
   - Proves exact phase cancellation and rank-one ABL reduction to `dbciOperator` in both the pure
     and Lüders settings, Section 9 Born limits (`E = cI`, summing over a final basis, and constant
     backward weights) and ABL–Bayes equivalence, coherent rank-2 failure on $\mathbb{C}^3$,
     diagonal non-factorization on the rank-2 two-qubit stabilizer `syndromeMeasurement`, and the
     equal-rank scalar-effect exception.
3. **Maximum-entropy family (`MaxEntFamily.lean`)**:
   - Defines the log-overlap statistic $g(x) = \log p_{\mathrm{fwd}}(x) + \log p_{\mathrm{bwd}}(x)$
     (`logOverlapStat`), Shannon entropy `shannonEntropyDist` (bridged to
     `InformationTheory.pmfShannonEntropyReal`), partition function `expFamilyPartition`, and
     expected moment `expFamilyMoment`.
   - Proves positivity of the variance derivative $m'(\lambda) = \mathrm{Var}_{W^*_\lambda}(g)$,
     strict monotonicity and bijection of $\lambda \mapsto m(\lambda)$ onto
     $\mathrm{int}\,\mathrm{conv}(g(X))$, global KL-duality uniqueness on the full simplex
     (interior regime), convergence to uniform distributions on $L_{\max}$ and $L_{\min}$ as
     $\lambda \to \pm\infty$ (extremal regimes), the degenerate constant-$g$ regime, recovery of
     `dbciOperator` at $\lambda = 1$, and strict odds-ratio amplification.
4. **Symmetric KL selection and ordering invariance (`SymmetricKL.lean`)**:
   - Defines $D_{\mathrm{sym}}(p')$ (`symKLObjective`, bridged to `InformationTheory.klDiv`) and
     the normalized geometric mean `geoMeanDist` ($W^*_{1/2}$).
   - Proves unique global minimization of $D_{\mathrm{sym}}$ at `geoMeanDist`, identical outcome
     orderings and $\arg\max$ sets across all $\lambda > 0$, exact coincidence of `geoMeanDist` and
     `dbciOperator` iff $p_{\mathrm{fwd}}\,p_{\mathrm{bwd}}$ is constant, and a `Fin 2` separation
     witness.
5. **Exponent selection, aggregation, and centred log-ratio geometry (`ExponentSelection.lean`)**:
   - Proves the four equivalences characterizing $\lambda = 1/2$ (unanimity preservation and
     external Bayesianity) versus $\lambda = 1$ (neutral backward boundary and individualwise
     Bayesianity), accidental satisfaction on uniform/constant inputs, failure of external
     Bayesianity for `dbciOperator`, reversal of subset mass order under aggregation between
     $\lambda = 1$ and $\lambda = 1/2$, and centred log-ratio ($\mathrm{clr}$) additivity and
     midpoint identities.
6. **Iterated DBCI and equal-energy fixed points (`Iteration.lean`)**:
   - Defines `iterDBCI`, establishes the closed form $T^k[p_{\mathrm{fwd}}]$ and annealing
     form $p_{\mathrm{fwd}}(x) e^{-(k\beta) E(x)} / Z_k$, characterizes fixed points as
     constancy of $p_{\mathrm{bwd}}$ on $\mathrm{supp}(p)$, and proves convergence of
     $T^k[p_{\mathrm{fwd}}]$ to the equal-energy fixed point `iterLimitDist` supported on
     `minEnergySupport`, preserving forward mass ratios within that manifold.
7. **Two-Boundary Reducibility Criterion (`Reducibility.lean` & `InformationalReading.lean`)**:
   - Defines support proportionality `SupportProportional`, the effective backward boundary quotient
     `EffectiveBoundary p`, `TotalEffectiveBoundary X`, stratified Bayes-space perturbation
     (`mulEffective`, `unitEffective`, `invEffective`), and `IsForwardDetermined`.
   - Proves the five-way Two-Boundary Reducibility Criterion (`reducibility_criterion_tfae`) and
     raw-weight form (`dbci_determined_of_raw_iff`), raw-vs.-effective separation ($b$ vs. $7b$),
     forward-derived/model-fixed/injective cases, summary recomputation vs. grouping, rule-class
     closure and non-linearity counterexample, time-indexed histories, deterministic vs.
     post-selected quantum ABL separation, fiberwise conditional mutual information equivalence
     $I(Y; D \mid P) = I(Y; \bar{B} \mid P)$, countable full-support characterization, and PID
     XOR pure-synergy and null-outlier witnesses.

## Section-to-Module Mapping

| Source location (`main.tex`) | Module | Key Lean declarations |
|:--- |:--- |:--- |
| §2 | `Operator.lean` | `normalizeWeight`, `uniformWeight`, `dbciOperator`, `isProbDist_dbciOperator`, `sum_mul_pos_iff_nonempty_inter_support`, `dbciOperator_smul_left`, `dbciOperator_uniform_right`, `posterior_condIndep_eq_dbciOperator`, `posterior_prior_corrected_eq`, `exists_posterior_double_count_ne` |
| §3 (`\label{sec:abl}`, Lüders rank-one reduction, degenerate & stabilizer syndrome remarks) | `QuantumABL.lean` | `rankOneProjector`, `rankOneMeasurement`, `bornProbBasis`, `ablPureProb`, `phaseState`, `ablPureProb_rankOneMeasurement`, `ablPureProb_phaseState`, `ablLudersProb`, `trace_mul_rankOneProjector_mul_rankOneProjector`, `ablLudersProb_rankOneMeasurement`, `exists_degenerate_coherent_ablPureProb_ne_dbciOperator`, `syndromeMeasurement`, `exists_syndrome_diagonal_ablLudersProb_ne_dbciOperator`, `ablLudersProb_eq_dbciOperator_of_equal_rank_scalar_effect` |
| §4 & App. A | `MaxEntFamily.lean` | `logOverlapStat`, `shannonEntropyDist`, `expFamilyPartition`, `expFamilyMoment`, `hasDerivAt_expFamilyMoment`, `bijOn_expFamilyMoment`, `maxEnt_interior_unique`, `maxEnt_extreme_max`, `maxEnt_extreme_min`, `maxEnt_constant_degenerate`, `maxEnt_one_eq_dbciOperator`, `expFamilyWeight_div_lt_div_of_lt` |
| §5 & App. A | `SymmetricKL.lean` | `symKLObjective`, `symKLObjective_eq_half_klDiv`, `geoMeanDist`, `existsUnique_symKLObjective_minimizer`, `argmaxSet`, `argmaxSet_expFamilyWeight_eq`, `argmaxSet_dbciOperator_eq_geoMeanDist`, `geoMeanDist_eq_dbciOperator_iff`, `exists_geoMeanDist_ne_dbciOperator` |
| §6 | `ExponentSelection.lean` | `unanimity_preservation_iff`, `neutral_boundary_iff`, `external_bayesian_iff`, `individualwise_bayesian_iff`, `unanimity_uniformWeight`, `dbciOperator_fails_external_bayesian`, `aggregation_breaks_invariance`, `clr`, `clr_expFamilyWeight`, `clr_dbciOperator`, `clr_geoMean` |
| §7 & App. A | `Iteration.lean` | `iterDBCI`, `iterDBCI_iterate_eq`, `iterDBCI_iterate_boltzmann`, `iterDBCI_fixed_point_iff`, `iterDBCI_eq_self_of_support_subset_levelSet`, `minSupportEnergy`, `minEnergySupport`, `iterLimitDist`, `tendsto_iterDBCI_iterate`, `iterDBCI_iterLimitDist`, `iterLimitDist_ratio_eq`, `tendsto_iterDBCI_iterate_of_pos` |
| §8 | `Reducibility.lean` | `SupportProportional`, `EffectiveBoundary`, `TotalEffectiveBoundary`, `effectiveBoundary`, `IsForwardDetermined`, `mulEffective`, `invEffective`, `dbci_determined_iff_isForwardDetermined`, `reducibility_criterion_tfae`, `dbci_determined_of_raw_iff`, `exists_isForwardDetermined_raw_not_determined`, `exists_grouped_summary_breaks_reducibility`, `induced_factor_mem_ruleClass`, `exists_linear_rules_not_closed_under_dbci`, `exists_history_const_within_vs_across`, `exists_abl_not_forwardDetermined` |
| §8 (`\label{rem:reducibility-information}`, `\label{rem:separating}` CMI) | `InformationalReading.lean` | `fiberCondMeasure`, `condMutualInfoENN`, `condMutualInfoENN_dbci_eq_effective`, `ae_determined_of_condMutualInfoENN_self_eq_zero`, `isForwardDetermined_iff_forall_condMutualInfoENN_eq_zero`, `exists_non_forwardDetermined_relevance_separation`, `exists_null_outlier_universal_zero_cmi_not_forwardDetermined`, `exists_xor_synergy_marginal_indep_pos_cmi`, `condMutualInfoRVReal_dbci_eq_effective` |
| §9 (`\label{sec:discussion}`, Born, Bayes, free-energy limits) | `Operator.lean`, `QuantumABL.lean` | `dbciOperator_uniform_right`, `dbciOperator_bayes_rule`, `totalEnergy`, `neg_log_dbciOperator_eq`, `dbciOperator_eq_boltzmann`, `ablLudersProb_smul_one`, `sum_luders_basis_eq_bornFinsupp`, `ablLudersProb_eq_bayesianUpdate` |

## Verification

- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system 'Papers.arxiv_2609_27120'`
- `lake exe axioms --module 'Papers.arxiv_2609_27120'`
- See `## Formalization Notes` for formalization notes (`None.`).
