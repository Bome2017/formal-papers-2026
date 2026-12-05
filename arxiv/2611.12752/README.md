# Transport, Entropy, and the Cost of Dependence (`arXiv:2611.12752v1`)

Lean 4 formalization of *Transport, Entropy, and the Cost of Dependence: Maximum Conditional Entropy
under Transport Constraints* (`arXiv:2611.12752v1`).

## Formalization Notes

Two mathematical discrepancies were identified in the compiled LaTeX of
*Transport, Entropy, and the Cost of Dependence: Maximum Conditional Entropy under Transport
Constraints* (`arXiv:2611.12752v1`, Bertolace–Gatsis–Margellos). Both are verified by explicit
counterexamples and proved repairs in the Lean 4 formalization.

### 1. Sign of the $c$-transform term in Remark ($W_2$-MEP) (`sections/mep.tex:126`)

- **Compiled statement**: In `Remark (W_2-MEP)` (`sections/mep.tex:126`, following
  `proposition:WMEP` and `corollary:WMEP1`), the dual objective for $p = 2$ writes
  $$\inf_{\alpha \ge 0,\; \varphi}\; \alpha \zeta^2 + \mathbb{E}_{X}\!\left[\varphi^c(X)\right] + \log\!\left(\int e^{-\varphi(v)}\,\mathrm{d}v\right),$$
  with $\varphi^c(x) = \inf_{v}\{\alpha\|x - v\|_2^2 - \varphi(v)\}$ (cf. `proposition:WMEP` at
  `sections/mep.tex:68,74–75`, which writes
  $\log \int_{\mathcal{X}} e^{-\varphi(v)}\,\mathrm{d}v - \mathbb{E}_{X}[\varphi^{c_\alpha}(x)] + \alpha\zeta^p$
  with $\varphi^{c_\alpha}(x) = \inf_v\{\alpha\|x-v\|_p^p - \varphi(v)\}$).
- **Counterexample (`Papers.arxiv_2611_12752.erratum_w2_mep_sign_counterexample`,
  `Papers/arxiv-2611.12752/WMEP.lean`)**: On $\mathbb{R}$ (`Fin 1 → ℝ`) with $P_X = \delta_0$,
  $\zeta = 1$, $\alpha = 1$, and $\varphi_K(v) = v^2 + K$:
  - $P_X \in \mathcal{P}_2(\mathbb{R})$ and $(1, \varphi_K)$ is dual-admissible;
  - the standard normal product kernel $\kappa_G(x) = \mathcal{N}(0, 1)$ is $W_2$-feasible with
    entropy $\frac{1}{2}\log(2\pi e) \le W_1$;
  - the printed expression evaluates to $-2K + \frac{1}{2}\log\pi + 1 \to -\infty$ as $K \to \infty$,
    and at $K = 2$ is strictly smaller than the primal lower bound $\frac{1}{2}\log(2\pi e)$,
    violating weak duality.
- **Repair (`wmepDualObj`, `wmep2_dual_repaired`, and `wmep2_optimal_repaired` in `WMEP.lean`)**:
  Keeping `cAlphaTransform 2 α φ x = inf_v { α‖x - v‖₂² - φ(v) }`, the sign matching
  $\int e^{-\varphi}$ subtracts $\mathbb{E}_{X}[\varphi^{c_\alpha}(X)]$ (equivalently
  $+\mathbb{E}_X[\inf_v\{\alpha\|x-v\|_2^2 + \varphi(v)\}]$), giving dual value
  $\frac{1}{2}\log\pi + 1 \ge \frac{1}{2}\log(2\pi e)$ for all $K$ and preserving weak duality,
  strong duality, and the optimal marginal/independence characterization.

### 2. Weighting of the reference mixture in the Jensen–Shannon divergence remark (`sections/discrete.tex:188`)

- **Compiled statement**: In the remark following `proposition:gap_decomposition`
  (`sections/discrete.tex:184–194`), the entropy-gap decomposition writes the equal-weight
  Jensen–Shannon divergence as
  $$\mathrm{JS}(P_1,\dots,P_n) = \sum_{i=1}^n a_i\,\mathrm{KL}\!\left(P_i \,\middle\|\, a_i \sum_{j=1}^n P_j\right),$$
  putting $a_i \sum_{j=1}^n P_j$ (which has total mass $n a_i$, not $1$) as the second argument of
  the $i$-th $\mathrm{KL}$ term instead of the convex mixture $\bar{P} = \sum_{j=1}^n a_j P_j$.
- **Counterexample (`Papers.arxiv_2611_12752.erratum_jensen_shannon`,
  `Papers/arxiv-2611.12752/Discrete.lean`)**: For non-uniform weights $a = (1/4, 3/4)$ and
  identical distributions $P_0 = P_1 = \mathcal{N}(0, 1)$ on $\mathbb{R}$ (`Fin 1 → ℝ`), the true
  weighted Jensen–Shannon divergence `weightedJS a P` equals $0$, whereas `printedJS a P` is
  strictly nonzero (`printedJS a P ≠ 0`), because $(1/4)(P_0 + P_1) = \frac{1}{2}\mathcal{N}(0,1)$
  is not a probability measure.
- **Repair (`weightedJS` and `gap_decomposition` in `Discrete.lean`)**: Replacing $a_i \sum_j P_j$
  with the convex mixture $\sum_{j=1}^n a_j P_j$ restores the exact identity
  $I(X; V^A) = \mathrm{JS}_a(P_1,\dots,P_n) = h(\bar{P}_A) - \sum_i a_i h(P_i)$ for arbitrary
  positive weights $\sum_i a_i = 1$.

## Source & Attribution

- **Title**: *Transport, Entropy, and the Cost of Dependence: Maximum Conditional Entropy under Transport Constraints*
- **Author(s)**: Andre Bertolace, Konstantinos Gatsis, Kostas Margellos
- **Copyright**: Copyright © 2026 Andre Bertolace, Konstantinos Gatsis, Kostas Margellos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2611.12752 (`arXiv:2611.12752v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| File | Paper Section(s) | Main Contents |
|---|---|---|
| [`Papers/arxiv-2611.12752.lean`](Papers/arxiv_2611_12752/) | — | Public root export module |
| [`Defs.lean`](Papers/arxiv_2611_12752/Defs.lean) | `sections/problem_formulation.tex`, `sections/mep.tex` | `HasLpMoment`, `HasKernelLpMoment`, `condDiffEnt`, `AvgFeasible`, `WassFeasible`, `WassMarginalFeasible`, `amapValue`, `wmepValue`, `jointMutualInfo` |
| [`AMEPRadial.lean`](Papers/arxiv_2611_12752/AMEPRadial.lean) | `appendices/proof_amep.tex`, `sections/mep.tex` | `equivalent_formulation`, `donsker_varadhan_log_mgf_eq_sup`, `volLpBall`, `volLpBall_eq`, `integral_exp_neg_mul_lpVecNormPow`, `amep_linfty_optimal` |
| [`AMEP.lean`](Papers/arxiv_2611_12752/AMEP.lean) | `sections/mep.tex`, `appendices/proof_amep.tex` | `amepDualObj`, `amep_dual_weak_duality`, `amep_dual_strong_duality`, `amep_radonNikodym_kkt`, `amep_optimal_value`, `amep_optimal_kernel`, `amep_l2_optimal`, `amep_l1_optimal` |
| [`WMEPDuality.lean`](Papers/arxiv_2611_12752/WMEPDuality.lean) | `sections/mep.tex`, `appendices/proof_wmep.tex` | `wmepDualObj`, `WMEPAdmissible`, `isCompact_wassFeasibleProba`, `exists_wmep_primal_optimal`, `wmep_dual_strong_duality_le`, `wmep1_dual_strong_duality_approx` |
| [`WMEP.lean`](Papers/arxiv_2611_12752/WMEP.lean) | `sections/mep.tex`, `appendices/proof_wmep.tex` | `iSup_integral_eq_iSup_pointwise`, `wmep_dual_strong_duality`, `wmep_primal_optimal_indep`, `wmep_optimal_marginal_and_indep`, `wmep1_dual_strong_duality`, `wmep1_optimal_marginal_and_indep`, `wmep2_dual_repaired`, `wmep2_optimal_repaired`, `erratum_w2_mep_sign_counterexample` |
| [`GapAnalysis.lean`](Papers/arxiv_2611_12752/GapAnalysis.lean) | `sections/gap_analysis.tex` | `marginal_equivalence`, `common_representation`, `information_gap`, `euclidean_gap_bounds`, `gapUpperBound_antitone_and_tendsto`, `entropyGap_tendsto_zero` |
| [`Discrete.lean`](Papers/arxiv_2611_12752/Discrete.lean) | `sections/discrete.tex` | `semi_discrete_representation`, `fully_discrete_representation`, `fully_discrete_sup_representation`, `gap_decomposition`, `weightedJS`, `erratum_jensen_shannon` |
| [`Example.lean`](Papers/arxiv_2611_12752/Example.lean) | `sections/example.tex` | `twoPoint_amep_optimal`, `wmep_twoPoint_symm_reduction`, `twoPointPartitionZ_eq_erf`, `exists_active_multiplier`, `twoPoint_wmep_optimal`, `twoPoint_strict_gap` |

## Verification & Scope

- Every definition, lemma, proposition, theorem, corollary, and proof from the compiled TeX of
  `arXiv:2611.12752v1` (sections 2–6 and appendices A–B) is formalized with `0` `sorry`s under
  standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), including W-MEP primal
  attainment, general `p ≥ 1` and Lipschitz `W₁`-MEP strong duality, unconditional Euclidean gap
  bounds, and non-vacuity witnesses for all optimal-pair characterizations.
- Canonical carriers from `Mathlib`, `TauCeti`, and `PaperLib` (`MeasureTheory.Measure`,
  `ProbabilityTheory.Kernel`, `InformationTheory.klDiv`, `InformationTheory.relDiffEntropy`,
  `InformationTheory.mutualInfo`, `TauCeti.boltzmannEntropy`, `TauCeti.wassersteinEDist`,
  `TauCeti.Probability.multivariateGaussian`, `TauCeti.Probability.laplaceMeasure`, and
  `TauCeti.Real.erf`) are used throughout.
- Two minor printed formulas in remarks (`Remark (W₂-MEP)` sign of `φᶜ`, and the non-normalized
  second argument in the Jensen–Shannon remark) are refuted by formal counterexamples and repaired;
  see `## Formalization Notes`.
