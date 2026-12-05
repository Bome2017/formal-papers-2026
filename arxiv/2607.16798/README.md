# Benchmarking Optimization Algorithms with Quality Profiles and Test Set Profiles

Lean 4 (`v4.36.0`) formalization under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) of:

> **Giovanni Fasano, Christian Piermarini, and Massimo Roma**, *Benchmarking Optimization
> Algorithms with Quality Profiles and Test Set Profiles*, `arXiv:2607.16798` (`math.OC`),
> July 2026.

## Formalization Notes

1. **Lemma 2.4 (`\label{lem3}`, `QualityProfile-paperFAPIRO_MPC_R1_ArXiv.tex`, Section 2, lines 408–416)**
   - **Note**: Lemma 2.4 assumes only $f^{(p)}(x_0^{(p)}) \neq f_L^{(p)}$ for every $p \in \mathcal{P}$, and states that for
     $$\tau_M = \max_{s \in \mathcal{S},\, p \in \mathcal{P}} \left\{ \frac{f_s^{(p)}(x^\ast) - f_L^{(p)}}{f^{(p)}(x_0^{(p)}) - f_L^{(p)}} \right\},$$
     one has $Q_s(\tau) = 1$ for all $\tau \ge \tau_M$ and $s \in \mathcal{S}$. While $f^{(p)}(x_0^{(p)}) \neq f_L^{(p)}$ implies $f^{(p)}(x_0^{(p)}) > f_L^{(p)}$ when $f_L^{(p)} = \min_{s \in \mathcal{S}} f_s^{(p)}(x^\ast)$ and every solver satisfies $f_s^{(p)}(x^\ast) \le f^{(p)}(x_0^{(p)})$, Section 2 (page 4, items 2 and 3, cited together with Lemma 2.4 on line 482) also permits external or average reference values $f_L^{(p)}$ that can exceed $f^{(p)}(x_0^{(p)})$. Whenever $f^{(p)}(x_0^{(p)}) < f_L^{(p)}$, dividing $f_s^{(p)}(x^\ast) - f_L^{(p)} \le \tau (f^{(p)}(x_0^{(p)}) - f_L^{(p)})$ by the negative denominator $f^{(p)}(x_0^{(p)}) - f_L^{(p)}$ reverses the inequality, so $\tau \ge \tau_M$ does not imply $Q_s(\tau) = 1$. In addition, $Q_s(\tau) = 1$ requires solver $s$ to solve every problem in $\mathcal{P}$ (otherwise $Q_s(\tau)$ equals the solver's success rate $|\mathcal{P}_s|/|\mathcal{P}|$).
   - **Lean counterexample**: In `Papers/arxiv_2607_16798/QualityProfiles.lean`, `Papers.arxiv_2607_16798.counterexample_lem3_negative_gap` constructs a single-solver, single-problem instance with $f^{(0)}(x_0^{(0)}) = 0$, $f_0^{(0)}(x^\ast) = 0$, and external reference value $f_L^{(0)} = 1$ (so $f^{(0)}(x_0^{(0)}) \neq f_L^{(0)}$ and $f_0^{(0)}(x^\ast) \le f^{(0)}(x_0^{(0)})$ hold), yielding $\tau_M = 1$ and $\tau = 2 \ge \tau_M$ with $Q_0(2) = 0 \ne 1$.
   - **Formalized statement**: `Papers.arxiv_2607_16798.weakQualityProfile_eq_one_of_ge_thresholdRatio` assumes $f_L^{(p)} < f^{(p)}(x_0^{(p)})$ for all $p \in \mathcal{P}$ and that $s$ solves every problem in $\mathcal{P}$, proving $Q_s(\tau) = 1$ for all $\tau \ge \tau_M$.

2. **Monotone Descent Inequality Direction in Section 3 (`QualityProfile-paperFAPIRO_MPC_R1_ArXiv.tex`, Section 3, line 916)**
   - **Formalization note**: In Section 3, equation (3.2) (`\label{equ:armijo-type}`, line 905) imposes the Armijo-type sufficient decrease condition $f(x_{k+1}) = f(x_k - \alpha_k \nabla_s f(x_k)) \le f(x_k) - \eta \alpha_k \|\nabla_s f(x_k)\|^2$ with $0 < \eta < 1$ and $\alpha_k > 0$, which yields nonincreasing objective values $f(x_0) \ge f(x_1) \ge \cdots$ (and strict decrease $f(x_{k+1}) < f(x_k)$ whenever $\nabla_s f(x_k) \neq 0$). On line 916, the inequality signs are printed in the opposite direction ($f(x_0) < f(x_1) < \cdots$). `Papers.arxiv_2607_16798.ArmijoSimplexDecrease.obj_le` and `Papers.arxiv_2607_16798.ArmijoSimplexDecrease.obj_lt` in `Papers/arxiv_2607_16798/DerivativeFree.lean` formalize the descending inequalities $f(x_{k+1}) \le f(x_k)$ and $f(x_{k+1}) < f(x_k)$.

## Source & Attribution

- **Title**: *Benchmarking Optimization Algorithms with Quality Profiles and Test Set Profiles*
- **Author(s)**: G. Fasano, C. Piermarini, M. Roma
- **Copyright**: Copyright © 2026 G. Fasano, C. Piermarini, M. Roma (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.16798 (`arXiv:2607.16798`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Boundary Disclosures

Every mathematical definition, lemma, proposition, and observation across Sections 1–5 of the
compiled source `QualityProfile-paperFAPIRO_MPC_R1_ArXiv.tex`
(`arXiv:2607.16798`) is formalized inside `namespace Papers.arxiv_2607_16798` on canonical shared
carriers (`PaperLib.Optimization.FirstOrder.QualityProfile`,
`PaperLib.Statistics.Resampling.Bootstrap`,
`PaperLib.Probability.Concentration.MartingaleBernstein`, and `Mathlib`) under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Lemma 2.4 (`\label{lem3}`, lines 408–416)**: In `arXiv:2607.16798`, Lemma 2.4 assumes only
   $f^{(p)}(x_0^{(p)}) \neq f_L^{(p)}$ rather than the strict sign condition
   $f^{(p)}(x_0^{(p)}) > f_L^{(p)}$ (and solver completeness on $\mathcal{P}$). When $f_L^{(p)}$
   is an external reference value exceeding $f^{(p)}(x_0^{(p)})$, dividing by the negative
   denominator $f^{(p)}(x_0^{(p)}) - f_L^{(p)}$ reverses the defining inequality. Both the
   amended theorem (`weakQualityProfile_eq_one_of_ge_thresholdRatio`) and a compiling
   counterexample (`counterexample_lem3_negative_gap`) are formalized; see `## Formalization Notes`.
2. **Numerical experiments and figures**: The empirical CUTEst solver runs, MATLAB plotting
   scripts, and simulated bootstrap plots in Sections 2.2, 3.1, and 4 (Figures 1–16 and Tables
   1–2) are computational benchmarks rather than mathematical theorems; their underlying
   analytical properties (monotone budget scaling, sample-size variance scaling $1/|\mathcal{P}|$,
   and finite benchmark evaluations) are proved in full.

## Module Overview & Source Correspondence

| Source section & label | Module (`Papers/arxiv_2607_16798/...`) | Main declarations |
|:--- |:--- |:--- |
| Section 2 (`\label{eq:def_Qs}`, lines 321–370) | `QualityProfiles.lean` | `weakQualityProfile`, `strongQualityProfile`, `minSolverObj_ref_properties`, `scaledMinSolverObj_ref_lt_best`, `meanSolverObj_between_min_and_max`, `weakQualityProfile_bounds`, `weakQualityProfile_zero_characterization`, `weakQualityProfile_one_eq_one_of_all_solved`, `weakQualityProfile_one_lt_one_of_failure` |
| Section 2 (`\label{lem1}`, lines 374–416) | `QualityProfiles.lean` | `weakQualityProfile_affine_invariant`, `strongQualityProfile_affine_invariant`, `weakQualityProfile_monotoneOn_unit`, `strongQualityProfile_monotoneOn_unit`, `thresholdRatio`, `weakQualityProfile_eq_one_of_ge_thresholdRatio`, `counterexample_lem3_negative_gap` |
| Section 2 (`\label{observ:5}`, lines 417–467) | `QualityProfiles.lean` | `scaledQualityProfilePaper`, `scaledQualityProfile_r1_compression_expansion`, `scaledQualityProfile_r2_compression_expansion`, `midpoint_abscissa_scaling_r1_five`, `midpoint_ordinate_scaling_r2_six`, `scaledQualityProfile_subinterval_ranking_invariant`, `scaledQualityProfile_unit_ranking_invariant`, `scaledQualityProfile_finset_unit_ranking_invariant` |
| Section 2.1 (`\label{sec:rel_abs_quality}`, lines 471–543) | `QualityProfiles.lean` | `relative_absolute_log10_accuracy_bound`, `log10_accuracy_digits_bound`, `weakQualityProfile_solver_set_independent`, `weakQualityProfile_depends_on_reference_solvers`, `qualityProfile_dataProfile_precision_match` |
| Section 2 (`\label{observ:6}`, lines 829–860) | `QualityProfiles.lean` | `areaUnderQualityProfile`, `areaUnderQualityProfile_bounds`, `areaUnderQualityProfile_mono`, `areaUnderQualityProfile_one_one_closed_form`, `reparamQualityProfilePaper`, `reparamQualityProfile_unit_bijection_properties`, `pairwiseSeparationIntegral`, `pairwiseSeparationIntegral_nonneg`, `pairwiseSeparationIntegral_sum_symm`, `pairwiseSeparationIntegral_eq_zero_of_eq` |
| Section 3 (`\label{sec:quality_profiles_derivative--free}`, lines 863–920, 1128–1131) | `DerivativeFree.lean` | `simplexEdgeMatrix`, `simplexRadius`, `simplexGradient`, `simplexGradient_linear`, `norm_gradient_sub_simplexGradient_le`, `norm_gradient_sub_simplexGradient_le_linear`, `ArmijoSimplexDecrease`, `ArmijoSimplexDecrease.obj_le`, `ArmijoSimplexDecrease.obj_lt`, `armijoSimplexDecrease_telescope`, `armijoSimplexDecrease_min_sq_le`, `budgetIterations`, `budgetQualityProfile_mono`, `simplexGradient_fin2_witness` |
| Section 4 (`\label{sec:test_set_profiles}`, lines 1267–1394) & Section 5 (`\label{eq:def_Qs_bis}`, lines 1429–1431) | `TestSetProfiles.lean` | `indexedQualityProfile`, `indexedScaledQualityProfile`, `testSetProfile`, `testSetProfile_nonneg`, `testSetProfile_eq_zero_of_const`, `testSetProfile_eq_zero_at_one_of_all_solved`, `testSetProfile_eq_zero_at_zero_of_none_optimal`, `integral_bootstrap_indexedQualityProfile`, `variance_bootstrap_indexedQualityProfile`, `variance_bootstrap_indexedQualityProfile_le_quarter_div`, `variance_bootstrap_indexedQualityProfile_antitone_card`, `variance_bootstrap_indexedQualityProfile_lt_iff`, `measureReal_bootstrap_indexedQualityProfile_tail_le`, `stochasticQualityProfile`, `testSetProfile_fin2_witness` |

## Verification

- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system 'Papers.arxiv_2607_16798'`
- `lake exe axioms --module 'Papers.arxiv_2607_16798'`
