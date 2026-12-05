# Rydberg Atomic Quantum Receiver Empowered Hybrid Non-orthogonal Multiple Access

Lean 4 formalization of the mathematical system model, three-layer decomposition framework, KKT power allocation, linear MMSE detection, and complexity/convergence analysis from `arXiv:2610.38451v1`.

## Formalization Notes

During the Lean 4 formalization of Xinya Shen et al., *"Rydberg Atomic Quantum Receiver Empowered Hybrid Non-orthogonal Multiple Access"* (`Paper_draft.tex`, `arXiv:2610.38451v1`), three minor notation and boundary discrepancies were identified and resolved with verified counterexamples and exact repairs.

### 1. Complex Conjugate Transpose in the EM-GS M-Step Update

- **Source location**: `Paper_draft.tex`, Section III-A, Eq. (10) (`eq:The closed-form solution`, line 290).
- **Statement in source**: The closed-form symbol update is written using the unconjugated matrix transpose $\mathbf{A}_t^T$:
  $$\mathbf{s}'^{(i+1)} = (\mathbf{A}_t^T \mathbf{A}_t)^{-1} \mathbf{A}_t^T \left(\mathbf{z}_t \circ e^{j\boldsymbol{\vartheta}_t^{(i)}} \circ R(\boldsymbol{\kappa}_t^{(i)}) - \mathbf{b}\right),$$
  where $\mathbf{A}_t \in \mathbb{C}^{M \times 2}$ is the complex channel matrix.
- **Note**: Because $\mathbf{A}_t$ is complex-valued, the unconjugated Gram matrix $\mathbf{A}_t^T \mathbf{A}_t$ fails to define a Hermitian inner product:
  1. For full-column-rank complex matrices such as $\mathbf{A} = [\mathbf{h}_1, \mathbf{h}_2] \in \mathbb{C}^{4 \times 2}$ with $\mathbf{h}_1 = [1, j, 0, 0]^T$ and $\mathbf{h}_2 = [0, 0, 1, j]^T$, the Hermitian Gram matrix $\mathbf{A}^H \mathbf{A} = 2\mathbf{I}_2$ is positive definite, whereas $\mathbf{A}^T \mathbf{A} = \mathbf{0}$ is singular (formalized in `Papers.arxiv_2610_38451.transpose_gram_singular_counterexample` and `transpose_gram_singular_fin2_fin1_counterexample` in `PhaseAlignment.lean`).
  2. Even when $\mathbf{A}_t^T \mathbf{A}_t$ is invertible—for instance, $\mathbf{h}_1 = [2, j, 0]^T$, $\mathbf{h}_2 = [0, 0, 1]^T$, and target $\mathbf{w} = [0, 1, 0]^T$, where $\mathbf{A}^T \mathbf{A} = \mathrm{diag}(3, 1)$—the transpose formula yields $\mathbf{s}_T = [j/3, 0]^T$ with squared residual $20/9$, strictly worse than the true least-squares minimizer $\mathbf{s}_H = [-j/5, 0]^T$ with squared residual $4/5$ (formalized in `transpose_normalEq_nonoptimal_counterexample`).
- **Formalization**: Replacing $\mathbf{A}_t^T$ by the Hermitian conjugate transpose $\mathbf{A}_t^H$ yields $(\mathbf{A}_t^H \mathbf{A}_t)^{-1} \mathbf{A}_t^H \mathbf{w}$, which globally minimizes $\|\mathbf{A}_t \mathbf{s}' - \mathbf{w}\|_2^2$ (`emgsMstepUpdate_minimizes_leastSquares`) and coincides with the paper's expression whenever $\mathbf{A}_t$ is purely real (`emgsMstepUpdate_eq_transpose_of_real`).

### 2. Boundary Nonnegativity Clamping in the Closed-Form User-1 Power Allocation

- **Source location**: `Paper_draft.tex`, Section III-B, Eq. (24) (`eq:power_closed_form`, lines 407–411).
- **Statement in source**: Solving the interior KKT stationarity equations without active-set multipliers for $P_{1,1} \ge 0$ and $P_{1,2} \ge 0$ yields
  $$P_{1,1}^* = \sigma^2 \left(\frac{2^{R^{\mathrm{target}}}}{\sqrt{G_{1,1} G_{1,2}}} - \frac{1}{G_{1,1}}\right), \qquad P_{1,2}^* = \sigma^2 \left(\frac{2^{R^{\mathrm{target}}}}{\sqrt{G_{1,1} G_{1,2}}} - \frac{2^{R^{\mathrm{target}}}}{G_{1,2}}\right).$$
- **Note**: For positive $R^{\mathrm{target}} > 0$, $\sigma^2 > 0$, and $G_{1,1}, G_{1,2} > 0$, these unclamped formulas violate the nonnegativity constraints $P_{1,t} \ge 0$ outside the interior regime $G_{1,1} \le G_{1,2} \le 2^{2R^{\mathrm{target}}} G_{1,1}$:
  - Whenever $G_{1,2} < G_{1,1}$, $P_{1,2}^* < 0$ (e.g., for $R^{\mathrm{target}} = 1, G_{1,1} = 4, G_{1,2} = 1, \sigma^2 = 1$, $P_{1,2}^* = -1$; formalized in `optP12Unclamped_neg_of_lt` and `counterexample_optP12Unclamped_neg` in `PowerAllocation.lean`).
  - Whenever $G_{1,2} > 2^{2R^{\mathrm{target}}} G_{1,1}$, $P_{1,1}^* < 0$ (e.g., for $R^{\mathrm{target}} = 1, G_{1,1} = 1, G_{1,2} = 9, \sigma^2 = 1$, $P_{1,1}^* = -1/3$; formalized in `optP11Unclamped_neg_of_gt` and `counterexample_optP11Unclamped_neg`).
- **Formalization**: Incorporating the nonnegativity boundary regimes ($P_{1,2}^* = 0, P_{1,1}^* = \sigma^2(2^{R^{\mathrm{target}}} - 1)/G_{1,1}$ for $G_{1,2} \le G_{1,1}$, and $P_{1,1}^* = 0, P_{1,2}^* = \sigma^2 2^{R^{\mathrm{target}}}(2^{R^{\mathrm{target}}} - 1)/G_{1,2}$ for $G_{1,2} \ge 2^{2R^{\mathrm{target}}} G_{1,1}$) produces the unique globally optimal nonnegative power allocation (`optClamped_global_optimal`).

### 3. Phase Sign and Dimension Convention in Outer-Layer Pre-Compensation

- **Source location**: `Paper_draft.tex`, Section III-C, Eqs. (25)–(26) (`eq:linear_model`, lines 419–428).
- **Statement in source**: Eq. (25) writes $\tilde{\mathbf{y}}_t = \mathbf{y}_t \circ e^{-j\boldsymbol{\psi}^*}$ with $\boldsymbol{\psi}^* = [\psi_1^*, \psi_2^*]^T \in \mathbb{R}^2$ acting elementwise on $\mathbf{y}_t \in \mathbb{C}^M$, followed by $\hat{\mathbf{z}}_t = |\tilde{\mathbf{y}}_t| - |\mathbf{b}| \approx \mathbf{H}_t^{\mathrm{opt}} \mathbf{s}_{k,t} + \tilde{\mathbf{n}}_t$ where $\mathbf{H}_t^{\mathrm{opt}} = \Re\{\mathbf{H}_t \circ e^{j\boldsymbol{\psi}^*}\} \in \mathbb{R}^{M \times 2}$.
- **Note**: First, $\boldsymbol{\psi}^* \in \mathbb{R}^2$ is indexed by user ($k \in \{1, 2\}$) rather than antenna element ($m \in \{1, \dots, M\}$), so elementwise multiplication on $\mathbf{y}_t \in \mathbb{C}^M$ requires a common receiver LO phase $\psi^* \in \mathbb{R}$. Second, rotating by $e^{-j\psi^*}$ produces $\Re\{h_{m,k} e^{-j\psi^*}\}$ rather than $\Re\{h_{m,k} e^{j\psi^*}\}$ whenever $\sin \psi^* \neq 0$ (e.g., for $h = 1 + j$ and $\psi^* = \pi/2$, $\Re\{h e^{-j\psi^*}\} = 1 \neq -1 = \Re\{h e^{j\psi^*}\}$; formalized in `precompensate_neg_sign_discrepancy` in `DetectionAndConvergence.lean`).
- **Formalization**: Using the forward receiver phase rotation $\mathbf{y}_t \circ e^{j\psi^*}$ when the local oscillator is phase-aligned ($\mathbf{b}_m = r_m e^{-j\psi^*}$ with $r_m > 0$) yields the exact small-signal linear approximation with $\mathbf{H}_t^{\mathrm{opt}}$ (`linearizedAmplitudeObs_aligned_bound`).

## Source & Attribution

- **Title**: *Rydberg Atomic Quantum Receiver Empowered Hybrid Non-orthogonal Multiple Access*
- **Author(s)**: Xinya Shen, Zheng Chu, David Chieng, Chiew Foong Kwong, Qihao Peng, Pei Xiao, Theodoros Tsiftsis, Jianyue Zhu
- **Copyright**: Copyright © 2026 Xinya Shen, Zheng Chu, David Chieng, Chiew Foong Kwong, Qihao Peng, Pei Xiao, Theodoros Tsiftsis, Jianyue Zhu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.38451 (`arXiv:2610.38451v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, and theorems in `Papers.arxiv_2610_38451` are formalized and machine-checked in Lean 4 (`v4.36.0`) **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms.

- **Covered mathematical scope**: All analytical equations, optimization formulations, algorithm steps, and complexity/convergence derivations in Sections II–IV and Algorithm 1 of `Paper_draft.tex` (`arXiv:2610.38451v1`), including the small-signal amplitude linearization bound, Rician/von Mises E-step posteriors, Hermitian M-step least-squares optimality, gradient-descent phase alignment convergence, second-derivative convexity and KKT power allocation (with full three-regime nonnegativity clamping), Tikhonov optimality of linear MMSE detection, Voronoi PAM hard-decision recovery, Lyapunov monotone power descent, and $\mathcal{O}(M)$ / $\mathcal{O}(1)$ / $\mathcal{O}(M^2)$ operation scaling.
- **Non-theorem empirical plots excluded**: Section V (`sec:simulation`) reports numerical simulation plots comparing empirical curves across SNR and array sizes without stating mathematical theorems and is outside the formalization scope.

## Module Structure

| Module | Source Coverage (`Paper_draft.tex`) | Main Formalized Results |
|:--- |:--- |:--- |
| [`Papers/arxiv-2610.38451/SystemModel.lean`](Papers/arxiv_2610_38451/SystemModel.lean) | Section II-A/B (`eq:rx-signal`–`eq:Oriproblem`) | Baseband and amplitude-only RAQR observation model, small-signal Taylor bound (`small_signal_amplitude_linearization`), coherent array gain (`coherent_array_gain_eq`), slot rates, joint/power feasibility, and OMA/TDMA backward compatibility (`tdma_specialization_of_hybrid_noma`). |
| [`Papers/arxiv-2610.38451/PhaseAlignment.lean`](Papers/arxiv_2610_38451/PhaseAlignment.lean) | Section III-A & IV-B (`eq:Equivalent observation model`–`eq:gradient_update`, `subsec:convergence`) | Compact phase-retrieval formulation, Rician density, von Mises posterior and first circular moment (`vonMises_firstCircularMoment`), Bessel filter ratio $I_1(x)/I_0(x)$, Hermitian complex normal equations (`emgsMstepUpdate_minimizes_leastSquares`), analytical gradient (`hasGradientAt_phaseAlignCost`), Lipschitz descent, and asymptotic stationarity (`phaseAlignIter_grad_tendsto_zero`). |
| [`Papers/arxiv-2610.38451/PowerAllocation.lean`](Papers/arxiv_2610_38451/PowerAllocation.lean) | Section III-B (`subsec:Power Allocation`, `eq:outer_opt_problem`–`eq:power_closed_form`) | Strict convexity of $g(P) = -\log_2(1 + aP)$ (`strictConvexOn_negLogRate`), non-convexity of coupled rate constraint (`not_convexOn_fC1`), optimal User-2 power reduction, interior KKT stationarity (`kkt_optUnclamped`), global optimality and uniqueness of the three-regime clamped solution (`optClamped_global_optimal`), and strict Hybrid NOMA power dominance over OMA (`optHybridTotalPower_lt_omaTotalPower`). |
| [`Papers/arxiv-2610.38451/DetectionAndConvergence.lean`](Papers/arxiv_2610_38451/DetectionAndConvergence.lean) | Section III-C, Algorithm 1, & Section IV (`eq:linear_model`, `alg:alternating_optimization`, `subsec:complexity`, `subsec:convergence`) | Phase pre-compensation, linearized observation bound (`linearizedAmplitudeObs_aligned_bound`), unconditional positive definiteness and Tikhonov global optimality of linear MMSE detection (`lmmseEstimate_minimizes_tikhonov`), Voronoi PAM hard-decision recovery (`pamHardDecision_eq_of_lt_half_minDist`), Algorithm 1 termination (`outerLoopHalts_of_maxIter`), Lyapunov monotone power descent convergence (`alternatingOpt_power_converges`), and $\mathcal{O}(M)$ / $\mathcal{O}(1)$ / $\mathcal{O}(M^2)$ scaling (`totalOptimizationOps_isBigO`, `linear_isLittleO_sdp`). |
| [`Papers/arxiv-2610.38451.lean`](Papers/arxiv_2610_38451/) | Root export | Re-exports all four modules under `Papers.arxiv_2610_38451`. |
