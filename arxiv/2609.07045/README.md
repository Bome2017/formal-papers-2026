# Equivalence Between Continuous-Time Risk-Sensitive Control and Rényi Divergence Minimization

Lean 4 formalization of Shinji Kataoka, Kaoru Teranishi, and Yasumasa Fujisaki, *"Equivalence Between Continuous-Time Risk-Sensitive Control and Rényi Divergence Minimization"* (`arXiv:2609.07045`).

## Formalization Notes

Source inspected: `manuscript.tex` (`arXiv:2609.07045`, submitted `2026-09-07`).

No mathematical discrepancies were identified between the compiled statements in `manuscript.tex` and their Lean 4 formalizations.

### Standard Formalization Conventions

- **Risk-neutral boundary value ($\theta = 0$)**: In Problem 1 (`\label{prob:risk_sensitive}`, lines 202–208), the entropic risk-sensitive objective $\frac{1}{\theta} \log \mathbb{E}^P[\exp(\theta J)]$ is stated for $\theta \ne 0$ and extended continuously to $\theta = 0$ via $\lim_{\theta \to 0} \frac{1}{\theta} \log \mathbb{E}^P[\exp(\theta J)] = \mathbb{E}^P[J]$ (lines 210–215). In Lean, `entropicRiskReal` is totalized at $\theta = 0$ by $\mathbb{E}^P[J]$, and `tendsto_entropicRiskReal_nhdsNE_zero` establishes the punctured-neighborhood limit as $\theta \to 0$.
- **Finite-divergence and finite-running-cost domain**: In Theorem 1 (`\label{sec:main_result}`, lines 340–347), the real-valued objective identity $D_\alpha(P \parallel Q^\ast) = \log Z + \frac{1}{\lambda} J_\theta(\tilde{P})$ assumes that $D_\alpha(P \parallel Q^\ast) < \infty$ so that the expectation $\mathbb{E}^P[(dP/dQ^\ast)^{\alpha - 1}]$ is finite and `ENNReal.toReal` agrees with the extended-nonnegative Rényi divergence `renyiDiv`, together with $P$-almost-sure Lebesgue integrability of $t \mapsto \ell(t, X_t)$ on $(0, T]$ (automatically implied when $\ell$ and $X$ are continuous on $[0, T]$) so that Bochner path integrals of $\ell(t, X_t)$ and $c(t, X_t, \alpha u_t)$ add linearly without `integral_undef` truncation.

## Source & Attribution

- **Title**: *Equivalence Between Continuous-Time Risk-Sensitive Control and Rényi Divergence Minimization*
- **Author(s)**: Shinji Kataoka, Kaoru Teranishi, Yasumasa Fujisaki
- **Copyright**: Copyright © 2026 Shinji Kataoka, Kaoru Teranishi, Yasumasa Fujisaki (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.07045 (`arXiv:2609.07045`, submitted `2026-09-07`); `arXiv math.OC` (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions and theorems in `Papers.arxiv_2609_07045` are proved in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

- **SDE Solution & Girsanov Realization**: Consistent with Section II.B of the paper (`manuscript.tex`, line 148), existence of an uncontrolled diffusion solution $dx_t = f(t, x_t)\,dt + h(t, x_t)\,dw_t^Q$ on $[0, T]$ is formulated via `IsUncontrolledDiffusionSol`. Under the matched full-rank channel condition (`IsMatchedFullRankChannel`) and the multidimensional Novikov integrability condition (`IsNovikovControl`), the controlled measure $dP = M_T\,dQ$ (`controlledMeasure`) and tilted measure $d\tilde{P} = \tilde{M}_T\,dP$ (`tiltedControlledMeasure`) are constructed explicitly via multidimensional Girsanov measure changes and proven to realize the controlled SDEs with controls $u_t$ and $\tilde{u}_t = \alpha u_t$ (`isControlledDiffusionSol_controlledMeasure`, `isControlledDiffusionSol_tiltedControlledMeasure`).
- **Joint Non-Vacuity Witness**: `exists_continuousTime_riskSensitive_renyi_witness` constructs a concrete non-degenerate continuous-time `(n = 2, m = 2, r = 3)` system on 3-dimensional glued Wiener space satisfying all standing assumptions and the main equivalence theorem across both risk-averse ($\alpha > 1$, $\theta > 0$) and risk-seeking ($0 < \alpha < 1$, $\theta < 0$) regimes.

## Module Overview

- [`Papers/arxiv_2609_07045.lean`](Papers/arxiv_2609_07045/): Top-level export module re-exporting all formalization components.
- [`Papers/arxiv_2609_07045/ChannelMatrix.lean`](Papers/arxiv_2609_07045/ChannelMatrix.lean): Gram Moore–Penrose pseudoinverse identities $(H H^\top)^+ = (H^+)^\top H^+$, orthogonal column-space projections $H H^+$, the matched full-rank channel condition (`IsMatchedFullRankChannel`), minimum-norm noise-channel drift $\gamma_t = h_t^+ g_t u_t$ (`channelDrift`), noise-dependent control penalty $R_t = \frac{\lambda}{\alpha} g_t^\top (h_t h_t^\top)^+ g_t$ (`noiseControlWeight`), positive definiteness, explicit inverse formula, Loewner monotonicity in $\alpha$, parameter bijection $(\alpha, \theta)$, bidirectional covariance-matching conditions, and a coupled `(2, 2, 3)` matrix benchmark.
- [`Papers/arxiv_2609_07045/DivergenceObjectives.lean`](Papers/arxiv_2609_07045/DivergenceObjectives.lean): Extended-nonnegative and real-valued entropic risk-sensitive objectives (`entropicRiskENNReal`, `entropicRiskReal`), risk-neutral limit $\theta \to 0$ and second-order mean–variance Taylor expansion, Rényi divergence expectation formula and two-sided convergence to Kullback–Leibler divergence as $\alpha \to 1$, exact closed-form Gaussian benchmark evaluations for $\mathcal{N}(0, 1)$, $\mathcal{N}(2, 1)$, and $\mathcal{N}(3, 1)$ across $\alpha \in \{0.1, 0.5, 1.0, 2.0, 3.0\}$, cumulative state cost (`pathStateCost`, `processStateCost`), partition function (`partitionFunction`), Gibbs reference path measure $Q^\ast$ (`gibbsReferenceMeasure`) and KL free-energy optimality, and the $\alpha = 0.5$ squared Hellinger formula and uniqueness of $\alpha = 0.5$ as the symmetric Rényi divergence order.
- [`Papers/arxiv_2609_07045/GirsanovControl.lean`](Papers/arxiv_2609_07045/GirsanovControl.lean): Continuous-time controlled and uncontrolled SDE predicates (`IsControlledDiffusionSol`, `IsUncontrolledDiffusionSol`), canonical continuous-path extraction (`samplePath`) and path measures (`pathLaw`) on $C([0, T], \mathbb{R}^n)$, quadratic running and cumulative costs (`totalControlCost`), Novikov control admissibility (`IsNovikovControl`) and scaling invariance $u \mapsto \alpha u$, first Girsanov measure $P$ (`controlledMeasure`), second Girsanov measure $\tilde{P}$ (`tiltedControlledMeasure`), and the completion-of-the-square stochastic exponential identity $M_T^{\alpha - 1} = \tilde{M}_T \exp(\frac{\alpha(\alpha - 1)}{2}\langle I(\gamma)\rangle_T)$.
- [`Papers/arxiv_2609_07045/Equivalence.lean`](Papers/arxiv_2609_07045/Equivalence.lean): Main equivalence theorem (Theorem 1) on filtered probability spaces and canonical trajectory path spaces, bidirectional objective ordering and global `IsMinOn` optimality equivalence across risk-averse and risk-seeking regimes, inverse covariance-matching construction, KL control / risk-neutral limit specialization, and the concrete continuous-time `(n = 2, m = 2, r = 3)` witness.

## Source-to-Lean Correspondence

| Paper Reference (`manuscript.tex`) | Mathematical Content | Lean Declaration(s) |
|:--- |:--- |:--- |
| Section II.B, Eq. `(1)` | Controlled nonlinear SDE $dx_t = f_t\,dt + g_t u_t\,dt + h_t\,dw_t$ and trajectory path measure $P$ | `IsControlledDiffusionSol`, `samplePath`, `pathLaw` |
| Section II.B, Eq. `(2)` | Uncontrolled nonlinear SDE $dx_t = f_t\,dt + h_t\,dw_t$ and path measure $Q$ | `IsUncontrolledDiffusionSol` |
| Section II.B, Assumption 1 | Equal column spaces of $g(t,x)$ and $h(t,x)$, full column rank of $g(t,x)$ | `IsMatchedFullRankChannel`, `isMatchedFullRankChannel_iff_toEuclideanLin_and_rank` |
| Section II.B, line 170 & Eq. `\label{eq:gamma_t}` | Minimum-norm noise-channel drift $\gamma_t = h_t^+ g_t u_t$ satisfying $h_t \gamma_t = g_t u_t$ | `channelDrift`, `toEuclideanLin_channelDrift`, `norm_channelDrift_le`, `norm_channelDrift_eq_iff` |
| Section II.B, Assumption 2 | Exponential integrability $\mathbb{E}^Q[\exp(\frac{k}{2}\int_0^T u_t^\top g_t^\top (h_t h_t^\top)^+ g_t u_t\,dt)] < \infty$ for all $k > 0$ | `IsNovikovControl`, `isNovikovControl_smul_iff`, `norm_channelDrift_sq` |
| Section II.C, Problem 1 | Risk-sensitive objective $\frac{1}{\theta}\log\mathbb{E}^P[\exp(\theta \int_0^T c(t, x_t, u_t)\,dt)]$ | `entropicRiskENNReal`, `entropicRiskReal` |
| Section II.C, lines 210–222 | Risk-neutral limit $\theta \to 0$ and mean–variance Taylor expansion $\mathbb{E}^P[J] + \frac{\theta}{2}\mathbb{V}^P[J] + o(\theta)$ | `continuousAt_entropicRiskReal_zero`, `tendsto_entropicRiskReal_nhdsNE_zero`, `hasDerivAt_entropicRiskReal_zero`, `tendsto_entropicRiskReal_taylor` |
| Section II.D, Definition 1 | Rényi divergence $D_\alpha(P \parallel Q) = \frac{1}{\alpha - 1}\log\mathbb{E}^P[(dP/dQ)^{\alpha - 1}]$ | `hellingerIntegral_eq_lintegral_rpow_sub_one`, `toReal_renyiDiv_ofReal_eq` |
| Section II.D, lines 245–248 | Convergence $\lim_{\alpha \to 1} D_\alpha(P \parallel Q) = D_{\mathrm{KL}}(P \parallel Q)$ | `tendsto_renyiDiv_ofReal_nhds_one` |
| Section II.D, Fig. 1 & Table I | Rényi divergences between $\mathcal{N}(0, 1)$, $\mathcal{N}(2, 1)$, and $\mathcal{N}(3, 1)$ across $\alpha \in \{0.1, 0.5, 1.0, 2.0, 3.0\}$ | `gaussianMeasureP`, `gaussianMeasureQ`, `gaussianMeasureR`, `renyiDiv_gaussian_one_tenth` through `renyiDiv_gaussian_three`, `strictMonoOn_gaussianMeasureR_sub_gaussianMeasureQ_renyiDiv` |
| Section II.D, Eqs. `\label{eq:running_cost}`–`\label{eq:def_measure_Q_star}`, Problem 2 | Running cost $c(t,x,u)$, total state cost $C(x_{0:T})$, partition function $Z$, and reference path measure $dQ^\ast = Z^{-1}\exp(-C/\lambda)\,dQ$ | `quadraticRunningCost`, `pathStateCost`, `processStateCost`, `partitionFunction`, `gibbsReferenceMeasure`, `freeEnergy_eq_gibbsFreeEnergy_iff` |
| Section III, Theorem 1 (`\label{sec:main_result}`, lines 340–347) | Equivalence between risk-sensitive control ($\theta = (\alpha - 1)/\lambda$, $R_t = \frac{\lambda}{\alpha} g_t^\top (h_t h_t^\top)^+ g_t$, $\tilde{u}_t = \alpha u_t$) and Rényi divergence minimization | `toReal_renyiDiv_eq_log_Z_add_inv_lam_mul_entropicRiskReal`, `toReal_renyiDiv_pathLaw_eq_log_Z_add_inv_lam_mul_entropicRiskReal`, `renyiDiv_le_iff_entropicRiskReal_le`, `isMinOn_renyiDiv_iff_isMinOn_entropicRiskReal` |
| Section III, Eqs. `\label{eq:M_T_alpha_1}` & `\label{eq:dynamics_tilde_P}` | Completion-of-the-square identity $M_T^{\alpha - 1} = \tilde{M}_T \exp(\frac{\alpha(\alpha - 1)}{2}\langle I(\gamma)\rangle_T)$ and dynamics under $\tilde{P}$ | `indepStochasticExp_rpow_sub_one_eq_mul_tilted`, `isControlledDiffusionSol_tiltedControlledMeasure` |
| Section III, lines 458–467 | Inverse covariance-matching condition $h_t h_t^\top = \frac{\lambda}{1 + \lambda\theta} g_t R_t^{-1} g_t^\top$ with $\alpha = 1 + \lambda\theta$ | `matching_eq_of_eq_noiseControlWeight`, `eq_noiseControlWeight_and_matched_of_matching_eq`, `equivalence_of_inverse_matching` |
| Section III, lines 469–480 | KL control / risk-neutral specialization at $\alpha = 1$ ($\theta = 0$) | `klDiv_gibbsReferenceMeasure_eq_riskNeutral` |
| Section III, lines 481–486 | Risk-averse attenuation vs. risk-seeking amplification of $R_t$ | `noiseControlWeight_le_of_le`, `inner_noiseControlWeight_lt_of_lt` |
| Section III, lines 496–505 | Order $\alpha = 0.5$ squared Hellinger identity and unique symmetry order of Rényi divergence | `toReal_renyiDiv_half_eq_neg_two_mul_log`, `renyiDiv_half_comm`, `forall_renyiDiv_comm_iff_eq_half`, `half_sub_one_div_eq` |
