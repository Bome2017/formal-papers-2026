# Beyond Client Averaging: A Client-Independent Second-Order Stationary-Bias Component in Stochastic SCAFFOLD (`arXiv:2608.26765v1`)

## Source & Attribution

- **Title**: *Characterizing Client-Independent Stationary Bias for SCAFFOLD and FedAvg in Federated Learning*
- **Author(s)**: Yi-Ping Tang, Guan-Ju Peng
- **Copyright**: Copyright © 2026 Yi-Ping Tang, Guan-Ju Peng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.26765 (`arXiv:2608.26765v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

*(Note: the compiled LaTeX manuscript `\title` in `main.tex` is
"Beyond Client Averaging: A Client-Independent Second-Order Stationary-Bias Component in
Stochastic SCAFFOLD", while the arXiv submission metadata records the title listed above.)*

## Overview & Scope

This directory contains an unconditional Lean 4 formalization of `arXiv:2608.26765v1`, proved
strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) — with
no external axiom pillars and no unproved hypothesis wrappers. All results live in
`namespace Papers.arxiv_2608_26765` and reuse the paper-independent $W_2$ contraction module
`PaperLib/Probability/Coupling/WassersteinContraction.lean` (for existence, uniqueness, and
geometric $W_2$ convergence of the stationary Markov chain law).

In the compiled paper, Monte Carlo experiments and numerical tables (Section 7 and Appendix J)
are empirical simulations; every analytical formula, normalized residual bound, nonvanishing
verification, quadratic/deterministic negative control, $H=1$ boundary coefficient vanishing
(`B20SCAF_one_eq_zero`), and un-centered coordinate-translation equivalence ($x^\star \ne 0$) is
proved in Lean.

## Module Architecture

- `PaperLib/Probability/Coupling/WassersteinContraction.lean` — Paper-independent Banach fixed-point existence, uniqueness, and geometric convergence in $L^p$ Wasserstein distance for contractive Markov kernels on Polish spaces.
- `Papers/arxiv_2608_26765.lean` — Top-level barrel re-exporting all paper modules.
- `Papers/arxiv_2608_26765/Noise.lean` — Bounded additive gradient noise (`BoundedNoiseLaw`, `noiseProductLaw`), arbitrary-order moment envelopes, coordinate replacement invariance, and linear/quadratic noise expectations.
- `Papers/arxiv_2608_26765/Setting.lean` — Zero-sum control subspace (`ZeroSumState N`), $C^5$ strongly convex objective (`SmoothObjective`) with $C^5$ Taylor bounds (`abs_q_le_quad`, `SmoothObjective.abs_rho5_le`), asymptotic scales (`smallScale`, `remScale`, `fourthScale`), and closed-form coefficients (`B20Local`, `B20Ctrl`, `B20SCAF`).
- `Papers/arxiv_2608_26765/Recursions.lean` — Pathwise local SCAFFOLD iterates (`localIter`), exact global/control updates (`nextGlobal`, `nextControlVec`, `nextState`), one-round Markov kernel (`scaffoldKernel`), linear control cancellation (`nextGlobal_sub_fst`), and exact stationary mean balance (`stationary_mean_balance`).
- `Papers/arxiv_2608_26765/LogCoshObjective.lean` — Non-degenerate instantiations (`logCoshObjective`, `rademacherNoise`, `asymmetricNoise`, `quadraticObjective`, `zeroNoise`), normalized residual statistic (`simNormalizedStat`), Section 7 closed-form predictions ($H = 2, 4$), and $H=1$/negative-control formulas (`B20SCAF_one_eq_zero`).
- `Papers/arxiv_2608_26765/Stationarity.lean` — Synchronous $W_2$ contraction on rescaled `ZeroSumState N`, unique `stationaryLaw`, Foster–Lyapunov compact localization, automatic integrability (`integrable_stationaryRoundLaw_of_continuous`), Fubini identities, and stationary expectation definitions (`stationaryBias`, `stationaryMoment`, `stationaryControlMoment2`, `localSecondMomentDiff`).
- `Papers/arxiv_2608_26765/CoarseDecomposition.lean` — Coarse step-size threshold `gammaCoarse`, stationary control-moment functional `stationaryControlMoment`, and coarse global decomposition `nextGlobal_eq_phi_add_zeta_add_trajDev` (`phiMap`, `zetaNoise`, `trajDev`) with mixed polynomial/noise identities.
- `Papers/arxiv_2608_26765/CoarseBootstrap.lean` — Coupled $(x, \xi)$ bootstrap (`stationaryControlMoment_le_linear_global`, `trajDev_pow_moment_le`) establishing $N$-uniform coarse global moment bounds (`coarse_global_second_moment_le`, `coarse_global_fourth_moment_le`, `coarse_global_sixth_moment_le`).
- `Papers/arxiv_2608_26765/CoarseMoments.lean` — Uniform control sixth-, fourth-, and second-moment bounds (`control_sixth_moment_le`, `control_fourth_moment_le`, `control_second_moment_le`), restricted $N$-uniform control second-moment expansion (`control_second_moment_expansion`), local displacement bound (`local_displacement_second_moment_le`), and coarse global/local moment bounds (`stationaryMoment_two_le_smallScale`, `local_second_moment_le_smallScale`).
- `Papers/arxiv_2608_26765/MeanBootstrap.lean` — Non-circular coarse mean bootstrap (`abs_localNonlinearMean_le_smallScale`, `abs_stationaryBias_le_smallScale`, `abs_localMean_sub_stationaryBias_le`, `sum_localMean_sub_le`), linear/nonlinear global split (`nextGlobal_eq_linear_add_noise_add_incr`), local fourth-order displacement bound (`local_displacement_fourth_moment_le`), and sharp nonlinear-increment moment bounds ($L^2$, $L^4$, $L^6$).
- `Papers/arxiv_2608_26765/LocalSecondMoment.lean` — Local second-moment difference expansion $\bar U_h = \gamma^2 \sigma^2 (h + h^2 / H) + O_H(r_{\gamma,N})$ (`localSecondMomentDiff_expansion`) and canonical source split (`localSecondMomentDiff_sub_QH_le`).
- `Papers/arxiv_2608_26765/GlobalMoments.lean` — Global fourth-moment bound $M_4 \le C_H v_{\gamma,N}$ (`stationaryMoment_four_le_fourthScale`), global signed third-moment bound $|M_3| \le C_H v_{\gamma,N}$ (`abs_stationaryMoment_three_le_fourthScale`), and averaged local displacement second-moment bound $\mathbb{E}[\bar\delta_h^2] \le C_H \gamma^2(s_{\gamma,N} + 1/N)$ (`avgLocalDiff_sq_moment_le`).
- `Papers/arxiv_2608_26765/LocalHigherMoments.lean` — Client-averaged local signed cubic moment (`avg_local_cube_moment_le_remScale`), client-averaged local fourth moment (`avg_local_fourth_moment_le_fourthScale`), and summed $C^5$ Taylor remainder bound (`sum_avg_local_grad_taylor_rem_le`).
- `Papers/arxiv_2608_26765/SharpSecondMoment.lean` — Coordinate-replacement cross-term analysis yielding the sharp global second moment $M_2 = \frac{\sigma^2}{2a}\frac{\gamma}{N} + O_H(r_{\gamma,N})$ (`stationaryMoment_two_expansion`).
- `Papers/arxiv_2608_26765/MainResult.lean` — Assembly proof of `main_stationary_bias_expansion`, `uniform_smallStep_bias_expansion`, `normalizedBiasResidual_sub_B20SCAF_le`, `normalizedBiasResidual_tendsto`, and `main_bias_source_decomposition`.
- `Papers/arxiv_2608_26765/Instantiations.lean` — Un-centered coordinate translation (`UnCenteredObjective`, `raw_stationary_bias_expansion`), Section 7 log-cosh/Rademacher/asymmetric instantiation (`logCosh_rademacher_main_instantiation`), and quadratic/deterministic negative controls (`quadratic_negative_control`, `deterministic_negative_control`).

## Source-to-Lean Correspondence

| Paper Reference | Description | Lean Declaration(s) |
|---|---|---|
| Assumptions `\label{ass:scope}`, `\label{ass:zerosum}` | One-dim homogeneous SCAFFOLD setting on zero-sum subspace | `ZeroSumState`, `UnCenteredObjective`, `Setting.lean` / `Instantiations.lean` |
| Assumption `\label{ass:smooth}` | $C^5$ strongly convex smooth objective | `SmoothObjective`, `Setting.lean` |
| Assumption `\label{ass:noise}` | Bounded mean-zero fresh gradient noise | `BoundedNoiseLaw`, `noiseProductLaw`, `Noise.lean` |
| Proposition `\label{prop:anchor-inputs}` | Stationary existence, uniqueness, geometric $W_2$ convergence, and leading bias | `stationaryLaw_invariant`, `stationaryLaw_unique`, `wassersteinEDist_pow_scaffoldKernel_le`, `abs_stationaryBias_le_smallScale`, `Stationarity.lean` / `MeanBootstrap.lean` |
| Lemma `\label{lem:exact-recursion}` | Exact local/global/control recursions and control-sum conservation | `localIter`, `nextGlobal`, `nextControlVec`, `sum_nextControlVec_eq`, `Recursions.lean` |
| Corollary `\label{cor:global-exact}` | Exact global update and linear control cancellation | `nextGlobal_sub_fst`, `Recursions.lean` |
| Corollary `\label{cor:stationary-mean-balance}` | Exact stationary mean balance | `stationary_mean_balance`, `stationary_mean_balance_stationaryLaw`, `Recursions.lean` / `Stationarity.lean` |
| Lemma `\label{lem:control-representation}` | Exact new-control representation | `nextControlVec_eq_disagreement`, `Recursions.lean` |
| Lemma `\label{lem:control-sixth}` | Uniform control sixth moment | `stationaryControlMoment_le_linear_global`, `control_sixth_moment_le`, `control_sixth_moment_exists_threshold`, `CoarseBootstrap.lean` / `CoarseMoments.lean` |
| Lemma `\label{lem:QH-uniform}` | Uniform restricted control second moment | `control_second_moment_expansion`, `CoarseMoments.lean` |
| Lemma `\label{lem:displacement2}` | Finite-step local displacement $L^2$ bound | `local_displacement_second_moment_le`, `CoarseMoments.lean` |
| Lemma `\label{lem:G5a}` | Coarse global second moment $M_2 \le C_H s_{\gamma,N}$ | `stationaryMoment_two_le_smallScale`, `CoarseMoments.lean` |
| Lemma `\label{lem:G3}` | Local second-moment expansion $\bar U_h$ | `localSecondMomentDiff_expansion`, `localSecondMomentDiff_sub_QH_le`, `LocalSecondMoment.lean` |
| Lemma `\label{lem:G8}` | Non-circular coarse mean bootstrap | `abs_localNonlinearMean_le_smallScale`, `abs_stationaryBias_le_smallScale`, `abs_localMean_sub_stationaryBias_le`, `sum_localMean_sub_le`, `MeanBootstrap.lean` |
| Lemma `\label{lem:Delta-moments}` | Nonlinear-increment moments ($\Delta^2, \Delta^4, \Delta^6$) | `roundNonlinearIncr_sq_moment_le`, `roundNonlinearIncr_fourth_moment_le_sharp`, `roundNonlinearIncr_sixth_moment_le`, `MeanBootstrap.lean` |
| Lemma `\label{lem:M4}` | Global fourth moment $M_4 \le C_H v_{\gamma,N}$ | `stationaryMoment_four_le_fourthScale`, `GlobalMoments.lean` |
| Lemma `\label{lem:M3}` | Global signed third moment $\lvert M_3 \rvert \le C_H v_{\gamma,N}$ | `abs_stationaryMoment_three_le_fourthScale`, `GlobalMoments.lean` |
| Lemma `\label{lem:avg-delta}` | Averaged local displacement $L^2$ bound | `avgLocalDiff_sq_moment_le`, `GlobalMoments.lean` |
| Lemma `\label{lem:G5b}` | Sharp global second moment $M_2$ | `stationaryMoment_two_expansion`, `SharpSecondMoment.lean` |
| Lemma `\label{lem:disp4}` | Local displacement fourth moment | `local_displacement_fourth_moment_le`, `MeanBootstrap.lean` |
| Lemma `\label{lem:G6local}` | Local signed cubic and fourth moments | `avg_local_cube_moment_le_remScale`, `avg_local_fourth_moment_le_fourthScale`, `LocalHigherMoments.lean` |
| Lemma `\label{lem:G7}` | Summed $C^5$ gradient Taylor remainder | `sum_avg_local_grad_taylor_rem_le`, `LocalHigherMoments.lean` |
| Theorem `\label{thm:main}` & Prop `\label{prop:uniformity}` | Uniform joint stationary-bias expansion | `main_stationary_bias_expansion`, `uniform_smallStep_bias_expansion`, `raw_stationary_bias_expansion`, `MainResult.lean` / `Instantiations.lean` |
| Eq `\label{eq:normalized-remainder}` & Cor `\label{cor:joint-limit}` | Normalized residual bound and joint $(\gamma_k \to 0, N_k \to \infty)$ limit | `normalizedBiasResidual_sub_B20SCAF_le`, `normalizedBiasResidual_tendsto`, `MainResult.lean` |
| Corollary `\label{cor:decomp}` | Canonical source split $B_{20}^{\mathrm{local}} + B_{20}^{\mathrm{ctrl}} = B_{20}^{\mathrm{SCAF}}$ | `main_bias_source_decomposition`, `MainResult.lean` |
| Section 7 & Appendix J | Log-cosh / Rademacher / asymmetric / quadratic / zero-noise / $H=1$ analytical checks | `logCosh_rademacher_main_instantiation`, `quadratic_negative_control`, `deterministic_negative_control`, `B20SCAF_one_eq_zero`, `Instantiations.lean` / `LogCoshObjective.lean` |
