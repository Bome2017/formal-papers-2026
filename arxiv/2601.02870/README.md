# Formalization of *Quantum-Enhanced Neural Contextual Bandit Algorithms* (`arXiv:2601.02870v1`)

This directory contains a complete Lean 4 formalization of *Quantum-Enhanced Neural Contextual
Bandit Algorithms* by Yuqi Huang, Vincent Y. F. Tan, and Sharu Theresa Jose (`arXiv:2601.02870v1`),
carried out strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

This file records mathematical discrepancies verified in the compiled LaTeX source
`sn-article.tex` (`arXiv:2601.02870v1`,
*Quantum-Enhanced Neural Contextual Bandit Algorithms*, by Yuqi Huang, Vincent Y. F. Tan,
and Sharu Theresa Jose), together with machine-checked counterexamples and Case-1 repairs in
`Papers.arxiv_2601_02870` proved strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

### 1. Two-Sided Prefactor and Uniform Kernel-Normalization Bound in `thm:cvgQNTK`

- **Source reference**: Theorem 1, `sn-article.tex:368-377` (citing
  Theorem 4.13 of Girardi and De Palma, *Quantum Neural Tangent Kernels*, 2025).
- **Discrepancies in the compiled statement**:
  1. *Missing two-sided exponential prefactor `2` (`sn-article.tex:373`)*: For general
     independent parameter distributions, McDiarmid's concentration inequality for a two-sided
     deviation `|\hat K_{\theta_0}(x, x') - K(x, x')| > \varepsilon` yields an upper bound of
     the form `2 * exp(-c * ...)` rather than `exp(-c * ...)`. The formalization constructs a
     valid 1-qubit architecture satisfying `HasCircuitLightConeBounds` (`C_use = M_cone = N_cone
     = 1`), `HasLightConeScaling`, and `HasUniformKernelNormLowerBound`, equipped with an
     independent discrete parameter distribution, such that
     `\mathbb{P}(|\hat K - \mathbb{E}[\hat K]| > \varepsilon) = 1 > \exp(-c \varepsilon^2 \dots)`
     for every `\varepsilon \in (0, 2)` (e.g. `\varepsilon = 1`) and every `c > 0`
     (`Papers.arxiv_2601_02870.thm_cvgQNTK_unit_prefactor_counterexample`, built on
     `QuantumInformation.exists_discrete_empiricalQNTK_violating_unit_exp_prefactor`).
  2. *Missing uniform kernel-normalization lower bound and fixed-width light-cone conditions
     (`sn-article.tex:369-373`)*: Assumption 3 (`\label{circuitstruct}`,
     `sn-article.tex:362-365`) states only the asymptotic limit
     `\lim_{m \to \infty} L m |M|^4 |N|^2 / N(m)^4 = 0`, which neither implies fixed-width
     light-cone bounds (`HasCircuitLightConeBounds`) at a given finite `m` nor rules out
     vanishing kernel normalization `N_K(m) \to 0` (mentioned separately as `\Omega(1) \le N_K(m)`
     in prose at `sn-article.tex:381`). Without a uniform positive lower bound `0 < c_K \le
     |N_K(m)|`, a valid `m`-qubit single-rotation architecture with uniform `[0, \pi]` random
     initialization, `C_use = M_cone = N_cone = 1`, `N(m) = m`, and `N_K(m) = m^{-2}` satisfies
     Assumption 3 (`HasLightConeScaling`) yet has
     `\mathbb{P}(|\hat K_m - K_m| \ge 1) \ge 1 / 16` for every `m \ge 1`
     (`Papers.arxiv_2601_02870.thm_cvgQNTK_unbounded_kernelNorm_counterexample`, built on
     `QuantumInformation.exists_unbounded_empiricalQNTK_failing_convergence_of_inv_norm`).
- **Repairs and downstream coverage**:
  - `Papers.arxiv_2601_02870.thm_cvgQNTK_nonasymptotic` proves the exact non-asymptotic
    McDiarmid tail bound with two-sided prefactor `2` and explicit exponent constant `1 / 128`
    under `IsValidQNNArchitecture` and `HasCircuitLightConeBounds` (`qnnInitMeasure`).
  - `Papers.arxiv_2601_02870.thm_cvgQNTK_asymptotic` proves convergence in probability under
    `IsValidQNNArchitecture`, `HasCircuitLightConeBounds`, `HasUniformKernelNormLowerBound`, and
    `HasLightConeScaling`.
  - Every downstream result in the paper (`lemma:a1`, `lemma:conc_mtx_error`,
    `lemma:qnn_structure`, `lemma:realizable`, `lem:selfnorm`, `thm:regret`, and Corollary 1)
    is formally proved on top of these amended bounds.

## Source & Attribution

- **Title**: *Quantum-Enhanced Neural Contextual Bandit Algorithms*
- **Author(s)**: Yuqi Huang, Vincent Y. F Tan, Sharu Theresa Jose
- **Copyright**: Copyright © 2026 Yuqi Huang, Vincent Y. F Tan, Sharu Theresa Jose (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.02870 (`arXiv:2601.02870v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All mathematical definitions, standing assumptions, algorithm definitions, lemmas, theorems,
  and corollaries in the compiled manuscript `sn-article.tex`
  (Sections 2–3 and Appendix A, up to `\end{document}`) are formalized in Lean 4 inside
  `namespace Papers.arxiv_2601_02870` under standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`), with Case-1 repairs for `thm:cvgQNTK` documented in `## Formalization Notes` and proof
  refinements noted below.
- Section 4 (Experiments: Gaussian Quantiles and Online Quantum Initial State Recommendation) and
  Section 5 (Conclusion) contain empirical simulations, plots, and concluding discussion with no
  mathematical theorem claims, and the commented-out `\iffalse ... \fi` block at
  `sn-article.tex:1475-1544` is uncompiled.
- Generic mathematical foundations developed for this paper live in reusable `PaperLib`
  modules:
  - `PaperLib.LinearAlgebra.QuantumInformation.ParameterizedCircuit` (layered unitary PQCs,
    parameter-shift derivatives, past/future light cones, `O(C_use^2 |M| |N|)` bounded
    differences)
  - `PaperLib.LinearAlgebra.QuantumInformation.QuantumTangentKernel` (QNN outputs, gradients,
    empirical/analytic QNTK, McDiarmid tail `1 / 128`, asymptotic QNTK convergence, sharpness
    witnesses)
  - `PaperLib.LinearAlgebra.QuantumInformation.CyclicNNCircuit` (depth-1 cyclic nearest-neighbor
    ansatz matching Figure 1, exact expectation/QNTK, `O(d / m)` limiting QNTK convergence, and
    finite-width concentration threshold)
  - `PaperLib.Probability.SelfNormalized.ConfidenceEllipsoid` (self-normalized confidence
    ellipsoid theorem of Abbasi-Yadkori–Pál–Szepesvári 2011 and Loewner monotonicity)

## Module Map (`Papers/arxiv_2601_02870/`)

- `Papers/arxiv_2601_02870.lean`: Root umbrella exporting all modules below.
- `Papers/arxiv_2601_02870/Defs.lean`: `QNNArchitecture`, `IsValidQNNArchitecture`,
  `qnnSiteOutput`, `qnnModelOutput`, `qnnCenteredOutput`, `qnnModelGrad`, `qnnInitFeatureMap`,
  empirical/analytic/Gram QNTKs, standing assumptions (`HasGaussianProcessLimit`,
  `HasLimitingQNTK`, `HasCircuitLightConeBounds`, `HasLightConeScaling`,
  `HasUniformKernelNormLowerBound`, `AreNormalizedContexts`, `IsLimitingQNTKPosDef`,
  `IsCenteredQNNOutput`), `cyclicNNArchitecture` instantiation, `quantumEffectiveDim`,
  QNTK-UCB definitions (`IsQNTKUCBPolicy`, `IsBanditRewardModel`, `IsOptimalArm`), and regret
  integrability.
- `Papers/arxiv_2601_02870/QNTKConcentration.lean`: Non-asymptotic and asymptotic `thm:cvgQNTK`
  repairs and counterexamples, `lemma:a1`, non-asymptotic Frobenius matrix concentration
  (`lemma:conc_mtx_error`), and `cyclicNNArchitecture` scaling instantiation (`lemma:qnn_structure`).
- `Papers/arxiv_2601_02870/BanditLemmas.lean`: Frobenius quadratic-form Cauchy–Schwarz,
  deterministic realizability (`lemma:realizable`), self-normalized confidence bound on a good
  event, instantaneous regret (`lem:inst`), elliptical potential (`lem:elliptical`), and QNTK
  log-determinant perturbation bound (`lem:logdet-qntk`).
- `Papers/arxiv_2601_02870/Realizability.lean`: High-probability realizability
  (`lemma_realizable`, `lemma_realizable_measure`) and self-normalized confidence ellipsoid
  (`lem_selfnorm`, `lem_selfnorm_half_delta`).
- `Papers/arxiv_2601_02870/RegretBound.lean`: Deterministic regret assembly (`thm_regret_det`)
  and high-probability QNTK-UCB regret bounds (`thm_regret_half_delta`, `thm_regret`,
  `thm_regret_cyclicNN`).
- `Papers/arxiv_2601_02870/ExpectedRegret.lean`: Expected cumulative regret corollary
  (`corollary_expected_regret`, `corollary_expected_regret_cyclicNN`) and joint non-vacuity
  witness (`exists_joint_qntk_ucb_bandit_witness`).

## Paper-to-Lean Correspondence

| Source Label (`sn-article.tex`) | Lean Declaration(s) | Notes |
|:--- |:--- |:--- |
| `fcvgtogp` (Assumption 1, L308–319) | `HasGaussianProcessLimit`, `hasGaussianProcessLimit_cyclicNNArchitecture` | Uses full `qnnModelOutput` with `N(m)` in covariance limit |
| `ass:cvgtolimqntk` (Assumption 2, L352–358) | `HasLimitingQNTK`, `hasLimitingQNTK_cyclicNNArchitecture` | Uniform convergence of `K^{(m)}` to `kLim` |
| `circuitstruct` (Assumption 3, L362–365) | `HasCircuitLightConeBounds`, `HasLightConeScaling`, `hasLightConeScaling_cyclicNNArchitecture` | Light-cone scaling and fixed-width bounds |
| `thm:cvgQNTK` (Theorem 1, L368–377) | `thm_cvgQNTK_nonasymptotic`, `thm_cvgQNTK_asymptotic`, `thm_cvgQNTK_unit_prefactor_counterexample`, `thm_cvgQNTK_unbounded_kernelNorm_counterexample` | Repaired with prefactor `2`, fixed-width bounds, and `0 < c_K ≤ \|N_K(m)\|` (`## Formalization Notes`) |
| `alg:qntk-ucb` (Algorithm 1, L463–495) | `qntkUCBDesignMatrix`, `qntkUCBEstimate`, `qntkUCBRadius`, `qntkUCBScore`, `IsQNTKUCBPolicy` | Exact 0-based round formulation |
| `def:q-eff-dim` (Definition 1, L555–558) | `quantumEffectiveDim`, `quantumEffectiveDim_nonneg`, `log_det_one_add_smul_kernelGramMatrix_eq` | Quantum effective dimension `d̃_q(λ)` |
| `ass1` (Assumption 4, L570–574) | `AreNormalizedContexts` | Normalized contexts `‖x_{t,a}‖ = 1` |
| `ass2` (Assumption 5, L577–579) | `IsLimitingQNTKPosDef` | `λ₀ • I ≤ K̄` with `0 < λ₀` |
| `thm:regret` (Theorem 2, L589–601, L1422–1452) | `thm_regret_det`, `thm_regret_half_delta`, `thm_regret`, `thm_regret_cyclicNN` | Asymmetric `(1 - exp(-1/16))δ + exp(-1/16)δ` split recovers exact RHS |
| Corollary 1 (L629–637) | `corollary_expected_regret`, `corollary_expected_regret_cyclicNN` | Direct `T ≤ 1` bound + `thm_regret` at `δ = 1 / T` for `2 ≤ T` |
| `ass:zero_output` (Assumption 6, L1013–1018) | `IsCenteredQNNOutput`, `qnnCenteredOutput`, `qnnCenteredOutput_self`, `deriv_qnnCenteredOutput_eq` | Centering preserves gradients |
| `lemma:a1` (L1034–1060) | `lemma_a1_of_architecture`, `lemma_a1` | Simultaneous entrywise QNTK concentration |
| `lemma:conc_mtx_error` (L1066–1097) | `lemma_conc_mtx_error_entrywise`, `lemma_conc_mtx_error`, `lemma_conc_mtx_error_div`, `lemma_conc_mtx_error_of_limit` | Explicit scaling constant `512` and factor `2` in `log(2(TK)^2 / δ)` |
| `lemma:qnn_structure` (L1101–1107) | `lemma_qnn_structure` | Instantiation on `cyclicNNArchitecture` |
| `lemma:realizable` (L1111–1163) | `lemma_realizable_det`, `lemma_realizable_det_centered`, `lemma_realizable`, `lemma_realizable_measure` | Linear realizability and RKHS norm bound |
| `lem:selfnorm` (L1178–1205) | `lem_selfnorm_on_goodEvent`, `lem_selfnorm`, `lem_selfnorm_half_delta` | Explicit `(delta_conc, delta_alg)` and symmetric `δ / 2` splits |
| `lem:inst` (L1232–1294) | `lem_inst` | Instantaneous regret bound with `0 < S` and `max 1 (S⁻¹ ^ 2) ≤ λ` |
| `lem:elliptical` (L1311–1344) | `lem_elliptical` | Elliptical potential bound |
| `lem:logdet-qntk` (L1351–1415) | `lem_logdet_qntk_raw`, `lem_logdet_qntk` | Perturbation bound via quantum effective dimension |
| Joint non-vacuity witness | `exists_joint_qntk_ucb_bandit_witness` | Non-degenerate `d = 4, T = 2, K = 2` witness (`ℱ 0 < ℱ 1`, `noise 0 = ±1`, `b_1 ≠ 0`, action feedback, `thm:regret` & Cor. 1) |

## Proof Repairs and Statement Clarifications

- **`fcvgtogp` (`sn-article.tex:315`)**: The display equation writes single-observable `f_k` inside
  `\mathbb{E}[f_k(\mathbf{x};\bm{\theta})f_k(\mathbf{x}';\bm{\theta})]`, whereas Eq. (4) and
  the following remark (`N(m)` scaling, `N(m) = \sqrt{m}`) govern the full normalized model
  output `f = qnnModelOutput`. `HasGaussianProcessLimit` uses `qnnModelOutput` and is verified on
  `cyclicNNArchitecture`.
- **`lemma:conc_mtx_error` (`sn-article.tex:1047, 1068, 1082-1085`)**: The informal derivation
  drops the two-sided prefactor `2` and writes `\varepsilon^2` rather than `(\varepsilon/2)^2`.
  Tracking both in the non-asymptotic bound yields the explicit scaling constant `512` (`(1/128)
  * (ε/2)^2`) and `max (Real.log (2 * (TK)^2 / δ)) 0`.
- **`lemma:qnn_structure` (`sn-article.tex:1101-1107`)**: In addition to the stochastic width
  requirement `Ω(ε^{-2} log(2(TK)^2 / δ))`, achieving deterministic error `|K^{(m)} - K̄| ≤ ε / 2`
  on `cyclicNNArchitecture` requires `m = Ω(d / ε)` (`exists_cyclicNNCircuit_concentration_threshold`).
- **`lem:selfnorm` & `thm:regret` (`sn-article.tex:589-601, 1178-1205, 1422-1452`)**: The paper
  proofs reuse the total failure probability `δ` across QNTK concentration and the self-normalized
  martingale event. `lem_selfnorm` exposes an explicit `(delta_conc, delta_alg)` split (and
  `lem_selfnorm_half_delta` / `thm_regret_half_delta` use `δ / 2 + δ / 2`), while `thm_regret`
  and `thm_regret_cyclicNN` recover the exact literal Theorem 2 RHS (`3` prefactor and `1 + 2 log
  (1 / δ)`) via the asymmetric split `δ = (1 - exp(-1/16)) δ + exp(-1/16) δ` and Frobenius
  tolerance `‖Δ‖_F ≤ (7 / 8) λ / √(TK)` (`7/8 + 1/8 = 1`). In `lem_inst` (`sn-article.tex:1238`),
  `0 < S` is stated explicitly alongside `λ ≥ max{1, S^{-2}}`.
- **Corollary 1 (`sn-article.tex:629-637`)**: The proof sets `δ = 1 / T`, which is outside
  `(0, 1)` at `T = 1`. `corollary_expected_regret` and `corollary_expected_regret_cyclicNN`
  handle `T ≤ 1` directly from `0 ≤ R_T ≤ T` and apply `thm_regret` at `δ = 1 / T` for `2 ≤ T`.

## Verification

Verified under Lean `v4.36.0` (`warningAsError = true`):
- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system 'Papers.arxiv_2601_02870'`
- `lake exe axioms --module 'Papers.arxiv_2601_02870'`
