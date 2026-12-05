# Grokking or Glitching? How Low-Precision Drives Slingshot Loss Spikes (`arXiv:2605.06152v5`)

Lean 4 formalization of the mathematical theory, definitions, lemmas, propositions, and theorems
from *"Grokking or Glitching? How Low-Precision Drives Slingshot Loss Spikes"*
(`arXiv:2605.06152v5`) by Hanqing Liu, Jianjun Cao, Yuanze Li, and Zijian Zhou.

## Formalization Notes

### 1. Appendix C.4.3, Equation (75) (`my_nips.tex`, lines 1675–1682, `arXiv:2605.06152v5`)

#### Statement in the preprint

In the proof that Label Smoothing prevents the parameter Hessian maximum eigenvalue from vanishing
(Appendix C.4.3, `my_nips.tex` lines 1675–1682), after establishing
$\lambda_{\max}(H_z) \ge \mathrm{tr}(H_z) / K = C_{\mathrm{LS}} / K > 0$ (Eq. (74)), the preprint
states (Eq. (75)):
$$\|G(\theta)\|_2 = \|J^\top H_z J\|_2 \ge \|J\|_2^2 \cdot \frac{C_{\mathrm{LS}}}{K} > 0,$$
and concludes Eq. (76) under the hypothesis that $\|J\|_2$ remains bounded away from zero.

#### Note

The inequality $\|J^\top H_z J\|_2 \ge \|J\|_2^2 \cdot \lambda_{\max}(H_z)$ (and hence
$\|J^\top H_z J\|_2 \ge \|J\|_2^2 \cdot C_{\mathrm{LS}} / K$) does not hold in general, even when
$\|J\|_2$ is strictly bounded away from zero or $J$ is invertible:

1. **Nullspace alignment ($G(\theta) = 0$ despite $\|J\|_2 > 0$)**: Because $H_z(\hat{y}) \mathbf{1} = 0$
   for every probability vector $\hat{y}$, if the column space of $J$ lies in $\mathrm{span}(\mathbf{1})$
   then $G(\theta) = J^\top H_z J = 0$ identically. Concretely, for $K = 2$, $d = 2$, $\alpha = 1/10$,
   $r = 0$, the smooth affine network $z(\theta) = J\theta + b$ with
   $J = \begin{pmatrix} 1 & 0 \\ 1 & 0 \end{pmatrix}$ and $b = (\log 9, 0)$ achieves
   $\mathrm{softmax}(z(0)) = y^{\mathrm{LS}} = (9/10, 1/10)$ and $\|J\|_2^2 = 2 > 0$, yet
   $G(0) = 0$ and $\lambda_{\max}(G(0)) = 0 < 2 \cdot C_{\mathrm{LS}} / 2 = 9/50$.
2. **Failure even for invertible symmetric positive-definite $J$**: For $K = 2$, $d = 2$,
   $\alpha = 1/10$, $r = 0$, the invertible SPD matrix
   $J = \frac{1}{2}\begin{pmatrix} 11 & 9 \\ 9 & 11 \end{pmatrix}$ has $\det J = 10 > 0$ and
   largest singular value $\|J\|_2 = 10$ (attained along $(1/\sqrt{2}, 1/\sqrt{2})^\top \in \ker H_z$),
   while on the centered subspace $\{w : \sum_k w_k = 0\}$ its singular value is $1$. Thus
   $G(\theta) = J^\top H_z(y^{\mathrm{LS}}) J = H_z(y^{\mathrm{LS}})$ satisfies
   $\lambda_{\max}(G(\theta)) \le 9/50 < 9 = \|J\|_2^2 \cdot C_{\mathrm{LS}} / 2$.

#### Formalized counterexamples and adjusted formulation

Both counterexamples and the repaired lower bounds are formalized in
`Papers/arxiv_2605_06152/LabelSmoothing.lean`:

- **Counterexamples**:
  - `Papers.arxiv_2605_06152.counterexample_labelSmooth_gn_eq_zero`
  - `Papers.arxiv_2605_06152.counterexample_labelSmooth_gn_invertible`
- **Amended hypothesis and theorems**: Replacing the upper spectral norm condition on $J$ by a
  lower bound $\sigma > 0$ on the minimum singular value of $J^\top$ restricted to the centered
  logit subspace $\{w \in \mathbb{R}^K : \sum_{k=1}^K w_k = 0\}$,
  $$\forall w \in \mathbb{R}^K,\quad \sum_{k=1}^K w_k = 0 \implies \sigma^2 \|w\|_2^2 \le \|J^\top w\|_2^2,$$
  yields the sharp inequality $\lambda_{\max}(J^\top H_z(\hat{y}) J) \ge \sigma^2 \lambda_{\max}(H_z(\hat{y})) \ge \sigma^2 \mathrm{tr}(H_z(\hat{y})) / K$,
  and therefore asymptotic non-vanishing of the full parameter Hessian $\lambda_{\max}(H_\theta^{(t)})$
  for both matrix trajectories and $C^2$ networks:
  - `Papers.arxiv_2605_06152.maxEig_gaussNewtonHessian_ge_of_minSingVal`
  - `Papers.arxiv_2605_06152.maxEig_gaussNewtonHessian_labelSmoothTarget_ge`
  - `Papers.arxiv_2605_06152.eventually_maxEig_paramHessian_labelSmooth_ge`
  - `Papers.arxiv_2605_06152.not_tendsto_maxEig_paramHessian_zero_of_labelSmooth`
  - `Papers.arxiv_2605_06152.eventually_hessian_maxEig_ge_of_labelSmooth`
  - `Papers.arxiv_2605_06152.not_tendsto_hessian_maxEig_zero_of_labelSmooth`

### 2. Section 3.2, Theorem 3.4 (`thm:weight_drift`) — Exact-NC1 and deterministic class-balanced batch convention

In the preprint, Theorem 3.4 is phrased for a model in an "approximate NC state" using expectation
notation $\mathbb{E}_{\mathcal{B}}[\Delta \bm{W}_G] = -\frac{\eta \epsilon}{K} \bm{\mu}_G$, while
the derivation in Appendix C.1.5 evaluates the exact average over a class-balanced batch of size
$B = K m$ under exact NC1 ($\bm{h}_{r,i} = \bm{\mu}_r$) and uniform per-sample residual probability
mass $\epsilon_i = \epsilon$.

In `Papers/arxiv_2605_06152/NeuralCollapse.lean`, these implicit conventions are made explicit:

- `Papers.arxiv_2605_06152.thm_weight_drift` formalizes the deterministic class-balanced batch
  average over `Fin K × Fin m` (`[NeZero m]`, i.e., $m \ge 1$ samples per class) with exact NC1
  ($\bm{h}_{r,i} = \bm{\mu}_r$) and uniform residual mass `∀ r, residualMass (yHat r) r = ε`,
  proving that the mean-reduced gradient descent update to `globalMean W` equals
  `-(η * ε / K) • globalMean μ`.
- `Papers.arxiv_2605_06152.thm_weight_drift_of_isDriftedNCState` instantiates `thm_weight_drift`
  under `IsDriftedNCState W μ wStar rStar` (`2 ≤ K`) with Softmax Collapse probabilities `scProb`,
  deriving the uniform closed-form ETF residual mass
  `ε = (K - 1) * exp(-(K / (K - 1)) * (wStar * rStar))` (`nc_residualMass_eq`). All hypotheses are
  jointly witnessed in `Papers.arxiv_2605_06152.neuralCollapse_nonvacuity_fin3`.

### 3. Section 3.2, Theorem 3.7 (`thm:nfc`) — Fixed-$(\eta, \epsilon)$ linear recurrence and non-degeneracy (`nfiDomMode ≠ 0`)

In the preprint, Theorem 3.7 considers the regime where the variation of $\epsilon$ is negligible
compared to the parameter dynamics ($|\dot{\epsilon}| \ll \frac{d}{dt}\|\bm{W}_G\|$), and
Appendix C.3.2 models the coupled evolution of $(\bm{W}_G^{(t)}, \bm{\mu}_G^{(t)})$ as a
constant-coefficient linear dynamical system under the Unconstrained Feature Model (UFM)
perspective noted in Section 5 (*Limitations*).

In `Papers/arxiv_2605_06152/InflationDynamics.lean`, these modeling and non-degeneracy conditions
are made explicit:

- **Fixed-$(\eta, \epsilon)$ coupled linear recurrence**: `Papers.arxiv_2605_06152.nfiTrajectory`
  iterates the constant-coefficient step `nfiStep`
  ($W_G^{(t+1)} = W_G^{(t)} - \frac{\eta \epsilon}{K} \mu_G^{(t)}$,
  $\mu_G^{(t+1)} = \mu_G^{(t)} - \eta \epsilon W_G^{(t)}$), which is bridged for a single step to
  the class-balanced batch Softmax Collapse updates under `IsDriftedNCState` in
  `nfiStep_eq_batchUpdate_of_isDriftedNCState`. (The time-varying $\epsilon(t)$ growth dichotomy
  discussed in Section 4.1 is formalized separately via `accumulatedGrowth`,
  `accumulatedGrowth_inv_decay_le_pow`, and `one_add_log_div_pow_le_rpow`.)
- **Explicit non-degeneracy (`nfiDomMode K init ≠ 0`)**: The rescaled norm convergence theorems
  `thm_nfc_weight_norm_growth` and `thm_nfc_feature_norm_growth` hold for every initial state
  `init : E × E`, yielding limits `‖nfiDomMode K init‖ / √K` and `‖nfiDomMode K init‖`, where
  `nfiDomMode K init = (1/2) • (μ_G^(0) - √K • W_G^(0))` is the dominant eigenmode projection. To
  exclude the degenerate invariant subspace where `init` lies purely in the subdominant parallel
  eigenspace ($\mu_G^{(0)} = \sqrt{K} W_G^{(0)}$, in which the dominant mode vanishes),
  `thm_nfc_antiparallel_alignment`, `tendsto_nfiTrajectory_norm_ratio`,
  `tendsto_nfiTrajectory_fst_norm_atTop`, `tendsto_nfiTrajectory_snd_norm_atTop`, and
  `tendsto_common_logit_atBot` explicitly assume `nfiDomMode K init ≠ 0`. This condition holds
  automatically whenever $W_G^{(0)} = 0$ and $\mu_G^{(0)} \ne 0$ (`nfiDomMode_zero_fst_ne_zero`),
  as witnessed in `Papers.arxiv_2605_06152.witness_thm_nfc_euclidean3`.

## Source & Attribution

- **Title**: *Grokking or Glitching? How Low-Precision Drives Slingshot Loss Spikes*
- **Author(s)**: Hanqing Liu, Jianjun Cao, Yuanze Li, Zijian Zhou
- **Copyright**: Copyright © 2026 Hanqing Liu, Jianjun Cao, Yuanze Li, Zijian Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.06152 (`arXiv:2605.06152v5`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every mathematical definition, theorem, proposition, lemma, and proof derivation in the compiled
paper (`arXiv:2605.06152v5`) is formalized under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external megatheorem axioms.
Empirical training benchmarks (Sections 4.1–4.3 and Appendices B and D on modular arithmetic,
CIFAR-10, and FineWeb) are experimental observations; all mathematical formulas, threshold
identities, dynamical analyses, and quantitative estimates accompanying those sections are
formalized.

One inequality in the Appendix C.4.3 Label Smoothing proof (`my_nips.tex` line 1677, Eq. (75))
requires a stronger Jacobian conditioning hypothesis than stated in the preprint; see
`## Formalization Notes` for the exact location, compiling counterexamples, and amended theorems.

## Section-to-Module Mapping

| Paper Section / Result (`arXiv:2605.06152v5`) | Lean Module | Primary Declarations |
|:--- |:--- |:--- |
| **Section 3.1**: Definition 3.1 (Absorption Error), Eq. (1) (Log-Sum-Exp trick), Definition 3.2 (Softmax Collapse), Eq. (2), `float32`/`float64` thresholds, first-order Cross-Entropy Fréchet calculus, Sections 4.1–4.2 & Appendix A.1.4 (Eq. (11)) mitigations | `Papers/arxiv_2605_06152/FloatingPointSoftmax.lean` | `float32Precision`, `machineEps_float32_bounds`, `binary64MachineEps_bounds`, `IsAbsorptionError`, `truncBinade`, `truncBinade_one_add_eq_one_of_lt`, `logitMarginThreshold`, `exp_sub_lt_machineEps_iff`, `exp_sub_le_unitRoundoff_iff`, `underflowBitShift_float32`, `rnLogSumExp_eq_of_residualMass_le`, `truncLogSumExp_eq_of_residualMass_lt`, `foldl_round_add_eq_one`, `crossEntropyLoss`, `hasFDerivAt_logSumExp`, `hasFDerivAt_crossEntropyLoss`, `fderiv_crossEntropyLoss_oneHot_single`, `scLoss_eq_zero`, `scLogitGrad_self`, `sum_scLogitGrad_eq_residualMass`, `zeroSumProj`, `adamEffLR_le_div`, `adamStep_spike_example_bounds` |
| **Sections 3.1–3.2 & Appendices A.1.3, A.4, C.1–C.3.1, C.3.3**: Definition 3.3 (Neural Collapse), Theorem 3.4 (`thm:weight_drift`), Definition 3.5 ($\text{NC3}'$), Proposition 3.6 (`thm:nfc_force`), Lemma C.1 (`lemma:orthogonality`), Eqs. (3)–(5), (9)–(10), (12), (13)–(37), (50)–(53) | `Papers/arxiv_2605_06152/NeuralCollapse.lean` | `hasFDerivAt_crossEntropyLoss_weights`, `hasFDerivAt_crossEntropyLoss_bias`, `hasFDerivAt_crossEntropyLoss_feature`, `norm_exactWeightGrad_eq_abs_exactBiasGrad_mul_norm`, `sum_exactWeightGrad_eq_zero`, `sum_scWeightGrad_eq_residualMass_smul`, `IsSimplexETF`, `lemma_orthogonality`, `isSimplexETF_centeredVec_of_pairwise_orthogonal`, `IsDriftedNCState`, `nc_residualMass_eq`, `thm_weight_drift`, `orthProj_eq_starProjection`, `thm_nfc_force`, `logit_decomposition_eq`, `neuralCollapse_nonvacuity_fin3` |
| **Section 3.2, Section 4.1 & Appendices A.4, C.3.2–C.3.3**: Theorem 3.7 (`thm:nfc`: Numerical Feature Inflation), Eqs. (6)–(8), (12), (38)–(49), (54) (coupled dynamics, spectral decomposition, $\cos(\angle(W_G^{(t)}, \mu_G^{(t)})) \to -1$, feature condensation, fast-decaying $\epsilon(t)$ bounds) | `Papers/arxiv_2605_06152/InflationDynamics.lean` | `nfiStep`, `nfiStep_eq_batchUpdate_of_isDriftedNCState`, `nfiTrajectory`, `nfiLambdaPos`, `nfiLambdaNeg`, `nfiTrajectory_fst_eq`, `nfiTrajectory_snd_eq`, `thm_nfc_weight_norm_growth`, `thm_nfc_feature_norm_growth`, `tendsto_nfiTrajectory_norm_ratio`, `thm_nfc_antiparallel_alignment`, `tendsto_common_logit_atBot`, `tendsto_cos_angle_feature_condensation`, `accumulatedGrowth_inv_decay_le_pow`, `one_add_log_div_pow_le_rpow`, `witness_thm_nfc_euclidean3` |
| **Appendix C.4**: Eqs. (55)–(56) (second-order Fréchet calculus for `Finset.univ.softmax` and `crossEntropyLoss`, Gauss-Newton + residual parameter Hessian decomposition) | `Papers/arxiv_2605_06152/CrossEntropyCalculus.lean` | `logitHessian`, `gaussNewtonHessian`, `residualHessian`, `paramHessian`, `jacobianMatrix`, `hessianMatrix`, `hessianMatrix_isHermitian_of_contDiffAt`, `hasFDerivAt_softmax`, `hessianMatrix_crossEntropyLoss`, `hessianMatrix_crossEntropyLoss_comp_eq_paramHessian` |
| **Appendix A.2.1 & Appendix C.4.1–C.4.2**: Theorem A.1 (`thm:vanishing_hessian`), Eqs. (56)–(65) (canonical maximum eigenvalue `maxEig`, PSD logit/Gauss-Newton Hessians, vanishing Hessian under hard one-hot targets for matrix trajectories and $C^2$ networks) | `Papers/arxiv_2605_06152/HessianSpectrum.lean` | `maxEig`, `rayleighQuotient_le_maxEig`, `exists_unit_eigenvector_maxEig`, `trace_div_le_maxEig`, `logitHessian_posSemidef`, `gaussNewtonHessian_posSemidef`, `trace_logitHessian_eq_one_sub_sum_sq`, `maxEig_logitHessian_le_one_sub_sum_sq`, `thm_vanishing_hessian`, `thm_vanishing_hessian_of_contDiff`, `witness_vanishing_hessian_linear` |
| **Appendix C.4.3 (`app:ls`)**: Definition C.2 (Label Smoothing), Eqs. (66)–(76) (positive limiting trace $C_{\mathrm{LS}} > 0$, Eq. (75) counterexamples, repaired centered-subspace minimum singular value lower bounds for matrix trajectories and $C^2$ networks) | `Papers/arxiv_2605_06152/LabelSmoothing.lean` | `labelSmoothTarget`, `labelSmoothConst`, `labelSmoothConst_pos`, `trace_logitHessian_labelSmoothTarget`, `maxEig_logitHessian_labelSmoothTarget_ge`, `counterexample_labelSmooth_gn_eq_zero`, `counterexample_labelSmooth_gn_invertible`, `maxEig_gaussNewtonHessian_ge_of_minSingVal`, `eventually_maxEig_paramHessian_labelSmooth_ge`, `not_tendsto_maxEig_paramHessian_zero_of_labelSmooth`, `eventually_hessian_maxEig_ge_of_labelSmooth`, `not_tendsto_hessian_maxEig_zero_of_labelSmooth`, `witness_labelSmooth_hessian_linear` |
