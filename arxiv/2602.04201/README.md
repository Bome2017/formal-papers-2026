# Formalization of Tong–Chen (`arXiv:2602.04201v1`)

Lean 4 formalization of the theoretical results, operator architectures, stability estimates, and approximation theorems from:

> Yanjie Tong and Peng Chen, *"From Sparse Sensors to Continuous Fields: STRIDE for Spatiotemporal Reconstruction"*, `arXiv:2602.04201v1` (2026).

## Formalization Notes

The notes below record formalization notes regarding mathematical gaps encountered when translating Yanjie Tong and Peng Chen, *From Sparse Sensors to Continuous Fields: STRIDE for Spatiotemporal Reconstruction* (`arXiv:2602.04201v1`), into Lean 4.

### Appendix A.2 (`\label{sec:proof-theorem}`, `templateArxiv.tex`, lines 718–733): Unextended Latent Domain in the Proof of Theorem 3.4

#### Note

In Appendix A.2, the proof of Theorem 3.4 factors the ground-truth reconstruction operator on $Y \times \Omega$ as $T(\boldsymbol{y})(\boldsymbol{\xi}) = D(\boldsymbol{\xi}, H(\boldsymbol{y}))$, where $H : Y \to Z$ is continuous and $D : \Omega \times Z \to \mathbb{R}^{d_x}$ is continuous on the compact latent image $Z = E(\mathcal{A}_X) \subset \mathbb{R}^{d_z}$ with $d_z > 2 \dim_B(\mathcal{A}_X)$. In the neural approximation step (lines 718–733), the proof selects networks $\mathcal{G} : Y \to \mathbb{R}^{d_z}$ and $\mathcal{F} : \Omega \times \mathbb{R}^{d_z} \to \mathbb{R}^{d_x}$ satisfying:
\[
  \sup_{\boldsymbol{y} \in Y} \|H(\boldsymbol{y}) - \mathcal{G}(\boldsymbol{y})\| \le \delta
  \qquad\text{and}\qquad
  \sup_{\boldsymbol{\xi} \in \Omega,\, \boldsymbol{z} \in Z} \|D(\boldsymbol{\xi}, \boldsymbol{z}) - \mathcal{F}(\boldsymbol{\xi}, \boldsymbol{z})\| \le \frac{\varepsilon}{2},
\]
and then decomposes the error via the triangle inequality
\[
  \|D(\boldsymbol{\xi}, H(\boldsymbol{y})) - \mathcal{F}(\boldsymbol{\xi}, \mathcal{G}(\boldsymbol{y}))\|
  \le \|D(\boldsymbol{\xi}, H(\boldsymbol{y})) - D(\boldsymbol{\xi}, \mathcal{G}(\boldsymbol{y}))\|
    + \|D(\boldsymbol{\xi}, \mathcal{G}(\boldsymbol{y})) - \mathcal{F}(\boldsymbol{\xi}, \mathcal{G}(\boldsymbol{y}))\|
  \le \omega_D(\delta) + \frac{\varepsilon}{2}.
\]

Two issues arise unless $D$ and the decoder approximation domain are extended beyond $Z$:

1. The encoder approximation $\mathcal{G}(\boldsymbol{y}) \in \mathbb{R}^{d_z}$ lies within Euclidean distance $\delta$ of $Z$, but need not belong to $Z$ itself; thus $D(\boldsymbol{\xi}, \mathcal{G}(\boldsymbol{y}))$ is undefined unless $D$ is extended from $\Omega \times Z$ to a neighborhood of $\Omega \times Z$.
2. Even if $D$ is extended continuously to $\Omega \times \mathbb{R}^{d_z}$ (e.g., via Tietze extension), bounding $\|\mathcal{F} - D\| \le \varepsilon / 2$ only on $\Omega \times Z$ does not control $\|\mathcal{F}(\boldsymbol{\xi}, \mathcal{G}(\boldsymbol{y})) - D(\boldsymbol{\xi}, \mathcal{G}(\boldsymbol{y}))\|$ at perturbed latent vectors $\mathcal{G}(\boldsymbol{y}) \notin Z$.

#### Compiling counterexample

The theorem `Papers.arxiv_2602_04201.appendixA2_unextended_latent_counterexample` in `Papers/arxiv_2602_04201/DissipativeModel.lean` constructs an explicit counterexample on the infinite-dimensional Banach space $X = C([0, 1], \mathbb{R}^1)$ (`UnitIntervalFieldSpace`) with compact spatial domain $\Omega = [0, 1] \subset \mathbb{R}^1$, compact invariant set $\mathcal{A} = \{(0, 0)\}$, lag $k = 0$, $d_z = 1 > 2 \overline{\dim}_{\mathrm{B}}(\mathcal{A}_X) = 0$, injective projection $E : X \to_L \mathbb{R}^1$, $Z = \{0\}$, exact maps $H \equiv 0$ and $D \equiv 0$ (whose constant extension $D_{\mathrm{ext}} \equiv 0$ has modulus $\omega_D \equiv 0$), and explicit `Real.sigmoid`-activated single-hidden-layer neural networks `counterexampleEncoderNet` ($\mathcal{G}$) and `counterexampleDecoderNet` ($\mathcal{F}$). For any $\varepsilon > 0$ and $\delta > 0$, all standing and local hypotheses of Theorem 3.4 and both unextended approximation inequalities
\[
  \forall \boldsymbol{y} \in Y,\ \|H(\boldsymbol{y}) - \mathcal{G}(\boldsymbol{y})\| \le \delta
  \qquad\text{and}\qquad
  \forall \boldsymbol{\xi} \in \Omega,\ \forall \boldsymbol{z} \in Z,\ \|D(\boldsymbol{\xi}, \boldsymbol{z}) - \mathcal{F}(\boldsymbol{\xi}, \boldsymbol{z})\| \le \frac{\varepsilon}{2}
\]
hold simultaneously, while $\|T(\boldsymbol{y})(\boldsymbol{\xi}_0) - \mathcal{F}(\boldsymbol{\xi}_0, \mathcal{G}(\boldsymbol{y}))\| = \varepsilon + 1 > \varepsilon$.

#### Mathematical repair formalized in Lean 4

In `Papers/arxiv_2602_04201/Approximation.lean` (`exists_continuous_extension_and_delta_concat`, `exists_stride_feedforward_approx`, `operator_factorization_and_approx`), the proof repairs both gaps faithfully by:

1. Extending $D$ continuously via coordinatewise Tietze extension (`exists_continuous_extension_euclideanSpace`) from the compact set $\Omega_{\mathrm{set}} \times Z$ to a globally continuous map $D_{\mathrm{ext}} : \mathbb{R}^{d_\xi + d_z} \to \mathbb{R}^{d_x}$.
2. Forming the compact unit-thickened latent neighborhood $Z_{\mathrm{thick}} := Z + \overline{B}(0, 1) \subset \mathbb{R}^{d_z}$ (`thickenedLatentSet`, compact via `IsCompact.add`) and choosing $\delta \in (0, 1]$ from uniform continuity of $D_{\mathrm{ext}}$ on the compact set $\Omega_{\mathrm{set}} \times Z_{\mathrm{thick}}$ at tolerance $\varepsilon / 3$.
3. Approximating $H$ within $\delta \le 1$ on $Y$ (which ensures $\mathcal{G}(Y) \subseteq Z_{\mathrm{thick}}$) and approximating $D_{\mathrm{ext}}$ within $\varepsilon / 3$ on all of $\Omega_{\mathrm{set}} \times Z_{\mathrm{thick}}$, yielding uniform reconstruction error at most $\frac{2}{3}\varepsilon < \varepsilon$.

## Source & Attribution

- **Title**: *From Sparse Sensors to Continuous Fields: STRIDE for Spatiotemporal Reconstruction*
- **Author(s)**: Yanjie Tong, Peng Chen
- **Copyright**: Copyright © 2026 Yanjie Tong, Peng Chen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.04201 (`arXiv:2602.04201v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Coverage

- **Theoretical coverage**: All mathematical definitions, observation models, architectural definitions (recurrent window encoder, `NeuralNetwork.LstmCell` specialization, SIREN / FiLM-modulated SIREN, FMMNN / shift-modulated FMMNN with trainable vs. total parameter counts, Fourier spatial encoding, channel normalization, empirical MSE loss, relative $\ell_2$ and Frobenius evaluation metrics), Assumptions 3.1–3.2, Lemma 3.3, Theorem 3.4, Appendix A.1–A.2, and Remark A.1 are formalized faithfully. Theorem 3.4 incorporates the latent-neighborhood Tietze extension repair detailed in `## Formalization Notes`, and the full framework is instantiated jointly on a non-degenerate infinite-dimensional dissipative system on $C([0, 1], \mathbb{R}^1)$.
- **Experimental benchmarks out of scope**: The numerical PDE experiments, Bayesian hyperparameter search ranges, GPU runtime benchmarks, and empirical ablation figures/tables in Section 4 and Appendix B (Kuramoto–Sivashinsky, Flow Around an Obstacle, Shallow Water Equations, and Seismic Wave Propagation) are empirical evaluations outside the scope of this formalization.

## Module Map

### Supporting `PaperLib` Theory

- [`PaperLib/Topology/MetricSpace/ManeProjection.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Topology/MetricSpace/ManeProjection.lean):
  - Lipschitz non-increase and difference-set bound $\overline{\dim}_{\mathrm{B}}(A - A) \le 2\overline{\dim}_{\mathrm{B}}(A)$ for upper box-counting dimension (`LipschitzOnWith.upperBoxDim_image_le`, `Metric.upperBoxDim_sub_le_two_mul`, `Metric.realUpperBoxDim_sub_le_two_mul`).
  - Exact upper box-counting dimension of $[0, 1]^m$ and Euclidean closed balls $\overline{B}(c, r)$ ($r > 0$), plus the empty-interior criterion (`Metric.upperBoxDim_pi_Icc_zero_one`, `Metric.upperBoxDim_closedBall_euclideanSpace`, `Metric.interior_eq_empty_of_upperBoxDim_lt`).
  - Mañé's projection theorem in arbitrary real normed spaces via rank-1 Hahn–Banach perturbations and the Baire category theorem (`Metric.dense_injOn_continuousLinearMap_of_upperBoxDim_sub_lt`, `Metric.dense_injOn_continuousLinearMap_of_two_mul_upperBoxDim_lt`, `Metric.exists_continuousLinearMap_injOn_of_two_mul_upperBoxDim_lt`, `Metric.exists_continuousLinearMap_injOn_of_two_mul_realUpperBoxDim_lt`), plus $m = 0$ and $S^1$ ($m = 1$) sharpness obstructions.

### Paper Modules (`Papers.arxiv_2602_04201`)

- [`Papers/arxiv_2602_04201.lean`](Papers/arxiv_2602_04201/): Top-level export module re-exporting all five paper modules.
- [`Defs.lean`](Papers/arxiv_2602_04201/Defs.lean): Augmented $\ell^1$ parameter-state space `AugmentedState`, sampled semiflow map `sampledDiscreteMap`, invariant family `IsForwardInvariantFamily`, isometric window stacking `windowStack`, linear point-sensor operator `pointSensorMap`, delay map `forwardDelayMap` and trajectory-window identity, `HasFiniteDimComplexity` (Assumption 3.1), `StableDelayObservability` (Assumption 3.2), ground-truth reconstruction operator `reconstructOp` ($T$), and two-stage STRIDE map `strideEval`.
- [`Architecture.lean`](Papers/arxiv_2602_04201/Architecture.lean): Sections 2.2–2.4 and 4.2–4.3 formalization including zero-padded early sequences `zeroPaddedObs`, autoregressive recurrent encoders `recurrentWindowEncoder` and `lstmWindowEncoder` (`NeuralNetwork.LstmCell`), standard and FiLM-modulated SIREN (`SirenArch`, `ModulatedSirenArch`), standard and shift-modulated FMMNN (`FmmnnArch`, `ModulatedFmmnnArch`, trainable vs. total parameter counts, and non-triviality check), `fourierSpatialEncode` (smoothness, injectivity, and Pythagorean norm identity), `channelNormalize`/`channelDenormalize`, `empiricalMseLoss`, `meanRelativeL2Error`, and `relativeFrobeniusError`.
- [`Stability.lean`](Papers/arxiv_2602_04201/Stability.lean): Bi-Lipschitz equivalence and box-dimension invariance on $Y = \Phi_k(\mathcal{A})$, Lemma 3.3 continuity and quantitative Lipschitz bounds (`continuousOn_reconstructOp`, `norm_reconstructOp_sub_le`, `ciSup_norm_reconstructOp_sub_le`), Remark A.1(i) modulus-of-continuity stability (`HasInverseModulusObservability`, `norm_reconstructOp_sub_le_of_modulus`), and Remark A.1(ii) intrinsic ambiguity `delayAmbiguity` ($\alpha(\varepsilon)$) with the midpoint minimax error floor $\frac{1}{2} c_{\mathrm{ev}} \alpha(2\delta)$ (`not_exists_estimator_lt_delayAmbiguity_floor`).
- [`Approximation.lean`](Papers/arxiv_2602_04201/Approximation.lean): Exact continuous Mañé–STRIDE factorization (`exists_stride_exact_factorization`, `exists_stride_exact_factorization_continuous`), spatial-latent homeomorphism `spatialLatentConcat`, unit-thickened compact latent neighborhood `thickenedLatentSet` ($Z + \overline{B}(0, 1)$) with Tietze extension and uniform modulus (`exists_continuous_extension_and_delta_concat`), and Theorem 3.4 uniform approximation by single-hidden-layer feedforward networks (`exists_stride_feedforward_approx`, `exists_stride_sigmoid_feedforward_approx`, `operator_factorization_and_approx`).
- [`DissipativeModel.lean`](Papers/arxiv_2602_04201/DissipativeModel.lean): Infinite-dimensional Banach space $C([0, 1], \mathbb{R}^1)$ (`not_finiteDimensional_continuousMap_unitInterval`), compiling genuine-carrier counterexample for the unextended latent domain in Appendix A.2 (`appendixA2_unextended_latent_counterexample`), and joint non-vacuity witness for parametric dissipative dynamics (`infiniteDim_dissipative_parametric_nonvacuity`).
- `## Formalization Notes`: Mathematical note, compiling counterexample reference, and Tietze-extension repair for Appendix A.2.
