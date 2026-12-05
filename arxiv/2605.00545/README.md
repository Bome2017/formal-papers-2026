# Beyond Continuity: Simulation-free Reconstruction of Discrete Branching Dynamics from Single-cell Snapshots (`arXiv:2605.00545v1`)

Lean 4 formalization of the mathematical theory in *Beyond Continuity: Simulation-free Reconstruction of Discrete Branching Dynamics from Single-cell Snapshots* (`arXiv:2605.00545v1`), exported via `Papers/arxiv_2605_00545.lean` inside `namespace Papers.arxiv_2605_00545`.

## Formalization Notes

Read against `camera_ready.tex` (`arXiv:2605.00545v1`, *Beyond Continuity: Simulation-free Reconstruction of Discrete Branching Dynamics from Single-cell Snapshots* by Junda Ying, Yuxuan Wang, Bowen Yang, Peijie Zhou, and Lei Zhang). Each entry below records a compiled formula or theorem statement in `arXiv:2605.00545v1` that does not hold as printed under the paper's standing assumptions, together with the formalized counterexample and amended statement in `namespace Papers.arxiv_2605_00545` under standard Lean axioms.

---

### 1. Missing time factor $t$ in the BBM weighted Gaussian covariance (Section 4.5, line 516)

- **Source location**: `camera_ready.tex`, Section 4.5, line 516 (`arXiv:2605.00545v1`).
- **Printed statement**: States that the density $\rho_t(\bm{x}) = e^{rt}\mathcal{N}(\bm{x}\mid \bm{0}, \nu^2 \mathrm{I})$ solves the branching Brownian motion (BBM) evolution equation $\partial_t \rho_t = \frac{\nu^2}{2}\Delta_{\bm{x}}\rho_t + r\rho_t$ (`Eq. \label{BBM eqn}`, line 333).
- **Note**: Because the covariance $\nu^2 \mathrm{I}$ is independent of $t$, $\partial_t \rho_t(\bm{0}) = r\rho_t(\bm{0})$ while $\frac{\nu^2}{2}\Delta_{\bm{x}}\rho_t(\bm{0}) = -\frac{d}{2}\rho_t(\bm{0}) \neq 0$ for $\nu > 0$ and $d \ge 1$. The heat-kernel covariance is $\nu^2 t\,\mathrm{I}$.
- **Formalized counterexample**: `Papers.arxiv_2605_00545.not_satisfiesBBMEvolutionAt_time_invariant_variance` (and general $d \ge 1$ form `Papers.arxiv_2605_00545.not_satisfiesBBMEvolutionAt_bbmTimeInvariantGaussianDensity`) in `Papers/arxiv_2605_00545/Marginalization.lean`, disproving `SatisfiesBBMEvolutionAt` at $(t, \bm{x}) = (1, \bm{0})$ for $d = 1$, $\nu = 1$, $q = 0$.
- **Formalization**: `Papers.arxiv_2605_00545.bbmHeatDensity_satisfiesBBMEvolutionAt` in `Papers/arxiv_2605_00545/Marginalization.lean`, proving that $\rho_t(\bm{x}) = e^{rt}\mathcal{N}(\bm{x}\mid \bm{x}_0, \nu^2 t\,\mathrm{I})$ satisfies `SatisfiesBBMEvolutionAt` for all $t > 0$ and $\nu > 0$.

---

### 2. Missing factor $2$ in the Poisson–Brownian bridge probability-flow ODE velocity denominator (Section 4.5 Eq. `\label{PB-bridge conditional}`, line 531; Section 5 Algorithm 1, line 631)

- **Source location**: `camera_ready.tex`, Section 4.5 Eq. `\label{PB-bridge conditional}` (line 531) and Section 5 Algorithm 1 (`\label{alg:USB-training}`, line 631) (`arXiv:2605.00545v1`).
- **Printed statement**: Gives the conditional probability-flow ODE velocity of the Poisson–Brownian bridge (`Eq. \label{PB-bridge}`, $\eta_t = (1-t)\bm{x}_0 + t\bm{x}_1$, $\sigma_t = \nu\sqrt{t(1-t)}$) as
  $$\bm{u}^{\circ}_t(\bm{x}\mid \bm{z}) = \frac{1 - 2t}{t(1 - t)}(\bm{x} - \bm{\eta}_t) + (\bm{x}_1 - \bm{x}_0).$$
- **Note**: By Proposition 4.2 (`\label{prop:CGMP}`, `Eq. \label{CGMP conditional}`, lines 445–456), the Gaussian probability-flow velocity has radial coefficient $\frac{\dot{\sigma}_t}{\sigma_t}$. Differentiating $\sigma_t = \nu\sqrt{t(1-t)}$ gives $\frac{\dot{\sigma}_t}{\sigma_t} = \frac{1 - 2t}{2t(1 - t)}$ (equivalently, subtracting $\frac{\nu^2}{2}\bm{s}_t = -\frac{\bm{x} - \bm{\eta}_t}{2t(1-t)}$ from the forward Brownian-bridge SDE drift $\frac{\bm{x}_1 - \bm{x}}{1 - t}$ in Section 4.5 Eq. `\label{PB-bridge}` (line 521) yields denominator $2t(1-t)$). Omitting the factor $2$ leaves a nonzero residual in the continuity equation $\partial_t \rho + \nabla_{\bm{x}} \cdot (\rho \bm{u}^{\circ}) = \rho g$ whenever $t \in (0, 1) \setminus \{1/2\}$.
- **Formalized counterexample**: `Papers.arxiv_2605_00545.not_satisfiesContinuitySourceAt_pbBridgePaperProbFlowDrift_quarter` (at $d = 1, \nu = 1, m_0 = m_1 = 1, \bm{x}_0 = \bm{x}_1 = \bm{0}, t = 1/4$) and general $t \neq 1/2$ form `Papers.arxiv_2605_00545.not_satisfiesContinuitySourceAt_pbBridgePaperProbFlowDrift` in `Papers/arxiv_2605_00545/PoissonBrownianBridge.lean`.
- **Formalization**: `Papers.arxiv_2605_00545.pbBridgeProbFlowDrift`, `Papers.arxiv_2605_00545.pbBridgeProbFlowDrift_eq_probFlowDrift`, and `Papers.arxiv_2605_00545.pbBridgeMeasureDensity_satisfiesContinuitySourceAt` in `Papers/arxiv_2605_00545/PoissonBrownianBridge.lean`, proving the continuity and Fokker–Planck equations on $(0, 1)$ with denominator $2t(1-t)$.

---

### 3. Truncated cosine threshold printed as $0$ instead of $\pi/2$ (Appendix B.3, line 1116)

- **Source location**: `camera_ready.tex`, Appendix B.3, line 1116 (`arXiv:2605.00545v1`).
- **Printed statement**: Writes $\overline{\cos}(x) = \cos(\min\{x, 0\})$ below Eq. `\label{supp:static WFR}` (whereas Section 3.2 line 288 defines $\overline{\cos}(x) = \cos(\min\{x, \frac{\pi}{2}\})$).
- **Note**: For every $x \ge 0$, $\min\{x, 0\} = 0$ and $\cos(\min\{x, 0\}) = 1$, which eliminates all spatial dependence from $\overline{\cos}(\|\bm{x} - \bm{y}\|_2 / (2\delta))$ and disagrees with $-\ln \overline{\cos}^2(\|\bm{x} - \bm{y}\|_2 / (2\delta))$ in the OET cost kernel (`Eq. \label{OET}`, lines 1118–1122).
- **Formalized counterexample**: `Papers.arxiv_2605_00545.cos_min_zero_eq_one` in `Papers/arxiv_2605_00545/SemiCoupling.lean`, proving $\cos(\min(x, 0)) = 1$ for all $x \ge 0$ (in contrast to `truncCos (Real.pi / 2) = 0` via `truncCos_eq_zero_iff`).
- **Formalization**: `Papers.arxiv_2605_00545.truncCos` ($\cos(\min(u, \pi/2))$) and `Papers.arxiv_2605_00545.ofReal_staticWfrSqValue_eq_oetValue` in `Papers/arxiv_2605_00545/SemiCoupling.lean`.

---

### 4. Omission of Lebesgue-singular marginal parts in OET-to-WFR semi-coupling reconstruction (Appendix B.3 Theorem B.1 `\label{thm:semi-coupling}`, lines 1125–1128)

- **Source location**: `camera_ready.tex`, Appendix B.3 Theorem B.1 (`\label{thm:semi-coupling}`, lines 1125–1128, citing Peng et al., 2026 (`\citep{wfr_fm}`)) (`arXiv:2605.00545v1`).
- **Printed statement**: States that if $\gamma^\star$ minimizes the OET objective (`Eq. \label{OET}`, line 1118) for finite measures $(\mu_0, \mu_1)$, then $\gamma_0^\star(\bm{x}, \bm{y}) = \frac{\mu_0(\bm{x})}{\pi_{0\#}\gamma^\star(\bm{x})}\gamma^\star(\bm{x}, \bm{y})$ and $\gamma_1^\star(\bm{x}, \bm{y}) = \frac{\mu_1(\bm{y})}{\pi_{1\#}\gamma^\star(\bm{y})}\gamma^\star(\bm{x}, \bm{y})$ form a minimizer of static WFR (`Eq. \label{static WFR}`, line 282; cf. `Eq. \label{supp:static WFR}`, line 1109), without assuming $\mu_0 \ll \pi_{0\#}\gamma^\star$ and $\mu_1 \ll \pi_{1\#}\gamma^\star$ or adding singular remainders.
- **Note**: Whenever all pairs $(\bm{x}, \bm{y}) \in \mathrm{supp}(\mu_0) \times \mathrm{supp}(\mu_1)$ lie at or beyond the cut locus $\|\bm{x} - \bm{y}\|_2 \ge \pi\delta$, the OET cost kernel equals $+\infty$ on $\mathrm{supp}(\mu_0) \times \mathrm{supp}(\mu_1)$, forcing the unique OET minimizer to be $\gamma^\star = 0$. The uncompleted Radon–Nikodym rescaling then produces $(\gamma_0^\star, \gamma_1^\star) = (0, 0)$, whose marginals vanish rather than matching $(\mu_0, \mu_1)$ (cf. Chizat et al., *Found. Comput. Math.* 2018, Theorem 2.7, which includes the Lebesgue-singular components $\mu_0^{\perp}, \mu_1^{\perp}$).
- **Formalized counterexample**: `Papers.arxiv_2605_00545.oetRescaled_not_isSemiCoupling_far_lebesgue` in `Papers/arxiv_2605_00545/SemiCoupling.lean`, constructing smooth-support Lebesgue-density measures $\mu_0 = \mathrm{volume}\vert_{[0, 1]}$ and $\mu_1 = \mathrm{volume}\vert_{[5, 6]}$ on $\mathbb{R}$ with $\delta = 1$ (separation $\ge 4 > \pi$), proving that $\gamma^\star = 0$ uniquely achieves `oetValue 1 μ₀ μ₁`, and proving `¬ MeasureTheory.IsSemiCoupling (oetRescaledFst μ₀ 0) (oetRescaledSnd μ₁ 0) μ₀ μ₁`.
- **Formalization**: `Papers.arxiv_2605_00545.isSemiCoupling_oetCompleted` and `Papers.arxiv_2605_00545.staticWfrFunctional_oetCompleted_eq_staticWfrSqValue` (unconditional optimal semi-coupling via Lebesgue-singular diagonal completion) together with `Papers.arxiv_2605_00545.isSemiCoupling_oetRescaled_of_ac` and `Papers.arxiv_2605_00545.staticWfrFunctional_oetRescaled_eq_staticWfrSqValue` (unmodified rescaling under $\mu_0 \ll \pi_{0\#}\gamma$ and $\mu_1 \ll \pi_{1\#}\gamma$) in `Papers/arxiv_2605_00545/SemiCoupling.lean`.

---

### 5. Single-Dirac WFR variational infimum above the cut locus $\|\bm{x}_0 - \bm{x}_1\|_2 > \pi\delta$ (Appendix E.1 Eq. `\label{Dirac WFR}`, line 1878, and line 1912)

- **Source location**: `camera_ready.tex`, Appendix E.1 Eq. `\label{Dirac WFR}` (lines 1876–1881) and Eq. (line 1912) (`arXiv:2605.00545v1`).
- **Printed statement**: Defines $\mathrm{WFR\text{-}DD}_{\delta}^2(m_0\delta_{\bm{x}_0}, m_1\delta_{\bm{x}_1})$ as the infimum of $\int_0^1 \frac{1}{2}(\|\dot{\bm{x}}(t)\|_2^2 + \delta^2 |\dot{m}(t)/m(t)|^2)m(t)\,\mathrm{d}t$ over single travelling-Dirac curves $(m(t), \bm{x}(t))$ with $m(0)=m_0, m(1)=m_1, \bm{x}(0)=\bm{x}_0, \bm{x}(1)=\bm{x}_1$ (`Eq. \label{Dirac WFR}`), and writes on line 1912 that this infimum equals $2\delta^2(m_0 + m_1 - 2\sqrt{m_0 m_1}\,\overline{\cos}(\|\bm{x}_0 - \bm{x}_1\|_2 / (2\delta)))$ without restricting $\|\bm{x}_0 - \bm{x}_1\|_2$.
- **Note**: Above the cut locus $\pi\delta < \|\bm{x}_0 - \bm{x}_1\|_2 < 2\pi\delta$, the measure-valued static WFR cost equals $2\delta^2(m_0 + m_1)$ ($\overline{\cos} = 0$) via two stationary spikes (pure mass destruction at $\bm{x}_0$ and creation at $\bm{x}_1$), which cannot be represented as a single positive Dirac curve $m(t)\delta_{\bm{x}(t)}$. Any positive $C^1$ single-Dirac curve satisfies the sharper cone lower bound with $\cos(\min(\|\bm{x}_0 - \bm{x}_1\|_2 / (2\delta), \pi)) < 0$, strictly exceeding $2\delta^2(m_0 + m_1)$.
- **Formalized counterexample**: `Papers.arxiv_2605_00545.staticWfr_lt_wfrDiracValue_above_cutLocus` in `Papers/arxiv_2605_00545/RuotTravellingDirac.lean` (backed by `Papers.arxiv_2605_00545.wfrKernel_dirac_le_wfrDiracAction` in `Papers/arxiv_2605_00545/TravellingDirac.lean`), proving at $d = 1, \delta = 1, m_0 = m_1 = 1, \bm{x}_0 = \bm{0}, \bm{x}_1 = 4\bm{e}_0$ ($\|\bm{x}_0 - \bm{x}_1\|_2 = 4 > \pi$) that the line-1912 formula equals $4$ while `wfrDiracValue 1 1 1 x₀ x₁ ≥ 4 - 4\cos 2 > 4$.
- **Formalization**: `Papers.arxiv_2605_00545.wfrDiracValue_eq_staticWfr_of_sub_cutLocus` in `Papers/arxiv_2605_00545/RuotTravellingDirac.lean` and `Papers.arxiv_2605_00545.travellingDirac_isOptimal_sub_cutLocus` in `Papers/arxiv_2605_00545/TravellingDirac.lean` (proving equality below the cut locus `dist x₀ x₁ < π * δ`), alongside `Papers.arxiv_2605_00545.staticWfrSqValue_smul_dirac` in `Papers/arxiv_2605_00545/TravellingDirac.lean` (unconditional equality for the full measure-valued static WFR cost).

## Source & Attribution

- **Title**: *Beyond Continuity: Simulation-free Reconstruction of Discrete Branching Dynamics from Single-cell Snapshots*
- **Author(s)**: Junda Ying, Yuxuan Wang, Bowen Yang, Peijie Zhou, Lei Zhang
- **Copyright**: Copyright © 2026 Junda Ying, Yuxuan Wang, Bowen Yang, Peijie Zhou, Lei Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.00545 (`arXiv:2605.00545v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical scope**: Covers all mathematical definitions, equations, propositions, theorems, limit reductions, and analytical derivations in Sections 3–6 and Appendices A, B.1–B.4, C.2, D.1–D.2, E.1–E.2, and F of `camera_ready.tex` (`arXiv:2605.00545v1`), including:
  - Fokker–Planck equations with growth source, probability-flow ODE equivalence, branching Brownian motion (BBM) mean-density evolution, KL path disintegration, and static Schrödinger bridge / regularized optimal transport (ROT) reductions (Sections 3.1–3.4, 4.1).
  - Posterior-weighted marginalization of conditional Fokker–Planck paths (Theorem 4.1 / Appendix A.1) and closed-form score, probability-flow velocity, and growth fields for unbalanced conditional Gaussian measure paths (Proposition 4.2 / Appendix A.2).
  - Unbalanced score matching (`usmLoss`), conditional unbalanced score matching (`cusmLoss`), special-case reductions (`ufmLoss`, `cufmLoss`, `csmLoss`, `fmLoss`, `cfmLoss`), constant-difference and Hilbert-gradient equality (Theorem 4.3 / Appendix A.3), and joint hypothesis instantiation on a bimodal unbalanced Gaussian mixture.
  - Binary-fission Legendre–Fenchel conjugate growth penalty $\Psi(g)$, second-order Taylor $o(g^3)$ quadratic matching $\delta = \nu / \sqrt{\lambda}$ with Wasserstein–Fisher–Rao (WFR), and the $\lambda \to 0^+$ no-growth limit (Section 3.4, Section 4.6, Appendix B.3, Appendix D.1).
  - Static WFR semi-couplings, Optimal Entropic Transport (OET) equivalence, and Lebesgue-completed semi-coupling reconstruction (Section 3.2, Section 4.6, Appendix B.3 Theorem B.1).
  - Canonical `MeasureTheory.wfrDist` bridge, Dirac–Dirac WFR cost, dynamic WFR and general RUOT travelling Dirac Euler–Lagrange ODEs, sub-cut-locus optimality, equal-mass quadratic dip, and polynomial / cosine / hyperbolic-cosine mass laws (Section 4.4 Table 1, Appendix D.2, Appendix E.1–E.2).
  - Poisson–Brownian bridge density, pinned Brownian bridge law, repaired probability-flow ODE drift, score-weighting cancellation, Gaussian reparameterization, Poisson-to-Binomial conditioning, and $L^2$ / weak-Dirac $N \to \infty$ limits (Section 4.5, Section 5 Algorithm 1, Appendix B.1, Appendix B.2).
  - Multi-time dynamic RUOT concatenation and subinterval minimizer equivalence (Proposition 5.1 / Appendix A.4), discrete-vs-continuous branching inference generator consistency, single-step simulation formulas, and empirical evaluation metrics (Section 5, Section 6, Appendix B.4, Appendix C.2, Appendix F).
- **Empirical / numerical boundary**: Empirical single-cell RNA-seq experiments, neural-network training runs, UMAP visualizations, benchmark tables, and practitioner heuristics in Section 6 and Appendices C, D.7, F, and G are numerical evaluations or qualitative guidance rather than mathematical theorems; the mathematical update rules and evaluation metrics (`eulerMaruyamaStep`, `continuousWeightStep`, `singleStepBranchingMeasure`, `relativeMassError`, `wassersteinEDist_one_normalized_and_rme_eq_zero_iff`) are formalized.

## Module Map

| Module | Contents | Source Sections |
|:--- |:--- |:--- |
| `Papers/arxiv_2605_00545/Defs.lean` | Spatial divergence, score, probability-flow drift, Fokker–Planck/continuity PDEs with growth source, BBM evolution equation, KL disintegration, static SB / ROT bridges | §3.1–3.4, §4.1 |
| `Papers/arxiv_2605_00545/Marginalization.lean` | Conditional-to-marginal Fokker–Planck superposition (Theorem 4.1), unbalanced CGMP closed-form fields and PDE verification (Proposition 4.2), BBM heat kernel | §4.2, §4.5, App. A.1–A.2 |
| `Papers/arxiv_2605_00545/GrowthPenalty.lean` | Dual and primal binary-fission growth penalty $\Psi$, Fenchel–Legendre conjugacy, second-order Taylor $o(g^3)$ matching $\delta = \nu/\sqrt{\lambda}$, and $\lambda \to 0^+$ no-growth limit | §3.4, §4.6, App. B.3, App. D.1 |
| `Papers/arxiv_2605_00545/MultiTimeWorkflow.lean` | Dynamic RUOT trajectories, multi-time concatenation and subinterval minimizer equivalence (Proposition 5.1), dynamic WFR PDE and zero-growth RUOT reductions | §3.2, §5, App. A.4, App. D.1 |
| `Papers/arxiv_2605_00545/BranchingInference.lean` | One-hot learned branching rate/offspring law, continuous-vs-branching generator equivalence, Euler–Maruyama / weight / branching steps, W1 and RME characterizations | §5, §6, App. B.4, App. C.2, App. F |
| `Papers/arxiv_2605_00545/SemiCoupling.lean` | Truncated cosine kernel, static WFR semi-coupling value, OET objective equivalence, Lebesgue-completed optimal semi-coupling reconstruction (Theorem B.1) | §3.2, §4.6, App. B.3 |
| `Papers/arxiv_2605_00545/TravellingDirac.lean` | `MeasureTheory.wfrDist` normalization bridge, static Dirac–Dirac WFR cost, dynamic WFR Dirac Euler–Lagrange ODEs, `wfrKernel` cone lower bound, sub-cut-locus optimality, dip law | §4.4 Table 1, App. D.2, App. E.1 |
| `Papers/arxiv_2605_00545/RuotTravellingDirac.lean` | Single-Dirac variational values `wfrDiracValue` and `ruotDiracValue`, above-cut-locus counterexample, static RUOT Dirac integral, general RUOT mass ODEs and cosine/cosh laws | App. E.1–E.2 |
| `Papers/arxiv_2605_00545/PoissonBrownianBridge.lean` | Poisson–Brownian bridge density, `pinnedBrownianBridge` scaling, repaired probability-flow drift, score weighting, `stdGaussian` map, Binomial conditioning, $N \to \infty$ limit | §4.5, §5 (Alg. 1), App. B.1, App. B.2 |
| `Papers/arxiv_2605_00545/ScoreMatching.lean` | Pointwise, marginal (`usmLoss`), and conditional (`cusmLoss`) unbalanced score matching losses, inner-product expansion, deterministic and balanced reductions | §3.1, §4.1, §4.3, App. B.1 |
| `Papers/arxiv_2605_00545/ConditionalScoreMatching.lean` | Parameter-independent gap `usmCusmDiff`, conditional variance reduction, Fréchet derivative and Hilbert gradient equality (Theorem 4.3), minimizer equivalence, marginalization bridges | §3.1, §4.3, App. A.3 |
| `Papers/arxiv_2605_00545/GaussianMixtureScore.lean` | Concrete bimodal unbalanced CGMP instantiation of `usmLoss = cusmLoss + C`, equal Hilbert gradients, and nonvanishing gradient at $\theta = 0$ | §4.2–4.3, App. A.3 |

## Canonical Shared Carriers Reused

- Ambient Euclidean space, gradient, divergence, and Laplacian: `EuclideanSpace ℝ (Fin d)`, `gradient`, `TauCeti.traceCLM`, `Laplacian.laplacian`
- Multivariate Gaussian density and standard Gaussian measure: `TauCeti.Probability.multivariateGaussianPDFReal`, `TauCeti.Probability.stdGaussian`
- Kullback–Leibler divergence, static Schrödinger bridge, entropic OT, and Wasserstein distance: `InformationTheory.klDiv`, `TauCeti.schroedingerValue`, `TauCeti.entropicTransportCost`, `TauCeti.IsCoupling`, `TauCeti.wassersteinEDist`
- Legendre–Fenchel conjugate: `TauCeti.fenchelConjugate`
- Semi-couplings and canonical Wasserstein–Fisher–Rao metric: `MeasureTheory.IsSemiCoupling`, `MeasureTheory.wfrKernel`, `MeasureTheory.wfrFunctional`, `MeasureTheory.wfrDist`
- Brownian bridge, Poisson, and Binomial laws: `ProbabilityTheory.brownianBridge`, `ProbabilityTheory.pinnedBrownianBridge`, `ProbabilityTheory.poissonMeasure`, `ProbabilityTheory.binomial`
