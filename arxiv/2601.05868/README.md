# Formalization of *Sequential Bayesian Optimal Experimental Design in Infinite Dimensions via Policy Gradient Reinforcement Learning* (`arXiv:2601.05868v1`)

Lean 4 formalization of the mathematical framework, variational PDE derivations, spectral
approximations, neural-operator architecture, and policy-gradient theory of Kaichen Shen and
Peng Chen, *Sequential Bayesian Optimal Experimental Design in Infinite Dimensions via Policy
Gradient Reinforcement Learning* (`arXiv:2601.05868v1`), verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Sequential Bayesian Optimal Experimental Design in Infinite Dimensions via Policy Gradient Reinforcement Learning*
- **Author(s)**: Kaichen Shen, Peng Chen
- **Copyright**: Copyright © 2026 Kaichen Shen, Peng Chen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.05868 (`arXiv:2601.05868v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint `arXiv:2601.05868v1`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: All mathematical definitions, probability and Radon–Nikodym identities,
  finite-horizon Markov decision process (MDP) formulations, deterministic policy gradient and
  Monte Carlo estimation theorems, actor-critic network architectures and temporal-difference loss
  identities, nodal Lagrange finite element discretizations, Laplace and Gauss–Newton low-rank
  spectral D-optimality identities, active subspace and PCA dual dimension reductions,
  derivative-informed latent attention neural operator (LANO) causal dynamics and Jacobian chain
  rules, reduced-space Sylvester D-optimality and MAP-proxy perturbation bounds, contaminant
  advection-diffusion first- and second-order Lagrangian adjoint derivations, sensitivity/adjoint
  conservation laws, and statistical evaluation metrics across Sections 2–7 of `arXiv:2601.05868v1`
  are formalized.
- **Empirical boundary**: Numerical finite-element mesh simulations, trained neural-network weights,
  wall-clock runtimes, and empirical plots/tables reported in Section 7 (`Numerical experiments`)
  are computational experiments rather than mathematical theorems; the underlying mathematical
  quantities, architectures, schedules, and evaluation metrics (`relativeRmse`,
  `empiricalCorrelation`, `pcaVarianceExplainedRatio`, `policyWinRatePct`, `expLrSchedule`) are
  formalized together with concrete non-degenerate intended-domain benchmarks.
- **Formalization notes**: One minor boundary-condition discrepancy in the prose derivation of the
  incremental forward weak form (Section 6.4, `main-r1.tex` lines 802–805) is documented with a
  compiling unit-disk counterexample and repaired using the authors' linearized initial condition
  $\tilde{u}(0, x) = 2 m(x)\tilde{m}(x)$ from Section 6.5; see
  [Formalization Notes](#formalization-notes).

## Module Map

All declarations reside in `namespace Papers.arxiv_2601_05868` and are re-exported by
`Papers/arxiv_2601_05868.lean`:

| Module | Paper sections | Mathematical content |
| :--- | :--- | :--- |
| `BayesianInverse.lean` | §§2.1–2.3 | Hilbert-space evolutionary PDE residual and PtO map; Gaussian noise product law; Weyl-scaled Matérn covariance trace-class iff ($\alpha > d_x / 2$) and Hilbert Gaussian prior on $\ell^2(\mathbb{N}, \mathbb{R})$; model evidence bounds and Bayes' rule Radon–Nikodym theorem; sequential stage updating; MDP history state, rollout, and incremental-vs.-terminal log-determinant D-optimality equivalence. |
| `PolicyGradient.lean` | §3.1 (Part 1) | Unified and stage-split parameterized policy sequences; coordinate gradient and transposed-Jacobian chain rule; backward DP value/Q-function, Bellman recursion, and trajectory-expectation equivalence; sequential Bayesian predictive density telescoping; incremental-vs.-terminal Q-function action-gradient identity. |
| `PolicyGradientTheorem.lean` | §3.1 (Part 2) | Transition calculus, parametric trajectory integrals, trajectory density regularity, and finite-horizon Deterministic Policy Gradient theorem (Eq. (19)) in Banach Fréchet form. |
| `PolicyGradientEstimator.lean` | §3.1 (Part 3), §5.5 | Euclidean coordinate and stage-split forms of Eq. (19), Monte Carlo policy gradient estimator (Eq. (22)), unbiasedness and $O(1/M)$ MSE bounds, critic-approximation error bound, incremental-vs.-terminal gradient identity, and Algorithm 1 update steps. |
| `PolicyGradientBenchmark.lean` | §3.1, §5.5 | Analytic two-stage Gaussian-observation MDP benchmark (`N = 2, d_w = 1, d_d = 1`) jointly verifying all regularity hypotheses, positive derivative, unbiased MC gradient, $O(1/M)$ MSE bound, and local strict ascent. |
| `ActorCritic.lean` | §3.2, §5.5, §6.3, §7.3 | Injective fixed-size one-hot + zero-padded state and state-action embeddings; two-hidden-layer $10 d_{\mathrm{in}}$ ReLU–sigmoid actor and ReLU critic networks; all-stage 3-sensor rectangular box safety; Bellman TD-MSE loss and zero-loss characterization; exponential learning-rate schedule; Algorithm 1 LANO-accelerated PGRL rollout and reward equivalence. |
| `LaplaceReward.lean` | §§4.1–4.3 | Nodal Lagrange FEM basis linear independence; $\alpha = 2$ Matérn covariance $\mathbf{A}^{-1}\mathbf{M}\mathbf{A}^{-1}$; discrete MAP functional and Gauss–Newton Hessian; generalized $(\mathbf{H}_{\mathrm{GN}}, \mathbf{C}_{\mathrm{prior}}^{-1})$ eigenbasis; Sherman–Morrison–Woodbury low-rank posterior covariance Loewner and pointwise-variance bounds; spectral D-optimality, truncation bounds, and linear-Gaussian expected KL divergence equivalence. |
| `DimensionReduction.lean` | §5.1, §7.1 | Expected and Monte Carlo cumulative Jacobian Gram matrices; active subspace basis, oblique projector, prior-precision Pythagorean decomposition, and standard-normal pushforward whitening; centered snapshot matrix, PCA projector, truncated SVD Frobenius identity, and variance-explained ratio. |
| `SurrogateLano.lean` | §§5.2–5.3 | $C^1$ regularity of `Real.elu 1`; sinusoidal positional encoding; causal self-attention `LanoNetwork` with Post-LN residual FFN and dual state/Jacobian autoregressive paths; causal temporal invariance; $C^1$ smoothness with $(\tanh, \mathrm{elu})$; state and Jacobian decoding chain rule; derivative-informed training loss. |
| `SurrogateInversion.lean` | §5.4, §§7.2–7.3 | Affine sensor precomputation; exact subspace equivalence of reduced and full MAP costs; reduced $r_m \times r_m$ Gauss–Newton Hessian factorization, eigenpair lifting/converses, and Sylvester determinant D-optimality identity; prior-sample MAP proxy Loewner stability bound; relative RMSE, Pearson correlation, and policy win rate. |
| `ContaminantSetup.lean` | §§6.1–6.4 | Contaminant transport parameters and Robin coefficient $\beta = \gamma\sqrt{\delta/\gamma}/1.42$; squared initial field $u_0 = m^2$; two-building perforated domain $\Omega \subset (0, 1)^2$; steady Navier–Stokes residual and wall-normal orthogonality of $\vec{g}_1, \vec{g}_2 = -\vec{g}_1$; 4-stage $K = 19$ observation and $K' = 41$ simulation grids; 3-sensor box invariance; elliptic Matérn Green/Robin self-adjointness. |
| `AdvectionDiffusion.lean` | §6.4 (Part 1) | Space-time integration by parts; continuous MAP functional, parabolic trial/test spaces, and first-order Lagrangian $\mathcal{L}^g$; weak backward adjoint residual and weak/strong Fréchet cost-gradient derivations under Robin boundary conditions. |
| `AdjointHessian.lean` | §6.4 (Part 2), §6.5 | Second-order Lagrangian $\mathcal{L}^h$; unit-disk counterexample to the stated $\tilde{u}(0, x) = 0$ incremental forward equation and repaired $\tilde{u}(0, x) = 2 m \tilde{m}$ variation; incremental adjoint, weak/strong Hessian action, and continuous Gauss–Newton positive-semidefinite identity; sensitivity PDE, backward-adjoint conservation law, and $(\nabla_m u(t))^* \hat{u}(t) = 2 m p(0)$. |
| `Synthesis.lean` | §§2–7 | End-to-end cross-module theorems uniting the 4-stage $K = 19$ Hilbert Matérn Bayesian SBOED model, continuous-to-discrete Gauss–Newton and LANO spectral D-optimality bridge, deterministic policy gradient + Monte Carlo + actor-critic 3-sensor box-safe LANO rollout pipeline, steady Navier–Stokes wall-normal orthogonality on `casePhysicalDomain`, smooth Gauss–Green advection/adjoint conservation, and joint non-vacuity witnesses. |

## Formalization Notes

This section records one mathematical statement discrepancy encountered while formalizing
Kaichen Shen and Peng Chen, *Sequential Bayesian Optimal Experimental Design in Infinite Dimensions
via Policy Gradient Reinforcement Learning* (`arXiv:2601.05868v1`, compiled source
`main-r1.tex`), under standard Lean axioms.

### 1. Initial Condition in the Incremental Forward Weak Form (Section 6.4)

- **Compiled source location**: `main-r1.tex`, Section 6.4
  (`Computation of the gradient and Hessian of the cost functional`), lines 801–806 (the
  incremental forward problem weak form).
- **Statement in `arXiv:2601.05868v1`**: Differentiating the second-order Lagrangian
  $\mathcal{L}^h$ (`main-r1.tex`, lines 792–798) with respect to the adjoint variable $p$ in
  direction $\hat{p} \in \mathcal{P}$ with $\hat{p}(T, x) = 0$, lines 802–805 write
  $$0 = \delta_p \mathcal{L}^h \hat{p} = -\int_{\Omega} 2 \hat{p}(0, x) m(x) \tilde{m}(x)\,dx + \int_0^T \int_{\Omega} \left( \frac{\partial \tilde{u}}{\partial t} \hat{p} + \kappa \nabla \tilde{u} \cdot \nabla \hat{p} + (\vec{v} \cdot \nabla \tilde{u}) \hat{p} \right) dx\,dt$$
  and state on line 805: *"where we used integration by part and set the initial condition
  $\tilde{u}(0, x) = 0$."*
- **Mathematical discrepancy**: In the second-order Lagrangian $\mathcal{L}^h$ (`main-r1.tex`,
  line 797), the term containing $p$ is $\int_0^T \int_{\Omega} \left(-\tilde{u} \frac{\partial p}{\partial t} +
  \kappa \nabla \tilde{u} \cdot \nabla p + (\vec{v} \cdot \nabla \tilde{u}) p\right) dx\,dt$,
  together with $-\int_{\Omega} 2 p(0, x) m(x) \tilde{m}(x)\,dx$ inside $(G(m), \tilde{m})$.
  Integrating $-\int_0^T \int_{\Omega} \tilde{u}\,\frac{\partial \hat{p}}{\partial t}\,dx\,dt$ by
  parts in $t$ under $\hat{p}(T, x) = 0$ produces the $t = 0$ boundary term
  $+\int_{\Omega} \tilde{u}(0, x) \hat{p}(0, x)\,dx$, so
  $$\delta_p \mathcal{L}^h \hat{p} = \int_{\Omega} \bigl(\tilde{u}(0, x) - 2 m(x) \tilde{m}(x)\bigr) \hat{p}(0, x)\,dx + \int_0^T \int_{\Omega} \left( \frac{\partial \tilde{u}}{\partial t} \hat{p} + \kappa \nabla \tilde{u} \cdot \nabla \hat{p} + (\vec{v} \cdot \nabla \tilde{u}) \hat{p} \right) dx\,dt.$$
  Setting $\tilde{u}(0, x) = 0$ removes $+\int_{\Omega} \tilde{u}(0, x)\hat{p}(0, x)\,dx$ while
  leaving $-\int_{\Omega} 2 \hat{p}(0, x) m(x) \tilde{m}(x)\,dx$ unbalanced. Testing against the
  smooth family $\hat{p}_n(t, x) = (1 - t / T)^{n+1}$ (which satisfies $\hat{p}_n(T, x) = 0$ and
  $\nabla \hat{p}_n = 0$) sends the space-time integral to $0$ as $n \to \infty$ for every
  $C^1([0, T] \times \bar{\Omega})$ field $\tilde{u}$, whereas the boundary term stays constant at
  $-\int_{\Omega} 2 m(x) \tilde{m}(x)\,dx$. Consequently, when $2 m \tilde{m}$ has nonzero mean on
  $\Omega$, no $C^1$ incremental state $\tilde{u}$ satisfies the stated incremental forward weak
  form.
- **Counterexample in Lean**: `Papers.arxiv_2601_05868.not_exists_paperIncrementalForwardWeak_ball2`
  (`Papers/arxiv_2601_05868/AdjointHessian.lean`), proved on the open unit disk
  $\Omega = B(0, 1) \subset \mathbb{R}^2$ (`TauCeti.PDE.isGaussGreenBoundaryDomain_ball`) under the
  standing case-study parameters $T = 4.0$, $\kappa = 0.001$, divergence-free tangential velocity
  $\vec{v} = \vec{0}$, constant prior mean $m(x) = 3.0$, and perturbation $\tilde{m}(x) = 1.0$.
- **Consistent formulation**: Because the forward initial condition is $u(0, x) = m(x)^2$
  (Section 6.1, `main-r1.tex` line 631), its directional derivative in direction $\tilde{m}$ is
  $\tilde{u}(0, x) = 2 m(x) \tilde{m}(x)$, which is the linearized initial condition explicitly
  derived and used by the authors in Section 6.5 (the initial-condition derivative and sensitivity
  PDE, `main-r1.tex` lines 838 and 844). Under $\tilde{u}(0, x) = 2 m(x) \tilde{m}(x)$, the two
  $t = 0$ boundary integrals cancel identically, leaving the homogeneous weak incremental forward
  equation formalized in `Papers.arxiv_2601_05868.deriv_secondOrderLagrangian_p`,
  `Papers.arxiv_2601_05868.deriv_secondOrderLagrangian_p_repaired`,
  `Papers.arxiv_2601_05868.repairedIncrementalForwardWeak`, and verified non-vacuous on the same
  benchmark in `Papers.arxiv_2601_05868.exists_repairedIncrementalForwardWeak_ball2`. All
  subsequent Hessian and Gauss–Newton formulas in Section 6.4 (`lines 809–829`) remain unchanged
  under this initial condition.
