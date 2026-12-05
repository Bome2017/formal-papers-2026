# Rapid Identification of Moving Contaminant Sources Through Physics-Based Modelling

Lean 4 formalization of the mathematical models, finite-element and SUPG discretizations, sparse $\ell_1$ source-identification problem, Primal-Dual-Active-Point (PDAP) tracking algorithm, and three-dimensional wind-tunnel diffusion calibration objective from `arXiv:2603.12969` (`arXiv:2603.12969v1`, submitted 2026-03-13).

## Formalization Notes

Source: Marco Mattuschka, Jacopo Bonari, Max von Danwitz, and Alexander Popp, *Rapid Identification of Moving Contaminant Sources Through Physics-Based Modelling*, `arXiv:2603.12969` (`arXiv:2603.12969v1`, submitted 2026-03-13; `main_arxiv.tex`).

The notes below record four localized mathematical and indexing discrepancies in the compiled LaTeX equations of `arXiv:2603.12969v1`, together with compiling Lean 4 separation witnesses on physical domain and finite-element carriers satisfying all standing assumptions of the paper, alongside the amended formulations used in the downstream analysis.

---

### 1. Exponent Sign and Clipping Regularity in the Contaminant Shape Function (Section 2.1, Eq. (2))

1. **Compiled source location (`main_arxiv.tex`, `arXiv:2603.12969v1`, Section 2.1, Eq. (2), lines 143–150, and Section 3, line 461)**:
   ```latex
   \ansatzSources(\x_s,r,y)=\min \left\{0.5,\exp \left(-\text{ln}(\epsilon)\norm{y-\x_s}_2^2/r^2\right)\right\},
   ```
   accompanied on lines 143–150 by *"we restrict ourselves to contaminant sources whose spatial distribution is described by a smooth, radially symmetric shape function ... for the center $x_s \in \Omega$, radius of the source $r > 0$ and $\epsilon > 0$ as a given threshold"*, and instantiated on line 461 with $r = 25\,\mathrm{m}$ and $\epsilon = 0.001$.

2. **Note**:
   - **Exponent sign for thresholds $\epsilon \in (0, 1]$**: When $0 < \epsilon \le 1$ (in particular at the benchmark threshold $\epsilon = 0.001$ of Section 3, line 461), $\ln(\epsilon) \le 0$, so $-\ln(\epsilon) \ge 0$. Because $\|y - x_s\|_2^2 / r^2 \ge 0$, the argument of the exponential is non-negative for every $y \in \mathbb{R}^d$, giving $\exp(-\ln(\epsilon)\|y - x_s\|_2^2 / r^2) \ge 1 > 0.5$ everywhere. Consequently, the literal formula evaluates identically to the constant $0.5$ on all of $\mathbb{R}^d$, independent of the source center $x_s$ and radius $r$. Replacing $-\ln(\epsilon)$ by $+\ln(\epsilon)$ (equivalently $-\lvert\ln(\epsilon)\rvert$ for $\epsilon \in (0, 1)$) produces the intended radially decaying plateau-Gaussian taking value $0.5$ near $x_s$ and reaching threshold $\epsilon$ on the sphere $\|y - x_s\|_2 = r$ (when $\epsilon \le 0.5$).
   - **Piecewise smoothness at the plateau transition**: With the amended sign $+\ln(\epsilon)$ for $0 < \epsilon < 0.5$ and $r > 0$, the radial profile transitions from the constant plateau $0.5$ to the strictly decreasing Gaussian $\exp(\ln(\epsilon)\|y - x_s\|_2^2 / r^2)$ across the sphere $\|y - x_s\|_2 = r\sqrt{\ln(0.5)/\ln(\epsilon)}$. On that sphere the function is continuous and Lipschitz ($L^2$-integrable on every bounded domain $\Omega$), but has distinct radial one-sided derivatives ($0$ vs. $\frac{\ln(\epsilon)}{r}\sqrt{\ln(0.5)/\ln(\epsilon)} < 0$) and is therefore not Fréchet differentiable there; the unclipped Gaussian $\exp(\ln(\epsilon)\|y - x_s\|_2^2 / r^2)$ is $C^\infty$ throughout $\mathbb{R}^d$.

3. **Compiling Lean witnesses (`Papers/arxiv_2603_12969/ContinuousModel.lean`)**:
   - `Papers.arxiv_2603_12969.ansatzSourceLiteral_eq_half_of_le_one`: proves that for all $0 < \epsilon \le 1$, $r \in \mathbb{R}$, and $x_s, y \in \mathbb{R}^d$, `ansatzSourceLiteral xs r ε y = 1 / 2`.
   - `Papers.arxiv_2603_12969.campusDomain2D_literal_collapse_and_repaired_sep`: on the bounded open two-dimensional domain `campusDomain2D = Metric.ball 0 100` (`d = 2`) at the paper's benchmark parameters `campusSourceRadius = 25` and `campusSourceThreshold = 1 / 1000` with distinct interior source centers `campusCenter1 = !₂[0, 0]` and `campusCenter2 = !₂[30, 0]`, proves simultaneously that `ansatzSourceLiteral` assigns both centers the identical constant profile `1 / 2` while `ansatzSource` distinguishes them.
   - `Papers.arxiv_2603_12969.not_differentiableAt_ansatzSource_campusKink`: proves `¬ DifferentiableAt ℝ (ansatzSource campusCenter1 campusSourceRadius campusSourceThreshold) campusKinkPoint` at an interior point `campusKinkPoint ∈ campusDomain2D` on the plateau-transition circle.

4. **Amended formulation (`Papers/arxiv_2603_12969/ContinuousModel.lean`)**:
   - `Papers.arxiv_2603_12969.ansatzSource` defines $\min\{1/2, \exp(\ln(\epsilon)\|y - x_s\|_2^2 / r^2)\}$ (related to `ansatzSourceLiteral` via `ansatzSourceLiteral_inv_eq_ansatzSource`), establishing radial symmetry (`ansatzSource_radial`), bounds $(0, 1/2]$ (`ansatzSource_pos`, `ansatzSource_le_half`), sphere threshold attainment (`ansatzSource_eq_of_norm_sub_eq`), continuity and $L^2(\Omega)$ integrability (`continuous_ansatzSource`, `memLp_ansatzSource`), and exact center identifiability (`ansatzSource_injective_center`), alongside $C^\infty$ regularity of the unclipped Gaussian `ansatzSourceSmooth` (`contDiff_ansatzSourceSmooth`).

---

### 2. Skew-Symmetry vs. Outflow Boundary Accretivity of the Finite-Element Advection Matrix $V$ (Section 2.2)

1. **Compiled source location (`main_arxiv.tex`, `arXiv:2603.12969v1`, Section 2.2, lines 233–240)**:
   ```latex
   V_{ij} := \int_{\Omega} \phi_i(x)\,\langle \nabla \phi_j(x), \velocity \rangle\,\mathrm{d}\Omega(x),
   ```
   referred to on line 233 as *"the skew-symmetric advection matrix"*.

2. **Note**:
   For a smooth divergence-free wind field $\mathbf{v}$ ($\mathrm{div}\,\mathbf{v} = 0$), integration by parts yields
   $$V_{ij} + V_{ji} = \int_{\Omega} \mathrm{div}\bigl(\phi_i \phi_j \mathbf{v}\bigr)\,\mathrm{d}\Omega = \int_{\partial\Omega} \phi_i(x)\,\phi_j(x)\,\langle \mathbf{v}(x), \mathbf{n}(x) \rangle\,\mathrm{d}s(x).$$
   Under the forward boundary conditions of Eq. ($\mathcal{P}_{\mathcal{K}}$) (lines 124–129), homogeneous Dirichlet conditions $u = 0$ are imposed only on the inflow boundary $\Gamma_-$ ($\langle \mathbf{v}, \mathbf{n} \rangle < 0$), whereas the outflow boundary $\Gamma_+$ ($\langle \mathbf{v}, \mathbf{n} \rangle > 0$) carries a homogeneous Neumann condition $\kappa \nabla u \cdot \mathbf{n} = 0$. Consequently, basis functions $\phi_i$ supported up to $\Gamma_+$ do not vanish on $\Gamma_+$, so $V_{ii} = \frac{1}{2}\int_{\Gamma_+} \phi_i^2 \langle \mathbf{v}, \mathbf{n} \rangle\,\mathrm{d}s > 0$ and $V^\top \ne -V$. Instead, $V$ is skew-symmetric when the basis functions have compact support in $\Omega$ (or vanish on $\Gamma_- \cup \Gamma_+$), and is accretive ($c^\top V c \ge 0$, which suffices for unconditional invertibility of both the forward and adjoint SUPG step matrices) when $\phi_i$ vanishes on $\Gamma_-$.

3. **Compiling Lean witness (`Papers/arxiv_2603_12969/FiniteElement.lean`)**:
   - `Papers.arxiv_2603_12969.unitBoxOutflowBasis2D_properties`, `advectionMatrix_unitBoxOutflowBasis2D_apply`, and `advectionMatrix_unitBoxOutflowBasis2D_not_skewSymm`: on the bounded open two-dimensional domain `unitBox2D = (0, 1)² ⊆ ℝ²` (`d = 2`) with smooth divergence-free wind `unitBoxWind2D = !₂[1, 0]` (`contDiff_and_isDivergenceFree_unitBoxWind2D`) and smooth linear basis function $\phi_0(x_1, x_2) = x_1$ vanishing identically on `inflowBoundary unitBox2D unitBoxWind2D unitBoxNormal2D` ($\{0\} \times (0, 1)$), proves $V_{00} = 1/2 \ne 0$ and $V^\top \ne -V$, while `advectionMatrix_unitBoxOutflowBasis2D_quadForm_nonneg` proves $c^\top V c \ge 0$.

4. **Amended formulation (`Papers/arxiv_2603_12969/FiniteElement.lean` and `DiscreteDynamics.lean`)**:
   - `Papers.arxiv_2603_12969.advectionMatrix_transpose_eq_neg` proves $V^\top = -V$ in arbitrary dimension $d$ whenever $\mathbf{v}$ is $C^1$ and divergence-free and each $\phi_i$ is $C^1$ with compact support in $\Omega$.
   - `Papers.arxiv_2603_12969.isUnit_forwardStepMatrix` and `isUnit_adjointStepMatrix` establish unconditional invertibility of the discrete forward and adjoint SUPG step matrices under the weaker accretivity condition `IsAccretiveMatrix V` ($c^\top V c \ge 0$), covering both skew-symmetric ($V^\top = -V$) and outflow-accretive discretizations.

---

### 3. Terminal vs. Initial Condition in the Discrete Adjoint Recursion and Subproblem Uniqueness Scope (Sections 2.2–2.3, Eq. (4) and Eq. ($\mathcal{P}(\vec{x})$))

1. **Compiled source locations (`main_arxiv.tex`, `arXiv:2603.12969v1`, Section 2.2, Eq. (4), lines 265–270, and Section 2.3, Eq. ($\mathcal{P}(\vec{x})$), lines 305–340)**:
   - Lines 266–270 (Eq. (4)):
     ```latex
     (M + \Delta \bar t V^T + \Delta \bar t \kappa K + \Delta \bar t \tau S^T + \tau V) {\pn} = (M + \tau V) {\pp} + M \vec{\misfit}^{n+1}\,,
     ```
     followed on line 270 by *"with initial $\adjoint_{n=0} = 0$."*
   - Lines 305–307 (Eq. ($\mathcal{P}(\vec{x})$)):
     > For the existence and uniqueness of a minimizer of Eq. ($\mathcal{P}(\vec{x})$), it is necessary to extend the space of admissible sources in Eq. ($\mathcal{P}(\vec{m})$) to the convex cone of positive Radon measures.

2. **Note**:
   - **Backward terminal condition in Eq. (4)**: Continuous problem Eq. ($\mathcal{P}_{\mathcal{Q}}$) is a final-value problem with terminal condition $q(T, \cdot) = 0$ (line 204), and Eq. (4) marches backward from $\vec{q}^{n+1}$ to $\vec{q}^n$. Prescribing literal initial condition $\vec{q}^0 = 0$ at $t_0 = 0$ (rather than terminal condition $\vec{q}^{N_T} = 0$ at backward counter $N_T - n = 0$) is incompatible with $\vec{q}^{N_T} = 0$ for nonzero step-1 misfit $\vec{y}^1 \ne 0$, and if $\vec{q}^0 = 0$ replaces $\vec{q}^{N_T} = 0$ by forward marching, the resulting trajectory violates discrete space-time adjoint duality with the forward operator Eq. (3).
   - **Existence and uniqueness scope for Eq. ($\mathcal{P}(\vec{x})$)**: Because Eq. ($\mathcal{P}(\vec{x})$) is already posed over finite-dimensional intensity vectors $\boldsymbol{\lambda}$, a global minimizer exists unconditionally for every $\alpha > 0$ without passing to Radon measures (the Radon-measure extension applies to the infinite-dimensional problem Eq. ($\mathcal{P}(\vec{m})$)). Moreover, while the reconstructed observation $\mathcal{F}^h(\vec{m}[\vec{x}, \boldsymbol{\lambda}^*])$ and total $\ell_1$ norm $\sum_n \lvert\boldsymbol{\lambda}^{*,n}\rvert_{\ell_1}$ are uniquely determined across all minimizers, the intensity vector $\boldsymbol{\lambda}^*$ itself is unique when $\boldsymbol{\lambda} \mapsto \mathcal{F}^h(\vec{m}[\vec{x}, \boldsymbol{\lambda}])$ is injective and can be non-unique when distinct candidate atoms produce identical nonzero sensor observations.

3. **Compiling Lean witnesses (`Papers/arxiv_2603_12969/DiscreteDynamics.lean` and `SparseObjective.lean`)**:
   - `Papers.arxiv_2603_12969.campusDomain2D_fem_literalInit_duality_fails` (and `fem2_not_exists_terminal_and_literalInit`, `fem2_literalInit_duality_fails_nt1`, `fem2_literalInit_duality_fails_nt2`): on `campusDomain2D = Metric.ball 0 100 ⊆ ℝ²` with divergence-free wind `unitBoxWind2D` and genuine Lebesgue-integral finite-element matrices `(massMatrix, advectionMatrix, stiffnessMatrix, supgMatrix)`, proves both that combining `q (Fin.last 1) = 0` with literal `q 0 = 0` (`IsDiscreteAdjointLiteralInit`) admits no solution for nonzero misfit and that dropping `q (Fin.last 1) = 0` in favor of `q 0 = 0` violates discrete adjoint duality.
   - `Papers.arxiv_2603_12969.exists_multiple_minimizers_of_duplicate_candidates`: exhibits a physical two-candidate setup ($\sigma > 0$, $\alpha > 0$) admitting infinitely many distinct non-negative global minimizers of `finiteSubproblemObj` whenever two candidate sources share a nonzero observable vector.

4. **Amended formulation (`Papers/arxiv_2603_12969/DiscreteDynamics.lean` and `SparseObjective.lean`)**:
   - `Papers.arxiv_2603_12969.IsDiscreteAdjointSolution` and `discreteAdjointTrajectory` impose the terminal condition `q (Fin.last NT) = 0`, establishing unique solvability (`existsUnique_isDiscreteAdjointSolution`) and exact space-time adjoint duality (`discretePtoLM_inner_eq_adjoint_pairing`, `fem_discretePto_adjoint_duality`).
   - `Papers.arxiv_2603_12969.exists_isMinOn_nonneg_finiteSubproblemObj`, `pto_eq_and_l1_eq_of_isMinOn_finiteSubproblemObj`, and `existsUnique_isMinOn_nonneg_of_injective` establish unconditional global existence, universal observation and $\ell_1$-norm uniqueness, and intensity uniqueness under forward-observable injectivity.

---

### 4. Spatial-Temporal Index Coupling in Step 2 and Step 3 Loop Bounds of Algorithm 1 (Section 2.3)

1. **Compiled source location (`main_arxiv.tex`, `arXiv:2603.12969v1`, Section 2.3, Algorithm 1, lines 364–378)**:
   ```latex
   2. Compute convolution (cf. (8))
      \vec{\varphi}^n_{k} = -\left((M\vec{\ansatzSourcesContinuous}(p_0))^T \, \mta_0^h({\misfit}_k),\dots,(M\vec{\ansatzSourcesContinuous}(p_\ndof))^T \, \mta_{N_T}^h({\misfit}_k)\right)
   3. Determine index of the maximum
      i^n_k \in \argmax \vec{\varphi}^n_{k} \text{ for each } n \in \{1,\dots,N_T\}.
   ...
   5. for n = 0,\dots,N_T: Append p_{i^n_k} to x^n_{k+1/2} if (\vec\varphi_k^n)_{i^n_k} > \alpha + \text{tol}
   ```

2. **Note**:
   - In Step 2, Eq. (8) ($\varphi_n^k = -\int_\Omega \mathcal{S}(\cdot, z)\,\mathcal{Q}(\mathbf{y}_k)(\Delta t\,n, z)\,\mathrm{d}\Omega(z)$) defines a spatial field at fixed time step $n$ evaluated across nodal points $\{p_1, \dots, p_{n_{\mathrm{dof}}}\}$. The tuple printed on line 367 instead pairs node index $p_0, \dots, p_{n_{\mathrm{dof}}}$ simultaneously with time index $0, \dots, N_T$, omitting $n$ on the right-hand side (and referencing $p_0$ outside $\{p_1, \dots, p_{n_{\mathrm{dof}}}\}$). Even when $n_{\mathrm{dof}} = N_T + 1$, this diagonal expression is independent of $n$ and evaluates node $m = N_T$ against $\mathcal{Q}_{N_T}^h(\mathbf{y}_k) = 0$ rather than $\mathcal{Q}_n^h(\mathbf{y}_k)$.
   - In Step 3, $i_k^n$ is computed only for $n \in \{1, \dots, N_T\}$, whereas Step 5 immediately accesses $i_k^0$ in `for n = 0, ..., N_T` (and under the implicit-Euler discretization Eq. (3), step $n = 0$ carries active source sensitivity whereas terminal step $n = N_T$ has zero sensitivity by `candidateDualScore_discretePtoLM_last`).

3. **Compiling Lean witness (`Papers/arxiv_2603_12969/PdapAlgorithm.lean`)**:
   - `Papers.arxiv_2603_12969.pdapDualFieldLiteral_indep_step` and `campusDomain2D_pdapDualFieldLiteral_discrepancy`: on `campusDomain2D = Metric.ball 0 100 ⊆ ℝ²` (`d = 2`, `ndof = 2`, `NT = 1`, `dt = 1`, $\kappa = 10^{-2}$, $\tau = 0$) with genuine Lebesgue-integral finite-element matrices and shape projections `ansatzSourceDiscrete`, exhibits a sensor measurement `dMeas` for which `pdapDualFieldLiteral` is independent of $n$ and vanishes at `(n = 0, i = 1)`, whereas the nodal sensitivity `pdapDualField` equals `pdapNodalScore > 0` at `(n = 0, i = 1)` and vanishes across `n = Fin.last 1`.

4. **Amended formulation (`Papers/arxiv_2603_12969/PdapAlgorithm.lean`)**:
   - `Papers.arxiv_2603_12969.pdapDualField` defines $(\vec{\varphi}_k^n)_i = -(M \vec{\mathcal{S}}(p_i))^\top \mathcal{Q}_n^h(\mathbf{y}_k)$ for all $n \in \mathrm{Fin}\,(N_T + 1)$ and $i \in \mathrm{Fin}\,n_{\mathrm{dof}}$ (and `pdapDualFieldSupg` for $\tau > 0$), satisfying `pdapNodalScore_galerkin_eq_dt_mul_pdapDualField` and `pdapNodalScore_supg_eq`, with `pdapArgmax` defined for every $n \in \mathrm{Fin}\,(N_T + 1)$ and supporting the global `tol`-suboptimality certificate (`pdap_termination_suboptimality_bound`), strict descent (`pdap_strict_descent_of_not_terminates`), and finite-iteration termination (`pdap_finite_iteration_bound`, `isPdapRun_exists_termination`).

---

### 5. Calibration Objective Normalization Convention (Section 4.3, Eq. (10))

In Section 4.3, the denominator $N$ in the discrete mean-squared error expression $\Pi_{i, j} = \frac{1}{N} \sum_{l=1}^{n_{\mathrm{p}}} (c^{\mathrm{s}}_l(\kappa_i) - c^{\mathrm{e}}_{l, j})^2$ (Eq. (10)) is left generic alongside $n_{\mathrm{p}} = 11$. `Papers/arxiv_2603_12969/Calibration.lean` formalizes both the general positive normalization `calibrationObjective N` and the canonical sample-count normalization `calibrationMSE` with $N = n_{\mathrm{p}} = 11$.

## Source & Attribution

- **Title**: *Rapid Identification of Moving Contaminant Sources Through Physics-Based Modelling*
- **Author(s)**: Marco Mattuschka, Jacopo Bonari, Max von Danwitz, Alexander Popp
- **Copyright**: Copyright © 2026 Marco Mattuschka, Jacopo Bonari, Max von Danwitz, Alexander Popp (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.12969 (`arXiv:2603.12969`, `arXiv:2603.12969v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations reside in `namespace Papers.arxiv_2603_12969` and are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero open-conjecture hypotheses, and zero external megatheorems:

- **Formalized mathematical content (Sections 1, 2, 3, 4, and 6)**:
  - **Continuous transport, sensor averaging, and adjoint PDE duality (Section 2.1)**: disjoint inflow/characteristic/outflow decomposition of $\partial\Omega$ on `EuclideanSpace ℝ (Fin d)`; parameter curves $\gamma : [0, T] \to \mathbb{R}_{\ge 0} \times \Omega$; literal and repaired radially symmetric contaminant shape functions (`ansatzSourceLiteral`, `ansatzSource`, `ansatzSourceSmooth`) with center identifiability; smooth radially symmetric bump functions (`IsSensorBump`, `exists_isSensorBump`) and the bounded linear space-time observation operator `spaceTimeObsCLM : Lp ℝ 2 (spaceTimeMeasure T Ω) →L[ℝ] EuclideanSpace ℝ (Fin Nobs)` with explicit Hilbert–Schmidt operator-norm bound; smooth adjoint right-hand side regularity (`contDiff_adjointRhs`, Remark 1); and classical forward/adjoint advection–diffusion operators with pointwise Lagrange–Green divergence identity, boundary normal-flux cancellation, and temporal integration by parts.
  - **Spatial Lagrange finite elements, SUPG stabilization, and discrete forward–adjoint dynamics (Section 2.2)**: continuous nodal Lagrange bases (`IsNodalLagrangeBasis`, inhabited on arbitrary nonempty open domains $\Omega \subseteq \mathbb{R}^d$), mass matrix positive definiteness (`massMatrix_posDef`), stiffness and $P_1$ SUPG streamline-diffusion positive semidefiniteness, compact-support skew-symmetry vs. outflow accretivity of the advection matrix, SUPG stabilization parameter `supgTau` and local Péclet regime split, mass-matrix $L^2$-projection (`l2ProjCoeff`, `ansatzSourceDiscrete`) with Galerkin orthogonality and Pythagorean optimality, unconditional invertibility of the implicit-Euler SUPG forward and adjoint step matrices, and exact discrete space-time summation-by-parts adjoint duality (`discretePtoLM_inner_eq_adjoint_pairing`, `fem_discretePto_adjoint_duality`).
  - **Radon atomic measures, sparse $\ell_1$ subproblem, PDAP Algorithm 1, and late-activation bias (Sections 1, 2.2, 2.3, 3, and 6)**: finite Dirac-sum Radon measures (`atomicSourceMeasure`) whose Bochner shape integrals and total variation mass recover `paramToSourceTerm` and `totalL1Penalty`; global minimizer existence, universal uniqueness of reconstructed sensor observations and $\ell_1$ source budget, strict convexity under forward-observable injectivity, and necessary and sufficient KKT complementarity for the finite-candidate objective `finiteSubproblemObj`; rigorous proof that strict temporal signal attenuation shifts every non-negative $\ell_1$-regularized minimizer to the later step (`temporalAttenuation_shifts_minimizer_to_later_step`); and the complete Primal-Dual-Active-Point iteration (`IsPdapStep`, `IsPdapRun`) with termination `tol`-suboptimality certificate (global nodal optimality at `tol = 0`), strict single-step descent $\ge \mathrm{tol}^2 / (2 L_{\max})$, explicit finite-iteration termination bound $\le (L_{\max} \|\mathbf{d}\|_2^2) / (\sigma^2 \mathrm{tol}^2)$, and an end-to-end two-dimensional campus moving-source pipeline witness (`exists_campus_moving_source_pipeline_witness`).
  - **Three-dimensional wind-tunnel geometry and diffusivity calibration (Section 4)**: upstream and downstream buffer dimensions ($l_{\mathrm{u}} = 5 h_{\max}$, $l_{\mathrm{d}} = 15 h_{\max}$), six-decade diffusivity grid $\vec{\kappa} = \{10^{-5}, \dots, 1\}$, three-dimensional streamwise collocation line (`collocationPoint`) in `EuclideanSpace ℝ (Fin 3)`, discrete MOX/PID mean-squared calibration cost (`calibrationObjective`, `calibrationMSE`), and a 3D steady Gaussian-plume witness attaining a simultaneous strict unique minimum for both sensor types at $\kappa_3 = 10^{-2}$.
- **Empirical simulation and outlook boundary (Sections 3, 4.1–4.2, 5, and 6)**:
  - Automated OpenStreetMap campus mesh files and synthetic `FEniCS` simulation plots (Section 3), external CAD building models, `Ansys-Fluent` mosaic meshes, $k$-$\omega$ turbulence fields, and experimental MOX/PID wind-tunnel reading arrays (Sections 4.1–4.2), and future-work discussion of Ensemble Kalman Filtering, reduced-order modeling, and urban digital twins (Sections 5–6) are not included as raw datasets in the `arXiv:2603.12969` LaTeX archive; their mathematical equations, parameter specifications, and algorithmic properties are formalized directly.

## Section-to-Module Mapping

| Manuscript Section | Lean Module | Highlights |
|:--- |:--- |:--- |
| Section 2.1 (Eq. ($\mathcal{P}_{\mathcal{K}}$), Eq. (2), Eq. ($\mathcal{P}_{\mathcal{Q}}$), Remark 1) & Section 2.3 (Eq. (8)) | `Papers/arxiv_2603_12969/ContinuousModel.lean` | Boundary partition $\Gamma_+ \cup \Gamma_0 \cup \Gamma_-$, literal & repaired shape functions, `IsSensorBump`, `spaceTimeObsCLM`, Lagrange–Green PDE duality |
| Section 2.2 (spatial FEM, SUPG, $L^2$-projection) | `Papers/arxiv_2603_12969/FiniteElement.lean` | `IsNodalLagrangeBasis`, `massMatrix_posDef`, `stiffnessMatrix`, `advectionMatrix`, `supgMatrix`, `supgTau`, `l2ProjCoeff`, `ansatzSourceDiscrete` |
| Section 2.2 (Eq. (3), Eq. (4)) | `Papers/arxiv_2603_12969/DiscreteDynamics.lean` | `forwardStepMatrix`, `adjointStepMatrix`, unconditional invertibility, `discretePtoLM`, `discreteAdjointLM`, discrete summation-by-parts duality |
| Sections 1, 2.2, 2.3 & 3 (Eq. ($\mathcal{P}(\vec{m})$), Eq. (6), Eq. ($\mathcal{P}(\vec{x})$)) | `Papers/arxiv_2603_12969/SparseObjective.lean` | `atomicSourceMeasure`, `paramToSourceTerm`, `finiteSubproblemObj` existence/uniqueness/KKT, `temporalAttenuation_shifts_minimizer_to_later_step` |
| Sections 2.3, 3 & 6 (Algorithm 1) | `Papers/arxiv_2603_12969/PdapAlgorithm.lean` | PDAP Steps 1–8, `pdap_termination_suboptimality_bound`, `pdap_strict_descent_of_not_terminates`, `isPdapRun_exists_termination`, campus pipeline witness |
| Section 4 (Eqs. (9)–(10)) | `Papers/arxiv_2603_12969/Calibration.lean` | `upstreamBuffer`, `downstreamBuffer`, `calibrationKappa`, `collocationPoint`, `calibrationMSE`, 3D MOX/PID calibration witness |
| Paper umbrella | `Papers/arxiv_2603_12969.lean` | Public re-export and top-level mathematical overview |

See `## Formalization Notes` for formalization notes and statement discrepancies with compiling Lean separation witnesses.
