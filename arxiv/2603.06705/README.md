# Constructal Evolution as a Nonsmooth Dynamical System (`arXiv:2603.06705v1`)

Lean 4 formalization and formal disproof suite for Pascal Stiefenhofer, *Constructal Evolution as a
Nonsmooth Dynamical System: Stability and Selection of Flow Architectures* (`arXiv:2603.06705v1`,
`math.DS`).

**Summary (Refuted Key Results in Core Sections)**: While the paper's set-valued dynamical
carriers, standing assumptions, fast-transport elliptic access reduction, nonsmooth Clarke
dissipation integral inequality, convex stationarity characterization, and single-level elemental
aspect-ratio optimization are mathematically sound and formalized positively, **six numbered claims
in Section 2** (`Proposition 2.11`, `Proposition 2.14`, `Theorem 2.17`, `Theorem 2.18`,
`Proposition 2.20`, and `Proposition 2.22(ii)`) as well as three analytical claims in Section 3's
Bejan hierarchy application are **mathematically false under all stated standing and local
hypotheses**. Every refuted claim is formally disproved in Lean 4 on canonical Euclidean spaces
(`EuclideanSpace ℝ (Fin n)`) accompanied by non-vacuity proofs verifying all joint standing
assumptions, using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero
`sorry`.

## Module Architecture

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2603_06705/Defs.lean` | Canonical Euclidean state space `ArchSpace n`, Filippov solution predicates (`IsFilippovSolutionOn`, `IsFilippovSolution`), Assumptions 2.1, 2.2, 2.3/2.10, 2.5, 2.12 (including Eq. (41) on $\mathrm{int}(K)$ and Eq. (42) on $K$), 2.13, and 2.16, Properties 2.6 and 2.7 (`IsForwardInvariant`, `IsForwardCompleteOn`), `constructalAccessFunctional`, `projectedSubgradientMap`, `kktResidualSq`, `euclideanMatrixMeasure` (via `Matrix.IsHermitian.maxEigenvalue`), `filippovRegularization`, `clarkeLimitJacobian`, and `conformalNorm`. |
| `Papers/arxiv_2603_06705/PersistenceAndAccess.lean` | Compact velocity bounds, finite-horizon Lipschitz regularity and half-open `[0, T)` horizon limits (`exists_horizon_limit_of_viable_isFilippovSolutionOn`), separation between weak Nagumo viability and strong forward invariance (`not_isForwardInvariant_closedUnitBallField`), Lax–Milgram fast-transport uniqueness and Lipschitz continuity (`fastTransportSol`, `lipschitzOnWith_fastTransportSol`), Lipschitz regularity and minimum attainment of `constructalAccessFunctional` (`exists_isMinOn_constructalAccessFunctional`), nonsmooth Clarke chain-rule dissipation (`resistance_sub_le_neg_integral_psi`), Proposition 2.22(i) and (iii) (convexity on any open neighborhood $U \supseteq K$), and Remark 2.15 matrix-measure convexity (`convexOn_euclideanMatrixMeasure`). |
| `Papers/arxiv_2603_06705/DissipationAndContractionDisproofs.lean` | Formal Euclidean counterexamples and disproofs of Proposition 2.11 (`not_projected_subgradient_sufficiency`, `not_projected_subgradient_constructal_dissipation`), Proposition 2.14 (`joint_assumptions_coupledEllipsoid`, `not_constant_mobility_contraction_bound`), and Proposition 2.20 (`not_gradient_type_structural_contraction` with $C^1(M)$, and full 1D calculus verification `scalar_variable_mobility_counterexample`). |
| `Papers/arxiv_2603_06705/StabilityDisproofs.lean` | Smooth-interior boundary-sliding 2D counterexample on $K = [1, 2] \times [-1, 1]$ satisfying all standing and local assumptions including nonempty interior and Eq. (41) on $\mathrm{int}(K)$ (`joint_assumptions_boundaryRect`), admitting three distinct boundary equilibria (`three_equilibria_boundarySlideField`), and formally refuting Theorem 2.17 (`not_global_incremental_exponential_stability`) and Proposition 2.22(ii) (`not_universal_equilibrium_resistance_limit`). |
| `Papers/arxiv_2603_06705/SelectionAndBejanDisproofs.lean` | Bistable 1D piecewise-$C^1$ regime field (`bistableRegimeField`) and switching surface (`bistableSwitchingSet`) whose proven Filippov regularization (`filippovRegularization_bistableRegimeField`) and Clarke limit Jacobian (`clarkeLimitJacobian_bistableRegimeField`) satisfy strong forward invariance, forward completeness, dissipation, metric regularity, and uniform Euclidean and weighted contraction (`joint_assumptions_bistableFilippov`) yet refute Theorem 2.18 (`not_constructal_architecture_selection`), plus Section 3's sound elemental optimization (`isMinOn_bejanNormalizedCost`) and formal disproofs of the Bejan prefactor, branching-number, and sign-descent contraction claims. |
| `Papers/arxiv_2603_06705.lean` | Root umbrella module re-exporting all submodules. |

## Theorem Correspondence Ledger

| Paper Item | `.tex` Line | Lean Declaration(s) | Status |
| :--- | :--- | :--- | :--- |
| Assumption 2.1 (`ass:filippov_regularity`) | `paper_00-5.tex:219` | `Papers.arxiv_2603_06705.IsFilippovRegularOn` | Formalized + inhabited (`joint_assumptions_coupledEllipsoid`) |
| Assumption 2.2 (`ass:viability`) | `paper_00-5.tex:236` | `Papers.arxiv_2603_06705.IsViableOn` | Formalized + inhabited (`joint_assumptions_boundaryRect`) |
| Assumption 2.3 / 2.10 (`ass:dissipation`) | `paper_00-5.tex:274`, `:731` | `Papers.arxiv_2603_06705.HasConstructalDissipation`, `Papers.arxiv_2603_06705.stationaryBalanceSet`, `Papers.arxiv_2603_06705.clarkeDirDerivReal_of_hasStrictFDerivAt` | Formalized + inhabited (`joint_assumptions_bistableFilippov`) |
| Assumption 2.4 (`ass:timescale`) & Eq. (11) (`eq:Clarke_R`) | `paper_00-5.tex:408`, `:446` | `Papers.arxiv_2603_06705.fastTransportSol`, `Papers.arxiv_2603_06705.clarkeDirDerivReal` | Formalized + proved via Lax–Milgram |
| Assumption 2.5 (`ass:finite_architecture`) | `paper_00-5.tex:458` | `Papers.arxiv_2603_06705.IsFiniteArchitecture` | Formalized + inhabited (`joint_assumptions_coupledEllipsoid`) |
| Property 2.6 (`prop:forward_invariance`) | `paper_00-5.tex:516` | `Papers.arxiv_2603_06705.IsForwardInvariant`, `Papers.arxiv_2603_06705.not_isForwardInvariant_closedUnitBallField` | Formalized; weak viability vs strong invariance separated |
| Property 2.7 (`prop:forward_completeness`) | `paper_00-5.tex:526` | `Papers.arxiv_2603_06705.IsForwardCompleteOn`, `Papers.arxiv_2603_06705.lipschitzOnWith_of_viable_isFilippovSolutionOn`, `Papers.arxiv_2603_06705.exists_horizon_limit_of_viable_isFilippovSolutionOn`, `Papers.arxiv_2603_06705.isForwardCompleteOn_closedUnitBallField` | Proved (finite-horizon Lipschitz bound, `[0, T)` horizon limit, and non-toy completeness producer) |
| Assumptions 2.8 / 2.9 (`eq:access_functional`) | `paper_00-5.tex:650`, `:672` | `Papers.arxiv_2603_06705.fastTransportSol`, `Papers.arxiv_2603_06705.lipschitzOnWith_fastTransportSol`, `Papers.arxiv_2603_06705.constructalAccessFunctional`, `Papers.arxiv_2603_06705.exists_isMinOn_constructalAccessFunctional` | Proved via Lax–Milgram |
| Proposition 2.11 (`prop:dissipation_sufficient`) | `paper_00-5.tex:817` | `Papers.arxiv_2603_06705.projectedSubgradientMap`, `Papers.arxiv_2603_06705.kktResidualSq`, `Papers.arxiv_2603_06705.projected_subgradient_counterexample_norm`, `Papers.arxiv_2603_06705.not_projected_subgradient_sufficiency`, `Papers.arxiv_2603_06705.not_projected_subgradient_constructal_dissipation` | Refuted (formally disproved) |
| Assumption 2.12 (`ass:resistance_driven`) | `paper_00-5.tex:1033` | `Papers.arxiv_2603_06705.IsResistanceDrivenAdjustment` | Formalized + inhabited (`joint_assumptions_boundaryRect`) |
| Assumption 2.13 (`ass:R_curvature`) | `paper_00-5.tex:1064` | `Papers.arxiv_2603_06705.HasUniformResistanceCurvature` | Formalized + inhabited (`joint_assumptions_coupledEllipsoid`) |
| Proposition 2.14 (`prop:transport_contraction`) | `paper_00-5.tex:1086` | `Papers.arxiv_2603_06705.coupledJacobianMat_euclideanMatrixMeasure_ge`, `Papers.arxiv_2603_06705.not_constant_mobility_contraction_bound` | Refuted (formally disproved) |
| Remark 2.15 (`rem:filippov_contraction_extension`) | `paper_00-5.tex:1139` | `Papers.arxiv_2603_06705.convexOn_euclideanMatrixMeasure`, `Papers.arxiv_2603_06705.euclideanMatrixMeasure_convexHull_le` | Proved |
| Assumption 2.16 (`ass:metric_regular`) | `paper_00-5.tex:1208` | `Papers.arxiv_2603_06705.IsMetricRegular`, `Papers.arxiv_2603_06705.conformalNorm` | Formalized + inhabited (`joint_assumptions_boundaryRect`) |
| Theorem 2.17 (`thm:global_contraction`) | `paper_00-5.tex:1252` | `Papers.arxiv_2603_06705.three_equilibria_boundarySlideField`, `Papers.arxiv_2603_06705.not_global_incremental_exponential_stability` | Refuted (formally disproved) |
| Theorem 2.18 (`thm:constructal_selection`) | `paper_00-5.tex:1390` | `Papers.arxiv_2603_06705.filippovRegularization`, `Papers.arxiv_2603_06705.clarkeLimitJacobian`, `Papers.arxiv_2603_06705.filippovRegularization_bistableRegimeField`, `Papers.arxiv_2603_06705.clarkeLimitJacobian_bistableRegimeField`, `Papers.arxiv_2603_06705.joint_assumptions_bistableFilippov`, `Papers.arxiv_2603_06705.not_constructal_architecture_selection` | Refuted (formally disproved) |
| Assumption 2.19 (`ass:weight_regularity`) | `paper_00-5.tex:1616` | `Papers.arxiv_2603_06705.continuousOn_conformalNorm_of_continuousOn`, `Papers.arxiv_2603_06705.resistance_sub_le_neg_integral_psi` | Proved (conformal weight continuity and nonsmooth Clarke integral dissipation) |
| Proposition 2.20 (`prop:contraction_sufficient`) | `paper_00-5.tex:1738` | `Papers.arxiv_2603_06705.not_gradient_type_structural_contraction`, `Papers.arxiv_2603_06705.scalar_variable_mobility_counterexample` | Refuted (formally disproved) |
| Remark 2.21 (`rem:structural_interpretation_contraction`) | `paper_00-5.tex:1877` | `Papers.arxiv_2603_06705.coupledJacobianMat_euclideanMatrixMeasure_ge` | Refuted in Euclidean metric when $M, \nabla^2 \mathcal{R}$ do not commute |
| Proposition 2.22(i) (`prop:resistance_convergence`) | `paper_00-5.tex:1912` | `Papers.arxiv_2603_06705.resistance_antitone_and_bddBelow`, `Papers.arxiv_2603_06705.exists_tendsto_resistance_atTop`, `Papers.arxiv_2603_06705.integral_psi_le_resistance_drop` | Proved |
| Proposition 2.22(ii) (`prop:resistance_convergence`) | `paper_00-5.tex:1922` | `Papers.arxiv_2603_06705.not_universal_equilibrium_resistance_limit` | Refuted (formally disproved) |
| Proposition 2.22(iii) (`prop:resistance_convergence`) | `paper_00-5.tex:1931` | `Papers.arxiv_2603_06705.isMinOn_of_clarke_stationary_convex` | Proved |
| Section 3 Eqs. (87)–(88) (`eq:Ci_over_mi_in_ri`, `eq:ri_opt_general`) | `paper_00-5.tex:2099` | `Papers.arxiv_2603_06705.bejanNormalizedCost`, `Papers.arxiv_2603_06705.bejanOptAspectRatio`, `Papers.arxiv_2603_06705.isMinOn_bejanNormalizedCost` | Proved |
| Section 3 Eqs. (90), (95), (98) (`eq:alpha_beta_choice`, `eq:R_total`, `eq:sign_descent`) | `paper_00-5.tex:2141`, `:2222`, `:2264` | `Papers.arxiv_2603_06705.not_bejan_prefactor_aspect_ratio_identification`, `Papers.arxiv_2603_06705.not_bejan_total_resistance_minimized_at_opt`, `Papers.arxiv_2603_06705.signDescent_regime_jacobian_matrixMeasure_zero` | Refuted (formally disproved) |

## Refuted Key Results

- **Property 2.6 (`paper_00-5.tex:516, 590-592`, `arXiv:2603.06705v1`)**: weak Nagumo viability ($F(x) \cap T_K(x) \neq \emptyset$) does not imply universal forward invariance of all Filippov trajectories, formally disproved under standard Lean axioms by `Papers.arxiv_2603_06705.not_isForwardInvariant_closedUnitBallField` (non-vacuity: `Papers.arxiv_2603_06705.isFiniteArchitecture_unitIntervalArch`, `Papers.arxiv_2603_06705.isFilippovRegularOn_closedUnitBallField`, `Papers.arxiv_2603_06705.isViableOn_closedUnitBallField`).
- **Proposition 2.11 (`paper_00-5.tex:817`, `arXiv:2603.06705v1`)**: formally disproved under standard Lean axioms by `Papers.arxiv_2603_06705.not_projected_subgradient_sufficiency` and `Papers.arxiv_2603_06705.not_projected_subgradient_constructal_dissipation` (non-vacuity: `Papers.arxiv_2603_06705.symmUnitInterval_nonempty_isClosed_convex`, `Papers.arxiv_2603_06705.projected_subgradient_counterexample_norm`).
- **Proposition 2.14 (`paper_00-5.tex:1086`, `arXiv:2603.06705v1`)**: formally disproved under standard Lean axioms by `Papers.arxiv_2603_06705.not_constant_mobility_contraction_bound` (non-vacuity: `Papers.arxiv_2603_06705.joint_assumptions_coupledEllipsoid`).
- **Theorem 2.17 (`paper_00-5.tex:1252`, `arXiv:2603.06705v1`)**: formally disproved under standard Lean axioms by `Papers.arxiv_2603_06705.not_global_incremental_exponential_stability` (non-vacuity: `Papers.arxiv_2603_06705.joint_assumptions_boundaryRect`).
- **Theorem 2.18 (`paper_00-5.tex:1390`, `arXiv:2603.06705v1`)**: formally disproved under standard Lean axioms by `Papers.arxiv_2603_06705.not_constructal_architecture_selection` (non-vacuity and genuine Filippov/Clarke-Jacobian coupling: `Papers.arxiv_2603_06705.filippovRegularization_bistableRegimeField`, `Papers.arxiv_2603_06705.clarkeLimitJacobian_bistableRegimeField`, `Papers.arxiv_2603_06705.joint_assumptions_bistableFilippov`).
- **Proposition 2.20 (`paper_00-5.tex:1738`, `arXiv:2603.06705v1`)**: formally disproved under standard Lean axioms by `Papers.arxiv_2603_06705.not_gradient_type_structural_contraction` and `Papers.arxiv_2603_06705.scalar_variable_mobility_counterexample`.
- **Proposition 2.22(ii) (`paper_00-5.tex:1922`, `arXiv:2603.06705v1`)**: formally disproved under standard Lean axioms by `Papers.arxiv_2603_06705.not_universal_equilibrium_resistance_limit` (non-vacuity: `Papers.arxiv_2603_06705.joint_assumptions_boundaryRect`).
- **Section 3 Bejan hierarchy identities (`paper_00-5.tex:2141-2348`, `arXiv:2603.06705v1`)**: formally disproved under standard Lean axioms by `Papers.arxiv_2603_06705.not_bejan_prefactor_aspect_ratio_identification`, `Papers.arxiv_2603_06705.not_bejan_total_resistance_minimized_at_opt`, and `Papers.arxiv_2603_06705.signDescent_regime_jacobian_matrixMeasure_zero`.

## Formalization Notes

### Summary of Disproved Claims (`paper_00-5.tex:817`, `:1086`, `:1252`, `:1390`, `:1738`, `:1922`)

- **Proposition 2.11 (`paper_00-5.tex:817`, `arXiv:2603.06705v1`)**: On $K = [-1, 1] \subset \mathbb{R}^1$ with $\mathcal{R}(x) = \|x\|$ at $x = 0$, the stationary residual vanishes ($\Psi(0) = 0$) while $e_0 \in F(0) = \Pi_{T_K(0)}(-\partial_C \mathcal{R}(0))$ satisfies $\mathcal{R}^\circ(0; e_0) = 1 > 0 = -\Psi(0)$, formally disproved by `Papers.arxiv_2603_06705.not_projected_subgradient_sufficiency` and `Papers.arxiv_2603_06705.not_projected_subgradient_constructal_dissipation`.
- **Proposition 2.14 (`paper_00-5.tex:1086`, `arXiv:2603.06705v1`)**: On the compact convex ellipsoid $K = \{\mathcal{R} \le 1\} \subset \mathbb{R}^2$ with $\mathcal{R}(x) = \frac{11}{4} x_0^2 + \frac{9}{2} x_0 x_1 + \frac{11}{4} x_1^2$ ($\lambda = 1$) and constant symmetric mobility $M = \mathrm{diag}(1, 10) \succeq I_2$ ($m = 1$), all standing and local hypotheses hold (`Papers.arxiv_2603_06705.joint_assumptions_coupledEllipsoid`) yet $J = -M \nabla^2 \mathcal{R}$ has Euclidean matrix measure $\mu(J) \ge \frac{55}{17} > -1 = -m\lambda$, formally disproved by `Papers.arxiv_2603_06705.not_constant_mobility_contraction_bound`.
- **Theorem 2.17 (`paper_00-5.tex:1252`, `arXiv:2603.06705v1`)**: On $K = [1, 2] \times [-1, 1] \subset \mathbb{R}^2$ (nonempty interior) with $\mathcal{R}(x) = \frac{1}{2}((x_0 - 3)^2 + x_1^2)$ ($\lambda = 1$), state-dependent symmetric mobility $M(x) \succeq I_2$ ($m = 1$), $W \equiv I_2$, smooth-regime gradient identity Eq. (41) on $\mathrm{int}(K)$, and boundary Filippov sliding, all standing and local assumptions hold (`Papers.arxiv_2603_06705.joint_assumptions_boundaryRect`) while constant solutions at equilibria $(2, -1/2)$ and $(2, 1/2)$ remain at constant distance $1$, formally disproved by `Papers.arxiv_2603_06705.not_global_incremental_exponential_stability`.
- **Theorem 2.18 (`paper_00-5.tex:1390`, `arXiv:2603.06705v1`)**: On $K = [-1, 1] \subset \mathbb{R}^1$, the piecewise-$C^1$ field `bistableRegimeField` ($f_-(x) = -x_0 - 1$ for $x_0 < 0$, $f_+(x) = -x_0 + 1$ for $x_0 > 0$) across the closed measure-zero switching set `bistableSwitchingSet` $= \{x_0 = 0\}$ has Filippov regularization `bistableFilippovField` (`filippovRegularization_bistableRegimeField`) and Clarke limit Jacobian `clarkeLimitJacobian` equal to $\{-I_1\}$ everywhere (`clarkeLimitJacobian_bistableRegimeField`), satisfying persistence, dissipation ($\mathcal{R}(x) = \frac{1}{4}(1 - x_0^2)^2$), metric regularity ($W \equiv I_1$), and uniform Euclidean and weighted contraction ($\mu(A) = -1 \le -1$, `Papers.arxiv_2603_06705.joint_assumptions_bistableFilippov`) yet admitting multiple equilibria $\pm e_0, 0 \in K$, formally disproved by `Papers.arxiv_2603_06705.not_constructal_architecture_selection`.
- **Proposition 2.20 (`paper_00-5.tex:1738`, `arXiv:2603.06705v1`)**: Including the $C^1$ regularity hypothesis $M_j \in C^1(\mathcal{N}; \mathbb{R}^{n \times n})$, the claimed variable-mobility Jacobian matrix-measure bound $\mu(\nabla f_j(x)) \le -m\lambda + \frac{L_M}{2}\|\nabla \mathcal{R}(x)\|$ fails both for constant anisotropic mobility ($L_M = 0$) in $\mathbb{R}^2$ at $\nabla \mathcal{R}(0) = 0$ and in one dimension ($n = 1$) on $\mathcal{N} = (0, 2)$ with $\mathcal{R}(x) = \frac{1}{2}x_0^2$ and $M_1(x) = 3 - x_0$ at $x_0 = 7/4$ (with full formal verification of (S1)–(S3) and the regime Fréchet derivative), formally disproved by `Papers.arxiv_2603_06705.not_gradient_type_structural_contraction` and `Papers.arxiv_2603_06705.scalar_variable_mobility_counterexample`.
- **Proposition 2.22 (`paper_00-5.tex:1922`, `arXiv:2603.06705v1`)**: Part (ii)'s claim that $\mathcal{R}(x(t))$ converges to a single equilibrium resistance value $\mathcal{R}^\ast$ across all admissible trajectories fails on the multi-equilibrium 2D boundary-sliding system where equilibria $(2, 0)$ and $(2, 1/2)$ have distinct resistances $\frac{1}{2} \neq \frac{5}{8}$, formally disproved by `Papers.arxiv_2603_06705.not_universal_equilibrium_resistance_limit` (while standalone Parts (i) and (iii) are proved positively).

### Proposition 2.11 (`paper_00-5.tex:817`) — Reversed Subdifferential Support Inequality

Proposition 2.11 claims that for every locally Lipschitz $\mathcal{R}$ on a nonempty closed convex
$K \subset \mathbb{R}^n$, the projected Clarke subgradient map
$F(x) = \Pi_{T_K(x)}(-\partial_C \mathcal{R}(x))$ satisfies
$\sup_{v \in F(x)} \mathcal{R}^\circ(x; v) \le -\mathrm{dist}^2(0, \partial_C \mathcal{R}(x) + N_K(x))$.
In the proof (`paper_00-5.tex:910`), the identity
$\mathcal{R}^\circ(x; v) = \max_{\xi \in \partial_C \mathcal{R}(x)} \langle \xi, v \rangle$ is
replaced with the reversed inequality $\mathcal{R}^\circ(x; v) \le \langle \zeta, v \rangle$ for the
particular subgradient $\zeta$ generating $v = \Pi_{T_K(x)}(-\zeta)$. At $x = 0 \in [-1, 1]$ with
$\mathcal{R}(x) = \|x\|$, $\partial_C \mathcal{R}(0) = [-1, 1]$ contains both $0$ (giving
$\Psi(0) = 0$) and $-e_0$ (giving $v = e_0 \in F(0)$ with $\mathcal{R}^\circ(0; e_0) = 1 > 0$), as
proved in `Papers.arxiv_2603_06705.projected_subgradient_counterexample_norm`,
`Papers.arxiv_2603_06705.not_projected_subgradient_sufficiency`, and
`Papers.arxiv_2603_06705.not_projected_subgradient_constructal_dissipation`.

### Proposition 2.14 (`paper_00-5.tex:1086`) — Non-Commuting Anisotropic Mobility and Hessian

Proposition 2.14 asserts that if $M = M^\top \succeq m I$ and $\nabla^2 \mathcal{R}(x) \succeq \lambda I$,
then $J(x) = -M \nabla^2 \mathcal{R}(x)$ has Euclidean matrix measure $\mu(J(x)) \le -m\lambda$
because its symmetric part $-\frac{1}{2}(M H + H M)$ supposedly satisfies
$M H + H M \succeq 2 m \lambda I$ (`paper_00-5.tex:1129`). For non-commuting symmetric positive
definite matrices $M = \mathrm{diag}(1, 10) \succeq I_2$ and
$H = \begin{pmatrix} 11/2 & 9/2 \\ 9/2 & 11/2 \end{pmatrix} \succeq I_2$, the Jordan product has a
strictly negative eigenvalue, yielding $\mu(-M H) \ge \frac{55}{17} > 0 > -1$ on the compact convex
ellipsoid $K = \{\mathcal{R} \le 1\}$ (`Papers.arxiv_2603_06705.joint_assumptions_coupledEllipsoid`,
`Papers.arxiv_2603_06705.coupledJacobianMat_euclideanMatrixMeasure_ge`,
`Papers.arxiv_2603_06705.not_constant_mobility_contraction_bound`).

### Theorem 2.17 (`paper_00-5.tex:1252`) and Proposition 2.22(ii) (`paper_00-5.tex:1922`) — Multiple Boundary Equilibria

Assumption 2.12 (`IsResistanceDrivenAdjustment`, `paper_00-5.tex:1033-1056`) requires
$F(x) = \{-M(x)\nabla \mathcal{R}(x)\}$ on smooth interior regimes (Eq. (41)) and
$F(x) \subseteq -M(x)\partial_C \mathcal{R}(x) + T_K(x)$ on $K$ (Eq. (42)), rather than normal-cone
variational projection $-M(x)\partial_C \mathcal{R}(x) - N_K(x)$, and Theorem 2.17 never assumes
metric compatibility $W(x) = M(x)^{-1}$. On $K = [1, 2] \times [-1, 1]$ with
$\mathcal{R}(x) = \frac{1}{2}((x_0 - 3)^2 + x_1^2)$ ($\lambda = 1$), $W \equiv I_2$, and symmetric
mobility $M(x) = \begin{pmatrix} 10 & \psi(x_1) \\ \psi(x_1) & 2 \end{pmatrix} \succeq I_2$ ($m = 1$)
where $\psi(s) = 2s - \frac{2}{9}s(1 - 4s^2)^2$, boundary Filippov sliding on $x_0 = 2$ satisfies
every standing and local assumption including Eq. (41) on $\mathrm{int}(K)$
(`Papers.arxiv_2603_06705.joint_assumptions_boundaryRect`) while producing three equilibria
$(2, -1/2)$, $(2, 0)$, and $(2, 1/2)$ with distinct resistances $\frac{5}{8}, \frac{1}{2}, \frac{5}{8}$
(`Papers.arxiv_2603_06705.three_equilibria_boundarySlideField`,
`Papers.arxiv_2603_06705.not_global_incremental_exponential_stability`,
`Papers.arxiv_2603_06705.not_universal_equilibrium_resistance_limit`).

### Theorem 2.18 (`paper_00-5.tex:1390`) — Singular Switching Expansion Missed by Clarke Limit Jacobians

Theorem 2.18 defines $\mathcal{A}(x) = \mathrm{co}\{\lim_{k \to \infty} \nabla f(x_k) : x_k \notin \Sigma\}$
(Eqs. (38)–(39), `paper_00-5.tex:1016-1028`, `clarkeLimitJacobian`) and claims that
$\mu(A) \le -\nu < 0$ for all $A \in \mathcal{A}(x)$ forces incremental contraction and a unique
equilibrium in $K$. However, a discontinuous outward jump across a switching surface produces a
positive singular distributional derivative invisible to almost-everywhere smooth-regime Jacobians:
for `bistableRegimeField` ($f_-(x) = -x_0 - 1$ for $x_0 < 0$, $f_+(x) = -x_0 + 1$ for $x_0 > 0$) on
$K = [-1, 1]$ with switching surface `bistableSwitchingSet` $= \{x_0 = 0\}$ and
$\mathcal{R}(x) = \frac{1}{4}(1 - x_0^2)^2$, its Filippov regularization is `bistableFilippovField`
(`filippovRegularization_bistableRegimeField`) and its Clarke limit Jacobian is
$\mathcal{A}(x) = \{-I_1\}$ everywhere (`clarkeLimitJacobian_bistableRegimeField`) with
$\mu(-I_1) = -1$, yet $-e_0, 0, +e_0 \in K$ are three distinct equilibria
(`Papers.arxiv_2603_06705.joint_assumptions_bistableFilippov`,
`Papers.arxiv_2603_06705.not_constructal_architecture_selection`).

### Proposition 2.20 (`paper_00-5.tex:1738`) — Missing Factor of $2$ Even in Dimension $n = 1$

Beyond failing for $L_M = 0$ in dimension $n = 2$ with $M \in C^1(\mathcal{N}; \mathbb{R}^{n \times n})$
(`Papers.arxiv_2603_06705.not_gradient_type_structural_contraction`), Proposition 2.20 fails even
in dimension $n = 1$ where all matrices commute: in `paper_00-5.tex:1868`, the symmetric part of the
mobility-derivative rank-one term $B(x)$ satisfies
$\langle v, B_{\mathrm{sym}}(x) v \rangle \le L_M \|\nabla \mathcal{R}(x)\| \|v\|^2$ rather than
$\frac{L_M}{2} \|\nabla \mathcal{R}(x)\| \|v\|^2$. On $\mathcal{N} = (0, 2) \subset \mathbb{R}^1$
with $\mathcal{R}(x) = \frac{1}{2}x_0^2$ ($\lambda = 1$) and $M_1(x) = 3 - x_0$ ($m = 1, L_M = 1$),
at $x_0 = 7/4$ we formally verify (S1)–(S3) and the regime Fréchet derivative $\nabla f_1(7/4) = (1/2)$,
giving $\mu(\nabla f_1(7/4)) = \frac{1}{2} > -\frac{1}{8} = -m\lambda + \frac{L_M}{2}\|\nabla \mathcal{R}(7/4)\|$
(`Papers.arxiv_2603_06705.scalar_variable_mobility_counterexample`).

### Property 2.6 (`paper_00-5.tex:516`) and Section 3 Bejan Hierarchy (`paper_00-5.tex:2141`)

Weak Nagumo viability ($F(x) \cap T_K(x) \neq \emptyset$) guarantees existence of at least one
viable trajectory (`Papers.arxiv_2603_06705.isForwardCompleteOn_closedUnitBallField`), whereas
universal forward invariance of *every* Filippov trajectory requires $F(x) \subseteq T_K(x)$ and
fails on the closed unit ball under the constant unit-ball velocity field
(`Papers.arxiv_2603_06705.not_isForwardInvariant_closedUnitBallField`). In Section 3, substituting
$(\alpha_1, \beta_1) = (1/4, 1/2)$ and $(\alpha_2, \beta_2) = (1/2, 1/2)$ (Eq. (90)) into Eq. (88)
yields square-root conductivity ratios rather than linear ratios
(`Papers.arxiv_2603_06705.not_bejan_prefactor_aspect_ratio_identification`), the coupled
two-level resistance Eq. (95) with $A_2 = n_2 A_1$ has strictly positive partial derivative at
$n_{2,\mathrm{opt}} = 2 K_0 / K_2$ (`Papers.arxiv_2603_06705.not_bejan_total_resistance_minimized_at_opt`),
and piecewise-constant sign descent Eq. (98) has zero Jacobian ($\mu(0) = 0$) in every smooth
regime (`Papers.arxiv_2603_06705.signDescent_regime_jacobian_matrixMeasure_zero`).

## Source & Attribution

This directory contains an adapted Lean 4 formalization and mathematical audit of the following
work:

- **Title**: *Constructal Evolution as a Nonsmooth Dynamical System: Stability and Selection of Flow Architectures*
- **Author**: Pascal Stiefenhofer (Newcastle University, United Kingdom)
- **Copyright**: Copyright (c) 2026 Pascal Stiefenhofer
- **Source**: https://arxiv.org/abs/2603.06705 (`arXiv:2603.06705v1`, submitted 5 March 2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  https://creativecommons.org/licenses/by/4.0/
  (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Pursuant to Section 5 of CC BY 4.0, the original work is provided
  "as-is" and "as-available" without warranties of any kind.
- **Modifications / Adaptation Notice**: Adapted from the LaTeX manuscript into Lean 4 definitions,
  machine-checked proofs of the sound persistence, fast-transport, and dissipation foundations, and
  machine-checked counterexample disproofs of the mathematically false propositions and theorems;
  no endorsement by the original author is implied.
