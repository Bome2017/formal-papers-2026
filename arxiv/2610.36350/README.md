# Hidden Convexity in Multi-Retailer Cold-Chain Allocation (`arXiv:2610.36350v2`)

Lean 4 (`v4.36.0`, `module` system) formalization of *Hidden Convexity in Multi-Retailer
Cold-Chain Allocation: A Cholesky-Spectral Second-Order Cone Programming Approach*
(`arXiv:2610.36350v2`, compiled from
`research_v2.tex`
strictly before `\end{document}`). All formal declarations live in namespace
`Papers.arxiv_2610_36350` and are exported via
[`Papers.arxiv_2610_36350`](Papers/arxiv_2610_36350/).

## Formalization Notes

The following discrepancies between literal formulations in `arXiv:2610.36350v2`
(`research_v2.tex`,
2026-10-26) and mathematically valid statements were encountered during formalization. Each entry
cites the exact compiled location in `research_v2.tex`, describes the issue in factual terms, gives
a compiling Lean counterexample (in `namespace Papers.arxiv_2610_36350`) on genuine regular
objects satisfying all standing assumptions of the paper, and identifies the corresponding repaired
Lean theorem.

---

### 1. Unboundedness of literal `SOCP(ρ)`, sign reversal in Eq. (11), and zero-coefficient slack in Theorem 4.4(a)

- **Source location (`arXiv:2610.36350v2`)**: Section 4.3, `SOCP(ρ)`
  (lines 545–550), Theorem 4.4(a)–(b) / Eq. (11)
  (lines 552–568), and Appendix A.2 (lines 1478–1491).
- **Note**:
  1. `SOCP(ρ)` constrains $(y_i, z_i)$ only by $z_{i,j} \ge y_{i,j}^2$ and
     $T_i y_i \in \mathcal{X}_i$, without an upper bound $z_{i,j} \le R_{T_i}^2$. Whenever
     $\mathcal{J}_-(\rho) = \{j : \lambda_{i,j} < \rho\}$ is nonempty and $\mathcal{X}_i$ is
     nonempty, the coefficient $\lambda_{i,j} - \rho < 0$ allows sending $z_{i,j} \to +\infty$ while
     keeping $y_i$ fixed, driving the objective of `SOCP(ρ)` to $-\infty$ (whereas
     Appendix A.2 implicitly imposes $z_{i,j} \le R_{T_i}^2$ in the proof).
  2. Eq. (11) writes $0 \le \rho_i^{\mathrm{relax}}(\rho) - \psi_i(\rho)$,
     whereas a minimization relaxation satisfies $\psi_i^{\mathrm{relax}}(\rho) \le \psi_i(\rho)$,
     i.e. $0 \le \psi_i(\rho) - \psi_i^{\mathrm{relax}}(\rho)$.
  3. Theorem 4.4(a) states that $z_{i,j}^\star = (y_{i,j}^\star)^2$ holds for
     all $j$ at any optimal solution $(y_i^\star, z_i^\star)$ whenever $\lambda_{i,j} \ge \rho$
     for all $j$. At a boundary index with $\lambda_{i,j} = \rho$, the coefficient
     $\lambda_{i,j} - \rho$ vanishes, so a tight optimal solution $z_{i,j}^\star = (y_{i,j}^\star)^2$
     always exists while arbitrary optimal solutions may carry strict slack $z_{i,j}^\star > (y_{i,j}^\star)^2$;
     strict equality holds at every optimal solution whenever $\lambda_{i,j} > \rho$.
- **Compiling Lean counterexamples**:
  - `Papers.arxiv_2610_36350.literal_socp_unbounded_below_of_neg_index` and
    `Papers.arxiv_2610_36350.exists_regular_literal_socp_unbounded_below` in
    [`CholeskySpectralSOCP.lean`](Papers/arxiv_2610_36350/CholeskySpectralSOCP.lean) construct an explicit non-commuting
    regular $2$-dimensional agent (`noncommutingAgentParams`, $\Sigma H \ne H \Sigma$, compact
    convex $\mathcal{X} = [0, 1]^2$, strictly positive denominator $D(x) \ge 1$) at $\rho = 7$
    showing `socpRelaxObjective` achieves values $< M$ on `socpFeasibleSet` for every $M \in \mathbb{R}$.
  - `Papers.arxiv_2610_36350.exists_regular_socpBoundedValue_lt_dinkelbachValue` in
    [`CholeskySpectralSOCP.lean`](Papers/arxiv_2610_36350/CholeskySpectralSOCP.lean) witnesses on a regular $1$-dimensional
    agent ($\Sigma = b b^\top + \operatorname{diag}(1/2) = I_1$, $H = I_1$, $a = 3$, $\alpha = 4$,
    $c = 0$, $\gamma = 1$, $\mathcal{X} = [0, 1]$, $R_T = 1$, $\rho = 2$) that
    `socpBoundedValue p D 1 2 < dinkelbachValue p 2` ($1 < 2$).
  - `Papers.arxiv_2610_36350.exists_regular_socp_slack_at_zero_coeff` in
    [`CholeskySpectralSOCP.lean`](Papers/arxiv_2610_36350/CholeskySpectralSOCP.lean) witnesses strict optimal slack
    $z_0^\star = 1 \ne 0 = (y_0^\star)^2$ at $\rho = 1 = \lambda_0$.
- **Amended statements**:
  - `Papers.arxiv_2610_36350.socp_relaxation_exact_of_ge` proves exactness of values, existence of
    a tight optimizer with $z_j^\star = (y_j^\star)^2$, and forced tightness whenever $\lambda_j > \rho$;
  - `Papers.arxiv_2610_36350.socp_bounded_duality_gap_bound` and
    `Papers.arxiv_2610_36350.socp_duality_gap_bound_of_isCompact` in
    [`CholeskySpectralSOCP.lean`](Papers/arxiv_2610_36350/CholeskySpectralSOCP.lean) enforce $y_j^2 \le z_j \le R_T^2$
    (`socpBoundedFeasibleSet`) and prove
    $0 \le \psi(\rho) - \psi^{\mathrm{relax}}(\rho) \le R_T^2 \sum_{j \in \mathcal{J}_-(\rho)} |\lambda_j - \rho|$.

---

### 2. Sufficiency of $\lambda_{i,j} \ge \rho_i^\star$ for exactness along the full Dinkelbach loop

- **Source location (`arXiv:2610.36350v2`)**: Section 4.3, Corollary 4.5
  (lines 579–584).
- **Note**:
  Corollary 4.5 assumes $\lambda_{i,j} \ge \rho_i^\star$ for all $j$ (via small $\sigma$ and large
  $\beta_k / \gamma_i$) and concludes that the SOCP relaxation is exact along the entire Dinkelbach
  loop. Because exact Dinkelbach iterates satisfy $\rho_0 \ge \rho_1 \ge \cdots \ge \rho_i^\star$,
  an early iterate $\rho_0 > \rho_i^\star$ (e.g. from the uniform initialization in Algorithm 1) can
  satisfy $\lambda_{i,j} < \rho_0$ even when $\lambda_{i,j} \ge \rho_i^\star$. Additionally, the
  formalization takes $\rho_0 \le \lambda_{i,j}$ directly as an explicit hypothesis rather than
  deriving $\rho_0 \le \lambda_{i,j}$ from the informal $(\sigma, \beta_k/\gamma_i)$ regime
  condition.
- **Compiling Lean counterexample**:
  - `Papers.arxiv_2610_36350.exists_dinkelbach_init_violating_exactness_above_opt` in
    [`CholeskySpectralSOCP.lean`](Papers/arxiv_2610_36350/CholeskySpectralSOCP.lean) constructs a regular $1$-dimensional
    agent ($\Sigma = H = I_1$, $\lambda_0 = 1$, $a = 2$, $\alpha = 0$, $c = 0$, $\gamma = 1$,
    $\mathcal{X} = [0, 2]$) where the global minimum at $x^\star = 0$ gives
    $\rho^\star = 0 < 1 = \lambda_0$, while uniform initialization $x_0 = 1$ gives
    $\rho_0 = 3/2 > 1 = \lambda_0$.
- **Formalized statement**:
  - `Papers.arxiv_2610_36350.socp_exact_along_dinkelbach_of_init_le` in
    [`CholeskySpectralSOCP.lean`](Papers/arxiv_2610_36350/CholeskySpectralSOCP.lean) proves that whenever $\rho_0 \le \lambda_j$
    for all $j$ and $(\rho_k)$ is antitone, $\rho_k \le \lambda_j$ holds at every iteration $k$.

---

### 3. Non-uniqueness of the inner Dinkelbach minimizer when $\det M_i(\rho) \ne 0$

- **Source location (`arXiv:2610.36350v2`)**: Appendix A.4, proof of Lemma 5.1
  (lines 1512–1514).
- **Note**:
  Appendix A.4 states that non-uniqueness of the inner minimizer of $N_i(x) - \rho D_i(x)$ over
  $\mathcal{X}_i$ occurs only at values of $\rho$ where $\det M_i(\rho) = 0$. When $M_i(\rho)$ is
  indefinite or negative definite, $\det M_i(\rho)$ can be nonzero while the constrained quadratic
  attains its minimum at multiple boundary/extreme points of the compact polytope $\mathcal{X}_i$.
- **Compiling Lean counterexample**:
  - `Papers.arxiv_2610_36350.exists_nonsingular_nonunique_dinkelbach_minimizer` in
    [`DinkelbachConvergence.lean`](Papers/arxiv_2610_36350/DinkelbachConvergence.lean) exhibits a regular $1$-dimensional
    agent ($\Sigma = H = I_1$, $a = 1$, $\alpha = 0$, $c = 0$, $\gamma = 1$,
    $\mathcal{X} = [0, 1]$) at $\rho = 2$: $M(2) = -I_1$ is nonsingular ($\det M(2) = -1 \ne 0$),
    and $N(x) - 2 D(x) = -x^2 + x - 2$ achieves its minimum $-2$ at both $x_1 = 0$ and $x_2 = 1$.
- **Formalized statement**:
  - `Papers.arxiv_2610_36350.hasDerivAt_dinkelbachValue_of_unique_minimizer` in
    [`DinkelbachConvergence.lean`](Papers/arxiv_2610_36350/DinkelbachConvergence.lean) assumes uniqueness of the global
    inner minimizer directly (matching the hypothesis already stated in the body of Lemma 5.1,
    lines 683–685).

---

### 4. Algorithmic update vs. proof residual equation in Theorem 5.2(c)

- **Source location (`arXiv:2610.36350v2`)**: Section 4.4, Algorithm 1 Step 4 (line 631);
  Section 5.1, Theorem 5.2(c) (lines 714–727); Appendix A.4 (lines 1529–1538).
- **Note**:
  Algorithm 1 computes $\rho_{k+1} \leftarrow N_i(T_i y_i^{(k)}) / D_i(T_i y_i^{(k)})$ from an SOCP
  solution $(y_i^{(k)}, z_i^{(k)})$, whereas Appendix A.4 analyzes the residual inexact-Newton
  formula $\psi_i^R(\rho_k) + \psi_i'(\rho_k)(\rho_{k+1} - \rho_k) = 0$. When the box-bounded SOCP
  relaxation is strictly inexact ($\psi_i^R(\rho_k) < \psi_i(\rho_k)$), these two update formulas
  produce different numbers.
- **Compiling Lean counterexample**:
  - `Papers.arxiv_2610_36350.exists_primal_ratio_ne_inexact_newton_step` in
    [`DinkelbachConvergence.lean`](Papers/arxiv_2610_36350/DinkelbachConvergence.lean) constructs a regular $1$-dimensional
    agent ($\Sigma = H = I_1$, $a = 3$, $\alpha = 4$, $c = 0$, $\gamma = 1$, $\mathcal{X} = [0, 1]$,
    $R_T = 1$) at $\rho = 2$: the unique exact minimizer is $x^\star = 0$ with $\psi(2) = 2$ and
    $\psi'(2) = -1$, while the box-bounded SOCP optimizer $(y_0, z_0) = (0, 1)$ gives
    $\psi^R(2) = 1 < 2$ (satisfying the forcing bound with $\kappa = 1/2$), yielding primal ratio
    $N(0)/D(0) = 4 \ne 3 = 2 - \psi^R(2)/\psi'(2)$.
- **Formalized statement**:
  - `Papers.arxiv_2610_36350.inexact_dinkelbach_local_convergence_and_limsup` in
    [`DinkelbachConvergence.lean`](Papers/arxiv_2610_36350/DinkelbachConvergence.lean) formalizes the inexact-Newton
    sequence defined explicitly by `IsInexactDinkelbachSeq`
    ($\psi^R(\rho_k) + \psi'(\rho_k)(\rho_{k+1} - \rho_k) = 0$ and
    $0 \le \psi(\rho_k) - \psi^R(\rho_k) \le \kappa |\psi(\rho_k)|$).

---

### 5. Stationary VI solution of Eq. (2) vs. global GNEP equilibrium of Eq. (7)

- **Source location (`arXiv:2610.36350v2`)**: Section 3.3, Proposition 3.2
  (lines 446–452) and Appendix A.3 (lines 1493–1501).
- **Note**:
  Proposition 3.2 assumes only continuity and boundedness of $\varphi_i$ on
  $\mathcal{C}$ and concludes that Eq. (7) has a variational equilibrium characterized by
  the first-order variational inequality Eq. (2). Because $\varphi_i$ is in general
  non-convex (Remark 3.1), a point satisfying the first-order VI Eq. (2)
  need not be a global best response in the GNEP Eq. (7). (Additionally, existence of
  $\nabla_{x_i} \varphi_i$ relies on nonvanishing denominators $D_i(x_i) \ne 0$ on $\mathcal{C}$.)
- **Compiling Lean counterexample**:
  - `Papers.arxiv_2610_36350.exists_ve_not_gnep_of_nonconvex_efficiency` in
    [`VariationalEquilibrium.lean`](Papers/arxiv_2610_36350/VariationalEquilibrium.lean) constructs a regular $1$-agent
    $1$-subgroup model ($\Sigma = H = I_1$, $a = 0$, $\alpha = 3$, $c = 0$, $\gamma = 1$,
    $\mathcal{X} = [0, 2]$, $R = 10$, $\varphi(x) = (x^2 + 3)/(x^2 + 1)$) where $x^\star = 0$
    satisfies $\varphi'(0) = 0$ (hence solves Eq. (2)), yet $\varphi(0) = 3 > 2 = \varphi(1)$.
- **Amended statements**:
  - `Papers.arxiv_2610_36350.MultiAgentModel.exists_variationalEquilibrium` proves existence of a
    solution to the VI Eq. (2) whenever $D_i \ne 0$ on $\mathcal{C}$;
  - `Papers.arxiv_2610_36350.MultiAgentModel.isGNEPSolution_of_isVariationalEquilibrium_of_pseudoconvex`
    proves that under first-order pseudoconvexity of each $\varphi_i$, every solution of Eq. (2)
    is a global GNEP equilibrium of Eq. (7).

---

### 6. Jump discontinuity of $r(\mu)$ across $0$ in Proposition 5.3

- **Source location (`arXiv:2610.36350v2`)**: Section 5.2, Eq. (12) and
  Proposition 5.3 (lines 750–764), and Appendix A.5 (lines 1542–1550).
- **Note**:
  Proposition 5.3 and Appendix A.5 infer existence of a complementarity solution
  $\mu^\star \ge 0$ to Eq. (12) ($0 \le \mu^\star \perp -r(\mu^\star) \ge 0$) from
  monotonicity of $r(\mu)$, stating that $r$ is continuous. Because $\varphi_i$ is non-convex,
  the penalized best-response correspondence $\arg\min_{x_i \in \mathcal{X}_i}\{\varphi_i(x_i) + \mu\, x_i^\top \Sigma_i x_i\}$
  can admit multiple global minimizers at a critical multiplier $\mu$ and jump discontinuously
  across $r(\mu) = 0$, leaving Eq. (12) with no solution for any penalized
  best-response selection $x(\mu)$.
- **Compiling Lean counterexample**:
  - `Papers.arxiv_2610_36350.exists_regular_no_complementaritySol_of_jump` in
    [`VariationalEquilibrium.lean`](Papers/arxiv_2610_36350/VariationalEquilibrium.lean) constructs a regular $1$-agent
    $1$-subgroup model ($\Sigma = b b^\top + \operatorname{diag}(1/2) = I_1$, $H = I_1$, $a = 1$,
    $\alpha = 3$, $c = 0$, $\gamma = 1$, $\varphi(t) = (t^2 + t + 3)/(t^2 + 1)$,
    $\mathcal{X} = [0, 1]$, $R = 1/2$, Slater feasible at $x = 0$): penalized best-response
    selections exist, yet every selection satisfies $x(\mu) = 1$ for $\mu < 1/2$ ($r(\mu) = 1/2 > 0$)
    and $x(\mu) = 0$ for $\mu > 1/2$ ($r(\mu) = -1/2 < 0$), with $x(1/2) \in \{0, 1\}$, so **no**
    selection admits $\mu^\star \ge 0$ solving Eq. (12).
- **Formalized statement**:
  - `Papers.arxiv_2610_36350.MultiAgentModel.exists_complementaritySol_of_unique_bestResponse` (and
    `MultiAgentModel.exists_complementaritySol_and_unique_binding`) in
    [`VariationalEquilibrium.lean`](Papers/arxiv_2610_36350/VariationalEquilibrium.lean) prove existence of a complementarity
    solution $\mu^\star \ge 0$ (unique on the binding branch $r(\mu^\star) = 0$) when each
    $\mathcal{X}_i$ is compact, $D_i \ne 0$, Slater feasibility holds ($\exists x \in \prod_i \mathcal{X}_i, \sum_i x_i^\top \Sigma_i x_i < R$),
    and penalized best responses are unique for every $\mu \ge 0$ (yielding continuity of $r$).

---

### 7. Bisection error bound in initial distance $|\mu_0 - \mu^\star|$ in Theorem 5.4(b)

- **Source location (`arXiv:2610.36350v2`)**: Section 5.2, Theorem 5.4(b)
  (lines 775–780) and Appendix A.5 (lines 1559–1563).
- **Note**:
  Theorem 5.4(b) writes the bisection bound as
  $|\mu_k - \mu^\star| \le 2^{-k} |\mu_0 - \mu^\star|$, whereas Appendix A.5 explains that bisection
  halves the bracket $[a_k, b_k]$, giving $|\mu_k - \mu^\star| \le 2^{-k} (b_0 - a_0)$. When the
  initial midpoint $\mu_0 = (a_0 + b_0)/2$ lies closer to $\mu^\star$ than $2^{-k}(b_0 - a_0)$ (for
  example at $k = 1$), $|\mu_1 - \mu^\star| > \tfrac{1}{2}|\mu_0 - \mu^\star|$ can occur.
- **Compiling Lean counterexamples**:
  - `Papers.arxiv_2610_36350.exists_bisection_violating_initial_point_bound` and the regular
    multi-agent penalized best-response instance
    `Papers.arxiv_2610_36350.exists_model_bisection_violating_init_bound` in
    [`MultiplierIteration.lean`](Papers/arxiv_2610_36350/MultiplierIteration.lean) ($n = d = 1$,
    $\Sigma = b b^\top + \operatorname{diag}(1/2) = I_1$ with $b = [\sqrt{1/2}]$, $H = I_1$,
    $\varphi(x) = (x^2 - 2x + 4)/(x^2 + 4)$, $\mathcal{X} = [0, 3]$, $R = 1/4$, initial bracket
    $[0, 1]$ with continuous strictly decreasing aggregate risk residual on $[0, \infty)$ and
    unique root $\mu^\star = 120/289$): $\mu_0 = 1/2$ satisfies $|\mu_0 - \mu^\star| = 49/578$,
    while $\mu_1 = 1/4$ gives $|\mu_1 - \mu^\star| = 191/1156 > (1/2) \cdot (49/578) = 49/1156$.
- **Formalized statement**:
  - `Papers.arxiv_2610_36350.bisection_bracket_error_bound` in
    [`MultiplierIteration.lean`](Papers/arxiv_2610_36350/MultiplierIteration.lean) proves the bracket-width contraction
    $b_k - a_k = 2^{-k}(b_0 - a_0)$ and $|\mu_k - \mu^\star| \le 2^{-k}(b_0 - a_0)$.

---

### 8. Metric subregularity vs. strong regularity for local single-valuedness in Theorem 5.6

- **Source location (`arXiv:2610.36350v2`)**: Section 5.3, Theorem 5.6
  (lines 809–818) and Appendix A.6 (lines 1566–1581).
- **Note**:
  Theorem 5.6 assumes only the metric-subregularity constraint qualification at
  the reference variational equilibrium and concludes that the parameterized solution map is
  single-valued and locally Lipschitz in a neighborhood of the reference parameter, while Appendix
  A.6 appeals to strong-regularity calculus (Mordukhovich 2024, Ch. 9). Even strong metric
  subregularity / isolated calmness of the KKT generalized equation at the reference pair
  $(w_0, p_0)$ does not prevent multi-valuedness at arbitrarily nearby perturbed parameters
  $p \ne p_0$.
- **Compiling Lean counterexample**:
  - `Papers.arxiv_2610_36350.exists_coldChain_subregular_not_locally_single_valued` in
    [`StabilityCounterexample.lean`](Papers/arxiv_2610_36350/StabilityCounterexample.lean) constructs an explicit regular
    polyhedral `MultiAgentModel 1 1` ($\Sigma_0 = b_0 b_0^\top + \operatorname{diag}(1/2) = I_1$,
    $H_0 = I_1$, $\mathcal{X} = [1, 2]$, $R_0 = 10$, reference solution $w_0 = (1, 0)$ at
    $p_0 = (10, b_0, I_1)$) whose cold-chain KKT generalized equation
    $\Phi(w) = G(w, p_0) + N_{K_{\mathrm{pd}}}(w)$ (`coldChainKKTMap`, `TauCeti.hilbertNormalCone`)
    satisfies $0 \in \Phi(w_0)$ and `VariationalAnalysis.IsStronglyMetricallySubregularAt Φ w₀ 0`,
    yet for every $r_w > 0$ and $\delta > 0$ there is a positive-definite cost-matrix perturbation
    $p \in B(p_0, \delta)$ admitting two distinct KKT solutions $w_1 \ne w_2$ in $B(w_0, r_w)$.
- **Amended statements**:
  - `Papers.arxiv_2610_36350.primal_dual_lipschitz_stability_of_strongRegularity` and
    `Papers.arxiv_2610_36350.coldChain_primal_dual_lipschitz_stability` in
    [`PrimalDualStability.lean`](Papers/arxiv_2610_36350/PrimalDualStability.lean) derive local single-valuedness and
    primal–dual Lipschitz stability (including $|\mu(R') - \mu(R)| \le L_\mu |R' - R|$) under
    strong regularity (`IsStronglyRegularColdChainKKT`) of the linearized KKT variational inequality,
    instantiated on an explicit non-commuting $2$-retailer, $2$-subgroup regular cold-chain model in
    `Papers.arxiv_2610_36350.exists_coldChain_stronglyRegular_stability_witness` in
    [`StabilityWitness.lean`](Papers/arxiv_2610_36350/StabilityWitness.lean).

---

### 9. Uncoupled inner Dinkelbach work in Corollary 5.5

- **Source location (`arXiv:2610.36350v2`)**: Section 5.3, Corollary 5.5 (lines 796–807).
- **Note**:
  Corollary 5.5 describes an outer VE/bisection loop in which each outer step solves $n$
  $\mu_k$-penalized best-response subproblems via inner Dinkelbach loops. In the formalization
  (`Papers.arxiv_2610_36350.hsdi_coupled_total_complexity` and
  `Papers.arxiv_2610_36350.hsdi_bisection_total_complexity` in
  [`Complexity.lean`](Papers/arxiv_2610_36350/Complexity.lean)), the outer VE/bisection step count is multiplied by the
  uncoupled, unpenalized per-agent Dinkelbach work sum for `M.agents i` rather than explicitly
  modeling a fresh $\mu_k$-penalized inner Dinkelbach loop at each outer iteration $k$.

## Source & Attribution

- **Title**: *Hidden Convexity in Multi-Retailer Cold-Chain Allocation: A Cholesky-Spectral
  Second-Order Cone Programming Approach*
- **Author(s)**: Thinh Nguyen Hoang Pham, Boris Mordukhovich, Son Hoang Truong, Ngoc Anh Tran,
  Quyen Phuong Le (preprint author listing: Pham Nguyen Hoang Thinh, Boris S. Mordukhovich, Hoang
  Truong Son, Tran Anh Ngoc, Le Phuong Quyen)
- **Source**: [https://arxiv.org/abs/2610.36350](https://arxiv.org/abs/2610.36350) (`arXiv:2610.36350v2`,
  `math.OC`, 2026-10-26)
- **Copyright**: Copyright © 2026 Thinh Nguyen Hoang Pham, Boris Mordukhovich, Son Hoang Truong, Ngoc
  Anh Tran, Quyen Phuong Le (retained by the authors under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/)
  ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its
  disclaimer of warranties and limitation of liability (Section 5 of
  [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv-2610.36350.lean` and
  `Papers/arxiv-2610.36350/*.lean`) and accompanying `README.md` files are a
  modified, AI-generated Lean 4 adaptation of the source preprint: informal definitions, assumptions,
  lemmas, propositions, theorems, and proofs were translated and formalized in Lean 4 (with
  discrepancies between literal manuscript statements and verified theorems documented in
  `## Formalization Notes`). No endorsement by, or affiliation with, the original authors or
  licensors is implied.

## Scope

Every declaration in `Papers.arxiv_2610_36350` is proved using **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external axiomatized
megatheorems, and zero open-conjecture hypotheses.

- **Formalized scope (Sections 2–5, Appendices A–B)**:
  - Arrhenius one-factor risk structure (Eqs. (3)–(4)),
    quadratic-fractional efficiency (Eq. (5)), polyhedral individual constraints, shared
    risk budget (Eq. (6)), GNEP (Eq. (7)), regularity (Assumption 4.1),
    and concrete non-commuting $(\Sigma_i, H_i)$ witnesses (Remark 4.3).
  - Cholesky–spectral simultaneous diagonalisation without commutativity (Theorem 4.2)
    constructing $T = L^{-\top} U$ and $\Lambda = \mathrm{diag}(\lambda_j \ge 0)$ via unique
    positive-diagonal Cholesky factorization and the real spectral theorem.
  - Rotated second-order cone lifting (`SOCP(ρ)` via
    `ProperCone.rotatedSecondOrderCone ℝ`), exactness for $\lambda_j \ge \rho$
    (Theorem 4.4(a)), closed-form duality gap bound on the box-bounded relaxation
    $y_j^2 \le z_j \le R_T^2$ (Theorem 4.4(b)), and loopwise monotonicity under
    $\lambda_j \ge \rho_0$ (Corollary 4.5).
  - Dinkelbach value function regularity (Lemma 5.1: concavity, two-sided slope bounds,
    Lipschitz continuity and Lipschitz inverse, unique root, and Danskin/envelope derivative),
    global monotone, $Q$-superlinear, $Q$-quadratic, and inexact-Newton $R$-linear convergence
    (Theorem 5.2), and complexity composition (Proposition 4.8,
    Corollary 5.5).
  - Non-quasiconvexity of $\varphi$ (Remark 3.1), variational equilibrium existence
    and uniqueness (Proposition 3.2 via Brouwer/Hartman–Stampacchia), aggregate risk
    monotonicity and scalar complementarity (Eq. (12), Proposition 5.3),
    projected pseudo-gradient contraction, bisection, and scalar Newton convergence
    (Theorem 5.4).
  - Primal–dual Lipschitz stability of the cold-chain KKT system under strong regularity
    (Theorem 5.6), instantiated constructively at a non-commuting strongly regular
    cold-chain KKT equilibrium and contrasted with a subregularity counterexample on
    `coldChainKKTMap`.
  - Multi-factor, period-block, and positive market-impact ($\beta > 0$) extensions
    (Section 6), exact dairy $Q_{10}$ loading and spectrum ratios (`10/3` and `100/9`), and
    joint intended-domain equilibrium witnesses for both calibrated 5-retailer dairy regimes
    (Tables 5–6).
- **Excluded / computational material (Section 7)**:
  - Section 7 (experiments E1–E6) reports Python/SciPy/CVXPY/ECOS benchmark
    tables, LHS scaling regressions, bootstrap plots, and finite-difference estimates of $L_\mu$.
    These empirical software runs are not simulated in Lean, whereas the underlying model
    parameters (Appendix B) and analytical theorems are verified formally.
  - Complexity theorems (Proposition 4.8, Corollary 5.5) derive inner
    Dinkelbach linear contraction (`dinkelbach_exact_linear_contraction`,
    `dinkelbach_inexact_linear_contraction`) and outer VE / bisection contraction
    (`MultiAgentModel.ve_projected_iteration_rate`, `bisection_bracket_error_bound`) internally from
    the formalized convergence results, taking only the cited $O(d^{3.5} \log(1/\varepsilon))$
    interior-point SOCP solve cost as an input parameter.

## Section-to-Module Mapping

| Source Location (`research_v2.tex`) | Topic | Module | Key Declarations (`Papers.arxiv_2610_36350.*`) |
|:--- |:--- |:--- |:--- |
| Section 3, Eqs. (3)–(7), Assumption 4.1, Remark 4.3 | One-factor risk, efficiency ratio, shared budget, GNEP, regularity witness | [`Defs.lean`](Papers/arxiv_2610_36350/Defs.lean) | `arrheniusLoading`, `oneFactorRiskMatrix`, `coAllocationCostMatrix`, `AgentParams`, `AgentParams.IsRegular`, `polyhedralFeasibleSet`, `polyhedralBox`, `MultiAgentModel`, `MultiAgentModel.jointFeasibleSet`, `MultiAgentModel.IsGNEPSolution`, `noncommutingAgentParams`, `noncommutingMultiAgentModel_jointFeasibleSet_props` |
| Section 4, Theorem 4.2, Eqs. (10)–(11), `SOCP(ρ)`, Theorem 4.4, Corollary 4.5, Appendix A.1–A.2 | Cholesky–spectral transform, rotated SOC lifting, exactness, box-bounded gap bound | [`CholeskySpectralSOCP.lean`](Papers/arxiv_2610_36350/CholeskySpectralSOCP.lean) | `CholeskySpectralDiag`, `choleskySpectralDiag`, `choleskySpectralDiag_chol_unique`, `simultaneous_diagonalization_of_posDef_posSemidef`, `AgentParams.simultaneous_diagonalization`, `mem_rotatedSecondOrderCone_sq_iff`, `socp_relaxation_exact_of_ge`, `exists_regular_socp_slack_at_zero_coeff`, `literal_socp_unbounded_below_of_neg_index`, `exists_regular_literal_socp_unbounded_below`, `socp_bounded_duality_gap_bound`, `socp_duality_gap_bound_of_isCompact`, `exists_regular_socpBoundedValue_lt_dinkelbachValue`, `socp_exact_along_dinkelbach_of_init_le`, `exists_dinkelbach_init_violating_exactness_above_opt` |
| Remark 3.1, Eq. (2), Proposition 3.2, Eq. (12), Proposition 5.3, Theorem 5.4(a), Appendix A.3 & A.5 | Fractional gradient, VE existence/uniqueness, aggregate risk monotonicity, projected VI contraction | [`VariationalEquilibrium.lean`](Papers/arxiv_2610_36350/VariationalEquilibrium.lean) | `AgentParams.efficiencyGrad`, `AgentParams.hasFDerivAt_efficiency_innerSL`, `MultiAgentModel.IsVariationalEquilibrium`, `MultiAgentModel.exists_variationalEquilibrium`, `MultiAgentModel.unique_variationalEquilibrium_of_strictlyMonotone`, `MultiAgentModel.isGNEPSolution_of_isVariationalEquilibrium_of_pseudoconvex`, `exists_regular_not_quasiconvexOn_efficiency`, `exists_ve_not_gnep_of_nonconvex_efficiency`, `MultiAgentModel.aggregateRiskResidual_antitone`, `MultiAgentModel.aggregateRiskResidual_strict_lt_of_interior`, `MultiAgentModel.exists_complementaritySol_and_unique_binding`, `MultiAgentModel.exists_complementaritySol_of_unique_bestResponse`, `exists_regular_no_complementaritySol_of_jump`, `ve_projected_iteration_contraction`, `MultiAgentModel.ve_projected_iteration_rate` |
| Theorem 5.4(b), Appendix A.5 | Scalar multiplier bisection and $Q$-superlinear scalar Newton convergence | [`MultiplierIteration.lean`](Papers/arxiv_2610_36350/MultiplierIteration.lean) | `bisectionBracket`, `bisectionIter`, `bisection_bracket_error_bound`, `exists_bisection_violating_initial_point_bound`, `exists_model_bisection_violating_init_bound`, `scalar_newton_q_superlinear`, `scalar_newton_local_q_superlinear` |
| Section 5.1, Lemma 5.1, Theorem 5.2, Appendix A.4 | Dinkelbach value regularity, Danskin derivative, exact/inexact convergence rates | [`DinkelbachConvergence.lean`](Papers/arxiv_2610_36350/DinkelbachConvergence.lean) | `concaveOn_dinkelbachValue`, `dinkelbachValue_sub_bounds`, `strictAnti_dinkelbachValue`, `lipschitzWith_dinkelbachValue`, `abs_sub_le_inv_mul_abs_dinkelbachValue_sub`, `exists_lipschitz_inverse_dinkelbachValue`, `existsUnique_dinkelbachValue_eq_zero`, `hasDerivAt_dinkelbachValue_of_unique_minimizer`, `continuousAt_deriv_dinkelbachValue_of_locally_unique`, `exists_nonsingular_nonunique_dinkelbach_minimizer`, `dinkelbach_newton_update_eq`, `dinkelbach_global_monotone_convergence`, `dinkelbach_exact_along_socp_exact`, `dinkelbach_q_superlinear_convergence`, `dinkelbach_exact_linear_contraction`, `dinkelbach_q_quadratic_bound`, `dinkelbach_q_quadratic_convergence`, `inexact_dinkelbach_local_convergence_and_limsup`, `dinkelbach_inexact_linear_contraction`, `exists_primal_ratio_ne_inexact_newton_step` |
| Proposition 4.8, Corollary 5.5 | Decoupled HSDI and coupled VE/bisection–HSDI arithmetic complexity | [`Complexity.lean`](Papers/arxiv_2610_36350/Complexity.lean) | `linear_contraction_iteration_bound`, `hsdiStepCount`, `hsdiStepCount_error_and_log_bound`, `hsdi_decoupled_complexity`, `hsdi_decoupled_exact_regime_complexity`, `hsdi_decoupled_inexact_complexity`, `hsdi_coupled_total_complexity`, `hsdi_bisection_total_complexity` |
| Section 5.3, Theorem 5.6, Appendix A.6 | Cold-chain KKT map, VE bridge, $C^2$ smoothness, primal–dual Lipschitz stability under strong regularity | [`PrimalDualStability.lean`](Papers/arxiv_2610_36350/PrimalDualStability.lean) | `PrimalDualSpace`, `StabilityParam`, `pertAgent`, `coldChainPrimalDualSet`, `coldChainKKTMap`, `convex_coldChainPrimalDualSet`, `isVariationalEquilibrium_of_coldChainKKTSol`, `IsStronglyRegularColdChainKKT`, `contDiffAt_coldChainKKTMap`, `primal_dual_lipschitz_stability_of_strongRegularity`, `coldChain_primal_dual_lipschitz_stability` |
| Theorem 5.6, Appendix A.6 | Strongly regular $n = 2, d = 2$ non-commuting polyhedral KKT witness | [`StabilityWitness.lean`](Papers/arxiv_2610_36350/StabilityWitness.lean) | `exists_coldChain_stronglyRegular_stability_witness` |
| Theorem 5.6, Appendix A.6 | Strong metric subregularity vs. local single-valuedness KKT counterexample | [`StabilityCounterexample.lean`](Papers/arxiv_2610_36350/StabilityCounterexample.lean) | `exists_coldChain_subregular_not_locally_single_valued` |
| Section 6 | Multi-factor ($r \ge 2$), block-period, and positive market-impact ($\beta > 0$) extensions | [`ModelExtensions.lean`](Papers/arxiv_2610_36350/ModelExtensions.lean) | `multiFactorRiskMatrix`, `multiFactor_simultaneous_diagonalization`, `multiFactor_socp_duality_gap_bound`, `multiFactor_socp_duality_gap_bound_of_isCompact`, `blockPeriodRiskMatrix`, `periodSlice`, `quadForm_blockPeriodRiskMatrix`, `blockPeriodRiskMatrix_posSemidef`, `blockPeriod_simultaneous_diagonalization`, `marketImpact_simultaneous_diagonalization`, `marketImpact_socp_duality_gap_bound_of_isCompact` |
| Section 3.1, Section 7.1, Appendix B, Tables 5–6 | Dairy $Q_{10}$ order/ratios; Vietnam & United States calibrated joint witnesses | [`MarketCalibration.lean`](Papers/arxiv_2610_36350/MarketCalibration.lean) | `dairyQ10`, `sigmaVN`, `sigmaUS`, `arrheniusLoading_dairy_order`, `loading_vn_div_us_eq`, `loading_vn_sq_div_us_sq_eq`, `calibratedAgentVN`, `calibratedMultiAgentVN`, `calibratedMultiAgentVN_joint_witness`, `calibratedAgentUS`, `calibratedMultiAgentUS`, `calibratedMultiAgentUS_joint_witness` |
