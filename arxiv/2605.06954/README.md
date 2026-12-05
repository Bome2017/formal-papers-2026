# Prescriptive Optimization for Adaptive Auto-insurance Pricing with Telematics Data

Lean 4 formalization (`v4.36.0`) of Qinyang He and Yonatan Mintz, *"Prescriptive Optimization for Adaptive Auto-insurance Pricing with Telematics Data"* (`arXiv:2605.06954v1`, 2026), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All discrepancies recorded below refer to the compiled text of `main.tex` (`arXiv:2605.06954v1`).

1. **Proposition 1 non-expansivity and forward invariance omit $\beta_i^p \eta \le \theta_i^p$ and $\beta_i^y \eta \le \theta_i^y$ (Section II-A, Eqs. (1)–(2); Section III-B, Proposition 1, Eqs. (6)–(13))**:
   - **Compiled source text (`arXiv:2605.06954v1`)**: The behavioral state transitions (Eqs. (1)–(2)) evolve on $\mathcal{S} = [0,1] \times [0, Y_{\max}]$ for controls $c_{i,t} \in [0,\eta] \subseteq [0,1)$. In the proof of Proposition 1 (Section III-B), the paper differentiates the state dynamics, $\frac{\partial p_{i,t+1}}{\partial p_{i,t}} = \theta_i^p - \beta_i^p c_{i,t}$, and argues: *"Since the mean-reversion parameter $\theta_i^p \in (0,1]$ and the discount effect $\beta_i^p c_{i,t} \ge 0$, the partial derivatives are within $[-1,1]$. Consequently, the transition mapping is non-expansive ($L_f \le 1$)."* It also implicitly assumes $h(s,c) \in \mathcal{S}$ in the DP error reduction (Eqs. (7)–(10)).
   - **Note**: Having $\theta_i^p \in (0,1]$ and $\beta_i^p c_{i,t} \ge 0$ does not keep $\theta_i^p - \beta_i^p c_{i,t} \ge -1$ (let alone $\ge 0$ for forward invariance of $\mathcal{S}$): when $\beta_i^p \eta > \theta_i^p$, a positive state $p_{i,t} = 1$ with $P_i = 0$ maps to $\theta_i^p - \beta_i^p c_{i,t} < 0$, exiting $[0,1]$, and when $\beta_i^p \eta > \theta_i^p + 1$ the transition map has Lipschitz constant strictly greater than $1$. Indeed, Sections IV-C–IV-D (Fig. 3(b)) sample $\beta \in (1,3)$ and $\theta \in (0.1, 0.5)$, where $\beta_i^p \eta > \theta_i^p$ occurs for $\eta = 0.2$. Under grid-clamped bilinear interpolation on $[0,1] \times [0,Y_{\max}]$, off-domain next states induce an irreducible approximation gap bounded away from $0$ uniformly in grid spacing $\Delta$.
   - **Formal counterexamples (`Papers/arxiv_2605_06954/GridDP.lean`)**: Using genuine admissible baseline bounds ($B_i = 1 \ge 0$, $P_i = 0 \in [0,1]$, $Y_i = 1000 \in [0, 1000]$, $\beta_i^p \ge 0$, $\beta_i^y = 0$, $\theta_i^p = 1/4 \in (0,1]$, $\theta_i^y = 1 \in (0,1]$, $\eta < 1$):
     - `prop1CexDriver_exit_stateDomain`: at $\beta_i^p = 1$, $\eta = 1/2 < 1$, $c = 1/2$, $s = (1, 1000) \in \mathcal{S}$, `stateStep` yields $(-1/4, 1000) \notin [0,1] \times [0,1000]$.
     - `prop1Cex_lipschitz_gt_one`: at $\beta_i^p = 2$, $\eta = 3/4 < 1$, $c = 3/4$, `stateStep` maps $s_1 = (1, 1000)$ and $s_2 = (0, 1000)$ apart by $\|s_1' - s_2'\|_\infty = 5/4 > 1 = \|s_1 - s_2\|_\infty$.
     - `not_exists_discretization_error_bound_without_invariance`: at $\beta_i^p = 1$, $\eta = 1/2 < 1$, $M = 2$, $\lambda = 0$, $s = (1, 1000)$, $|V_0(s) - \hat{V}_0(s)| \ge 62.25$ for every uniform grid $G$ on $[0,1] \times [0,1000]$, giving a counterexample to any uniform bound $L_v (T - t) \Delta$ as $\Delta \to 0$.
   - **Amended condition (`DriverParams.IsAdmissible`, `Papers/arxiv_2605_06954/ModelAndDP.lean` and `Papers/arxiv_2605_06954/GridDP.lean`)**: Adding $\beta_i^p \eta \le \theta_i^p$ and $\beta_i^y \eta \le \theta_i^y$ yields $\theta_i^p - \beta_i^p c \in [0, 1]$ and $\theta_i^y - \beta_i^y c \in [0, 1]$ for all $c \in [0,\eta]$, ensuring forward invariance of $\mathcal{S}$, $1$-Lipschitz non-expansivity (`norm_stateStep_sub_le`), and the full Proposition 1 bound (`abs_exactValueFun_sub_approxValueFun_le`, `exists_pos_discretization_error_bound`).

2. **Corollary 1 printed numerator omits the horizon factor $M$ and underestimates the feasibility-projection cost (Section III-B, Corollary 1)**:
   - **Compiled source text (`arXiv:2605.06954v1`)**: Corollary 1 states
     $$\frac{J^*_N - J^D_N}{N} \le \frac{(M+1)\mathrm{diam}(\mathcal{Y}) + \max_{i \in \{1,\dots,N\}} B_i}{N},$$
     justifying it by *"$\rho_{\max}$ is bounded by $\mathrm{diam}(\mathcal{Y})$ and $\kappa$ is bounded by $\max_i B_i$."*
   - **Note**:
     - First, each single-driver cost $f_i(\mathbf{c}_i) = \sum_{t=s}^{T-1} (c_{i,t} B_i + p_{i,t+1} y_{i,t+1})$ is a sum over $M = T - s$ periods, so $0 \le f_i(\mathbf{c}_i) \le M (B_i \eta + Y_{\max})$ and the non-convexity radius $\rho(f_i)$ scales linearly with the horizon $M$ rather than being bounded by $\mathrm{diam}(\mathcal{Y}) = Y_{\max}$ independently of $M$.
     - Second, repairing a budget violation of size at most $(M+1)\eta \max_i B_i$ on the index set $\mathbf{I}_{\text{gap}}$ (`|\mathbf{I}_{\text{gap}}| \le M + 1`) by reducing discounts alters future claim probabilities and severities $(p_{i,t+1}, y_{i,t+1})$, whose cumulative cost increase over the $M$ periods scales as $(M + 1) M Y_{\max}$ rather than $\max_i B_i$.
   - **Formal counterexample (`Papers/arxiv_2605_06954/EmpiricalMetricsAndCounterexample.lean`, `not_literal_corollary1_bound`)**: For $N = 20$ identical admissible drivers with $M = 180$, strict sub-unit control cap $\eta = 9/10 < 1$ (inside $[0,1)$ per Section II-A), $Y_{\max} = 1000$, $B_i = 800$, $P_i = 1$, $Y_i = 1000$, $\beta_i^p = 0$, $\beta_i^y = 1$, $\theta_i^p = 1$, $\theta_i^y = 1$, initial state $(1, 1000)$, and budget $B = 80$ (so $\mathrm{diam}(\mathcal{Y}) = Y_{\max} = 1000$ and $\max_i B_i = 800$),
     $$\frac{(M+1) Y_{\max} + \max_i B_i}{N} = \frac{181 \cdot 1000 + 800}{20} = \frac{181800}{20} = 9090,$$
     whereas $J^D_{20} \le 1{,}985{,}400$ (via $\mathbf{c}^{\text{conv}}_{i,t} = \frac{1}{200}$) and $J^*_{20} \ge \frac{232167634669}{100000} = 2{,}321{,}676.34669$, giving
     $$\frac{J^*_{20} - J^D_{20}}{20} \ge \frac{33627634669}{2000000} \approx 16813.82 > 9090.$$
   - **Amended theorem (`Papers/arxiv_2605_06954/DualityGap.lean`, `relativeDualityGap_le_sharp`)**: Zeroing discounts on $\mathbf{I}_{\text{gap}}$ (`|\mathbf{I}_{\text{gap}}| \le M + 1`) yields a strictly feasible primal allocation with uniform bound
     $$J^*_N - J^D_N \le (M + 1) M Y_{\max}, \qquad \frac{J^*_N - J^D_N}{N} \le \frac{(M + 1) M Y_{\max}}{N}.$$

3. **Budget constraint index off-by-one in Eq. (4d) (Section III)**:
   - **Compiled source text (`arXiv:2605.06954v1`)**: Equation (4d) writes $\sum_{i=1}^N c_{i,t+1} B_i \le B$ for $t \in \{s, \dots, T-1\}$, which at $t = T - 1$ references $c_{i,T}$ outside the control vector $\{c_{i,s}, \dots, c_{i,T-1}\}$. Algorithm 1 (Section III-A) and Proposition 2 (Section III-B) use the intended constraint $\sum_{i=1}^N c_{i,t} B_i \le B$ for $t \in \{s, \dots, T-1\}$, which is used in `primalFeasibleSet` (`Papers/arxiv_2605_06954/ModelAndDP.lean`).

## Source & Attribution

- **Title**: *Prescriptive Optimization for Adaptive Auto-insurance Pricing with Telematics Data*
- **Author(s)**: Qinyang He, Yonatan Mintz
- **Copyright**: Copyright © 2026 Qinyang He, Yonatan Mintz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.06954v1 (`arXiv:2605.06954v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes the mathematical framework and theoretical guarantees of `arXiv:2605.06954v1`: the bilinear behavioral state dynamics and sensitivity-learning QCQP (Section II), the multi-period portfolio premium optimization problem (Section III), Lagrangian dual decomposition, exact single-driver Bellman recursion, 2D uniform-grid bilinear interpolation, and Algorithm 1 subgradient update (Section III-A), Proposition 1 (linear-in-horizon discretization error bound, together with sharpness counterexamples without `β * η ≤ θ`), Proposition 2 (Shapley–Folkman duality gap bound and asymptotic vanishing of the relative duality gap), the amended Corollary 1 bound (together with an explicit sub-unit counterexample to the literal printed numerator), and exact verification of the Section IV-B Table I confusion matrix and classification metrics.
- **Unformalized empirical/computational experiments**: The synthetic dataset preprocessing, XGBoost model training (`Optuna` / SMOTE), and multi-year simulation figures of Sections IV-A, IV-C, and IV-D (Figs. 1–4) are empirical machine-learning experiments outside the formal deductive scope.

## Section-to-Module Mapping

| Source Section | Content | Module | Key Declarations |
|---|---|---|---|
| Section II-A, Eqs. (1)–(2) | Bilinear driver behavioral dynamics, state-domain invariance, `1`-Lipschitz non-expansivity | [ModelAndDP.lean](Papers/arxiv_2605_06954/ModelAndDP.lean) | `DriverParams`, `DriverParams.IsAdmissible`, `stateStep`, `stateDomain`, `stateTraj`, `norm_stateStep_sub_le` |
| Section II-B, Eqs. (3a)–(3d) | Absolute-loss sensitivity parameter learning & attainment | [ModelAndDP.lean](Papers/arxiv_2605_06954/ModelAndDP.lean) | `sensitivityLoss`, `SensitivityBox`, `sensitivityFeasibleSet`, `exists_isMinOn_sensitivityLoss` |
| Section III, Eqs. (4a)–(4e); Section III-A, Algorithm 1 | Portfolio primal, Lagrangian relaxation, dual decomposition, Algorithm 1 subgradient update | [ModelAndDP.lean](Papers/arxiv_2605_06954/ModelAndDP.lean) | `driverCost`, `budgetUsage`, `primalObj`, `optimalPrimalCost`, `singleDriverDual`, `pricingDualFun`, `optimalDualCost`, `dualSubgradientStep` |
| Section III-A, Eq. (5); Section III-B, Proposition 1, Eqs. (6)–(13) | Exact Bellman DP, 2D uniform-grid bilinear interpolation, linear-in-horizon discretization bound & `β * η ≤ θ` counterexamples | [GridDP.lean](Papers/arxiv_2605_06954/GridDP.lean) | `exactValueFun`, `UniformGrid2D`, `bilinearInterp`, `approxValueFun`, `abs_exactValueFun_sub_approxValueFun_le`, `exists_pos_discretization_error_bound`, `not_exists_discretization_error_bound_without_invariance` |
| Section III-B, Proposition 2, Eqs. (14)–(17) | Convexified strong duality (`0 < B` and `B = 0`), non-convexity radius, Shapley–Folkman gap bound, asymptotic optimality | [DualityGap.lean](Papers/arxiv_2605_06954/DualityGap.lean) | `convexifiedDriverCost`, `optimalConvexifiedPrimalCost_eq_optimalDualCost_of_pos`, `optimalConvexifiedPrimalCost_eq_optimalDualCost_of_zero_budget`, `nonconvexityRadius`, `optimalPrimalCost_sub_optimalDualCost_le`, `tendsto_relativeDualityGap_atTop` |
| Section III-B, Corollary 1 | Repaired sharp relative duality gap bound `((M + 1) * M * Y_max) / N`, sub-unit counterexample (`η = 9/10 < 1`) to the literal printed numerator, benchmark portfolio witness | [DualityGap.lean](Papers/arxiv_2605_06954/DualityGap.lean), [EmpiricalMetricsAndCounterexample.lean](Papers/arxiv_2605_06954/EmpiricalMetricsAndCounterexample.lean) | `relativeDualityGap_le_sharp`, `not_literal_corollary1_bound`, `benchmarkPortfolio_gap_bound` |
| Section IV-B, Table I | Confusion matrix and classification metrics verification (`N = 15000`) | [EmpiricalMetricsAndCounterexample.lean](Papers/arxiv_2605_06954/EmpiricalMetricsAndCounterexample.lean) | `ConfusionMatrix`, `paperTable1CM`, `paperTable1_metrics_verified` |
