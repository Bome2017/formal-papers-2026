# Credit Capacity and the Propagation of Funding Shocks

Lean 4 formalization of the dynamic structural model and theoretical propositions from:

> Ayush Jha, Ali Jaffri, and Frank Fabozzi, *Credit Capacity and the Propagation of Funding Shocks: Evidence from U.S. and Brazilian Financial Intermediaries*, `arXiv:2606.11566v1` (2026).

## Formalization Notes

The following discrepancies were identified while formalizing the compiled LaTeX source (`JFS__2_.tex`) of Ayush Jha, Ali Jaffri, and Frank Fabozzi, *Credit Capacity and the Propagation of Funding Shocks: Evidence from U.S. and Brazilian Financial Intermediaries* (`arXiv:2606.11566v1`). Compiling counterexamples and amended statements are provided in `Papers/arxiv_2606_11566/ErrataCounterexamples.lean`.

1. **Pre-factor `(1 - \rho^h)` vs. `(1 - \rho)` in the Crisis Capacity Path (`eq:crisis_path`, Section 3.6, p. 11, and Appendix A.7, p. 33)**
   - **Source statement**: For a crisis shock $C_t = 1$ at $t = 0$ from steady state $\lambda^{SS}$, equation `eq:crisis_path` writes
     $$\mathbb{E}_0[\lambda_{i,h}] = \lambda^{SS} + \rho^h \alpha_\lambda + (1 - \rho^h)\gamma_\Xi\,\mathbb{E}_0\!\left[\sum_{j=1}^h \rho^{h-j}(\Xi_j - \Xi_0)\right].$$
   - **Note**: Iterating the paper's AR(1) law of motion `eq:lom` ($\lambda_{i,t+1} = \rho\lambda_{it} + (1-\rho)[\bar{\lambda} + \alpha_\lambda C_t + \gamma_\Xi \Xi_t + \psi k_{it}] + \sigma_\lambda \xi_{it}$) gives a one-step policy coefficient of $(1 - \rho)$, so unrolling over $h$ periods yields
     $$\mathbb{E}_0[\lambda_{i,h}] = \lambda^{SS} + \rho^h \alpha_\lambda + (1 - \rho)\gamma_\Xi\,\mathbb{E}_0\!\left[\sum_{j=1}^h \rho^{h-j}(\Xi_j - \Xi_0)\right].$$
     When $\Xi_j \equiv \Xi^*$ is constant, $(1-\rho)\sum_{j=1}^h \rho^{h-j} = 1 - \rho^h$, so writing $(1 - \rho^h)$ outside the sum overcounts by $(1 - \rho^h)/(1 - \rho)$ and fails to converge to $\lambda^{SS}(\Xi^*) - \lambda^{SS}(\Xi_0) = \gamma_\Xi(\Xi^* - \Xi_0)$ as $h \to \infty$ (Proposition 2).
   - **Counterexample and formalization**: `errata_crisis_path_counterexample` ($\rho = 1/2$, $h = 2$, $\gamma_\Xi = 1$, $\Xi_0 = 0$, $\Xi_1 = \Xi_2 = 1$, giving $3/4 \ne 9/8$) and `errata_crisis_path_repair` / `crisisCapacityPath_expected`.

2. **Omitted `(1 - \rho)` Scaling in the Policy Backstop Capacity Path (Appendix A.10, `eq:mult`, p. 34)**
   - **Source statement**: Appendix A.10 states that a backstop $\Xi^* > \Xi_0$ activated for $T$ periods shifts the capacity path by $\gamma_\Xi(\Xi^* - \Xi_0)\sum_{j=0}^{\min(h,T)} \rho^{h-j}$, yielding $M^\Xi(h) = \gamma_\Xi \cdot \frac{\partial\mathrm{DIATE}(h)}{\partial\lambda^{(1)}_{t+h}} \cdot \sum_{j=0}^{\min(h,T)} \rho^{h-j}$.
   - **Note**: Under `eq:lom`, each period's policy intervention enters capacity with weight $(1 - \rho)\gamma_\Xi$, so the direct shift under `eq:lom` is $(1 - \rho)\gamma_\Xi(\Xi^* - \Xi_0)\sum_{j=0}^{\min(h,T)} \rho^{h-j}$ (equivalently, the unscaled formula absorbs $(1 - \rho)$ into an effective impulse parameter).
   - **Counterexample & Formalization**: `errata_backstop_scaling_counterexample` ($\rho = 1/2$, $h = 1$, $T = 1$, giving $3/4 \ne 3/2$); both `backstopCapacityPath` and `backstopCapacityPathScaled` are formalized in `DiateAndCounterfactuals.lean`.

3. **Sign and `1/\phi` Factor in the Cost-Channel Approximation (Proposition 3, `prop:decomp`, Appendix A.8, p. 34)**
   - **Source statement**: Proposition 3 writes the first-order cost-channel component of $\mathrm{DIATE}(h)$ as
     $$\mathrm{DIATE}^{\mathrm{cost}}(h) \approx -\frac{\theta_2\,\mathrm{IRF}_{r^{BL}}(h)}{\phi}\cdot \mathbb{E}\!\left[\frac{\partial \log L^U}{\partial \omega}\right].$$
   - **Note**: From $\omega = \theta_1 r^D + \theta_2 r^{BL} + \theta_3 \kappa + \eta$ (`eq:omega`) and $L^U(\omega) = (A - \chi\omega + \zeta Z)/(1 + \chi\phi)$, we have $\partial\omega/\partial r^{BL} = \theta_2$ (with no $1/\phi$ factor) and $\partial\log L^U/\partial\omega = -\chi/(A - \chi\omega + \zeta Z) < 0$. Because $\partial\log L^U/\partial\omega$ is already negative, a positive wholesale-rate shock $\mathrm{IRF}_{r^{BL}}(h) > 0$ reduces unconstrained lending via $\theta_2\,\mathrm{IRF}_{r^{BL}}(h)\,\mathbb{E}[\partial\log L^U/\partial\omega] < 0$, whereas the extra minus sign in Proposition 3 reverses the sign.
   - **Counterexample & Formalization**: `errata_cost_channel_counterexample` ($A = 10$, $\chi = 1$, $\phi = 2$, $\theta_2 = 1$, $\mathrm{IRF}_{r^{BL}} = 1$, giving $-1/9 < 0 < +1/18$) and `hasDerivAt_log_unconstrainedLending_ω` / `diateCostApprox`.

4. **Regime Scope in Proposition 5 (`prop:psi`, Appendix A.11, p. 35)**
   - **Source statement**: Proposition 5 states that higher $\psi$ raises $\lambda^{SS}$ without changing $\rho$, *"shifting the entire DIATE profile upward proportionally when the majority of institutions are in the slack regime."*
   - **Note**: By `eq:Lstar`, $L^*(\lambda) = \min\{L^U, D + \lambda BL\}$ is locally independent of $\lambda$ on slack institutions ($L^U < D + \lambda BL$), so $\log L^*(\lambda^{(1)}_{t+h}) - \log L^*(\lambda^{(0)}_{t+h}) = 0$ identically when an institution remains slack on both paths. Raising $\psi$ shifts $\mathrm{DIATE}(h)$ strictly upward on **binding** institutions ($D + \lambda BL < L^U$), where $\partial\log L^*/\partial\lambda = BL/(D + \lambda BL) > 0$.
   - **Counterexample & Formalization**: `errata_prop_psi_slack_counterexample` and `diate_mono_psi` / `diateConstrApprox_prop_psi`.

5. **Modeling Note on the Envelope Condition (`eq:shadow`, Section 3.4, p. 9, and Appendix A.5, p. 32)**
   - In `eq:K_law`, next-period equity $K_{i,t+1} = (1 - \delta_K)K_{it} + \Pi^*_{it} - F$ depends on $\lambda_{it}$ through $\partial\Pi^*_{it}/\partial\lambda_{it} = \mu^*_{it} BL_{it}$. Differentiating $V(s_{it})$ with respect to $\lambda_{it}$ therefore yields $\mu^*_{it} BL_{it} + \beta\rho\,\mathbb{E}_t[\partial V/\partial\lambda_{i,t+1}]$ (`eq:shadow`) under the implicit envelope condition $\partial V/\partial K_{i,t+1} = 0$ (i.e., when equity capital does not bind on the margin). `DynamicShadowValue.lean` makes this continuation-value dependence explicit.

## Source & Attribution

- **Title**: *Credit Capacity and the Propagation of Funding Shocks: Evidence from U.S. and Brazilian Financial Intermediaries*
- **Author(s)**: Ayush Jha, Ali Jaffri, Frank Fabozzi
- **Copyright**: Copyright © 2026 Ayush Jha, Ali Jaffri, Frank Fabozzi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.11566 (`arXiv:2606.11566v1`); arXiv econ.GN (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All formalized definitions, structural identities, propositions, and corollaries are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms, inside `namespace Papers.arxiv_2606_11566`:

- **Static equilibrium & Stage-1 identification (`StaticEquilibrium.lean`)**: linear loan demand and inverse demand (`eq:demand`), wholesale borrowing and marginal funding costs (`eq:omega`), constrained loan supply (`eq:supply`–`eq:constraint`), closed-form equilibrium lending $L^* = \min\{L^U, D + \lambda BL\}$ (`eq:Lstar`), shadow multiplier $\mu^*$ (`eq:mu`), KKT optimality via `Optimization.NonlinearProgram.IsKKTPoint`, unique global optimality of quadratic period profit (`eq:profit_app`–`eq:lstar_app`), static envelope derivatives $\partial \Pi^*/\partial \lambda = \mu^* BL$, and Stage-1 recovery $\lambda = (L^* - D)/BL$ on binding intermediaries (`eq:lam_rec`).
- **Dynamic recursive optimization & shadow value (`DynamicShadowValue.lean`)**: equity capital law of motion (`eq:K_law`), Bellman value characterization (`eq:bellman`), dynamic envelope recursion $p_t = \mu^*_{it} BL_{it} + \beta\rho\,\mathbb{E}_t[p_{t+1}]$ (`eq:shadow`), tower-property unrolling and infinite-horizon convergent forward series $p_t = \sum_{h=0}^\infty (\beta\rho)^h \mathbb{E}_t[\mu^*_{i,t+h} BL_{i,t+h}]$ (`eq:shadow_forward`), and Proposition 1 (`prop:shadow`).
- **AR(1) capacity dynamics, stationary Gaussian law & IRF (`CapacityDynamics.lean`)**: aggregate capacity target and AR(1) transition (`eq:lom`), stationary Gaussian distribution $\lambda^{SS}_i \sim \mathcal{N}(\bar{\lambda} + \gamma_\Xi \Xi_0 + \psi k^{SS}, \sigma_\lambda^2/(1-\rho^2))$ (`eq:ss`) formalized via `ProbabilityTheory.gaussianReal`, Proposition 2 (`prop:dispersion`), unrolled crisis trajectory (`eq:crisis_path`), analytical impulse response $\mathrm{IRF}_\lambda(h) = \rho^h \alpha_\lambda$ (`eq:irf`), and Corollary 1 (`cor:halflife`) with verified half-life bounds for $\rho = 0.93$ and $\rho = 0.90$.
- **DIATE decomposition, policy multipliers & comparative statics (`DiateAndCounterfactuals.lean`)**: Definition 1 (`DIATE`, `eq:diate`) via event-conditioned expectation and `MeasureTheory.condExp`, Proposition 3 (`prop:decomp`) exact two-channel decomposition and first-order log-lending sensitivities, policy backstop multiplier $M^\Xi(h)$ (`eq:mult`) and monotonicity, Brazil-to-U.S. persistence counterfactual (`eq:cf_br_us`), Proposition 4 (`prop:rho`), and Proposition 5 (`prop:psi`).
- **Source discrepancy counterexamples (`ErrataCounterexamples.lean`)**: compiling counterexamples and adjusted formulations for four algebraic/scope discrepancies in `arXiv:2606.11566v1` documented in `## Formalization Notes`.

Empirical data construction, econometric regressions (LIML/2SLS, panel AR(1) OLS, local projections, cluster bootstrap), and empirical tables/figures in Sections 4–5 of the preprint are empirical analyses rather than mathematical theorems and are outside the scope of the formalization.

## Module Map

| Module | Source Sections | Summary |
|:--- |:--- |:--- |
| `Papers.arxiv_2606_11566.StaticEquilibrium` | Sec. 3.2, Sec. 3.8, App. A.1–A.3 | Static demand/supply, KKT optimality, quadratic concavity, envelope derivatives, Stage-1 recovery |
| `Papers.arxiv_2606_11566.DynamicShadowValue` | Sec. 3.4, App. A.4–A.5 | Capital evolution, Bellman equation, envelope shadow price, forward series, Proposition 1 |
| `Papers.arxiv_2606_11566.CapacityDynamics` | Sec. 3.5–3.6, App. A.6–A.7 | AR(1) law of motion, stationary `gaussianReal` law, Proposition 2, crisis path, IRF, Corollary 1 |
| `Papers.arxiv_2606_11566.DiateAndCounterfactuals` | Sec. 3.7, App. A.8–A.11 | Definition 1 (`DIATE`), Proposition 3, backstop multiplier, counterfactuals, Propositions 4–5 |
| `Papers.arxiv_2606_11566.ErrataCounterexamples` | Sec. 3.6, App. A.7–A.11 | Compiling counterexamples and repairs for source statement discrepancies |
