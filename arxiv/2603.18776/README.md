# Physics-Grounded Mechanism Design for Spectrum Sharing (`arXiv:2603.18776v1`)

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, constructions, propositions,
theorems, and proofs of Jiguang Yu, Nicholas Brendle, Joel T. Johnson, and David Starobinski,
*"Physics-grounded Mechanism Design for Spectrum Sharing between Passive and Active Users"*
(`arXiv:2603.18776v1`), verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero megatheorems and zero open-conjecture hypotheses.

## Formalization Notes

The notes below record three statement discrepancies encountered while formalizing Section V-B and
Section V-C of Jiguang Yu, Nicholas Brendle, Joel T. Johnson, and David Starobinski,
*"Physics-grounded Mechanism Design for Spectrum Sharing between Passive and Active Users"*
(`arXiv:2603.18776v1`, `techreport.tex`), together with the minimal
mathematical adjustments used in `PostedPrice.lean` and the corresponding finite counterexamples
verified under standard Lean axioms in `PostedPriceCounterexamples.lean`.

Sections III, IV, VI, Appendix A, and Proposition V.1 (with Appendix B) require no statement
adjustments and are formalized verbatim as stated in `arXiv:2603.18776v1`.

---

### 1. Multi-Product Scalar Target Threshold vs. Per-Product Feasibility (`arXiv:2603.18776v1`, Section V-B, L391–396)

- **Source text (`techreport.tex`, L391–396)**: After defining the weighted variance-reduction
  utility
  $$F(S) \triangleq \sum_{k=1}^{K} \lambda_k^* \left(\mathrm{Var}_k^{\mathrm{base}} - \mathrm{Var}[\hat{y}_k](S)\right),$$
  Section V-B states that finding the minimum-cost set $S$ satisfying all mission accuracy
  constraints $\mathrm{Var}[\hat{y}_k](S) \le \varepsilon_k^2$ ($\forall k \in \{1,\dots,K\}$) is
  equivalent to covering the single scalar target
  $\Gamma = \sum_{k=1}^{K} \lambda_k^* (\mathrm{Var}_k^{\mathrm{base}} - \varepsilon_k^2)$.
- **Note**: When $K = 1$ and $\lambda_1^* > 0$, $\Gamma \le F(S)$ is indeed
  equivalent to $\mathrm{Var}[\hat{y}_1](S) \le \varepsilon_1^2$. When $K \ge 2$, however, excess
  variance reduction below $\varepsilon_{k_1}^2$ on one geophysical product can offset a constraint
  violation $\mathrm{Var}[\hat{y}_{k_2}](S) > \varepsilon_{k_2}^2$ on another product inside the
  untruncated linear combination $F(S)$.
- **Formalized adjustment (`PostedPrice.lean`)**: Each product's variance reduction is truncated at
  its own required reduction $\mathrm{Var}[\hat{y}_k](\emptyset) - \varepsilon_k^2$:
  $$\tilde{F}(S) \triangleq \sum_{k=1}^{K} \lambda_k^* \min\!\left(\mathrm{Var}[\hat{y}_k](\emptyset) - \mathrm{Var}[\hat{y}_k](S),\; \mathrm{Var}[\hat{y}_k](\emptyset) - \varepsilon_k^2\right)$$
  (`RadiometerSystem.truncatedUtility`). Truncating a polymatroid rank function at a non-negative
  threshold preserves monotonicity, submodularity, and $\tilde{F}(\emptyset) = 0$
  (`RadiometerSystem.truncatedUtility_isPolymatroidFn`), and for strictly positive dual weights
  $\lambda_k^* > 0$ yields the exact multi-product equivalence
  $\tilde{F}(S) = \Gamma \iff \Gamma \le \tilde{F}(S) \iff \forall k,\, \mathrm{Var}[\hat{y}_k](S) \le \varepsilon_k^2$
  (`RadiometerSystem.truncatedUtility_eq_target_iff_isFeasibleAlloc`,
  `RadiometerSystem.target_le_truncatedUtility_iff_isFeasibleAlloc`).
- **Counterexample (`PostedPriceCounterexamples.lean`)**:
  `Papers.arxiv_2603_18776.exists_multiProduct_scalarTarget_not_isFeasibleAlloc` constructs a
  2-channel, 2-product, 2-tile `RadiometerSystem` with $\lambda = (1, 1)$, feasible ground set
  $\Omega$, and $\varepsilon_k^2 < \mathrm{Var}[\hat{y}_k](\emptyset)$ for each $k$, where
  $S = \{0\}$ satisfies $\Gamma = 9 \le 9 = F(S)$ while violating product $1$'s accuracy bound
  ($\mathrm{Var}[\hat{y}_1](\{0\}) = 5 > 4 = \varepsilon_1^2$).

---

### 2. Target Truncation in Greedy Ratio Selection (`arXiv:2603.18776v1`, Section V-C, Eq. (17) & Theorem V.1, L411–426)

- **Source text (`techreport.tex`, L411–426)**: Phase III defines the greedy step via the
  untruncated marginal gain $\Delta_F(x \mid S_{t-1}) = F(S_{t-1} \cup \{x\}) - F(S_{t-1})$,
  selecting $x_t^* \in \arg\max_{x \notin S_{t-1}} \Delta_F(x \mid S_{t-1}) / p(x)$, and cites
  Laurence A. Wolsey, *"An analysis of the greedy algorithm for the submodular set covering
  problem"*, *Combinatorica* **2**(4), 385–393 (1982) (`wolsey1982analysis`), for the logarithmic
  cost bound.
- **Note**: In Wolsey (1982), the submodular cover objective must be capped at the
  coverage requirement (equivalently $S \mapsto \min(f(S), \Gamma)$) so that marginal gains beyond
  the feasibility threshold are not credited toward the cost-efficiency ratio. Even for a single
  product ($K = 1$), evaluating $\Delta_F(x \mid S_{t-1}) / p(x)$ on the untruncated utility $F$
  rewards variance reduction strictly below $\varepsilon_1^2$ and can select an arbitrarily more
  expensive tile than the minimum-cost feasible allocation $S^*$, violating the logarithmic
  approximation factor.
- **Formalized adjustment (`PostedPrice.lean`)**: `RadiometerSystem.greedyPostedPriceList` and
  `RadiometerSystem.greedyPostedPriceSet` evaluate marginal returns with respect to the
  target-truncated polymatroid utility `RadiometerSystem.truncatedUtility`.
- **Counterexample (`PostedPriceCounterexamples.lean`)**:
  `Papers.arxiv_2603_18776.exists_untruncatedGreedy_violates_wolseyBound` exhibits a single-product
  ($K = 1$), 2-channel, 2-tile `RadiometerSystem` with positive prices $p = (4, 1)$, target
  $\Gamma = 2$, and unique minimum-cost feasible set $S^* = \{1\}$ of cost $C(S^*) = 1$: untruncated
  greedy selects tile $0$ ($\Delta_F(0 \mid \emptyset) / p(0) = 10 / 4 > 2 / 1$) at cost $4$,
  exceeding $(1 + \ln(\Delta_{\max} / \Delta_{\min})) C(S^*) = (1 + \ln(10 / 10)) \cdot 1 = 1$,
  whereas `greedyPostedPriceSet` selects $S^* = \{1\}$.

---

### 3. Optimal Cover Cardinality Inside the Logarithmic Factor (`arXiv:2603.18776v1`, Section V-C, Theorem V.1, L420–426)

- **Source text (`techreport.tex`, L420–426)**: Theorem V.1 states that for the minimum-cost
  feasible allocation $S^*$,
  $$C(S_{\mathrm{greedy}}) \le \left(1 + \ln \frac{\max_x \Delta_F(x \mid \emptyset)}{\Delta_{\min}}\right) C(S^*).$$
- **Note**: For continuous-valued polymatroid set covering of target $\Gamma > 0$
  with minimum positive greedy step gain $\Delta_{\min} > 0$, Wolsey's continuous-LP dual bound
  gives
  $$C(S_{\mathrm{greedy}}) \le \left(1 + \ln \frac{\Gamma}{\Delta_{\min}}\right) C(S^*).$$
  Subadditivity of $\tilde{F}$ yields $\Gamma \le \tilde{F}(S^*) \le |S^*| \max_x \tilde{F}(\{x\})$.
  When $|S^*| = 1$ (or more generally whenever $\Gamma \le \max_x \tilde{F}(\{x\})$), this recovers
  $1 + \ln(\Delta_{\max} / \Delta_{\min})$; when $|S^*| \ge 2$, omitting the factor $|S^*|$ inside
  the logarithm can make $1 + \ln(\Delta_{\max} / \Delta_{\min}) = 1$ even though the greedy
  approximation ratio strictly exceeds $1$.
- **Formalized adjustment (`PostedPrice.lean`)**: Both exact forms and the single-tile corollary are
  proved in `PostedPrice.lean` (specializing `Optimization.wolsey_greedy_cover_cost_le` and its
  corollaries from `PaperLib/Optimization/Combinatorial/SubmodularCover.lean`):
  1. `RadiometerSystem.greedyPostedPrice_cost_le` (and `greedyPostedPriceSet_cost_le`):
     $C(S_{\mathrm{greedy}}) \le (1 + \ln(\Gamma / \Delta_{\min})) C(S^*)$.
  2. `RadiometerSystem.greedyPostedPrice_cost_le_of_le_maxInit` and
     `RadiometerSystem.greedyPostedPrice_cost_le_of_singleton_feasible`: under
     $\Gamma \le \Delta_{\max}$ (in particular whenever some singleton $\{x_0\}$ is feasible),
     $C(S_{\mathrm{greedy}}) \le (1 + \ln(\Delta_{\max} / \Delta_{\min})) C(S^*)$.
  3. `RadiometerSystem.greedyPostedPrice_cost_le_card_mul_maxInit` (and
     `greedyPostedPriceSet_cost_le_card_mul_maxInit`): unconditionally on $|S^*|$,
     $C(S_{\mathrm{greedy}}) \le (1 + \ln(|S^*| \Delta_{\max} / \Delta_{\min})) C(S^*)$.
- **Counterexample (`PostedPriceCounterexamples.lean`)**:
  `Papers.arxiv_2603_18776.exists_greedyPostedPrice_violates_unscaledSingletonBound` constructs a
  4-channel, 2-product, 4-tile `RadiometerSystem` with $\lambda = (1, 1)$ and positive prices
  $p = (2/5, 9/20, 9/20, 3/5)$ where every singleton has $\tilde{F}(\{x\}) = 3 = \Delta_{\max}$,
  `greedyPostedPriceList` selects $[0, 3]$ with both step gains equal to $3 = \Delta_{\min}$ and
  total cost $1$, and the global minimum-cost feasible allocation is $S^* = \{1, 2\}$ ($|S^*| = 2$)
  with cost $9/10$: the unscaled bound $(1 + \ln(3/3)) \cdot (9/10) = 9/10 < 1$ fails, while the
  amended bound $(1 + \ln(2 \cdot 3 / 3)) \cdot (9/10) = (1 + \ln 2) \cdot (9/10) \ge 1$ holds.

## Source & Attribution

- **Title**: *Physics-grounded Mechanism Design for Spectrum Sharing between Passive and Active Users*
- **Author(s)**: Jiguang Yu, Nicholas Brendle, Joel T. Johnson, David Starobinski
- **Copyright**: Copyright © 2026 Jiguang Yu, Nicholas Brendle, Joel T. Johnson, David Starobinski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.18776 (`arXiv:2603.18776v1`, `arXiv:2603.18776v1`); arXiv math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2603.18776v1` (`techreport.tex`).
- **Coverage**:
  - **Section III (`SystemModel.lean`)**: Discretized time–frequency tile model, effective clean
    bandwidth `B_j(S)`, radiometer thermal-noise variance `κ_j / (B_j(S) τ)`, Lebesgue passband
    integral residual RFI power `P_{\mathrm{RFI},j}(M_j) = ∫ G_j(f) S_j^{\max}(f; M_j) df` and
    linear-quadratic brightness-temperature variance penalty `φ_j(M_j)` (proving non-negativity,
    mask monotonicity, and convexity directly from passband integration), probability-theoretic
    linear retrieval variance propagation `Var[∑_j c_{k,j} T_{b,j}] = ∑_j c_{k,j}^2 Var[T_{b,j}]`
    for uncorrelated (zero-covariance) and pairwise independent channel brightness temperatures,
    mission RMSE feasibility `IsFeasibleAlloc`, and the 3-channel, 300-tile AMSR-2 benchmark
    `amsr2System`.
  - **Section IV & Appendix A (`Market.lean`, `Mechanism.lean`)**: Reverse procurement market
    `SpectrumMarket` with `WithBot ℝ` buyer valuation `v_0(S)`, private monotone normalized seller
    cost functions `C_i(S_i; θ_i)`, Assumption 1 (non-pivotal feasibility), embedding into
    `Optimization.ReverseProcurementVCG`, Clarke pivot payment decomposition into compensated cost
    plus non-negative information rent, Theorem IV.1 (`SpectrumMarket.vcg_theorem`: dominant-strategy
    incentive compatibility, allocative efficiency, and individual rationality), and concrete
    non-vacuity on `amsr2Market`.
  - **Section V-A–B & Appendix B (`SubmodularUtility.lean`)**: Continuous bandwidth relaxation on
    the positive orthant, convexity of continuous retrieval variance and the Lagrangian `L(B, λ)`,
    exact partial-derivative and interior KKT stationarity characterization of the shadow price
    `v_j(λ, B_j) = ∑_k λ_k c_{k,j}^2 κ_j / (τ B_j^2)`, single-channel proxy `u_j(S) = -1 / B_j(S)`,
    explicit marginal gain formula, and Proposition V.1 (`discreteUtility_mono`,
    `discreteUtility_submodular`, `discreteUtility_isPolymatroidFn`).
  - **Section V-C (`PostedPrice.lean`, `PostedPriceCounterexamples.lean`)**: Per-product
    target-truncated polymatroid utility `truncatedUtility`, exact multi-product feasibility
    equivalence `targetUtility ≤ truncatedUtility S ↔ IsFeasibleAlloc S`, constructive greedy
    ratio selection (`greedyPostedPriceList`, `greedyPostedPriceSet`), repaired Wolsey logarithmic
    approximation bounds (`greedyPostedPrice_cost_le`, `greedyPostedPrice_cost_le_of_le_maxInit`,
    `greedyPostedPrice_cost_le_of_singleton_feasible`, `greedyPostedPrice_cost_le_card_mul_maxInit`)
    specialized from `PaperLib.Optimization.Combinatorial.SubmodularCover`, AMSR-2 benchmark
    verification, and three concrete finite counterexamples certifying the formalization notes in
    `## Formalization Notes`.
  - **Section VI (`Evaluation.lean`)**: General dominance of flexible VCG over single-channel
    fixed-band baselines, exact marginal social-welfare clearing and trap-avoidance conditions,
    an explicit 300-tile AMSR-2 interference-trap cross-channel substitution proof showing that
    every Channel 0 fixed-band feasible allocation must purchase at least 24 `$50` trap tiles and
    yields strictly negative welfare whereas flexible VCG achieves strictly positive welfare, and
    the strict continuous shadow-price hierarchy across the `23.8`, `36.5`, and `89.0` GHz AMSR-2
    channels. Empirical runtime timings and random Monte Carlo averages reported in Figure 3 and
    Table I are numerical simulation summaries rather than theorem statements.

## Module Structure

| Module | Paper Sections | Highlights |
|:--- |:--- |:--- |
| `Papers/arxiv_2603_18776.lean` | Umbrella | Re-exports all modules in `namespace Papers.arxiv_2603_18776` |
| `Papers/arxiv_2603_18776/SystemModel.lean` | Section III | `rfiPower`, `rfiPenaltyFromPSD`, `variance_linearEstimator_eq_of_uncorrelated`, `RadiometerSystem`, `amsr2System` |
| `Papers/arxiv_2603_18776/Market.lean` | Section IV-A–C | `SpectrumMarket`, `buyerVal`, `sellerVal`, `socialWelfare`, `withoutSellerFeasible` |
| `Papers/arxiv_2603_18776/Mechanism.lean` | Section IV-D–E, App. A | `IsVCGAllocRule`, `vcgAlloc`, `vcgPayment`, `vcg_theorem`, `amsr2Market` |
| `Papers/arxiv_2603_18776/SubmodularUtility.lean` | Section V-A–B, App. B | `contLagrangian`, `shadowPrice`, `channelUtilityProxy`, `discreteUtility_isPolymatroidFn` |
| `Papers/arxiv_2603_18776/PostedPrice.lean` | Section V-C | `truncatedUtility`, `greedyPostedPriceSet`, `greedyPostedPrice_cost_le_card_mul_maxInit` |
| `Papers/arxiv_2603_18776/PostedPriceCounterexamples.lean` | Section V-B–C notes | Compiling counterexamples for `## Formalization Notes` Items 1–3 |
| `Papers/arxiv_2603_18776/Evaluation.lean` | Section VI | `fixedBand_socialWelfare_le_vcg`, `marginalSellerCost_le_marginalBuyerVal_of_vcg`, `amsr2Trap_vcg_strictly_dominates_fixedBand`, `amsr2_shadowPrice_hierarchy` |

Shared paper-independent optimization prerequisites live in:
- `PaperLib/Optimization/Combinatorial/SubmodularCover.lean` (target-truncated polymatroid rank
  functions, constructive ratio-greedy covering, and Wolsey's continuous-LP dual logarithmic
  approximation theorem under standard Lean axioms)
- `PaperLib/Optimization/GameTheory/VickreyClarkeGroves.lean` (quasilinear VCG mechanisms with
  Clarke pivot payments and partitioned multi-item reverse procurement auctions under standard Lean
  axioms)
