# Clustering without Geometry in Sparse Networks with Independent Edges (`arXiv:2603.13159v1`)

Lean 4 formalization of the mathematical definitions, theorems, and proofs in:

> Alessio Catanzaro, Remco van der Hofstad, and Diego Garlaschelli,
> *Clustering without geometry in sparse networks with independent edges*,
> `arXiv:2603.13159v1` (`draft_short.tex`).

## Formalization Notes

Formalization notes identified in `draft_short.tex`
(*Clustering without geometry in sparse networks with independent edges*, `arXiv:2603.13159v1`):

### 1. Sign of the Upper Bound in Supplementary Information Section I (line 429)

- **Location**: `draft_short.tex`, Supplementary Information
  Section I (`app:firstMoments`), unnumbered display equation at lines 426–431.
- **Original statement**:
  $$\int_0^{w n^{-1/\alpha}} [1 - e^{-s}] \frac{\alpha}{s^{\alpha+1}} \, ds
    \leq \int_0^{w n^{-1/\alpha}} \frac{\alpha}{s^{\alpha}} \, ds
    = \frac{\alpha}{\alpha - 1} \big(w n^{-1/\alpha}\big)^{1-\alpha}
    = \frac{\alpha}{\alpha - 1} w^{1-\alpha} n^{1 - 1/\alpha}.$$
- **Issue**: Under the paper's standing assumption $\alpha \in (0, 1)$, $\alpha - 1 < 0$, so the
  factor $\frac{\alpha}{\alpha - 1}$ is strictly negative, whereas the antiderivative of
  $\alpha s^{-\alpha}$ on $(0, u]$ is $\frac{\alpha}{1 - \alpha} u^{1 - \alpha} > 0$.
- **Counterexample and formalization**: At $\alpha = 1/2$, $w = 1$, $n = 1$, the stated right-hand side
  evaluates to $-1 < 0$, whereas the true integral is strictly positive and bounded above by
  $\frac{\alpha}{1 - \alpha} w^{1 - \alpha} n^{1 - 1/\alpha} = 1$. Formalized in
  `Papers.arxiv_2603_13159.erratum_S16_sign_counterexample` (`AnnealedLimit.lean`) and
  `Papers.arxiv_2603_13159.successProb_sub_bound` (`BinomialApprox.lean`).

### 2. Extraneous Factor of $\alpha$ in the Scaling of $\mathbb{E}[N_k]$ (lines 492–508)

- **Location**: `draft_short.tex`, Supplementary Information
  Section I (`app:firstMoments`), unnumbered display equations at lines 491–509.
- **Original statement**: Substituting $z = w^{\alpha} \Gamma(1 - \alpha)$ with
  $dz = \alpha w^{\alpha - 1} \Gamma(1 - \alpha) \, dw$, line 492 writes
  $dw = z^{(1 - \alpha)/\alpha} \Gamma(1 - \alpha)^{-1/\alpha} \, dz$ (omitting $\alpha^{-1}$) and
  line 508 concludes
  $$\mathbb{E}[N_k] = n (1 + o(1)) \frac{\alpha \Gamma(1 - \alpha)}{k^2}.$$
- **Issue**: Including the Jacobian factor $\alpha^{-1}$ in $dw$ cancels the $\alpha$ in the Pareto
  density $\alpha w^{-(\alpha + 1)}$, so the true asymptotic limit for $k_n / \sqrt{n} \to a > 0$
  is
  $$\lim_{n \to \infty} \frac{k_n^2}{n} \mathbb{E}[N_{k_n}] = \Gamma(1 - \alpha)$$
  rather than $\alpha \Gamma(1 - \alpha)$. Because the exact same $\Gamma(1 - \alpha)$ factor
  appears in the numerator $\mathbb{E}\big[\sum_{v : D_v = k_n} \Delta_v / \binom{k_n}{2}\big]$,
  the ratio $\bar{C}_n(k_n) \to \bar{C}(a)$ in Theorem 1 is unaffected.
- **Counterexample and formalization**: At $\alpha = 1/2$ and $k_n = \lfloor \sqrt{n} \rfloor$,
  $(k_n^2 / n) \mathbb{E}[N_{k_n}] \to \Gamma(1/2) = \sqrt{\pi} \neq \frac{1}{2}\sqrt{\pi}$.
  Formalized in `Papers.arxiv_2603_13159.erratum_S29_factor_counterexample` (`AnnealedLimit.lean`)
  and `Papers.arxiv_2603_13159.tendsto_annealedDegreeCount_scaled` (`AnnealedDegreeCount.lean`).

## Source & Attribution

- **Title**: *Clustering without geometry in sparse networks with independent edges*
- **Author(s)**: Alessio Catanzaro, Remco van der Hofstad, Diego Garlaschelli
- **Copyright**: Copyright © 2026 Alessio Catanzaro, Remco van der Hofstad, Diego Garlaschelli (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.13159 (`arXiv:2603.13159v1`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Verification

- Every mathematical definition, proposition, theorem, and proof in the main text and
  Supplementary Information Sections I–V of `draft_short.tex` is
  formalized in `namespace Papers.arxiv_2603_13159` and verified in Lean 4 under standard Lean
  axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Numerical simulation plots and figure illustrations in the source archive are
  empirical illustrations rather than mathematical theorem statements.
- Two minor algebraic slips in intermediate equations of Supplementary Information Section I
  (equations (S16) and (S29)) are documented with formal counterexamples and adjusted formulations in
  `## Formalization Notes`.

## Module Map

1. **`Papers.arxiv_2603_13159.Model`** (`Papers/arxiv_2603_13159/Model.lean`):
   Multi-Scale Model (MSM) connection probabilities `msmEdgeProb`, conditional product graph
   measure `msmConditionalGraphMeasure`, empirical degree-dependent clustering
   `empiricalClusteringFn`, active vs. zero-padded average local clustering, degenerate vertex
   fractions, annealed degree count `annealedDegreeCount`, conditional triangle probability
   `triangleTripleProb`, annealed clustering function `annealedClusteringFn`, and scaling limit
   integral `annealedClusteringLimit`.
2. **`Papers.arxiv_2603_13159.AverageClustering`** (`Papers/arxiv_2603_13159/AverageClustering.lean`):
   Exact relation `localClusteringCoeff_eq_one_sub_degenerateFraction_mul`, hub clustering
   asymptotic, vanishing of the global hub clustering integral (`tendsto_hubClusteringIntegral_zero`),
   asymptotic regimes of average clustering (`tendsto_avgClusteringRegimeActive`,
   `tendsto_avgClusteringRegimeZeroPadded`), and `α`-stable tail matching
   (`tendsto_tailMatchedSuccessProb_diff`).
3. **`Papers.arxiv_2603_13159.ClusteringAsymptotics`** (`Papers/arxiv_2603_13159/ClusteringAsymptotics.lean`):
   Integrability (`integrableOn_annealedClusteringLimit`), `[0, 1]` bounds, vanishing as `a → 0`,
   and small-`a` power-law asymptotic `annealedClusteringLimit_small_a_isLittleO` for `α ∈ (0, 1/2)`.
4. **`Papers.arxiv_2603_13159.HubAsymptotics`** (`Papers/arxiv_2603_13159/HubAsymptotics.lean`):
   Laplace asymptotic `pareto_prod_laplace_asymptotic` and large-`a` hub decay
   `annealedClusteringLimit_large_a_isBigO` (`barC(a) = O(a^{-2/α})`).
5. **`Papers.arxiv_2603_13159.DegenerateVertices`** (`Papers/arxiv_2603_13159/DegenerateVertices.lean`):
   Conditional expectations `condIsolatedFraction` and `condDegreeOneFraction` of isolated and
   degree-1 vertices expressed via upper incomplete Gamma functions (`condIsolatedFraction_eq`,
   `condDegreeOneFraction_eq`).
6. **`Papers.arxiv_2603_13159.DegenerateApprox`** (`Papers/arxiv_2603_13159/DegenerateApprox.lean`):
   Uniform asymptotic approximation `tendsto_r0_approx_diff`, rescaled total weight convergence
   `tendsto_rescaledTotalWeight_laplace`, double-Laplace limit `pareto_stable_double_laplace`, and
   non-self-averaging `r0Approx_non_self_averaging`.
7. **`Papers.arxiv_2603_13159.StableOrderStats`** (`Papers/arxiv_2603_13159/StableOrderStats.lean`):
   Joint density convergence of top Pareto order statistics (`tendsto_paretoOrderStatJointDensity`)
   and almost-sure summability of the inverse-Gamma jump series (`gammaJumpSeries_ae_summable`,
   `gammaJumpSeries_ae_summable_infinitePi`).
8. **`Papers.arxiv_2603_13159.BinomialApprox`** (`Papers/arxiv_2603_13159/BinomialApprox.lean`):
   Asymptotic expansion `successProb_eq_sub` and remainder bound `successProb_sub_bound` for `q_w`,
   Chernoff-type binomial tail bound `binomial_pmf_tail_bound`, and Stirling-based binomial local
   central limit theorem `binomial_pmf_local_limit`.
9. **`Papers.arxiv_2603_13159.AnnealedWindow`** (`Papers/arxiv_2603_13159/AnnealedWindow.lean`):
   Saddle-point weight `saddleWeight`, central window endpoints `windowLower` and `windowUpper`,
   and oscillation decay `tendsto_window_rem_osc_div_k_rpow`.
10. **`Papers.arxiv_2603_13159.AnnealedTail`** (`Papers/arxiv_2603_13159/AnnealedTail.lean`):
    Integrability of shifted binomial–Pareto kernels (`integrableOn_binomial_pareto_Ioi`) and
    super-polynomial vanishing of exterior Pareto regions (`tendsto_binomial_pareto_tail_zero`).
11. **`Papers.arxiv_2603_13159.AnnealedWindowEst`** (`Papers/arxiv_2603_13159/AnnealedWindowEst.lean`):
    Change-of-variables Jacobian identity in `u = (z - z_*) / √k`, remainder increment bounds,
    and uniform two-sided Gaussian sandwich estimates on `(w_-, w_+)`.
12. **`Papers.arxiv_2603_13159.AnnealedDegreeCount`** (`Papers/arxiv_2603_13159/AnnealedDegreeCount.lean`):
    Gaussian saddle-point evaluation on `(w_-, w_+)` (`tendsto_binomial_pareto_window`) and the
    scaling limit `(k_n^2 / n) * annealedDegreeCount n α (k_n) → Γ(1 - α)`
    (`tendsto_annealedDegreeCount_scaled`).
13. **`Papers.arxiv_2603_13159.AnnealedLimit`** (`Papers/arxiv_2603_13159/AnnealedLimit.lean`):
    Monotonicity (`triangleTripleProb_mono`) and rescaled convergence
    (`tendsto_rescaled_triangleTripleProb`) of the conditional triangle probability, Theorem 1
    (`tendsto_annealedClusteringFn` and `tendsto_annealedClusteringFn_floor`), and formal
    counterexamples to the Section I formalization notes (`erratum_S16_sign_counterexample`,
    `erratum_S29_factor_counterexample`).
