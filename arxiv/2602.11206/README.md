# UltraLIF: Fully Differentiable Spiking Neural Networks via Ultradiscretization and Max-Plus Algebra (`arXiv:2602.11206v1`)

Lean 4 formalization of the mathematical definitions, propositions, lemmas, theorems, and corollaries in Jose Marie Antonio Miñoza, *UltraLIF: Fully Differentiable Spiking Neural Networks via Ultradiscretization and Max-Plus Algebra* (`arXiv:2602.11206v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

During the formalization of Jose Marie Antonio Miñoza, *UltraLIF: Fully Differentiable Spiking Neural Networks via Ultradiscretization and Max-Plus Algebra* (`arXiv:2602.11206v1`, `main_arxiv.tex`), two statement discrepancies in the compiled source were identified and addressed with formal counterexamples and sharp hypotheses.

### 1. Trajectory Error Bound Regime and Sign Condition

- **Source location**: `main_arxiv.tex`, Section 5.1, Proposition (`\label{prop:convergence}`, lines 359–362), Corollary (`\label{cor:ultradlif_convergence}`, lines 368–371), and Appendix C.1 (lines 734–742).
- **Note**:
  1. **Asymptotic vs. uniform bound**: Proposition `prop:convergence` states $\lvert V_\varepsilon(t) - v(t) \rvert \le t \cdot \varepsilon \log 2$ alongside $\lim_{\varepsilon \to 0^+} V_\varepsilon(t) = v(t)$ without explicitly restricting the inequality to sufficiently small $\varepsilon > 0$. Because the soft reset factor $1 - s_\varepsilon(t)$ does not vanish identically at finite $\varepsilon > 0$ when a hard spike occurs ($v(t+1) = 0$), a large pre-reset potential $\tilde{V}_\varepsilon$ multiplied by $1 - s_\varepsilon$ can exceed $\varepsilon \log 2$ at moderate temperatures such as $\varepsilon = 1$.
  2. **Sign of pre-reset potentials**: Even asymptotically as $\varepsilon \to 0^+$, when a pre-reset potential is strictly negative ($\tilde{v}(k) < 0$) and below threshold ($\tilde{v}(k) < \theta$), the soft reset interpolation $\tilde{V}_\varepsilon (1 - s_\varepsilon) + V_{\mathrm{reset}} s_\varepsilon$ with $V_{\mathrm{reset}} = 0$ shifts $\tilde{V}_\varepsilon$ upward toward $0$ by $(-\tilde{V}_\varepsilon) s_\varepsilon > 0$. Since $\tilde{V}_\varepsilon - \tilde{v}$ can already equal $\varepsilon \log 2$, adding $(-\tilde{V}_\varepsilon) s_\varepsilon > 0$ causes $\lvert V_\varepsilon(1) - v(1) \rvert > \varepsilon \log 2$ for every small $\varepsilon > 0$.
  3. **Threshold margin indexing**: Spike generation at step $t + 1$ evaluates the step function at the pre-reset potential $\tilde{v}(t)$ rather than the post-reset potential $v(t + 1)$ (which resets to $V_{\mathrm{reset}} = 0$ after firing), so the non-zero threshold margin hypothesis applies to $\tilde{v}(k) - \theta \neq 0$ for $k < t$ (and $v_0 - \theta \neq 0$ at $t = 0$).
- **Counterexamples and formalization**:
  - `Papers.arxiv_2602_11206.prop_convergence_nonasymptotic_counterexample` (`Papers/arxiv_2602_11206/Convergence.lean`): at $\varepsilon = 1$, $t = 1$, $v_0 = 0$, $\tau_0 = e^{-100}$, $I(t) = 100$, and $\theta = 99.99$, all standing hypotheses hold yet $1 \cdot \varepsilon \log 2 < \lvert V_\varepsilon(1) - v(1) \rvert$.
  - `Papers.arxiv_2602_11206.prop_convergence_negative_prevoltage_counterexample` (`Papers/arxiv_2602_11206/Convergence.lean`): at $v_0 = 0$, $\tau_0 = e^{-10}$, $I(t) = -10$, and $\theta = 1$, all standing hypotheses hold yet $1 \cdot \varepsilon \log 2 < \lvert V_\varepsilon(1) - v(1) \rvert$ for all sufficiently small $\varepsilon > 0$.
  - **Adjusted formulations**: Under nonnegativity of the pre-reset potentials ($0 \le \tilde{v}(k)$, automatically satisfied when $I(k) \ge 0$), the exact asymptotic bounds $\lvert V_\varepsilon(t) - v(t) \rvert \le t \cdot \varepsilon \log 2$ and $\lvert V_{i,\varepsilon}(t) - V_i(t) \rvert \le t \cdot \varepsilon \log 3$ hold for all sufficiently small $\varepsilon > 0$ (`eventually_abs_ultralifTrajectory_sub_lifTrajectory_le`, `eventually_abs_ultradlifTrajectory_sub_le`). Without any sign restriction on pre-reset potentials, the asymptotic bounds hold for every rate constant $c > \log 2$ and $c > \log 3$, respectively (`eventually_abs_ultralifTrajectory_sub_lifTrajectory_le_of_lt`, `eventually_abs_ultradlifTrajectory_sub_le_of_lt`).

### 2. Region Count under Zero Zonotope Volume

- **Source location**: `main_arxiv.tex`, Appendix C.3.3, proof of Theorem (`\label{thm:app-zonotope-expressivity}`, line 839).
- **Note**: The parenthetical remark at the end of the proof states that if $\mathrm{vol}_n(\mathcal{Z}) = 0$, the weight vectors lie in a proper subspace of dimension $< n$, yielding a degenerate hyperplane arrangement with $R < 2^n$ (at most linear in $h$). While $\mathrm{vol}_n(\mathcal{Z}) = 0$ is indeed equivalent to $\mathrm{rank}(W) < n$, and forces $R < 2^n$ when $h = n$ or when $\mathrm{rank}(W) \le 1$ (where $R \le h + 1$), in ambient dimension $n \ge 3$ with $2 \le \mathrm{rank}(W) < n$ and $h > n$ neurons, $h$ hyperplanes whose normals span a $2$-dimensional plane can still partition $\mathbb{R}^n$ into $\sum_{k=0}^2 \binom{h}{k} = 1 + h + \binom{h}{2} \ge 2^n$ full-dimensional regions.
- **Counterexample and formalization**:
  - `Papers.arxiv_2602_11206.rankDeficitWitness` and `Papers.arxiv_2602_11206.rankDeficitWitness_properties` (`Papers/arxiv_2602_11206/ZonotopeCapacity.lean`): in $\mathbb{R}^3$ ($n = 3$) with $h = 10$ neurons $\mathbf{w}_j = (j + 1, (j + 1)^2, 0)$ and $\tau_0 = e$, the weight matrix has $\mathrm{rank}(W) = 2 < 3$ and $\mathrm{vol}_3(\mathcal{Z}) = 0$, yet the hyperplane arrangement partitions $\mathbb{R}^3$ into $56 \ge 2^3 = 8$ full-dimensional regions.
  - **Sharp characterization**: Equivalence of $\mathrm{vol}_n(\mathcal{Z}) = 0$ and $\mathrm{rank}(W) < n$ (`volume_weightZonotope_eq_zero_of_rank_lt`, `rank_lt_of_volume_weightZonotope_eq_zero`), $R < 2^n$ when $h = n$ and $\mathrm{vol}_n(\mathcal{Z}) = 0$ (`card_faceOfDim_lt_two_pow_of_volume_zero_of_eq`), and $R \le h + 1$ when $\mathrm{rank}(W) \le 1$ (`card_faceOfDim_le_succ_of_rank_le_one`).

## Source & Attribution

- **Title**: *UltraLIF: Fully Differentiable Spiking Neural Networks via Ultradiscretization and Max-Plus Algebra*
- **Author(s)**: Jose Marie Antonio Miñoza
- **Copyright**: Copyright © 2026 Jose Marie Antonio Miñoza (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.11206 (`arXiv:2602.11206v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalized Results

All mathematical definitions, lemmas, propositions, theorems, and corollaries from Sections 3–5 and Appendices B–C of `arXiv:2602.11206v1` are formalized under standard Lean axioms:

1. **Max-Plus Semiring & Log-Sum-Exp (`Defs.lean`, `LseAndTropical.lean`)**:
   - Commutative semiring structure of the max-plus algebra on `MaxTropical (WithBot ℝ)` and operational identities on `ℝ` (Section 3.1).
   - Temperature-scaled log-sum-exp bounds $M \le \mathrm{LSE}_\varepsilon(\mathbf{x}) \le M + \varepsilon \log \lvert s \rvert$, limit $\lim_{\varepsilon \to 0^+} \mathrm{LSE}_\varepsilon(\mathbf{x}) = M$, partial and Fréchet derivatives $\nabla \mathrm{LSE}_\varepsilon(\mathbf{x}) = \mathrm{softmax}(\mathbf{x}/\varepsilon) \in (0, 1)^n$, and exponential error decay $\mathrm{LSE}_\varepsilon(\mathbf{x}) - M = O(\varepsilon e^{-\delta/\varepsilon})$ under a unique maximum (Section 3.2, Lemma `lem:lse_convergence` and Remark).
   - Exponential ultradiscretization derivations for the forward-Euler LIF step (temporal UltraLIF, 2-term LSE) and balanced finite-difference diffusion stencil at $\alpha = 1/3$ (spatial UltraDLIF, 3-term LSE), the tropical limit theorem (`thm:tropical`), and softplus-to-ReLU convergence as $\varepsilon \to 0^+$ (Section 4.1, Section 5.4, Appendix B).
2. **Gradients, Temperature Scaling, Smoothness & Lipschitz Continuity (`GradientsAndLipschitz.lean`)**:
   - Exact derivative of the soft spike activation $\sigma((V - \theta)/\varepsilon)$, strict positivity and uniform upper bound $0 < \partial s_\varepsilon / \partial \tilde{V}_\varepsilon \le (4\varepsilon)^{-1}$ with equality at $V = \theta$, and single-layer weight gradient bound $\lvert \partial s_{i,\varepsilon} / \partial W_{ij} \rvert \le \lVert \mathbf{x} \rVert / (4\varepsilon)$ (Section 5.2, Proposition `prop:gradients`).
   - Strict anti-monotonicity of $(4\varepsilon)^{-1}$ in $\varepsilon > 0$ and asymptotic regimes as $\varepsilon \to 0^+$ and $\varepsilon \to +\infty$ (Section 5.2, Corollary `cor:scaling`).
   - Real-analytic smoothness (`ContDiff ℝ ω`) and global Fréchet differentiability of `LSE_ε`, scaled sigmoid, UltraLIF, UltraDLIF, and feedforward layer updates for $\varepsilon > 0$, together with exact chain-rule compositions (Section 5.3, Remark `thm:consistency`).
   - $1$-Lipschitz continuity of $\mathrm{LSE}_\varepsilon$ in the supremum norm and $(4\varepsilon)^{-1}$-Lipschitz continuity of $\sigma_\varepsilon$ (Appendix C.2, Lemma `lem:lipschitz`).
3. **Convergence to Classical LIF & Max-Plus Diffusion Dynamics (`Convergence.lean`)**:
   - Exponential convergence $\lvert \sigma_\varepsilon(x) - H(x) \rvert \le e^{-\lvert x \rvert/\varepsilon}$ for $x \neq 0$ as $\varepsilon \to 0^+$ (Section 5.1, Lemma `lem:sigmoid`).
   - Pointwise trajectory and spike convergence of temporal UltraLIF (`prop:convergence`) and spatial UltraDLIF (`cor:ultradlif_convergence`) as $\varepsilon \to 0^+$, asymptotic linear error bounds $t \varepsilon \log 2$ and $t \varepsilon \log 3$ for nonnegative pre-reset potentials (and $t \varepsilon c$ for every $c > \log 2$, respectively $c > \log 3$, without sign restrictions), plus formal counterexamples documenting the non-asymptotic and negative-pre-voltage regimes.
4. **Tropical Geometry Expressivity, General Position & Zonotope Capacity (`TropicalExpressivity.lean`, `GeneralPosition.lean`, `ZonotopeCapacity.lean`)**:
   - Threshold hyperplane arrangement $\mathcal{A} = \{ \mathbf{w}_j^\top \mathbf{x} = \log \tau_0 \}$, constancy of binary spike patterns and network readouts on regions and connected components of the arrangement complement, and the region upper bound $R(h, n) = \sum_{k=0}^{\min(n, h)} \binom{h}{k}$ (Appendix C.3.1, Proposition `prop:app-tropical-arrangement`).
   - Multiplicative growth bound $R(h, n)^T$ for $T$-step compositions of continuous piecewise-affine maps on open convex polyhedral regions (Appendix C.3.2, Proposition `prop:app-temporal-expressivity`).
   - Zaslavsky's general-position equivalence characterizing when the arrangement attains $R(h, n)$ regions (Appendix C.3.3, Theorem `thm:app-zonotope-expressivity`).
   - Positive $n$-dimensional Lebesgue volume of the weight zonotope $\mathcal{Z}(\mathbf{w}_1, \dots, \mathbf{w}_h)$ and the $2^n$ region capacity lower bound when $h \ge n$ and $\mathrm{rank}(W) = n$ (Appendix C.3.3, Theorem `thm:app-zonotope-expressivity` and Corollary `cor:app-capacity-lower-bound`), rank-deficit characterizations, and a concrete $\mathbb{R}^3$ counterexample for the parenthetical rank-deficit remark.

Empirical training experiments, dataset preprocessing pipelines, and GPU/neuromorphic benchmark tables in Section 6 and Appendices D–E are empirical evaluations and are not part of the formalized mathematical theorems.

## Module Map

- `Papers/arxiv_2602_11206.lean`: root module importing all formalization components.
- `Papers/arxiv_2602_11206/Defs.lean`: core definitions and definitional unfolding lemmas.
- `Papers/arxiv_2602_11206/LseAndTropical.lean`: max-plus semiring laws, `LSE_ε` bounds and gradients, ultradiscretization identities, tropical limit theorem, and softplus convergence.
- `Papers/arxiv_2602_11206/GradientsAndLipschitz.lean`: gradient bounds, temperature scaling, `ContDiff ℝ ω` smoothness, chain-rule consistency, and Lipschitz continuity.
- `Papers/arxiv_2602_11206/Convergence.lean`: sigmoid, UltraLIF, and UltraDLIF convergence theorems, quantitative error bounds, and counterexamples.
- `Papers/arxiv_2602_11206/TropicalExpressivity.lean`: tropical decision-boundary arrangements, `R(h, n)` region upper bound, and `R(h, n)^T` temporal composition bound.
- `Papers/arxiv_2602_11206/GeneralPosition.lean`: weight zonotope and Zaslavsky general-position equivalence.
- `Papers/arxiv_2602_11206/ZonotopeCapacity.lean`: zonotope volume positivity, $2^n$ region lower bound, and rank-deficit analysis.
