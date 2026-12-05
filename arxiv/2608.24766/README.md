# Formalization of `arXiv:2608.24766`

Lean 4 formalization of Barsha Shaw, Md Abu Talhamainuddin Ansary, Soundararajan Ganesan, and Minvydas Ragulskis, *A Novel Fractional-Order Accelerated Gradient Descent Method for Nonlinear Optimization with Application to Posture Recognition* (`arXiv:2608.24766`, `math.OC`, 2026), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

During the Lean 4 formalization of Barsha Shaw, Md Abu Talhamainuddin Ansary, Soundararajan Ganesan, and Minvydas Ragulskis, *A Novel Fractional-Order Accelerated Gradient Descent Method for Nonlinear Optimization with Application to Posture Recognition* (`arXiv:2608.24766`), three minor algebraic and step-size bound discrepancies were identified in the compiled LaTeX source (`main.tex`). All main convergence results (Theorems 4.1 and 4.2) remain valid as stated when proved using the repaired intermediate bounds below, and compiling counterexamples are formalized in `Papers/arxiv_2608_24766/Errata.lean`.

### 1. Sign of $a_k$ in Section 3 (`main.tex:215`)

- **Compiled statement**: Immediately after equation (5), `main.tex:215` defines $a_k := -\eta_k d^{k\top} d^k$ and $b_k := C_{\alpha,\beta} \eta_k^2 d^{k\top} H(\xi) d^k$, and asserts that "$a_k \ge 0$ holds for any $f$".
- **Note**: For $\eta_k > 0$ and $d^k \neq 0$, $-\eta_k d^{k\top} d^k = -\eta_k \|d^k\|^2 < 0$, whereas the subsequent representation of $\mathcal{A}_k(\varsigma)$ (`main.tex:218`), equation (6) (`main.tex:238`), and the lower-bound derivation preceding equation (12) (`main.tex:447`) use the nonnegative quantity $a_k = -\eta_k \langle g_k, d^k \rangle = \eta_k \|d^k\|^2 \ge 0$ (for $d^k = -g_k$).
- **Counterexample and formalization**: Formalized in `Papers.arxiv_2608_24766.erratum1_sign_of_a_counterexample` (on `EuclideanSpace ℝ (Fin 2)` for the Remark 3.1 quadratic objective at $x = 0$ with $\eta = 1$, where $-\eta \|d\|^2 = -13 < 0$ while $-\eta \langle \nabla f(0), d \rangle = 13 > 0$) and `Papers.arxiv_2608_24766.erratum1_sign_of_a_general`.

### 2. Extra $\varsigma_k^2 \eta_k^2$ Denominator Factor in Lemma 3.2 (`main.tex:275-280`)

- **Compiled statement**: In the proof of Lemma 3.2 (`main.tex:272-279`), dividing
  $$\varsigma_k \eta_k \Big((1 - c_1)\,{}^{C}_{c}\nabla^{\alpha}_{x} f(x^k;\beta^k)^{\top} d^k + \frac{1}{2} C_{\alpha,\beta}\varsigma_k\eta_k\, d^{k\top} H(\xi;\beta^k) d^k\Big) \le 0$$
  by $\varsigma_k \eta_k > 0$ is written as
  $$0 < \varsigma_k \eta_k \le -\frac{2(1 - c_1)\,{}^{C}_{c}\nabla^{\alpha}_{x} f(x^k;\beta^k)^{\top} d^k}{C_{\alpha,\beta}\varsigma_k^2 \eta_k^2\, d^{k\top} H(\xi;\beta^k) d^k}.$$
- **Note**: Cancelling $\varsigma_k \eta_k > 0$ removes the $\varsigma_k \eta_k$ factor multiplying the quadratic term, so the denominator should be $C_{\alpha,\beta}\, d^{k\top} H(\xi;\beta^k) d^k$ rather than $C_{\alpha,\beta}\varsigma_k^2 \eta_k^2\, d^{k\top} H(\xi;\beta^k) d^k$. When $\varsigma_k \eta_k > 1$, the printed right-hand side is smaller than the true admissibility threshold and can be violated by valid step sizes.
- **Counterexample and formalization**: Formalized in `Papers.arxiv_2608_24766.erratum2_stepsize_denominator_counterexample` (for $\langle g_k, d^k \rangle = -4$, $c_1 = 1/2$, curvature $2$, $\varsigma_k = 2$, $\eta_k = 1$, where the true bound $2 \le 2$ holds while the printed bound $2 \le 1/2$ fails) and `Papers.arxiv_2608_24766.lemma32_stepsize_bound`.

### 3. Intermediate Lower Bound (12) (`main.tex:450-454`) and Auxiliary Bounds $\mathcal{M}', \mathcal{M}'' < 1$ (`main.tex:489-493`)

- **Compiled statement**: In the proof of Theorem 4.1 (`main.tex:450-454`), the paper asserts that for $0 \le \eta_k \le 1/M$ (with backtracking termination $\eta_k = 1$ or $\eta_k \ge \sigma / M$),
  $$\frac{(a_k - b_k)^2}{2 b_k} \ge \min\Big\{\frac{(1 - M)^2}{2M},\, \frac{(1 - \sigma)^2}{2M}\Big\}\|d^k\|^2.$$
  In the proof of Theorem 4.2 (`main.tex:489-493`), it defines
  $$\mathcal{M}' := \frac{2mc_1\sigma}{M} + \frac{(1 - M)^2 m}{M}, \qquad \mathcal{M}'' := \frac{2mc_1\sigma}{M} + \frac{(1 - \sigma)^2 m}{M},$$
  and claims that $\mathcal{M}', \mathcal{M}'' < 1$ whenever $0 \le m \le M$ and $0 \le c_1 \le 1/2$.
- **Note**:
  1. When $M > 1$ and $\eta_k = 1/M \in [\sigma / M, 1 / M]$, $(1 - \eta_k M)^2 / (2M) = 0$, whereas $\min\{(1 - M)^2 / (2M), (1 - \sigma)^2 / (2M)\} > 0$ for $\sigma \in (0, 1)$, so equation (12) fails at $\eta_k = 1/M$.
  2. When $m = M > 2$, $(1 - M)^2 m / M = (M - 1)^2 > 1$, so $\mathcal{M}' > 1$.
- **Counterexample and formalization**: Formalized in `Papers.arxiv_2608_24766.erratum3_eq9_counterexample` ($M = 2$, $\sigma = 1/2$, $\eta_k = 1/2$) and `Papers.arxiv_2608_24766.erratum3_mprime_counterexample` ($m = M = 3$, $c_1 = 1/2$, $\sigma = 1/2$, giving $\mathcal{M}' = 9/2 > 1$). Using the unconditional nonnegativity $(a_k - b_k)^2 / (2 b_k) \ge 0$ yields the sharp per-step decrease constant $\mathcal{M}_0 = \min\{c_1, c_1 \sigma / M\} > 0$ (`cfagdDecreaseConst`) and contraction factor $e_0 = 1 - 2 m \mathcal{M}_0 \in (0, 1)$ (`cfagdContractionFactor_mem_Ioo`, `erratum3_sharp_contraction_repair`), establishing both Theorem 4.1 and Theorem 4.2 without additional assumptions.

## Source & Attribution

- **Title**: *A Novel Fractional-Order Accelerated Gradient Descent Method for Nonlinear Optimization with Application to Posture Recognition*
- **Author(s)**: Barsha Shaw, Md Abu Talhamainuddin Ansary, Soundararajan Ganesan, Minvydas Ragulskis
- **Copyright**: Copyright © 2026 Barsha Shaw, Md Abu Talhamainuddin Ansary, Soundararajan Ganesan, Minvydas Ragulskis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.24766 (`arXiv:2608.24766`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, constructions, lemmas, algorithms, convergence theorems, neural-network evaluation metrics, and analytical benchmark examples in `arXiv:2608.24766` under standard Lean axioms:

- **Caputo Fractional Gradients & Taylor Bounds (Section 2)**: Coordinate-wise multivariate left-sided Caputo fractional gradient on `EuclideanSpace ℝ (Fin n)`, vanishing on constants and on the lower-left orthant, Gamma-recurrence simplification $C_{\alpha,\beta_1} = (2 - \alpha)^{-1} + \beta_1$, modified Caputo gradient operator, and two-sided quadratic Taylor bounds.
- **Adaptive Acceleration Step & Line Search (Sections 3–4)**: Coordinate-wise adaptive $\beta^k$ update rule with dead-zone invariance, exact global optimality and strong convexity of the Remark 3.1 quadratic benchmark $f(x_1, x_2) = 4x_2^2 + x_1^2 + x_1 x_2 - 2x_1 - 3x_2$ at $(13/15, 4/15)$ with value $-19/15$, strict convexity and unique minimizer $\varsigma_m = a_k / b_k$ of the quadratic scaling model $\mathcal{A}_k(\varsigma)$, admissible step-size thresholds (Lemma 3.2), and the Hessian-free secant curvature identity $b_k = -\eta_k \langle y_k, d^k \rangle$.
- **CFAGD Convergence Analysis (Section 4)**: Sufficient decrease per step with sharp constant $\mathcal{M}_0 = \min\{c_1, c_1 \sigma / M\} > 0$, monotone objective descent, sublevel set boundedness under strong convexity, stationarity of accumulation points (Theorem 4.1), Polyak–Łojasiewicz gradient dominance, linear convergence of objective values and squared iterate distances with contraction factor $e_0 = 1 - 2 m \mathcal{M}_0 \in (0, 1)$ (Theorem 4.2), and a concrete joint-satisfiability execution witness on the Remark 3.1 quadratic objective.
- **Posture-Recognition Neural Network Metrics (Section 5.2)**: Single-hidden-layer ReLU-softmax classifier ($d = 30$, $H = 12$, $K = 4$), probability simplex properties, regularized cross-entropy lower bound, empirical accuracy bounds, and pseudometric properties of the perturbation flip rate.

Empirical simulation tables and plots in Section 5 (Tables 1–3 and Figures 1–3) report numerical experiments rather than mathematical theorems and are outside the scope of formal proof. See `## Formalization Notes` for three minor algebraic discrepancies identified during formalization.

## Module Map

- `Papers/arxiv_2608_24766.lean`: Umbrella module re-exporting all submodules below.
- `Papers/arxiv_2608_24766/FractionalGradient.lean`: Multivariate Caputo fractional gradient, scaling factor $C_{\alpha,\beta_1}$, modified Caputo gradient, and second-order quadratic bounds.
- `Papers/arxiv_2608_24766/AccelerationStep.lean`: Adaptive $\beta^k$ rule, Remark 3.1 benchmark quadratic, quadratic step-scaling model $\mathcal{A}_k(\varsigma)$, step-size admissibility (Lemma 3.2), and Hessian-free secant curvature.
- `Papers/arxiv_2608_24766/Convergence.lean`: CFAGD algorithm (Algorithm 1), accumulation-point stationarity (Theorem 4.1), linear convergence (Theorem 4.2), and concrete joint-satisfiability execution witness.
- `Papers/arxiv_2608_24766/PostureNetwork.lean`: Single-hidden-layer ReLU-softmax classifier, regularized cross-entropy loss, empirical accuracy, and perturbation flip rate.
- `Papers/arxiv_2608_24766/Errata.lean`: Compiling counterexamples and adjusted formulations for three statement/proof discrepancies in the source preprint.
