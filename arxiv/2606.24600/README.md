# Formalization of *Bridging Identification and Second-Order Acceleration: A Fast Alternating Minimization Framework for Composite Optimization* (`arXiv:2606.24600v1`)

## Formalization Notes

During formalization of Zihao Xia and Min Tao's preprint *Bridging Identification and Second-Order Acceleration: A Fast Alternating Minimization Framework for Composite Optimization* (`arXiv:2606.24600v1`, `cubic20260620updater.tex`), two minor statement discrepancies were identified and resolved with compiling counterexamples and amended theorem statements.

### Note

1. **Proposition 1 (`\label{thm:cubic_solution}`, `cubic20260620updater.tex`, lines 386–426) — Geometric Simplicity of the Smallest Eigenvalue in the Hard Case**:
   - **Preprint statement**: In the hard case $\lambda^\star = -\lambda_1$, where $\lambda_1$ is the smallest eigenvalue of $\widehat{H} \in \mathbb{S}^{n \times n}$ and $\mathbf{v}_1$ is *any* eigenvector associated with $\lambda_1$, Proposition 1 states that every global minimizer $\mathbf{d}^*$ of $\langle \mathbf{g}, \mathbf{d} \rangle + \frac{1}{2}\langle \widehat{H}\mathbf{d}, \mathbf{d}\rangle + \frac{\sigma}{6}\|\mathbf{d}\|^3$ has the form $\mathbf{d}^* = -(\widehat{H} + \lambda^\star I)^{\dagger}\mathbf{g} + \alpha \mathbf{v}_1$ for a root $\alpha \in \mathbb{R}$ of $\|-(\widehat{H} + \lambda^\star I)^{\dagger}\mathbf{g} + \alpha \mathbf{v}_1\| = \lambda^\star / (\sigma / 2)$.
   - **Discrepancy and counterexample**: When $\lambda_1$ has geometric multiplicity greater than $1$, $\mathbf{d}^* + (\widehat{H} + \lambda^\star I)^{\dagger}\mathbf{g}$ can be any vector in $\ker(\widehat{H} - \lambda_1 I)$ of Euclidean norm $\lambda^\star / (\sigma / 2)$, so it need not lie in the one-dimensional subspace $\mathrm{span}\{\mathbf{v}_1\}$ for an arbitrary $\lambda_1$-eigenvector $\mathbf{v}_1$. In `Papers/arxiv_2606_24600/CubicSubproblem.lean`, `errata_cubic_solution_nonsimple_eigenvalue` constructs an explicit counterexample on $\mathbb{R}^2$ with $\widehat{H} = -I_2$, $\mathbf{g} = 0$, $\sigma = 2$, $\mathbf{v}_1 = (1, 0)^\top$, and global minimizer $\mathbf{d}^* = (0, 1)^\top \notin \mathrm{span}\{\mathbf{v}_1\}$.
   - **Formalization**: `cubicSubproblem_minEigenvalue_le`, `cubicSubproblem_firstOrder`, `cubicSubproblem_secondOrder`, and `cubicSubproblem_nondegenerate` are proved for arbitrary eigenvalue multiplicity, and `cubicSubproblem_hardCase` and `cubicSubproblem_solution` include the geometric-simplicity hypothesis $\dim \ker(\widehat{H} - \lambda_1 I) = 1$.

2. **Appendix A Theorem 8 (`cubic20260620updater.tex`, lines 3159–3169) — Missing Scaling Factor $\lambda$**:
   - **Preprint statement**: For $F(\mathbf{x}) = \lambda \frac{\|\mathbf{x}\|_1}{\|\mathbf{x}\|_2} + \frac{1}{2}\|A\mathbf{x} - \mathbf{b}\|_2^2$ with $\lambda > 0$ and $\mathbf{x} \neq 0$, line 3162 states $\mathrm{lip}\,\nabla^2_{\mathcal{S}} F(\mathbf{x}) \le \frac{36\sqrt{\|\mathbf{x}\|_0}}{\|\mathbf{x}\|^3}$, omitting the positive regularization weight $\lambda$ when differentiating $\lambda \|\mathbf{x}\|_1 / \|\mathbf{x}\|_2$ on line 3178.
   - **Discrepancy and counterexample**: Because the third derivative of $\lambda \|\mathbf{x}\|_1 / \|\mathbf{x}\|_2$ scales linearly with $\lambda$, the bound without $\lambda$ fails whenever $\lambda$ is sufficiently large. In `Papers/arxiv_2606_24600/HessianLipschitzExamples.lean`, `errata_l1_div_l2_missing_lambda` constructs a counterexample on $\mathbb{R}^2$ at $\mathbf{x} = (1, 1)^\top$, $A = 0$, $\mathbf{b} = 0$, and $\lambda = 100$, where $36\sqrt{\|\mathbf{x}\|_0} / \|\mathbf{x}\|^3 = 18 < 25 \le \mathrm{lip}\,\nabla^2_{\mathcal{S}} F(\mathbf{x})$.
   - **Formalization**: `l1_div_l2_leastSquares_strictLipModRel` proves the scaled bound $\mathrm{lip}\,\nabla^2_{\mathcal{S}} F(\mathbf{x}) \le \frac{36\lambda\sqrt{\|\mathbf{x}\|_0}}{\|\mathbf{x}\|^3}$ for all $\lambda > 0$ and $\mathbf{x} \neq 0$.

### Additional Formalization Notes

- **Theorem 6 (`\label{lemma:beta_eq1}`, `cubic20260620updater.tex`, lines 1766–1783)**: The proof of uniform boundedness of $H^k = \nabla^2_{\overline{\mathcal{S}}} F(\mathbf{x}^k)$ as $\mathbf{x}^k \to \overline{\mathbf{x}}$ off the active manifold $\mathcal{M}(\overline{\mathbf{x}})$ uses Assumption 3(i), which is included explicitly in `scnPg_unit_stepsize_local`.
- **Theorem 7 (`\label{thm:local_complexity}`, `cubic20260620updater.tex`, lines 1911–1936)**: Inverting $\min\{\varepsilon_g^{3/2}, \varepsilon_H^{3/2}\}$ (line 1932) yields $\max\{\varepsilon_g^{-3/2}, \varepsilon_H^{-3/2}\}$, which is formalized in `scnPg_local_secondOrder_complexity`.
- **Appendix A Theorem 9 (`cubic20260620updater.tex`, lines 3193–3263)**: The bound $M_{\mathrm{log}} + \frac{6\lambda\mu}{\|\mathbf{z}\|_2^2}$ uses the logistic third-derivative factor $1 / (6\sqrt{3} m)$ in $M_{\mathrm{log}}$ (line 3206), with $6\lambda\mu / \|\mathbf{z}\|_2^2 = 0$ when $\mathbf{z} = 0$ and $u \neq 0$, formalized in `l1_sub_l2_logistic_strictLipModRel`.

## Source & Attribution

- **Title**: *Bridging Identification and Second-Order Acceleration: A Fast Alternating Minimization Framework for Composite Optimization*
- **Author(s)**: Zihao Xia, Min Tao
- **Copyright**: Copyright © 2026 Zihao Xia, Min Tao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.24600 (`arXiv:2606.24600v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers every mathematical definition, standing assumption, algorithmic specification, proposition, lemma, theorem, corollary, footnote counterexample, and appendix modulus estimate in `arXiv:2606.24600v1` (`cubic20260620updater.tex`), verified in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Xia and Tao introduce the Subspace Cubic Newton–Proximal Gradient (`SCN-PG`, Algorithm 1) and Adaptive Subspace Cubic Newton–Proximal Gradient (`ASCN-PG`, Algorithm 2) methods for composite optimization problems $\min_{\mathbf{x} \in \mathbb{R}^n} F(\mathbf{x}) := h(\mathbf{x}) + g(\mathbf{x})$ with smooth $h$ and proper lower-semicontinuous nonsmooth $g$, alternating between proximal-gradient identification steps and cubic-regularized Newton steps restricted to active coordinate subspaces. Two minor statement discrepancies in the preprint (an omitted simplicity hypothesis on the smallest eigenvalue in the hard case of Proposition 1, and an omitted $\lambda$ factor in Appendix A Theorem 8) are amended in the main theorems and accompanied by compiling counterexamples in `## Formalization Notes`. Empirical numerical experiments and benchmark figures in Section 6 are non-theorem experimental evaluations; Algorithm 2 (`ASCN-PG`) and its sufficient-descent invariant are formalized.

## Module Map

- [`Papers/arxiv_2606_24600.lean`](Papers/arxiv_2606_24600/): top-level entry point re-exporting all formalization modules.
- [`Papers/arxiv_2606_24600/Defs.lean`](Papers/arxiv_2606_24600/Defs.lean):
  - `supportSet`, `supportCard`, `supportManifold`, `supportProj`, `supportEmbed`: coordinate support $\mathrm{supp}(\mathbf{x})$, cardinality $\|\mathbf{x}\|_0$, active support manifold $\mathcal{M}(\mathbf{x})$, and subspace restriction/embedding maps.
  - `IsTwiceDiffAlongSupport`, `restrictedGrad`, `restrictedHess`: restricted first and second derivatives along coordinate subspaces $S \subseteq \mathrm{supp}(\mathbf{x})$.
  - `HasPaperKLAt`, `HasPaperKLExponentAt`, `IsPaperKLFun` (plus equivalence theorems `hasPaperKLAt_iff_hasLocalSubdiffKLAt`, `hasPaperKLExponentAt_iff_hasSubdiffLojasiewiczAt`): Kurdyka–Łojasiewicz property and exponent.
  - `strictLipModRel`, `IsStrictlyContinuousAtRel`: relative strict continuity and strict Lipschitz modulus.
  - `SatisfiesAssump1`, `SatisfiesAssump2`, `SatisfiesAssump3`: standing regularity, coercivity, and partial Hessian continuity assumptions.
  - `ScnPgRun`, `AscnPgRun`, `IsApproxSecondOrderStationary`: Algorithm 1, Algorithm 2, and $(\varepsilon_g, \varepsilon_H)$-approximate second-order stationarity.
- [`Papers/arxiv_2606_24600/CubicSubproblem.lean`](Papers/arxiv_2606_24600/CubicSubproblem.lean):
  - `exists_isCubicSubproblemMin`: existence of a global minimizer for the cubic-regularized Newton subproblem (`\eqref{prob:cubic_newton_sub}`).
  - `cubicSubproblem_firstOrder`, `cubicSubproblem_secondOrder`: first-order stationarity and second-order necessary condition $\widehat{H} + \frac{\sigma}{2}\|\mathbf{d}^*\| I \succcurlyeq 0$ (Proposition 2).
  - `cubicPseudoInvNeg`, `cubicShiftedEquiv`, `cubicSubproblem_minEigenvalue_le`, `cubicSubproblem_nondegenerate`, `cubicSubproblem_hardCase`, `cubicSubproblem_solution`: spectral characterization of cubic-subproblem global minimizers (Proposition 1).
  - `errata_cubic_solution_nonsimple_eigenvalue`: counterexample on $\mathbb{R}^2$ when the smallest eigenvalue $\lambda_1$ has multiplicity greater than $1$.
- [`Papers/arxiv_2606_24600/DescentAndGlobal.lean`](Papers/arxiv_2606_24600/DescentAndGlobal.lean):
  - `inexact_cubic_grad_bound`, `inexact_cubic_upper`: restricted gradient variation bound and inexact cubic upper bound along support subspaces (Lemma 1).
  - `newton_decrease_and_backtracking`: sufficient cubic decrease for small backtracking steps and finite termination of line search (Theorem 1).
  - `scnPg_proxGrad_descent`, `scnPg_sufficient_descent`, `scnPg_tendsto_adjacent`, `ascnPg_sufficient_descent`: proximal-gradient descent, nonincreasing sufficient descent, squared step summability, and adjacent iterate convergence for SCN-PG (Theorem 2) and ASCN-PG.
  - `scnPg_cluster_points_critical`, `scnPg_subgradient_bound`, `scnPg_global_convergence`: critical-point characterization of cluster points (Lemma 2), subgradient distance bound (Lemma 3), and finite-length global convergence under the KL property (Theorem 3).
- [`Papers/arxiv_2606_24600/RatesAndIdentification.lean`](Papers/arxiv_2606_24600/RatesAndIdentification.lean):
  - `scnPg_kl_convergence_rates`: tail error bound, local linear convergence for $\theta \in (0, 1/2]$, and polynomial convergence $O(k^{-(1-\theta)/(2\theta-1)})$ for $\theta \in (1/2, 1)$ (Theorem 4).
  - `activeSubspace_superset_and_card_bound`, `scnPg_finite_support_identification`: eventual active-subspace inclusion and cardinality bounds (Lemma 4) and finite-time support identification $S^k = \mathrm{supp}(\overline{\mathbf{x}})$ (Theorem 5).
- [`Papers/arxiv_2606_24600/LocalComplexity.lean`](Papers/arxiv_2606_24600/LocalComplexity.lean):
  - `scnPg_unit_stepsize_local`, `scnPg_limit_secondOrder_stationarity`, `scnPg_local_secondOrder_complexity`: eventual unit cubic-Newton stepsize $\beta_k = 1$ with local Hessian variation bound (Theorem 6), limit approximate second-order stationarity (Corollary 1), and local iteration complexity $\widehat{K} + O(\max\{\varepsilon_g^{-3/2}, \varepsilon_H^{-3/2}\})$ (Theorem 7).
- [`Papers/arxiv_2606_24600/HessianLipschitzExamples.lean`](Papers/arxiv_2606_24600/HessianLipschitzExamples.lean):
  - `l1DivL2LeastSquaresObj`, `l1_div_l2_leastSquares_strictLipModRel`: Appendix A Theorem 8 (`cubic20260620updater.tex`, lines 3159–3191) with the positive scaling factor $\lambda$ restored.
  - `errata_l1_div_l2_missing_lambda`: counterexample on $\mathbb{R}^2$ demonstrating failure of the unscaled bound without $\lambda$.
- [`Papers/arxiv_2606_24600/HessianLipschitzLogistic.lean`](Papers/arxiv_2606_24600/HessianLipschitzLogistic.lean):
  - `l1SubL2LogisticObj`, `l1_sub_l2_logistic_strictLipModRel`: Appendix A Theorem 9 (`cubic20260620updater.tex`, lines 3193–3263) for $\ell_1 - \mu \ell_2$ regularized logistic regression.
  - `footnote1_assump1_i_not_assump3_i`: Footnote 1 example (`cubic20260620updater.tex`, lines 1728–1753) satisfying Assumption 1(i) everywhere while failing Assumption 3(i).
  - `exists_joint_assump1_assump2_assump3_scnpg_witness`: concrete joint non-vacuity witness satisfying Assumptions 1–3, `IsPaperKLFun`, and `ScnPgRun` simultaneously.
