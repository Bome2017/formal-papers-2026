# Acceleration of Moment Bound Optimization for Stochastic Chemical Reactions using Reaction-wise Sparsity of Moment Equations

Lean 4 formalization of Tomoki Sadatoshi, Antonis Papachristodoulou, and Yutaka Hori, *Acceleration of Moment Bound Optimization for Stochastic Chemical Reactions using Reaction-wise Sparsity of Moment Equations* (`arXiv:2604.03791`).

## Source & Attribution

- **Title**: *Acceleration of Moment Bound Optimization for Stochastic Chemical Reactions Using Reaction-wise Sparsity of Moment Equations*
- **Author(s)**: Tomoki Sadatoshi, Antonis Papachristodoulou, Yutaka Hori
- **Copyright**: Copyright © 2026 Tomoki Sadatoshi, Antonis Papachristodoulou, Yutaka Hori (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.03791 (`arXiv:2604.03791`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

All definitions, lemmas, propositions, theorems, remarks, structural interpretations, and examples in `arXiv:2604.03791` are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical `Mathlib` and `PaperLib` carriers (`MvPolynomial`, `MeasureTheory.Measure`, `Optimization.SumOfSquares.momentMatrix`, `Optimization.SumOfSquares.localizingMatrix`, and `SimpleGraph.blockArrowGraph` / `Matrix.HasPosSemidefCompletion`).

- **Included**: All analytical definitions and results of Sections 2–5 and Appendices A–B (Table I propensities, Eq. 1 moment equations, Assumption 1 stationary processes, Theorem 1 baseline SDP, Eq. 8 reaction-wise Frobenius representation, Theorem 2 reaction-wise moment support $\Xi_i$, Appendix A and Appendix B monomial partitions $\Phi_i, \bar{\Phi}_i$ and $\Omega_i^{(k)}, \bar{\Omega}_i^{(k)}$, Remarks 1–3, Lemma 1 Frobenius decomposition, Lemma 2 principal submatrix positive semidefiniteness, Theorem 3 reduced SDP relaxation and optimal-value sandwich $\hat{\rho}_{\min} \le \rho_{\min} \le \bm{c}^\top \bm{m}^* \le \rho_{\max} \le \hat{\rho}_{\max}$, Table II matrix dimensions, Section 5 chordal block-arrow decomposition and Hankel structural gap, and the Section 3.2 dimerization example).
- **Boundary**: Section 4 numerical solver benchmarks (Clarabel runtime timings and empirical plot curves in Fig. 2 / Table III for the 7-species gene regulatory network) are empirical computational experiments rather than mathematical theorems; the analytical constructions in Section 4 (Remarks 2 and 3) are formalized in full.

## Module Map

- [`Papers/arxiv_2604_03791.lean`](Papers/arxiv_2604_03791/): Top-level umbrella module exporting all formalization files.
- [`Papers/arxiv_2604_03791/Defs.lean`](Papers/arxiv_2604_03791/Defs.lean): Elementary mass-action reaction types and propensity polynomials (Table I), moment-equation generators (Eq. 1), stationary processes (Assumption 1), and baseline SDP feasibility (Eqs. 2–7, Theorem 1).
- [`Papers/arxiv_2604_03791/ReactionSparsity.lean`](Papers/arxiv_2604_03791/ReactionSparsity.lean): Reaction-wise moment support characterization (Theorem 2, Eq. 9), constructive monomial partitions $\Phi_i, \bar{\Phi}_i$ (Appendix A, Eq. 10) and $\Omega_i^{(k)}, \bar{\Omega}_i^{(k)}$ (Appendix B, Eq. 11), and Remarks 1–3.
- [`Papers/arxiv_2604_03791/MatrixDecomposition.lean`](Papers/arxiv_2604_03791/MatrixDecomposition.lean): Reduced moment and localizing submatrices (Eqs. 12–14), Frobenius coefficient decomposition (Lemma 1, Eqs. 15–16; Eq. 8), principal submatrix positive semidefiniteness (Lemma 2, Eqs. 21–22), reduced SDP relaxation (Theorem 3, Eqs. 23–26), Table II matrix dimension bounds, and the relaxation bound sandwich.
- [`Papers/arxiv_2604_03791/ChordalAndExamples.lean`](Papers/arxiv_2604_03791/ChordalAndExamples.lean): Chordal block-arrow sparsity graph and clique positive semidefinite completability (Section 5), structural gap between graphical completion and Hankel moment matrices, and the dimerization reaction example (Section 3.2, Eqs. 17–20) with a verified repair for Eq. (18).
- [Formalization Notes](#formalization-notes): Formalization notes and verified repair for the coefficient matrix in Eq. (18) of `arXiv:2604.03791`.

## Formalization Notes

### 1. Coefficient Matrix in Section 3.2 Example (Eq. 18)

- **Location**: `main.tex`, Section 3.2 (*Sparsity-based reformulation of the constraints*), Example, Eq. (18) (lines 412–422).
- **Statement discrepancy**: For the homo-bimolecular dimerization reaction $\mathcal{R}_3 : 2 X_1 \xrightarrow{\theta_3} X_2$ with stoichiometric vector $\bm{s}_3 = [-2, 1]^\top$, mass-action propensity $w_3(\bm{x}) = \theta_3 x_1(x_1 - 1)/2$ (Table I), and multi-index $\bm{\alpha} = [2, 1]^\top$ at truncation order $\mu = 3$ with basis $\bm{v}_2 = [1, x_1, x_2, x_1^2, x_1 x_2, x_2^2]^\top$, the reaction-wise moment generator polynomial in Eq. (1) expands to
  $$g_{3,[2,1]}(\bm{x}) = \{(\bm{x} + \bm{s}_3)^{[2,1]} - \bm{x}^{[2,1]}\} w_3(\bm{x}) = \theta_3 \left(\frac{1}{2} x_1^4 - \frac{5}{2} x_1^3 - 2 x_1^3 x_2 + 4 x_1^2 x_2 + 4 x_1^2 - 2 x_1 x_2 - 2 x_1\right).$$
  The symmetric $6 \times 6$ matrix $A_3(\bm{\alpha})$ written in Eq. (18) instead evaluates to
  $$\langle A_3(\bm{\alpha}), M(\mathcal{L}) \rangle = \theta_3 \mathcal{L}\left(-x_1^4 + 5 x_1^3 - 4 x_1^3 x_2 + 8 x_1^2 x_2 - 8 x_1^2 - 4 x_1 x_2 + 4 x_1\right),$$
  which differs from $\mathcal{L}(g_{3,[2,1]})$ by a factor of $-2$ on pure-$x_1$ monomials (omitting the $1/2$ factor in $w_3(\bm{x}) = \theta_3 x_1(x_1 - 1)/2$ and reversing the sign of $(\bm{x} + \bm{s}_3)^{\bm{\alpha}} - \bm{x}^{\bm{\alpha}}$) and a factor of $+2$ (opposite sign) on the $x_2$-coupled monomials $x_1 x_2, x_1^2 x_2, x_1^3 x_2$.
- **Counterexample**: In [`Papers/arxiv_2604_03791/ChordalAndExamples.lean`](Papers/arxiv_2604_03791/ChordalAndExamples.lean), `dimerization_eq18_erratum_counterexample` evaluates both sides at $\theta_3 = 1$ and the point-evaluation functional $\mathcal{L}(p) = p(2, 1)$ at the discrete copy-number state $(x_1, x_2) = (2, 1) \in \mathbb{N}_0^2$, proving $\mathcal{L}(g_{3,[2,1]}) = -4$ whereas $\langle A_3([2,1]^\top), M(\mathcal{L}) \rangle = -8 \neq -4$.
- **Exact repair**: Scaling Eq. (18) by $-1/2$ (`correctedA3` in [`ChordalAndExamples.lean`](Papers/arxiv_2604_03791/ChordalAndExamples.lean)) satisfies the exact identity
  $$\left\langle -\frac{1}{2} A_3(\bm{\alpha}), M(\mathcal{L}) \right\rangle = \mathcal{L}(g_{3,[2,1]}) + 4\theta_3 \mathcal{L}\bigl(x_1(x_1 - 1)^2 x_2\bigr)$$
  (`dimerization_corrected_genPoly_residual`), while reversing the sign of the $x_2$-coupled entries in $(-1/2) A_3(\bm{\alpha})$ yields the exact matrix $A_3^{\mathrm{exact}}(\bm{\alpha})$ (`exactA3`) satisfying $\langle A_3^{\mathrm{exact}}(\bm{\alpha}), M(\mathcal{L}) \rangle = \mathcal{L}(g_{3,[2,1]})$ for every linear functional $\mathcal{L}$ (`dimerization_exactA3_genPoly_eq`) together with the exact reduced decomposition into $\hat{A}_{3,1}^{\mathrm{exact}}$ and $\hat{A}_{3,2}^{\mathrm{exact}}$ (`dimerization_exact_matrix_decomposition`).
