# An Improved Upper Bound for Multicolour Ramsey Numbers (`arXiv:2609.04596`)

Lean 4 formalization of *An Improved Upper Bound for Multicolour Ramsey Numbers* by Sunghyeon Jo (`arXiv:2609.04596`, 2026).

## Source & Attribution

- **Title**: *An Improved Upper Bound for Multicolour Ramsey Numbers*
- **Author(s)**: Sunghyeon Jo
- **Copyright**: Copyright © 2026 Sunghyeon Jo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.04596 (`arXiv:2609.04596`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Covered source**: All definitions, lemmas, propositions, theorems, and corollaries in the source preprint (`main.tex`, Sections 1–4).
- **Unconditional vs. conditional declarations**: `EntropyPotential`, `weighted_erdos_szekeres_regularization` (Section 2), and the Section 4 hierarchy check and threshold scale (`constant_choice_ineq`, `calTRD`, plus `paramA`, `paramZeta`, `paramGamma`, `paramCrnd`) are unconditional. Because Section 3 of the paper invokes Theorem 3.4 and Lemma 4.1 of G. Yang and Y. Mao (*New upper bound for multicolor Ramsey numbers*, `arXiv:2608.01962`, 2026 — an unrefereed preprint), the density-increment input is represented in `PaperLib.Combinatorics.Ramsey.DensityIncrement` as the `Prop` definition `SimpleGraph.TopEdgeLabeling.YangMaoDensityIncrementHypothesis`, and `yangMaoConst`, `book_of_density_bounds`, the parameterized Section 4 constants/`parameter_selection_bounds` (taking `C₀ > 0`), `reservoir_lower_bound`, `offdiag_ramsey_flex`, `offdiag_ramsey_bound`, `diagonal_ramsey_improved`, and `offdiag_ramsey_limsup` take that `Prop` (or `C₀ > 0`) as an explicit hypothesis binder.

## Module Map

| Module | Source Sections | Key Declarations |
| --- | --- | --- |
| `Papers/arxiv_2609_04596/EntropyPotential.lean` | Sections 1–2 | `ramseyEntropy`, `ramseyPotential`, `deltaEntropy`, `erdosSzekeres_multinomial_exp_bound`, `entropy_kl_identity`, `entropy_kl_lower_bound`, `potential_step_bound` |
| `Papers/arxiv_2609_04596/WeightedRegularization.lean` | Section 2 | `weighted_erdos_szekeres_regularization` |
| `Papers/arxiv_2609_04596/BookLemma.lean` | Section 3 | `yangMaoConst`, `yangMaoConst_spec`, `yangMaoC`, `bookPi`, `bookRho`, `bookXi`, `book_of_density_bounds` |
| `Papers/arxiv_2609_04596/ParameterSelection.lean` | Section 4 | `paramA`, `paramZeta`, `paramGamma`, `paramB`, `paramCrnd`, `paramK0`, `thetaRD`, `calTRD`, `paramGammaTheta`, `paramEta`, `paramT`, `paramSStar`, `paramP`, `paramDelta`, `paramLam0`, `parameter_selection_bounds` |
| `Papers/arxiv_2609_04596/OffDiagonalInduction.lean` | Section 4 | `reservoir_lower_bound`, `ramseyExponent`, `ramseyUpperBound`, `offdiag_ramsey_flex` |
| `Papers/arxiv_2609_04596/MainTheorems.lean` | Sections 1, 4 | `filterOrderOpt`, `offdiag_ramsey_bound`, `diagonal_ramsey_improved`, `offdiag_ramsey_limsup` |
| `Papers/arxiv_2609_04596.lean` | — | Root re-export of all six modules |

## Fidelity Table

| Source Label | Paper Statement | Lean Declaration | Module | Axioms | Notes | Status |
| --- | --- | --- | --- | --- | --- | --- |
| `thm:main` | Diagonal Ramsey bound $R_r(k) \le r^{rk}\exp(-c k / (r \log^2(2r)))$ for $k \ge K r^2 \log^6(2r)$ | `Papers.arxiv_2609_04596.diagonal_ramsey_improved` | `MainTheorems.lean` | Standard Lean axioms (explicit `(hYM : YangMaoDensityIncrementHypothesis)` binder) | Derived from `offdiag_ramsey_bound` on constant vector | Verified |
| `thm:offdiag` | Off-diagonal bound $R(\mathbf{k}) \le \lceil\exp(H(\mathbf{k}) - c\psi(\mathbf{k})/(r\log^2(2r)) + C r\log^4(2r))\rceil$ | `Papers.arxiv_2609_04596.offdiag_ramsey_bound` | `MainTheorems.lean` | Standard Lean axioms (explicit `(hYM : YangMaoDensityIncrementHypothesis)` binder) | Specializes `offdiag_ramsey_flex` at $d = \max\{3, \lceil\frac12\log(2r)\rceil\}$ | Verified |
| `lem:entropy` | Exact KL identity $H(\mathbf{k}) + \sum u_i \log q_i - H(\mathbf{c}) = \Delta_{\mathbf{k}}(\mathbf{u})$ and quadratic lower bound | `Papers.arxiv_2609_04596.entropy_kl_identity`, `Papers.arxiv_2609_04596.entropy_kl_lower_bound` | `EntropyPotential.lean` | Standard Lean axioms | Full proof for arbitrary $\mathbf{k} \in \mathbb{R}_{>0}^r$, $\mathbf{u} \in \mathbb{R}_{\ge 0}^r$ with $\mathbf{k} - \mathbf{u} \in \mathbb{R}_{>0}^r$ | Verified |
| `lem:potential` | One-step potential estimate $\Gamma(\psi(\mathbf{k}) - \psi(\mathbf{c})) \le 4\Gamma U/r + \frac12\Delta_{\mathbf{k}}(\mathbf{u}) + 10\Gamma^2 m$ | `Papers.arxiv_2609_04596.potential_step_bound` | `EntropyPotential.lean` | Standard Lean axioms | Matches Cauchy–Schwarz and AM–GM estimate | Verified |
| `lem:weighted` | Weighted Erdős–Szekeres regularization with size bound and stopping/degree alternative | `Papers.arxiv_2609_04596.weighted_erdos_szekeres_regularization` | `WeightedRegularization.lean` | Standard Lean axioms | Full constructive induction | Verified |
| `lem:increment` | Yang–Mao colour-dependent density increment (Theorem 3.4 & Lemma 4.1 of `arXiv:2608.01962`) | `SimpleGraph.TopEdgeLabeling.YangMaoDensityIncrementHypothesis` | `PaperLib.Combinatorics.Ramsey.DensityIncrement` | Standard Lean axioms (`Prop` def) | Preprint input modeled as explicit `Prop` hypothesis binder | Hypothesis def |
| `thm:book` | Colour-dependent multicolour book theorem | `Papers.arxiv_2609_04596.book_of_density_bounds` | `BookLemma.lean` | Standard Lean axioms (explicit `(hYM : YangMaoDensityIncrementHypothesis)` binder) | Full boost/spine-extension tracking proof | Verified |
| `thm:offdiag-flex` | Proposition (Section 4): flexible filter-order off-diagonal Ramsey bound for $3 \le d \le \max\{3, \log(2r)\}$ | `Papers.arxiv_2609_04596.offdiag_ramsey_flex` | `OffDiagonalInduction.lean` | Standard Lean axioms (explicit `(hYM : YangMaoDensityIncrementHypothesis)` binder) | Strong induction on $\sum_i k_i$ | Verified |
| `lem:parameters` | Constant hierarchy and parameter selection estimates (`p_i`, `L_i`, `Π_i`, `Ξ`, `θ^2 m ≥ C_rnd`) | `Papers.arxiv_2609_04596.parameter_selection_bounds` | `ParameterSelection.lean` | Standard Lean axioms (parameterized by `0 < C₀`; `constant_choice_ineq` unconditional) | Proves $\log(4r) \le L_i \le (C_{L,0} + \log(1/b))\log(2r)$, yielding $L_i = \Theta(\log(2rd))$ uniformly under $3 \le d \le \max\{3, \log(2r)\}$ since $\log(2r) \le \log(2rd) \le 2\log(2r)$ | Verified |
| `lem:reservoir` | Reservoir lower bounds (`η|W| ≥ 1`, `|W| ≥ 2rt exp(rtΞ)`, `|W| ≥ p_i^{-t} exp(Π_i t)`) when $s < s_\ast$ | `Papers.arxiv_2609_04596.reservoir_lower_bound` | `OffDiagonalInduction.lean` | Standard Lean axioms (parameterized by `0 < C₀`) | Depends on `parameter_selection_bounds` | Verified |
| `cor:offdiag` | Asymptotic saving $\limsup_{n\to\infty} \frac1n\log R(\lceil\alpha_1 n\rceil, \dots, \lceil\alpha_r n\rceil) \le H(\boldsymbol\alpha) - c\frac{2\alpha_{\min}-\alpha_{\max}}{r\log^2(2r)}$ | `Papers.arxiv_2609_04596.offdiag_ramsey_limsup` | `MainTheorems.lean` | Standard Lean axioms (explicit `(hYM : YangMaoDensityIncrementHypothesis)` binder) | Uses homogeneity and continuity of `ramseyEntropy` | Verified |
