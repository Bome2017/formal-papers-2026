# Linear Combination of Unitaries with Exponential Convergence (`arXiv:2601.18024v1`)

Lean 4 formalization of the mathematical definitions, decompositions, circuit constructions, and optimization theorems in `arXiv:2601.18024v1` (*Linear combination of unitaries with exponential convergence* by P. Brearley and T. L. Howarth).

All formalized definitions and theorems live in `namespace Papers.arxiv_2601_18024` and are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

## Source & Attribution

- **Title**: *Linear combination of unitaries with exponential convergence*
- **Author(s)**: P. Brearley, T. L. Howarth
- **Copyright**: Copyright © 2026 P. Brearley, T. L. Howarth (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.18024v1 (`arXiv:2601.18024v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formal mathematical definition, lemma, corollary, algebraic identity, and analytical bound in the compiled `main.tex` of `arXiv:2601.18024v1` is formalized and proved under standard Lean axioms:

- **Section 1–2 (`Decomposition.lean`)**: Cartesian decomposition `A = H₁ + i H₂` (Eq. (2)), operator-norm and `2s`-sparsity bounds, unitarity of `exp(±i k τ H)`, matrix sine via complex exponentials (Eq. (8)), quantitative second-order (`p = 2`, Eqs. (1), (3), (4)) and fourth-order (`p = 4`, Eq. (5)) finite-difference LCU error bounds, the `4m`-term Fourier-LCU decomposition (Eqs. (6)–(10)), spectral-norm approximation bounds for Hermitian and general operators, and the subnormalization formula (Eq. (14)).
- **Section 3 (`BlockEncoding.lean`)**: Definition 1 (`IsBlockEncoding`) on `n`-qubit operators and `(n_a + n)`-qubit unitaries using `Cslib.Quantum.Qubits` and `Matrix.Norms.L2Operator`, subnormalization lower bound `‖A‖₂ - ε ≤ α`, amplitude/phase preparation columns `V_{i,0}` and `W_{i,0}` (Eqs. (11)–(12)) with proved unitary extensions, controlled-unitary `SELECT` and LCU circuit `(Wᴴ ⊗ I) SELECT (V ⊗ I)` (Eq. (13)), postselection success probability `1 / (α Q)²`, and full Fourier-LCU block-encoding theorems.
- **Section 4 (`CoefficientSelection.lean`)**: Continuous `L²([-π/η, π/η])` least-squares problem (Eq. (15)), positive definiteness of the sine Gram matrix `G(η)`, existence and uniqueness of `a^{LS}` characterized by normal equations `G(η) a = b(η)`, first-order optimality for `η⋆` (Eqs. (18)–(19)), global minimizer existence and **Lemma 1** (monotonicity of `J_m⋆(λ; η)` for `λ > 0`, `η > 1`), Pareto optimality, **Corollary 1** (monotonicity of `α_m⋆(ε; η)`), uniform and `L²` density of Fourier-extension sine series for `η > 1`, **Corollary 2** (existence of the finite limit `α_∞⋆`), and end-to-end block-encoding existence for every nonzero `n`-qubit operator `A` and every `ε > 0`, `η > 1`.
- **Sections 5–6 (`ResourceAndExamples.lean`)**: Ancilla qubit count `n_a = ⌈log₂(4m)⌉`, parametric `Asymptotics.IsBigO` derivation of `α = O(‖A‖₂ log log(1/ε))` and gate complexities `O((s + 1) log²(1/ε) log log(1/ε))` and `O(Q (s + 1) ‖A‖₂ log²(1/ε) log² log(1/ε))`, trace- and Hermiticity-preservation of the Lindblad master-equation generator (Eq. (22)), the driven dephasing qubit Hamiltonian and dephasing operator (Eqs. (23)–(24)) built on `Cslib.Quantum.pauliX` and `Cslib.Quantum.pauliZ`, and concrete non-degenerate joint-hypothesis witnesses.

Empirical numerical fits (`η = 2 + 0.460 m^{-0.319}`), the empirical observation `∑ |a_k| = O(log m)` for `m ≤ 16`, quadrature tables (Tables A and B), and statevector simulation plots (Figures 2–4) are computational illustrations in the paper rather than proved theorems and are not formalized as numeric data dumps.

## Modules

| Module | Summary |
| :--- | :--- |
| `Papers/arxiv_2601_18024.lean` | Public umbrella re-exporting all submodules |
| `Papers/arxiv_2601_18024/Decomposition.lean` | Cartesian, finite-difference, and Fourier-LCU decompositions and error bounds (Sections 1–2) |
| `Papers/arxiv_2601_18024/BlockEncoding.lean` | Definition 1 (`IsBlockEncoding`), unitary `V`/`W` extensions, LCU circuit, and block-encoding theorems (Section 3) |
| `Papers/arxiv_2601_18024/CoefficientSelection.lean` | Least squares, `η⋆`, regularized functional `J`, Lemma 1, Corollaries 1–2, Fourier density (Section 4) |
| `Papers/arxiv_2601_18024/ResourceAndExamples.lean` | Ancilla count, Section 5 asymptotic scaling, Section 6 Lindblad/qubit model, and non-degenerate witnesses |

## Correspondence with Compiled Source (`main.tex`)

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2601_18024.*`) |
| :--- | :--- |
| Eq. (1)–(5) (`main.tex:58-82`) | `hermitianPart`, `antiHermitianPart`, `eq_hermitianPart_add_I_smul_antiHermitianPart`, `sin_div_eq_exp_sub_exp`, `abs_sin_div_sub_le`, `norm_sub_secondOrder_hermitian_le`, `norm_sub_secondOrder_lcu_le`, `norm_sub_fourthOrder_lcu_le` |
| Eq. (6)–(10) (`main.tex:92-120`) | `sineSeries`, `matrixSin`, `hermitianFourierApprox`, `fourierLCUApprox`, `fourierLCUCoeff`, `fourierLCUUnitary`, `sum_fourierLCUCoeff_smul_unitary`, `norm_sub_hermitianFourierApprox_le`, `norm_sub_fourierLCUApprox_le` |
| Eq. (11)–(13) (`main.tex:123-145`) | `lcuPrepColV`, `lcuPrepColW`, `lcuPrepColV_mul_star_lcuPrepColW`, `exists_unitaryGroup_col_eq`, `selectUnitary`, `lcuCircuitUnitary`, `blockEncodeBlock_lcuCircuitUnitary`, `exists_lcu_blockEncoding` |
| Definition 1 (`main.tex:148-152`) | `IsBlockEncoding`, `IsBlockEncoding.norm_sub_le`, `postselection_prob_eq`, `exists_fourierLCU_blockEncoding`, `exists_fourierLCU_blockEncoding_optimalTau` |
| Eq. (14) (`main.tex:156`) | `sum_norm_fourierLCUCoeff`, `subnorm_of_optimalTau` |
| Eq. (15), (18)–(19) (`main.tex:176-198`) | `l2ErrorSq`, `fourierGramMatrix`, `fourierGramMatrix_posDef`, `isMinOn_l2ErrorSq_iff_normal_eq`, `existsUnique_isMinOn_l2ErrorSq`, `etaStar_stationarity_iff`, `hasDerivAt_coeffL1Norm` |
| Eq. (20) (`main.tex:206`) | `l2Error`, `l2Error_eq_eLpNorm_toReal`, `unitSubnorm`, `regLoss`, `regLossOpt`, `exists_isMinOn_regLoss` |
| Lemma 1 (`main.tex:210-233`) | `regLossOpt_succ_le`, `regLossOpt_antitone`, `exists_limit_regLossOpt`, `isParetoOptimal_of_isMinOn_regLoss` |
| Corollary 1 (`main.tex:237-242`) | `feasibleSet`, `alphaStar`, `exists_isMinOn_unitSubnorm_feasible`, `alphaStar_antitone`, `alphaStar_toReal_antitone_of_nonempty` |
| Corollary 2 (`main.tex:243-248`) | `exists_sineSeries_uniform_approx`, `exists_feasible_of_pos`, `exists_limit_alphaStar`, `feasibleSet_zero_eq_empty`, `exists_fourierLCU_blockEncoding_of_pos` |
| Section 5 (`main.tex:270-276`) | `ancillaCount`, `four_mul_le_two_pow_ancillaCount`, `ancillaCount_two_pow`, `isMatrixSparse_hermitianPart`, `isMatrixSparse_antiHermitianPart`, `subnorm_isBigO_log_log`, `blockEncoding_gateCost_isBigO`, `total_gateCost_isBigO` |
| Section 6, Eq. (22)–(24) (`main.tex:285-305`) | `lindbladGenerator`, `trace_lindbladGenerator`, `isHermitian_lindbladGenerator`, `pauliY`, `drivenQubitHamiltonian`, `drivenQubitHamiltonian_isHermitian`, `dephasingOp`, `dephasingOp_isHermitian` |

## Formalization Notes

- **Extended-real convention and positivity of `ε` in Corollaries 1–2 (`main.tex:237-248`)**: For small dictionary sizes `m` and a small error budget `ε > 0`, the feasible set `F_m(ε; η) = {a ∈ ℝ^m : ‖τ - Φ_m a‖₂ ≤ ε}` can be empty. Following the standard convex-optimization convention `inf ∅ = ∞`, we define `alphaStar m ε η : ℝ≥0∞`, under which Corollary 1 (`alphaStar_antitone`) holds unconditionally for all `m ∈ ℕ`, and every nonempty `F_m(ε; η)` attains a finite real minimum (`exists_isMinOn_unitSubnorm_feasible`). For Corollary 2 (`exists_limit_alphaStar`), the standing positive-budget convention `ε > 0` from Definition 1 (`main.tex:149`) and `η > 1` are stated explicitly; using density of trigonometric polynomials on `AddCircle (2π)`, we prove `exists_feasible_of_pos` (eventual nonemptiness of `F_m(ε; η)` for all `m ≥ m₀`), which guarantees that the monotone limit `α_∞⋆` is genuinely finite rather than `∞`. Sharpness of `ε > 0` is recorded by `feasibleSet_zero_eq_empty`, which shows via real-analytic continuation that `F_m(0; η) = ∅` for every `m` and `η > 0`.
- **Formalized arXiv revision**: This formalization is pinned to `arXiv:2601.18024v1` (*Linear combination of unitaries with exponential convergence* by P. Brearley and T. L. Howarth), matching the compiled `main.tex` source verbatim. Later arXiv revisions of `arXiv:2601.18024` are not targeted by this release.

## Verification

Verified with:

```bash
lake build
lake exe module-system Papers.arxiv_2601_18024
lake exe axioms --module Papers.arxiv_2601_18024
lake exe runLinter --no-build
```
