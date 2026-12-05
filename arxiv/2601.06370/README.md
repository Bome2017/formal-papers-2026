# Linear Combination of Unitaries Decomposition for the Laplace Operator

Lean 4 formalization of Thomas Hogancamp, Reuben Demirdjian, and Daniel Gunlycke, *"A Linear Combination of Unitaries Decomposition for the Laplace Operator"* (`arXiv:2601.06370v1`).

## Source & Attribution

- **Title:** A Linear Combination of Unitaries Decomposition for the Laplace Operator
- **Authors:** Thomas Hogancamp, Reuben Demirdjian, Daniel Gunlycke
- **Original Copyright:** © 2026 Thomas Hogancamp, Reuben Demirdjian, Daniel Gunlycke
- **Source:** https://arxiv.org/abs/2601.06370 (`arXiv:2601.06370v1`)
- **License:** Creative Commons Attribution 4.0 International (CC BY 4.0) — https://creativecommons.org/licenses/by/4.0/ (Legal Code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties (CC BY 4.0 §5):** The adapted material is provided as-is without warranties or representations of any kind.
- **Modifications / Adaptation:** AI-generated Lean 4 formalization adapting and translating the mathematical definitions, theorem statements, and proofs into Lean 4.
- **Non-Endorsement:** No endorsement of this formalization by the original authors is implied.

## Module Structure

Root export: [`Papers/arxiv_2601_06370.lean`](Papers/arxiv_2601_06370/)

All paper-specific declarations live in `namespace Papers.arxiv_2601_06370`:

- [`Defs.lean`](Papers/arxiv_2601_06370/Defs.lean) — elementary gates, $\tau$-operators, multi-qubit operators (`pauliX`, `pauliZSite`, `incMat`, `decMat`, `cMat`, `cMinusMat`, `bMat`), finite-difference matrices (`A_dir`, `L_dir`, `A_per`, `L_per`, `A_nr`, `L_nr`, `D_dir`, `M_poly`), and higher-dimensional Kronecker embeddings (`kronEmbed`, `L_highDim`).
- [`LaplacianOperators.lean`](Papers/arxiv_2601_06370/LaplacianOperators.lean) — mesh-spacing positivity, invertibility of `A_dir`/`L_dir`/`A_nr` with Robin terms, singularity of `A_per`/`L_per`/`A_nr 0 0`, and the 1D Dirichlet stencil identity `L_dir_mulVec_sub_boundary`.
- [`GateOperators.lean`](Papers/arxiv_2601_06370/GateOperators.lean) — unitarity and algebraic identities for single-qubit gates, $\tau$-matrices, tensor powers, `cnotMat`, `incMat`, `decMat`, `cMinusMat`, `bMat`, and `kronEmbed`.
- [`PolynomialEncoding.lean`](Papers/arxiv_2601_06370/PolynomialEncoding.lean) — Pauli-$Z$ LCU decomposition of `M_poly n p` (`M_poly_lcu`), combinatorial term-count bound `sum_choose_le_exp_bound`, and Appendix D closed-form coefficients for low-degree polynomials (`M_poly_cubic_eq`).
- [`Decompositions.lean`](Papers/arxiv_2601_06370/Decompositions.lean) — Section 5 and Section 7 LCU decompositions (`A_per_lcu`, `A_dir_lcu`, `A_nr_lcu`, `L_highDim_lcu`), `tauZero_tensorPow_lcu`, `tauThree_tensorPow_lcu`, `tauWord_lcu`, `E_nr_eq`, and `L_highDim_twoDim_mixed`.
- [`Complexity.lean`](Papers/arxiv_2601_06370/Complexity.lean) — circuit-to-matrix bridge (`ancillaRestrictMat`, `ActsOnZeroAnc`, `ActsAsSystem`), dirty-ancilla `cMinusDirtyCircuit`, and elementary gate circuits `dirCircuit`, `perCircuit`, `nrCircuit`, `tauWordCircuit`.
- [`MainResults.lean`](Papers/arxiv_2601_06370/MainResults.lean) — Theorems 4.1, 4.3, and 4.5 (`thm1`, `thm2`, `thm3`) with Remarks 4.2 and 4.4 (`thm1_remark_pauli_terms`, `thm2_remark_neumann_seven`), Lemmas 6.1–6.2 (`lemma_1d_lcu_cost` / `lm1DLCU`, `lemma_highDim_lcu_cost` / `HD_lem`), asymptotic bounds (`oneDim_circuits_isBigO`), and Appendix A `tauWord` circuit realizations (`appendixA_tauWord_lcu_cost`).
- [`VQLSCircuits.lean`](Papers/arxiv_2601_06370/VQLSCircuits.lean) — `(n + 2)`-qubit controlled-unitary primitives (`sysEmbed`, `sysAncEmbed`, `vqlsBits`, `ketMinusAnc`, `ActsCtrlOnMinusAnc`, `ctrlIncCircuit`, `ctrlDecCircuit`, `phaseKickbackCircuit`), $Z$-free/$H$-free controlled LCU bodies `vqlsLcuCtrlBody` realizing every 1D unitary `oneDimLcuUnitary n α l` (`vqlsLcuCtrlBody_counts`, `vqlsLcuCtrlBody_acts`), and real-matrix preservation `elemCircuitUnitary_matrix_real`.
- [`VQLS.lean`](Papers/arxiv_2601_06370/VQLS.lean) — Section 2.2 VQLS cost functions (`vqlsBeta`, `vqlsDelta`, `vqlsLocalCost`, `vqlsLocalCostNorm`), Hadamard test expectation identities (`hadamardTestBeta_expectation`, `hadamardTestDelta_expectation`), full `(n + 2)`-qubit Figure 1/2 circuits and exact $Z_0$-expectation proofs (`fig1VqlsCircuit_expectation`, `fig2VqlsCircuit_expectation`), Lemma 6.3 (`lemma_vqls_cost` with `4 ≤ 6` extra Hadamards and `0` extra $Z$ gates), and Section 6.3 comparison against Kharazi et al. (`kharaziRepairedLcuExpr_eq_A_dir`, `kharaziLcuExpr_ne_A_dir`, `kharazi_sub_paper_cost_eq`, `kharazi_sub_paper_cost_ge`).
- [`Extensions.lean`](Papers/arxiv_2601_06370/Extensions.lean) — Section 8 constant- and polynomial-coefficient advection-diffusion decompositions (`theorem_4_const_advection`, `theorem_4_prose_variant`, `theorem_5_poly_advection`).
- [`MixedBoundaryExample.lean`](Papers/arxiv_2601_06370/MixedBoundaryExample.lean) — Appendix B 2D mixed Dirichlet–Robin stencil verification (`twoDimMixedBVec`, `appendixB_twoDim_mixed_stencil`, `twoDimMixedBVec_boundary_row_support`).

Reusable quantum-information primitives are formalized in `PaperLib/LinearAlgebra/QuantumInformation/`:
- [`CircuitComplexity.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/LinearAlgebra/QuantumInformation/CircuitComplexity.lean)
- [`BarencoDecomposition.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/LinearAlgebra/QuantumInformation/BarencoDecomposition.lean)
- [`IncrementCircuit.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/LinearAlgebra/QuantumInformation/IncrementCircuit.lean)

## Paper-to-Lean Declaration Map

| Paper Item | Source Location | Lean Declaration(s) |
| --- | --- | --- |
| Preliminaries, gates, $\tau_i$, $S_n$, $C_n$, $B_n$ | Sec. 2.1 (`main.tex:101-181`) | `gateI`–`gateH`, `tauZero`–`tauThree`, `incMat`, `decMat`, `cMat`, `cMinusMat`, `bMat` (`Defs.lean`, `GateOperators.lean`) |
| VQLS cost & Hadamard tests (Figs. 1–2) | Sec. 2.2 (`main.tex:182-221`) | `vqlsBeta`, `vqlsDelta`, `vqlsLocalCost`, `vqlsLocalCostNorm`, `hadamardTestBeta_expectation`, `hadamardTestDelta_expectation`, `fig1VqlsCircuit`, `fig1VqlsCircuit_expectation`, `fig2VqlsCircuit`, `fig2VqlsCircuit_expectation` (`VQLS.lean`) |
| 1D Dirichlet, Periodic, Neumann/Robin & $d$D Laplacians | Sec. 3 (`main.tex:222-351`) | `A_dir`, `L_dir`, `isUnit_A_dir`, `A_per`, `L_per`, `not_isUnit_A_per`, `A_nr`, `L_nr`, `not_isUnit_A_nr_zero`, `isUnit_A_nr_neg_inv`, `L_highDim` (`Defs.lean`, `LaplacianOperators.lean`) |
| Theorem 4.1 (Dirichlet Case, `thm1`) + Remark 4.2 | Sec. 4 (`main.tex:356-365`) | `thm1`, `thm1_remark_pauli_terms` (`MainResults.lean`) |
| Theorem 4.3 (Neumann/Robin Case, `thm2`) + Remark 4.4 | Sec. 4 (`main.tex:367-376`) | `thm2`, `thm2_remark_neumann_seven` (`MainResults.lean`) |
| Theorem 4.5 (Higher-Dimensions, `thm3`) + Remark 4.6 | Sec. 4 (`main.tex:379-388`) | `thm3` (`MainResults.lean`) |
| LCU Decompositions & Proofs | Sec. 5 & 7 (`main.tex:394-555, 665-681`) | `A_per_lcu`, `A_dir_lcu`, `neg_cMinusMat_eq`, `tauZero_tensorPow_lcu`, `E_nr_eq`, `A_nr_lcu`, `L_highDim_lcu` (`Decompositions.lean`) |
| Lemma 6.1 (1-dimensional LCU Cost, `lm1DLCU`) | Sec. 6.1 (`main.tex:564-578`) | `lemma_1d_lcu_cost`, `lm1DLCU`, `oneDim_circuits_isBigO` (`MainResults.lean`) |
| Lemma 6.2 (Higher-Dimensional LCU Cost, `HD_lem`) | Sec. 6.1 (`main.tex:584-593`) | `lemma_highDim_lcu_cost`, `HD_lem` (`MainResults.lean`) |
| Lemma 6.3 (VQLS Cost, `lmVQLS`) | Sec. 6.2 (`main.tex:618-628`) | `vqlsLcuCtrlBody_acts`, `vqlsLcuCtrlBody_counts` (`VQLSCircuits.lean`), `fig1VqlsCircuit_expectation`, `fig2VqlsCircuit_expectation`, `lemma_vqls_cost` (`VQLS.lean`) |
| Comparison with Kharazi et al. | Sec. 6.3 (`main.tex:632-664`) | `kharaziLcuExpr_ne_A_dir`, `kharaziRepairedLcuExpr_eq_A_dir`, `kharazi_sub_paper_cost_eq`, `kharazi_sub_paper_cost_ge` (`VQLS.lean`) |
| Theorem 8.1 (Constant Advection, `thm4`) | Sec. 8.1 (`main.tex:685-750`) | `D_dir_eq`, `L_dir_add_D_dir_mulVec_sub_boundary`, `A_dir_add_sq_D_dir_lcu`, `theorem_4_const_advection`, `theorem_4_prose_variant` (`Extensions.lean`) |
| Theorem 8.2 (Polynomial Advection, `thm5`) | Sec. 8.2 (`main.tex:751-813`) | `M_poly_lcu`, `sum_choose_le_exp_bound`, `L_dir_add_M_poly_D_dir_mulVec_sub_boundary`, `theorem_5_poly_advection` (`PolynomialEncoding.lean`, `Extensions.lean`) |
| LCU Decompositions for $\mathbb{T}$ Terms | App. A (`main.tex:830-884`) | `tauOne_tensorPow_lcu`, `tauTwo_tensorPow_lcu`, `tauWord_lcu`, `tauWord_unscaled_ne`, `appendixA_tauWord_lcu_cost` (`Decompositions.lean`, `MainResults.lean`) |
| 2D Mixed Boundary Example | App. B (`main.tex:885-917`) | `L_highDim_twoDim_mixed` (`Decompositions.lean`), `twoDimMixedBVec`, `appendixB_twoDim_mixed_stencil`, `twoDimMixedBVec_boundary_row_support` (`MixedBoundaryExample.lean`) |
| Low-Degree Polynomial LCU Coefficients | App. D (`main.tex:918-1002`) | `polyRecCoeff_one_empty`–`polyRecCoeff_three_triple`, `M_poly_cubic_eq` (`PolynomialEncoding.lean`) |

## Formalization Notes

During formalization of `arXiv:2601.06370v1`, the following minor source discrepancies were observed and resolved:

1. **Definition of $\tau_1$ (`main.tex:128`, Eq. `tau_def`):** The display prints $\tau_1 = |0\rangle\langle 0|$ identically to $\tau_0$, whereas Appendix A (`tau_0_rels`, `tau_3`, `tau_5`) uses $\tau_1 = \tau_0 X = |0\rangle\langle 1|$. We formalize $\tau_1$ as $|0\rangle\langle 1|$ (`tauOne`).
2. **Missing $\frac{1}{4}$ prefactor in $\bigotimes_{j=1}^n \tau_{r_j}$ (`main.tex:879`, Eq. `tau_6`):** The displayed four-term expansion omits the overall $\frac{1}{4}$ factor present in Eq. `tau_3` (`main.tex:860`). We prove the scaled decomposition `tauWord_lcu` (and `appendixA_tauWord_lcu_cost`) and confirm that the unscaled formula does not hold (`tauWord_unscaled_ne`).
3. **Sign of the identity term in `explicit_khar` (`main.tex:640`):** The quoted expression $+2 I^{\otimes n} + \frac{1}{2} S_n + \frac{1}{2} S_n^\dagger + \frac{1}{2} S_n C^k Z + \frac{1}{2} C^k Z S_n^\dagger$ evaluates to $A_{n,1} + 4 I^{\otimes n}$ (`kharaziLcuExpr_eq_four_add_A_dir`, `kharaziLcuExpr_ne_A_dir`, `kharaziLcuExpr_ne_neg_A_dir`). Negating $+2 I^{\otimes n}$ to $-2 I^{\otimes n}$ yields $A_{n,1}$ (`kharaziRepairedLcuExpr_eq_A_dir`).
4. **Grid-step scaling in Theorem 8.1 (`thm4`) and Theorem 8.2 (`thm5`) (`main.tex:742, 749, 807`):** The prose/theorem statements write $A_{n,1} + p h_1 D_n$ (resp. $A_{n,1} + h_1 M(p) D_n$) whereas Eq. `intm_1` and the finite-difference scaling $h_1^2 L_{n,1}$ use $h_1^2$. We formalize both the $h_1^2$ scaling (`theorem_4_const_advection`, `theorem_5_poly_advection_sq`) and the rescaled $h_1$ variant (`theorem_4_prose_variant`, `theorem_5_poly_advection_prose`), deduced from `theorem_5_poly_advection` proved for an arbitrary real scalar `c : ℝ`.
5. **Hadamard and $Z$ gate counts in Lemma 6.3 (`lmVQLS`, `main.tex:619` vs. `main.tex:627`):** Direct gate summation over the 10-term Neumann/Robin circuit gives up to $12$ Hadamards, whereas preparing the second ancilla once in $|-\rangle = H X |0\rangle$ and realizing every controlled multi-controlled-$Z$ and global phase flip via phase-kickback (`vqlsLcuCtrlBody_acts`, `fig1VqlsCircuit_expectation`, `fig2VqlsCircuit_expectation`) achieves exact overlap expectations with $4 \le 6$ extra Hadamard gates and $0$ extra $Z$ gates outside $V$ and $U_b$ (`lemma_vqls_cost`).
6. **Normalization in `local_cost` (`main.tex:196`):** The display prints $\frac{1}{2N}$ where the $n$-qubit local cost sum over $j = 1, \dots, n$ uses $\frac{1}{2n}$ (`vqlsLocalCostNorm` alongside the literal `vqlsLocalCost`).
7. **Row support in Appendix B (`main.tex:905`):** The prose states that $\mathbf{b}_1$ enters the "last $N_2$ rows"; in row-major ordering $a = j N_1 + i$, $\mathbf{b}_1$ enters the last $N_1 = 2^{n_1}$ rows (`a ≥ N₁ * (N₂ - 1)`), verified in `appendixB_twoDim_mixed_stencil` and `twoDimMixedBVec_boundary_row_support`.
8. **Barenco gate-cost range in Section 6.3 (`main.tex:652`):** Using Barenco Lemma 7.4 ($2|H| + 8(k - 5)|T_3|$ for $C^k Z$ on $k = n + 1$ qubits) requires $n \ge 5$ for the exact difference identity `kharazi_sub_paper_cost_eq`, while the symbolic excess formula already satisfies $\ge n |T_3|$ for $n \ge 4$ (`kharaziExcessFormula_ge`).
