# Formalization of "qSHIFT: An Adaptive Sampling Protocol for Higher-Order Quantum Simulation"

## Source & Attribution

- **Title**: *qSHIFT: An Adaptive Sampling Protocol for Higher-Order Quantum Simulation*
- **Author(s)**: Sangjin Lee, Sangkook Choi
- **Copyright**: Copyright © 2026 Sangjin Lee, Sangkook Choi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.26263 (`arXiv:2604.26263v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization Code License**: Apache License 2.0 (`Apache-2.0`; see `formalization.yaml`)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package provides a Lean 4 (`v4.36.0`) formalization of Sangjin Lee and Sangkook Choi,
*"qSHIFT: An Adaptive Sampling Protocol for Higher-Order Quantum Simulation"* (`arXiv:2604.26263`).
All definitions and theorems live in `namespace Papers.arxiv_2604_26263` and are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`s and zero megatheorem axioms.

The formalization works over arbitrary complete normed `ℂ`-algebras and C*-algebras (with
expectation-value statements over complete complex inner-product spaces `EuclideanSpace`/Hilbert
spaces, bridged to `Cslib.Quantum.AlgState` and `Cslib.Quantum.pauliX`/`pauliZ` from
`cslib-frontier`). All compiled mathematical claims of `arXiv:2604.26263` — Sections 2–5,
Algorithm 1, Table 1, and Appendices A–C — are proved faithfully, with literal compiled-source
formulations and notation repairs documented alongside compiling counterexamples and sharp theorems
in [Formalization Notes](#formalization-notes).

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2604_26263.lean` | Root umbrella re-exporting all 10 submodules |
| `Papers/arxiv_2604_26263/Defs.lean` | `HamiltonianSum`, nested commutators, `adCLM`, `heisenbergConj`, `expUnitaryOp`, Hadamard/BCH identities, exponential tail bounds, `expectVal` (bridged to `Cslib.Quantum.AlgState`), quasi-probability helpers, `finiteExpect`/`finiteVariance` |
| `Papers/arxiv_2604_26263/NoncommFPS.lean` | Formal noncommutative power series `NoncommFPS L`, concatenation product, `expGen`, `expNegGen`, `expSeq`, `expNegSeq`, `expTarget`, `delDeriv`, `antipode`, `reverseFPS` |
| `Papers/arxiv_2604_26263/DiagSubst.lean` | Diagonal substitution `substDiag`, exact mutual invertibility `substDiag_cExp_cLog`/`substDiag_cLog_cExp`, and `tildeDel` |
| `Papers/arxiv_2604_26263/QShiftAlgebra.lean` | Closed-form `qshiftQuasiProb`, order-`r` matching, uniqueness and full rank `L^r` (`qshiftDegMatrix_isUnit_det`), reversal symmetry, multi-round matching, and exact degree-`(r + 1)` error parity laws |
| `Papers/arxiv_2604_26263/Trotter.lean` | First- and second-order Trotter–Suzuki product formulas (`O(t^2)` and `O(\lvert t\rvert^3)`), single-qubit Pauli operators (`Cslib.Quantum.pauliX`/`pauliZ`), and Section 2.1 `V_3` witness |
| `Papers/arxiv_2604_26263/QDrift.lean` | qDRIFT channel iteration, `O(t^2 / N)` operator/expectation-value error bounds, i.i.d. variance identity, and Appendix A.2 `O(t^2 / N)` variance expansion |
| `Papers/arxiv_2604_26263/QShiftLift.lean` | Banach-algebra lifting `evalWordCLM`, `evalFPSDeg`, `seqConjCLM`, norm-summable Cauchy products, and explicit remainder bounds |
| `Papers/arxiv_2604_26263/QShiftProtocol.lean` | Single-round, generalized unequal-round, and multi-round `(N, r)`-qSHIFT `O(\lvert t\rvert^{r+1})` error bounds, leading-error `N`-scaling parity, exact `(N, r = 2)` closed form, and Table 1 gate-complexity / `r → ∞` theorems |
| `Papers/arxiv_2604_26263/QuasiProbVariance.lean` | Quasi-probability unbiasedness, positive/negative splitting, general `O(Z(p)^2)` and `Z(p) = 1` `O((λ M t)^2)` variance bounds, sample-complexity threshold `M ≥ Var / ε^2`, and zero-`totalOp` witness |
| `Papers/arxiv_2604_26263/Examples.lean` | Appendix C.1–C.4 closed-form distributions, Section 4 Eq. (228) witness, and the 6-qubit 1D TFIM benchmark on `EuclideanSpace ℂ (Fin 6 → Bool)` |

## Formalized Results

| Source section / item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2604_26263` |
| :--- | :--- |
| Sec. 2.1: Heisenberg evolution & Hamiltonian sum (`main.tex:75–81`) | `HamiltonianSum`, `heisenbergConj`, `expUnitaryOp`, `expectVal`, `expectVal_toEuclideanLin_eq_algState`, `heisenbergConj_expUnitaryOp_eq_exp_ad` |
| Sec. 2.1: First-order Trotter–Suzuki `V_1(t)` error `O(t^2)` (`main.tex:84–95`) | `trotterFirstOp`, `trotterFirst_heisenbergConj_error_le`, `trotterFirst_heisenbergConj_error_isBigO` |
| Sec. 2.1: Second-order symmetric Trotter–Suzuki error `O(\lvert t\rvert^3)` & literal `V_3` note (`main.tex:88–95`) | `trotterSecondOp`, `trotterSecond_heisenbergConj_error_isBigO`, `trotterPaperLiteralV3Op`, `trotterPaperLiteralV3_not_isBigO_sq` |
| Sec. 2.2 & App. A.1: qDRIFT protocol & `O(t^2 / N)` error (`main.tex:116–129, 396–436`) | `qdriftStepChannel`, `qdriftEnsembleOp`, `qdriftEnsembleOp_eq_iterate`, `norm_qdriftStepChannel_le`, `qdrift_step_error_le`, `qdrift_error_le`, `qdrift_expectVal_error_le`, `qdrift_expectVal_error_isBigO` |
| Sec. 2.2 & App. A.2: qDRIFT variance expansion (`main.tex:131–137, 439–475`) | `qdriftVariance`, `finiteVariance_iid_sum`, `qdriftVariance_asymptotic_expansion`, `qdrift_variance_leading_coeff_scales_inv_N` |
| Sec. 3 & App. B.1: Noncommutative FPS, order-`r` matching, uniqueness & `L^r` rank (`main.tex:152–173, 496–585`) | `NoncommFPS`, `substDiag`, `substDiag_cExp_cLog`, `substDiag_cLog_cExp`, `qshiftQuasiProb`, `qshiftRoundFPS`, `qshiftRoundFPS_matches_up_to`, `qshiftQuasiProb_sum_eq_one`, `qshiftQuasiProb_unique_of_deg_eq`, `qshiftDegMatrix`, `qshiftDegMatrix_mulVec_injective`, `qshiftDegMatrix_isUnit_det` |
| Sec. 3 Eq. (178)–(179): `(N, r = 2)` linear system & closed form (`main.tex:176–180`) | `qshift_r2_row_col_sum`, `histOrderedPairCount`, `qshift_r2_offdiag`, `qshift_r2_diag`, `qshift_r2_paper_eq179_counterexample` |
| Sec. 3 & Alg. 1: Multi-round & generalized unequal-round `(N, r)`-qSHIFT `O(\lvert t\rvert^{r+1})` error (`main.tex:185–210, 326–378, 511–534`) | `qshiftRoundEnsembleOp`, `qshiftGenRoundEnsembleOp`, `qshiftMultiRoundEnsembleOp`, `qshiftRoundEnsembleOp_taylor_match`, `qshiftRoundEnsembleOp_error_le`, `qshiftGenRoundEnsembleOp_error_le`, `qshiftMultiRoundEnsembleOp_error_le`, `qshiftMultiRoundEnsembleOp_expectVal_error_isBigO` |
| Sec. 3 & Table 1: Multi-round `N`-scaling parity (`Θ((λ t)^{r+1}/N^r)` even `r`; `O(\lvert t\rvert^{r+2})` odd `r`, even `k`) (`main.tex:205, 297, 614`) | `qshiftMultiRoundFPS_err_recurrence`, `qshiftMultiRoundFPS_err_even`, `qshiftMultiRoundFPS_err_odd`, `qshiftMultiRoundEnsembleOp_leading_error_even`, `qshiftMultiRoundEnsembleOp_leading_error_odd`, `qshift_r2_uniform_N_cube_counterexample` |
| Sec. 3, Sec. 5 & App. B.2: Quasi-probability sampling, variance & sample complexity (`main.tex:190–203, 258–266, 533, 586–621`) | `quasiProbNorm`, `quasiProbDist`, `quasiProbSign`, `quasiProb_unbiased`, `quasiProb_unbiased_complex`, `quasiProb_split_pos_neg`, `quasiProbEstimatorVariance`, `quasiProbEstimatorVariance_eq`, `quasiProbEstimatorVariance_of_norm_eq_one`, `qshiftQuasiProbVariance`, `qshiftQuasiProbVariance_asymptotic_general`, `qshiftQuasiProbVariance_eq_one_le`, `qshiftQuasiProbVariance_eq_one_isBigO`, `finiteVariance_iid_mean`, `sampleCount_sufficient_for_mse`, `qshift_variance_zero_totalOp_pos_witness` |
| Table 1 & Sec. 5: Gate complexity & `r → ∞` no-fast-forwarding limit (`main.tex:257, 271, 297`) | `qshift_gate_complexity_sufficient`, `qshift_gate_complexity_tendsto_linear` |
| Sec. 4: 6-qubit 1D TFIM benchmark & Eq. (227–242) (`main.tex:213–251`) | `SixQubitSpace`, `siteOpMatrix`, `pauliXAt`, `pauliZAt`, `tfim6H1`, `tfim6H2`, `tfim6Obs`, `tfim6Ham`, `tfim6State`, `tfim6Ham_noncomm`, `tfim6_qshift_r2_probs`, `tfim6_qshift_r3_probs`, `tfim6_simulation_scalings`, `sec4_eq228_missing_factor_two_counterexample` |
| App. C.1: `(L = 2, N = 2, r = 1)` explicit solution (`main.tex:627–660`) | `qshift_r1_closed_form`, `appendix_c1_round1`, `appendix_c1_round2`, `appendix_c1_multiround_error_isBigO` |
| App. C.2: `(L = 2, N = 2, r = 2)` explicit solution (`main.tex:662–685`) | `appendix_c2_probs`, `appendix_c2_eq678`, `appendix_c2_neg_weight_of_gt` |
| App. C.3: `(L = 2, N = 3, r = 2)` explicit solution (`main.tex:687–725`) | `appendix_c3_probs`, `appendix_c3_eq710_716` |
| App. C.4: `(L = 2, N = 3, r = 3)` explicit solution (`main.tex:727–777`) | `qshiftC4Formula`, `appendix_c4_eq_qshiftQuasiProb`, `appendix_c4_eq747_768` |

## Formalization Notes

During formalization of `arXiv:2604.26263`, six literal expressions in the compiled source text
required minor refinements to hold rigorously; each is paired below with a compiling
standard-Lean-axioms witness and the corresponding sharp formalized theorem, followed by two
notation/convention notes clarifying adjustments made in the Lean definitions.

1. **Second-order Trotter–Suzuki time-step factor (`main.tex:88`, `arXiv:2604.26263`)**:
   The display for $V_3(t)$ in Section 2.1 writes $\prod_i e^{-i h_i H_i t} \prod_i e^{-i h_i H_i t}$
   without the half-step factor $1/2$ in each exponent, which evolves for total time $2t$ rather
   than $t$.
   - *Witness*: `Papers.arxiv_2604_26263.trotterPaperLiteralV3_not_isBigO_sq` shows that
     `trotterPaperLiteralV3Op` incurs an $\Omega(t)$ error on $H = X$, $Q = Z$,
     $\lvert \psi\rangle = (\lvert 0\rangle + i\lvert 1\rangle)/\sqrt{2}$.
   - *Repaired result*: `Papers.arxiv_2604_26263.trotterSecond_heisenbergConj_error_isBigO` proves
     the sharp $O(\lvert t\rvert^3)$ error bound for the symmetric second-order formula
     `trotterSecondOp` using half-step exponents $t/2$.

2. **qDRIFT variance scaling in $N$ (`main.tex:133, 294, 472`, `arXiv:2604.26263`)**:
   Section 2.2, Table 1, and Appendix A.2 state $\mathrm{Var}(\langle Q\rangle_{\mathrm{qDRIFT}}) = O((t\lambda/N)^2)$.
   Because the $N$ draws in qDRIFT are independent, the leading $O(t^2)$ contribution is the
   variance of a sum of $N$ i.i.d. random variables scaled by $t\lambda/N$, which scales as
   $N \cdot (t\lambda/N)^2 = \lambda^2 t^2 / N$ rather than $1/N^2$.
   - *Witness*: `Papers.arxiv_2604_26263.qdrift_variance_leading_coeff_scales_inv_N` constructs
     $H = \frac{1}{2}X + \frac{1}{2}(-X)$ ($\lambda = 1$), $Q = Z$,
     $\lvert \psi\rangle = (\lvert 0\rangle + i\lvert 1\rangle)/\sqrt{2}$, where the exact leading
     $t^2$ coefficient equals $4/N$ for every $N \ge 1$.
   - *Repaired result*: `Papers.arxiv_2604_26263.qdriftVariance_asymptotic_expansion` proves the
     exact asymptotic expansion
     $\mathrm{Var}(\langle Q\rangle_{\mathrm{qDRIFT}}) = \frac{(t\lambda)^2}{N}\mathrm{Var}_p(\mathrm{Re}(i\langle [H_j, Q]\rangle)) + O(\lvert t\rvert^3)$.

3. **Closed-form off-diagonal $(N, r = 2)$ solution (`main.tex:179`, `arXiv:2604.26263`)**:
   Section 3 Eq. (179) writes the off-diagonal $(N, r = 2)$ weights with $+\frac{1}{2} m y_i \#_{V_j}$
   instead of $-m y_i \#_{V_j}$ (with cumulative operator count $m = 2 + \lvert\mathrm{hist}\rvert$
   in place of the round index $p$ written in `main.tex:178–179`; see the notation note below) and
   omits the ordered-pair history term `#{(a < b) : hist.reverse[a] = i, hist.reverse[b] = j}` for
   histories of length $\ge 2$.
   - *Witness*: `Papers.arxiv_2604_26263.qshift_r2_paper_eq179_counterexample` shows that for
     $L = 2$, $y = (1/2, 1/2)$, $\mathrm{hist} = [0]$ ($m = 3$), the unique solution gives
     $p_{1,0} = -3/8$ (matching Appendix C.3 `main.tex:724`), whereas literal Eq. (179) yields
     $15/8 \ne -3/8$.
   - *Repaired results*: `Papers.arxiv_2604_26263.qshift_r2_offdiag` and
     `Papers.arxiv_2604_26263.qshift_r2_diag` establish the exact general $(N, r = 2)$ closed form
     for arbitrary $L$ and arbitrary prior history `hist`, agreeing identically with Appendices C.2
     and C.3.

4. **Multi-round algorithmic error scaling in $N$ (`main.tex:205, 614`, `arXiv:2604.26263`)**:
   Section 3 and Appendix B.2 summarize the multi-round error as $O((\lambda t)^{1+r} / N^{1+r})$,
   whereas Table 1 (`main.tex:297`) uses $O((\lambda t)^{1+r} / N^r)$ to derive the gate complexity
   $N = O((\lambda t)^{1+1/r} / \varepsilon^{1/r})$. For even $r$ (such as $r = 2$) with $N = kr$,
   the leading degree-$(r+1)$ errors across the $k$ adaptive rounds add constructively, producing
   exact $\Theta((\lambda t)^{1+r} / N^r)$ scaling uniformly in $N$; for odd $r$, they alternate in
   sign, cancelling identically for even $k$ to yield $O(\lvert t\rvert^{r+2})$ and scaling as
   $(\lambda t)^{1+r} / N^{r+1}$ for odd $k$.
   - *Witness*: `Papers.arxiv_2604_26263.qshift_r2_uniform_N_cube_counterexample` exhibits a
     single-qubit Hamiltonian $H = \frac{3}{10}X + \frac{7}{10}Z$ ($\lambda = 1$) where the leading
     $t^3$ error coefficient of $(2k, 2)$-qSHIFT is strictly proportional to $1/(2k)^2$ with nonzero
     constant and therefore admits no $O(1/N^3)$ uniform bound in $N = 2k$.
   - *Repaired results*: `Papers.arxiv_2604_26263.qshiftMultiRoundEnsembleOp_leading_error_even`
     and `Papers.arxiv_2604_26263.qshiftMultiRoundEnsembleOp_leading_error_odd` prove the exact
     leading-order parity laws, reconciling Section 3 with Table 1 (`qshift_gate_complexity_sufficient`).

5. **Factor of $2$ in Section 4 Eq. (228) (`main.tex:228`, `arXiv:2604.26263`)**:
   Section 4 Eq. (228) displays $p_{12} = p_{21} = \frac{h_1}{\lambda}\frac{h_2}{\lambda}$ for
   $(N = 2, r = 2)$-qSHIFT, omitting the factor of $2$ present in Appendix C.2 (`main.tex:683`),
   $p_{12} = p_{21} = \frac{2 h_1 h_2}{\lambda^2}$.
   - *Witness*: `Papers.arxiv_2604_26263.sec4_eq228_missing_factor_two_counterexample` shows that
     at the paper's TFIM parameters $(h_1, h_2) = (1, 1/10)$, the literal Eq. (227–230) entries sum
     to $101/121 \ne 1$ and give $10/121 \ne 20/121$.
   - *Repaired results*: `Papers.arxiv_2604_26263.appendix_c2_probs` and
     `Papers.arxiv_2604_26263.tfim6_qshift_r2_probs` prove the exact Appendix C.2 formula and its
     values on the 6-qubit TFIM.

6. **$Z(p) = 1$ variance bound in terms of $\Vert H\Vert$ vs. $\lambda \max_i \Vert H_i\Vert$ (`main.tex:264, 299, 619`, `arXiv:2604.26263`)**:
   Section 5, Table 1, and Appendix B.2 write the $Z(p) = 1$ variance bound using $\Vert H\Vert^2 t^2$.
   Because individual sampled terms $H_i$ can cancel in the sum $H = \sum_i h_i H_i$ while still
   fluctuating across circuits, the tight operator-norm factor is $\lambda \max_i \Vert H_i\Vert$
   rather than $\Vert H\Vert$.
   - *Witness*: `Papers.arxiv_2604_26263.qshift_variance_zero_totalOp_pos_witness` constructs
     $H = \frac{1}{2}X + \frac{1}{2}(-X) = 0$ ($\Vert H\Vert = 0$, $\lambda = 1$) with uniform
     weights $p = (1/2, 1/2)$ ($Z(p) = 1$), where `qshiftQuasiProbVariance` is $4t^2 + O(\lvert t\rvert^3)$
     and therefore not $O(\Vert H\Vert^2 t^2) = O(0)$.
   - *Repaired results*: `Papers.arxiv_2604_26263.qshiftQuasiProbVariance_eq_one_le` and
     `Papers.arxiv_2604_26263.qshiftQuasiProbVariance_eq_one_isBigO` establish the sharp bound
     $\mathrm{Var}(\langle Q\rangle_{\mathrm{qSHIFT}}) \le (2 M \lambda \lvert t\rvert e^{2 M \lambda \lvert t\rvert} \Vert Q\Vert \Vert\psi\Vert^2)^2 = O(t^2)$
     where $M = \max_i \Vert H_i\Vert$.

*(Cumulative operator count $m = r + \lvert\mathrm{hist}\rvert$ vs. round index $p$, and omitted $H$ in Algorithm 1, `main.tex:156, 178–179, 333`)*:
In Section 3 (`main.tex:156`, Eq. (178–179) at `main.tex:178–179`) and Algorithm 1 (`main.tex:333`),
the manuscript writes the round index $p \in \{1, \dots, N/r\}$ instead of the cumulative operator
count $m = r + \lvert\mathrm{hist}\rvert$ (equal to $p r$ for uniform $r$-operator rounds, and
consistent with Appendix B.1 `main.tex:499` where the first round targets time $r t / N$ and
Appendix C.3 `main.tex:711–724` where $m = 2 + 1 = 3$). In addition, Algorithm 1 (`main.tex:333`)
omits the Hamiltonian factor $H$ inside the target evolution $e^{i (p t / N)} \mathcal{Q} e^{-i (p t / N)}$.
The Lean formalization repairs these directly in its definitions by using the cumulative operator
count `r + hist.length` (in `qshiftQuasiProb`, `qshiftRoundFPS`, `qshift_r2_row_col_sum`,
`qshift_r2_offdiag`, `qshift_r2_diag`, and `qshiftRoundEnsembleOp`) and the full Hamiltonian
`H.totalOp` in the target evolution (`qshiftRoundEnsembleOp_error_le`,
`qshiftGenRoundEnsembleOp_error_le`, and `qshiftMultiRoundEnsembleOp_error_le`).

*(Ordering convention note for Appendix C.3, `main.tex:693, 708`)*: The commutator expansion in
`main.tex:693` places $[H_a, [H_b, \mathcal{Q}]]$ with $H_a$ outside $H_b$ and both outside $H_i$,
which matches the outer-to-inner product $V_i V_b V_a$ (`outerSeqOp [a, b, i]`, i.e. $V_{ab} = V_b V_a$,
opposite to the inline notation $V_{ab} = V_a V_b$ at `main.tex:708`). Under this outer-to-inner
convention, `qshiftQuasiProb y 2 [i] ![a, b]` satisfies all seven equations `main.tex:710–716` and
reproduces all four closed-form formulas `main.tex:721–724` identically (`appendix_c3_probs`,
`appendix_c3_eq710_716`).
