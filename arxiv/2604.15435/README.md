# Quantum Search without Global Diffusion (`arXiv:2604.15435`)

Lean 4 formalization of John Burke and Ciaran McGoldrick, *Quantum Search without Global Diffusion* (`arXiv:2604.15435`). Every mathematical theorem in the package is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

> **Scope note:** In the staged source file `main.tex`, the bodies of Section 2 (*Preliminaries*, `main.tex:99`) and Section 3 (*Quantum Search without Global Diffusion*, `main.tex:102-103`) are empty. Every mathematical claim stated across the compiled Abstract, Introduction, Evaluation, Discussion, and Conclusion is formalized faithfully below and cross-checked against the Section 4 simulation benchmarks; see [Formalization Notes](#formalization-notes) for details.

## Source & Attribution

- **Title**: *Quantum Search without Global Diffusion*
- **Author(s)**: John Burke, Ciaran McGoldrick
- **Copyright**: Copyright © 2026 John Burke, Ciaran McGoldrick (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.15435 (`arXiv:2604.15435`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

Standard quantum amplitude amplification alternates a global phase oracle $S_x = I - 2\ket{x}\bra{x}$ with a global diffusion operator $S_\psi = 2\ket{\psi}\bra{\psi} - I$. When both the target state $\ket{x} = \bigotimes_{i=1}^m \ket{x_i}$ and the prepared initial state $\ket{\psi} = \bigotimes_{i=1}^m \ket{\psi_i}$ (with local overlap angles $\sin \theta_i = |\langle x_i | \psi_i \rangle| \in (0, 1/\sqrt{2})$) decompose as tensor products across $m$ registers, this package formalizes the recursive local-diffusion protocol in which the global oracle is the sole multi-register operator and all non-oracle operators are local reflections $S_{\psi_i}$ acting strictly on individual registers:

1. **Exact $2^m$-dimensional invariant reduction** (`Defs.lean`): The local target/prepared planes span a $2^m$-dimensional subspace `invariantSubspace` embedded isometrically via `reducedEmbed` into $\mathbb{C}^{\{0,1\}^m}$, intertwining $S_x$, $S_{\psi_j}$, the recursive reflections $W_k$, and the stage iterates $G_k = S_{\psi_k} W_k$.
2. **Eigenspace dimension and principal-angle collapse** (`BlockAlgebra.lean`, `SpectralCollapse.lean`): Despite the reflected eigenspaces $\mathcal{E}_W$ and $\mathcal{E}_S$ having exponential dimension $2^{m-1}$, the cosine operator $C_k = \frac{1}{2}(W_k S_{\psi_k} + S_{\psi_k} W_k)$ satisfies $C_k^2 = \cos^2(2\gamma_k)\,I$, forcing all $2^{m-1}$ principal angles (`Submodule.principalAngles` from `TauCeti`) to collapse to just two distinct values, $\pi/2 - \gamma_k$ and $\gamma_k$, each with multiplicity $2^{m-2}$.
3. **Closed-form stage dynamics and sequential protocol** (`Dynamics.lean`): Applying $G_{m-1}^t$ yields the exact outermost-register target probability
   $$P_k(t) = \frac{1}{2}\left(1 - \frac{\cos(2\theta_k)}{\cos(2\gamma_k)}\cos\bigl(2(2t+1)\gamma_k\bigr)\right),$$
   which is at least $\cos^2\theta_k$ at $t^* = \lfloor \pi / (4\gamma_k) \rfloor$, equals $1/2$ identically when $\theta_k = \pi/4$ (explaining why local registers require at least 2 qubits), and reduces faithfully to the remaining $m-1$ registers after measuring the outermost register in $\ket{x_{m-1}}$.
4. **Oracle query complexity, unstructured search, and benchmarks** (`Complexity.lean`): With unit intermediate amplification ($t_i = 1$), the total oracle calls across all $m$ sequential stages satisfy
   $$Q_{\mathrm{tot}} \le \frac{\pi/2}{\left(\prod_{i=1}^m \sin\theta_i\right)\left(\prod_{i=1}^m \cos\theta_i\right)},$$
   recovering the $O(1/\prod_{i=1}^m \cos\theta_i)$ overhead relative to standard amplitude amplification. Specialized to unstructured single-target search on $N = 2^{\sum n_i}$ states (bridging directly to `Cslib.Quantum.grover` when $m = 1$), requiring $n_i \ge \log_2(\log_2 N)$ yields $O(\sqrt{N})$ oracle calls with failure rate tending to $0$ and multiplicative overhead over $(\pi/4)\sqrt{N}$ converging to $1$. Concrete non-vacuity (`[2, 2]`), sharpness (`[1, 1]`), and 18-qubit Section 4 benchmark theorems (`[6, 6, 6]` and `[9, 9]`) are formally proved.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2604_15435` and are re-exported by `Papers/arxiv_2604_15435.lean`.

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2604_15435/Defs.lean` | `RegSpace`, `tensorState`, `tensorUnitary`, `phaseOracle`, `localDiffuser`, `recursiveReflection`, `stageIterate`, `regTargetProb`, `recursiveAngle`, `stageProbFormula`, `oracleCalls`, `totalOracleCalls`, `RegisterSetup`, `reducedEmbed`, `reducedEmbedEquiv`, and intertwining theorems |
| `Papers/arxiv_2604_15435/BlockAlgebra.lean` | Abstract involution/projection algebra (`projection_mix_sq_sub`, `projection_mix_anticomm`, `chebyshev_even_pow`, `euler_pow_of_comm_involution`), bipartite `Fin.snoc` block decomposition (`blockLastOp`, `reducedRecursiveReflection_blockLast`), and `recursiveAngle_bounds` / `sin_two_recursiveAngle_ones` |
| `Papers/arxiv_2604_15435/SpectralCollapse.lean` | `reduced_cosineOp_sq`, `reduced_projGram_quadratic`, `finrank_reducedEigenspaceS`, `finrank_reducedEigenspaceW`, `reduced_principalAngles_collapse`, and full-space `principalAngles_collapse` |
| `Papers/arxiv_2604_15435/Dynamics.lean` | `optimalStageIters`, `stageProbFormula_pi_div_four`, `stageProbFormula_ceiling_strictMono`, `stageProbFormula_optimal_ge_cos_sq`, `reduced_stage_success_prob_one`, `reduced_stage_success_prob_succ`, `stage_success_prob_eq`, `stage_success_prob_optimal_ge_cos_sq`, `stageIterate_pow_snocRegState_target`, `prefixSuccessProb`, `overallSuccessProb` |
| `Papers/arxiv_2604_15435/Complexity.lean` | `overallSuccessProb_optimal_ge_prod_cos_sq`, `stage_oracleCalls_ones_le`, `totalOracleCalls_ones_le_of_ratio`, `totalOracleCalls_ones_le`, `uniformRegState`, `unstructured_search_bounds`, `single_register_stage_eq_grover`, `unstructured_search_log_log_bounds`, `unstructured_search_log_log_asymptotic`, `witness_two_by_two_nonvacuous`, `witness_one_by_one_sharpness`, `benchmark_six_six_six`, `benchmark_nine_nine` |

### Upstream Library Reuse

- **`TauCeti`**: `Submodule.principalAngles`, `Submodule.principalSines`, `Submodule.sinThetaMap`, `Submodule.trace_starProjection`, `LinearMap.ncard_ofPred_singularValues_eq`, `LinearMap.singularValues_eq_of_norm_apply_eq`, `LinearMap.singularValues_adjoint`, `Finsupp.eq_of_antitone_of_ncard_eq`.
- **`CslibFrontier` (`Cslib.Quantum`)**: `Cslib.Quantum.ket`, `Cslib.Quantum.measureProb`, `Cslib.Quantum.grover`, `Cslib.Quantum.groverAngle`, `Cslib.Quantum.regProb_run_grover`.
- **`Mathlib`**: `EuclideanSpace`, `Submodule.reflection`, `Submodule.starProjection`, `LinearIsometryEquiv`, `LinearMap.IsSymmetric` spectral decomposition, real trigonometric/logarithmic bounds, and `Filter.Tendsto`.

## Source-to-Lean Correspondence

| Compiled Source Claim (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2604_15435`) |
| :--- | :--- |
| Tensor-product state preparation & target decomposition; phase oracle $S_x$ and local diffusers $S_{\psi_i}$ (`main.tex:79,88,90,94,207,211`) | `RegSpace`, `tensorState`, `tensorUnitary`, `phaseOracle`, `localDiffuser`, `RegisterSetup`, `localDiffuser_comm` |
| Recursive reflections $W_k$, stage iterates $G_k$, and scalar angle recursion $\gamma_k$ (`main.tex:79,94,189,197,211`) | `recursiveReflection`, `stageIterate`, `recursiveAngle`, `recursiveAngle_bounds`, `sin_two_recursiveAngle_ones` |
| Exponential eigenspace dimension $2^{m-1}$ and collapse of principal angles between $\mathcal{E}_W$ and $\mathcal{E}_S$ to two values $\pi/2 - \gamma$, $\gamma$ (`main.tex:79,94,187,211`) | `reduced_cosineOp_sq`, `reduced_projGram_quadratic`, `finrank_reducedEigenspaceS`, `finrank_reducedEigenspaceW`, `principalAngles_collapse` |
| Exact closed-form stage success probability and optimal iteration count (`main.tex:79,94,123,189,205,211`) | `stageProbFormula`, `optimalStageIters`, `stage_success_prob_eq`, `stage_success_prob_optimal_ge_cos_sq`, `stageProbFormula_le_ceiling`, `stageProbFormula_ceiling_strictMono` |
| Mid-circuit measurement, inner reinitialisation, and prefix/overall product success probability (`main.tex:94,127,203,205`) | `phaseOracle_snocRegState_target`, `recursiveReflection_snocRegState_target`, `stageIterate_pow_snocRegState_target`, `prefixSuccessProb`, `overallSuccessProb`, `prefixSuccessProb_full`, `overallSuccessProb_optimal_ge_prod_cos_sq` |
| Oracle overhead $O(1/\prod_{i=1}^m \cos\theta_i)$ relative to standard amplitude amplification (`main.tex:94,189,211`) | `oracleCalls`, `oracleCalls_ones`, `totalOracleCalls`, `stage_oracleCalls_ones_le`, `totalOracleCalls_ones_le_of_ratio`, `totalOracleCalls_ones_le` |
| Unstructured single-target search and minimum 2-qubit locality (`main.tex:81,96,213,215`) | `uniformRegState`, `registerSetup_unstructured`, `unstructured_search_bounds`, `single_register_stage_eq_grover`, `stageProbFormula_pi_div_four`, `witness_two_by_two_nonvacuous`, `witness_one_by_one_sharpness` |
| Retention of $O(\sqrt{N})$ oracle complexity and vanishing overhead for $n_i \ge \log_2(\log_2 N)$ (`main.tex:81,96,213`) | `unstructured_search_log_log_bounds`, `tendsto_inv_logb_two`, `tendsto_unstructured_log_log_overhead_one`, `unstructured_search_log_log_asymptotic` |
| 18-qubit Section 4 analytical predictions: 3-stage `[6, 6, 6]` iterations `(102, 25, 6)`, prefix probabilities `98.4%` / `97.0%` / `96.7%`, and 2-stage `[9, 9]` iterations `(201, 17)`, `99.8%` (`main.tex:123,125,127`) | `benchmark_six_six_six`, `benchmark_nine_nine` |

## Formalization Notes

- **Empty Sections 2 and 3 in the staged TeX source:** In `main.tex` (`arXiv:2604.15435`), `\section{Preliminaries}` (`main.tex:99`) and `\section{Quantum Search without Global Diffusion}` (`main.tex:102-103`) contain no body text in the distributed LaTeX source, leaving ten cross-references (`\ref{sec:succ}`, `\ref{eq:stage-prob}`, `\ref{eq:stage_succ}`, `\ref{eq:overall-succ}`, `\ref{sec:overall-succ}`, `\ref{subsec:oracle}`, `\ref{eq:spaces}`, `\ref{eq:hermetian}`, `\ref{equation:gamma_recursion}`, `\ref{sec:proof}`) and three diagram PDFs (`diagrams/*.pdf`) unresolved in the TeX bundle. However, the compiled prose in the Abstract (`main.tex:79,81`), Introduction (`main.tex:88-96`), Evaluation (`main.tex:123-127,136,154`), Discussion (`main.tex:187-197,203-207`), and Conclusion (`main.tex:211-215`) uniquely determines the recursive reflection construction, the scalar angle recursion $\gamma_k$, the principal-angle collapse structure, the closed-form stage probability formula, and the oracle complexity bounds. Our Lean proofs of `benchmark_six_six_six` and `benchmark_nine_nine` independently recover the exact optimal iteration tuples `(102, 25, 6)` and `(201, 17)` and theoretical success probabilities (`98.4%`, `97.0%`, `96.7%`, `99.8%`) reported in Section 4.1.1 (`main.tex:123-127`).
- **Scope of Section 4 empirical hardware/transpilation metrics:** Sections 4.1.2 and 4.2.2 (`main.tex:130-138,159-177`) report Qiskit CX-transpiled circuit depths and break-even oracle-to-diffusion depth ratios under ancilla decomposition models S1–S3. These are empirical transpiler benchmarks rather than mathematical theorems and are outside the scope of the Lean formalization.
