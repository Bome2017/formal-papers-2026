# Affine-coupled Distributed Optimization via Distributed Proximal Jacobian ADMM with Quantized Communication (`arXiv:2604.14861`)

**Authors**: Xu Du, Boyu Han, Ivano Notarnicola, Karl H. Johansson, and Apostolos I. Rikos
**Source**: [arXiv:2604.14861v1](https://arxiv.org/abs/2604.14861)
**Entry point**: `Papers.arxiv_2604_14861` (`Papers/arxiv_2604_14861.lean`)
**Dependencies**: `Mathlib`, `TauCeti`

## Formalization Notes

**Title:** *Affine-coupled Distributed Optimization via Distributed Proximal Jacobian ADMM with Quantized Communication*
**Authors:** Xu Du, Boyu Han, Ivano Notarnicola, Karl H. Johansson, and Apostolos I. Rikos
**Source:** [arXiv:2604.14861v1](https://arxiv.org/abs/2604.14861)

The notes below record the statement discrepancies, verified Lean counterexamples, typographical
notes, and formalization conventions identified while formalizing `arXiv:2604.14861v1`.

---

### 1. Coordination Input $\phi_i^{[k+1]} = N(A_i x_i^{[k+1]} - b)$ in Algorithm 1, Algorithm 2, and Lemma 1

- **Location**: `arXiv:2604.14861v1`, Section 4.1 (Algorithm 1, Eq. (10); Algorithm 2) and Section 4.2 (Lemma 1, Eq. (14)):
  > "$\phi_i^{[k+1]} = N(A_i x_i^{[k+1]} - b)$"
- **Note**: Running the distributed quantized average consensus protocol
  (Algorithm 2) on $\phi_i^{[k+1]}$ computes a quantized approximation to the
  arithmetic mean $\frac{1}{N}\sum_{i=1}^N \phi_i^{[k+1]}$. When $\phi_i^{[k+1]} = N(A_i x_i^{[k+1]} - b)$,
  this mean equals $\sum_{i=1}^N A_i x_i^{[k+1]} - N b$ rather than the global constraint residual
  $d^{[k+1]} = \sum_{i=1}^N A_i x_i^{[k+1]} - b$ (Eq. (8)). Whenever
  $b \neq 0$ and $N \ge 2$, the error $\lVert \hat d_i^{[k+1]} - d^{[k+1]}\rVert$ includes an
  offset of order $(N - 1)\lVert b\rVert$ that does not vanish with the quantization level $\Delta$,
  violating the error bound in Lemma 1 (Eq. (14)): $\lVert \hat d_i^{[k+1]} - d^{[k+1]}\rVert \le 2\sqrt{m}\Delta$.
  Concretely, for $N = 2$, $m = 1$, $f_i(x_i) = \frac{1}{2}x_i^2$, $A_i = 1$, $b = 10$,
  $\rho = \gamma = \Delta = 1$, $P_i = 2$, and $x^{[k]} = \hat d^{[k]} = \hat\lambda^{[k]} = 0$,
  one obtains $x^{[k+1]} = 0$, $\phi_i^{[k+1]} = -20$, $\hat d_i^{[k+1]} = -20$, and
  $\lVert \hat d_i^{[k+1]} - d^{[k+1]}\rVert = \lvert -20 - (-10)\rvert = 10 > 2\sqrt{1}\cdot 1 = 2$.
- **Lean counterexample** (`Papers/arxiv_2604_14861/Errata.lean`):
  `Papers.arxiv_2604_14861.erratum_phi_b_factor_counterexample` (using the paper's input
  `Papers.arxiv_2604_14861.paperQdpjInput` and step predicate
  `Papers.arxiv_2604_14861.IsPaperQDPJStep`).
- **Amended definition and lemma** (`Papers/arxiv_2604_14861/Algorithm.lean`, `Papers/arxiv_2604_14861/QuantizedConsensus.lean`):
  Setting $\phi_i^{[k+1]} = N A_i x_i^{[k+1]} - b$ (`Papers.arxiv_2604_14861.qdpjInput`) gives exact average
  $\frac{1}{N}\sum_{i=1}^N \phi_i^{[k+1]} = d^{[k+1]}$
  (`Papers.arxiv_2604_14861.avg_qdpjInput_eq_constraintResidual`), restoring the error bound
  $\lVert \hat d_i^{[k+1]} - d^{[k+1]}\rVert \le 2\sqrt{m}\Delta$
  (`Papers.arxiv_2604_14861.dfqac_output_error_bound` and
  `Papers.arxiv_2604_14861.IsQDPJStep.dHat'_norm_sub_le`).

---

### 2. Unsynchronized Dual Initialization $\hat\lambda_i^{[1]}$ (and Initial Residual $\hat d_i^{[1]}$)

- **Location**: `arXiv:2604.14861v1`, Section 4.1 (Algorithm 1, Initialization), Section 4.2 (Theorem 1, Eq. (17)), and Appendix A (Proof of Theorem 1):
  > "**Initialization.** Randomly chosen dual variable $\hat\lambda_i \in \mathbb{R}^n$, and global
  > variable estimation $\hat d_i \in \mathbb{R}^m$, for each node $i \in \mathcal{V}$."
- **Note**: The proof of Theorem 1 in Appendix A treats $\hat\lambda_i^{[k]}$ and
  $\hat d_i^{[k]}$ as node-independent quantities $\hat\lambda^{[k]}, \hat d^{[k]}$ in the
  primal-dual decoupling step and indexes $\hat\lambda_i^{[1]}$ by a free node index $i$ in
  Eq. (17). While DFQAC synchronizes $\hat d_i^{[k+1]}$ across nodes from $k \ge 1$
  onward, allowing arbitrary independent initial values $\hat\lambda_i^{[1]}$ (or $\hat d_i^{[1]}$)
  permits unsynchronized offsets that never vanish under the purely local dual update
  $\hat\lambda_i^{[k+1]} = \hat\lambda_i^{[k]} + \gamma\rho \hat d_i^{[k+1]}$ (Eq. (11)). Concretely, for
  $N = 2$, $m = 1$, $f_i(x_i) = \frac{1}{2}x_i^2$, $A_i = 1$, $b = 0$, $\rho = \gamma = \Delta = 1$,
  $P_i = 2$, $(x^*, \lambda^*) = ((0, 0), 0)$, $\hat d_i^{[1]} = 0$,
  $x_0^{[1]} = -200, x_1^{[1]} = 200$, and $\hat\lambda_0^{[1]} = 200, \hat\lambda_1^{[1]} = -200$,
  every iteration stays stationary at $x^{[k]} = (-200, 200)$, $\hat d^{[k]} = (0, 0)$, and
  $\hat\lambda^{[k]} = (200, -200)$, yielding $\mathcal{L}(x^{[k]}, \lambda^*) - \mathcal{L}(x^*, \lambda^*) = 40000$
  whereas $C / K + \mathcal{O}(\Delta) = 140000 / K + 2000 < 40000$ for every $K \ge 4$.
  Likewise, Appendix A evaluates $\hat d_i^{[1]}$ against $d^{[1]}$ using Lemma 1 (Eq. (14)) and node
  agreement at the first step.
- **Lean counterexample** (`Papers/arxiv_2604_14861/Errata.lean`):
  `Papers.arxiv_2604_14861.erratum_unsync_dual_init_counterexample`.
- **Amended theorem** (`Papers/arxiv_2604_14861/Convergence.lean`):
  `Papers.arxiv_2604_14861.qdpj_admm_ergodic_convergence` and
  `Papers.arxiv_2604_14861.qdpj_admm_iterate_diff_average_bound`
  explicitly assume initial synchronization (`∀ i j, dHatSeq 0 i = dHatSeq 0 j`,
  `∀ i j, lamHatSeq 0 i = lamHatSeq 0 j`) and the initial residual bound
  `∀ i, ‖dHatSeq 0 i - P.constraintResidual (xSeq 0)‖ ≤ 2 * Real.sqrt m * Δ`, and evaluate the
  Lyapunov constant `Papers.arxiv_2604_14861.qdpjLyapunovConst` at a reference node `i0`.

---

### 3. Missing Uniform Boundedness Hypotheses in Theorem 1

- **Location**: `arXiv:2604.14861v1`, Section 4.2 (Theorem 1) and Appendix A (Proof of Theorem 1, boundedness paragraph preceding the definition of $\mathcal{O}(\Delta)$):
  > "Since the initial values $\lambda_i^{[1]}$, $x_i^{[1]}$, and the optimal solutions $x_i^*$
  > for all $i \in \mathcal{V}$ are bounded, and the quantization level $\Delta$ is fixed and
  > finite, both $\lVert \hat d_i^{[k]}\rVert$ and $\lVert \hat\lambda_i^{[k]} - \lambda^*\rVert$
  > remain bounded. Hence, there exist constants $M_x > 0$ and $M_\lambda > 0$ such that
  > $\lVert \hat d_i^{[k]}\rVert \le M_x$, $\lVert \hat\lambda_i^{[k]} - \lambda^*\rVert \le M_\lambda$."
- **Note**: Under Assumptions 1–2 and the proximal condition in Eq. (15)
  alone, boundedness of $\lVert \hat\lambda_i^{[k]} - \lambda^*\rVert$ and $\lVert \hat d_i^{[k]}\rVert$
  is neither implied by the centralized monotonicity lemma cited from Deng et al. (due to
  persistent non-zero quantization error terms in the Lyapunov inequality) nor true in general.
  Concretely, for $N = 2$, $m = 2$, $A_0 = A_1 = (1, 2)^\top$, $b = (1/4, 1/2)^\top$,
  $f_0(x_0) = \frac{1}{2}(x_0 - 3/8)^2$, $f_1(x_1) = \frac{1}{2}(x_1 + 1/8)^2$,
  $\rho = \gamma = \Delta = 1$, and $P_i = 10$, starting from a synchronized state
  $x^{[1]} = (1/2, 0)$, $\hat d_i^{[1]} = 0$, $\hat\lambda_i^{[1]} = 0$, an invariant region
  argument shows that at every iteration $2\hat d_{i,0}^{[k+1]} - \hat d_{i,1}^{[k+1]} \le -1$, so
  $2\hat\lambda_{i,0}^{[k]} - \hat\lambda_{i,1}^{[k]} \le -k$ and
  $\lVert \hat\lambda_i^{[k]} - \lambda^*\rVert \to \infty$ as $k \to \infty$.
- **Lean counterexample** (`Papers/arxiv_2604_14861/Errata.lean`):
  `Papers.arxiv_2604_14861.erratum_unbounded_dual_counterexample`.
- **Amended theorem** (`Papers/arxiv_2604_14861/Convergence.lean`):
  `Papers.arxiv_2604_14861.qdpj_admm_ergodic_convergence`,
  `Papers.arxiv_2604_14861.qdpj_admm_iterate_diff_average_bound`, and
  `Papers.arxiv_2604_14861.qdpj_admm_iterate_diff_limsup_le` take the explicit uniform bounds
  `(hbd_lam : ∀ k i, ‖lamHatSeq k i - lamStar‖ ≤ M_lam)` and
  `(hbd_d : ∀ k i, ‖dHatSeq k i‖ ≤ M_x)` and define the explicit error constant
  `Papers.arxiv_2604_14861.qdpjQuantizationError m rho gamma Δ M_lam M_x` matching the
  $\mathcal{O}(\Delta)$ definition in Appendix A.

---

### 4. Summation Range Shift ($x^{[k]}$ vs. $x^{[k+1]}$) and Limit Notation in Theorem 1 and Corollary 1

- **Location**: `arXiv:2604.14861v1`, Section 4.2, Theorem 1 (Eq. (16)) and Corollary 1 (Eq. (18)):
  > "$\mathcal{L}\!\left(\frac{\sum_{k=1}^K x^{[k]}}{K}, \lambda^*\right) - \mathcal{L}(x^*, \lambda^*)
  > \le \frac{1}{K}\sum_{k=1}^K \bigl(\mathcal{L}(x^{[k]}, \lambda^*) - \mathcal{L}(x^*, \lambda^*)\bigr)
  > \le \frac{C}{K} + \mathcal{O}(\Delta)$"
  >
  > "$\lim_{K \to \infty} \frac{1}{K}\sum_{k=1}^K \frac{1}{2}\sum_{i=1}^N
  > \lVert x_i^{[k]} - x_i^{[k+1]}\rVert^2_{\rho A_i^\top A_i + P_i - \frac{\rho}{\epsilon_i}A_i^\top A_i}
  > \le \frac{C}{K} + \mathcal{O}(\Delta)$"
- **Note**:
  1. In Appendix A (the one-step Lyapunov descent inequality), the $k$-th step bounds
     $\mathcal{L}(x^{[k+1]}, \lambda^*) - \mathcal{L}(x^*, \lambda^*)$, not
     $\mathcal{L}(x^{[k]}, \lambda^*) - \mathcal{L}(x^*, \lambda^*)$. Summing over $k = 1, \dots, K$
     therefore bounds the average of $x^{[k+1]}$ ($k = 1, \dots, K$, i.e., `xSeq (k + 1)` in
     $0$-based indexing), whereas the initial point $x^{[1]}$ (`xSeq 0`) is unconstrained by the
     first proximal step and can violate Eq. (16) at $K = 1$. Concretely, for $N = 2$,
     $m = 1$, $f_i(x_i) = 100 x_i^2$, $A_i = 1$, $b = 0$, $\rho = \gamma = \Delta = 1$, $P_i = 2$,
     $(x^*, \lambda^*) = ((0, 0), 0)$, $x_i^{[1]} = 1$, $\hat d_i^{[1]} = 2$,
     $\hat\lambda_i^{[1]} = 0$, a synchronized execution gives $M_\lambda = 0$, $M_x = 2$,
     $C = 3$, $\mathcal{O}(\Delta) = 8$, and at $K = 1$:
     $C / 1 + \mathcal{O}(\Delta) = 11 < 200 = \mathcal{L}(x^{[1]}, \lambda^*) - \mathcal{L}(x^*, \lambda^*)$.
  2. In Corollary 1 (Eq. (18)), the left-hand side takes $\lim_{K \to \infty}$ while
     the right-hand side retains the finite-horizon term $C / K$ (and the limit itself is only
     bounded as a $\limsup$).
- **Lean counterexample** (`Papers/arxiv_2604_14861/Errata.lean`):
  `Papers.arxiv_2604_14861.erratum_index_shift_counterexample`.
- **Amended theorems** (`Papers/arxiv_2604_14861/Convergence.lean`):
  - `Papers.arxiv_2604_14861.qdpj_admm_ergodic_convergence` averages over `xSeq (k + 1)` for `k ∈ Finset.range K`.
  - `Papers.arxiv_2604_14861.qdpj_admm_iterate_diff_average_bound` gives the finite-$K$ Cesàro average bound
    `≤ C / K + qdpjQuantizationError m rho gamma Δ M_lam M_x` for `0 < K`, and
    `Papers.arxiv_2604_14861.qdpj_admm_iterate_diff_limsup_le` gives the asymptotic bound
    `Filter.limsup ... Filter.atTop ≤ qdpjQuantizationError m rho gamma Δ M_lam M_x`.

---

### 5. Minor Typographical and Notation Notes

The following intermediate typographical slips in `arXiv:2604.14861v1` do not affect the
amended statements above and are handled directly in the formalization:

1. **Lemma 1 (Eq. (14))** (`QuantizedConsensus.lean`): the decomposition of
   $\hat d_i^{[k+1]}$ prints the residual term as $\kappa_j$ alongside the sum over $j$ while
   stating the bound $\lVert \kappa_i\rVert_\infty \le \Delta$. The formalization uses node $i$'s
   residual $\kappa_i$ satisfying $\forall i\, r,\, \lvert \kappa_i(r)\rvert \le \Delta$
   (`Papers.arxiv_2604_14861.dfqac_output_error_bound`).
2. **Dimension notation in Assumption 2 and Algorithm 1** (`Problem.lean`, `Algorithm.lean`):
   Assumption 2 writes $f_i : \mathbb{R}^n \to \mathbb{R}$ instead of
   $\mathbb{R}^{n_i} \to \mathbb{R}$, and Algorithm 1 initializes $\hat\lambda_i \in \mathbb{R}^n$
   instead of $\mathbb{R}^m$. The formalization uses `EuclideanSpace ℝ (Fin (n i))` and
   `EuclideanSpace ℝ (Fin m)` matching Eqs. (2)–(4) in Section 3.
3. **Appendix A (Proof of Theorem 1)** (`Convergence.lean`): the first-order optimality inequality
   omits the factor $\rho$ in front of $\hat d_i^{[k]}$ (which is restored in the subsequent
   Lagrangian-gap display), and the substituted Lyapunov inequality omits the $1/2$ factors on
   the primal quadratic forms and $1/(2\gamma\rho)$ dual norm-squared terms (which are restored in
   the final one-step descent inequality).
4. **Proximal condition (Theorem 1, Eq. (15))** (`Algorithm.lean`): the source writes
   $P_i \succ \rho \left(\frac{N}{2-\gamma} - 1\right)\lVert A_i\rVert^2$ suppressing the
   identity matrix $I_{n_i}$; the formalization writes
   `P_i - (rho * (N / (2 - gamma) - 1) * ‖matApplyCLM A_i‖ ^ 2) • 1` as positive definite
   (`Matrix.PosDef`) in `Papers.arxiv_2604_14861.IsProximalCondition`.

## Source & Attribution

- **Title**: *Affine-coupled Distributed Optimization via Distributed Proximal Jacobian ADMM with Quantized Communication*
- **Author(s)**: Xu Du, Boyu Han, Ivano Notarnicola, Karl H. Johansson, Apostolos I. Rikos
- **Source**: [https://arxiv.org/abs/2604.14861](https://arxiv.org/abs/2604.14861) (latest arXiv record: [`arXiv:2604.14861v1`](https://arxiv.org/abs/2604.14861v1), 2026-04-16)
- **Copyright**: Copyright © 2026 Xu Du, Boyu Han, Ivano Notarnicola, Karl H. Johansson, Apostolos I. Rikos (retained by the original author(s) / copyright holder(s) under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its disclaimer of warranties and limitation of liability (Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2604_14861.lean` and `Papers/arxiv_2604_14861/**/*.lean`) and accompanying `README.md` are a modified, adapted work generated autonomously by AI from the source preprint: informal definitions, lemmas, and theorems were translated into Lean 4 declarations with machine-checked proofs (and any formalization discrepancies recorded in `## Formalization Notes`). Nothing in this formalization implies endorsement by, or affiliation with, the original authors or copyright holders.

## Overview

Lean 4 formalization (under standard Lean axioms, without `sorry`) of Xu Du, Boyu Han,
Ivano Notarnicola, Karl H. Johansson, and Apostolos I. Rikos, *Affine-coupled Distributed
Optimization via Distributed Proximal Jacobian ADMM with Quantized Communication*
([arXiv:2604.14861v1](https://arxiv.org/abs/2604.14861)), covering the affine-coupled distributed
resource allocation problem, the asymmetric mid-rise quantizer, the Distributed Finite-time
Quantized Average Consensus (DFQAC) protocol, Quantized Distributed Proximal Jacobian ADMM
(QDPJ-ADMM), and its ergodic Lagrangian and step-difference convergence guarantees over strongly
connected directed graphs.

### Scope and Amended Statements

This formalization covers all mathematical definitions, algorithms, lemmas, theorems, corollaries,
and Appendix A–B proofs in Sections 2–4 of `arXiv:2604.14861v1` across 5 leaf modules (plus the
root module). Section 5 (numerical simulation benchmarks comparing against centralized PJ-ADMM)
and Section 6 (concluding discussion) are outside the scope of formal proofs.

Four statement discrepancies in `arXiv:2604.14861v1`—concerning (1) the scaling of $b$ in the DFQAC
coordination input $\phi_i^{[k+1]}$, (2) initial synchronization of $\hat\lambda_i^{[1]}$ and
$\hat d_i^{[1]}$ (plus the initial residual bound on $\hat d_i^{[1]}$), (3) missing uniform iterate
boundedness hypotheses in Theorem 1, and (4) the $1$-based summation shift and mixed limit notation
in Theorem 1 and Corollary 1—are amended in the main convergence theorems and accompanied by
verified Lean counterexamples on genuine carriers satisfying all standing assumptions in
`Papers.arxiv_2604_14861.Errata`. See `## Formalization Notes` for full details.

The objects build directly on `Mathlib`'s `EuclideanSpace ℝ (Fin d)`, `Matrix.PosDef` /
`Matrix.PosSemidef`, `ContinuousLinearMap`, `ConvexOn`, and `Filter.limsup`, together with
`TauCeti`'s `Digraph` and `TauCeti.ArrowWalk`.

To build this formalization:

```bash
lake build
```

## Module Structure & Source Correspondence

| Paper Section / Topic | Module | Key Declarations & Results |
|:--- |:--- |:--- |
| Section 3 (Eqs. (2)–(6)), Section 4 (Assumptions 1–2, Eq. (7)), Section 4.1 (Eq. (8)) | `Papers.arxiv_2604_14861.Problem` | `Papers.arxiv_2604_14861.matApply`, `Papers.arxiv_2604_14861.AffineCoupledProblem`, `Papers.arxiv_2604_14861.IsSaddlePoint`, `Papers.arxiv_2604_14861.IsStronglyConnectedNetwork`, `Papers.arxiv_2604_14861.IsConvexProblem`, `Papers.arxiv_2604_14861.quadNormSq`, `Papers.arxiv_2604_14861.IsCentralizedPJStep`, `Papers.arxiv_2604_14861.isMin_convex_add_quad_variational`, `Papers.arxiv_2604_14861.twoNodeQuadraticProblem`, `Papers.arxiv_2604_14861.twoNodeCompleteDigraph` |
| Section 2 (Eq. (1)), Section 4.1 (Algorithm 2, Eqs. (12)–(13)), Section 4.2 (Lemma 1, Eq. (14)) | `Papers.arxiv_2604_14861.QuantizedConsensus` | `Papers.arxiv_2604_14861.asymmetricQuantizer`, `Papers.arxiv_2604_14861.abs_asymmetricQuantizer_mul_sub_le`, `Papers.arxiv_2604_14861.DFQACState`, `Papers.arxiv_2604_14861.dfqacInit`, `Papers.arxiv_2604_14861.whileLoopSplit`, `Papers.arxiv_2604_14861.IsDFQACStep`, `Papers.arxiv_2604_14861.IsDFQACTerminated`, `Papers.arxiv_2604_14861.IsDFQACRun`, `Papers.arxiv_2604_14861.dfqacOutput`, `Papers.arxiv_2604_14861.dfqac_output_error_bound`, `Papers.arxiv_2604_14861.dfqac_witness_fin2` |
| Section 4.1 (Algorithm 1, Eqs. (9)–(11)), Section 4.2 (Theorem 1, Eq. (15)), Appendix A (auxiliary functional $\Theta$) | `Papers.arxiv_2604_14861.Algorithm` | `Papers.arxiv_2604_14861.matApplyCLM`, `Papers.arxiv_2604_14861.IsProximalCondition`, `Papers.arxiv_2604_14861.IsProximalCondition.primal_residual_mat_posDef`, `Papers.arxiv_2604_14861.IsProximalCondition.primal_metric_mat_posDef`, `Papers.arxiv_2604_14861.qdpjInput`, `Papers.arxiv_2604_14861.paperQdpjInput`, `Papers.arxiv_2604_14861.avg_qdpjInput_eq_constraintResidual`, `Papers.arxiv_2604_14861.IsQDPJLocalUpdate`, `Papers.arxiv_2604_14861.IsQDPJStep`, `Papers.arxiv_2604_14861.IsQDPJTrace`, `Papers.arxiv_2604_14861.IsQDPJTrace.dHat_eq_and_lamHat_eq`, `Papers.arxiv_2604_14861.IsQDPJTrace.dHat_succ_norm_sub_le` |
| Section 4.2 (Theorem 1, Eqs. (16)–(17); Corollary 1, Eq. (18)), Appendices A–B (Proofs of Theorem 1 and Corollary 1) | `Papers.arxiv_2604_14861.Convergence` | `Papers.arxiv_2604_14861.qdpjQuantizationError`, `Papers.arxiv_2604_14861.qdpjLyapunovConst`, `Papers.arxiv_2604_14861.qdpjTheta`, `Papers.arxiv_2604_14861.qdpjTheta_ge_primal_diff`, `Papers.arxiv_2604_14861.qdpjTheta_nonneg`, `Papers.arxiv_2604_14861.qdpj_admm_ergodic_convergence`, `Papers.arxiv_2604_14861.qdpj_admm_iterate_diff_average_bound`, `Papers.arxiv_2604_14861.qdpj_admm_iterate_diff_limsup_le`, `Papers.arxiv_2604_14861.qdpj_convergence_witness_fin2` |
| Formalization notes counterexamples (Section 4.1, Section 4.2, Appendix A) | `Papers.arxiv_2604_14861.Errata` | `Papers.arxiv_2604_14861.erratum_phi_b_factor_counterexample`, `Papers.arxiv_2604_14861.erratum_unsync_dual_init_counterexample`, `Papers.arxiv_2604_14861.erratum_unbounded_dual_counterexample`, `Papers.arxiv_2604_14861.erratum_index_shift_counterexample` |
