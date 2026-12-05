# Optimality Conditions via Exact Penalty Functions (`arXiv:2602.17795v1`)

Lean 4 formalization of Vsevolod Ivanov Ivanov, *Optimality conditions via exact penalty functions* (`arXiv:2602.17795v1`, submitted 2026-02-19, `PENALTY_NEW.tex`).

## Reusable Library Support

Lower Hadamard conditional derivatives, Hadamard directional differentiability, calculus rules, and continuity in finite dimensions are formalized in `PaperLib.Optimization.VariationalAnalysis.HadamardDerivative` on top of Mathlib's `posTangentConeAt` and `VariationalAnalysis` tangent cone calculus.

## Module Structure

- [`Papers/arxiv_2602_17795.lean`](Papers/arxiv_2602_17795/): Root umbrella re-exporting the formalization.
- [`Papers/arxiv_2602_17795/Defs.lean`](Papers/arxiv_2602_17795/Defs.lean): Problem `(P)` setup on `EuclideanSpace ℝ (Fin l)`, neighborhoods $N_\delta(\bar x)$, equality penalty $h = \sum_j h_j^2$, inequality-set constraint $G$, feasible set $S$, exact penalty objective $F(x, \gamma)$, rate infimum $d(x)$, penalty constraint qualification, active set $I(x)$, isolated local minimizers, linearized cone $C(x)$, Abadie constraint qualification, and extended-real scalar products.
- [`Papers/arxiv_2602_17795/ExactPenalty.lean`](Papers/arxiv_2602_17795/ExactPenalty.lean): Exact penalization for local minimizers (Theorem 2.1) and isolated local minimizers (Theorem 4.2).
- [`Papers/arxiv_2602_17795/FritzJohn.lean`](Papers/arxiv_2602_17795/FritzJohn.lean): Fritz John necessary optimality conditions at local minimizers (Theorem 3.1, in both objective-derivative and penalty-objective forms), strict Fritz John sufficient conditions for isolated local minimizers (Theorem 4.1, in penalty-objective, objective-derivative, and uniform-multiplier forms), extended-real strict separation (Lemma 4.1), and strict Fritz John necessary conditions under the Abadie constraint qualification (Theorem 4.3, in both objective-derivative and penalty-objective forms).
- [`Papers/arxiv_2602_17795/Witnesses.lean`](Papers/arxiv_2602_17795/Witnesses.lean): Concrete intended-domain joint-satisfiability witnesses in $\mathbb{R}^2$ (`exists_exactPenalty_fritzJohn_witness_fin2`, `exists_strictFritzJohn_abadie_witness_fin2`, `exists_uniformStrictFritzJohn_witness_fin2`) and formal standard-Lean-axioms counterexample disproofs (`counterexample_theorem4_1_without_nonneg`, `counterexample_theorem4_3_at_zero_dir`, `counterexample_theorem4_3_without_penaltyCQ`) illustrating the necessity of the restored hypotheses documented in `## Formalization Notes`.

## Paper-to-Lean Correspondence

| Source Reference (`PENALTY_NEW.tex`) | Lean Declaration |
| :--- | :--- |
| Section 1, Cones & Hadamard derivatives (lines 128–168) | `posTangentConeAt` (Mathlib); `VariationalAnalysis.lowerHadamardDeriv`, `VariationalAnalysis.HasHadamardDerivWithinAt`, `VariationalAnalysis.hadamardDeriv`, `VariationalAnalysis.lowerHadamardDeriv_nonneg_of_isLocalMinOn` (`PaperLib`) |
| Section 2, Definitions (lines 198–247) | `Papers.arxiv_2602_17795.normBall`, `eqPenalty`, `ineqSet`, `localIneqSet`, `feasibleSet`, `IsLocalMinimizer`, `penaltyObj`, `penaltyRateInf`, `SatisfiesPenaltyCQ` |
| Section 2, Theorem 2.1 (`\label{th-penalty}`, lines 249–362) | `Papers.arxiv_2602_17795.exists_int_isLocalMinOn_penaltyObj`, `exists_int_isLocalMinOn_penaltyObj_of_isClosed_ineqSet` |
| Section 3, Definitions (lines 381–391) | `Papers.arxiv_2602_17795.activeSet`, `erealScalarMul` |
| Section 3, Theorem 3.1 (lines 393–476) | `Papers.arxiv_2602_17795.fritzJohn_necessary_of_isLocalMinimizer`, `fritzJohn_necessary_of_isLocalMinimizer_penalty` |
| Section 4, Definition (lines 485–490) | `Papers.arxiv_2602_17795.IsIsolatedLocalMinimizer` |
| Section 4, Theorem 4.1 (lines 492–552) | `Papers.arxiv_2602_17795.isIsolatedLocalMinimizer_of_strictFritzJohn_penalty`, `isIsolatedLocalMinimizer_of_strictFritzJohn`, `isIsolatedLocalMinimizer_of_uniformStrictFritzJohn_penalty`, `isIsolatedLocalMinimizer_of_uniformStrictFritzJohn` (see Formalization Notes #1, #2) |
| Section 4, Theorem 4.2 (`\label{th4.2}`, lines 554–593) | `Papers.arxiv_2602_17795.exists_int_isIsolatedLocalMinOn_penaltyObj`, `exists_int_isIsolatedLocalMinOn_penaltyObj_of_isClosed_ineqSet` |
| Section 4, Lemma 4.1 (`\label{lema1}`, lines 597–640) | `Papers.arxiv_2602_17795.ereal_strict_separation_iff` |
| Section 4, Cones & Abadie CQ (lines 643–651) | `Papers.arxiv_2602_17795.linearizedCone`, `SatisfiesAbadieCQ` |
| Section 4, Theorem 4.3 (lines 653–698) | `Papers.arxiv_2602_17795.strictFritzJohn_necessary_of_isIsolatedLocalMinimizer`, `strictFritzJohn_necessary_of_isIsolatedLocalMinimizer_penalty` (see Formalization Notes #2, #3) |

## Formalization Notes

Collegial notes on minor statement omissions and typographical details in the compiled LaTeX source `PENALTY_NEW.tex` (`arXiv:2602.17795v1`) addressed via sharp repairs and formal counterexamples:

1. **Multiplier nonnegativity in Theorem 4.1 (`PENALTY_NEW.tex`, lines 495 and 531; `arXiv:2602.17795v1`)**: The statement of Theorem 4.1 (lines 492–505) asks for $\lambda = (\lambda_0, \lambda_1, \dots, \lambda_p) \in \mathbf{R}^{1+p}$ satisfying
   $$\lambda_0 F^\downarrow_H(\bar x; u; X) + \sum_{i=1}^p \lambda_i (g_i)'_H(\bar x; u; X) > 0,$$
   without explicitly repeating $\lambda_i \ge 0$ ($i = 0, 1, \dots, p$), even though line 531 of the proof explicitly invokes $\lambda_i \ge 0$ ($i = 0, 1, \dots, m$). Without nonnegativity, the conclusion fails in $\mathbf{R}^1$ ($l = 1, m = 1, q = 0$) for $X = \mathbf{R}$, $f(x) = 0$, $g_1(x) = -|x|$, $\bar x = 0$, and the uniform multiplier $\lambda = (0, -1)$, which satisfies $0 \cdot F^\downarrow_H(0, \gamma; u; \mathbf{R}) + (-1)(-|u|) = |u| > 0$ for all $u \ne 0$ and $\gamma \in \mathbf{R}$ even though $\bar x = 0$ is not an isolated local minimizer (proved under standard Lean axioms in `Papers.arxiv_2602_17795.counterexample_theorem4_1_without_nonneg`). Restoring $0 \le \lambda_0$ and $0 \le \lambda_i$ ($i \in I(\bar x)$) yields the sharp sufficient conditions in `Papers.arxiv_2602_17795.isIsolatedLocalMinimizer_of_strictFritzJohn_penalty`, `Papers.arxiv_2602_17795.isIsolatedLocalMinimizer_of_strictFritzJohn`, `Papers.arxiv_2602_17795.isIsolatedLocalMinimizer_of_uniformStrictFritzJohn_penalty`, and `Papers.arxiv_2602_17795.isIsolatedLocalMinimizer_of_uniformStrictFritzJohn`.
2. **Restriction to nonzero directions $u \ne 0$ in Theorems 4.1 and 4.3 (`PENALTY_NEW.tex`, lines 503, 521, 656, and 692; `arXiv:2602.17795v1`)**: Both Theorem 4.1 (line 503) and Theorem 4.3 (line 656) quantify over "all directions $u \in \mathbf{R}^l$". When $\bar x \in X$, $0 \in T(X, \bar x)$ with $F^\downarrow_H(\bar x; 0; X) \le 0$ and $(g_i)'_H(\bar x; 0; X) = 0$, so for any $\lambda_0 \ge 0$ and $\lambda_i \ge 0$ the strict inequality $> 0$ cannot hold at $u = 0$ (making Theorem 4.1 vacuously satisfied and Theorem 4.3 false at $u = 0$, formalized in `Papers.arxiv_2602_17795.counterexample_theorem4_3_at_zero_dir`). In the proofs (lines 521 and 692), $u$ arises as a limit of unit vectors $(x_k - \bar x)/\|x_k - \bar x\|$ or satisfies $A\|u\| > 0$, hence $u \ne 0$. Quantifying over all nonzero directions $u \ne 0$ yields the intended non-vacuous statements.
3. **Standing exact-penalty hypotheses in Theorem 4.3 (`PENALTY_NEW.tex`, lines 181, 654–655, and 683; `arXiv:2602.17795v1`)**: The statement of Theorem 4.3 lists Hadamard differentiability of $f, g, h$, isolated local minimality of $\bar x$, and the Abadie constraint qualification $T(G, \bar x) = C(\bar x)$, while line 683 of the proof invokes Theorem 4.2. Theorem 4.2 additionally relies on closedness of $X$ (standing assumption on line 181), local Lipschitz continuity of $f$ on $N_\delta(\bar x) \cap X$, and the penalty constraint qualification $d(x) \le -a < 0$ on $N_\delta(\bar x) \setminus S$ (condition (6)). Omitting condition (6) allows counterexamples in $\mathbf{R}^1$ ($l = 1, m = 1, q = 1$) such as $X = \mathbf{R}$, $f(x) = 0$, $g_1(x) = -1$, $h_1(x) = x$, $\bar x = 0$, where $X$ is closed, $f, g_1, h_1$ are smooth, $I(0) = \emptyset$, $T(G, 0) = \mathbf{R} = C(0)$, and $S = \{0\}$ makes $\bar x = 0$ an isolated local minimizer, yet $F^\downarrow_H(0, \gamma; u; \mathbf{R}) = 0$ for all $u \in \mathbf{R}$ and $\gamma \in \mathbf{R}$ (proved under standard Lean axioms in `Papers.arxiv_2602_17795.counterexample_theorem4_3_without_penaltyCQ`). Explicitly including these standing hypotheses from Theorem 4.2 yields `Papers.arxiv_2602_17795.strictFritzJohn_necessary_of_isIsolatedLocalMinimizer` and `Papers.arxiv_2602_17795.strictFritzJohn_necessary_of_isIsolatedLocalMinimizer_penalty`.
4. **Minor notational and proof details (`PENALTY_NEW.tex`, lines 168, 410, 500, 586, and 664; `arXiv:2602.17795v1`)**:
   - Line 168 writes $f^\downarrow_H(x; u; S) \ge 0$ instead of $f^\downarrow_H(\bar x; u; S) \ge 0$ for a local minimizer $\bar x$ (proved at $\bar x$ in `VariationalAnalysis.lowerHadamardDeriv_nonneg_of_isLocalMinOn`).
   - Lines 410, 500, and 664 write $F^\downarrow_H(\bar x; u; X)$ without displaying the penalty parameter $\gamma$; `Papers.arxiv_2602_17795.lowerHadamardDeriv_penaltyObj_eq` establishes $F^\downarrow_H(\bar x, \gamma; u; X) = f^\downarrow_H(\bar x; u; X)$ for every $\gamma \in \mathbb{R}$, and both the $f^\downarrow_H$ and $F^\downarrow_H(\cdot, \gamma)$ formulations are provided.
   - Line 586 writes $\langle x^k - \bar x, u \rangle$ instead of $\langle (x^k - \bar x)/\|x^k - \bar x\|, u \rangle$ in the direct proof of Theorem 4.2; `Papers.arxiv_2602_17795.exists_int_isIsolatedLocalMinOn_penaltyObj` avoids this by applying Theorem 2.1 directly to the perturbed objective $\tilde f(x) = f(x) - A\|x - \bar x\|$.

## Source & Attribution

- **Title**: *Optimality conditions via exact penalty functions*
- **Author(s)**: Vsevolod Ivanov Ivanov
- **Copyright**: Copyright © 2026 Vsevolod Ivanov Ivanov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.17795 (`arXiv:2602.17795v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
