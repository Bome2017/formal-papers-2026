# An Improved Bound for the Strong Clique Index of Graphs (`arXiv:2607.02698v1`)

Lean 4 formalization of **Hitesh Kumar, Bojan Mohar, and Shivaramakrishna Pragada**, *"An improved bound for the strong clique index of graphs"*, `arXiv:2607.02698v1` (https://arxiv.org/abs/2607.02698).

## Formalization Notes

Source: Hitesh Kumar, Bojan Mohar, and Shivaramakrishna Pragada, *"An improved bound for the strong clique index of graphs"*, `arXiv:2607.02698v1` (`line_graph.tex`).

1. **Section 1.2, remark on $h_1(\Delta)$ (`line_graph.tex`, line 158)**:
   Following equation `(1.1)` (lines 151–154), the text remarks: *"If $t=1$, then it is clear that $h_1(\Delta) = \Delta + 1$."*
   Under the standing assumptions of Section 1.2 (positive integers $\Delta$ and $t$, finite simple graphs $G$), the identity $h_1(\Delta) = \Delta + 1$ holds for every positive integer $\Delta \neq 2$, whereas at $\Delta = 2$ one has $h_1(2) = 4 \neq 2 + 1 = 3$: the complete graph $K_3$ on three vertices has $\Delta(K_3) = 2 \le 2$ and $|E(K_3)| = 3$, and its line graph $L(K_3) \cong K_3$ has $L(K_3)^1 = L(K_3)$ complete (every two distinct edges share a vertex). For $\Delta \neq 2$, any clique in $L(G)$ is either a star of size at most $\Delta$ or the three edges of a triangle (requiring $\Delta \ge 2$, with $3 \le \Delta$ once $\Delta \ge 3$), so the maximum size is $\Delta$ and $h_1(\Delta) = \Delta + 1$.
   - **Counterexample and sharp statement**: `Papers.arxiv_2607_02698.edgeDegDiamNum_one_two_counterexample`, `Papers.arxiv_2607_02698.edgeDegDiamNum_one_eq`, and `Papers.arxiv_2607_02698.edgeDegDiamNum_one_of_ne_two` in `Papers/arxiv-2607.02698/StrongCliqueBound.lean` (and `SimpleGraph.edgeDegDiamNum_one` in `PaperLib/Combinatorics/SimpleGraph/StrongCliquePillar.lean`), proved under standard Lean axioms.

2. **Section 2, interval domain in the definition of $\beta^*$ (`line_graph.tex`, line 212)**:
   After introducing $P_\beta(x)$ for $\beta \in [0, 1]$ (line 202) and proving $P_\beta(1) = 4\beta^2 + 2\beta - 1 < 0$ whenever $\beta \le \frac{1}{4}$ (lines 208–209), the display in line 212 writes
   $$\beta^* := \min\{\beta \in [0, 1/4] : P_\beta(x) \ge 0 \text{ for all } x \ge 0\},$$
   with $[0, 1/4]$ in place of $[0, 1]$ (Lemma 2.1, line 216, immediately states $\frac{1}{4} < \beta^* \le \frac{620}{1987}$). Over $[0, 1/4]$, the set $\{\beta \in [0, 1/4] : \forall x \ge 0,\, P_\beta(x) \ge 0\}$ is empty because $P_\beta(1) < 0$ for every $\beta \in [0, 1/4]$.
   - **Counterexample and sharp statement**: `Papers.arxiv_2607_02698.quarter_interval_polyP_nonneg_eq_empty` in `Papers/arxiv-2607.02698/Defs.lean` proves emptiness of the $[0, 1/4]$ set under standard Lean axioms, and `Papers.arxiv_2607_02698.admissibleBetaSet`, `Papers.arxiv_2607_02698.betaStar`, `Papers.arxiv_2607_02698.isLeast_betaStar`, and `Papers.arxiv_2607_02698.admissibleBetaSet_eq_quarter_Icc` define $\beta^*$ over $[0, 1]$ (equivalently $[1/4, 1]$) and establish attainment of the minimum and Lemma 2.1 (`betaStar_bounds`).

## Source & Attribution

- **Title**: *An improved bound for the strong clique index of graphs*
- **Author(s)**: Hitesh Kumar, Bojan Mohar, Shivaramakrishna Pragada
- **Copyright**: Copyright © 2026 Hitesh Kumar, Bojan Mohar, Shivaramakrishna Pragada (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.02698 (`arXiv:2607.02698`, version `arXiv:2607.02698v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All lemmas, theorems, corollaries, constructions, and conjecture disproofs in `arXiv:2607.02698v1` are formalized inside `namespace Papers.arxiv_2607_02698`:

- **Quartic polynomial threshold (`Defs.lean`)**: closedness attainment and enclosure $\frac{1}{4} < \beta^* \le \frac{620}{1987} < 0.3120282 < \frac{5}{16}$ via an explicit sum-of-squares and negative-discriminant certificate (`betaStar_bounds`).
- **Bipartite and general strong clique bounds (`BipartiteBound.lean`, `StrongCliqueBound.lean`)**: $|E(H)| \le \beta^* \sigma_G(H)^2 \le \frac{620}{1987} \sigma_G(H)^2$ for every bipartite strong clique subgraph $H \le G$ (`ncard_edgeSet_le_betaStar_mul_oreDegree_sq`, `ncard_edgeSet_le_620_div_1987_mul_oreDegree_sq`), together with Corollary 1.7 ($\omega(L(G)^2) \le \frac{2607}{1987}\Delta(G)^2 < \frac{21}{16}\Delta(G)^2$) and the introductory strong-clique bounds derived via `PaperLib.Combinatorics.SimpleGraph.StrongCliquePillar`.
- **Small counterexamples for $h_3(\Delta)$ (`SmallCounterexamples.lean`)**: the $4$-regular Odd graph $O_4 = \mathrm{KG}(7, 3)$ on $35$ vertices with $70$ edges ($\mathrm{ediam}(L(O_4)) \le 3$, $h_3(4) \ge 71 > 54$) and the $15$-regular Truncated Witt graph $W$ on $506$ vertices with $3795$ edges constructed from the Witt–Golay Steiner system $S(5, 8, 24)$ ($\mathrm{ediam}(L(W)) \le 3$, $h_3(15) \ge 3796 > 3167$), refuting `SimpleGraph.EdgeDegDiamPowerThreeConjecture`.
- **Projective polarity product $G[H, q]$ (`PolarityProduct.lean`)**: construction on $V(H) \times \mathrm{PG}(2, K)$ over finite fields $K$ (`Projectivization K (Fin 3 → K)`), Kronecker adjacency-matrix identity $A(G[H, K]) = A(H) \otimes M$, regularity $\Delta(H)(q + 1)$, edge count $|E(H)|(q + 1)(q^2 + q + 1)$, and preservation of $\mathrm{ediam}(L(G[H, q])) \le 3$.
- **Asymptotic cubic lower bound (`AsymptoticBound.lean`)**: Prime Number Theorem in short multiplicative intervals $[(1 - \varepsilon)N, N]$ (proved from `TauCeti.primeIdealTheorem`), general regular-graph bound $\liminf_{\Delta \to \infty} h_3(\Delta) / \Delta^3 \ge |E(H)| / \Delta(H)^3$, main bound $\liminf_{\Delta \to \infty} h_3(\Delta) / \Delta^3 \ge \frac{253}{225}$ (equivalently $h_3(\Delta) > (1 + \varepsilon)\Delta^3$ eventually for all $0 < \varepsilon < \frac{28}{225}$), disproof of `SimpleGraph.EdgeDegDiamAsymptoticConjecture` at $t = 3$, eventual disproof of $h_3(\Delta) \le \Delta^3 - \Delta^2 + \Delta + 2$, and the open problem predicate `EdgeDegDiamThreeUpperProblem`.

Open conjectures from the literature (`SimpleGraph.ErdosNesetrilStrongChromaticConjecture`, `SimpleGraph.StrongCliqueConjecture`, `SimpleGraph.FaronPostleBipartiteConjecture`, `SimpleGraph.EdgeDegDiamPowerThreeConjecture`, and `SimpleGraph.EdgeDegDiamAsymptoticConjecture`) are formalized as `Prop` definitions in `PaperLib.Combinatorics.SimpleGraph.StrongClique`.

## Module Overview

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv-2607.02698/Defs.lean` | Quartic polynomial family `polyP`, admissible set `admissibleBetaSet`, optimal threshold `betaStar`, sum-of-squares certificate at `620 / 1987`, and harmonic-arithmetic step inequalities |
| `Papers/arxiv-2607.02698/BipartiteBound.lean` | Structural neighborhood estimates and inductive proof of Lemma 2.2 and Theorem 1.6 (`ncard_edgeSet_le_betaStar_mul_oreDegree_sq`, `ncard_edgeSet_le_620_div_1987_mul_oreDegree_sq`) |
| `Papers/arxiv-2607.02698/StrongCliqueBound.lean` | Corollary 1.7 (`strongCliqueIndex_le_2607_div_1987_mul_maxDegree_sq`), extremal characterization `(1.1)` of $h_t(\Delta) - 1$, $t = 1$ evaluation, pentagonal blowup witnesses $C_5^{(t)}$, and external literature bridges |
| `Papers/arxiv-2607.02698/SmallCounterexamples.lean` | Odd graph $O_4 = \mathrm{KG}(7, 3)$, Large Witt graph, Truncated Witt graph $W$ from $S(5, 8, 24)$, Lemmas 3.1–3.2, and finite disproofs at $\Delta = 4$ and $\Delta = 15$ |
| `Papers/arxiv-2607.02698/PolarityProduct.lean` | Projective plane $\mathrm{PG}(2, K)$, orthogonal lines $\alpha^\perp$, polarity product $G[H, q]$, Kronecker adjacency matrix, and Lemma 3.3 |
| `Papers/arxiv-2607.02698/AsymptoticBound.lean` | Short-interval Prime Number Theorem, Lemma 3.4, Theorem 1.11 ($\liminf_{\Delta \to \infty} h_3(\Delta)/\Delta^3 \ge \frac{253}{225}$), asymptotic conjecture disproofs, and Problem 1.12 (`EdgeDegDiamThreeUpperProblem`) |
| `Papers/arxiv-2607.02698.lean` | Top-level umbrella re-exporting all six modules |

Companion reusable theory added in `PaperLib/`:
- `PaperLib/Combinatorics/SimpleGraph/StrongClique.lean`: strong clique index, strong chromatic index, subgraph Ore-degree, edge degree-diameter function $h_t(\Delta)$, canonical open conjectures, and $\omega(L(G)) \le \frac{3}{2}\Delta(G)$ under standard Lean axioms.
- `PaperLib/Combinatorics/SimpleGraph/StrongCliquePillar.lean`: Faron–Postle, Chung–Gyárfás–Tuza–Trotter, and Cambie–Cames van Batenburg–de Joannis de Verclos–Kang external pillars, corollaries, pentagonal blowup tightness $C_5^{(t)}$, and sharpness witnesses.
- `PaperLib/Combinatorics/BlockDesign/GolaySteiner.lean`: intersection spectrum, symmetric-difference closure, and sextet decompositions of $S(5, 8, 24)$ together with the concrete realization `BlockDesign.golayOctads` from `TauCeti.BinaryGolay.code` under standard Lean axioms.
