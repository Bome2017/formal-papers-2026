# A cubic refinement of Jackson's Chvátal–Erdős condition for Hamilton cycles in digraphs

Lean 4 formalization of Jiangdong Ai and Yongtang Shi, *"A cubic refinement of Jackson's Chvátal–Erdős condition for Hamilton cycles in digraphs"* (`arXiv:2606.08401`).

## Source & Attribution

- **Title**: *A cubic refinement of Jackson's Chvátal--Erdős condition for Hamilton cycles in digraphs*
- **Author(s)**: Jiangdong Ai, Yongtang Shi
- **Copyright**: Copyright © 2026 Jiangdong Ai, Yongtang Shi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.08401 (`arXiv:2606.08401`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

For a finite loopless digraph $D$, let $G(D)$ be its $2$-cycle graph (`Digraph.toSimpleGraphStrict`), let $\alpha_2(D) = \alpha(G(D))$ (`Digraph.alphaTwo`), and let $k(D)$ denote its vertex strong connectivity (`TauCeti.vertexStrongConnectivity D.AdjHom`). Let $f_2(a)$ (`Papers.arxiv_2606_08401.f2 a`) be the least integer $K$ such that every $K$-connected finite loopless digraph $D$ with $\alpha_2(D) \le a$ has a directed Hamilton cycle (`Digraph.HasDirectedHamiltonCycle`).

The main theorem (`Papers.arxiv_2606_08401.theorem_1_1_hamiltonian` and `Papers.arxiv_2606_08401.theorem_1_1_f2_le`) establishes the polynomial upper bound
$$f_2(a) \le 2a^3 + 2 \qquad (a \ge 1),$$
improving Jackson's factorial bound $f_2(a) \le 2^a(a + 2)!$.

## Module Structure

All paper-specific declarations reside inside `namespace Papers.arxiv_2606_08401` and are exported via `Papers/arxiv_2606_08401.lean`:

- `Papers/arxiv_2606_08401/Defs.lean` — Definition of the connectivity threshold predicate `IsHamiltonConnectivityThreshold`, the threshold function `f2`, equivalence across arbitrary finite vertex types (`isHamiltonConnectivityThreshold_iff_forall_fintype`), path-cover predicate `PathCoverOn`, and the contracted auxiliary digraph `contractDigraph` ($D^*$).
- `Papers/arxiv_2606_08401/Decomposition.lean` — Proof of Lemma 3.1 (`lemma_3_1_fixed_threshold_decomposition`) and its specialization to the $2$-cycle graph (`exists_decomposition_two_cycle_graph`).
- `Papers/arxiv_2606_08401/Contraction.lean` — Gallai–Milgram path cover extraction (`exists_pathCoverOn_of_gallaiMilgram`), proof of Lemma 4.1 (`lemma_4_1_contraction_connectivity` and `isVertexStrong_contractDigraph`), and Hamilton cycle lifting from $D^*$ to $D$ (`hasDirectedHamiltonCycle_of_contractDigraph`).
- `Papers/arxiv_2606_08401/JacksonCounterexamples.lean` — Formalization of the literal integer statement of Lemma 2.1 (`LiteralJacksonCoverHyp`) together with concrete counterexamples at $m = t = 2$ (`counterexample_literal_lemma_2_1_m2`) and $m = t = 1$ (`counterexample_literal_lemma_2_1_m1`) and universal negations (`not_literal_lemma_2_1`, `not_literal_lemma_2_1_of_two_le_m`).
- `Papers/arxiv_2606_08401/Main.lean` — Recall of the repaired Jackson linking lemma (`lemma_2_1_jackson_linking`), proof of Theorem 1.1 (`theorem_1_1_hamiltonian`, `theorem_1_1_threshold`, `theorem_1_1_f2_le`), and non-degenerate joint-hypothesis witnesses (`witness_theorem_1_1_a1`, `witness_theorem_1_1_a2_noncomplete`).
- `Papers/arxiv_2606_08401.lean` — Top-level umbrella module re-exporting all submodules.

Paper-independent graph and digraph theory foundations used by the proof live in `PaperLib/`:

- `PaperLib/Combinatorics/SimpleGraph/HamiltonConnected.lean` — Chvátal–Erdős Hamiltonian-connectedness (`SimpleGraph.isHamiltonianConnected_of_indepNum_add_one_le_vertexConnectivity`), shortest-path vertex bound (`SimpleGraph.exists_path_support_length_le_two_mul_indepNum`), and vertex-cut decomposition helpers.
- `PaperLib/Combinatorics/Digraph/SymmetricConnectivity.lean` — The $2$-cycle independence number `Digraph.alphaTwo`, symmetric digraph connectivity and Hamiltonicity bridges, and the antitone rearrangement inequality (`Digraph.sum_mul_comp_le_of_antitone`).
- `PaperLib/Combinatorics/Digraph/JacksonLinking.lean` — Jackson's 1987 symmetric-cover linking lemma (`Digraph.hasDirectedHamiltonCycle_of_symmetric_cover`).

## Statement Correspondence

| Source Label | Source Location | Lean Declaration | Module | Status |
| --- | --- | --- | --- | --- |
| Def. of $\alpha_2(D)$ | `BJ1.tex:41` | `Digraph.alphaTwo` | `PaperLib.Combinatorics.Digraph.SymmetricConnectivity` | Proved |
| Def. of $f_2(a)$ | `BJ1.tex:47` | `Papers.arxiv_2606_08401.f2` | `Papers.arxiv_2606_08401.Defs` | Proved |
| Theorem 1.1 (`thm:main`) | `BJ1.tex:53–55` | `Papers.arxiv_2606_08401.theorem_1_1_hamiltonian`, `Papers.arxiv_2606_08401.theorem_1_1_f2_le` | `Papers.arxiv_2606_08401.Main` | Proved |
| Lemma 2.1 (`lem:jackson`) | `BJ1.tex:70–84` | `Papers.arxiv_2606_08401.lemma_2_1_jackson_linking` (sharp repair); `Papers.arxiv_2606_08401.not_literal_lemma_2_1` (literal refutation) | `Papers.arxiv_2606_08401.Main`, `Papers.arxiv_2606_08401.JacksonCounterexamples` | Repaired (see Formalization Notes) |
| Lemma 3.1 (`lem:decomp`) | `BJ1.tex:90–99` | `Papers.arxiv_2606_08401.lemma_3_1_fixed_threshold_decomposition` | `Papers.arxiv_2606_08401.Decomposition` | Proved |
| Auxiliary digraph $D^*$ & lifting | `BJ1.tex:142–158` | `Papers.arxiv_2606_08401.contractDigraph`, `Papers.arxiv_2606_08401.hasDirectedHamiltonCycle_of_contractDigraph` | `Papers.arxiv_2606_08401.Defs`, `Papers.arxiv_2606_08401.Contraction` | Proved |
| Lemma 4.1 (`lem:contraction`) | `BJ1.tex:162–165` | `Papers.arxiv_2606_08401.lemma_4_1_contraction_connectivity` | `Papers.arxiv_2606_08401.Contraction` | Proved |

## Formalization Notes

- **Lemma 2.1 (`lem:jackson`, `BJ1.tex:70–84`, `arXiv:2606.08401`)**: The literal transcription of Jackson's linking lemma in `BJ1.tex:70–84` omits the hypothesis $m \ge 2$ and writes the summand $(m - 1 - i)\alpha_2(H_i) + 1$ in condition (iv) over $1 \le i \le t$. When $t = m$, the final index $i = m$ gives a negative factor $m - 1 - m = -1$ (and when $m = t = 1$, condition (iii) also has $2m - 3 = -1$), making the literal integer statement false:
  - At $m = t = 2$, the $10$-vertex symmetric digraph obtained from two disjoint copies of $K_5 - e$ joined by a single $2$-cycle satisfies all literal hypotheses (i)–(iv) with $\alpha_2(H_1) = \alpha_2(H_2) = 2$, $k(H_1) = k(H_2) = 3 > 2$, and $k(D) = 1 > 0$, yet has a cut-vertex and no directed Hamilton cycle (`Papers.arxiv_2606_08401.counterexample_literal_lemma_2_1_m2`, `Papers.arxiv_2606_08401.not_literal_lemma_2_1_of_two_le_m`).
  - At $m = t = 1$, the symmetric orientation of $K_{2,3}$ satisfies all literal hypotheses with $\alpha_2(H_1) = 3$ and $k(H_1) = k(D) = 2 > -3, -4$, yet is not Hamiltonian (`Papers.arxiv_2606_08401.counterexample_literal_lemma_2_1_m1`, `Papers.arxiv_2606_08401.not_literal_lemma_2_1`).
  - **Repair and downstream verification**: Requiring $m \ge 2$ and replacing $(m - 1 - i)$ by $\max(m - 1 - i, 0)$ (natural-number truncated subtraction, matching the $m - 1 - i$ paths available for $i \le m - 1$ in Jackson 1987, Lemma 5) yields the sharp true statement `Digraph.hasDirectedHamiltonCycle_of_symmetric_cover` / `Papers.arxiv_2606_08401.lemma_2_1_jackson_linking`. The proof of Theorem 1.1 (`thm:main`) in Section 4 applies Lemma 2.1 with $t \ge 2$ and $m = t + q \le t + a$, where $\max(m - 1 - i, 0) \le t + a - 1 - i$ holds for every $1 \le i \le t$, so Theorem 1.1 and its proof go through verbatim under the repaired Lemma 2.1.
