# Average Steps Until Absorption on Random Walks on Sea Dragon Trees (`arXiv:2604.23379v1`)

Lean 4 formalization of Lillian Ates, Zachary Chapman, John Estes, and Tyler Jackson,
*Average Steps Until Absorption on Random Walks on Sea Dragon Trees* (`arXiv:2604.23379v1`,
submitted 2026-04-25, updated 2026-04-28; compiled LaTeX source in `main.tex`). All
declarations reside inside `namespace Papers.arxiv_2604_23379` and depend only on standard Lean
axioms.

## Formalization Notes

All source citations below refer to the compiled LaTeX source reachable from `main.tex` before
`\end{document}` (`arXiv:2604.23379v1`, submitted 2026-04-25, updated 2026-04-28). Uncompiled
commented files were excluded.

### 1. Limit of Transient Transition Matrix Powers vs. Neumann Series

- **Source location**: `chapters/introduction.tex:25` (`arXiv:2604.23379v1`).
- **Note**: The text states that for the transient sub-matrix $Q$ of an absorbing Markov
  chain, "we seek to find $\lim_{k \rightarrow \infty} Q^k$. It can be shown this limit converges
  to $N = (I - Q)^{-1}$." In fact, for a random walk on any finite connected graph with an
  absorbing vertex $u$, $\lim_{k \to \infty} Q^k = 0$
  (`Papers.arxiv_2604_23379.tendsto_transientMatrix_pow_zero`), whereas the geometric series of
  powers (Neumann series) $\sum_{k=0}^\infty Q^k$ converges to the fundamental matrix
  $N = (I - Q)^{-1}$
  (`Papers.arxiv_2604_23379.hasSum_transientMatrix_pow_eq_fundamentalMatrix`,
  `Papers.arxiv_2604_23379.tsum_transientMatrix_pow_eq_fundamentalMatrix`).
- **Counterexample (`Papers/arxiv_2604_23379/ErrataCounterexamples.lean`)**:
  `Papers.arxiv_2604_23379.pathGraph2_not_tendsto_fundamentalMatrix` evaluates `pathGraph 2`
  with absorbing vertex `1`: here $Q = [0]$, so $Q^k \to 0$ as $k \to \infty$, while
  $N = (I - Q)^{-1} = [1] \ne 0$.

### 2. Introductory Example Matrices and Tabulated ASUA Values

- **Source location**: `chapters/introduction.tex:29–97`, Figures `fig:c4umatrix` and `fig:c4N`
  (`arXiv:2604.23379v1`).
- **Note**: In Figure `fig:c4umatrix`, row $v_3$ (0-indexed row `2`) of the printed
  matrix $A$ is $[1, 1, 0, 0, 1]$, placing a `1` in column $v_2$ (`1`) and a `0` in column
  $v_4$ (`3`), whereas row $v_2$ has `0` in column $v_3$. Thus $A$ is not symmetric
  (`Aᵀ ≠ A`), while the printed matrix $T$ has row $v_3$ equal to $[1/3, 0, 0, 1/3, 1/3]$, so
  $D \cdot A \neq T$ at entry $(v_3, v_2)$. Consequently, Figure `fig:c4N` tabulates
  $N = (I - Q_{D \cdot A})^{-1}$ and $[t] = [13, 14, 10, 13]^{\mathsf{T}}$ (sum `50`), matching
  $Q_{D \cdot A}$ from the printed asymmetric $A$ rather than the undirected $5$-vertex graph
  with transition matrix $T$ (edges $\{v_1, v_2\}, \{v_1, v_3\}, \{v_2, v_4\}, \{v_3, v_4\},
  \{v_3, v_5\}$ absorbed at $v_5$).
- **Amended values and verification (`Papers/arxiv_2604_23379/ErrataCounterexamples.lean`)**:
  - `Papers.arxiv_2604_23379.introExampleGraph` realizes the undirected $5$-vertex graph whose
    absorbing transition matrix matches `figC4TMatrix` identically
    (`Papers.arxiv_2604_23379.absorbingTransitionMatrix_introExampleGraph`).
  - `Papers.arxiv_2604_23379.figC4AMatrix_not_symmetric` proves $A^{\mathsf{T}} \ne A$,
    `Papers.arxiv_2604_23379.figC4D_mul_figC4A_ne_figC4T` proves $D \cdot A \ne T$,
    `Papers.arxiv_2604_23379.figC4_I_sub_QDA_mul_N` and
    `Papers.arxiv_2604_23379.figC4_N_mul_I_sub_QDA` verify that `figC4NMatrix` is the exact
    inverse of $I - Q_{D \cdot A}$, and
    `Papers.arxiv_2604_23379.figC4_I_sub_QT_mul_N_ne_one` verifies $(I - Q_T) \cdot N \ne I$.
  - `Papers.arxiv_2604_23379.asua_introExampleGraph` and
    `Papers.arxiv_2604_23379.totalASUA_introExampleGraph` prove that the true ASUAs of
    `introExampleGraph` absorbed at $v_5$ are $[12, 13, 9, 12, 0]$ (total ASUA `46`), and
    `Papers.arxiv_2604_23379.asua_introExampleGraph_ne_figC4` shows each transient vertex value
    and the total ASUA disagree with Figure `fig:c4N`.

### 3. Left-of-Hub Formula in the SD2 and SD3 Theorems (`thm_sd2`, `thm_sd3`)

- **Source location**: `chapters/sd4_sd2sd3.tex:6–30`, Theorems `thm_sd2` and `thm_sd3`
  (`arXiv:2604.23379v1`).
- **Note**: For $1 \le i \le k - 1$ (in 1-indexed spine coordinates), Theorems `thm_sd2`
  and `thm_sd3` both print
  $$n^2 - k^2 + 2(d - 1)(n - k) + (k + 1)^2 - (i - 1)^2$$
  (with $d = b$ in `thm_sd2` and $d = c$ in `thm_sd3`), using $+(k + 1)^2$ instead of
  $+(k - 1)^2$. Comparing against Theorem `thm:sd4` (`chapters/sd4_sd2sd3.tex:43`), which states
  the correct $+(k - 1)^2 - (i - 1)^2$ term, the printed SD2/SD3 formula exceeds the true ASUA
  by exactly $4k$.
- **Counterexamples and amended theorems (`ErrataCounterexamples.lean`, `SeaDragonASUA.lean`)**:
  - `Papers.arxiv_2604_23379.printedSD23Formula_sub_repairedSD23Formula` proves the identity
    `printedSD23Formula n k d i - repairedSD23Formula n k d i = 4 * k`.
  - `Papers.arxiv_2604_23379.sd2Counterexample_spec` (on $T(3, (2, 2)) = \mathrm{sd2Graph}\;3\;1\;2$)
    and `Papers.arxiv_2604_23379.sd3Counterexample_spec` (on
    $T(3, 2^{(2)}) = \mathrm{sd3Graph}\;3\;1\;2$) prove that both graphs are genuine trees and
    sea dragons with true ASUA `8` at $v_1$ absorbed at $v_3$, whereas
    `printedSD23Formula 3 2 2 1 = 16`.
  - The amended theorems `Papers.arxiv_2604_23379.asua_sd2Graph_spine_lt` and
    `Papers.arxiv_2604_23379.asua_sd3Graph_spine_lt` prove the true left-of-hub formula (in
    0-indexed spine coordinates `i, k : Fin n`, where $+(k - 1)^2 - (i - 1)^2$ becomes
    `+(k : ℝ)^2 - (i : ℝ)^2`).

### 4. Conventions and Intermediate Proof-Display Typos

- **Routine non-degeneracy hypotheses**: Standard standing assumptions on absorbing random walks
  (connectedness, `0 < n` so the spine is nonempty, and $v \ne u$ for non-absorbing local
  equations in `thm_mu` and `cor_degreeone`) are made explicit in the theorem signatures.
- **Intermediate proof-display typos**: Minor typographical slips inside proof blocks that do not
  affect the stated theorems—for instance, sign/index slips in intermediate display lines of
  `theorems/thm_sd1_revise.tex` and `t(v_{n-1}) = \frac{1}{2} t(v_{n-1})`, $n \ne k$ in the
  proof setup of `chapters/sd4_sd2sd3.tex:63–64`—are bypassed by the direct inductive and
  Poisson-equation proofs in `GeneralEquations.lean` and `SeaDragonASUA.lean`.

## Source & Attribution

- **Title**: *Average Steps until Absorption on Random Walks on Sea Dragon Trees*
- **Author(s)**: Lillian Ates, Zachary Chapman, John Estes, Tyler Jackson
- **Copyright**: Copyright © 2026 Lillian Ates, Zachary Chapman, John Estes, Tyler Jackson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.23379 (`arXiv:2604.23379v1`, submitted 2026-04-25, updated 2026-04-28)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage (Sections 1–5)**: Complete formalization of the Markov-chain ASUA framework
  ($t(G, v, u)$, $T = D \cdot A$, $N = (I - Q)^{-1}$, $N \cdot [1] = [t]$, Poisson uniqueness),
  general ASUA equations ($t_\mu$, degree-$1$ vertices, stems, paths, cycles), sea dragon tree
  classes SD1–SD4, closed-form ASUA formulas `thm:sd1` and `thm:sd4`, and amended versions of
  `thm_sd2` and `thm_sd3`, together with concrete counterexamples in `ErrataCounterexamples.lean`.
- **Coverage (Section 6)**: Formalizes the total ASUA $t_\sigma(G, u)$
  (`Papers.arxiv_2604_23379.totalASUA`) and commute ASUA $t'(G, v, u)$
  (`Papers.arxiv_2604_23379.commuteASUA`) together with the Chandra–Raghavan–Ruzzo–Smolensky
  effective-resistance identity on finite connected graphs. Informal discussion remarks in
  Section 6 on weighted edges via parallel edges, multiple absorbing vertices via edge
  contraction, and the open extremal tree conjectures ($t_\sigma(S_n) \le T \le t_\sigma(P_n)$
  and $t'(S_n) \le T \le t'(P_n)$) remain outside the formalized theorem set.

## Module Overview

- `Papers/arxiv_2604_23379.lean`: Public umbrella re-exporting all five modules.
- `Papers/arxiv_2604_23379/MarkovASUA.lean`: Absorbing random-walk Markov chains via
  `SimpleGraph.randomWalkKernel.meanHittingTime`, Poisson uniqueness, isomorphism invariance,
  `totalASUA` / `commuteASUA` and effective resistance, and matrix theory (`T = D * A`,
  $I - Q$ invertibility, $N \cdot [1] = [t]$, $\lim_{k \to \infty} Q^k = 0$, Neumann series
  $\sum_{k=0}^\infty Q^k = N$).
- `Papers/arxiv_2604_23379/GeneralEquations.lean`: Subset mean $t_\mu(S)$, local ASUA
  equations (`thm_mu`, `cor_degreeone`, `cor_sd1`), attached stems (`IsStem`, `thm_stems`,
  `cor_sd4`), path graphs (Path Corollary), and cycle graphs (`thm_cycles`).
- `Papers/arxiv_2604_23379/SeaDragons.lean`: `IsSeaDragonSpine`, `IsSeaDragon`, benchmark
  verification on paths and `yBranchTree` (`¬ IsSeaDragon`), concrete constructions `sd1Graph`,
  `sd2Graph`, `sd3Graph`, `sd4Graph`, connectedness/tree/sea-dragon proofs, and family
  isomorphisms (`sd2GraphIsoSd1Graph`, `sd2GraphIsoSd4Graph`, `sd4GraphIsoSd2Graph`,
  `sd3GraphIsoSd4Graph`).
- `Papers/arxiv_2604_23379/SeaDragonASUA.lean`: Exact ASUA formulas for SD1 (`thm:sd1`), SD4
  (`thm:sd4`), repaired SD2 (`thm_sd2`), and repaired SD3 (`thm_sd3`), including section/tail
  cases, stem/leaf formulas, isomorphism-transfer lemmas, and concrete numerical checks on
  $T(4, \{1, 1, 2\})$ and $T(4, 2, (1, 2))$.
- `Papers/arxiv_2604_23379/ErrataCounterexamples.lean`: Kernel-verified counterexamples for the
  three compiled source discrepancies.
