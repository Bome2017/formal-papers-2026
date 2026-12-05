# A general framework for level continuous fuzzy-valued functions

Formalization in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the paper by J. J. Font, S. Macario, and M. Sanchis (`arXiv:2603.26854v1`).

## Formalization Notes

The notes below record statement discrepancies identified while formalizing J. J. Font, S. Macario, and M. Sanchis, *A general framework for level continuous fuzzy-valued functions*, `arXiv:2603.26854v1` (`IJFS_postprint.tex`).

### 1. Global vs. Single-Level Separate Continuity in Theorem 4.2

- **Location**: `arXiv:2603.26854v1`, Section 4, Definition 4.1 (lines 459–476) and Theorem 4.2 (lines 485–521).
- **Note**: The prose statement of Theorem 4.2 refers to a function $f : [0, 1] \times K \to \mathbb{R}$ being *"separately left continuous - continuous at $(\lambda_0, t_0) \in (0, 1] \times K$"* (and similarly for right continuity on $[0, 1) \times K$). In the proof (line 495), after choosing $\delta > 0$ depending on $\varepsilon > 0$ from left-continuity of $f(\cdot, t_0)$ at $\lambda_0$, the argument invokes continuity of the horizontal cross-section $f(\lambda_0 - \delta, \cdot)$ at $t_0$. That step uses the global separate continuity condition of Definition 4.1 (`IsSeparatelyLeftContCont`, requiring $f(\lambda, \cdot)$ to be continuous on $K$ for every $\lambda \in (0, 1]$), rather than continuity of $f(\lambda_0, \cdot)$ at the single level $\lambda_0$.
- **Counterexample**: On $[0, 1] \times \mathbb{R}$, consider
  $$f(\lambda, t) = \begin{cases} 0 & \text{if } t = 0 \text{ or } \lambda = 1, \\ -1 & \text{if } t \neq 0 \text{ and } \lambda < 1. \end{cases}$$
  For each fixed $t \in \mathbb{R}$, $f(\cdot, t)$ is monotone nondecreasing; at $t = 0$, $f(\cdot, 0) \equiv 0$ is continuous; and at $\lambda_0 = 1$, $f(1, \cdot) \equiv 0$ is continuous. However, for $\varepsilon = 1$, every left-sided product neighborhood $(1 - \delta, 1) \times V$ of $(1, 0)$ contains points $(\lambda, t)$ with $\lambda < 1$ and $t \neq 0$, where $|f(\lambda, t) - f(1, 0)| = 1$. Formalized in `Papers.arxiv_2603_26854.not_jointlyLeftContContAt_pointwise_counterexample` (`Papers/arxiv_2603_26854/LeftContCont.lean`).
- **Formalization**: Formalized in `Papers.arxiv_2603_26854.jointlyLeftContContAt_of_separately` and `Papers.arxiv_2603_26854.jointlyRightContContAt_of_separately` (`Papers/arxiv_2603_26854/LeftContCont.lean`), assuming `IsSeparatelyLeftContCont f` and `IsSeparatelyRightContCont f` from Definition 4.1.

## Source & Attribution

- **Title**: *A general framework for level continuous fuzzy-valued functions*
- **Author(s)**: J. J. Font, S. Macario, M. Sanchis
- **Copyright**: Copyright © 2026 J. J. Font, S. Macario, M. Sanchis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.26854 (`arXiv:2603.26854v1`); DOI: https://doi.org/10.22111/ijfs.2026.52126.9197; Iranian Journal of Fuzzy Systems, Volume 23, Number 1, (2026), pp. 111-123
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, theorems, lemmas, propositions, examples, and remarks in Sections 2–5 of `arXiv:2603.26854v1` under standard Lean axioms, with zero custom axioms:

- **Section 2 (Preliminaries)**: The space $\mathbb{E}^1$ of normal, fuzzy-convex, upper-semicontinuous, compactly supported fuzzy numbers (`FuzzyNumber`), $\lambda$-level sets $[u]^\lambda = [u^-(\lambda), u^+(\lambda)]$, the crisp real embedding $r \mapsto \tilde{r}$, forward and converse Goetschel–Voxman parametric characterization (`IsGoetschelVoxmanPair`, `ofGoetschelVoxmanPair`, `existsUnique_of_isGoetschelVoxmanPair`), continuous fuzzy numbers $\mathbb{E}^1_c$ (`FuzzyNumber.IsContinuousFuzzyNumber`), the interval cone structure $(+, \cdot)$, the supremum metric $d_\infty$ (`FuzzyNumber.distSup`), the levelwise Hausdorff metric identity, completeness of $(\mathbb{E}^1, d_\infty)$, the level-convergence topology $\tau_\ell$ (`FuzzyNumberLevel`, $\mathbb{E}^1_\ell$), Fang–Huang basic open sets (`FuzzyNumber.levelOpenBall`), the strict comparison $\tau_\ell \le \tau_{d_\infty}$, and the coincidence of $\tau_\ell$ and $\tau_{d_\infty}$ on $\mathbb{E}^1_c$ via Dini–Pólya uniform convergence.
- **Section 3 (Parametric Representation)**: The Fang–Huang example in $C([0, 1], \mathbb{E}^1_\ell) \setminus C([0, 1], \mathbb{E}^1_\infty)$ (`fangHuangFuzzyFun`) and the representation $f \mapsto (f_1, f_2)$ on $[0, 1] \times K$ (`fuzzyLowerRep`, `fuzzyUpperRep`) satisfying Goetschel–Voxman conditions in the first coordinate and continuity in the second coordinate.
- **Section 4 (The Space $\overline{C}([0, 1] \times K)$ and Embedding Theorem)**: Separate and joint one-sided continuity (`IsJointlyLeftContContAt`, `IsJointlyRightContContAt`, `IsSeparatelyLeftContCont`, `IsSeparatelyRightContCont`), the Young / Kruse–Deely joint continuity theorem under monotonicity in the first coordinate (`jointlyLeftContContAt_of_separately`, `jointlyRightContContAt_of_separately`), the space $\overline{C}([0, 1] \times K)$ (`IsLeftContCont`, `LeftContCont`), uniform boundedness over compact $K$ (`isBounded_range_of_isLeftContCont`), the Alexandroff one-point compactification counterexample without monotonicity (`alexandroffUnboundedExample`), closedness and completeness in $B([0, 1] \times K)$ (`isClosed_leftContContSubspace`, `completeSpace_leftContContSubspace`), failure of closure under addition (`exists_not_isLeftContCont_add`), the closed convex subcones $\overline{C}_{nd}$ and $\overline{C}_{ni}$ (`leftContContNdSubspace`, `leftContContNiSubspace`), and the isometric, cone-isomorphic embedding of $(C(K, \mathbb{E}^1_\ell), D)$ onto a closed convex cone of $\overline{C}([0, 1] \times K) \times \overline{C}([0, 1] \times K)$ (`fuzzyLevelEmbedding`, `isometry_fuzzyLevelEmbedding`, `fuzzyLevelEmbedding_linear_comb`, `isClosed_range_fuzzyLevelEmbedding`, `convex_range_fuzzyLevelAmbientEmbedding`).
- **Section 5 (Differences Between $C(K, \mathbb{E}^1_\ell)$ and $C(K, \mathbb{E}^1_\infty)$)**: Constant discontinuous fuzzy-number-valued maps in $C(K, \mathbb{E}^1_\infty)$ (`nonContinuousFuzzyNumber`), right-continuity of $\lambda_0 \mapsto f(\lambda_0+, t_0)$ (`tendsto_rightLimFirst_nhdsGT`), uniform and pointwise continuity of $t \mapsto f(\lambda_0+, t)$ under uniform convergence (`rightLimFirst_uniform_nhds`, `continuousAt_rightLimFirst`, `continuousAt_rightLimFirst_of_continuous`), failure of right-limit continuity for the Fang–Huang representation (`not_continuousAt_rightLimFirst_fangHuangLowerGrid`), and the jointly right-limit–continuous property under uniform convergence (`isJointlyRightLimContAt_of_tendstoUniformlyFirstAt`, `isJointlyRightLimContAt_of_continuous`) versus its failure for the Fang–Huang representation (`not_isJointlyRightLimContAt_fangHuangLowerGrid`).

## Module Map

- `Papers/arxiv_2603_26854.lean`: root umbrella importing all five modules below.
- `Papers/arxiv_2603_26854/FuzzyNumber.lean`: fuzzy numbers $\mathbb{E}^1$, level sets $[u]^\lambda$, endpoints $u^-, u^+$, crisp embedding $\tilde{r}$, Goetschel–Voxman theorem, $\mathbb{E}^1_c$, and cone operations.
- `Papers/arxiv_2603_26854/Topologies.lean`: supremum metric $d_\infty$, Hausdorff metric identity, completeness of $(\mathbb{E}^1, d_\infty)$, level-convergence topology $\tau_\ell$, and coincidence on $\mathbb{E}^1_c$.
- `Papers/arxiv_2603_26854/LeftContCont.lean`: one-sided joint/separate continuity, Young / Kruse–Deely theorem, $\overline{C}([0, 1] \times K)$, boundedness on compact $K$, Alexandroff compactification counterexample, completeness, and subcones $\overline{C}_{nd}, \overline{C}_{ni}$.
- `Papers/arxiv_2603_26854/Embedding.lean`: Fang–Huang example in $C([0, 1], \mathbb{E}^1_\ell)$, parametric representation $(f_1, f_2)$, metric $D$, and isometric closed convex cone embedding of $C(K, \mathbb{E}^1_\ell)$.
- `Papers/arxiv_2603_26854/RightLimits.lean`: right-sided limit continuity, uniform convergence lemmas, and counterexamples distinguishing $C(K, \mathbb{E}^1_\ell)$ and $C(K, \mathbb{E}^1_\infty)$.
