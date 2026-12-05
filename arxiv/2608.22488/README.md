# Fast Metric Decompositions in High Dimension (`arXiv:2608.22488`)

A complete Lean 4 (`v4.36.0`) formalization of Robert Krauthgamer, Asaf Petruschka, and Nir Petruschka, *Fast Metric Decompositions in High Dimension* (`arXiv:2608.22488`). Every definition, lemma, remark, and theorem in `main.tex` is formalized unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Fast Metric Decompositions in High Dimension*
- **Author(s)**: Robert Krauthgamer, Asaf Petruschka, Nir Petruschka
- **Copyright**: Copyright © 2026 Robert Krauthgamer, Asaf Petruschka, Nir Petruschka (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.22488 (`arXiv:2608.22488`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream `CslibFrontier` Reuse

- `CslibFrontier.Probability.JohnsonLindenstrauss`: `Cslib.Probability.signProjection` and `Cslib.Probability.one_sub_rpow_le_dens_forall_norm_signProjection_sq_mem_Icc` (used in `FastSepDecomp.lean` for Theorem 1.4).
- `CslibFrontier.Probability.KWiseIndependent.{Polynomial,TugOfWar}`: `Cslib.Probability.polynomialHash`, `Cslib.Probability.isKWiseIndependentHash_polynomialHash`, `Cslib.Probability.IsKWiseIndependentHash.expect_sq_sum_mul_sign`, and `Cslib.Probability.IsKWiseIndependentHash.expect_sum_mul_sign_pow_four` (used in `L2ToL1Embed.lean` for the explicit deterministic $\sqrt{3}$-distortion embedding $\ell_2^d \hookrightarrow \ell_1^{O(d^4)}$ in Theorem 3.2).

## Statement-by-Statement Map (`main.tex`)

All declarations live in `namespace Papers.arxiv_2608_22488` and are re-exported by `Papers/arxiv_2608_22488.lean`.

| Source Item | Location | Lean Declaration(s) | Module |
| :--- | :--- | :--- | :--- |
| Definition 1.1 (Separating Decomposition) | `main.tex:307-314` | `IsSeparatingDecomp`, `IsLasVegasSepDecomp` | `Defs.lean` |
| Definition 1.2 (Padded Decomposition) | `main.tex:316-324` | `IsPaddedDecomp`, `padded_implies_separating` | `Defs.lean` |
| Theorem 1.3 (Fast Padded Decomposition in $\ell_\infty^d$) | `main.tex:464-467`, `938-988` | `thm_fast_padded_decom`, `paddedDecomp_of_rectCover` | `PaddedDecomp.lean` |
| Theorem 1.4 (Fast Separating Decomposition in $\ell_2^d$) | `main.tex:511-516`, `1070-1222` | `thm_fast_sep_decom` | `FastSepDecomp.lean` |
| Definition 2.1 (Neighborhood Cover) | `main.tex:589-596` | `IsNeighborhoodCover` | `Defs.lean` |
| Definition 2.2 (Axis-Parallel Rectangle) | `main.tex:603-608` | `AxisRect`, `AxisRect.boundaryDist_eq_infDist` | `Defs.lean` |
| Theorem 2.3 (Sparse Rectangle Cover in $\ell_\infty^d$) | `main.tex:610-622` | `thm_sparse_cover_ell_infty` | `SparseCover.lean` |
| Lemma 2.4 (Terminal Reduction) | `main.tex:636-658` | `lem_terminal_reduction`, `lem_terminal_reduction_unit_scale` | `SparseCover.lean` |
| Definition 2.5 (Separator) | `main.tex:693-705` | `IsSeparator` | `Defs.lean` |
| Lemma 2.6 (Dense Ball or Separator) | `main.tex:709-718` | `lem_dense_ball_sep` | `DenseBallSeparator.lean` |
| Remark 2.7 (Indyk Radius Bound) | `main.tex:720-725` | `indykRadius_le_asymptotic` | `DenseBallSeparator.lean` |
| Theorem 2.8 (Deterministic Spanner in $\ell_\infty^d$) | `main.tex:1002-1007`, `1288-1299` | `thm_spanner` | `Spanner.lean` |
| Theorem 3.1 (Exponential-Time Separating Decomposition in $\ell_2^d$) | `main.tex:1051-1059` | `thm_exp_sep_decom` | `ExpSepDecomp.lean` |
| Theorem 3.2 (Deterministic ANN in $\ell_1^d$ and $\ell_2^d$) | `main.tex:1235-1248` | `thm_deterministic_nns_l1`, `thm_deterministic_nns_l2` | `DetNNS.lean` |
| Lemma 3.3 (Deterministic ANN in Low-Dimensional Hamming Space) | `main.tex:1250-1278` | `lem_det_NNS`, `lem_det_NNS_of_le` | `HammingNNS.lean` |

Supporting modules:

- `Texp.lean`: truncated exponential distribution $\mathrm{Texp}(\lambda)$, product measure, and Fubini tail bounds for Section 2.3.
- `BallVolume.lean`: Euclidean closed-ball volume lower bound and shifted-ball symmetric difference bound via Householder reflections for Theorem 3.1.
- `ChanClosePairs.lean`: Gram–Schmidt dimension reduction, diameter verification, Chan shifted-grid close-pairs verification, and coordinate-block decomposition for Theorem 1.4.
- `HammingTree.lean`: recursive active-coordinate product-metric peeling tree (`ScaleTree`) and structural/depth/node-count invariants for Lemma 3.3.
- `HammingDimRed.lean`: deterministic $\mathbb{F}_2$-linear Hamming dimension reduction via finite Bernoulli method of conditional expectations (`bernoulliMCE`) for Theorem 3.2.
- `L1GridUnary.lean` and `L1FixedScaleNNS.lean`: Chan shifted-grid reduction in $\ell_1^m$, cell-local unary Hamming encoding, sorted-array binary search, and fixed-scale deterministic ANN for Theorem 3.2.
- `CentroidSplit.lean`: deterministic threshold-component balanced cluster split (`exists_balanced_cluster_split`) supporting the centroid tree in `DetNNS.lean`.
- `L2ToL1Embed.lean`: explicit deterministic $\sqrt{3}$-distortion linear embedding $\ell_2^d \hookrightarrow \ell_1^{O(d^4)}$ using 4-wise independent polynomial hash families for Theorem 3.2 in $\ell_2^d$.
- `Witnesses.lean`: unconditional non-degenerate joint-hypothesis instantiations of every headline theorem and definition on concrete 16-point datasets in $\ell_\infty^3$, $\ell_2^3$, $\ell_1^3$, and $\{0, 1\}^4$.

## Formalization Notes

1. **Lemma 2.4 boundary-margin scaling (`main.tex:637-650`, `arXiv:2608.22488`)**:
   The statement of Lemma 2.4 writes the boundary-margin hypothesis for general $\Delta > 0$ as requiring every terminal $x \in T$ to be at distance $> 1$ from $\partial D$, while simultaneously requiring each covered terminal $x$ to satisfy $B_\infty(x, \Delta / \beta) \subseteq R \subseteq D$. As recorded in `Papers.arxiv_2608_22488.terminal_reduction_unit_margin_counterexample` (`SparseCover.lean`), when $\Delta = 10\beta$ and $D = [-2, 2]^1$, the point $x_0 = 0$ satisfies the unit boundary-margin condition $> 1$, yet $B_\infty(0, \Delta / \beta) = [-10, 10] \not\subseteq D$. Rescaling the boundary-margin hypothesis to distance $> \Delta / \beta$ matches the unit-scale proof (where $\Delta = \beta$) and the bounding hypercube in Theorem 2.3 (`enclosingCube X (Δ / coverBeta d ρ)`). Both the unit-scale statement (`lem_terminal_reduction_unit_scale`) and the rescaled general statement (`lem_terminal_reduction`), together with Theorem 2.3 (`thm_sparse_cover_ell_infty`) and all downstream results, are proved unconditionally.

2. **Section 2.3 truncated-exponential rate parameter (`main.tex:964`, `arXiv:2608.22488`)**:
   In the Conroy–Filtser reduction of Section 2.3, `main.tex:964` writes the truncated-exponential rate parameter as $\lambda = 2 + 2s$ rather than $\lambda = 2 \ln(2 + 2s)$. As quantified in `Papers.arxiv_2608_22488.texp_linear_param_sharpness` (`Texp.lean`), for two i.i.d. $\mathrm{Texp}(\lambda)$ draws, $\Pr[|\delta_1 - \delta_2| \ge a] \le e^{-\lambda a} / (1 - e^{-\lambda})^2$, so choosing $\lambda$ linear in $s$ yields $\Omega(s)$ rather than $O(\log s)$ padding overhead. Using the logarithmic rate $\lambda = 2 \ln(2 + 2s)$ yields the stated $(\beta', \delta, \Delta)$-padded decomposition (`paddedDecomp_of_rectCover`, `thm_fast_padded_decom`) with $\beta' = 6 \beta \ln(2 + 2s)$, $\delta = 1 / (4 \beta)$, and $\max\{\beta', \delta^{-1}\} = O(\log n \cdot \log\log d)$ as claimed in Theorem 1.3.
