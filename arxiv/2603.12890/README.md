# Study of Attractors and Fractal Functions on the Product Spaces and Dimensional Aspects

Lean 4 formalization of Alamgir Hossain, *Study of attractors and fractal functions on the product spaces and Dimensional aspects* (`arXiv:2603.12890v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source (`Product_fractal_Dimension.tex`, `arXiv:2603.12890v1`) during formalization, together with Lean 4 counterexamples and sharp amended statements.

### 1. Strict Inequality Needed for Skew-Product Weight $\theta$ in Lemma `contlm` and Lemma 5.1

- **Source location**: `arXiv:2603.12890v1`, `Product_fractal_Dimension.tex`, Section 2.7, Lemma `contlm` (line 172), and Section 5, Lemma 5.1 (lines 604–620).
- **Note**: Both lemmas state the equality hypothesis
  $$\theta = \frac{\min_n (1 - \lvert c_n \rvert)}{\max_n \lvert a_n \rvert} \qquad\text{(and }\theta = \frac{\min_{i_1 \dots i_m} (1 - \lvert c_{i_1 \dots i_m} \rvert_\infty)}{\max_{i_1 \dots i_m} \lvert a_{i_1 \dots i_m} \rvert_\infty}\text{ in Lemma 5.1)}$$
  and conclude that the weighted skew-product iterated function system is hyperbolic on $I \times_\theta \mathbb{R}$ (respectively $I \times_\theta \mathbb{R}^m$) with contractivity factor $\lambda = \max\{a, b\} < 1$, where $a = \max_n (\lvert c_n \rvert + \theta \lvert a_n \rvert)$.
  1. When a single index $n_0$ simultaneously minimizes $1 - \lvert c_n \rvert$ and maximizes $\lvert a_n \rvert > 0$, substituting the equality gives $\lvert c_{n_0} \rvert + \theta \lvert a_{n_0} \rvert = 1$, so $a = 1$ and the map $W_{n_0}$ need not be a strict contraction in the $\theta$-weighted metric $d_\theta$.
  2. When $\max_n \lvert a_n \rvert = 0$ (vertical maps $F_n(x, y)$ independent of $x$), the denominator vanishes, whereas any $\theta > 0$ yields strict contraction since $\lvert c_n \rvert + \theta \cdot 0 = \lvert c_n \rvert < 1$.
  Note that line 619 in the proof of Lemma 5.1 uses the strict inequality $\theta < \min(1 - \lvert c_{i_1 \dots i_m} \rvert_\infty) / \max \lvert a_{i_1 \dots i_m} \rvert_\infty$.
- **Lean counterexamples**: `Papers.arxiv_2603_12890.Benchmarks.erratum_univariate_equality_not_contracting` and `Papers.arxiv_2603_12890.Benchmarks.erratum_product_equality_not_contracting` construct explicit IFSs on $[0, 2]$ and $[0, 2]^2$ satisfying all standing hypotheses of Lemma `contlm` and Lemma 5.1 with $c_n = 1/2$, $\lvert a_n \rvert = 1/4$, $\lvert b_n \rvert = 1/2$, where the equality formula gives $\theta = 2$ and the $0$-branch map is an isometry along $((0, 0), (2, 0))$ (hence not `ContractingWith r` for any $r < 1$).
- **Amended formalization**: `isHyperbolicIFSWith_univariateWeightedW` (`Papers.arxiv_2603_12890.UnivariateNonlinearFIF`) and `isHyperbolicIFSWith_prodWeightedW` / `isHyperbolicIFSWith_prodWeightedW_inf` (`Papers.arxiv_2603_12890.ProductSetup`) establish hyperbolicity for any $\theta > 0$ satisfying $\lvert c \rvert + \theta \lvert a \rvert < 1$, accompanied by helper lemmas `univariate_skew_bound_of_lt_div`, `univariate_skew_bound_of_max_eq_zero`, `exists_univariate_skew_weight`, `prod_skew_bound_of_lt_div`, `prod_skew_bound_of_max_eq_zero`, and `exists_prod_skew_weight` covering both $\max \lvert a \rvert > 0$ and $\max \lvert a \rvert = 0$.

### 2. Open Set Condition Converse on Non-Product Open Sets in Theorem `osc`

- **Source location**: `arXiv:2603.12890v1`, `Product_fractal_Dimension.tex`, Section 3, Theorem `osc` (lines 405–426).
- **Note**: Theorem `osc` states an equivalence between the Open Set Condition (OSC) on all coordinate IFSs $\{(X_k; w_{k i_k})\}$ and OSC on the product IFS $\{(X; T_{i_1 \dots i_m})\}$. While the forward implication holds via $V = \prod_{k=1}^m V_k$, in the proof of the converse (lines 420–425) an arbitrary open witness $U \subseteq \prod_{k=1}^m X_k$ for the product IFS need not be a Cartesian product set, so $T_0(U) \subseteq U$ does not imply $\prod_{k=1}^m W_k(\pi_k(U)) \subseteq U$ and disjointness of $T_{l_1 \dots i_k \dots l_m}(U)$ and $T_{l_1 \dots j_k \dots l_m}(U)$ does not imply $w_{k i_k}(\pi_k(U)) \cap w_{k j_k}(\pi_k(U)) = \emptyset$.
- **Lean counterexample**: `Papers.arxiv_2603_12890.exists_nonProduct_osc_openSet_prodIFSMap` (`Papers.arxiv_2603_12890.ProductHomogeneousAttractor`) constructs a two-factor Cantor product IFS `tiltedOscProdW` on $\mathbb{R} \times \mathbb{R}$ that satisfies the Open Set Condition via the tilted open parallelogram $U = \{(x, y) : 0 < x < 1 \;\wedge\; 0 < y + \frac{1}{4} x < \frac{5}{4}\}$, whereas $U$ does not decompose as any Cartesian product $\prod_{k=1}^2 V_k$ (witnessed by $(1/10, 6/5) \in U$ and $(9/10, 1/10) \in U$ with $(9/10, 6/5) \notin U$).
- **Amended formalization**: `satisfiesOSC_prodIFSMap` proves the forward implication unconditionally, and `satisfiesOSC_prodIFSMap_pi_iff` proves the equivalence when the product IFS admits a Cartesian-product open witness $U = \prod_{k=1}^m V_k$.

### 3. Finite-Dimensional Euclidean Similarity Hypotheses in Theorem `dotinha`, Part 2

- **Source location**: `arXiv:2603.12890v1`, `Product_fractal_Dimension.tex`, Section 4, Theorem `dotinha`, Part 2 (lines 501–508).
- **Note**: Theorem `dotinha`, Part 2 states the upper box-counting dimension inequality
  $$\overline{\dim}_B F_C \le \sum_{k=1}^m \max\{\overline{\dim}_B F_k, \overline{\dim}_B C_k\}$$
  for inhomogeneous attractors on general complete metric spaces $X_k$ under pairwise disjointness of the product branches $\{T_{i_1 \dots i_m}(F_C)\}$, omitting the finite-dimensional Euclidean similarity assumptions under which the coordinate formula $\overline{\dim}_B F_{C_k} = \max\{\overline{\dim}_B F_k, \overline{\dim}_B C_k\}$ (Theorem `doinhomoprsets`, Part 2, line 246) holds. Without finite-dimensional Euclidean similarity structure, the inequality can fail even for $m = 1$.
- **Lean counterexample**: `Papers.arxiv_2603_12890.erratum_inhom_upperBoxDim_l2_counterexample` (`Papers.arxiv_2603_12890.InhomogeneousBoxCounterexample`) constructs a contractive IFS $(f_0, f_1)$ with singleton condensation set $C = \{e_0\}$ on the Hilbert sequence space $\ell^2(\mathbb{N})$ whose branches $\{C, f_0(F_C), f_1(F_C)\}$ are pairwise disjoint and satisfy $\max\{\overline{\dim}_B F_\emptyset, \overline{\dim}_B C\} \le 1/2$, while $\overline{\dim}_B F_C \ge 1$.
- **Amended formalization**: `upperBoxDim_prodInhomAttractor_le_sum` (`Papers.arxiv_2603_12890.ProductInhomogeneousAttractor`) proves the upper box dimension bound on finite-dimensional Euclidean spaces $\mathbb{R}^{M_k}$ for contracting similarities with pairwise disjoint product branches.

### 4. Right-Endpoint Index in Grid-Vertex Verification of Theorem `graphofcpf`

- **Source location**: `arXiv:2603.12890v1`, `Product_fractal_Dimension.tex`, Section 5, proof of Theorem `graphofcpf` (line 707).
- **Note**: To verify $(T \mathbf{f})(x_{1, i_1}, \dots, x_{m, i_m}) = (y_{1, i_1}, \dots, y_{m, i_m})$ for $1 \le i_k \le N_k$, line 707 writes
  $$(T \mathbf{f})(x_{1, i_1}, \dots, x_{m, i_m}) = \mathbf{F}_{i_1 \dots i_m}\bigl(\mathbf{L}_{i_1 \dots i_m}^{-1}(x_{1, i_1}, \dots, x_{m, i_m}),\, \mathbf{f}(x_{1, 0}, \dots, x_{m, 0})\bigr).$$
  By the endpoint equations $L_{k, i_k}(x_{k, 0}) = x_{k, i_k - 1}$ and $L_{k, i_k}(x_{k, N_k}) = x_{k, i_k}$ (`equ8`, line 522), the inverse at the right endpoint $x_{k, i_k}$ of $I_{k, i_k} = [x_{k, i_k - 1}, x_{k, i_k}]$ is $L_{k, i_k}^{-1}(x_{k, i_k}) = x_{k, N_k}$ (not $x_{k, 0}$), giving $F_{k, i_k}(x_{k, N_k}, y_{k, N_k}) = y_{k, i_k}$; for $i_k = 0$, one uses the $1$-st subinterval $[x_{k, 0}, x_{k, 1}]$ where $L_{k, 1}^{-1}(x_{k, 0}) = x_{k, 0}$ and $F_{k, 1}(x_{k, 0}, y_{k, 0}) = y_{k, 0}$.
- **Amended formalization**: Proved cleanly for all $0 \le i \le N$ and all multi-indices $(i_1, \dots, i_m)$ in `univariateRBOp_node`, `univariateNonlinearFIF_node`, `prodRBOp_gridVertex`, and `pfif_gridVertex`.

## Source & Attribution

- **Title**: *Study of attractors and fractal functions on the product spaces and Dimensional aspects*
- **Author(s)**: Alamgir Hossain
- **Copyright**: Copyright © 2026 Alamgir Hossain (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.12890 (`arXiv:2603.12890v1`); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, lemmas, propositions, theorems, and corollaries across Sections 2–5 of `arXiv:2603.12890v1`:

1. **Section 2 (Preliminaries, Inhomogeneous Attractors, Univariate Nonlinear FIFs, and Product Dimensions)**:
   - Condensation transformations, hyperbolic iterated function systems (IFSs) with condensation, unique inhomogeneous attractors $F_C$, and convergence of iterates $W_C^n(B) \to F_C$ (Theorem `inhomconstrec`).
   - Orbital-set decomposition $F_C = O \cup F_\emptyset$ relating inhomogeneous and homogeneous attractors (Lemma `Rbhia`).
   - General nonlinear univariate fractal interpolation functions (FIFs) on $I \times_\theta \mathbb{R}$, weighted skew-product hyperbolicity (Lemma `contlm`), Read–Bajraktarević fixed-point theory on $C_{y_0, y_N}[I]$, full node interpolation, and graph attractor uniqueness in $\mathcal{K}(I \times \mathbb{R})$ (Theorem `ftoff`).
   - Product Hausdorff, packing, and box dimension inequalities (Theorems `rotpset`, `rbarptset`, and `sslm`, proved in `PaperLib.MeasureTheory.Geometric.ProductDimension` and `PaperLib.Dynamics.IteratedFunctionSystem.SelfSimilarDimension`) and Hausdorff, packing, and upper box dimension formulas for inhomogeneous attractors (Theorem `doinhomoprsets`).
2. **Section 3 (Homogeneous Attractors on Product Spaces and Dimension Bounds)**:
   - Product Hausdorff space $\mathscr{H} = \prod_{k=1}^m \mathscr{H}(X_k)$ with the $\ell^2$ product Hausdorff metric $H_0$, canonical embedding into $\mathscr{H}(X)$, and metric equivalence $\frac{1}{\sqrt{m}} H_0(A, B) \le H'(A, B) \le H_0(A, B)$ (Theorem `evt`).
   - Product IFS maps $T_{i_1 \dots i_m}$, distributive union-product lemmas (Lemma 3.2 and Lemma `pl`), product Hutchinson operator factorization $T_0(B) = \prod_{k=1}^m W_k(B_k)$ (Theorem `rbho`), contractivity in $H_0$ (Theorem `conofpho`), and Cartesian factorization $F = \prod_{k=1}^m F_k$ of the homogeneous product attractor (Theorem `rbtaoifs` and Corollary `corat`), illustrated on the self-affine non-similarity example (`affine exam`).
   - Open Set Condition (OSC) preservation under products, equivalence for product open sets, and an explicit counterexample to the unrestricted converse on non-product open sets (Theorem `osc`).
   - Hausdorff, lower box, and upper box dimension formulas $\dim_H F = \dim_B F = \sum_{k=1}^m s_k$ for self-similar homogeneous product attractors (Theorem 3.7) and the Cartesian square of the middle-third Cantor set (Example `fig2`).
3. **Section 4 (Inhomogeneous Attractors on Product Spaces and Dimension Bounds)**:
   - Product inhomogeneous Hutchinson operator $T_\theta$, contractivity in $H_0$ (Lemma 4.1), and Cartesian and orbital-set factorizations $F_C = \prod_{k=1}^m F_{C_k} = \prod_{k=1}^m (O_k \cup F_k)$ (Theorem `rbiatt`), together with branch images for the inhomogeneous Cantor product (Example 4.1).
   - Equivalence of coordinatewise and product inhomogeneous branch disjointness (Lemma `tdict`), Hausdorff and packing dimension sandwich bounds, and Euclidean upper box dimension upper bound (Theorem `dotinha`), accompanied by an $\ell^2(\mathbb{N})$ counterexample demonstrating necessity of finite-dimensional Euclidean similarity structure in Part 2.
4. **Section 5 (Construction of Fractal Functions on the Product Space)**:
   - Boundary-index selector $\sigma(i, j)$, product domain $I = \prod_{k=1}^m I_k$, product IFS maps $L_{i_1 \dots i_m}$, $F_{i_1 \dots i_m}$, $W_{i_1 \dots i_m}$, boundary-vertex join-up identities, per-branch and global Euclidean Lipschitz bounds, and weighted skew-product hyperbolicity on $I \times_\theta \mathbb{R}^m$ (Lemma 5.1).
   - Product continuous function space $\mathscr{C}$ and interpolation subspace $\mathscr{T}$, norm equivalence $\frac{1}{\sqrt{m}} \|f_1 \times \dots \times f_m\|_0 \le \|f_1 \times \dots \times f_m\|_\infty \le \|f_1 \times \dots \times f_m\|_0$, and completeness of $\mathscr{C}$ and $\mathscr{T}$ (Theorem `rbnonfs`).
   - Product Read–Bajraktarević contraction operator $T : \mathscr{T} \to \mathscr{T}$ with multi-coordinate overlap gluing, Cartesian factorization $T(f_1 \times \dots \times f_m) = (T_1 f_1) \times \dots \times (T_m f_m)$, unique Product Fractal Interpolation Function (PFIF) $f \in C(I, \mathbb{R}^m)$ interpolating all grid vertices, graph attractor uniqueness in $\mathcal{K}(I \times \mathbb{R}^m)$ (Theorem `graphofcpf`), and product factorization $f = f_1 \times \dots \times f_m$ (Corollary `proditerfs`).

Four mathematical discrepancies in `arXiv:2603.12890v1` (strict inequality vs. equality in Lemma `contlm` and Lemma 5.1, the converse of Theorem `osc` on non-product open sets, finite-dimensional Euclidean similarity hypotheses in Theorem `dotinha` Part 2, and the right-endpoint index in Theorem `graphofcpf`) are documented with Lean counterexamples and amended statements in `## Formalization Notes`.

## Module Structure & Source Correspondence

| Module | Source Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2603_12890.InhomogeneousAttractor` | Sections 2.5, 2.6, 2.9 (`inhomconstrec`, `Rbhia`, `doinhomoprsets`) | `condensationOp`, `inhomHutchinsonOp`, `contractingWith_inhomHutchinsonOp`, `inhomAttractor`, `orbitalSet`, `inhomAttractor_eq_orbitalSet_union_homAttractor`, `dimH_inhomAttractor_eq_max`, `packingDim_inhomAttractor_eq_max`, `upperBoxDim_inhomAttractor_eq_max_of_isContractingSimilarity_of_pairwiseDisjoint` |
| `Papers.arxiv_2603_12890.UnivariateNonlinearFIF` | Section 2.7 (`lmaps`, `fnmaps`, `contlm`, `ftoff`) | `univariateW`, `univariateWeightedW`, `isHyperbolicIFSWith_univariateWeightedW`, `univariateInterpSpace`, `univariateRBOp`, `contractingWith_univariateRBOp`, `univariateNonlinearFIF`, `univariateNonlinearFIF_node`, `existsUnique_attractor_univariateW` |
| `Papers.arxiv_2603_12890.ProductHomogeneousAttractor` | Section 3 (`evt`, `rbho`, `conofpho`, `rbtaoifs`, `corat`, `osc`, Theorem 3.7) | `ProdNonemptyCompacts`, `prodHausdorffDist_equiv`, `prodIFSMap`, `prodHutchinsonOp`, `contractingWith_prodHutchinsonOp`, `prodAttractor_eq_pi_attractors`, `isFixedPt_prodHutchinsonOp_iff`, `satisfiesOSC_prodIFSMap`, `satisfiesOSC_prodIFSMap_pi_iff`, `exists_nonProduct_osc_openSet_prodIFSMap`, `dimH_and_boxDim_prodSelfSimilarAttractor`, `cantor_prod_cantor_dim` |
| `Papers.arxiv_2603_12890.ProductInhomogeneousAttractor` | Section 4 (`rbiatt`, `tdict`, `dotinha`) | `prodInhomBranchSet`, `prodInhomHutchinsonOp`, `contractingWith_prodInhomHutchinsonOp`, `prodInhomAttractor`, `prodInhomAttractor_eq_pi`, `prodInhomAttractor_eq_pi_orbital_union`, `pairwise_disjoint_prodInhomBranch_iff`, `dimH_and_packingDim_prodInhomAttractor`, `upperBoxDim_prodInhomAttractor_le_sum` |
| `Papers.arxiv_2603_12890.InhomogeneousBoxCounterexample` | Section 4 (`dotinha`, Part 2) | `L2Nat`, `l2CounterexampleMap`, `pairwise_disjoint_l2Counterexample_branches`, `upperBoxDim_l2Counterexample_attractor_le_half`, `one_le_upperBoxDim_l2Counterexample_inhomAttractor`, `erratum_inhom_upperBoxDim_l2_counterexample` |
| `Papers.arxiv_2603_12890.ProductSetup` | Section 5 (`secpfs`–`rbnonfs`, Lemma 5.1) | `sigmaIdx`, `boundaryFinIdx`, `prodDom`, `prodL`, `prodF`, `prodW`, `prodWeightedW`, `isHyperbolicIFSWith_prodWeightedW`, `isHyperbolicIFSWith_prodWeightedW_inf`, `prodCMap`, `prodCNormZero`, `norm_prodCMap_equiv`, `mathscrC`, `mathscrT`, `completeSpace_mathscrT` |
| `Papers.arxiv_2603_12890.FractalInterpolation` | Section 5 (`graphofcpf`, `Rbop`, `pofrboper`, `proditerfs`) | `prodBox`, `prodLinv`, `prodRBBranch_overlap`, `prodRBOp_adjacent_four_cases`, `prodRBOp`, `prodRBOp_prodCMap`, `prodRBOp_gridVertex`, `contractingWith_prodRBOp`, `pfif`, `pfif_gridVertex`, `pfif_prodL_eq`, `existsUnique_attractor_prodW`, `pfif_eq_prodCMap_univariateNonlinearFIF` |
| `Papers.arxiv_2603_12890.Benchmarks` | Verification & Formalization notes | `benchPFIF`, `benchPFIF_gridVertex`, `bench_isHyperbolicIFSWith`, `erratum_univariate_equality_not_contracting`, `erratum_product_equality_not_contracting` |
| `Papers.arxiv_2603_12890` | Top-level export | Re-exports all eight modules |
