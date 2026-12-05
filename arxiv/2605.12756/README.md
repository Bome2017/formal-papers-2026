# Uncovering Symmetry Transfer in Large Language Models via Layer-Peeled Optimization

Lean 4 formalization of the mathematical theory in *Uncovering Symmetry Transfer in Large Language
Models via Layer-Peeled Optimization* by Zhehang Du, Hangfeng He, and Weijie Su
(`arXiv:2605.12756v1`). All declarations reside in `namespace Papers.arxiv_2605_12756`.

In `arXiv:2605.12756v1`, the measure-zero boundary case of Theorems 2, 3, 4, and 6 at the
exact realizability threshold $\sqrt{E_W E_H} = \|Z_0\|_*$ with strictly positive nonuniform
target entries is formally diagnosed and repaired in Lean 4
(with boundary-threshold counterexamples
`Papers.arxiv_2605_12756.boundary_threshold_counterexample_fin2`,
`Papers.arxiv_2605_12756.single_block_boundary_counterexample_fin2`, and literal boundary negations
`Papers.arxiv_2605_12756.not_thm_single_block_perm_literal`,
`Papers.arxiv_2605_12756.not_thm_embedding_products_structure_literal`,
`Papers.arxiv_2605_12756.not_thm_2_transitive_optimal_embeddings_literal`, and
`Papers.arxiv_2605_12756.not_thm_2_transitive_multiblock_literal`; see `## Formalization Notes`
and `## Boundary-Threshold Repairs`). All sound definitions, auxiliary lemmas, Theorem 1,
Theorem 5, Section 7 composite-symmetry SDP block-structure results, and sharp repaired versions of
Theorems 2, 3, 4, and 6 (adding the non-realizability / active-constraint hypotheses) are
formalized with zero `sorry` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source & Attribution

- **Title**: *Uncovering Symmetry Transfer in Large Language Models via Layer-Peeled Optimization*
- **Author(s)**: Zhehang Du, Hangfeng He, Weijie Su
- **Copyright**: Copyright © 2026 Zhehang Du, Hangfeng He, Weijie Su (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.12756 (`arXiv:2605.12756v1`); arXiv math.OC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

### Exact Realizability Threshold $\sqrt{E_W E_H} = \|Z_0\|_*$ in Theorems 2, 3, 4, and 6

#### Source Locations (`arXiv:2605.12756v1`)

- **Theorem 2 (`thm:single_block_perm`)**: `main.tex:465-487`
  (with Step 3 of the proof at `main.tex:585-609`, differentiating
  $-\sqrt{E_W E_H}\,\gamma(\boldsymbol{\alpha})$ at `main.tex:599-605`).
- **Theorem 3 (`thm:embedding_products_structure`)**:
  `main.tex:923-932` (proof at `main.tex:934-971`).
- **Theorem 4 (`thm:2_transitive_optimal_embeddings`)**:
  `main.tex:981-1012` (proof at `main.tex:1466-1488`, explicitly
  assuming $\boldsymbol{\alpha} \neq \boldsymbol{y}$ at `main.tex:1474`).
- **Theorem 6 (`thm:2_transitive_multiblock`)**:
  `main.tex:1075-1121` (proof at `main.tex:1489-1611`; note also
  that the statement of Theorem 6 omits citing Assumption 1 while invoking active constraints and
  nonzero factor norms at `main.tex:1538-1539`).

#### Mathematical Explanation

Let $\boldsymbol{y} \in \Delta^{m-1}$ be a nonuniform probability distribution whose entries are
all strictly positive ($y_i > 0$ for all $i = 1, \dots, m$), and let $Y \in \mathbb{R}^{m \times n}$
be its orbit matrix under a finite 2-transitive permutation group $\mathcal{G}$ (such as $S_m$ with
$n = m!$). Let $Z_0 \in \mathbb{R}^{m \times n}$ denote the unique columnwise zero-sum logit matrix
satisfying $\boldsymbol{\sigma}(Z_0) = Y$, obtained by applying the group action to the centered
log-probability vector $v_i = \log y_i - \frac{1}{m}\sum_{r=1}^m \log y_r$.

Consider the exact realizability threshold where $d \ge m$ and the Frobenius budgets satisfy
$$\sqrt{E_W E_H} = \|Z_0\|_* > 0.$$
At this single threshold value:

1. **Realizability of $Z_0$ (`¬ IsNonRealizable`)**: Because $\mathrm{rank}(Z_0) \le m \le d$ and
   $\|Z_0\|_* = \sqrt{E_W E_H}$, balanced SVD factorization
   (`exists_feasiblePair_of_nuclearNorm_le_of_le_rows` in `FactorConstruction.lean`) constructs a
   feasible pair $(W_0, H_0)$ satisfying $\|W_0\|_F^2 \le E_W$, $\|H_0\|_F^2 \le E_H$, and
   $W_0 H_0 = Z_0$, so $\boldsymbol{\sigma}(W_0 H_0) = Y$.
2. **Assumption 1 (`HasActiveConstraints`) holds**: By columnwise softmax shift-invariance
   (`softmaxCols_eq_iff` and `softmax_eq_softmax_iff` in `Defs.lean`, alongside
   `eq_add_const_of_sum_ceSoftmaxFun_eq` in `SoftmaxConvexity.lean`) and the strict nuclear-norm
   shift inequality via Weyl's inequality (`lem:weyl_inequality`, `main.tex:1866-1877`; cf.
   Theorem 1 Step 3 at `main.tex:354-370` and `nuclearNorm_lt_nuclearNorm_add_const_vecMulVec` in
   `NuclearAndWeyl.lean`), any logit matrix $Z \neq Z_0$ with $\boldsymbol{\sigma}(Z) = Y$ has
   $\|Z\|_* > \|Z_0\|_* = \sqrt{E_W E_H}$ and is infeasible. Meanwhile, every global minimizer
   $(W^*, H^*)$ must attain the global entropy lower bound, forcing
   $\boldsymbol{\sigma}(W^* H^*) = Y$ and hence $W^* H^* = Z_0$; thus
   $\|W^*\|_F \|H^*\|_F \ge \|Z_0\|_* = \sqrt{E_W E_H}$ forces $\|W^*\|_F^2 = E_W$ and
   $\|H^*\|_F^2 = E_H$ at every global minimizer.
3. **The closed $\boldsymbol{\alpha}$-system has no solution and $\gamma = 0$**: In Step 3 of the
   proof (`main.tex:599-605`), differentiating $-\sqrt{E_W E_H}\,\gamma(\boldsymbol{\alpha})$ uses
   $\nabla_{\boldsymbol{\alpha}} \|\boldsymbol{\alpha} - \boldsymbol{y}\|_2 =
   (\boldsymbol{\alpha} - \boldsymbol{y}) / \|\boldsymbol{\alpha} - \boldsymbol{y}\|_2$, which
   implicitly assumes $\boldsymbol{\alpha}^* \neq \boldsymbol{y}$. At $\sqrt{E_W E_H} = \|Z_0\|_*$,
   the dual functional $\phi(\boldsymbol{\alpha})$ achieves its unique maximum on $\Delta^{m-1}$ at
   the non-differentiable kink $\boldsymbol{\alpha}^* = \boldsymbol{y}$. Consequently:
   - No vector $\boldsymbol{\alpha} \in \Delta^{m-1}$ (even allowing an arbitrary multiplier
     $k \in \mathbb{R}$ when $\boldsymbol{\alpha} = \boldsymbol{y}$) satisfies
     $k(\alpha_i - y_i) + \log \alpha_i = \frac{1}{m}\sum_{r=1}^m \log \alpha_r$, because at
     $\boldsymbol{\alpha} = \boldsymbol{y}$ this requires $\log y_i$ to be constant across $i$,
     contradicting nonuniformity of $\boldsymbol{y}$, whereas any solution would maximize $\phi$ and
     hence equal $\boldsymbol{y}$.
   - At $\boldsymbol{\alpha}^* = \boldsymbol{y}$, $C = A - Y = 0$ has $\mathrm{rank}(C) = 0 \neq m - 1$
     and $\gamma = 0$, while every global minimizer satisfies $W^* H^* = Z_0 \neq 0$ and
     $(H^*)^\top H^* \neq 0$, so $W^* H^* = -k C$ and
     $(H^*)^\top H^* = \frac{E_H}{(m-1)\gamma^2} C^\top C$ cannot hold for any scalars.

#### Concrete Counterexample and Interior Non-Vacuity Witness in Lean 4

For $m = 2$, $d = 2$, $\mathcal{G} = S_2$, $\boldsymbol{y}_0 = (3/4, 1/4)^\top$, and
$E_W = E_H = \log 3 = \|Z_0\|_*$:

- `Papers.arxiv_2605_12756.not_thm_single_block_perm_literal`,
  `Papers.arxiv_2605_12756.not_thm_embedding_products_structure_literal`,
  `Papers.arxiv_2605_12756.not_thm_2_transitive_optimal_embeddings_literal`, and
  `Papers.arxiv_2605_12756.not_thm_2_transitive_multiblock_literal`
  (`Papers/arxiv_2605_12756/BoundaryCounterexample.lean`) formally witness that the literal
  universal statements of Theorems 2, 3, 4, and 6 fail at the exact realizability threshold when
  only `HasActiveConstraints` (or neither `HasActiveConstraints` nor `IsNonRealizable` in Theorem 6)
  is assumed.
- `Papers.arxiv_2605_12756.boundary_threshold_counterexample_fin2`
  (`Papers/arxiv_2605_12756/BoundaryCounterexample.lean`) and
  `Papers.arxiv_2605_12756.single_block_boundary_counterexample_fin2`
  (`Papers/arxiv_2605_12756/TwoTransitiveSymmetry.lean`) prove under standard Lean axioms that all
  standing assumptions together with `HasActiveConstraints` hold simultaneously, while `Y` is
  realizable (`¬ IsNonRealizable`), $\boldsymbol{y}_0$ uniquely maximizes $\phi$, the closed
  $\boldsymbol{\alpha}$-system (`IsSingleAlphaSystemSol` and `IsAlphaSystemSol`, as well as the
  division-free system with arbitrary $k \in \mathbb{R}$) admits no solution, $C = 0$ has rank
  $0 \neq 1$, and every global minimizer satisfies $W^* H^* \neq -k C$ and
  $(H^*)^\top H^* \neq c C^\top C$ for all $k, c \in \mathbb{R}$.
- `Papers.arxiv_2605_12756.strictly_positive_nonrealizable_witness_fin2`
  (`Papers/arxiv_2605_12756/BoundaryCounterexample.lean`) proves for the same strictly positive
  distribution $\boldsymbol{y}_0 = (3/4, 1/4)^\top$ at budget $E_1 = (\log 3)/2$ that both
  `IsNonRealizable` and `HasActiveConstraints` hold simultaneously and the closed
  $\boldsymbol{\alpha}$-system admits a unique interior solution $\boldsymbol{\alpha}^* \neq \boldsymbol{y}_0$.

#### Sharp Hypothesis Repair

Replacing `HasActiveConstraints` with `0 < E_W`, `0 < E_H`, and `IsNonRealizable Y E_W E_H d`
(meaning no feasible pair $(W, H)$ satisfies $\boldsymbol{\sigma}(W H) = Y$, which holds whenever
some entry of $Y$ is zero or $\sqrt{E_W E_H} < \|Z_0\|_*$) strictly implies `HasActiveConstraints`
(`hasActiveConstraints_of_isNonRealizable` in `FactorConstruction.lean`) and is both necessary and
sufficient for the closed $\boldsymbol{\alpha}$-system to admit a solution:

- `Papers.arxiv_2605_12756.isNonRealizable_iff_exists_isSingleAlphaSystemSol` (`TwoTransitiveSymmetry.lean`)
- `Papers.arxiv_2605_12756.isNonRealizable_iff_exists_isAlphaSystemSol` (`TwoTransitiveAlpha.lean`)

Under this sharp condition, Theorems 2, 3, 4, and 6 are proved in full generality as
`optimal_embeddings_symmetric`, `embedding_products_structure_symmetric`,
`optimal_embeddings_two_transitive` (`TwoTransitiveSymmetry.lean`), and
`optimal_embeddings_multi_block_two_transitive` (`MultiBlockTwoTransitive.lean`).

### Multi-Block Cyclic Column Ordering (Theorem 5, `thm:multi_block_cyclic`, `main.tex:1054-1071`)

In `MultiBlockCyclic.lean`, the multi-block cyclic-shift target matrix
$Y = [Y_1 \mid \cdots \mid Y_{n_{\mathrm{blk}}}]$ is formalized with the canonical cyclic column
ordering $(Z_i^*)_{:,j} = \Pi^{j-1} \boldsymbol{z}_i^*$ (`main.tex:1060`) via
`blockCirculantTargetMatrix y` (proved to be a multi-block `Multiplicative (Fin m)`-orbit matrix by
`isMultiBlockGroupOrbit_blockCirculantTargetMatrix`). Theorem 5 is proved for canonical cyclic
column ordering as `optimal_embeddings_multi_block_cyclic` and extended to arbitrary column
permutations in `optimal_embeddings_multi_block_cyclic_permuted` (via
`nuclearNorm_submatrix_id_equiv` and `submatrix_id_equiv_mul_transpose`).

## Boundary-Threshold Repairs

In `arXiv:2605.12756v1` (`main.tex`), the underlying simplex-ETF and orbit conclusions of
Theorems 2, 3, 4, and 6 hold throughout the non-realizable regime, requiring only a boundary repair
at the measure-zero exact realizability threshold $\sqrt{E_W E_H} = \|Z_0\|_*$ when all entries of
a nonuniform target distribution are strictly positive ($y_i > 0$). At that threshold, Assumption 1
(`HasActiveConstraints`) holds while $\boldsymbol{\alpha}^* = \boldsymbol{y}$ ($\gamma = 0$),
$\mathrm{rank}(C) = 0 \neq m - 1$, and the closed $\boldsymbol{\alpha}$-system admits no solution
(see `## Formalization Notes` above):

- **Theorem 2 (`thm:single_block_perm`, `main.tex:465-487`, `arXiv:2605.12756v1`)**:
  boundary case at $\sqrt{E_W E_H} = \|Z_0\|_*$ witnessed by
  `Papers.arxiv_2605_12756.not_thm_single_block_perm_literal` (`BoundaryCounterexample.lean`),
  `Papers.arxiv_2605_12756.boundary_threshold_counterexample_fin2` (`BoundaryCounterexample.lean`), and
  `Papers.arxiv_2605_12756.single_block_boundary_counterexample_fin2` (`TwoTransitiveSymmetry.lean`);
  repaired as `Papers.arxiv_2605_12756.optimal_embeddings_symmetric`.
- **Theorem 3 (`thm:embedding_products_structure`, `main.tex:923-932`, `arXiv:2605.12756v1`)**:
  boundary case witnessed by
  `Papers.arxiv_2605_12756.not_thm_embedding_products_structure_literal` (`BoundaryCounterexample.lean`) and
  `Papers.arxiv_2605_12756.boundary_threshold_counterexample_fin2` (`BoundaryCounterexample.lean`);
  repaired as `Papers.arxiv_2605_12756.embedding_products_structure_symmetric`.
- **Theorem 4 (`thm:2_transitive_optimal_embeddings`, `main.tex:981-1012`, `arXiv:2605.12756v1`)**:
  boundary case witnessed by
  `Papers.arxiv_2605_12756.not_thm_2_transitive_optimal_embeddings_literal` (`BoundaryCounterexample.lean`) and
  `Papers.arxiv_2605_12756.boundary_threshold_counterexample_fin2` (`BoundaryCounterexample.lean`);
  repaired as `Papers.arxiv_2605_12756.optimal_embeddings_two_transitive`.
- **Theorem 6 (`thm:2_transitive_multiblock`, `main.tex:1075-1121`, `arXiv:2605.12756v1`)**:
  boundary case witnessed by
  `Papers.arxiv_2605_12756.not_thm_2_transitive_multiblock_literal` (`BoundaryCounterexample.lean`) and
  `Papers.arxiv_2605_12756.boundary_threshold_counterexample_fin2` (`BoundaryCounterexample.lean`);
  repaired as `Papers.arxiv_2605_12756.optimal_embeddings_multi_block_two_transitive`.

Downstream results not formalized (depend on un-repaired boundary claims): none — the
un-repaired boundary claims are replaced by sharp repaired versions of Theorems 2, 3, 4, and 6
under `IsNonRealizable` (which strictly implies `HasActiveConstraints` via
`hasActiveConstraints_of_isNonRealizable` and is both necessary and sufficient for solvability of
the closed $\boldsymbol{\alpha}$-system via `isNonRealizable_iff_exists_isSingleAlphaSystemSol` and
`isNonRealizable_iff_exists_isAlphaSystemSol`), formalized in full generality.

## Mathematical Scope

This formalization covers the definitions, numbered theorems, auxiliary lemmas, variational
reductions, projection identities, distance metrics, convex/SDP relaxations, and composite-group
extensions in `arXiv:2605.12756v1` (English):

- **Layer-peeled next-token optimization (Sections 1.2, 2–4)**: empirical next-token distribution
  loss aggregation (`empiricalDist`, `sum_crossEntropyLoss_oneHot_eq_mul_empiricalDist`), columnwise
  softmax cross-entropy objective `layerPeeledObj`, Frobenius norm constraints `IsFeasiblePair`,
  compactness and existence of global minimizers `exists_isGlobalMinimizer`, active-constraint
  regime `HasActiveConstraints` (Assumption 1), non-realizability `IsNonRealizable`, circulant
  matrices, general simplex ETFs (`stdSimplexETF`, `IsGeneralSimplexETF`), and single/multi-block
  group-orbit target matrices (`orbitMatrix`, `IsMultiBlockGroupOrbit`, `multiBlockOrbitMatrixFin`).
- **Single-block cyclic-shift symmetry transfer (Section 2, Theorem 1)**: reduction of the
  nonconvex layer-peeled problem on `circulantTargetMatrix y` to a convex DFT `ℓ₁`-constrained
  cross-entropy program, circulant structure of optimal logits `WStar * HStar`, and circulant
  proportionality of `WStar * WStarᵀ` and `HStarᵀ * HStar` (`optimal_embeddings_cyclic`,
  `isGlobalMinimizer_iff_circulant_reduced`, `isGlobalMinimizer_iff_circulant_restricted`).
- **Single-block symmetric and 2-transitive symmetry transfer (Section 3, repaired Theorems 2–4)**:
  variational dual functional `phiMulti`, closed first-order optimality system
  `IsSingleAlphaSystemSol`, rank-`(m - 1)` SVD of `C = A - Y`, characterization of global
  minimizers up to a partial orthogonal matrix `Q`, Gram/logit product formulas, and general
  simplex ETF geometry (`optimal_embeddings_symmetric`, `embedding_products_structure_symmetric`,
  `optimal_embeddings_two_transitive`), together with the idealized `6 × 6` primary-color mix
  context Gram matrix of Section 5.2 (`colorMix_symmetric_fin3_gram_and_witness`).
- **Unifying projection operators (Section 1, Figure 1)**: Moore–Penrose pseudoinverse square-root
  projection `projOperatorW`, projected embeddings `projectedW` and `projectedH`, group
  equivariance of `projectedW`, and shared column-orbit structure of `projectedH` for both cyclic
  and 2-transitive minimizers (`projected_symmetry_cyclic`, `projected_symmetry_two_transitive`).
- **Multi-block cyclic and 2-transitive extensions (Section 4, Theorem 5 and repaired Theorem 6)**:
  multi-block cyclic convex reduction and Gram proportionality
  (`optimal_embeddings_multi_block_cyclic`, `optimal_embeddings_multi_block_cyclic_permuted`) and
  multi-block 2-transitive optimal embeddings, coupled `IsAlphaSystemSol`, KKT stationarity, and
  simplex ETF structure (`optimal_embeddings_multi_block_two_transitive`).
- **Composite group symmetries and SDP relaxation (Section 7)**: semidefinite convex relaxation
  (`sdpBlockMatrix`, `IsSDPFeasible`, `sdpObj`), exact tightness when `n + m ≤ d`, Reynolds group
  averaging (`exists_commutant_isSDPFeasible_le_sdpObj` in `SdpRelaxation`), direct-sum and
  direct-product permutation actions and commutants (`commute_permMatrix_directSum_iff`,
  `commute_permMatrix_directProd_iff` in `CompositeSymmetries`), wreath-product imprimitive
  actions and commutant block decompositions (`commute_permMatrix_wreathProduct_iff`,
  `exists_block_form_of_commute_permMatrix_wreathProduct`), and Section 7 SDP block-structure
  summary theorems (`exists_directSumBlock_isSDPFeasible_le_sdpObj`,
  `exists_directProdBlock_isSDPFeasible_le_sdpObj`, `exists_wreathBlock_isSDPFeasible_le_sdpObj`,
  `exists_wreathFourParamBlock_isSDPFeasible_le_sdpObj` in `WreathSymmetry`).
- **Auxiliary spectral, representation-theoretic, and convexity lemmas (Appendix B, Lemmas 1–11)**
  and **symmetry-departure metrics (Appendix C)**: rectangular von Neumann trace inequality and
  full-SVD equality characterization (Lemma 1, `VonNeumannEquality`), nuclear–Frobenius inequality
  and equality condition (Lemma 2, `NuclearAndWeyl`), strict convexity of softmax cross-entropy on
  the zero-sum subspace (Lemma 3, `SoftmaxConvexity`), Weyl's eigenvalue inequality (Lemma 4,
  `NuclearAndWeyl`), DFT diagonalization of circulants (Lemma 5, `CirculantFourier`), circulant
  and block-circulant SVD factor symmetry (Lemmas 6–7, `CirculantSymmetry`), 2-transitive Gram
  spectrum and softmax orbit rigidity (Lemmas 8–9, `TwoTransitiveSVD`), 2-transitive
  irreducibility and two-orbit commutant form (Lemmas 10–11, `TwoTransitiveRep`), and
  scale-invariant simplex ETF and circulant distance metrics `etfDist` and `circDist` (`Distances`).
- **Empirical LLM experiments (Section 5 and Appendix D)**: Pretrained model weight plots and
  numerical heatmaps on GPT-OSS-20B, Mistral-7B-Instruct-v0.3, and RWKV7-7.2B are empirical
  evaluations rather than mathematical propositions; the theoretical `6 × 6` primary-color mix
  context Gram prediction in Section 5.2 (`main.tex:1192-1205`) and all evaluation metrics in
  Appendix C are formalized.

## Module Overview

| Module | Contents & Main Declarations | Source Reference |
| :--- | :--- | :--- |
| `../arxiv_2605_12756.lean` | Root module re-exporting all 24 formalization modules in `Papers/arxiv_2605_12756/` | Full paper (`arXiv:2605.12756v1`) |
| `Defs.lean` | `IsNonuniformDist`, `crossEntropyLoss`, `softmaxCols`, `softmaxCols_eq_iff`, `softmax_eq_softmax_iff`, `layerPeeledObj`, `IsFeasiblePair`, `IsGlobalMinimizer`, `HasActiveConstraints`, `IsNonRealizable`, `shiftPermMatrix`, `IsCirculantMatrix`, `circulantTargetMatrix` | Sections 1–2 (`eq:intro`, `eq:obj_function_constrained`, `ass:active_constraint`, `eq:cyclic`) |
| `SimplexETF.lean` | `stdSimplexETF`, `IsGeneralSimplexETF`, `isGeneralSimplexETF_iff_exists_isRegularSimplexETF` | Section 3 (`eq:simplex-etf-mstar`) |
| `GroupOrbits.lean` | `permActionVec`, `permMatrix`, `orbitMatrix`, `IsGroupOrbitBlock`, `IsMultiBlockGroupOrbit`, `multiBlockOrbitMatrixFin` | Sections 3–4 (`def:multi_block_group_orbit_Y`) |
| `SoftmaxConvexity.lean` | `zeroSumSubspace`, `ceSoftmaxFun`, `strictConvexOn_zeroSumSubspace_ceSoftmaxFun`, `mul_ceSoftmaxFun_average_le_sum`, `eq_add_const_of_sum_ceSoftmaxFun_eq` | Lemma 3 (`lem:softmax_ce_strict_convexity_V0`), Proof of Theorem 1 (Steps 1 & 4) |
| `RectDiag.lean` | `rectDiag`, `exists_orthogonal_extension`, `isFullSVD_iff_rectDiag` | Lemma 1 (`lem:von_neumann_rectangular`) |
| `NuclearAndWeyl.lean` | `weyl_eigenvalues₀_add_le_sum`, `nuclearNorm_lt_nuclearNorm_add_const_vecMulVec`, `nuclearNorm_mul_le_frobenius`, `nuclearNorm_mul_eq_frobenius_iff`, `exists_compactSVD_of_nuclearNorm_mul_eq_frobenius` | Lemmas 2 & 4 (`lem:nuclear_frobenius_combined`, `lem:weyl_inequality`) & Theorem 1 Step 3 |
| `VonNeumannAux.lean` | `block_orthogonal_submatrix`, `perm_matrix_mul_rectDiag`, `multiset_singularValues_blockDiag_square_top` | Lemma 1 (`lem:von_neumann_rectangular`) |
| `VonNeumannEquality.lean` | `vonNeumann_abs_trace_le`, `vonNeumann_abs_trace_eq_iff` | Lemma 1 (`lem:von_neumann_rectangular`) |
| `SharedSVD.lean` | `exists_shared_svd_of_trace_eq_neg_gamma_mul_nuclearNorm`, `exists_orth_shared_svd_of_trace_eq_neg_gamma_mul_nuclearNorm` | Proof of Theorems 2, 4, 6 (Step 5) |
| `CirculantFourier.lean` | `dftMatrix`, `omegaDiag`, `dftL1Norm`, `dftL1Norm_eq_nuclearNorm_circulant` | Lemma 5 (`lem:fourier_diagonalization_circulant`) |
| `CirculantSymmetry.lean` | `circulantAverage`, `blockCirculantAverage`, `svd_factor_symmetry_compact`, `svd_factor_symmetry_block` | Lemmas 6 & 7 (`lem:svd_factor_symmetry`, `lem:svd_factor_symmetry_block`) |
| `FactorConstruction.lean` | `exists_balanced_factors_of_rank_le`, `exists_feasiblePair_of_nuclearNorm_le_of_le_rows`, `exists_feasiblePair_of_nuclearNorm_lt`, `hasActiveConstraints_of_isNonRealizable` | Section 2 Steps 2–3 (`eq:wh_construction`) |
| `TwoTransitiveRep.lean` | `permRep`, `orbitMat`, `eq_bot_or_eq_top_of_invariant_zeroSumSubspaceC`, `two_orbit_matrix_form`, `exists_zeroSum_orthonormal_cols` | Lemmas 10 & 11 (`lem:irreducibility_2_transitive_action`, `lem:two_orbit_matrix_form`) |
| `TwoTransitiveSVD.lean` | `gram_orbitMat_eq`, `two_transitive_gram_spectrumC`, `exists_compatible_svd_two_transitive`, `orbit_softmax_iff_const`, `eq_const_of_orbit_softmax_factor` | Lemmas 8 & 9 (`lem:2_transitive_svd`, `lem:orbit_S_softmax_2_transitive`) |
| `TwoTransitiveAlpha.lean` | `simplexProd`, `gammaMulti`, `phiMulti`, `IsAlphaSystemSol`, `exists_unique_isAlphaSystemSol_of_isNonRealizable` | Section 3 Step 3 & Section 4 (`eq:phi_def`, `eq:alpha_system_2trans`) |
| `CyclicSymmetry.lean` | `optimal_embeddings_cyclic`, `isGlobalMinimizer_iff_circulant_reduced`, `isGlobalMinimizer_iff_circulant_restricted` | Theorem 1 (`thm:single_block_cyclic`) |
| `MultiBlockCyclic.lean` | `blockCirculantTargetMatrix`, `convex_blockCirculantBall`, `optimal_embeddings_multi_block_cyclic`, `optimal_embeddings_multi_block_cyclic_permuted`, `exists_isGlobalMinimizer_multiBlockCyclic_of_reduced` | Theorem 5 (`thm:multi_block_cyclic`) |
| `MultiBlockTwoTransitive.lean` | `optimal_embeddings_multi_block_two_transitive`, `isGlobalMinimizer_iff_exists_orth_factor_multiBlock`, `products_and_kkt_of_isGlobalMinimizer_multiBlock` | Repaired Theorem 6 (`thm:2_transitive_multiblock`) |
| `BoundaryCounterexample.lean` | `boundary_threshold_counterexample_fin2`, `strictly_positive_nonrealizable_witness_fin2`, `not_thm_single_block_perm_literal`, `not_thm_embedding_products_structure_literal`, `not_thm_2_transitive_optimal_embeddings_literal`, `not_thm_2_transitive_multiblock_literal` | Boundary threshold refutations (see `## Formalization Notes`) |
| `TwoTransitiveSymmetry.lean` | `empiricalDist`, `singularValues_orbitMat_complex`, `IsSingleAlphaSystemSol`, `isNonRealizable_iff_exists_isSingleAlphaSystemSol`, `optimal_embeddings_symmetric`, `embedding_products_structure_symmetric`, `optimal_embeddings_two_transitive`, `single_block_boundary_counterexample_fin2`, `projected_symmetry_cyclic`, `projected_symmetry_two_transitive`, `colorMix_symmetric_fin3_gram_and_witness` | Figure 1, Section 2, repaired Theorems 2–4, Section 5.2, Lemma 8 |
| `Distances.lean` | `bestETFScalar`, `bestETFScalar_unique_of_le`, `etfDist`, `etfDist_eq_zero_iff_of_posSemidef`, `etfDist_mul_transpose_eq_zero_iff`, `circulantProj`, `circulantProj_unique_minimizer`, `circDist`, `circDist_eq_zero_iff` | Appendix C (`def:dis_etf`, `def:circ-distance`) |
| `SdpRelaxation.lean` | `sdpBlockMatrix`, `IsSDPFeasible`, `sdpObj`, `isSDPFeasible_iff_exists_sdpBlockMatrix`, `exists_commutant_isSDPFeasible_le_sdpObj` | Section 7 |
| `CompositeSymmetries.lean` | `directSumBlock`, `commute_permMatrix_directSum_iff`, `vecRowMajor`, `gridBlock`, `commute_permMatrix_directProd_iff` | Sections 7.1–7.2 (`fig:ds1`–`fig:dp3`) |
| `WreathSymmetry.lean` | `wreathBlockPermMatrix`, `wreathBlockDiagMatrix`, `commute_permMatrix_wreathProduct_iff`, `exists_block_form_of_commute_permMatrix_wreathProduct`, `wreathProduct_strict_subcommutant_directProd_fin2`, `exists_directSumBlock_isSDPFeasible_le_sdpObj`, `exists_directProdBlock_isSDPFeasible_le_sdpObj`, `exists_wreathBlock_isSDPFeasible_le_sdpObj`, `exists_wreathFourParamBlock_isSDPFeasible_le_sdpObj`, `sdp_composite_nonvacuous_witness` | Section 7.1–7.3 (`fig:ds1`–`fig:wr2`) |
