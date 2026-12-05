# Binary Expansion Group Intersection Network (`arXiv:2603.24763v1`)

Lean 4 formalization of Sicheng Zhou and Kai Zhang, *Binary Expansion Group Intersection Network* (`arXiv:2603.24763v1`).

## Formalization Notes

Source: Sicheng Zhou and Kai Zhang, *Binary Expansion Group Intersection Network*, `arXiv:2603.24763v1` (`BEGIN2026.tex`).

None.

## Source & Attribution

- **Title**: *Binary Expansion Group Intersection Network*
- **Author(s)**: Sicheng Zhou, Kai Zhang
- **Copyright**: Copyright © 2026 Sicheng Zhou, Kai Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.24763 (`arXiv:2603.24763v1`, version `v1`); arXiv math.ST (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, theorems, corollaries, and examples in `BEGIN2026.tex` (`arXiv:2603.24763v1`) are formalized and proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms.

Note on total-variation normalization in Theorem 3.1(b): Mathlib's `MeasureTheory.tvDist μ ν` equals $2 \sup_S |\mu(S) - \nu(S)|$, whereas the paper defines $\mathrm{TV}(P, Q) := \sup_S |P(S) - Q(S)|$. Accordingly, the formalization expresses the paper's total variation distance as `(1 / 2 : ℝ) * MeasureTheory.tvDist μ ν`, preserving the exact constant $L_{\mathbf{U}} L_{\mathbf{W}} s^\alpha 2^{2\alpha(1-d)-2}$.

## Module Map

All declarations live in `namespace Papers.arxiv_2603_24763` and are re-exported by `Papers/arxiv_2603_24763.lean`:

- **`Papers.arxiv_2603_24763.HadamardPrism`** (`Papers/arxiv_2603_24763/HadamardPrism.lean`):
  - MSB-first bit-tuple equivalence `bitVecEquiv : (Fin p → Fin 2) ≃ Fin (2 ^ p)` and Sylvester Hadamard character formulas (`sylvesterMatrix_bitVecEquiv_apply`, `sylvesterMatrix_submatrix_finPowSuccSplitEquiv`).
  - Hadamard prism $\eta_p(y) = 2^{-p} H_p \mathrm{diag}(H_p y) H_p$ (`hadamardPrism`), spectral diagonalization (`sylvesterMatrix_mul_hadamardPrism_mul_sylvesterMatrix`), positive-semidefiniteness criterion (`posSemidef_hadamardPrism_iff`), group-circulant entry formula (`hadamardPrism_bitVecEquiv_apply`), and $2 \times 2$ block recursion (`hadamardPrism_stackPowVec`, Equation `(9)`).
  - Symmetry and block-diagonality calculus for real Moore–Penrose pseudoinverses (`isSymm_pinv`, `pinv_fromBlocks_zero`, `pinv_fromBlocks_toBlocks₁₂_eq_zero_iff`) and the Schur–Banachiewicz generalized inverse (`schurBanachiewiczInv`, `isSymm_schurBanachiewiczInv`, `mul_schurBanachiewiczInv_mul_self_of_posSemidef`).
- **`Papers.arxiv_2603_24763.BinaryInteractions`** (`Papers/arxiv_2603_24763/BinaryInteractions.lean`):
  - Binary sign values `binaryVal`, multiplicative interaction monomials `binaryInteraction`, generated multiplicative group `closure_coord_eq_range_binaryInteraction`, power vector `binaryPowerVec` (Equation `(2)`), and Walsh–Hadamard evaluation equivalence `walshEvalEquiv`.
  - Elementary binary conditional independence `BinaryCondIndep` (Definition 2.1), BELIEF sparse conditional-expectation representation (`exists_condExp_comap_binary_eq_sum_powerVec`), and equivalences with sub-$\sigma$-algebra conditional independence (`binaryCondIndep_iff_subsigmaCondIndep`) and Mathlib's `CondIndepFun` (`binaryCondIndep_iff_condIndepFun`).
  - Interaction covariance rank formula `rank_nonconstInteractionCov` (Theorem 2.2): $\mathrm{rank}(\Sigma_{\langle \mathbf{X} \rangle \setminus \{1\}}) = |\mathrm{Supp}(\mathbf{X})| - 1$.
- **`Papers.arxiv_2603_24763.BeginNetwork`** (`Papers/arxiv_2603_24763/BeginNetwork.lean`):
  - Interaction index sets `BeginBIndex s` ($\mathcal{B}$), `BeginLIndex r s` ($\mathcal{L}$), `BeginRIndex s t` ($\mathcal{R}$), `BeginLRObsIndex r s t` ($\mathcal{L} \cup \mathcal{R}$), and `BeginVertex r s t` ($\mathcal{B} \cup \mathcal{L} \cup \mathcal{R}$).
  - Row-space factorization identities `begin_rowspace_factor_left` and `begin_rowspace_factor_right` (Equations `(3)`–`(5)`).
  - Theorem 2.3 (`begin_tfae`): four-way equivalence between $\mathbf{A} \perp\!\!\!\perp \mathbf{C} \mid \mathbf{B}$, sparse conditional-expectation representation (`BeginSparseCondExpRep`), covariance block factorization (`BeginBlockCovFactor`), and block-diagonal generalized Schur complement (`BeginSchurComplementBlockDiag`), allowing arbitrary zero-probability cells.
  - Schur–Banachiewicz generalized inverse `beginPrecisionInv` (Definition 2.4) and Corollary 2.5 (`isSymm_beginPrecisionInv`, `beginCovMatrix_mul_precisionInv_mul_self`, `beginGraph`, `begin_precision_tfae`).
- **`Papers.arxiv_2603_24763.BeginExamples`** (`Papers/arxiv_2603_24763/BeginExamples.lean`):
  - Section 2.2 graphical examples: three binary variables (`example1_three_binary_separates`), binary first-order Markov chains and overlapping $k = 4$ molecule assembly (`IsBinaryMarkovChain`, `card_markovChainBeginVertex`, `example2_markov_molecule_separates`, `example2_chain_four_assembly`), higher-order conditioning sets (`pairwiseProduct3`, `example3_higher_order_cond_separates`), and non-Ising four-cycle global Markov random fields (`fourCycleGraph`, `example4_fourCycle_isGlobalMarkov`, `example4_exists_nonpos_fourCycle_mrf`).
- **`Papers.arxiv_2603_24763.DyadicApprox`** (`Papers/arxiv_2603_24763/DyadicApprox.lean`):
  - Componentwise $d$-bit dyadic quantizer `dyadicQuantize` / `dyadicQuantizeVec`, uniform error bound `abs_dyadicQuantize_sub_le`, nested dyadic filtration `dyadicSigma_mono`, and asymptotic $\sigma$-algebra generation `iSup_dyadicSigma_eq`.
  - Theorem 3.1(a) (`subsigmaCondIndep_of_forall_dyadic`, `condIndepFun_of_forall_dyadic`): exact dyadic conditional independence at every resolution $d \ge 1$ implies population conditional independence $\mathbf{U} \perp\!\!\!\perp \mathbf{W} \mid \mathbf{V}$.
  - Theorem 3.1(b) (`dyadicCondIndepDiscrepancy_le`, `tendsto_dyadicCondIndepDiscrepancy`): explicit $\alpha$-Hölder rate bound $\Delta_d \le L_{\mathbf{U}} L_{\mathbf{W}} s^\alpha 2^{2\alpha(1-d)-2}$ and convergence $\Delta_d \to 0$ as $d \to \infty$.
