# Sparse Copositive Polynomial Optimization

Lean 4 formalization of Suhan Zhong, Jinling Zhou, Jiawang Nie, and Xindong Tang, *Sparse Copositive Polynomial Optimization* (`arXiv:2604.00180v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Formalization Notes

- **Notation clarification in Section 3 (`SpaCop_arXiv_1st.tex`, line 748)**: Following the flat-truncation condition, the display writes $u^{(i,j)} \in K$ for the clique support atoms of $y_{\Delta_i}^*|_{2t}$, whereas the preceding sentence (line 742) states that $y_{\Delta_i}^*|_{2t}$ admits a finitely atomic measure supported in $\mathbb{R}_+^{\Delta_i}$ (and the proof of Theorem 3.4 uses only nonnegativity $u^{(i,j)} \in \mathbb{R}_+^{\Delta_i}$). In `Papers/arxiv-2604.00180/MultiPointExtraction.lean` (`IsAtomicSupportedOnNonnegOrthant`), the atom support condition is stated faithfully on $\mathbb{R}_+^{\Delta_i}$.

## Source & Attribution

- **Title**: *Sparse Copositive Polynomial Optimization*
- **Author(s)**: Suhan Zhong, Jinling Zhou, Jiawang Nie, Xindong Tang
- **Copyright**: Copyright © 2026 Suhan Zhong, Jinling Zhou, Jiawang Nie, Xindong Tang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.00180 (`arXiv:2604.00180v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, lemmas, propositions, theorems, and algebraic/counterexample witnesses in Sections 1–5 of `arXiv:2604.00180v1` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2604_00180`. Floating-point SDP solver runtimes and numerical approximations reported in MATLAB (`Yalmip`/`Mosek`/`fmincon`) tables in Section 5 (Examples 5.1, 5.3, 5.4, 5.5, 5.6, and 5.7) are empirical benchmarks rather than formal theorems, while the algebraic cop-SOS-convexity verification in Example 5.2 and the copositive tensor simplex reformulation in Section 5 are formally proved.

## Module Map

- [`Papers/arxiv-2604.00180.lean`](Papers/arxiv_2604_00180/): top-level export module importing all four paper modules.
- [`Papers/arxiv-2604.00180/Problem.lean`](Papers/arxiv_2604_00180/Problem.lean):
  - Section 1 (`eq:spa_pop`, `eq:setK`, `sparcop:conic`, `cone:Cnd`): `IsCliqueCover`, `SparseCopositiveProblem`, `objective`, `IsFeasible`, `feasibleSet`, `IsStrictlyFeasible`, `optVal`, `optRealVal`, `IsMinimizer`, `conicPolySet`, `conic_reformulation`.
  - Section 2.2 (`Qmod[x]_{spa, 2k}`, `trun:2k0`, `eq:bilinear`, `dual:QM:Dti`): `IsSparseQMod`, `isSparseQMod_of_totalDegree_le`, `SparseTms`, `subTms`, `subRiesz`, `truncTms`, `projVec`, `momentMat`, `localizingCoordMat`, `globalRiesz_nonneg_of_isSparseQMod`.
  - Section 3 (`map:pi`, `eq:g`, `eq:spcopmom`, `eq:spcopsos`, `bd:mom-sos`): `IsMomentFeasible`, `momentOptVal`, `IsMomentMinimizer`, `lagrangePoly`, `IsSOSFeasible`, `sosOptVal`, `IsSOSMaximizer`, `IsSOSTight`, `IsMomentTight`, `IsHierarchyTight`, `sosFeasible_le_evalTms`, `sosOptVal_le_momentOptVal`, `pointEvalSparseTms_isMomentFeasible`, `momentOptVal_le_optVal`.
- [`Papers/arxiv-2604.00180/TightnessChar.lean`](Papers/arxiv_2604_00180/TightnessChar.lean):
  - Section 3, Theorem 3.1 (`thm:tight:char`, `eq:pfdecomp`, `eq:tight_not_attain`): `sosOptVal_le_optVal`, `sos_tight_attained_iff_exists_decomp`, `optVal_attained_iff_exists_common_zero`, `isSOSTight_iff_forall_eps`.
  - Section 3, Theorem 3.2 (`thm:rank1_tight`): `isMomentTight_and_isMinimizer_of_rank_eq_one`, `isMomentTight_and_isMinimizer_of_rank_le_one`.
  - Section 3, Example 3.3: `example33Problem`, `example33_sos_feasible`, `example33_isMinimizer_and_tight`.
- [`Papers/arxiv-2604.00180/MultiPointExtraction.lean`](Papers/arxiv_2604_00180/MultiPointExtraction.lean):
  - Section 3 (`FT:t-1`, `eq:y_delta_decomp`): `IsAtomicSupportedOnNonnegOrthant`, `isAtomicSupportedOnNonnegOrthant_of_isFlatMomentMatrix`.
  - Section 3, Theorem 3.4 (`thm:multipoints`): `isMomentTight_and_isMinimizer_of_atomicDecomp`.
  - Section 3, Remark 3.5 counterexample: `remark35Problem`, `remark35_counterexample`.
  - Section 3, Example 3.6 (`ex:theorem_illustration_n4`): `example36Problem`, `example36_minimizers_and_tight`.
- [`Papers/arxiv-2604.00180/CopSOSConvexTightness.lean`](Papers/arxiv_2604_00180/CopSOSConvexTightness.lean):
  - Section 4, Theorem 4.1 (`eq:KKTcondi`, `thm:gen-cvx`, `eq:tightness_assump`): `IsKKTPoint`, `exists_kkt_of_isMinimizer`, `exists_kkt_and_poly_decomp_of_convexOn_of_isMinimizer`.
  - Section 4, Definition 4.2 & Lemma 4.3 (`def:cop-SOS`, `lm:jensen_copositive`): `IsCopSOSConcave`, `isCopSOSConvex_eval_projVec_le_subRiesz` (building on `Optimization.SumOfSquares.IsCopSOSConvex` in `PaperLib/Optimization/SumOfSquares/CopSOSConvex.lean`).
  - Section 4, Theorem 4.4 (`thm:cop-sos-cvx`): `isMomentTight_and_isMinimizer_of_copSOSConvex`, `sosOptVal_eq_momentOptVal_of_isStrictlyFeasible`, `isSOSTight_and_mem_sparseQMod_initOrder_of_copSOSConvex`.
  - Section 5, Example 5.2 (`ex:odd_degree_8`) & copositive tensors (`eq:Apoly`–`eq:tensorcop`): `example52Problem`, `example52_isCopSOSConvex`, `IsCopositiveForm`, `tensorPoly`, `IsCopositiveTensor`, `simplexProblem`, `isCopositiveForm_iff_simplexProblem_optVal_nonneg`.
