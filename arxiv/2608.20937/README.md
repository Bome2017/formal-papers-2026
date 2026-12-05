# A negative exponent range for Audenaert's complementary McCarthy trace inequality (`arXiv:2608.20937v1`)

- **Authors**: Xing Li, Bin Zhou
- **E-print**: [https://arxiv.org/abs/2608.20937](https://arxiv.org/abs/2608.20937) (`arXiv:2608.20937v1`)
- **Namespace**: `Papers.arxiv_2608_20937`

All declarations compile with zero `sorry`s strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), covering every theorem across Sections 1–6 (Lemmas `\label{lem:ando-hiai}`, Theorems `\label{thm:parallel-asym}`, Propositions `\label{prop:positive}`, and `\eqref{eq:scalar-expansion}`).

## Source & Attribution

- **Title**: A negative exponent range for Audenaert's complementary McCarthy trace inequality
- **Author(s)**: Xing Li, Bin Zhou
- **Copyright**: Copyright (c) 2026 Xing Li, Bin Zhou (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2608.20937 (`arXiv:2608.20937v1`)
- **Source Paper License**: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/; full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided without warranties of any kind (Section 5 of CC BY 4.0; https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source e-print; mathematical statements and proofs were translated and formalized in Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- `Papers/arxiv_2608_20937.lean`: Top-level public export module re-exporting all four paper modules.
- `Papers/arxiv_2608_20937/Preliminaries.lean` — Section 2:
  - Kubo–Ando weighted and symmetric harmonic–geometric–arithmetic mean chains (`weightedHarmonicMean` aliasing `Matrix.weightedHarmonicMean`, `harmonicMean`, `weightedMeanChain`, `symmetricMeanChain`, `\eqref{eq:weighted-mean-chain}`, `\eqref{eq:mean-chain}`).
  - Ando–Hiai exact product log-majorization (prefix-product inequalities and exact determinant/full-product equality) and Schatten trace bounds (`andoHiai_weighted_matrix_logMajorization`, `andoHiai_weighted_logMajorization`, `trace_weightedGeometricMean_rpow_le`, `trace_geometricMean_rpow_le`, Lemma `\label{lem:ando-hiai}`).
  - Loewner order trace monotonicity and equality characterization (`re_trace_rpow_le_of_le`, `trace_rpow_le_of_le`, `eq_of_le_of_re_trace_rpow_eq`, `eq_of_le_of_trace_rpow_eq`, Lemma `\label{lem:trace-monotone}`).
  - Finite-dimensional Schatten Hölder inequalities in the full range `p, q, r > 0` (`schattenNorm_mul_le`, `schattenNorm_rpow_mul_rpow_le`, `schattenNorm_sqrt_mul_sqrt_le`, Lemma `\label{lem:holder}`).
  - Audenaert's norm-compression inequalities for positive semidefinite `2 × 2` block matrices in both regimes `p ≥ 2` and `1 ≤ p ≤ 2` (`audenaert_norm_compression_two_le`, `audenaert_norm_compression_le_two`, Lemma `\label{lem:compression}`).
- `Papers/arxiv_2608_20937/ParallelSumAndNegative.lean` — Sections 3 and 4:
  - Asymmetric parallel-sum power-trace inequality (`asymWeight`, `parallelSum_asym_trace_rpow_le`, `parallelSum_asym_trace_rpow_le_scalar`, Theorem `\label{thm:parallel-asym}`).
  - Symmetric parallel-sum power-trace inequality and coefficient optimality (`parallelSum_trace_rpow_le`, `parallelSum_trace_rpow_le_scalar`, `parallelSum_trace_rpow_coeff_optimal`, Theorem `\label{thm:parallel}`).
  - Complementary McCarthy trace inequality for all negative exponents `q < 0` (`complementary_mccarthy_negative`, `complementary_mccarthy_negative_scalar`, Theorem `\label{thm:negative}` and Theorem `\label{thm:main}`(i)).
- `Papers/arxiv_2608_20937/PositiveRangeAndMain.lean` — Section 1 and Section 5:
  - Positive exponent complementary McCarthy trace inequality for positive semidefinite matrices and `q ≥ 2` (`complementary_mccarthy_positive`, `complementary_mccarthy_positive_scalar`, Proposition `\label{prop:positive}` and Theorem `\label{thm:main}`(ii)).
  - Combined main theorem packaging both `q < 0` and `q ≥ 2` (`complementary_mccarthy_main`, `complementary_mccarthy_main_scalar`, Theorem `\label{thm:main}`), plus a non-commuting `2 × 2` positive-definite witness (`exists_noncommuting_posDef_fin_two`).
- `Papers/arxiv_2608_20937/EqualityAndSharpness.lean` — Section 6:
  - Equality characterization (`A = B`) in the negative exponent range (`complementary_mccarthy_negative_eq_iff`, `complementary_mccarthy_negative_eq_iff_scalar`, Proposition `\label{prop:equality-negative}`).
  - Diagonal normalization and coefficient sharpness on both negative and positive sides (`complementary_mccarthy_diag_eq`, `complementary_mccarthy_negative_coeff_sharp`, `complementary_mccarthy_positive_coeff_sharp`).
  - Scalar normalization, homogeneity, and fourth-order hyperbolic Taylor expansion (`scalarNormalization`, `scalarNormalization_homog`, `scalarNormalization_exp_eq`, `scalarNormalization_exp_isBigO`, `scalarNormalization_quadCoeff_neg_of_neg`, `scalarNormalization_quadCoeff_eq_zero_at_two`, `scalarNormalization_quadCoeff_pos_of_gt_two`, `scalarNormalization_quadCoeff_nonneg_of_two_le`, `\eqref{eq:scalar-normalization}`, `\eqref{eq:scalar-expansion}`).
- Supporting reusable `PaperLib` modules:
  - `PaperLib/Analysis/Matrix/Heinz.lean`: Canonical weighted harmonic mean `Matrix.weightedHarmonicMean` and harmonic–geometric–arithmetic inequalities.
  - `PaperLib/Analysis/Matrix/ProductLogMajorization.lean`: Ando–Hiai product log-majorization, Schatten–Hölder power-trace bounds, Cordes' norm inequality, and Araki–Lieb–Thirring log-majorization under standard Lean axioms.
  - `PaperLib/Analysis/Matrix/BlockNormCompression.lean`: Audenaert's `2 × 2` positive semidefinite block Schatten norm-compression inequalities (`1 ≤ p ≤ 2` and `p ≥ 2`), power-trace corollaries, `p = 1` / `p = 2` endpoint identities, and indefiniteness sharpness witnesses, all proved under standard Lean axioms.

## Mathematical Scope & External Pillars

Every numbered definition, lemma, proposition, and theorem in `arXiv:2608.20937v1` (Sections 1–6; Section 7 is a prose conclusion restating the main results) is formalized over general finite-dimensional matrices `Matrix n n 𝕜` (`[RCLike 𝕜] [Fintype n] [DecidableEq n]`), using continuous functional calculus matrix powers `CFC.rpow` and Schatten quasinorms `Matrix.schattenNorm`, all proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

None.
