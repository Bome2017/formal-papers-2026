# Dimension Bounds for Relative Character Varieties on the Projective Line with Three Punctures $G = GL(r), O(r), Sp(r)$

Lean 4 formalization of Emmett Lennen's preprint `arXiv:2602.16877` (dated 2026-02-18), verified
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external
axioms and zero `sorry`s.

## Formalization Notes

All references below are to the compiled LaTeX source of Emmett Lennen, *Dimension bounds for
relative character varieties on the projective line with three punctures $G = GL(r), O(r), Sp(r)$*,
`arXiv:2602.16877` (dated 2026-02-18). None of the items below affects the truth of the paper's
main theorems (Theorems 2.7/3.4, 2.8, 2.18/4.9, and 2.19).

---

### 1. Index step in Lemma 4.4 (`lem_colqq_qqa`)

- **Location**: `sec/4_quadbound.tex`, lines 86–97.
- **Note**: For a decreasing partition $(\lambda^0, \dots, \lambda^s)$ with $s$ even, the
  displayed formula writes
  $$q - \lambda^0 - \sum_{j=1}^{s/2} \pm (\lambda^j - \lambda^{j+1}),$$
  which pairs consecutive overlapping indices $(\lambda^1, \lambda^2), (\lambda^2, \lambda^3), \dots$
  rather than disjoint adjacent pairs $(\lambda^1, \lambda^2), (\lambda^3, \lambda^4), \dots,
  (\lambda^{s-1}, \lambda^s)$, i.e., $\sum_{j=0}^{s/2 - 1} \pm (\lambda^{2j+1} - \lambda^{2j+2})$.
  The two specializations to $(q, \dots, q, a_1, \dots, a_t)$ in the bullet points immediately
  following use the intended disjoint pairing.
- **Lean counterexample**: `Papers.arxiv_2602_16877.lem_colqq_qqa_source_index_counterexample`
  in `Papers/arxiv_2602_16877/QuadColumn.lean` constructs the valid partition $(10, 9, 8, 5, 1)$
  of $r = 33$ with $q = 10$ ($s = 4$) and proves that $l = 5$ is an achievable linear correction
  not expressible as $10 - 10 - s_0 (9 - 8) - s_1 (8 - 5)$ for $s_0, s_1 \in \{1, -1\}$, while
  $4 = 10 - 10 - (-1)(9 - 8) - (-1)(8 - 5)$ is not achievable.
- **Formalized statement**: `Papers.arxiv_2602_16877.achievableLinCorr_iff_odd_list`,
  `achievableColDim_even_q`, and `achievableColDim_odd_q` in `QuadColumn.lean`.

---

### 2. Rank-20 overlapping example (`ex_overlapping`)

- **Location**: `sec/2_minchar.tex`, lines 217–248 and lines 262–287
  (`pic_overlappingexample_non`).
- **Note**: For the rank-20 triple with columns $(7^m, 7^m, 4^e, 2^e)$, $(10^e, 6^e, 4^e)$,
  and $(6^e, 3^m, 3^m, 3^f, 3^f, 2^e)$, the prose lists $q_2 = 6$, box dimension $\beta = 52$,
  linear correction $l = 2$, and calls the triple numerically MC-minimal. Direct computation gives:
  1. Box dimension $\beta = 20^2 - (2 \cdot 7^2 + 4^2 + 2^2 + 10^2 + 6^2 + 4^2 + 6^2 + 2 \cdot 3^2 + 2 \cdot 3^2 + 2^2) = 54$ (the same value as the rank-17 reduced configuration).
  2. Linear correction $l = 20 - (4 - 2) - (10 - 6 + 4) - (6 - 2 + 3 - 3) = 6$ (also matching the rank-17 reduced configuration).
  3. Consistent with the figure braces and the relation $q_2 = e_2^0 - \mu$ with $\mu = 3$, the second width is $q_2 = 7$.
  4. The triple satisfies the overlapping fitting geometry (`IsOverlappingFitting`), but violates the fourth inequality of numerical MC-minimality (`def_numer_Mcmin_charvar`), since $m_1^0 + e_2^0 + (e_3^0 + f_3^0)/2 = 7 + 10 + (6 + 3)/2 = 43/2 > 20$.
- **Lean counterexamples**: `ex_overlapping_boxDim`, `ex_overlapping_linCorr`,
  `ex_overlapping_not_isNumericallyMCMinimal`, `ex_overlapping_non_boxDim`, and
  `ex_overlapping_non_linCorr` in `Papers/arxiv_2602_16877/QuadOverlap.lean`.
- **Amended witness**: `ex_overlapping_mcMinimal` in `QuadOverlap.lean` provides a nearby
  rank-20 triple with the same parameters $(q_1, e_2^0, e_3^0, \mu, \nu) = (7, 10, 6, 3, 4)$ that
  satisfies all five inequalities of `IsNumericallyMCMinimal` and is strictly overlapping
  (`ex_overlapping_mcMinimal_isNumericallyMCMinimal`,
  `ex_overlapping_mcMinimal_not_nonOverlapping`,
  `ex_overlapping_mcMinimal_isOverlappingFitting`).

---

### 3. Dimension values in the rank-10 quadratic example (`ex_quad_dim`)

- **Location**: `sec/2_minchar.tex`, lines 307–352.
- **Note**: For the two rank-10 configurations with box dimension $\beta = 4$ and linear
  corrections $l = -8$ and $l = 8$ (using $(5^e, 5^e)$ in the first column of the second
  configuration as drawn in Figure `pic_difflincorr`(b), rather than $(5^e, 5^f)$ as printed in
  the prose), the formula $\Delta = \beta - \varepsilon l$ evaluates to $\Delta \in \{12, -4\}$
  for both $\varepsilon = 1$ and $\varepsilon = -1$, rather than $\{-4, 4\}$.
- **Lean verification**: `exQuadDimConfigA_vals` and `exQuadDimConfigB_vals` in
  `Papers/arxiv_2602_16877/QuadColumn.lean`.

---

### 4. Distinguished-part update formula in rank-1 middle convolution

- **Location**: `sec/2_minchar.tex`, lines 404–409 (Subsection `subsec_middleconv`).
- **Note**: The new rank is $r' = r + \delta$, where $\delta = (k - 2)r - \sum_i \delta_i$
  (for $k = 3$, $\delta = r - \sum_i \delta_i$). Line 408 writes the updated distinguished part as
  $\lambda_j(i)' = \lambda_j(i) + \delta_i$, whose parts at puncture $i$ sum to $r + \delta_i$
  rather than $r + \delta$. The intended formula is $\lambda_j(i)' = \lambda_j(i) + \delta$.
- **Lean counterexample**: `Papers.arxiv_2602_16877.erratum_408_distPart_plus_delta_i_ne_newRank`
  in `Papers/arxiv_2602_16877/MiddleConv.lean` exhibits an explicit irreducible rank-2 symplectic
  monodromy triple (`legendreRep`) and quadratic rank-1 kernel (`quadKernel3`) with $\delta_i = 1$
  and $\delta = -1$, proving $r + \delta_i = 3 \neq 1 = r + \delta = \dim MC(\mathcal{F}, L)$.
- **Formalized statement**: `mcTransformAt`, `mcTransform`, and `mcTransform_rank` in
  `MiddleConv.lean`.

---

### 5. Hypothesis placement in Principle 2.21

- **Location**: `sec/2_minchar.tex`, lines 415–417 (Principle 3.4 of Simpson).
- **Note**: The statement reads "Suppose $a_i$ are distinguished eigenvalues for an
  irreducible $r \ge 2$ local system $\mathcal{F}$ of multiplicities $\lambda_i$ at points $t_i$.
  Then $\delta = (k - 2)r - \lambda_1 - \dots - \lambda_k < 0$ and for any rank $1$ middle
  convolution with $\beta^{H_i} = a_i^{-1}$, $\beta^T \neq 1$ and middle convolution is defined."
  An irreducible local system of rank $r \ge 2$ need not satisfy $\delta < 0$ (indeed, MC-minimal
  local systems have $\delta \ge 0$), and when $\delta \ge 0$ one can have $\beta^T = 1$. The
  inequality $\delta < 0$ is an additional hypothesis, which (via Scott's inequality) forces
  $\beta^T = \prod_i a_i \neq 1$ so that rank-1 middle convolution is defined.
- **Lean counterexample**: `Papers.arxiv_2602_16877.erratum_415_irred_defect_nonneg` in
  `Papers/arxiv_2602_16877/MiddleConv.lean` exhibits an explicit irreducible rank-3 triple
  `irredRep3` with eigenvalue $a_i = 1$ of multiplicity $1$ at each puncture, proving
  $\delta = 0 \not< 0$ and $\beta^T = 1$ for every rank-1 kernel with $\beta^{H_i} = 1$.
- **Formalized statement**: `scott_ineq_of_isIrreducible` and `principle_2_21_repaired` in
  `MiddleConv.lean`.

---

### 6. Minor typographical slip in Theorem 4.9 display

- **Location**: `sec/4_quadbound.tex`, line 195.
- **Note**: The equality formula is printed as $r = 3\Delta + 12 = 6d + 36$ (whereas
  Theorem 2.18 in `sec/2_minchar.tex`, line 357 prints the consistent formula
  $r = 3\Delta + 36 = 6d + 36$ for $\Delta = 2d$).
- **Verified statement**: `quadConfig_rank_le_of_dim_ge_four`,
  `quadConfig_rank_eq_iff_of_dim_ge_four`, and `thm_quadthm_config` in
  `Papers/arxiv_2602_16877/QuadCasesB.lean`.

## Source & Attribution

- **Title**: *Dimension bounds for relative character varieties on the projective line with three punctures $G=GL(r), O(r), Sp(r)$*
- **Author(s)**: Emmett Lennen
- **Copyright**: Copyright © 2026 Emmett Lennen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.16877 (`arXiv:2602.16877`); arXiv math.AG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Faithfulness

This formalization covers all five sections of `arXiv:2602.16877` (2026-02-18) under standard
Lean axioms:

- **Combinatorial theory (Sections 2–5)**: Complete formalization of $GL(r)$ and quadratic
  ($O(r)$, $Sp(r)$) configuration data, partition dominance and box-move monotonicity, overlapping
  to non-overlapping reduction, near-quotient reductions, exhaustive case analysis for
  $(n_1, n_2) \in \{(2, 2), (3, 3), (2, 4), (2, 3)\}$, and sharp rank bounds with exact equality
  classifications ($r \le 3\Delta + 6$ for $GL(r)$ and $r \le 6d + 36$ for non-overlapping
  quadratic configurations).
- **Character varieties & Lie-algebra centralizers (Subsections 2.1–2.2)**: Irreducible monodromy
  representations of $\pi_1(\mathbb{P}^1 \setminus \{t_1, \dots, t_k\})$ into $GL(V)$ and
  $G_\varepsilon = B.\mathrm{isometryGroup}$ ($\varepsilon = \pm 1$), conjugacy-class orbit
  dimensions, general `End ℂ V` centralizer dimension via dual Jordan partitions, Kraft–Procesi
  nilpotent skew-adjoint centralizer dimension on Mathlib's `B.skewAdjointSubmodule`,
  Cayley-transform isometry centralizer dimension, Zariski tangent space dimensions of
  $\mathscr{X}^{\mathrm{irred}}$ proved from first principles via Schur's lemma and trace-pairing
  nondegeneracy (Proposition 2.1 / Simpson Prop 2.11, Lemma 2.9 / Simpson Lemma 2.4, and
  Proposition 2.10 / Simpson Prop 2.5), and the character-variety rank bounds $r \le 3d$
  (`thm_GLrbound_charvarversion`, Theorem 2.8) and $r \le 9d + 54$ (`thm_quadthm_charvar`,
  Theorem 2.19). Note that character variety dimensions are formalized via the dimension of the
  Zariski tangent space at an irreducible representation (the smooth locus), and explicit
  irreducible complex witnesses (`irredRep4` in $GL(4)$ with $d = 6$, and `sympRep4` in $Sp(4)$
  with $d = 4$) verify joint non-vacuity of the main theorem hypotheses.
- **Middle convolution (Subsection 2.3)**: Formalized via the Dettweiler–Reiter algebraic
  monodromy realization over $\mathbb{C}$ (rank-1 convolution kernels, spectral partition
  transformation, Scott's inequality and repaired Principle 2.21, dual isomorphism
  $MC(\mathcal{F}, L)^\vee \cong MC(\mathcal{F}^\vee, L^\vee)$ in Proposition 2.22, and
  preservation of quadratic forms). The sheaf-theoretic higher direct image definition
  $R^1 q'_*(j_*(p^{\circ,*} \mathcal{F} \otimes L))$ on the blown-up surface $\overline{X}$ is
  realized through its equivalent monodromy-space construction for rank-1 kernels; accordingly,
  `QuadMonodromyRep.IsRankOneQuadMCMinimal` captures the rank-1 slice of Definition 2.11, whereas
  Theorem 2.19 (`thm_quadthm_charvar`) uses numerical MC-minimality `IsNumericallyMCMinimalRep`
  directly (matching Definition 2.12 and Theorem 2.19 of the paper).

See `## Formalization Notes` for minor discrepancies identified in the source preprint together
with Lean counterexamples and amended statements.

## Module Structure

All declarations live in `namespace Papers.arxiv_2602_16877` and are re-exported by
`Papers/arxiv_2602_16877.lean`.

| Module | Paper Section | Key Formalized Results |
|:--- |:--- |:--- |
| `Defs.lean` | §§2.1, 3 | `GLConfig`, `sumSqParts`, `columnBoxDim`, `listAltSum`, `multisetAltSum`, `nearQuot`, `nearRem` |
| `QuadDefs.lean` | §§2.2, 4 | `QuadColumn`, `QuadConfig`, `quadTotalBoxDim`, `quadTotalLinCorr`, `quadTotalDim`, `IsNumericallyMCMinimal` |
| `GLBound.lean` | §§2.1, 3 | `columnBoxDim_lt_of_strictlyDominates` (Prop 3.2), `prop_mincolconfig` (Prop 3.3), `glConfig_boxDim_eq_zero_iff`, `glConfig_rank_le_of_boxDim_pos` & `glConfig_rank_eq_iff` (Thm 3.4 / Thm 2.7), `ex_gl_dim` (Ex 2.5) |
| `QuadOverlap.lean` | §2.2 | `prop_quadfitsquare` (Prop 2.13), `exists_nonOverlapping_of_isNumericallyMCMinimal`, `overlapping_rank_bound_of_nonOverlapping` (Cor 2.15), `ex_overlapping` (Ex 2.14), `ex_overlapping_non` (Ex 2.16), `ex_overlapping_mcMinimal` |
| `QuadColumn.lean` | §§2.2, 4.1 | `elimM` (Lemma 4.1), `linCorr_bounds` (Lemma 4.2), `achievableColDim_even_q` & `achievableColDim_odd_q` (Lemma 4.4), `exists_quadColumn_le_of_dominates` (Prop 4.5), `quadMinColDim_minimizers` (Prop 4.6), `neg_colDim_imp` (Lemma 4.7), `exQuadDimConfigA`/`B` (Ex 2.17) |
| `QuadReductions.lean` | §4.2 | `exMinCase1`–`exMinCase4`, `IsExMinCase` (Ex 4.8 `ex_mincases`), `lem_q1c1res` (Lemma 4.10), `lem_q2c2res` (Lemma 4.11), `prop_nnpair` (Prop 4.12) |
| `QuadCasesA.lean` | §§5.1–5.3 | `quadCases_two_two` (`(2, 2)`), `quadCases_three_three` (`(3, 3)`), `quadCases_two_four` (`(2, 4)`) |
| `QuadCasesB.lean` | §§4.2, 5.4 | `quadCases_two_three` (`(2, 3)`), `thm_quadthm_config` & `thm_quadthm_config_ordered` (Thm 4.9 / Thm 2.18), `exists_quadConfig_rank_eq` |
| `EndCentralizer.lean` | §2.1 | `endDualJordanPartition`, `finrank_centralizer_eq_sumSqParts_endDualJordanPartition`, `sumSqParts_endDualJordanPartition_le_sum_sq_genEigenspace` (Remark 2.2), `multisetAltSum_conjugate_parts`, `mem_skewAdjointSubmodule_iff`, `bilinSkewCentralizer` |
| `QuadNilpotent.lean` | §2.2 | `two_mul_finrank_bilinSkewCentralizer_nilpotent` (Kraft–Procesi nilpotent skew-adjoint centralizer dimension formula) |
| `QuadCentralizer.lean` | §2.2 | `two_mul_finrank_skewAdjointSubmodule`, `quadColumnOfIsometry`, `two_mul_finrank_isometryLieCentralizer`, `two_mul_isometryOrbitDim` |
| `MiddleConv.lean` | §2.3 | `RankOneConvKernel`, `MonodromyRep`, `MCSpace`, `middleConv` (Def 2.20), `finrank_middleConv`, `scott_ineq_of_isIrreducible`, `principle_2_21_repaired` (Principle 2.21), `mcDualEquiv_equivariant` & `middleConv_isQuadratic` (Prop 2.22) |
| `GLCharVar.lean` | §2.1 | `GLRelCharVar`, `glCharVarTangentSpace`, `prop_dimX` (Prop 2.1), `lem_glrfitsquareproperty` (Lemma 2.4), `eq_dim_charvar`, `thm_GLrbound_charvarversion` (Thm 2.8), `irredRep4_witness` |
| `QuadCharVar.lean` | §2.2 | `QuadRelCharVar`, `quadCharVarTangentSpace`, `finrank_quadCharVarTangentSpace` (Lemma 2.9), `prop_2_5_simpson` (Prop 2.10), `eq_Deltaquadratic`, `IsRankOneQuadMCMinimal`, `IsNumericallyMCMinimalRep` (Def 2.12), `thm_quadthm_charvar` (Thm 2.19), `sympRep4_witness` |

## Building

```bash
lake build
```
