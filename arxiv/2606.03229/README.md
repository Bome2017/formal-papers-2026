# An Analogue of the Gauss–Kuzmin Problem for Continued $A_2$-Fractions

## Formalization Notes

The following small-index ($n \in \{0, 1\}$) boundary discrepancies occur in the compiled TeX source `PMR_2026.tex` (`arXiv:2606.03229v1`). Every item below is verified by a compiling counterexample on genuine $A_2$-objects in `Papers/arxiv_2606_03229/Errata.lean`, and the sharp repaired $n \ge 2$ statements are proved in the main formalization.

1. **Continuant ratio inclusion $\frac{q_n(x)}{q_{n-1}(x)} \in \left[\frac{5}{6}, 3\right]$ at $n = 1$ (`PMR_2026.tex`, lines 300–302)**
   - **Source statement**: Within the proof of Theorem 6 (`lema2`, line 301), and subsequently in Lemma 10 (`lema4`, line 404) and Lemma 13 (`lema7`, line 510), the text states without a rank restriction that $\frac{q_n(x)}{q_{n-1}(x)} = [\alpha_n; \alpha_{n-1}, \dots, \alpha_1] \in \left[\frac{5}{6}, 3\right]$.
   - **Counterexample ($n = 1$)**: For the rank-$1$ $A_2$-word $w = [\tfrac{1}{2}]$, $q_1 = \tfrac{1}{2}$ and $q_0 = 1$, so $\frac{q_1}{q_0} = \frac{1}{2} < \frac{5}{6}$ (`erratum_continuant_ratio_n_eq_one` in `Papers/arxiv_2606_03229/Errata.lean`).
   - **Formalization**: The inclusion $\frac{q_n}{q_{n-1}} \in \left[\frac{5}{6}, 3\right]$ holds for all $n \ge 2$, while for $n = 1$ one has $\frac{q_1}{q_0} \in \left[\frac{1}{2}, 3\right]$ (`five_sixths_le_a2Den_div_a2PrevDen_and_le_three` in `Papers/arxiv_2606_03229/Basic.lean`).

2. **Theorem 6 (`lema2`, `PMR_2026.tex`, lines 272–277) at $n = 0$ and $n = 1$**
   - **Source statement**: For every segment $[\alpha; \beta] \subseteq I = [\tfrac{1}{2}, 1]$ and every $n$,
     $$\frac{\frac{32}{3}(\beta - \alpha)}{(\alpha + \frac{5}{6})(\beta + 3)} \le F_n(\alpha; \beta) \le \frac{\frac{77}{6}(\beta - \alpha)}{(\alpha + 3)(\beta + \frac{5}{6})}.$$
   - **Counterexamples ($n = 0$ and $n = 1$)**:
     - At $n = 0$ on $[\frac{1}{2}, \frac{3}{5}] \subseteq I$, $F_0(\frac{1}{2}; \frac{3}{5}) = \frac{1}{5} < \frac{2}{9} = \frac{\frac{32}{3}(\frac{3}{5} - \frac{1}{2})}{(\frac{1}{2} + \frac{5}{6})(\frac{3}{5} + 3)}$ (`erratum_lema2_n_eq_zero`).
     - At $n = 1$ on $[\frac{99}{100}, 1] \subseteq I$, $F_1(\frac{99}{100}; 1) = \frac{1243}{88953} < \frac{8}{547} = \frac{\frac{32}{3}(1 - \frac{99}{100})}{(\frac{99}{100} + \frac{5}{6})(1 + 3)}$ (`erratum_lema2_n_eq_one`).
   - **Formalization**: The two-sided bound holds for all $n \ge 2$ (`a2PreimageMeasure_bounds` in `Papers/arxiv_2606_03229/ShiftPreimage.lean`).

3. **Lemma 9 (`lema3`, `PMR_2026.tex`, lines 351–356) at $n = 0$ and $n = 1$**
   - **Source statement**: For every $x \in I$ and every natural number $n$ (with $n = 0$ explicitly included in the paper's convention at line 387),
     $$\frac{\frac{60}{7}}{(x + 1)(x + 2)} \le f_n'(x) \le \frac{\frac{21}{2}}{(x + 1)(x + 2)}.$$
   - **Counterexamples ($n = 0$ and $n = 1$)**:
     - At $n = 0$, $f_0'(\frac{1}{2}) = 2 < \frac{16}{7} = \frac{60/7}{(1/2 + 1)(1/2 + 2)}$ and $f_0'(1) = 2 > \frac{7}{4} = \frac{21/2}{(1 + 1)(1 + 2)}$.
     - At $n = 1$, $f_1'(1) = \frac{25}{18} < \frac{10}{7} = \frac{60/7}{(1 + 1)(1 + 2)}$ and $f_1'(\frac{1}{2}) = \frac{26}{9} > \frac{14}{5} = \frac{21/2}{(1/2 + 1)(1/2 + 2)}$ (`erratum_lema3_n_zero_and_one`).
   - **Formalization**: Both inequalities hold for all $n \ge 2$ (`derivWithin_a2DistFunc_bounds` in `Papers/arxiv_2606_03229/Derivatives.lean`).

4. **Lemma 10 (`lema4`, `PMR_2026.tex`, lines 382–385) at $n = 1$**
   - **Source statement**: For every natural number $n$ and every $x \in I$, $|f_n''(x)| \le \frac{33}{8}$.
   - **Counterexample ($n = 1$)**: At $n = 1$ and $x = \frac{1}{2}$, $f_1''(\frac{1}{2}) = -\frac{140}{27}$, so $|f_1''(\frac{1}{2})| = \frac{140}{27} > \frac{33}{8}$ (`erratum_lema4_n_eq_one`).
   - **Formalization**: The bound $|f_n''(x)| \le \frac{33}{8}$ holds for all $n \ge 2$ (`abs_secondDerivWithin_a2DistFunc_le` in `Papers/arxiv_2606_03229/Derivatives.lean`); consequently, Lemma 13 (`lema7`, `derivWithin_a2DistFunc_contraction` in `Papers/arxiv_2606_03229/Contraction.lean`) and the proof of the Main Theorem (`a2DistFunc_sub_limit_bounds` in `Papers/arxiv_2606_03229/GaussKuzmin.lean`) likewise require $n \ge 2$.

## Source & Attribution

- **Title**: *An analogue of the Gauss-Kuzmin problem for continued A2-fractions*
- **Author(s)**: M. V. Pratsiovytyi, O. P. Makarchuk, S. P. Ratushniak
- **Copyright**: Copyright © 2026 M. V. Pratsiovytyi, O. P. Makarchuk, S. P. Ratushniak (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.03229 (`arXiv:2606.03229v1`); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete Lean 4 formalization of `arXiv:2606.03229v1` (*An analogue of the Gauss-Kuzmin problem for continued A2-fractions*, `PMR_2026.tex`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All declarations live inside `namespace Papers.arxiv_2606_03229`, building on `Mathlib` and `PaperLib.Algebra.ContinuedFractions.Continuant`.

Small-index boundary cases ($n \in \{0, 1\}$) where four unguarded inequalities in `arXiv:2606.03229v1` fail on genuine $A_2$-objects are amended to their sharp $n \ge 2$ thresholds in the main theorems and accompanied by compiling counterexamples in `Papers/arxiv_2606_03229/Errata.lean` (see `## Formalization Notes`).

## Section-to-Module Mapping

| Source Location (`PMR_2026.tex`, `arXiv:2606.03229v1`) | Lean Module | Key Declarations |
|---|---|---|
| Introduction & Preliminaries (Eqs. (1)–(2), Eq. (13)) | `Papers/arxiv_2606_03229/Basic.lean`, `Papers/arxiv_2606_03229/Cylinders.lean` | `IsA2Digit`, `a2Word`, `a2Den`, `a2PrevDen`, `a2Num`, `a2PrevNum`, `finContFract`, `five_sixths_le_a2Den_div_a2PrevDen_and_le_three`, `a2MinDen_eq_binet`, `infA2Value`, `a2Shift`, `a2Cylinder`, `volume_real_a2Cylinder` |
| Section 1: Left Shift Preimages (Lemmas 1–2, Corollary 3, Eqs. (3)–(4)) | `Papers/arxiv_2606_03229/ShiftPreimage.lean` | `a2ShiftPreimage`, `a2SublevelSet`, `a2ShiftPreimage_one_Ioo`, `a2ShiftPreimage_one_Ioo_disjoint_and_touch`, `a2ShiftPreimage_Ioo`, `a2ShiftPreimage_Icc_eq_diff` |
| Section 2: Preimage Measure $F_n(\alpha; \beta)$ (Lemma 4 / `lema1`, Corollary 5, Theorem 6 / `lema2`, Eqs. (5)–(7)) | `Papers/arxiv_2606_03229/ShiftPreimage.lean` | `a2PreimageMeasure`, `a2PreimageMeasure_eq_sum`, `a2PreimageMeasure_succ`, `a2PreimageMeasure_eq_sub`, `a2PreimageMeasure_bounds` |
| Section 3: Differential Properties of $f_n(x)$ (Remark 7 / `rem`, Lemma 8 / `lemma:basic`, Lemma 9 / `lema3`, Lemma 10 / `lema4`, Lemma 11 / `lema5`, Lemma 12 / `lema6`, Eq. (8)) | `Papers/arxiv_2606_03229/Derivatives.lean` | `a2DistFunc`, `a2DistFunc_eq_a2PreimageMeasure`, `a2DistFunc_succ`, `derivWithin_a2DistFunc_eq_sum`, `derivWithin_a2DistFunc_bounds`, `secondDerivWithin_a2DistFunc_eq_sum`, `abs_secondDerivWithin_a2DistFunc_le`, `transfer_operator_iterate`, `derivWithin_a2DistFunc_invariant_bounds` |
| Section 3: Envelope Contraction (Lemma 13 / `lema7`, Eqs. (9)–(12)) | `Papers/arxiv_2606_03229/Contraction.lean` | `a2Gamma`, `a2Gamma_eq_minDen`, `volume_real_a2Cylinder_le_a2Gamma`, `a2LowerStep`, `a2UpperStep`, `a2LimitFunc`, `envelope_constants_bounds`, `derivWithin_a2DistFunc_contraction` |
| Main Theorem, Remark, Corollary 15 & Abstract Limit (Eq. (14) / `mr`) | `Papers/arxiv_2606_03229/GaussKuzmin.lean` | `a2LowerRate`, `a2UpperRate`, `a2DistFunc_sub_limit_bounds`, `remark_constants_bounds`, `exists_a2DistFunc_exponential_rate`, `tendsto_a2DistFunc_limit`, `tendsto_a2SublevelSet_measure` |
| Boundary formalization notes counterexamples ($n \in \{0, 1\}$) | `Papers/arxiv_2606_03229/Errata.lean` | `erratum_continuant_ratio_n_eq_one`, `erratum_lema2_n_eq_zero`, `erratum_lema2_n_eq_one`, `erratum_lema3_n_zero_and_one`, `erratum_lema4_n_eq_one` |
