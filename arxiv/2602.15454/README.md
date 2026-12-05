# Relations for Partitions with Distinct Even Parts Except the Largest Part Which Is Even

- **Authors**: Gaurab Bardhan and Nipen Saikia
- **Source**: `arXiv:2602.15454v1` (`evenpart.tex`, CC BY 4.0)
- **Lean Namespace**: `Papers.arxiv_2602_15454`
- **Axioms**: Standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)

## Formalization Notes

All references below are to the compiled LaTeX source `evenpart.tex`
of Gaurab Bardhan and Nipen Saikia, *"Relations for partitions with distinct even parts except the
largest part which is even"*, `arXiv:2602.15454v1`. Where the source manuscript's internal LaTeX
labels differ from the compiled theorem/corollary numbering (specifically, compiled Theorem 3 has
label `t4`, Theorem 4 has label `t3`, Theorem 9 has label `t10`, Corollary 10 has label `c12`,
Theorem 11 has label `t14`, and Theorem 12 has label `t15`), the compiled numbers are used below
alongside the corresponding Lean declaration names.

1. **Section 1, Equation (1.4)**:
   - **Note**: The cited identity of Andrews, Subbarao, and Vidyasagar (`1972`) is printed as
     $$\sum_{n > 0} \frac{(\alpha; q)_n}{(\beta; q)_n} q^n =
       \frac{q (\alpha; q)_\infty}{\beta (\beta; q)_\infty (1 - \alpha q / \beta)} +
       \frac{1 - q / \beta}{1 - \alpha q / \beta},$$
     summing over $n > 0$ instead of $n \ge 0$ (whose $n = 0$ term equals $1$). With the lower
     limit corrected to $n \ge 0$, the identity holds verbatim.
   - **Counterexample**: `erratum_ie4_counterexample` (`Counterexamples.lean`) evaluates both sides at
     $\alpha = \beta = q = 1/2 \in \mathbb{C}$, where the printed $n > 0$ sum equals $1$ while the
     right-hand side equals $2$.

2. **Section 1, Equation (1.8)**:
   - **Note**: Lebesgue's identity is printed with exponent $q^{(n+1)/2}$ instead of
     $q^{n(n+1)/2}$ on the left-hand side.
   - **Counterexample**: `erratum_ie6_counterexample` (`Counterexamples.lean`) shows at
     $q = 1/16 \in \mathbb{R}$ that the printed left-hand side is strictly less than $1$, whereas
     $(-q^2; q^2)_\infty (-q; q)_\infty \ge 1$.
   - **Related formalized result**: `lebesgue_one_eq_tprod` (`GeneratingFunctions.lean`) proves
     Lebesgue's identity specialized at $a = -1$ (i.e., with $(-1; q)_n$ rather than $(-q; q)_n$),
     derived from the general formal Lebesgue identity in `PaperLib.NumberTheory.QSeries.Lebesgue`.

3. **Section 2, Definitions 3 and 5**:
   - **Note**: The prose of Definition 3 defines $DE_e(n)$ with unrestricted multiplicity for the
     largest part (which is even), and Definition 5 defines $DE_{e\ge k}(n)$ with multiplicity
     $\ge k$ for the largest part (which is even). Under that literal reading, $DE_e(0) = 0$ (the
     empty partition has no even largest part) and $2 + 2 + 2$ is counted in $DE_e(6)$, giving
     `deEUnrestrictedCount 6 = 6`, which matches the paper's example $DE_e(6) = 6$. However, the
     generating functions (2.3) and (2.5), the bijection $DE_e(n) = DE_1(n + 1)$ (equation (3.10)),
     and all theorems in Sections 2–4 use the shifted counts (`1` at $n = 0$, and multiplicity
     $\in \{1, 2\}$ or $\{k, k + 1\}$ for the even largest part), which exclude $2 + 2 + 2$ and
     therefore give `deECount 6 = 5`.
   - **Counterexample**: `erratum_def3_def5_counterexample` (`Counterexamples.lean`), built from
     `witness_deE_six_mem_sdiff`, `deECount_six_lt_deEUnrestrictedCount_six`, and
     `deEGeCount_two_eight_lt_unrestricted` (`PartitionBijections.lean`) at $n = 6$ and $n = 8$.

4. **Section 2, Theorem 3 (equation (2.8)) and Section 3 (equations (3.3)–(3.5))**:
   - **Note**: In the proof of Theorem 3, rewriting $(q; q)_{2n+1}$ in the first sum drops the
     factor $(1 - q)$, and applying equation (1.4) with base $q^2$, $\alpha = q^3$, and
     $\beta = -q^2$ miscomputes $1 - q^2 / (-q^2) = 2$ as $1 + q$, producing incorrect rational
     factors in (3.3)–(3.5) and Theorem 3. Consequently, $DE_2(n)$ is governed by Theorem 2 at
     $k = 2$ rather than the printed `reg_4`-recurrence, while its sum with $DE_{\ge 3}(n)$
     satisfies the exact $4$-regular relation
     $DE_2(n) + DE_{\ge 3}(n) + DE_2(n - 3) + DE_{\ge 3}(n - 3) = reg_4(n) - reg_4(n - 1)$
     ($n \ge 3$).
   - **Counterexample**: `erratum_theorem4_counterexample` (`Counterexamples.lean`; named for the
     source label `t4`) at $n = 12$, where the left-hand side equals $1$ and the right-hand side
     equals $18$.
   - **Amended result**: `theorem_four_repaired` (`PartitionRelations.lean`; see also `theorem_two`
     at $k = 2$ in `HypergeometricIdentities.lean`).

5. **Section 2, Theorem 4 (equation (2.9)) and Section 3 (equations (3.6)–(3.9))**:
   - **Note**: Equation (3.7) substitutes the miscomputed equation (3.3) from the proof of
     Theorem 3 into equation (3.6), yielding incorrect coefficients in (3.8), (3.9), and Theorem 4.
     Consequently, $DE_{\ge 3}(n)$ is governed by Theorem 1 at $k = 3$ rather than the printed
     `reg_4`-recurrence, while its sum with $DE_2(n)$ satisfies
     $DE_{\ge 3}(n) + DE_2(n) + DE_{\ge 3}(n - 3) + DE_2(n - 3) = reg_4(n) - reg_4(n - 1)$
     ($n \ge 3$).
   - **Counterexample**: `erratum_theorem3_counterexample` (`Counterexamples.lean`; named for the
     source label `t3`) at $n = 10$, where the left-hand side equals $1$ and the right-hand side
     equals $-49$.
   - **Amended result**: `theorem_three_repaired` (`PartitionRelations.lean`; see also
     `theorem_one` at $k = 3$ in `HypergeometricIdentities.lean`).

6. **Section 2, Theorem 5 (equation (2.10)) and Section 3 (equations (3.13)–(3.14))**:
   - **Note**: Unfolding $DE_e(n) = reg_4(n - 1) - DE_e(n - 3)$ (equation (3.14)) down to
     $n = 0$ terminates at $DE_e(0) = 1$ (from the $+1$ constant term in (3.13)), so when
     $3 \mid n$ there is an extra boundary term $(-1)^{n / 3}$. In addition, the upper summation
     limit is written $\lfloor (n - 1) / 3 \rfloor$ instead of $\lfloor (n - 2) / 3 \rfloor$, which
     for $n \equiv 1 \pmod 3$ includes the index $i = (n - 1) / 3$ with $n - 1 - 3i = 0$
     ($reg_4(0) = 1$).
   - **Counterexample**: `erratum_theorem5_counterexample` (`Counterexamples.lean`) at $n = 3$
     ($1 \neq 2$) and $n = 4$ ($3 \neq 2$).
   - **Amended result**: `theorem_five_repaired` (`PartitionRelations.lean`).

7. **Section 2, Theorem 7 (equation (2.12)) and Section 3 (proof of Theorem 7)**:
   - **Note**: Iterating $DE_{e\ge 2}(n - 2) + DE_{\ge 3}(n) = reg_{4>1}(n) - DE_{\ge 2}(n - 3)$
     terminates once $n - 3i \le 0$, so the upper summation limit is $\lfloor (n - 1) / 3 \rfloor$
     rather than $n - 1$. Under standard mathematical zero-extension ($reg_{4>1}(m) = 0$ for
     $m < 0$), the printed upper limit $n - 1$ genuinely fails whenever $3 \mid n$ because the
     index $i = n / 3$ gives $n - 3i = 0$ and adds $(-1)^{n/3} reg_{4>1}(0) = (-1)^{n/3} \ne 0$:
     at $n = 3$, $DE_{e\ge 2}(1) + DE_{\ge 3}(3) = 1$, whereas
     $\sum_{i=0}^{2} (-1)^i reg_{4>1}(3 - 3i) = reg_{4>1}(3) - reg_{4>1}(0) + 0 = 1 - 1 = 0$.
     (Note: the existing Lean lemma `erratum_theorem7_counterexample` in `Counterexamples.lean`
     evaluates the sum at $n = 5$ using Lean's truncated `Nat.sub`, where $5 - 3i = 0$ for
     $i \ge 2$; under standard zero-extension the literal formula holds at $n = 5$ and genuinely
     fails at $n = 3$.)
   - **Amended result**: `theorem_seven_repaired` (`PartitionRelations.lean`).

8. **Section 2, Theorem 8 and Section 3 (equations (3.29)–(3.31))**:
   - **Note**: In equation (3.29), the right-hand side is
     $\sum_{m \ge 0} q^{m(m+1)} = \sum_{m \ge 0} q^{2 T_m}$, whose nonzero coefficients occur at
     $n = 2 T_m$, so the condition $n \neq 2 T_j$ is required to make the right-hand side vanish
     modulo $2$. In addition, substituting $reg_4(0) + reg_4(1) q + \cdots$ in (3.30) and
     $reg_4(0) + \cdots$ in (3.31) leaves odd-parity boundary contributions from $reg_4(0) = 1$ at
     $n = T_j$ (in both `(i)` and `(ii)`) and from $reg_4(1) = 1$ at $n = T_j + 1$ (in `(i)`).
     Thus **both** $n \neq 2 T_j$ and $n \neq T_j$ (together with $n \neq T_j + 1$ in `(i)`) are
     required as side conditions.
   - **Counterexample**: `erratum_theorem8_counterexample` (`Counterexamples.lean`) at
     $n = 3 = T_2$ in `(i)` ($4 \not\equiv 1 \pmod 2$) and $n = 1 = T_1$ in `(ii)`
     ($0 \not\equiv 1 \pmod 2$).
   - **Amended result**: `theorem_eight_i_repaired` and `theorem_eight_ii_repaired` (`Congruences.lean`).

9. **Section 3, Equation (3.36) and Theorem 9**:
   - **Note**: In equation (3.36), the linear term in the first factor is printed as $reg_4(1)$
     rather than $reg_4(1) q$ (omitting the factor $q$). Both parts `(i)` and `(ii)` of Theorem 9
     hold as stated for all $n \neq T_j$ (including $n = 2k^2$ and $n = 2k^2 + 1$, since the
     symmetric $j = \pm k$ boundary contributions cancel modulo $2$).
   - **Verification & sharpness check**: `erratum_theorem10_counterexample` (`Counterexamples.lean`;
     named for the source label `t10`) verifies sharpness of $n \neq T_j$ at $n = 3 = T_2$, where
     both `(i)` ($0 \not\equiv 3 \pmod 2$) and `(ii)` ($4 \not\equiv 1 \pmod 2$) fail.
   - **Formalized results**: `deESeries_theta_identity_sq` (equation (3.36)),
     `theorem_ten_i_repaired`, and `theorem_ten_ii_repaired` (`Congruences.lean`).

10. **Section 2, Display after Theorem 9 and Corollary 10 `(ii)`**:
    - **Note**: At $n = 0 = T_0$, $DE_{e1}(0) + DE_{e1}(1) = 0 + 0 = 0 \not\equiv 1 \pmod 2$
      (contrary to the displayed $n = 0$ example after Theorem 9), so
      $DE_{e1}(0) \equiv DE_{e1}(1) \pmod 2$ holds even though $0 = T_0$. Consequently,
      Corollary 10 `(ii)` holds for $n \ge 1$ rather than $n \ge 0$.
    - **Counterexample**: `erratum_cor12_counterexample` (`Counterexamples.lean`; named for the
      source label `c12`) at $n = 0 = T_0$.
    - **Amended result**: `corollary_twelve_ii_repaired` (and `corollary_twelve_i` for `(i)`) in
      `Congruences.lean`.

11. **Section 2, Theorems 11 and 12 and Section 3 (proofs of Theorems 11 and 12)**:
    - **Note**:
      1. Replacing $\sum_{m \ge 0} reg_4(m) q^m$ by
         $reg_4(0) + reg_4(1) q + \sum_{m \ge 2} (DE_e(m + 1) + DE_e(m - 2)) q^m$ in `(i)` and by
         $reg_4(0) + \sum_{m \ge 1} (DE_{e1}(m + 1) + DE_{e1}(m)) q^m$ in `(ii)` leaves the
         boundary terms $a(n - 1) + a(n)$ in `(i)` and $a(n)$ in `(ii)` when extracting the
         coefficient of $q^n$; both theorems omit these boundary terms and misprint the summation
         variable as $\sum_{n \ge 0}$ instead of $\sum_{j \ge 0}$.
      2. In Theorem 12, the right-hand side multiplier is $7 \equiv -1 \pmod 8$ rather than $3$.
    - **Counterexamples**: `erratum_theorem14_counterexample` (`n = 3`, $4 \not\equiv 3 \pmod 4$)
      and `erratum_theorem15_counterexample` (`n = 5`, $5 \not\equiv 2 \pmod 8$) in
      `Counterexamples.lean` (named for the source labels `t14` and `t15`).
    - **Amended result**: `theorem_fourteen_i_repaired`, `theorem_fourteen_ii_repaired`,
      `theorem_fifteen_i_repaired`, and `theorem_fifteen_ii_repaired` (`CubicCongruences.lean`).

## Source & Attribution

- **Title**: *Relations for partitions with distinct even parts except the largest part which is even*
- **Author(s)**: Gaurab Bardhan, Nipen Saikia
- **Copyright**: Copyright © 2026 Gaurab Bardhan, Nipen Saikia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.15454 (`arXiv:2602.15454v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Summary

This formalization covers all definitions, combinatorial shift bijections, formal generating
functions, analytic $q$-series identities, partition relations, and congruences modulo `2`, `4`, and
`8` in Bardhan and Saikia (`arXiv:2602.15454v1`) under standard Lean axioms.

Every partition function is defined directly on canonical `Nat.Partition` and
`Combinatorics.ColoredPartition` carriers, formal generating functions are proved in `R⟦X⟧` over
an arbitrary commutative ring `R`, and analytic $q$-hypergeometric series are proved on
`{q : ℂ // ‖q‖ < 1}` using `TauCeti.qPochhammer` and `TauCeti.qPochhammerInf`.

Several statements in the source manuscript contain typographical or boundary-term discrepancies
(such as omitted boundary terms from constant/linear coefficients in generating series, missing
exclusion conditions in congruences modulo `2`, an indexing typo in a cited identity, and an
algebraic slip in a $q$-series proof). For each such result, this formalization proves both the
sharp amended theorem and an explicit witness demonstrating the discrepancy; see
`## Formalization Notes` for full details.

## Module Guide

| Module | Source Section | Key Declarations |
| --- | --- | --- |
| `Papers.arxiv_2602_15454.PartitionDefs` | Sections 1–2 ((1.5)–(1.12), Defs 1–5) | `regPartitionCount`, `regGtOneCount`, `pedCount`, `cubicPartitionCount`, `deGeCount`, `deEqCount`, `deECount`, `deEkCount`, `deEGeCount`, `deEUnrestrictedCount`, `deEGeUnrestrictedCount` |
| `Papers.arxiv_2602_15454.PartitionBijections` | Sections 2–4 ((3.10), (3.15), (3.22), Section 4) | `deEkCount_add_eq_deGeCount`, `deEGeCount_sub_eq_deEqCount`, `deECount_eq_deEqCount_one_succ`, `deEkCount_one_succ_eq_deGeCount_one`, `deEGeCount_two_sub_two_add_deGeCount_three` |
| `Papers.arxiv_2602_15454.GeneratingFunctions` | Section 1 ((1.5)–(1.9)) | `regSeries`, `regGtOneSeries`, `pedSeries`, `cubicSeries`, `pentagonalSeries_mul_regSeries`, `pedSeries_eq_regSeries_four`, `pentagonalSeries_mul_expand_two_mul_cubicSeries`, `lebesgue_one_eq_tprod` |
| `Papers.arxiv_2602_15454.DeGeneratingFunctions` | Sections 1–2 ((1.10)–(1.12), (2.1)–(2.5)) | `deEqSeries_eq_tsum`, `deGeSeries_eq_tsum`, `deESeries_eq_tsum`, `deEkSeries_eq_tsum`, `deEGeSeries_eq_tsum`, `de1Series_eq_tsum`, `de2Series_eq_tsum`, `de3Series_eq_tsum` |
| `Papers.arxiv_2602_15454.PartitionRelations` | Sections 1–3 ((3.12), (3.17), (3.23), Cors 1–4, Thms 3–7) | `andrews_bachraoui_cor1`–`andrews_bachraoui_cor4`, `theorem_three_repaired`, `theorem_four_repaired`, `theorem_five_repaired`, `theorem_six`, `theorem_seven_repaired` |
| `Papers.arxiv_2602_15454.Congruences` | Sections 2–3 (Thms 8, 9, Cor 10) | `triNum`, `theorem_eight_i_repaired`, `theorem_eight_ii_repaired`, `theorem_ten_i_repaired`, `theorem_ten_ii_repaired`, `corollary_twelve_i`, `corollary_twelve_ii_repaired` |
| `Papers.arxiv_2602_15454.CubicCongruences` | Sections 2–3 ((3.38), Thms 11–12) | `regSeries_mul_cubicSeries_eq_expand_two`, `regSeries_mul_cubicSeries_zmod_four`, `regSeries_mul_cubicSeries_zmod_eight`, `theorem_fourteen_i_repaired`, `theorem_fourteen_ii_repaired`, `theorem_fifteen_i_repaired`, `theorem_fifteen_ii_repaired` |
| `Papers.arxiv_2602_15454.AnalyticQSeries` | Sections 1–3 (complex analytic `q`-series) | `qPochhammerInf_eq_mul_even_odd_complex`, `tsum_regPartitionCount_mul_pow`, `tsum_pedCount_mul_pow`, `tsum_cubicPartitionCount_mul_pow`, `tsum_deGeCount_mul_pow`, `tsum_deEqCount_mul_pow` |
| `Papers.arxiv_2602_15454.HypergeometricIdentities` | Sections 2–3 (Thms 1–2) | `theorem_one`, `theorem_two` |
| `Papers.arxiv_2602_15454.Counterexamples` | Sections 1–3 | Compiling counterexamples for the items in `## Formalization Notes` |
