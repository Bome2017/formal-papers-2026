# Adjacent Comparison Bounds and Extremal Sets for Ruzsa Numbers

Lean 4 formalization of *Adjacent comparison bounds and extremal sets for Ruzsa numbers* by Yuchen Ding, Huixi Li, Junfeng Li, Wei Niu, and Xiamiao Zhao (`arXiv:2606.11069`).

## Formalization Notes

Paper: *Adjacent comparison bounds and extremal sets for Ruzsa numbers* by Yuchen Ding, Huixi Li, Junfeng Li, Wei Niu, and Xiamiao Zhao (`arXiv:2606.11069`, https://arxiv.org/abs/2606.11069).

None.

## Source & Attribution

- **Title**: *Adjacent comparison bounds and extremal sets for Ruzsa numbers*
- **Author(s)**: Yuchen Ding, Huixi Li, Junfeng Li, Wei Niu, Xiamiao Zhao
- **Copyright**: Copyright © 2026 Yuchen Ding, Huixi Li, Junfeng Li, Wei Niu, Xiamiao Zhao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.11069 (`arXiv:2606.11069`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

For a positive integer $m$, the modular Ruzsa number $R_m$ (`ZMod.ruzsaNumber m`) is the least positive integer $r$ for which $\mathbb{Z}_m$ admits an $r$-bounded additive basis, namely a subset $\mathcal{A} \subseteq \mathbb{Z}_m$ with $\mathcal{A} + \mathcal{A} = \mathbb{Z}_m$ and ordered representation count $r_{\mathcal{A}}(g) = \#\{(a_1, a_2) \in \mathcal{A}^2 : a_1 + a_2 = g\} \le r$ for every $g \in \mathbb{Z}_m$. Writing $\mathscr{A}_m$ (`extremalBases m`) for the nonempty finite family of subsets $\mathcal{A} \subseteq \mathbb{Z}_m$ realizing $R_m$, the paper establishes:

1. **Adjacent comparison bounds (`Theorem 1.1` / `Lemma 3.1`)**: combining Chen's and Ding–Zhao's interval comparison bounds (`Proposition 1.1`, `Proposition 1.2`) with explicit prime-square intervals in $(3, 4)$ yields the global bound $R_m \le 192$ for all $m \ge 1$, the adjacent multiplicative bounds $R_m \le 4 R_{m+1}$ and $R_{m+1} \le 4 R_m$, and the uniform adjacent difference bound $|R_{m+1} - R_m| \le 144$.
2. **Disproof of the uniform unit-step claim and small-modulus table (`Conjecture 1.1`, `Section 2`)**: combining the discrete-Fourier Lev–Sárközy inequality (`Lemma 2.1`) and Sándor–Yang multiplicity obstructions (`Proposition 2.1`: $R_m \ge 6$ for $m > 45$) with explicit certificate sets for $2 \le m \le 100$ yields $R_{36} = 6$ and $R_{37} = 4$, refuting Ding–Zhao's uniform claim $|R_{m+1} - R_m| \le 1$ (`Conjecture 1.1`) while motivating its eventual version (`Conjecture 1.2`) and the threshold conjecture $R_m = 6$ for all $m \ge 40$ (`Conjecture 2.1`).
3. **Asymptotic cardinality bounds for extremal bases (`Theorem 1.2`, `Corollaries 1.1–1.2`)**: balancing the mean-shifted Lev–Sárközy lower bound against parity-centered second-moment upper bounds gives sharp asymptotic intervals for $|\mathcal{A}|^2 / m$ in terms of $\lfloor R_m / 2 \rfloor$, implying $|\mathcal{A}| \le \sqrt{191 m}$ for all sufficiently large $m$ and $(\sqrt{3} - \varepsilon)\sqrt{m} \le |\mathcal{A}| \le (2 + \varepsilon)\sqrt{m}$ whenever $R_m = 6$.
4. **Structural properties and open problems on $\mathscr{A}_m$ (`Section 5`)**: bounds on the largest cyclic gap $G(\mathcal{A}) \le (m + 1)/2$ (`Proposition 5.1`), even-residue density $p_m(\mathcal{A})$ for even $m$ (`Proposition 5.2`, `Corollary 5.1`), longest arithmetic progressions $L_{\mathcal{A}} \le R_m$, logarithmic counting bounds on $|\mathscr{A}_m|$ (`Proposition 5.3`), invertible affine-orbit lower bounds (`Remark 5.1`), eventual attainment of multiplicity $2$ when $\limsup |\mathcal{A}_j|^2 / m_j < 4$ (`Proposition 5.4`), and seven open problems (`Problems 5.1–5.7`).

## Scope & Foundations

All formalized declarations live in `namespace Papers.arxiv_2606_11069` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external `megatheorem` axioms and no formalization notes (`## Formalization Notes`). Open conjectures and open problems from the paper (`DingZhaoUniformAdjacentClaim`, `DingZhaoRevisedConjecture`, `RuzsaSixFromFortyConjecture`, and `Problems 5.1–5.7`) are defined as `Prop` predicates and assumed only in the explicit conditional corollaries where the source paper itself assumes them.

- **Analytical theorems and structural results (Sections 1, 2.1, 3, 4, 5)**: every analytical lemma, proposition, theorem, corollary, and remark across Sections 1–5 is formalized and proved under standard Lean axioms.
- **Section 2.2 certificate table and finite branch-and-bound boundary**: all $99$ explicit certificate sets $\mathcal{A} \subseteq \mathbb{Z}_m$ ($2 \le m \le 100$) from the Section 2.2 table are verified in Lean to form $r_m$-bounded additive bases, proving $R_m \le r_m$ across $2 \le m \le 100$. Together with $R_m \ge 6$ for $m > 45$ (`six_le_ruzsaNumber_of_gt_45`) and algebraic multiplicity-profile, linear-envelope, and doubly-even half-period obstructions, exact values of $R_m$ are proved unconditionally for all $46 \le m \le 100$ ($R_m = 6$), all $1 \le m \le 15$, and $m \in \{19, 36, 37, 40, 42, 43, 44\}$ (including $R_{36} = 6$ and $R_{37} = 4$, which unconditionally disprove `Conjecture 1.1`), as well as $R_m \ge 4$ for all $m \ge 8$. For the remaining $23$ intermediate moduli in $\{16, \dots, 45\} \setminus \{19, 36, 37, 40, 42, 43, 44\}$, the certificate upper bounds $R_m \le r_m$ and algebraic lower bounds $R_m \ge 4$ are proved in Lean, while the authors' external C++ branch-and-bound exhaustive lower-bound search ruling out $4$- or $5$-bounded bases on those $23$ moduli is not re-executed inside the Lean kernel.

## Section-to-Module Mapping

| Source section (`Version-2-revisited.tex`) | Module | Key declarations |
|:--- |:--- |:--- |
| Section 1 & Section 3: extremal family $\mathscr{A}_m$, comparison bounds (`Proposition 1.1`, `Proposition 1.2`), $R_m \le 192$, `Lemma 3.1`, `Theorem 1.1`, `Conjectures 1.1–1.2` | `Papers/arxiv_2606_11069/Comparison.lean` | `extremalBases`, `chen_comparison`, `ding_zhao_comparison`, `ruzsaNumber_le_192`, `ruzsaNumber_adjacent_four_bounds`, `abs_ruzsaNumber_succ_sub_le`, `DingZhaoUniformAdjacentClaim`, `DingZhaoRevisedConjecture` |
| Section 2.1: additive energy, Lev–Sárközy inequality (`Lemma 2.1`), Chen's lower bound $R_m \ge 3$, Sándor–Yang bound (`Proposition 2.1`), `Conjecture 2.1` | `Papers/arxiv_2606_11069/LevSarkozy.lean` | `lev_sarkozy`, `lev_sarkozy_finset`, `lev_sarkozy_mean_shift`, `three_le_ruzsaNumber`, `six_le_ruzsaNumber_of_gt_45`, `RuzsaSixFromFortyConjecture` |
| Section 1 & Section 4: extremal density factors $R_m^*$, `Theorem 1.2`, `Corollary 1.1`, `Corollary 1.2` | `Papers/arxiv_2606_11069/ExtremalSize.lean` | `ruzsaRadicand`, `ruzsaStar`, `card_sq_bounds_of_mem_extremalBases`, `card_sq_bounds_ruzsaStar`, `card_le_sqrt_191_mul`, `card_bounds_of_ruzsaNumber_eq_six` |
| Section 1 & Section 2.2: $2 \le m \le 100$ certificate verification, exact $R_m = 6$ for $46 \le m \le 100$, exact values on $\{1..15, 19, 36, 37, 40, 42, 43, 44\}$, disproof of `Conjecture 1.1` | `Papers/arxiv_2606_11069/TableCertificates.lean` | `tableCertificate`, `isBoundedAddBasis_tableCertificate`, `ruzsaNumber_le_tableRuzsaValue`, `ruzsaNumber_eq_six_of_Icc_46_100`, `four_le_ruzsaNumber_of_ge_eight`, `ruzsaNumber_36`, `ruzsaNumber_37`, `not_dingZhaoUniformAdjacentClaim` |
| Section 5 (first half): `Problems 5.1–5.4`, cyclic gap bound (`Proposition 5.1`), parity density bounds (`Proposition 5.2`, `Corollary 5.1`), progression bounds | `Papers/arxiv_2606_11069/GapParity.lean` | `DistinctExtremalSizesProblem`, `maxCyclicGap`, `two_mul_maxCyclicGap_le_add_one`, `limsup_supCyclicGapRatio_le_half`, `evenDensity_bounds`, `limsup_supEvenDensityDev_le_sqrt_inv_eight`, `maxExtremalProgressionLength_le_ruzsaNumber` |
| Section 5 (second half): `Problems 5.5–5.7`, logarithmic counting bounds (`Proposition 5.3`), affine orbits (`Remark 5.1`), attainment of multiplicity $2$ (`Proposition 5.4`) | `Papers/arxiv_2606_11069/FamilyAsymptotics.lean` | `MonotoneExtremalFamilyProblem`, `log_card_extremalBases_bounds`, `frequently_card_extremalBases_lt_succ`, `mul_totient_div_card_affineStabilizer_le`, `MinExtremalCardDropsProblem`, `AttainsAllMultiplicitiesFromTwoProblem`, `eventually_exists_addConvolution_eq_two_of_limsup_lt_four` |
| Paper umbrella | `Papers/arxiv_2606_11069.lean` | Re-exports all six modules above |
