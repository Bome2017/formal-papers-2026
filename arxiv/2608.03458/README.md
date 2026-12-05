# Fibonacci Number Systems and the Localization Criterion in the Many-Body Aubry–André Model

Formalization in Lean 4 of Balázs Hetényi, *Fibonacci number systems and the localization criterion in the many-body Aubry-André model* (`arXiv:2608.03458v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The following discrepancies in `artcl_3.tex` (`arXiv:2608.03458v1`) were identified during formalization and are accompanied by compiling counterexamples in `Papers/arxiv_2608_03458/ThermodynamicLimit.lean` and `Papers/arxiv_2608_03458/FractionalFibonacci.lean`:

1. **Sign restriction in base-$\varphi$ series representation (Appendix, `artcl_3.tex:236–258`, Eq. 29)**:
   - *Source statement*: Equation (29) and the surrounding text state that *any* real number $R \in \mathbb{R}$ can be expressed as $R = \sum_{j \in \mathbb{Z}} b_j \varphi^j$ with $b_j \in \{0, 1\}$.
   - *Clarification*: Because $\varphi^j > 0$ for every $j \in \mathbb{Z}$ and $b_j \in \{0, 1\}$, every convergent series $\sum_{j \in \mathbb{Z}} b_j \varphi^j$ is nonnegative. Hence the representation holds for all $R \ge 0$ (`appendix_proof2_greedy_nonneg`), whereas no negative real number $R < 0$ admits such an expansion.
   - *Counterexample*: `Papers.arxiv_2608_03458.counterexample_neg_one_no_base_phi` proves that $R = -1$ has no bounded-above subset $S \subseteq \mathbb{Z}$ with $\sum_{i \in S} \varphi^i = -1$.

2. **Infinite greedy expansions vs. finite termination (Appendix, `artcl_3.tex:250`, Eq. 31)**:
   - *Source statement*: In describing the greedy base-$\varphi$ algorithm, line 250 states that one subtracts $\varphi^n$ from $R$ repeatedly "until we obtain zero."
   - *Clarification*: The greedy subtraction step $r_{k+1} = r_k - \varphi^{n_k}$ terminates in finitely many steps if and only if $R$ lies in the nonnegative semiring $\mathbb{Z}[\varphi]_{\ge 0}$. For general $R > 0$ (including every rational $R \in (0, 1)$ such as $R = 1/2$), every remainder $r_k$ remains strictly positive and the greedy support is infinite, with remainders decaying geometrically as $0 \le r_k \le \varphi^{n_0 + 1} \varphi^{-2k} \to 0$ (`appendix_proof2_greedy_nonneg`).
   - *Counterexample*: `Papers.arxiv_2608_03458.counterexample_greedy_half_nonterminating` and `counterexample_greedy_half_infinite_support` prove that at $R = 1/2$, $r_k > 0$ for every $k \in \mathbb{N}$ and the greedy support is infinite (yielding $1/2 = 0.\overline{010}_\varphi$ in `half_unitEval`).

3. **Number of intermediate zeros in the Zeckendorf expansion of $F_{n-1} + 1$ (`artcl_3.tex:206`, Eq. 24)**:
   - *Source statement*: Line 206 writes that for finite $n$, the numerator $F_{n-1} + 1$ of $\gamma_+$ has Fibonacci representation $10\dots01_F$ "where the number of zeros between the ones is $n - 1$."
   - *Clarification*: Under the paper's convention $F_2 = 1$ (`artcl_3.tex:104`, i.e., $F_0 = 0, F_1 = 1, F_2 = 1, F_3 = 2, \dots$), for $n \ge 5$ we have $F_{n-1} + 1 = F_{n-1} + F_2$ (`zeckendorf_fib_pred_add_one`), whose digits run over indices $j \in \{2, \dots, n - 1\}$ ($n - 2$ total digits) with $1$ at $j = n - 1$ and $j = 2$ and $(n - 2) - 2 = n - 4$ intermediate zeros (while for $n = 4$, $F_3 + 1 = 3 = F_4 = 100_F$).
   - *Counterexample*: `Papers.arxiv_2608_03458.counterexample_gammaPlus_zero_count` verifies at $n = 6$ that $F_5 + 1 = 6 = F_5 + F_2$ (`Nat.zeckendorf 6 = [5, 2]`, i.e., $1001_F$), which has $n - 4 = 2$ intermediate zeros rather than $n - 1 = 5$.

4. **Fibonacci index labels for system sizes $L = 5$ and $L = 8$ (`artcl_3.tex:195`)**:
   - *Source statement*: Line 195 states: "let us take two small consecutive system sizes, $L = 5$ and $L = 8$, and express all densities in the $F_4$ and $F_5$ number systems, respectively."
   - *Clarification*: With $F_2 = 1$ (`artcl_3.tex:104`), $F_4 = 3$, $F_5 = 5$, and $F_6 = 8$, so $L = 5$ and $L = 8$ correspond to $F_5$ and $F_6$ (with four digits after the radix point for $F_6$, as in the subsequent strings $0.0001_{F_5}, 0.0101_{F_5}, 0.1001_{F_5}$).
   - *Counterexample*: `Papers.arxiv_2608_03458.counterexample_small_system_index` verifies `Nat.fib 4 = 3`, `Nat.fib 5 = 5`, and `Nat.fib 6 = 8`.

5. **Table 1 entry for $\rho = 1/\sqrt{3}$ at $L = F_{12} = 144$ (`artcl_3.tex:185`, Table 1)**:
   - *Source statement*: Table 1 lists $0.0101001001_{F_{12}}$ in the column $\rho = 1/\sqrt{3}$ at system size $F_{12} = 144$.
   - *Clarification*: In base $F_{12}$, $0.0101001001_{F_{12}}$ represents $(F_{10} + F_8 + F_5 + F_2)/144 = (55 + 21 + 5 + 1)/144 = 82/144 \approx 0.56944$, whereas the nearest rational approximant with denominator $144$ to $1/\sqrt{3} \approx 0.57735$ is $83/144 = (F_{10} + F_8 + F_5 + F_3)/144 = 0.0101001010_{F_{12}}$ (`table1_entries`).

6. **Single-point boundary overlap of $S_0$ and $S_1$ (`artcl_3.tex:157, 173`, Eqs. 18, 20, 23)**:
   - *Source statement*: Line 157 describes $S_0$ and $S_1$ as "two nonoverlapping subsets" of $S = [0, 1]$.
   - *Clarification*: Because $S_0 = [0, \varphi^{-1}]$ and $S_1 = [\varphi^{-1}, 1]$, their set-theoretic intersection is the single boundary point $\{\varphi^{-1}\}$ (`unitSetZero_inter_unitSetOne`, corresponding to $0.1_\varphi = 0.\overline{01}_\varphi$), while their interiors are disjoint (`disjoint_interior_unitSetZero_unitSetOne`) and their overlap has Lebesgue measure zero (`volume_unitSetZero_inter_unitSetOne`).

## Source & Attribution

- **Title**: *Fibonacci number systems and the localization criterion in the many-body Aubry-André model*
- **Author(s)**: Balázs Hetényi
- **Copyright**: Copyright © 2026 Balázs Hetényi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.03458 (`arXiv:2608.03458v1`); DOI: https://doi.org/10.1088/1751-8121/ae91a5; J. Phys. A: Math. Theor. **59**, 32LT01 (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, number-system constructions, self-similar iterated function system properties, directional thermodynamic limit results, concrete tables/identities (Eqs. 1–32 and Table 1), irrationality/infinite-digit criteria, and the three Appendix proofs in `artcl_3.tex` are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s or custom axioms. Figures 1 and 2 (`M2three.eps`, `M2two.eps`) illustrate finite-size numerical diagonalization curves for $M_2(W/t)$; the exact Hamiltonian, Slater determinant, Resta overlap matrix, and polarization variance $M_2$ underlying those calculations are formalized in `Model.lean`, while numerical plot curves themselves are empirical figures rather than theorem statements.

## Module Map

- **`Papers/arxiv_2608_03458.lean`**: Root umbrella module re-exporting all formalization modules.
- **`Papers/arxiv_2608_03458/Model.lean`**:
  - Generalized Fibonacci sequences `genFib` and convergence of successive ratios to $\varphi = (1 + \sqrt{5})/2$ (`tendsto_genFib_div_succ_atTop`).
  - Periodic single-particle Aubry–André Hamiltonian `aamMatrix` (Eq. 1), Hermiticity (`aamMatrix_isHermitian`), spectral decomposition (`aamEigenvalues`, `aamEigenstates`), many-body Slater determinant `slaterDet` (Eq. 2) with exchange antisymmetry and Pauli exclusion, and Resta's overlap matrix $U^{(1)}$, $Z_1$, and polarization variance $M_2$ (Eqs. 3–5), including site-indexing shift invariance (`polarizationVariance_eq_zeroIndexed`) and vanishing variance for completely filled bands (`polarizationVariance_fullBand`).
- **`Papers/arxiv_2608_03458/FractionalFibonacci.lean`**:
  - Zeckendorf number system $N = \sum_{j=2}^{N+1} a_j F_j$ (Eq. 9) and fractional Fibonacci base $F_n$ representations `fracFib_general_eq` and `fracFib_unit_eq` (Eqs. 10, 11, 13).
  - Reversed fractional digits `revFracDigit` and base-$\varphi$ convergence (`sum_revFracDigit_zpow_eq`, `tendsto_fracFib_shifted_of_fixed_digits`, Eqs. 15–16).
  - Inheritance of fractional Fibonacci digits under system-size shifts $F_n \mapsto F_{n+1}$ (`revFracDigit_fibSuccShift`, `zeckendorfDigitSum_fibSuccShift`) and the $L = 5, 8$ examples.
  - Exact verifications of Eqs. 6–8, Table 1 (`table1_entries`), the periodic base-$\varphi$ identity $1/2 = 0.\overline{010}_\varphi$ (`half_unitEval`), and the digit-finiteness dichotomy (`irrational_unitEval_of_finite_support`, `infinite_ones_of_rational_unitEval`).
- **`Papers/arxiv_2608_03458/ThermodynamicLimit.lean`**:
  - Self-similar iterated function system decomposition $S = S_0 \cup S_1 = [0, 1]$ with $S_0 = \varphi^{-1} S = [0, \varphi^{-1}]$, $S_1 = \varphi^{-1} + \varphi^{-2} S = [\varphi^{-1}, 1]$, empty interior intersection, and Lebesgue measure-zero intersection at $\{\varphi^{-1}\}$ (Eqs. 17–23).
  - Directional filling sequences $\gamma_+ = (F_{n-1} + 1)/F_n$ and $\gamma_- = (F_{n-1} - 1)/F_n$ (Eqs. 24–25), exact Zeckendorf decompositions, strict sandwich bounds, and convergence to $\varphi^{-1} = 0.1_\varphi = 0.\overline{01}_\varphi$.
  - Formalizations of Appendix Proofs 1–3 (`appendix_proof1_ratio_limit`, `appendix_proof2_greedy_nonneg`, `appendix_proof3_closure_fib_rationals`, Eqs. 26–32) and compiling counterexamples supporting `## Formalization Notes`.
- **`PaperLib/NumberTheory/BasePhi/RealExpansions.lean`**:
  - Reusable library module developing shifted Fibonacci ratio limits, bounded-above infinite Bergman sets `BasePhi.IsBergmanSet`, the greedy base-$\varphi$ algorithm for $R \ge 0$, unit-interval base-$\varphi$ representations, the golden-ratio Open Set Condition IFS on $[0, 1]$, and density of Fibonacci fractions in $[0, 1]$.
- **`## Formalization Notes`**:
  - Statement discrepancies and formalization notes with references to compiling counterexamples.
