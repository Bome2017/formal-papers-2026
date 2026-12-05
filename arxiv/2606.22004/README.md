# Formalization of *The five vertex model on a rectangle* (`arXiv:2606.22004v2`)

## Formalization Notes

This section records typographical and side-condition discrepancies observed in the compiled LaTeX source of `arXiv:2606.22004v2` (*The five vertex model on a rectangle*, Jan de Gier, Richard Kenyon, Michael Wheeler, Yuyang Zhou; `main.tex`). Note that `v2` (`2026-11-03`) resolved the missing `(2πi)⁻¹` factor in Theorem 2.1 (`main.tex:300`), added $c > \max\{1, |r^2 - 1|\}$ in Corollary 2.2 (`main.tex:317`), corrected the flipped/rotated `R`-matrix corner weights in `figures/RBlue.pdf` (`main.tex:889`), and explicitly clarified `in the limit q → 0` in Remark A.3 (`main.tex:898`). Items 1–4 below are each backed by a compiling genuine-carrier counterexample in `Papers/arxiv_2606_22004/ErrataExamples.lean`, and all five items have proved faithful formulations under standard Lean axioms.

---

### 1. Swapped Middle Columns in Printed `L'` Matrix (`main.tex:363-368`, `arXiv:2606.22004v2`)

- **Compiled statement**: The matrix display for $L'_{ab}(u/v)$ in `main.tex:363-368` prints the middle $2 \times 2$ block as $\begin{pmatrix} w_5 & w_3 \\ w_4 & w_6 \end{pmatrix}$ rather than $\begin{pmatrix} w_3 & w_5 \\ w_6 & w_4 \end{pmatrix}$ (whereas `figures/fiveWeightsDotted.pdf` at `main.tex:371` and the transfer-matrix calculations use the unswapped block). With the printed middle block, the Yang–Baxter equation $R_{12} L'_{13} L'_{23} = L'_{23} L'_{13} R_{12}$ fails.
- **Counterexample**: `Papers.arxiv_2606_22004.erratum_two_13_printed_lPrime_fails_ybe` in `Papers/arxiv_2606_22004/ErrataExamples.lean` (`r = 2, α = 1, u^{1/2} = 3, v^{1/2} = 5, z^{1/2} = 7` over `ℚ`), proving `R₁₂ L'₁₃ L'₂₃ ≠ L'₂₃ L'₁₃ R₁₂` for `printedLPrimeMatrix`.
- **Formalization**: Use the standard middle block $\begin{pmatrix} w_3 & w_5 \\ w_6 & w_4 \end{pmatrix}$ (`lPrimeMatrix` in `Model.lean`), for which both pure-`L'` and mixed `(L, L')` Yang–Baxter equations are proved in `ybe_RLpLp`, `ybe_RLLp`, and `ybe_RLpL`.

---

### 2. Missing `0 ∉ Int(C)` Contour Condition in Theorem 3.6 (`main.tex:568-579`, `arXiv:2606.22004v2`)

- **Compiled statement**: Theorem 3.6 (`main.tex:568-579`) states only that the contour $\mathcal{C}$ encircles all points $z_j = u_i/r^2$ ($i = 1, \dots, N$), omitting the requirement that $\mathcal{C}$ exclude $z = 0$ (winding number $0$ around $0$). When $0 \in \mathrm{Int}(\mathcal{C})$, the factor $z^{-i+j}$ in the integrand introduces a pole at $z = 0$ for $i > j$, causing both the vanishing claim $B_{i,j} = 0$ for $x'_j < x_i$ (`main.tex:606-611`) and the orthogonality identity `(3.38)` to fail.
- **Counterexample**: `Papers.arxiv_2606_22004.erratum_two_226_orthogonality_fails_if_zero_enclosed` in `Papers/arxiv_2606_22004/ErrataExamples.lean` (`N = 2, k = 2, r = 2, α = 1, u^{1/2} = (1, 2), x = x' = (1, 2), C = circleCycle 0 2`), which encircles both poles `u_n / r^2 ∈ {1/4, 1}` with winding number `1` as well as `0` with winding number `1`, showing that the `(1, 0)` contour entry equals `2/3 ≠ 0` and the full Theorem 3.6 integral equals `0 ≠ C₂⁻¹`.
- **Formalization**: Add the explicit hypotheses `(0 : ℂ) ∉ Cycle.trace C` and `Cycle.windingNumber 0 C = 0` (matching Section 2's phrase "encloses *only* the poles at $z = u_i/r^2$" in Theorem 2.1 at `main.tex:302`); Theorem 3.6 is proved in `Papers.arxiv_2606_22004.orthogonality_F_FT` and `orthogonality_FFinite_FTFinite` (`Orthogonality.lean`).

---

### 3. Spectral-Variable Substitution in Grothendieck Polynomial Remark (`main.tex:501`, `arXiv:2606.22004v2`)

- **Compiled statement**: In Remark 3.5 following Proposition 3.4 (`main.tex:501`), the relation between $F_x(1|Z)$ and the $\beta$-Grothendieck polynomial $\mathrm{Gr}_\lambda(w_1, \dots, w_k; \beta)$ with $\beta = -r^2$ states the variable identification $w_i = -\beta z_i - \beta^{-1}$. Under this substitution, $F_x(1|Z)$ is not a $Z$-independent constant multiple of $\mathrm{Gr}_\lambda(w; \beta)$ (with or without the $\prod_j \sqrt{z_j}$ prefactor).
- **Counterexample**: `Papers.arxiv_2606_22004.erratum_two_154_grothendieck_substitution_not_proportional` in `Papers/arxiv_2606_22004/ErrataExamples.lean` (`k = 1, x = (2), λ = (1), r = 2, α = 1, β = -4`), proving that no constant `c : ℚ` satisfies `F_{(2)}(1|z) = c · √z · Gr_{(1)}(4z + 1/4; -4)` or `F_{(2)}(1|z) = c · Gr_{(1)}(4z + 1/4; -4)` for all nonzero `√z`.
- **Formalization**: Use $w_i = -\beta^{-1} - z_i = r^{-2} - z_i$ (so that $1 + \beta w_i = r^2 z_i$); the exact identity is proved for all $k$ and $x$ in `Papers.arxiv_2606_22004.partitionF_one_eq_grothendieck_det` (`ExplicitF.lean`).

---

### 4. Diagonal Homogeneous Formula at `x_i = y_i` (`main.tex:321-325`, `arXiv:2606.22004v2`)

- **Compiled statement**: The display at `main.tex:321-325` writes
  $$B_{i,i} = \sum_{l \ge 0} \binom{M}{l+1}\binom{x_i - y_i - 1}{l} r^{2l+2}$$
  and states that it holds for $x_i \ge y_i$. At $x_i = y_i$ ($d_i = 0$), the true diagonal entry is $B_{i,i} = 1$ (as correctly separated out in Section 4 at `main.tex:751`), whereas the displayed sum evaluates to $1 - (1 - r^2)^M$ under generalized binomial coefficients $\binom{-1}{l} = (-1)^l$ and to $0$ if the upper limit is taken as $l < x_i - y_i$.
- **Counterexample**: `Papers.arxiv_2606_22004.erratum_one_73_diag_formula_fails_at_eq` in `Papers/arxiv_2606_22004/ErrataExamples.lean` (`M = 1, x_i = y_i = 1, i = 0, r = 2, c = 4`), proving `homB 2 4 1 1 1 0 0 = 1` whereas the generalized-binomial sum evaluates to `4 ≠ 1` and the empty-range sum evaluates to `0 ≠ 1`.
- **Formalization**: Split $x_i = y_i$ (`homB_diag_eq_one_of_eq` and `partitionGHom_singleton_eq_one_of_eq`, giving $1$) from $y_i < x_i$ (`homB_diag_eq_sum_choose` and `partitionGHom_singleton_eq_sum_choose`), matching `main.tex:751-758`.

---

### 5. Product Index and Variable Typo in Lemma 3.3 (`main.tex:459-461`, `arXiv:2606.22004v2`)

- **Compiled statement**: Lemma 3.3 (`main.tex:459-461`) states $k$ recursion relations for $i = 1, \dots, k$, but displays the prefactor in `(3.19)` as $\prod_{i=2}^k \frac{w_3(r^2 z_1 / z_i)}{w_1(r^2 z_1 / z_i)}$, which shadows the outer index $i$ and fixes $z_1$ rather than $z_i$ (reflecting the $i = 1$ specialization used in the first half of the proof before applying $S_k$-symmetry).
- **Formalization**: Replace the prefactor by $\prod_{j \ne i} \frac{w_3(r^2 z_i / z_j)}{w_1(r^2 z_i / z_j)}$ (equivalently $\prod_{j \ne i} \frac{w_3((u_{x_1}/z_j)^2)}{w_1((u_{x_1}/z_j)^2)}$ at $\sqrt{u_{x_1}} = \pm r \sqrt{z_i}$), proved for all $i \in \mathrm{Fin}\,k$ and both square-root signs in `Papers.arxiv_2606_22004.partitionF_recursion`, `partitionFFinite_recursion`, and `partitionFTFinite_recursion` (`FSymmetryAndRecursion.lean`).

## Source & Attribution

- **Title**: *The five vertex model on a rectangle*
- **Author(s)**: Jan de Gier, Richard Kenyon, Michael Wheeler, Yuyang Zhou
- **Copyright**: Copyright © 2026 Jan de Gier, Richard Kenyon, Michael Wheeler, Yuyang Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.22004 (`arXiv:2606.22004v2`, updated 2026-11-03); DOI: https://doi.org/10.4171/aihpd/240; *Ann. Inst. Henri Poincaré D* (2026).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of the mathematical results and proofs in Sections 1–4 and Appendix A of `arXiv:2606.22004v2`, verified entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or `megatheorem`s. All declarations reside inside `namespace Papers.arxiv_2606_22004` and are re-exported by `Papers/arxiv_2606_22004.lean`.

Key formalized results include:
- **Section 2 & Yang–Baxter Equations** (`Model.lean`, `Partition.lean`, `Freezing.lean`): vertex weights `w₁, w₃, w₄, w₅ = w₆`, operators `L`, `L'`, `R`, all four Yang–Baxter equations (`ybe_RLL`, `ybe_RLpLp`, `ybe_RLLp`, `ybe_RLpL`), row transfer matrices, rectangle partition functions `G_{x/y}(U|V)`, `F_x(U|Z)`, `\widetilde{F}_y(U|Z)`, homogeneous specialization `G_{x/y}^{\mathrm{hom}}`, and particle-conservation / empty-column freezing identities.
- **Section 3.1–3.2** (`RowExchangeAndBranching.lean`, `BranchingLimit.lean`, `FSymmetryAndRecursion.lean`, `ExplicitF.lean`): Lemma 3.1 (row exchange `twoRow_rowExchange_finite`, `rowExchange_tendsto`), Proposition 3.2 (finite-width branching rules `branching_rule_F_finite`, `branching_rule_FT_finite`, and infinite-column limits `branching_rule_F_tendsto`, `branching_rule_FT_tendsto` under assumption `(3.6)`), symmetry of `F_x` and `\widetilde{F}_y` in `Z`, Lemma 3.3 (recursion relations), Proposition 3.4 (explicit determinantal formulas `partitionF_eq_formulaFDet`, `partitionFTFinite_eq_formulaFTDet`), and Remark 3.5 (the Grothendieck polynomial specialization `partitionF_one_eq_grothendieck_det`).
- **Section 3.3** (`Orthogonality.lean`): Theorem 3.6 (contour-integral orthogonality `orthogonality_F_FT`, `orthogonality_FFinite_FTFinite`), Lemma 3.8 (block upper-triangularity `orthogMatrixB_blockTriangular`), Proposition 3.9 (diagonal block determinant evaluation `orthogMatrixB_block_det`, `det_orthogMatrixB`), and out-of-box orthogonality vanishing (`orthogonality_F_FT_outOfBox`), proved via integrand factorization `(3.40)` and determinant reduction `(3.42)`–`(3.43)`.
- **Section 3.4 & Theorem 2.1** (`BranchingAuxiliary.lean`, `MainDeterminant.lean`): exact finite-width `(N + k)`-column auxiliary branching identity (`branching_rule_F_aux_exact`, `branching_rule_F_finite_at_poles`), Proposition 3.10 (`partitionG_eq_integral`), **Theorem 2.1** (`partitionG_eq_det_Q` for arbitrary possibly coincident complex spectral parameters and `partitionGReal_eq_det_Q` for positive real parameters `r, α, u, v > 0`), and the non-degenerate `2 × 2` joint-hypothesis witness `theorem1_1_and_orthogonality_witness`.
- **Section 4 & Corollary 2.2** (`HomogeneousEvaluation.lean`, `HomogeneousLimit.lean`): **Corollary 2.2 / Corollary 4.1** (`partitionGHom_eq_det_homBMatrix`), Lemma 4.2 (invalid-boundary vanishing `det_homBMatrix_eq_zero_of_exists_lt`, `partitionGHom_eq_zero_of_exists_lt`), the explicit diagonal (`homB_diag_eq_one_of_eq`, `homB_diag_eq_sum_choose`, `partitionGHom_singleton_eq_sum_choose`) and off-diagonal generalized-binomial formulas (`homB_eq_sum_genBinom`), and the `r → 1` Lindström–Gessel–Viennot limit (`homB_one_eq`, `tendsto_homB_one`, `partitionGHom_one_eq_det_choose`).
- **Appendix A** (`AppendixStochastic.lean`): Proposition A.1 (stochastic six-vertex YBE and desymmetrizations `ybe_stochasticR`, `ybe_desym_*`), Corollary A.2 (`ybe_stochasticDesym`), the flipped stochastic `q → 0` degeneration (`tendsto_flippedStochastic*`), and Remark A.3 (Grothendieck vertex weights `ybe_grothendieck`, `stochasticDesymL_q_zero_eq_grothendieck`, `stochasticDesymL_q_zero_one_eq_grothendieck`, `stochasticDesymR_q_zero_eq_grothendieck`).
- **Formalization Notes Counterexamples** (`ErrataExamples.lean`): compiling genuine-carrier counterexamples for items 1–4 in `## Formalization Notes`.

## Module Map

| Module | Source Section(s) | Main Contents |
|---|---|---|
| `Papers/arxiv_2606_22004.lean` | All | Root export module re-exporting all 14 submodules |
| `Papers/arxiv_2606_22004/Model.lean` | §2 (`main.tex`) | Weights `w₁, w₃, w₄, w₅`, `L`, `L'`, `R` matrices, `embed12/13/23`, four YBEs |
| `Papers/arxiv_2606_22004/Partition.lean` | §2, §3.1 (`main.tex`) | `rowTransfer`, `twoRow_ybe_zipper`, `rectPartition`, `partitionG`, `partitionF`, `partitionFFinite`, `partitionFTFinite`, `partitionGReal`, `partitionGHom` |
| `Papers/arxiv_2606_22004/Freezing.lean` | §2, §3.1 (`main.tex`) | Particle conservation, empty-column extension, finite/infinite `F` matching |
| `Papers/arxiv_2606_22004/AppendixStochastic.lean` | Appendix A | Prop A.1, Cor A.2, flipped stochastic `q → 0` limit, Remark A.3 (`grothendieckL/R`) |
| `Papers/arxiv_2606_22004/FSymmetryAndRecursion.lean` | §3.2 | Symmetry in `Z`, spatial reversal `FT ↔ F`, Lemma 3.3 recursion |
| `Papers/arxiv_2606_22004/RowExchangeAndBranching.lean` | §3.1 | Lemma 3.1 row exchange, Proposition 3.2 finite-width branching rules (`F` and `FT`) |
| `Papers/arxiv_2606_22004/BranchingLimit.lean` | §3.1 | Proposition 3.2 infinite-column limits `branching_rule_F_tendsto` and `branching_rule_FT_tendsto` under `(3.6)` |
| `Papers/arxiv_2606_22004/ExplicitF.lean` | §3.2 | Proposition 3.4 (`formulaFDet`, `formulaFTDet`), Remark 3.5 Grothendieck bialternant |
| `Papers/arxiv_2606_22004/Orthogonality.lean` | §3.3 | Theorem 3.6 (`orthogonality_F_FT`, `orthogonality_FFinite_FTFinite`), Lemma 3.8, Proposition 3.9, out-of-box vanishing |
| `Papers/arxiv_2606_22004/BranchingAuxiliary.lean` | §3.4 | Exact `(N+k)`-column auxiliary branching and finite-width pole identity |
| `Papers/arxiv_2606_22004/MainDeterminant.lean` | §2, §3.4 | Proposition 3.10 (`partitionG_eq_integral`), Theorem 2.1 (`partitionG_eq_det_Q`, `partitionGReal_eq_det_Q`), non-vacuity witness |
| `Papers/arxiv_2606_22004/HomogeneousEvaluation.lean` | §4.1 | `homB`, `homBMatrix`, Lemma 4.2 invalid-boundary vanishing, diagonal & general binomial formulas, `r → 1` limit |
| `Papers/arxiv_2606_22004/HomogeneousLimit.lean` | §2, §4 | Corollary 2.2 / 4.1 (`partitionGHom_eq_det_homBMatrix`), `r = 1` LGV determinant, `k = 1` single-path formula |
| `Papers/arxiv_2606_22004/ErrataExamples.lean` | §2–§4 | Compiling genuine-carrier counterexamples for items 1–4 in `## Formalization Notes` |
